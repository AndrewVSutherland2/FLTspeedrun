import Lean

/-!
# Split large proofs during decoding

Across declarations, name recurring closed proofs so that the kernels can check them
once. Within a few large theorems, split the proof further to limit peak memory.
The declaration IDs refer to this embedded proof. The thresholds balance replay time,
peak memory and the byte cost of the new statements.
-/

open Lean
namespace OAI.Share

private inductive Pass where
  | choices
  | calculation
  | main
  deriving BEq

private abbrev Cache := MonadCacheT Expr Expr CoreM

/-- Select only very deep terms to keep the extra statements within the byte budget. -/
private def cutoff : UInt32 := 242

/-- Name a large closed proof if its statement fits the depth limit. -/
private def nameProof (next : IO.Ref Nat) (value : Expr) (limit : UInt32) :
    CoreM Expr := do
  if value.hasLooseBVars then return value
  let type? ← Meta.MetaM.run' do
    let type ← Meta.inferType value
    if type.approxDepth <= limit && (← Meta.isProp type) then return some type
    return none
  let some type := type? | return value
  let levelParams := (collectLevelParams {} value).params.toList
  let name := Name.num `shared (← next.modifyGet fun i => (i, i + 1))
  let decl := Declaration.thmDecl { name, levelParams, type, value, all := [name] }
  if let .error _ := (← getEnv).toKernelEnv.addDeclCore 0 0 decl none then return value
  addDecl decl
  return mkConst name (levelParams.map mkLevelParam)

/-- A let binding can encode an inlined application. When the body works for an arbitrary
argument, recover the theorem and apply it to the original value. The kernel check matters
because some proofs depend on the particular value of the bound variable. -/
private def factor (next : IO.Ref Nat) (e : Expr) (limit : UInt32) :
    CoreM Expr := do
  let .letE n t a b _ := e | return e
  if b.approxDepth < cutoff then return e
  let value := mkLambda n .default t b
  let result ← nameProof next value limit
  return if result.isConst then mkApp result a else e

/-- Split nested choices from the inside out. In the final calculations, stop at the
outermost eligible let in each branch. For the last two proofs, also name closed lambda
proofs, restricting both kinds of helper to short statements. The cache spans all
passes so a subterm shared across declarations gets just one replacement. -/
private partial def visit (pass : Pass) (next : IO.Ref Nat) (e : Expr) : Cache Expr := do
  if e.approxDepth < cutoff then return e
  checkCache e fun _ => do
    let go := visit pass next
    let limit : UInt32 := if pass == .main then 50 else 255
    match e with
    | .app f a => return e.updateApp! (← go f) (← go a)
    | .lam _ t b _ =>
      let v := e.updateLambdaE! (← go t) (← go b)
      if pass == .main && v.approxDepth >= cutoff then
        return ← nameProof next v limit
      return v
    | .forallE _ t b _ => return e.updateForallE! (← go t) (← go b)
    | .letE _ t a b _ =>
      let t ← go t
      let a ← go a
      if pass == .choices then
        return ← factor next (e.updateLetE! t a (← go b)) limit
      let result ← factor next (e.updateLetE! t a b) limit
      if result.isApp then return result
      return e.updateLetE! t a (← go b)
    | .proj _ _ a => return e.updateProj! (← go a)
    | _ => return e

/-- In the decoded proof, `x.0` takes a single argument, `x.5597`. Make three large
lemmas explicit arguments alongside it. This separates their dependency trees
in the export so replay can release memory between checks. Put the slowest
lemma before the original argument so the final checks can run concurrently. -/
private def separate (t : TheoremVal) : CoreM TheoremVal := do
  let first := Name.num `x 8303
  let second := Name.num `x 8474
  let last := Name.num `x 8509
  if t.name == Name.num `x 0 then
    let firstType := (← getConstInfo first).type
    let secondType := (← getConstInfo second).type
    let lastType := (← getConstInfo last).type
    let domain := t.type.bindingDomain!
    let x := mkFVar (← mkFreshFVarId)
    let f := mkFVar (← mkFreshFVarId)
    let h := mkFVar (← mkFreshFVarId)
    let g := mkFVar (← mkFreshFVarId)
    let body := (t.value.bindingBody!.instantiate1 x).replace fun e =>
      if e.isConstOf first then some f
      else if e.isConstOf second then some h
      else if e.isConstOf last then some g
      else none
    let value := mkLambda .anonymous .default firstType <|
      mkLambda .anonymous .default secondType <|
      mkLambda .anonymous .default lastType <|
      mkLambda .anonymous .default domain (body.abstract #[f, h, g, x])
    let result ← mkArrow lastType (← mkArrow domain t.type.bindingBody!)
    let type ← mkArrow firstType (← mkArrow secondType result)
    return { t with type, value }
  if t.name == `fermatLastTheorem then
    let proof := mkApp2 t.value.appFn! (mkConst first) (mkConst second)
    let value := mkApp2 proof (mkConst last) t.value.appArg!
    return { t with value }
  return t

/-- Count a closed lambda at most once per declaration type or value. -/
private def frequencies (ds : Array Declaration) : IO (Std.HashMap Expr Nat) := do
  let counts ← IO.mkRef ({} : Std.HashMap Expr Nat)
  for d in ds do
    d.forExprM fun e => e.forEach' fun v => do
      if v.approxDepth < 60 then return false
      if v.isLambda && !v.hasLooseBVars then
        counts.modify fun m => m.insert v (m.getD v 0 + 1)
      return true
  counts.get

/-- Estimate how much repeated checking a new theorem would save. Count distinct
subterms of the rewritten proof, ignoring shallow ones. Allow longer statements
when the proof is large or appears in many places. -/
private def budget (v : Expr) (count : Nat) : IO UInt32 := do
  if count < 2 then return 0
  let size ← IO.mkRef 0
  v.forEach' fun a => do
    if a.approxDepth < 16 then return false
    size.modify (· + 1)
    return true
  let n := (← size.get) * (count - 1)
  return (min 38 (n / 270)).toUInt32

/-- Work inside out so that naming a subproof reduces the estimated savings from
naming the enclosing proof. Only closed proofs can become top-level declarations. -/
private partial def reuse (shared : Std.HashMap Expr Nat) (next : IO.Ref Nat)
    (e : Expr) : Cache Expr := do
  if e.approxDepth < 60 then return e
  checkCache e fun _ => do
    let go := reuse shared next
    match e with
    | .app f a => return e.updateApp! (← go f) (← go a)
    | .lam _ t b _ =>
      let v := e.updateLambdaE! (← go t) (← go b)
      if !v.hasLooseBVars && v.approxDepth >= 60 then
        let limit ← budget v (shared.getD e 0)
        if limit >= 5 then return ← nameProof next v limit
      return v
    | .forallE _ t b _ => return e.updateForallE! (← go t) (← go b)
    | .letE _ t a b _ => return e.updateLetE! (← go t) (← go a) (← go b)
    | .proj _ _ a => return e.updateProj! (← go a)
    | _ => return e

/-- Pull large applications out of the final estimate. Close over just the local
variables needed by the proof, preserving let bindings and checking each auxiliary
theorem before replacing the occurrence with an application. -/
private def sections (v : Expr) : CoreM Expr := do
  -- Avoid statements which would introduce many new terms into the export.
  let seen ← IO.mkRef ({} : Std.HashSet Expr)
  let remember := fun (a : Expr) => a.forEach' fun e => do
    if (← seen.get).contains e then return false
    seen.modify (·.insert e)
    return true
  remember v
  let next ← IO.mkRef 0
  Meta.MetaM.run' do
    Meta.transform v (pre := fun e => do
      if e.approxDepth < 235 then return .done e
      return .continue) (post := fun e => do
      if !(e.isApp && e.hasFVar && e.approxDepth >= 235) then return .done e
      let t ← Meta.inferType e
      if !(← Meta.isProp t) || t.isForall then return .done e
      let r ← Meta.Closure.mkValueTypeClosure t e false
      let fresh ← IO.mkRef 0
      r.type.forEach' fun t => do
        if (← seen.get).contains t then return false
        fresh.modify (· + 1)
        return true
      if (← fresh.get) > 345 then return .done e
      let i ← next.modifyGet fun i => (i, i + 1)
      let name := Name.num `part i
      let value := r.value
      let type := r.type
      let levelParams := r.levelParams.toList
      let decl := Declaration.thmDecl { name, value, type, levelParams, all := [name] }
      if let .error _ := (← getEnv).toKernelEnv.addDeclCore 0 0 decl none then
        return .done e
      addDecl decl
      remember type
      let h := mkAppN (mkConst name r.levelArgs.toList) r.exprArgs
      return .done h)

/-- Preserve the decoder's declaration order and split large inlined proofs. -/
def declare (ds : Array Declaration) : CoreM Unit := do
  let next ← IO.mkRef 0
  let shared ← frequencies ds
  let go := reuse shared next
  let run : Cache Unit := do
    -- Separate caches keep the cross-declaration pass independent of the later
    -- splits that apply to selected theorems only.
    let mut cache : Std.HashMap Expr Expr := {}
    for d in ds do
      let update : Cache Declaration := do
        match d with
        | .thmDecl a => return .thmDecl { a with type := ← go a.type, value := ← go a.value }
        | .defnDecl a => return .defnDecl { a with type := ← go a.type, value := ← go a.value }
        | .opaqueDecl a => return .opaqueDecl { a with type := ← go a.type, value := ← go a.value }
        | _ => return d
      let (d, cache') ← (StateRefT'.run update cache : CoreM _)
      cache := cache'
      let .thmDecl t := d | do
        addDecl d
        continue
      if t.name == Name.num `x 7594 || t.name == Name.num `x 7696 then
        addDecl <| .thmDecl { t with value := ← visit .choices next t.value }
      else if t.name == Name.num `x 8303 then
        addDecl <| .thmDecl { t with value := ← visit .calculation next t.value }
      else if t.name == Name.num `x 8509 then
        let value ← visit .main next t.value
        addDecl <| .thmDecl { t with value := ← sections value }
      else if t.name == Name.num `x 0 then
        let main ← separate t
        addDecl <| .thmDecl { main with value := ← visit .main next main.value }
      else
        addDecl <| .thmDecl (← separate t)
  run.run

end OAI.Share
