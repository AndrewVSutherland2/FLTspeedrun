import Lean

/-!
# Split large proofs during decoding

The declaration IDs refer to this version of the embedded proof. Splitting a few
large proofs lets the kernels release memory between checks. The depth limits were
chosen by measuring the exported size and peak memory during four-worker replay.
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
outermost eligible let in each branch. For the main proof, also name closed lambda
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
in the export so replay can release memory between checks. -/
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
      mkLambda .anonymous .default domain <|
      mkLambda .anonymous .default lastType (body.abstract #[f, h, x, g])
    let result ← mkArrow domain (← mkArrow lastType t.type.bindingBody!)
    let type ← mkArrow firstType (← mkArrow secondType result)
    return { t with type, value }
  if t.name == `fermatLastTheorem then
    let proof := mkApp2 t.value.appFn! (mkConst first) (mkConst second)
    let value := mkApp2 proof t.value.appArg! (mkConst last)
    return { t with value }
  return t

/-- Preserve the decoder's declaration order and split large inlined proofs. -/
def declare (ds : Array Declaration) : CoreM Unit := do
  let next ← IO.mkRef 0
  let run : Cache Unit := do
    for d in ds do
      let .thmDecl t := d | do
        addDecl d
        continue
      if t.name == Name.num `x 7594 || t.name == Name.num `x 7696 then
        addDecl <| .thmDecl { t with value := ← visit .choices next t.value }
      else if t.name == Name.num `x 8303 then
        addDecl <| .thmDecl { t with value := ← visit .calculation next t.value }
      else if t.name == Name.num `x 0 then
        let main ← separate t
        addDecl <| .thmDecl { main with value := ← visit .main next main.value }
      else
        addDecl <| .thmDecl (← separate t)
  run.run

end OAI.Share
