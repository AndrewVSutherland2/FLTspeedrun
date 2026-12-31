import OAI.Update
import OAI.Data.Checks

/-!
Final changes to the proof. Each row replaces subterms in a type and its proof.
A reference can select a term in the original declaration or another declaration.
The last list changes the relative order of unfolding during type comparison.
-/

open Lean
namespace OAI.Final

abbrev Source := Name → Option ConstantInfo
abbrev Changes := Std.HashMap Name (Expr × Expr)
abbrev Order := Std.HashMap Name ReducibilityHints

private def name (i : Nat) : Name :=
  if i % 4 == 0 then OAI.Data.symbols[i / 4]!.constName! else
    .num (if i % 4 == 1 then `x else if i % 4 == 2 then `common else `reuse) (i / 4)

private def next := Recipes.readNat OAI.Data.checks

/-- Resolve a term by its position in a declaration before the final changes. -/
private def references (src : Source) : CoreM (Array Expr × Nat) := do
  let (n, start) := next.run 0
  let mut pos := start
  let mut refs := #[]
  let mut seen : Std.HashMap Name (Array Expr) := {}
  for _ in [:n] do
    let (k, i) := next.run pos
    let (j, stop) := next.run i
    pos := stop
    let key := name k
    let some d := src key | throwError "missing source {key}"
    let some v := d.value? true | throwError "missing value for {key}"
    if j < 2 then
      refs := refs.push (← Update.clean (if j == 0 then d.type else v))
    else
      unless seen.contains key do
        let terms := Update.dictionary (← Update.clean d.type) (← Update.clean v)
        seen := seen.insert key terms
      let terms := seen[key]!
      unless j - 2 < terms.size do throwError "bad position in {key}"
      refs := refs.push terms[j - 2]!
  return (refs, pos)


private def row (xs refs : Array Expr) (n : Nat) :
    StateM Nat (Std.HashMap Expr Expr) := do
  let mut terms := xs
  for _ in [:n] do
    let start ← get
    let kind ← next
    if kind == 132 then
      terms := terms.push refs[← next]!
    else if kind == 133 then
      let t := terms[terms.size - 1 - (← next)]!
      let cutoff ← next
      let shift ← next
      let amount := shift / 2
      let moved := if shift % 2 == 0 then t.liftLooseBVars cutoff amount
        else t.lowerLooseBVars cutoff amount
      terms := terms.push moved
    else
      set start
      terms := terms.push (← Update.node OAI.Data.symbols next terms)
  let mut m := {}
  for _ in [:(← next)] do
    m := Std.HashMap.insert m xs[← next]! terms[← next]!
  for x in xs do
    if m.contains x then continue
    let y := Update.rebuild m x
    if y != x then m := m.insert x y
  return m

/-- Contract the indicated run of local definitions, starting at the given term. -/
private def contract (t v : Expr) : StateM Nat (Expr × Expr) := do
  let flags ← next
  let mut width : Std.HashMap Nat Nat := {}
  let mut i := 0
  for _ in [:(← next)] do
    i := i + (← next)
    width := width.insert i (← next)
  let mut changed := {}
  let original := Update.dictionary t v
  for j in [:original.size] do
    let x := original[j]!
    let mut y := Update.rebuild changed x
    for _ in [:width.getD j 0] do
      let .letE _ _ value body _ := y | panic! "local definition expected"
      y := body.instantiate1 value
    if y != x then changed := Std.HashMap.insert changed x y
  return (if flags % 2 == 1 then changed.getD t t else t,
    if flags >= 2 then changed.getD v v else v)


private def repeatContracts (t v : Expr) : StateM Nat (Expr × Expr) := do
  let mut result := (t, v)
  for _ in [:(← next)] do
    let size ← next
    unless (Update.dictionary result.1 result.2).size == size do
      panic! "unexpected term count before contraction"
    result ← contract result.1 result.2
  return result

private def read (src : Source) : CoreM (Changes × Order) := do
  let (refs, offset) ← references src
  let (n, start) := next.run offset
  let mut pos := start
  let mut changes := {}
  for _ in [:n] do
    let (k, a) := next.run pos
    let key := name (k / 2)
    let some d := src key | throwError "unknown declaration {key}"
    let some value := d.value? true | throwError "missing value for {key}"
    let t ← Update.clean d.type
    let v ← Update.clean value
    let ((t, v), start) := if k % 2 == 1 then (contract t v).run a else ((t, v), a)
    let (len, b) := next.run start
    -- The low bit selects a final contraction after rebuilding the changed terms.
    let (more, c) := next.run b
    let xs := Update.dictionary t v
    unless xs.size == len do
      throwError "subterms of {key}, found {xs.size}, expected {len}"
    let (m, stop) := (row xs refs (more / 2)).run c
    let (t, v) := (m.getD t t, m.getD v v)
    let (result, endPos) := if more % 2 == 1 then (repeatContracts t v).run stop else ((t, v), stop)
    changes := Std.HashMap.insert changes key result
    pos := endPos
  let (header, pos') := next.run pos
  unless header == 0 do throwError "unexpected unfolding table"
  let flags : StateM Nat Order := do
    let mut order := {}
    for _ in [:(← next)] do
      let k := name (← next)
      let h ← next
      order := Std.HashMap.insert order k (ReducibilityHints.regular (h - 1).toUInt32)
    return order
  let (order, stop) := flags.run pos'
  unless stop == OAI.Data.checks.size do throwError "unused changes"
  return (changes, order)

private abbrev Arguments := Std.HashMap Name (List (Nat × Expr))

/-- Expressions for omitted arguments in the context of the preceding parameters. -/
private def arguments : Arguments := Id.run do
  let read := Recipes.readNat OAI.Data.omissions
  let parse : StateM Nat Arguments := do
    let mut xs := #[]
    for _ in [:(← read)] do
      xs := xs.push (← Update.node OAI.Data.omitSymbols read xs)
    let mut m : Arguments := {}
    for _ in [:(← read)] do
      let k := OAI.Data.omitSymbols[← read]!.constName!
      let p ← read
      let x := xs[← read]!
      m := m.insert k ((p, x) :: m.getD k [])
    return m
  let (m, last) := parse.run 0
  assert! last == OAI.Data.omissions.size
  return m

/-- Match argument positions on the original applications, before rebuilding any parents. -/
private def shortenCalls (e : Expr) : Expr := Id.run do
  unless e.getUsedConstants.any arguments.contains do return e
  let mut changed : Std.HashMap Expr Expr := {}
  for t in (Recipes.number e e).terms do
    let mut u := Update.rebuild changed t
    if let .app f _ := t then
      if let .const k _ := f.getAppFn then
        if let some ps := arguments[k]? then
          if ps.any (fun r => r.1 == f.getAppNumArgs) then u := changed.getD f f
    if t != u then changed := changed.insert t u
  return changed.getD e e

private def mapTerms (g : Expr → Expr) (d : Declaration) : Declaration := Id.run do
  if let some (t, v) := Recipes.parts d then return Recipes.put d (g t) (g v)
  if let .inductDecl us p ts b := d then
    let update := fun (t : InductiveType) => { t with
      type := g t.type
      ctors := t.ctors.map fun c => { c with type := g c.type } }
    return .inductDecl us p (ts.map update) b
  return d

private def shorten (k : Name) (d : Declaration) : Declaration := Id.run do
  if let some (t, v) := Recipes.parts d then
    let mut pair := (t, v)
    -- Remove the last parameter first. Its replacement can use earlier parameters.
    for (pos, x) in arguments.getD k [] do
      pair := (Update.cutBinder pair.1 x pos, Update.cutBinder pair.2 x pos)
    return mapTerms shortenCalls (Recipes.put d pair.1 pair.2)
  return mapTerms shortenCalls d

/-- Remove unused parameters from the inside out. The list records which parameters
    to keep, up to and including the last omission. -/
private partial def discard (t v : Expr) : Expr × Expr × List Bool :=
  if t.isForall && v.isLambda then
    let (b, w, keep) := discard t.bindingBody! v.bindingBody!
    if !b.hasLooseBVar 0 && !w.hasLooseBVar 0 then
      (b.lowerLooseBVars 1 1, w.lowerLooseBVars 1 1, false :: keep)
    else if keep.isEmpty then (t, v, [])
    else (t.updateForallE! t.bindingDomain! b, v.updateLambdaE! v.bindingDomain! w, true :: keep)
  else (t, v, [])

/-- Preserve the original type for a partial application. Variables are numbered
    relative to the body of the last lambda. -/
private def adapter (t f : Expr) : List Bool → Expr
  | [] => f
  | keep :: ks =>
    let g := if keep then mkApp f (mkBVar ks.length) else f
    mkLambda t.bindingName! t.binderInfo t.bindingDomain! (adapter t.bindingBody! g ks)

private abbrev Adapters := Std.HashMap Name (Nat × Expr)

private def adapt (a : Adapters) (e : Expr) : Expr := Id.run do
  unless e.getUsedConstants.any a.contains do return e
  let mut changed : Std.HashMap Expr Expr := {}
  for t in (Recipes.number e e).terms do
    let mut u := Update.rebuild changed t
    if let .const n [] := t.getAppFn then
      if let some (limit, g) := a[n]? then
        if t.isConst then u := g
        else if t.getAppNumArgs ≤ limit then
          u := u.appFn!.bindingBody!.instantiate1 u.appArg!
    if t != u then changed := changed.insert t u
  return changed.getD e e

private structure Progress where
  seen : NameSet := {}
  bodies : Std.HashMap Name Expr := {}
  adapters : Adapters := {}

/-- Differences of increasing name indices. Tag zero encodes a field view. -/
private def inlineOnce : NameSet := Id.run do
  let bytes := OAI.Reader.bytes 625 ["
[|C#$i1k:kGgTYxU:yTi6f$Ks:1,T99v4XhOjG)Brr8X#+.N%rPv@:SK#>Dmgw#B{7C#+9#O9V_,M58m0;#8]0#mP[[>Ib>2
'/PD](#R9i.:{V:w*z#/(_H}3}AzIA2s(v#=JI>Kei&S1IOh$=#'(_MvC3)J5^C`#u#6.Pr))1EI#RDlw#o{(X%-SC'2#I#3
`O9d?0{63K'?1I1U[;Q;#$<@@]p9.:<H+`P,4*=f+4XM6c5b#H&TgXK+M~',#pDjhx?p.*#bgq3v%u.>P$5=%[#?P(9[1)'`
(C#C?n0SgYAzrj?C(a#fm0Ph&c#l&204(q$'(^3~gf+KfM*>#~#m.k8t:G(^9wP%Nt#RDkLPU5'@8,($$8P?DkKl-v$c#C9U
.>&e[;kg+$<@dd+|Yr8,5z5Eg^+KBE.;nU?`*g#EQ1Go$NgauX/?/9#d9b%w0D(iGlP(sy#KgU%nPg]TRo1<#$+Z9SgV%R#%
1:#6xL4a#&xG;`#%P$:V?S3tgZ&(7G)rYr>lyR#H&2#j&srz(v#'(aD(ae&S/`Mb(m#6U^nU.k.J'x.gKwPGDj1m$(+L$(9U
1)Q:59#@ge({4y&Z?0$8yR#<gWU^lKDuM>PD3z%s%EUr33.N'OP4(_=%*&?2$j9Y'MP@(_-Uh'MX#+[O=g#39W$MPu7.#:9T
hx<1VX#S=5#~1I(}*3%^Pm#=9TP%+O[<.OP,9U1k#CMH0$-b#MPTP&H<-U(c$iEb6rPe4$1j;#%p#d]{[R9W#$18P)ddU^/l
#d
"]
  let mut selected : NameSet := {}
  let mut i := 0
  for step in OAI.Reader.numbers bytes do
    i := i + step
    let n := if i % 4 == 0 then .str .anonymous ("fieldView" ++ toString (i / 4)) else name i
    selected := selected.insert n
  return selected

/-- Inline closed bodies only after adapting every application to its shorter type.
    Definitions are visited in dependency order, so each replacement is complete. -/
private def emitDecl (d : Declaration) : StateT Progress CoreM Unit := do
  let bodies := (← get).bodies
  let expand := fun (e : Expr) =>
    if e.getUsedConstants.any bodies.contains then
      e.replace fun t => if let .const n [] := t then bodies[n]? else none
    else e
  let d := mapTerms expand d
  if let .defnDecl f := d then
    if inlineOnce.contains f.name && f.levelParams.isEmpty && !f.value.hasLooseBVars then
      modify fun s => {s with bodies := bodies.insert f.name f.value}
      return
  addDecl d

private def finish (d : Declaration) : StateT Progress CoreM Unit := do
  let d := mapTerms (adapt (← get).adapters) d
  if let .defnDecl defn := d then
    if defn.levelParams.isEmpty then
      let (t, v, keep) := discard defn.type defn.value
      unless keep.isEmpty do
        let g := adapter defn.type (mkConst defn.name) keep
        modify fun s => {s with adapters := s.adapters.insert defn.name (keep.length, g)}
        return ← emitDecl (Recipes.put d t v)
  emitDecl d

private partial def add (src : Source) (changes : Changes)
    (order : Order) (k : Name) : StateT Progress CoreM Unit := do
  if (← get).seen.contains k || (← getEnv).contains k then return
  modify fun s => {s with seen := s.seen.insert k}
  let some ci := src k | throwError "unknown dependency {k}"
  let visit := add src changes order
  let decl ← match ci with
    | .defnInfo d => pure <| Declaration.defnDecl { d with hints := order.getD k d.hints }
    | .thmInfo d => pure <| Declaration.thmDecl d
    | .opaqueInfo d => pure <| Declaration.opaqueDecl d
    | .ctorInfo d => return ← visit d.induct
    | .recInfo d => return ← visit d.all.head!
    | .inductInfo d => do
      let types ← d.all.mapM fun n => do
        modify fun s => {s with seen := s.seen.insert n}
        let some (.inductInfo t) := src n | throwError "missing type {n}"
        let ctors ← t.ctors.mapM fun c => do
          let some info := src c | throwError "missing constructor {c}"
          return Constructor.mk c info.type
        return InductiveType.mk n t.type ctors
      pure <| Declaration.inductDecl d.levelParams d.numParams types d.isUnsafe
    | _ => throwError "unexpected dependency {k}"
  let mut d := decl
  if let some original := Recipes.parts d then
    let (t, v) := changes.getD k original
    d := Recipes.put d t v
  d := shorten k d
  d.forExprM fun e => do
    for n in e.getUsedConstants do visit n
  finish d

/-- Starting with FLT, add dependencies before the declarations that use them. -/
def build (src : Source) : CoreM Unit := do
  let (changes, order) ← read src
  let _ ← (add src changes order `fermatLastTheorem).run {}

end OAI.Final
