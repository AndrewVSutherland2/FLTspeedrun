import Lean.Elab.Command
import Lean.Meta.Sym.Eta
import Lean.Meta.Transform
import Lean.Util.ForEachExpr
import Lean.Util.InstantiateLevelParams

/-!
# Sharing and inlining in a closed proof

The source proof is an ordinary Lean theorem. The command at the end of this file
makes a second theorem with the same statement, simplifying equality transports and
changing how the proof is split into lemmas. Every new declaration goes
through Lean's usual declaration checker.

We keep inductive types and recursors intact, along with everything they
depend on. We can substitute a lemma's proof into a caller, while
controlling whether to reduce the resulting application. A definition
that uses a rewritten lemma may need a new body too. We check such a
definition under a fresh name and update its callers.
-/

namespace ShortFLT.Proofs
open Lean

abbrev Store := Std.HashMap Name ConstantInfo

structure Order where
  sorted : Array Name := #[]
  fixed : NameSet := {}
  uses : Std.HashMap Name Nat := {}

/-- Retain the p-adic constructions in the indicated namespaces. Replacing
their underlying definitions by fresh copies can make reduction of a
typeclass instance expensive during kernel checking. -/
def keepPadic (n : Name) : Bool :=
  let n := privateToUserName n
  [`OAI.NumberTheory.Beal.Jets.Fontaine, `OAI.NumberTheory.Beal.Jets.WittBuild,
    `OAI.NumberTheory.Beal.Jets.GermRing, `OAI.NumberTheory.Beal.Jets.Prism,
    `OAI.NumberTheory.Beal.Jets.Build].any
    (fun root => root.isPrefixOf n)

/-- A postorder of the project dependencies, with one count for each distinct
caller. A fresh copy of a definition can refer to optimized lemmas, including
in the type of the definition. Inductives, recursors, opaque constants and
mutual definitions keep their original dependencies. -/
def arrange (p : Store) (rt : Name) : Order := Id.run do
  let mut seen : NameSet := {}
  let mut done : Array Name := #[]
  let mut uses : Std.HashMap Name Nat := {}
  -- Keep the long continuation used in the clearing argument intact.
  let mut fixed : NameSet := {`OAI.NumberTheory.Beal.Jets.Clearing.exists_clearing}
  let mut todo := [(rt, false)]
  while let (n, post) :: rest := todo do
    todo := rest
    if post then
      done := done.push n
      continue
    if seen.contains n then continue
    let some c := p[n]? | continue
    seen := seen.insert n
    todo := (n, true) :: todo
    let ds := c.getUsedConstantsAsSet
    for i in ds do
      if p.contains i then
        todo := (i, false) :: todo
        uses := uses.insert i (uses.getD i 0 + 1)
    match c with
    | .thmInfo .. => pure ()
    | .defnInfo d =>
      if d.all != [n] || keepPadic n then fixed := fixed.insert n
    | _ => fixed := fixed.insert n
    match c with
    | .recInfo v => for k in v.all do todo := (k, false) :: todo
    | .inductInfo v => for k in v.all ++ v.ctors do todo := (k, false) :: todo
    | .ctorInfo v => todo := (v.induct, false) :: todo
    | _ => pure ()
  for n in done.reverse do
    if fixed.contains n then
      for k in p[n]!.getUsedConstantsAsSet do
        if p.contains k then fixed := fixed.insert k
  return ⟨done, fixed, uses⟩

/- Combine two applications of congruence, or a reversal followed by
transitivity. The intermediate functions and proofs need only be written
once, here in the proofs of these lemmas. -/
section
universe u v w
variable {α : Sort u} {β : Sort v} {γ : Sort w}

theorem mapLeft {x y : α} (f : α → β → γ) (p : x = y) (z : β) : f x z = f y z :=
  congrArg (fun t => f t z) p

theorem mapBoth {x y : α} (f : α → β → γ) {a b : β} (p : x = y) (q : a = b) :
    f x a = f y b :=
  congr (congrArg f p) q

theorem commonLeft {x y z : α} (p : y = x) (q : y = z) : x = z :=
  p.symm.trans q

theorem commonRight {x y z : α} (p : x = y) (q : z = y) : x = z :=
  p.trans q.symm

theorem mapThen {x y : α} {z : β} (f : α → β) (p : x = y) (q : f y = z) :
    f x = z :=
  (congrArg f p).trans q

theorem thenMap {x y : α} {z : β} (f : α → β) (p : z = f x) (q : x = y) :
    z = f y :=
  p.trans (congrArg f q)

theorem chain {a b c d : α} (p : a = b) (q : b = c) (r : c = d) : a = d :=
  p.trans (q.trans r)

/-- Transport a binary relation across one or both of its arguments. -/
theorem leftBack {x y : α} (R : α → β → Prop) (p : x = y) (z : β) (h : R y z) :
    R x z :=
  p.symm ▸ h

theorem leftFwd {x y : α} (R : α → β → Prop) (p : x = y) (z : β) (h : R x z) :
    R y z :=
  p ▸ h

theorem bothBack {x y : α} (R : α → β → Prop) {z w : β} (p : x = y) (q : z = w)
    (h : R y w) : R x z :=
  p.symm ▸ q.symm ▸ h

theorem bothFwd {x y : α} (R : α → β → Prop) {z w : β} (p : x = y) (q : z = w)
    (h : R x z) : R y w :=
  p ▸ q ▸ h

end

/-- Compose adjacent congruences, or absorb a reversal into transitivity. -/
def fuse (e : Expr) : Expr := Id.run do
  let .const n us := e.getAppFn | return e
  if n == `Eq.trans && e.getAppNumArgs == 6 then
    let #[ty, x, y, z, p, q] := e.getAppArgs | unreachable!
    if p.isAppOfArity `Eq.symm 4 then
      return mkApp6 (mkConst ``commonLeft us) ty x y z p.appArg! q
    if q.isAppOfArity `Eq.symm 4 then
      return mkApp6 (mkConst ``commonRight us) ty x y z p q.appArg!
    -- A mapped equality determines two endpoints. Keep the original
    -- arguments to the map and derive both images inside the lemma.
    if p.isAppOfArity `congrArg 6 then
      let #[a, b, l, r, f, h] := p.getAppArgs | unreachable!
      return mkAppN (mkConst ``mapThen p.getAppFn.constLevels!) #[a, b, l, r, z, f, h, q]
    if q.isAppOfArity `congrArg 6 then
      let #[a, b, l, r, f, h] := q.getAppArgs | unreachable!
      return mkAppN (mkConst ``thenMap q.getAppFn.constLevels!) #[a, b, l, r, x, f, p, h]
    -- In a three-step calculation each intermediate point is needed only once.
    if q.isAppOfArity `Eq.trans 6 then
      let #[_, _, w, _, h, r] := q.getAppArgs | unreachable!
      return mkAppN (mkConst ``chain us) #[ty, x, y, w, z, p, h, r]
    if p.isAppOfArity `Eq.trans 6 then
      let #[_, _, w, _, h, r] := p.getAppArgs | unreachable!
      return mkAppN (mkConst ``chain us) #[ty, x, w, y, z, h, r, q]
  if n == `congrArg && e.getAppNumArgs == 6 && e.appArg!.isAppOfArity `congrArg 6 then
    let #[_, c, _, _, g, h] := e.getAppArgs | unreachable!
    let #[a, _, x, y, f, p] := h.getAppArgs | unreachable!
    let .const _ [u, _] := h.getAppFn | unreachable!
    -- Under the new binder, index zero denotes t in the map t ↦ g (f t).
    let body := mkApp (g.liftLooseBVars 0 1) (mkApp (f.liftLooseBVars 0 1) (mkBVar 0))
    let comp := mkLambda `t .default a body
    return mkApp6 (mkConst `congrArg [u, us[1]!]) a c x y comp p
  if (n == `congrFun' && e.getAppNumArgs == 6) || (n == `congr && e.getAppNumArgs == 8) then
    let args := e.getAppArgs
    -- Both congr and congrFun' take the equality of functions penultimately.
    let h := args[args.size - 2]!
    unless h.isAppOfArity `congrArg 6 do return e
    let #[a, _, x, y, f, p] := h.getAppArgs | unreachable!
    let .const _ [u, _] := h.getAppFn | unreachable!
    if n == `congrFun' then
      return mkAppN (mkConst ``mapLeft (u :: us)) #[a, args[0]!, args[1]!, x, y, f, p, args[5]!]
    return mkAppN (mkConst ``mapBoth (u :: us))
      #[a, args[0]!, args[1]!, x, y, f, args[4]!, args[5]!, p, args[7]!]
  return e

/-- A rewrite in a proposition is a substitution. In particular, a proof of
`P b` and an equality `a = b` give `P a` directly by `Eq.substr`. There is no
need to construct a proof of `P a = P b` first. -/
def transport (back : Bool) (a b h v : Expr) : Expr := Id.run do
  if h.isAppOfArity `Eq.refl 2 || a == b then return v
  if h.isAppOfArity `propext 3 then
    return mkApp4 (mkConst (if back then `Iff.mpr else `Iff.mp)) a b h.appArg! v
  -- The simplifier often changes one or both arguments of a relation.
  -- When the relation is equality itself, a reflexive endpoint disappears.
  if h.isAppOfArity ``mapLeft 8 then
    let .const _ [u, w, _] := h.getAppFn | unreachable!
    let #[ty, b, _, x, y, f, p, z] := h.getAppArgs | unreachable!
    if f.isAppOfArity `Eq 1 then
      let refl := v.isAppOfArity `Eq.refl 2
      if back then
        if refl then return p
        return mkApp6 (mkConst `Eq.trans [u]) ty x y z p v
      if refl then return mkApp4 (mkConst `Eq.symm [u]) ty x y p
      return mkApp6 (mkConst ``commonLeft [u]) ty y x z p v
    let c := if back then ``leftBack else ``leftFwd
    return mkAppN (mkConst c [u, w]) #[ty, b, x, y, f, p, z, v]
  if h.isAppOfArity ``mapBoth 10 then
    let .const _ [u, w, _] := h.getAppFn | unreachable!
    let #[ty, b, _, x, y, f, z, t, p, q] := h.getAppArgs | unreachable!
    if f.isAppOfArity `Eq 1 && v.isAppOfArity `Eq.refl 2 then
      if back then return mkApp6 (mkConst ``commonRight [u]) ty x y z p q
      return mkApp6 (mkConst ``commonLeft [u]) ty y x t p q
    let c := if back then ``bothBack else ``bothFwd
    return mkAppN (mkConst c [u, w]) #[ty, b, x, y, f, z, t, p, q, v]
  if h.isAppOfArity `congrArg 6 then
    let .const _ [u, _] := h.getAppFn | unreachable!
    let #[ty, _, x, y, f, p] := h.getAppArgs | unreachable!
    if f.isAppOfArity `Eq 2 then
      let refl := v.isAppOfArity `Eq.refl 2
      if back then
        if refl then return mkApp4 (mkConst `Eq.symm [u]) ty x y p
        return mkApp6 (mkConst ``commonRight [u]) ty f.appArg! y x v p
      if refl then return p
      return mkApp6 (mkConst `Eq.trans [u]) ty f.appArg! x y v p
    -- If f is (fun t => t = c) or (fun t => c = t), use transitivity.
    -- The constant side c must be independent of t. Leaving the lambda
    -- lowers the indices of its outer variables by one.
    if f.isLambda && f.bindingBody!.isAppOfArity `Eq 3 then
      let #[dom, l, r] := f.bindingBody!.getAppArgs | unreachable!
      let refl := v.isAppOfArity `Eq.refl 2
      let (m, n) := if back then (x, y) else (y, x)
      if l == mkBVar 0 && !r.hasLooseBVar 0 then
        let q := if back then p else mkApp4 (mkConst `Eq.symm [u]) ty x y p
        if refl then return q
        return mkApp6 (mkConst `Eq.trans [u]) ty m n (r.lowerLooseBVars 1 1) q v
      if r == mkBVar 0 && !l.hasLooseBVar 0 then
        let q := if back then mkApp4 (mkConst `Eq.symm [u]) ty x y p else p
        if refl then return q
        return mkApp6 (mkConst `Eq.trans [u]) ty (l.lowerLooseBVars 1 1) n m v q
      -- A rewrite followed by reflexivity proves a congruence. Retain
      -- only the changing side of the equation as the function.
      if refl && !dom.hasLooseBVar 0 && (!l.hasLooseBVar 0 || !r.hasLooseBVar 0) then
        let left := !r.hasLooseBVar 0
        let g := mkLambda `t .default ty (if left then l else r)
        let .const _ [w] := f.bindingBody!.getAppFn | unreachable!
        let (i, j, q) := if left == back then (x, y, p)
          else (y, x, mkApp4 (mkConst `Eq.symm [u]) ty x y p)
        return mkApp6 (mkConst `congrArg [u, w]) ty (dom.lowerLooseBVars 1 1) i j g q
    if back then return mkApp6 (mkConst `Eq.substr [u]) ty f y x p v
    return mkApp6 (mkConst `Eq.subst [u]) ty f x y p v
  return mkApp4 (mkConst (if back then `Eq.mpr else `Eq.mp) [.zero]) a b h v

/-- Strip the final conversion of a proposition to an equality with True. -/
def finishTrue (a h : Expr) : Expr := Id.run do
  if h.isAppOfArity `eq_true 2 then return h.appArg!
  if h.isAppOfArity `eq_self 2 then
    return mkApp2 (mkConst `Eq.refl h.getAppFn.constLevels!) h.appFn!.appArg! h.appArg!
  return mkApp2 (mkConst `of_eq_true) a h

/-- A simplifier proof of P usually ends with P = Q and Q = True.
Transport the proof of Q directly, including for a fused congruence. -/
def proveTrue (a h : Expr) : Expr := Id.run do
  if h.isAppOfArity `Eq.trans 6 then
    let #[_, _, b, _, p, q] := h.getAppArgs | unreachable!
    return transport true a b p (finishTrue b q)
  if h.isAppOfArity ``chain 8 then
    let #[_, _, b, c, _, p, q, r] := h.getAppArgs | unreachable!
    return transport true a b p (transport true b c q (finishTrue c r))
  if h.isAppOfArity ``mapThen 8 then
    let #[ty, b, x, y, _, f, p, q] := h.getAppArgs | unreachable!
    let eq := mkApp6 (mkConst `congrArg h.getAppFn.constLevels!) ty b x y f p
    return transport true a (mkApp f y) eq (finishTrue (mkApp f y) q)
  return finishTrue a h

/-- Cast a proof along each leg of a chain of proposition equalities.
Each leg can be simplified independently, e.g. by substituting a variable. -/
def through (back : Bool) (a b h v : Expr) : Expr := Id.run do
  if a == b then return v
  if h.isAppOfArity `Eq.symm 4 then return transport (!back) b a h.appArg! v
  if h.isAppOfArity `Eq.trans 6 || h.isAppOfArity ``commonLeft 6 ||
      h.isAppOfArity ``commonRight 6 then
    let #[_, _, c, _, p, q] := h.getAppArgs | unreachable!
    let left (r : Expr) := if h.isAppOf ``commonLeft then transport (!back) c a p r
      else transport back a c p r
    let right (r : Expr) := if h.isAppOf ``commonRight then transport (!back) b c q r
      else transport back c b q r
    return if back then left (right v) else right (left v)
  if h.isAppOfArity ``chain 8 then
    let #[_, _, c, d, _, p, q, r] := h.getAppArgs | unreachable!
    if back then return transport true a c p (transport true c d q (transport true d b r v))
    return transport false d b r (transport false c d q (transport false a c p v))
  return transport back a b h v

/-- Drop elaborator wrappers and contract common proof steps. -/
def tidy (e : Expr) : Expr := Id.run do
  let t := e.consumeMData
  let .const n us := t.getAppFn | return t
  if n == `rfl && t.isConst then return mkConst `Eq.refl us
  if n == `trivial && t.isConst then return mkConst `True.intro
  if n == `OfNat.ofNat && t.getAppNumArgs == 3 && t.appArg!.isAppOfArity `instOfNatNat 1 then
    return t.appArg!.appArg!
  if n == `of_eq_true && t.getAppNumArgs == 2 then
    return proveTrue t.appFn!.appArg! t.appArg!
  if n == `id && t.getAppNumArgs ≥ 2 then
    let args := t.getAppArgs
    return mkAppRange args[1]! 2 args.size args
  if (n == `Eq.mp || n == `Eq.mpr) && us == [.zero] && t.getAppNumArgs ≥ 4 then
    let v := t.getAppArgs
    let p := through (n == `Eq.mpr) v[0]! v[1]! v[2]! v[3]!
    return mkAppRange p 4 v.size v
  if (n == `Eq.mp || n == `Eq.mpr || n == `cast) && t.getAppNumArgs == 4 then
    let #[x, y, p, v] := t.getAppArgs | unreachable!
    if x == y || p.isAppOfArity `Eq.refl 2 then return v
  if (n == `Eq.ndrec || n == `Eq.ndrec_symm || n == `Eq.rec) && t.getAppNumArgs == 6 then
    let #[_, x, _, v, y, p] := t.getAppArgs | unreachable!
    if x == y || p.isAppOfArity `Eq.refl 2 then return v
  if (n == `Eq.subst || n == `Eq.substr) && t.getAppNumArgs == 6 then
    let #[ty, f, x, y, p, v] := t.getAppArgs | unreachable!
    if x == y || p.isAppOfArity `Eq.refl 2 then return v
    if p.isAppOfArity `Eq.symm 4 then
      let c := if n == `Eq.subst then `Eq.substr else `Eq.subst
      return mkApp6 (mkConst c us) ty f x y p.appArg! v
  if (n == `And.left || n == `And.right) && t.getAppNumArgs == 3 then
    if t.appArg!.isAppOfArity `And.intro 4 then
      return if n == `And.left then t.appArg!.appFn!.appArg! else t.appArg!.appArg!
  if (n == `Iff.mp || n == `Iff.mpr) && t.getAppNumArgs == 4 then
    let #[a, b, p, v] := t.getAppArgs | unreachable!
    if a == b then return v
    if p.isAppOfArity `Iff.intro 4 then
      return mkApp (if n == `Iff.mp then p.appFn!.appArg! else p.appArg!) v
    if p.isAppOfArity `iff_of_eq 3 then return through (n == `Iff.mpr) a b p.appArg! v
  if n == `iff_of_eq && t.getAppNumArgs == 3 && t.appArg!.isAppOfArity `propext 3 then
    return t.appArg!.appArg!
  if n == `propext && t.getAppNumArgs == 3 && t.appArg!.isAppOfArity `iff_of_eq 3 then
    return t.appArg!.appArg!
  if n == `congrArg && t.getAppNumArgs == 6 then
    let #[_, b, x, y, f, p] := t.getAppArgs | unreachable!
    if f.isLambda && f.bindingBody! == mkBVar 0 then return p
    if x == y || p.isAppOfArity `Eq.refl 2 then
      return mkApp2 (mkConst `Eq.refl [us[1]!]) b (mkApp f x)
  if n == `Eq.trans && t.getAppNumArgs == 6 then
    let #[ty, x, y, z, p, q] := t.getAppArgs | unreachable!
    if x == z then return mkApp2 (mkConst `Eq.refl us) ty x
    if x == y || p.isAppOfArity `Eq.refl 2 then return q
    if y == z || q.isAppOfArity `Eq.refl 2 then return p
  if n == `Eq.symm && t.getAppNumArgs == 4 then
    let p := t.appArg!
    if p.isAppOfArity `Eq.symm 4 then return p.appArg!
    if p.isAppOfArity `Eq.refl 2 then return p
  return t

def clean (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun t => return .done (fuse (tidy t)))

/-- Contract applications of explicit lambdas and remove redundant abstractions.
Before inserting lemmas we can also expand local lets. The depth bounds
limit growth when the same variable occurs many times. -/
def reduce (e : Expr) (expandLets : Bool) (depth : UInt32 := 100)
    (valueDepth : UInt32 := 32) : CoreM Expr := do
  Core.transform e (post := fun t => do
    let t := t.consumeMData
    let t := if expandLets && t.isLet && t.approxDepth ≤ depth &&
        t.letValue!.approxDepth ≤ valueDepth then t.letBody!.instantiate1 t.letValue! else t
    let t := if t.approxDepth ≤ 128 && t.isHeadBetaTarget then t.headBeta else t
    -- Reduction can expose adjacent equality steps that were separated
    -- by a local definition or by the application of a lemma.
    return .done (fuse (tidy (Meta.Sym.etaReduce t))))

/-- Count distinct subexpressions as a local heuristic. Each pass keeps the
old term in case of a tie. -/
def weight (e : Expr) : CoreM Nat := do
  let n ← IO.mkRef 0
  e.forEach fun _ => n.modify (· + 1)
  n.get

def smaller (a b : Expr) : CoreM Expr := do
  if a == b then return a
  return if (← weight b) < (← weight a) then b else a

abbrev Repl := Std.HashMap Name (List Name × Expr)

/-- Replace constants throughout an expression. A replacement may be a new
name or a closed term. Use the universe arguments from this occurrence. -/
def sub (e : Expr) (tab : Repl) : Expr :=
  e.replace fun
    | .const n lvls => do
      let (ps, v) ← tab[n]?
      return if ps.isEmpty then v else v.instantiateLevelParams ps lvls
    | _ => none

/-- Collect the declarations of the project, including this file. -/
def collect (env : Environment) : Store := Id.run do
  let mut store : Store := {}
  for m in env.header.moduleNames, md in env.header.moduleData do
    if m.getRoot == `OAI || #[`Factor, `Endgame, `Height, `ShortFLT].contains m then
      for c in md.constants do store := store.insert c.name c
  for (n, c) in env.constants.map₂ do store := store.insert n c
  return store

/-- Check each changed declaration under a fresh name or inline its value.
For several callers, permit only small proofs with no universe parameters.
Use a lower cap for definitions to limit the cost of definitional equality. -/
def build (src dest : Name) : CoreM Unit := do
  let p := collect (← getEnv)
  let some (.thmInfo _) := p[src]? | throwError "expected a theorem of this project"
  let order := arrange p src
  let mut tab : Repl := {}
  -- A lemma used by several callers can still have one shared body.
  -- Postpone these replacements until after reducing applications of
  -- lambdas. Otherwise each caller may specialize the entire proof.
  let mut shared : Repl := {}
  -- Apply these additional substitutions only at declaration boundaries.
  -- Their bodies thus do not change the earlier decisions about inlining
  -- and beta reduction. Each closed proof is still shared across its uses.
  let mut late : Repl := {}
  let mut lemmas : Nat := 0
  let mut defs : Nat := 0
  for n in order.sorted do
    if order.fixed.contains n then continue
    let c := p[n]!
    -- Earlier constants can also occur in a declaration's type, for
    -- example as arguments recording positivity or nonvanishing.
    let ty := sub (sub c.type tab) shared
    let uses := order.uses.getD n 0
    let single := uses == 1
    match c with
    | .thmInfo a =>
      let mut v ← clean a.value
      v ← smaller v (← reduce v true)
      -- Try a second pass through deeper lets before inserting any other lemmas.
      -- Keep the result only when the number of distinct subterms decreases.
      v ← smaller v (← reduce v true 240 72)
      v := sub v tab
      v ← smaller v (← reduce v false)
      if n != src && single && (← weight v) ≤ 12000 then
        tab := tab.insert n (c.levelParams, v)
      else
        v := sub v shared
        if n != src && !single && uses ≤ 12 && c.levelParams.isEmpty && (← weight v) ≤ 5000 then
          shared := shared.insert n ([], v)
        else
          v := sub v late
          let ty := sub ty late
          -- Limit the total amount of proof to recheck in the callers.
          if n != src && c.levelParams.isEmpty && uses * (← weight v) ≤ 50000 then
            late := late.insert n ([], v)
          else if v != a.value || ty != a.type || n == src then
            let name := if n == src then dest else dest ++ `lemmas ++ n
            addDecl <| .thmDecl { a with name, all := [name], type := ty, value := v }
            tab := tab.insert n (c.levelParams, mkConst name (c.levelParams.map Level.param))
            lemmas := lemmas + 1
    | .defnInfo a =>
      -- A definition can contain proofs, for instance the laws of a
      -- ring homomorphism. Simplify those proofs before substitution.
      let body ← smaller a.value (← reduce a.value true)
      let v := sub (sub body tab) shared
      let cheap := single && (← weight v) ≤ 800
      if cheap && !(`OAI.NumberTheory.Beal.Jets).isPrefixOf (privateToUserName n) then
        tab := tab.insert n (c.levelParams, v)
      else
        let v := sub v late
        let ty := sub ty late
        if v != a.value || ty != a.type then
          let name := dest ++ `defs ++ n
          addDecl <| .defnDecl { a with name, all := [name], type := ty, value := v }
          tab := tab.insert n (c.levelParams, mkConst name (c.levelParams.map Level.param))
          defs := defs + 1
    | _ => throwError "unexpected declaration {n}"
  unless (← getEnv).contains dest do throwError "result not generated"
  logInfo m!"Checked {lemmas} theorems and {defs} definitions."

open Lean.Elab.Command

elab "compact_proof " dest:ident " from " src:ident : command => do
  let f ← resolveGlobalConstNoOverload src
  let n := (← getCurrNamespace) ++ dest.getId
  liftCoreM <| build f n

end ShortFLT.Proofs
