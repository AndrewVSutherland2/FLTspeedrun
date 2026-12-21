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
  if h.isAppOfArity `congrArg 6 then
    let .const _ [u, _] := h.getAppFn | unreachable!
    let #[ty, _, x, y, f, p] := h.getAppArgs | unreachable!
    -- If f is (fun t => t = c) or (fun t => c = t), use transitivity.
    -- The constant side c must be independent of t. Leaving the lambda
    -- lowers the indices of its outer variables by one.
    if f.isLambda && f.bindingBody!.isAppOfArity `Eq 3 then
      let #[_, l, r] := f.bindingBody!.getAppArgs | unreachable!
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
    if back then return mkApp6 (mkConst `Eq.substr [u]) ty f y x p v
    return mkApp6 (mkConst `Eq.subst [u]) ty f x y p v
  return mkApp4 (mkConst (if back then `Eq.mpr else `Eq.mp) [.zero]) a b h v

/-- Drop elaborator wrappers and contract common proof steps. -/
def tidy (e : Expr) : Expr := Id.run do
  let t := e.consumeMData
  let .const n us := t.getAppFn | return t
  if n == `id && t.getAppNumArgs ≥ 2 then
    let args := t.getAppArgs
    return mkAppRange args[1]! 2 args.size args
  if (n == `Eq.mp || n == `Eq.mpr) && us == [.zero] && t.getAppNumArgs ≥ 4 then
    let v := t.getAppArgs
    let p := transport (n == `Eq.mpr) v[0]! v[1]! v[2]! v[3]!
    return mkAppRange p 4 v.size v
  if n == `congrArg && t.getAppNumArgs == 6 then
    let #[_, b, x, _, f, p] := t.getAppArgs | unreachable!
    if f.isLambda && f.bindingBody! == mkBVar 0 then return p
    if p.isAppOfArity `Eq.refl 2 then
      return mkApp2 (mkConst `Eq.refl [us[1]!]) b (mkApp f x)
  if n == `Eq.trans && t.getAppNumArgs == 6 then
    let #[ty, x, _, z, p, q] := t.getAppArgs | unreachable!
    if x == z then return mkApp2 (mkConst `Eq.refl us) ty x
    if p.isAppOfArity `Eq.refl 2 then return q
    if q.isAppOfArity `Eq.refl 2 then return p
  if n == `Eq.symm && t.getAppNumArgs == 4 then
    let p := t.appArg!
    if p.isAppOfArity `Eq.symm 4 then return p.appArg!
    if p.isAppOfArity `Eq.refl 2 then return p
  return t

theorem leftRev.{u,v} {α : Sort u} {β : Sort v} {x y : α} {z : β}
    (g : α → β) (p : x = y) (h : g x = z) : g y = z :=
  (congrArg g p).symm.trans h

theorem rightRev.{u,v} {α : Sort u} {β : Sort v} {x y : α} {z : β}
    (g : α → β) (p : y = x) (h : z = g x) : z = g y :=
  h.trans (congrArg g p).symm

/-- Keep the constant side of a rewritten equation outside the motive binder,
so it shares its de Bruijn indices with the caller. -/
def peel (e : Expr) : Expr := Id.run do
  let rev := e.isAppOfArity `Eq.substr 6
  unless rev || e.isAppOfArity `Eq.subst 6 do return e
  let #[a, f, x, y, p, h] := e.getAppArgs | unreachable!
  if x == y || p.isAppOfArity `Eq.refl 2 then return h
  let [u] := e.getAppFn.constLevels! | return e
  if p.isAppOfArity `Eq.symm 4 then
    let op := if rev then `Eq.subst else `Eq.substr
    return mkApp6 (mkConst op [u]) a f x y p.appArg! h
  unless f.isLambda do return e
  let body := f.bindingBody!
  unless body.isAppOfArity `Eq 3 do return e
  let #[b, l, r] := body.getAppArgs | unreachable!
  if b.hasLooseBVar 0 then return e
  let [v] := body.getAppFn.constLevels! | return e
  let b := b.lowerLooseBVars 1 1
  if !r.hasLooseBVar 0 && rev then
    let g := Meta.Sym.etaReduce (mkLambda `t .default a l)
    if h.isAppOfArity `Eq.refl 2 then
      return mkApp6 (mkConst `congrArg [u,v]) a b y x g p
    return mkAppN (mkConst ``mapThen [u,v]) #[a,b,y,x,r.lowerLooseBVars 1 1,g,p,h]
  if !l.hasLooseBVar 0 && !rev then
    let g := Meta.Sym.etaReduce (mkLambda `t .default a r)
    if h.isAppOfArity `Eq.refl 2 then
      return mkApp6 (mkConst `congrArg [u,v]) a b x y g p
    return mkAppN (mkConst ``thenMap [u,v]) #[a,b,x,y,l.lowerLooseBVars 1 1,g,h,p]
  if !r.hasLooseBVar 0 then
    let g := Meta.Sym.etaReduce (mkLambda `t .default a l)
    return mkAppN (mkConst ``leftRev [u,v]) #[a,b,x,y,r.lowerLooseBVars 1 1,g,p,h]
  if !l.hasLooseBVar 0 then
    let g := Meta.Sym.etaReduce (mkLambda `t .default a r)
    return mkAppN (mkConst ``rightRev [u,v]) #[a,b,x,y,l.lowerLooseBVars 1 1,g,p,h]
  return e

/-- Distribute a cast over an equality path before the postorder pass
contracts the path. The intermediate propositions can then drop out. -/
def splitCast (e : Expr) : CoreM TransformStep := do
  let back := e.isAppOfArity `Eq.mpr 4
  unless back || e.isAppOfArity `Eq.mp 4 do return .continue
  unless e.getAppFn.constLevels! == [.zero] do return .continue
  let #[a,b,h,v] := e.getAppArgs | unreachable!
  if h.isAppOfArity `Eq.trans 6 then
    let #[_,_,c,_,p,q] := h.getAppArgs | unreachable!
    let k := e.getAppFn
    if back then return .visit (mkApp4 k a c p (mkApp4 k c b q v))
    return .visit (mkApp4 k c b q (mkApp4 k a c p v))
  if h.isAppOfArity `Eq.symm 4 then
    let k := mkConst (if back then `Eq.mp else `Eq.mpr) [.zero]
    return .visit (mkApp4 k b a h.appArg! v)
  if back && h.isAppOfArity `eq_self 2 then
    return .visit (mkAppN (mkConst `Eq.refl h.getAppFn.constLevels!) h.getAppArgs)
  return .continue

theorem Eqtrans5mapLeft.{u,v,w} (a : Sort u) (b : Sort v) (c : Sort w) (f : a→b→c) (x : a) (y :
    a) (p : x=y) (t : b) (Z : c) (H : (f y t)=Z) : (f x t) = Z := (mapLeft f p t).trans H

theorem Eqtrans5mapBoth.{u,v,w} (a : Sort u) (b : Sort v) (c : Sort w) (f : a→b→c) (x : a) (y :
    a) (l : b) (r : b) (p : x=y) (q : l=r) (Z : c) (H : (f y r)=Z) : (f x l) = Z := (mapBoth f p
    q).trans H

theorem congrArg6Eqtrans.{u,i} (a : Sort u) (B : Sort i) (F : a→B) (x : a) (y : a) (z : a) (p :
    x=y) (q : y=z) : F (x) = F (z) := congrArg F (p.trans q)

theorem Eqmpr3mapLeft.{u,v} (a : Sort u) (b : Sort v) (f : a→b→Prop) (x : a) (y : a) (p : x=y)
    (t : b) (H : (f y t)) : (f x t) := Eq.mpr (mapLeft f p t) H

theorem congrArg6Eqsymm.{u,i} (a : Sort u) (B : Sort i) (F : a→B) (x : a) (y : a) (p : x=y) : F
    (y) = F (x) := congrArg F (p.symm)

theorem mapLeft7Eqtrans.{u,i,j} (a : Sort u) (B : Sort i) (C : Sort j) (F : a→B→C) (x : a) (y :
    a) (z : a) (p : x=y) (q : y=z) (Z : B) : F (x) Z = F (z) Z := mapLeft F (p.trans q) Z

theorem mapBoth9Eqtrans.{u,i,j} (a : Sort u) (B : Sort i) (C : Sort j) (F : a→B→C) (x : a) (y :
    a) (z : a) (p : x=y) (q : y=z) (Z : B) (W : B) (H : Z=W) : F (x) Z = F (z) W := mapBoth F
    (p.trans q) H

theorem mapBoth10Eqtrans.{u,i,j} (a : Sort u) (B : Sort i) (C : Sort j) (F : B→a→C) (x : a) (y :
    a) (z : a) (p : x=y) (q : y=z) (Z : B) (W : B) (H : Z=W) : F Z (x) = F W (z) := mapBoth F H
    (p.trans q)

theorem Eqtrans5congrFun'.{u,v} (a : Sort u) (b : Sort v) (f : a→b) (g : a→b) (p : f=g) (t : a)
    (Z : b) (H : (g t)=Z) : (f t) = Z := (congrFun' p t).trans H

theorem Eqmp3congrArg.{u} (a : Sort u) (f : a→Prop) (x : a) (y : a) (p : x=y) (H : (f x)) : (f
    y) := Eq.mp (congrArg f p) H

theorem Eqtrans5congrArg.{u,v} (a : Sort u) (b : Sort v) (f : a→b) (x : a) (y : a) (p : x=y) (Z
    : b) (H : (f y)=Z) : (f x) = Z := (congrArg f p).trans H

theorem mapLeft7mapLeft.{u,v,w,i,j} (a : Sort u) (b : Sort v) (c : Sort w) (B : Sort i) (C :
    Sort j) (f : a→b→c) (F : c→B→C) (x : a) (y : a) (p : x=y) (t : b) (Z : B) : F (f x t) Z = F
    (f y t) Z := mapLeft F (mapLeft f p t) Z

theorem mapBoth10congrArg.{u,v,i,j} (a : Sort u) (b : Sort v) (B : Sort i) (C : Sort j) (f :
    a→b) (F : B→b→C) (x : a) (y : a) (p : x=y) (Z : B) (W : B) (H : Z=W) : F Z (f x) = F W (f y)
    := mapBoth F H (congrArg f p)

theorem Eqmpr3mapBoth.{u,v} (a : Sort u) (b : Sort v) (f : a→b→Prop) (x : a) (y : a) (l : b) (r
    : b) (p : x=y) (q : l=r) (H : (f y r)) : (f x l) := Eq.mpr (mapBoth f p q) H

theorem congrArg6congrArg.{u,v,i} (a : Sort u) (b : Sort v) (B : Sort i) (f : a→b) (F : b→B) (x
    : a) (y : a) (p : x=y) : F (f x) = F (f y) := congrArg F (congrArg f p)

theorem mapLeft7mapThen.{u,v,i,j} (a : Sort u) (b : Sort v) (B : Sort i) (C : Sort j) (f : a→b)
    (F : b→B→C) (x : a) (y : a) (z : b) (p : x=y) (q : f y=z) (Z : B) : F (f x) Z = F (z) Z :=
    mapLeft F (mapThen f p q) Z

theorem Eqtrans6mapBoth.{u,v,w} (a : Sort u) (b : Sort v) (c : Sort w) (f : a→b→c) (x : a) (y :
    a) (l : b) (r : b) (p : x=y) (q : l=r) (Z : c) (H : Z=(f x l)) : Z = (f y r) := H.trans
    (mapBoth f p q)

theorem mapThen7Eqtrans.{u,i} (a : Sort u) (B : Sort i) (F : a→B) (x : a) (y : a) (z : a) (p :
    x=y) (q : y=z) (Z : B) (H : F (z)=Z) : F (x) = Z := mapThen F (p.trans q) H

theorem Eqtrans5congr.{u,v} (a : Sort u) (b : Sort v) (f : a→b) (g : a→b) (x : a) (y : a) (p :
    f=g) (q : x=y) (Z : b) (H : (g y)=Z) : (f x) = Z := (congr p q).trans H

theorem mapBoth9mapLeft.{u,v,w,i,j} (a : Sort u) (b : Sort v) (c : Sort w) (B : Sort i) (C :
    Sort j) (f : a→b→c) (F : c→B→C) (x : a) (y : a) (p : x=y) (t : b) (Z : B) (W : B) (H : Z=W)
    : F (f x t) Z = F (f y t) W := mapBoth F (mapLeft f p t) H

theorem mapBoth10mapLeft.{u,v,w,i,j} (a : Sort u) (b : Sort v) (c : Sort w) (B : Sort i) (C :
    Sort j) (f : a→b→c) (F : B→c→C) (x : a) (y : a) (p : x=y) (t : b) (Z : B) (W : B) (H : Z=W)
    : F Z (f x t) = F W (f y t) := mapBoth F H (mapLeft f p t)

theorem Eqtrans6mapLeft.{u,v,w} (a : Sort u) (b : Sort v) (c : Sort w) (f : a→b→c) (x : a) (y :
    a) (p : x=y) (t : b) (Z : c) (H : Z=(f x t)) : Z = (f y t) := H.trans (mapLeft f p t)

theorem mapLeft7mapBoth.{u,v,w,i,j} (a : Sort u) (b : Sort v) (c : Sort w) (B : Sort i) (C :
    Sort j) (f : a→b→c) (F : c→B→C) (x : a) (y : a) (l : b) (r : b) (p : x=y) (q : l=r) (Z : B)
    : F (f x l) Z = F (f y r) Z := mapLeft F (mapBoth f p q) Z

theorem mapBoth9mapBoth.{u,v,w,i,j} (a : Sort u) (b : Sort v) (c : Sort w) (B : Sort i) (C :
    Sort j) (f : a→b→c) (F : c→B→C) (x : a) (y : a) (l : b) (r : b) (p : x=y) (q : l=r) (Z : B)
    (W : B) (H : Z=W) : F (f x l) Z = F (f y r) W := mapBoth F (mapBoth f p q) H

theorem mapBoth9mapThen.{u,v,i,j} (a : Sort u) (b : Sort v) (B : Sort i) (C : Sort j) (f : a→b)
    (F : b→B→C) (x : a) (y : a) (z : b) (p : x=y) (q : f y=z) (Z : B) (W : B) (H : Z=W) : F (f
    x) Z = F (z) W := mapBoth F (mapThen f p q) H

theorem Eqtrans5mapThen.{u,v} (a : Sort u) (b : Sort v) (f : a→b) (x : a) (y : a) (z : b) (p :
    x=y) (q : f y=z) (Z : b) (H : (z)=Z) : (f x) = Z := (mapThen f p q).trans H

theorem Eqtrans6Eqtrans.{u} (a : Sort u) (x : a) (y : a) (z : a) (p : x=y) (q : y=z) (Z : a) (H
    : Z=(x)) : Z = (z) := H.trans (p.trans q)

theorem Eqtrans5Eqtrans.{u} (a : Sort u) (x : a) (y : a) (z : a) (p : x=y) (q : y=z) (Z : a) (H
    : (z)=Z) : (x) = Z := (p.trans q).trans H

theorem congrArg6mapLeft.{u,v,w,i} (a : Sort u) (b : Sort v) (c : Sort w) (B : Sort i) (f :
    a→b→c) (F : c→B) (x : a) (y : a) (p : x=y) (t : b) : F (f x t) = F (f y t) := congrArg F
    (mapLeft f p t)

theorem mapBoth10mapThen.{u,v,i,j} (a : Sort u) (b : Sort v) (B : Sort i) (C : Sort j) (f : a→b)
    (F : B→b→C) (x : a) (y : a) (z : b) (p : x=y) (q : f y=z) (Z : B) (W : B) (H : Z=W) : F Z (f
    x) = F W (z) := mapBoth F H (mapThen f p q)

theorem mapThen7mapThen.{u,v,i} (a : Sort u) (b : Sort v) (B : Sort i) (f : a→b) (F : b→B) (x :
    a) (y : a) (z : b) (p : x=y) (q : f y=z) (Z : B) (H : F (z)=Z) : F (f x) = Z := mapThen F
    (mapThen f p q) H

theorem mapBoth10mapBoth.{u,v,w,i,j} (a : Sort u) (b : Sort v) (c : Sort w) (B : Sort i) (C :
    Sort j) (f : a→b→c) (F : B→c→C) (x : a) (y : a) (l : b) (r : b) (p : x=y) (q : l=r) (Z : B)
    (W : B) (H : Z=W) : F Z (f x l) = F W (f y r) := mapBoth F H (mapBoth f p q)

theorem Eqtrans6mapThen.{u,v} (a : Sort u) (b : Sort v) (f : a→b) (x : a) (y : a) (z : b) (p :
    x=y) (q : f y=z) (Z : b) (H : Z=(f x)) : Z = (z) := H.trans (mapThen f p q)

theorem Eqmp3mapLeft.{u,v} (a : Sort u) (b : Sort v) (f : a→b→Prop) (x : a) (y : a) (p : x=y) (t
    : b) (H : (f x t)) : (f y t) := Eq.mp (mapLeft f p t) H

theorem mapBoth9chain.{u,i,j} (a : Sort u) (B : Sort i) (C : Sort j) (F : a→B→C) (x : a) (y : a)
    (z : a) (t : a) (p : x=y) (q : y=z) (r : z=t) (Z : B) (W : B) (H : Z=W) : F (x) Z = F (t) W
    := mapBoth F (chain p q r) H

theorem Eqmp3mapBoth.{u,v} (a : Sort u) (b : Sort v) (f : a→b→Prop) (x : a) (y : a) (l : b) (r :
    b) (p : x=y) (q : l=r) (H : (f x l)) : (f y r) := Eq.mp (mapBoth f p q) H

theorem mapLeft7chain.{u,i,j} (a : Sort u) (B : Sort i) (C : Sort j) (F : a→B→C) (x : a) (y : a)
    (z : a) (t : a) (p : x=y) (q : y=z) (r : z=t) (Z : B) : F (x) Z = F (t) Z := mapLeft F
    (chain p q r) Z

theorem mapLeft7thenMap.{u,v,i,j} (a : Sort u) (b : Sort v) (B : Sort i) (C : Sort j) (f : a→b)
    (F : b→B→C) (x : a) (y : a) (z : b) (p : z=f x) (q : x=y) (Z : B) : F (z) Z = F (f y) Z :=
    mapLeft F (thenMap f p q) Z

theorem Eqtrans6congrArg.{u,v} (a : Sort u) (b : Sort v) (f : a→b) (x : a) (y : a) (p : x=y) (Z
    : b) (H : Z=(f x)) : Z = (f y) := H.trans (congrArg f p)

theorem mapBoth9thenMap.{u,v,i,j} (a : Sort u) (b : Sort v) (B : Sort i) (C : Sort j) (f : a→b)
    (F : b→B→C) (x : a) (y : a) (z : b) (p : z=f x) (q : x=y) (Z : B) (W : B) (H : Z=W) : F (z)
    Z = F (f y) W := mapBoth F (thenMap f p q) H

theorem mapBoth10chain.{u,i,j} (a : Sort u) (B : Sort i) (C : Sort j) (F : B→a→C) (x : a) (y :
    a) (z : a) (t : a) (p : x=y) (q : y=z) (r : z=t) (Z : B) (W : B) (H : Z=W) : F Z (x) = F W
    (t) := mapBoth F H (chain p q r)

theorem Eqtrans6commonRight.{u} (a : Sort u) (x : a) (y : a) (z : a) (p : x=y) (q : z=y) (Z : a)
    (H : Z=(x)) : Z = (z) := H.trans (commonRight p q)

theorem mapLeft7Eqsymm.{u,i,j} (a : Sort u) (B : Sort i) (C : Sort j) (F : a→B→C) (x : a) (y :
    a) (p : x=y) (Z : B) : F (y) Z = F (x) Z := mapLeft F (p.symm) Z

theorem congrArg6congrFun'.{u,v,i} (a : Sort u) (b : Sort v) (B : Sort i) (f : a→b) (g : a→b) (F
    : b→B) (p : f=g) (t : a) : F (f t) = F (g t) := congrArg F (congrFun' p t)

theorem mapBoth10thenMap.{u,v,i,j} (a : Sort u) (b : Sort v) (B : Sort i) (C : Sort j) (f : a→b)
    (F : B→b→C) (x : a) (y : a) (z : b) (p : z=f x) (q : x=y) (Z : B) (W : B) (H : Z=W) : F Z
    (z) = F W (f y) := mapBoth F H (thenMap f p q)

theorem Eqtrans6congrFun'.{u,v} (a : Sort u) (b : Sort v) (f : a→b) (g : a→b) (p : f=g) (t : a)
    (Z : b) (H : Z=(f t)) : Z = (g t) := H.trans (congrFun' p t)

theorem mapThen7chain.{u,i} (a : Sort u) (B : Sort i) (F : a→B) (x : a) (y : a) (z : a) (t : a)
    (p : x=y) (q : y=z) (r : z=t) (Z : B) (H : F (t)=Z) : F (x) = Z := mapThen F (chain p q r) H

theorem congrArg6mapBoth.{u,v,w,i} (a : Sort u) (b : Sort v) (c : Sort w) (B : Sort i) (f :
    a→b→c) (F : c→B) (x : a) (y : a) (l : b) (r : b) (p : x=y) (q : l=r) : F (f x l) = F (f y r)
    := congrArg F (mapBoth f p q)

def pack (e : Expr) : Expr := Id.run do
  let .const n ls := e.getAppFn | return e
  if n == `Eq.trans && e.getAppNumArgs == 6 then
    let a := e.getAppArgs
    if a[4]!.isAppOfArity ``mapLeft 8 then
      let q := a[4]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels!
      return mkAppN (mkConst ``Eqtrans5mapLeft us)
        #[b[0]!, b[1]!, b[2]!, b[5]!, b[3]!, b[4]!, b[6]!, b[7]!, a[3]!, a[5]!]
    if a[4]!.isAppOfArity ``mapBoth 10 then
      let q := a[4]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels!
      return mkAppN (mkConst ``Eqtrans5mapBoth us)
        #[b[0]!, b[1]!, b[2]!, b[5]!, b[3]!, b[4]!, b[6]!, b[7]!, b[8]!, b[9]!, a[3]!, a[5]!]
    if a[4]!.isAppOfArity ``congrFun' 6 then
      let q := a[4]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels!
      return mkAppN (mkConst ``Eqtrans5congrFun' us)
        #[b[0]!, b[1]!, b[2]!, b[3]!, b[4]!, b[5]!, a[3]!, a[5]!]
    if a[4]!.isAppOfArity `congrArg 6 then
      let q := a[4]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels!
      return mkAppN (mkConst ``Eqtrans5congrArg us)
        #[b[0]!, b[1]!, b[4]!, b[2]!, b[3]!, b[5]!, a[3]!, a[5]!]
    if a[5]!.isAppOfArity ``mapBoth 10 then
      let q := a[5]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels!
      return mkAppN (mkConst ``Eqtrans6mapBoth us)
        #[b[0]!, b[1]!, b[2]!, b[5]!, b[3]!, b[4]!, b[6]!, b[7]!, b[8]!, b[9]!, a[1]!, a[4]!]
    if a[4]!.isAppOfArity ``congr 8 then
      let q := a[4]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels!
      return mkAppN (mkConst ``Eqtrans5congr us)
        #[b[0]!, b[1]!, b[2]!, b[3]!, b[4]!, b[5]!, b[6]!, b[7]!, a[3]!, a[5]!]
    if a[5]!.isAppOfArity ``mapLeft 8 then
      let q := a[5]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels!
      return mkAppN (mkConst ``Eqtrans6mapLeft us)
        #[b[0]!, b[1]!, b[2]!, b[5]!, b[3]!, b[4]!, b[6]!, b[7]!, a[1]!, a[4]!]
    if a[4]!.isAppOfArity ``mapThen 8 then
      let q := a[4]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels!
      return mkAppN (mkConst ``Eqtrans5mapThen us)
        #[b[0]!, b[1]!, b[5]!, b[2]!, b[3]!, b[4]!, b[6]!, b[7]!, a[3]!, a[5]!]
    if a[5]!.isAppOfArity `Eq.trans 6 then
      let q := a[5]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels!
      return mkAppN (mkConst ``Eqtrans6Eqtrans us)
        #[b[0]!, b[1]!, b[2]!, b[3]!, b[4]!, b[5]!, a[1]!, a[4]!]
    if a[4]!.isAppOfArity `Eq.trans 6 then
      let q := a[4]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels!
      return mkAppN (mkConst ``Eqtrans5Eqtrans us)
        #[b[0]!, b[1]!, b[2]!, b[3]!, b[4]!, b[5]!, a[3]!, a[5]!]
    if a[5]!.isAppOfArity ``mapThen 8 then
      let q := a[5]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels!
      return mkAppN (mkConst ``Eqtrans6mapThen us)
        #[b[0]!, b[1]!, b[5]!, b[2]!, b[3]!, b[4]!, b[6]!, b[7]!, a[1]!, a[4]!]
    if a[5]!.isAppOfArity `congrArg 6 then
      let q := a[5]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels!
      return mkAppN (mkConst ``Eqtrans6congrArg us)
        #[b[0]!, b[1]!, b[4]!, b[2]!, b[3]!, b[5]!, a[1]!, a[4]!]
    if a[5]!.isAppOfArity ``commonRight 6 then
      let q := a[5]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels!
      return mkAppN (mkConst ``Eqtrans6commonRight us)
        #[b[0]!, b[1]!, b[2]!, b[3]!, b[4]!, b[5]!, a[1]!, a[4]!]
    if a[5]!.isAppOfArity ``congrFun' 6 then
      let q := a[5]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels!
      return mkAppN (mkConst ``Eqtrans6congrFun' us)
        #[b[0]!, b[1]!, b[2]!, b[3]!, b[4]!, b[5]!, a[1]!, a[4]!]
  if n == `congrArg && e.getAppNumArgs == 6 then
    let a := e.getAppArgs
    if a[5]!.isAppOfArity `Eq.trans 6 then
      let q := a[5]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!]
      return mkAppN (mkConst ``congrArg6Eqtrans us)
        #[b[0]!, a[1]!, a[4]!, b[1]!, b[2]!, b[3]!, b[4]!, b[5]!]
    if a[5]!.isAppOfArity `Eq.symm 4 then
      let q := a[5]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!]
      return mkAppN (mkConst ``congrArg6Eqsymm us)
        #[b[0]!, a[1]!, a[4]!, b[1]!, b[2]!, b[3]!]
    if a[5]!.isAppOfArity `congrArg 6 then
      let q := a[5]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!]
      return mkAppN (mkConst ``congrArg6congrArg us)
        #[b[0]!, b[1]!, a[1]!, b[4]!, a[4]!, b[2]!, b[3]!, b[5]!]
    if a[5]!.isAppOfArity ``mapLeft 8 then
      let q := a[5]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!]
      return mkAppN (mkConst ``congrArg6mapLeft us)
        #[b[0]!, b[1]!, b[2]!, a[1]!, b[5]!, a[4]!, b[3]!, b[4]!, b[6]!, b[7]!]
    if a[5]!.isAppOfArity ``congrFun' 6 then
      let q := a[5]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!]
      return mkAppN (mkConst ``congrArg6congrFun' us)
        #[b[0]!, b[1]!, a[1]!, b[2]!, b[3]!, a[4]!, b[4]!, b[5]!]
    if a[5]!.isAppOfArity ``mapBoth 10 then
      let q := a[5]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!]
      return mkAppN (mkConst ``congrArg6mapBoth us)
        #[b[0]!, b[1]!, b[2]!, a[1]!, b[5]!, a[4]!, b[3]!, b[4]!, b[6]!, b[7]!, b[8]!, b[9]!]
  if n == `Eq.mpr && e.getAppNumArgs == 4 && ls == [.zero] then
    let a := e.getAppArgs
    if a[2]!.isAppOfArity ``mapLeft 8 then
      let q := a[2]!
      let b := q.getAppArgs
      let us := (q.getAppFn.constLevels!.dropLast)
      return mkAppN (mkConst ``Eqmpr3mapLeft us)
        #[b[0]!, b[1]!, b[5]!, b[3]!, b[4]!, b[6]!, b[7]!, a[3]!]
    if a[2]!.isAppOfArity ``mapBoth 10 then
      let q := a[2]!
      let b := q.getAppArgs
      let us := (q.getAppFn.constLevels!.dropLast)
      return mkAppN (mkConst ``Eqmpr3mapBoth us)
        #[b[0]!, b[1]!, b[5]!, b[3]!, b[4]!, b[6]!, b[7]!, b[8]!, b[9]!, a[3]!]
  if n == ``mapLeft && e.getAppNumArgs == 8 then
    let a := e.getAppArgs
    if a[6]!.isAppOfArity `Eq.trans 6 then
      let q := a[6]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!, ls[2]!]
      return mkAppN (mkConst ``mapLeft7Eqtrans us)
        #[b[0]!, a[1]!, a[2]!, a[5]!, b[1]!, b[2]!, b[3]!, b[4]!, b[5]!, a[7]!]
    if a[6]!.isAppOfArity ``mapLeft 8 then
      let q := a[6]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!, ls[2]!]
      return mkAppN (mkConst ``mapLeft7mapLeft us)
        #[b[0]!, b[1]!, b[2]!, a[1]!, a[2]!, b[5]!, a[5]!, b[3]!, b[4]!, b[6]!, b[7]!, a[7]!]
    if a[6]!.isAppOfArity ``mapThen 8 then
      let q := a[6]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!, ls[2]!]
      return mkAppN (mkConst ``mapLeft7mapThen us)
        #[b[0]!, b[1]!, a[1]!, a[2]!, b[5]!, a[5]!, b[2]!, b[3]!, b[4]!, b[6]!, b[7]!, a[7]!]
    if a[6]!.isAppOfArity ``mapBoth 10 then
      let q := a[6]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!, ls[2]!]
      return mkAppN (mkConst ``mapLeft7mapBoth us)
        #[b[0]!, b[1]!, b[2]!, a[1]!, a[2]!, b[5]!, a[5]!, b[3]!, b[4]!, b[6]!, b[7]!, b[8]!,
          b[9]!, a[7]!]
    if a[6]!.isAppOfArity ``chain 8 then
      let q := a[6]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!, ls[2]!]
      return mkAppN (mkConst ``mapLeft7chain us)
        #[b[0]!, a[1]!, a[2]!, a[5]!, b[1]!, b[2]!, b[3]!, b[4]!, b[5]!, b[6]!, b[7]!, a[7]!]
    if a[6]!.isAppOfArity ``thenMap 8 then
      let q := a[6]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!, ls[2]!]
      return mkAppN (mkConst ``mapLeft7thenMap us)
        #[b[0]!, b[1]!, a[1]!, a[2]!, b[5]!, a[5]!, b[2]!, b[3]!, b[4]!, b[6]!, b[7]!, a[7]!]
    if a[6]!.isAppOfArity `Eq.symm 4 then
      let q := a[6]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!, ls[2]!]
      return mkAppN (mkConst ``mapLeft7Eqsymm us)
        #[b[0]!, a[1]!, a[2]!, a[5]!, b[1]!, b[2]!, b[3]!, a[7]!]
  if n == ``mapBoth && e.getAppNumArgs == 10 then
    let a := e.getAppArgs
    if a[8]!.isAppOfArity `Eq.trans 6 then
      let q := a[8]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!, ls[2]!]
      return mkAppN (mkConst ``mapBoth9Eqtrans us)
        #[b[0]!, a[1]!, a[2]!, a[5]!, b[1]!, b[2]!, b[3]!, b[4]!, b[5]!, a[6]!, a[7]!, a[9]!]
    if a[9]!.isAppOfArity `Eq.trans 6 then
      let q := a[9]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[0]!, ls[2]!]
      return mkAppN (mkConst ``mapBoth10Eqtrans us)
        #[b[0]!, a[0]!, a[2]!, a[5]!, b[1]!, b[2]!, b[3]!, b[4]!, b[5]!, a[3]!, a[4]!, a[8]!]
    if a[9]!.isAppOfArity `congrArg 6 then
      let q := a[9]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[0]!, ls[2]!]
      return mkAppN (mkConst ``mapBoth10congrArg us)
        #[b[0]!, b[1]!, a[0]!, a[2]!, b[4]!, a[5]!, b[2]!, b[3]!, b[5]!, a[3]!, a[4]!, a[8]!]
    if a[8]!.isAppOfArity ``mapLeft 8 then
      let q := a[8]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!, ls[2]!]
      return mkAppN (mkConst ``mapBoth9mapLeft us)
        #[b[0]!, b[1]!, b[2]!, a[1]!, a[2]!, b[5]!, a[5]!, b[3]!, b[4]!, b[6]!, b[7]!, a[6]!,
          a[7]!, a[9]!]
    if a[9]!.isAppOfArity ``mapLeft 8 then
      let q := a[9]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[0]!, ls[2]!]
      return mkAppN (mkConst ``mapBoth10mapLeft us)
        #[b[0]!, b[1]!, b[2]!, a[0]!, a[2]!, b[5]!, a[5]!, b[3]!, b[4]!, b[6]!, b[7]!, a[3]!,
          a[4]!, a[8]!]
    if a[8]!.isAppOfArity ``mapBoth 10 then
      let q := a[8]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!, ls[2]!]
      return mkAppN (mkConst ``mapBoth9mapBoth us)
        #[b[0]!, b[1]!, b[2]!, a[1]!, a[2]!, b[5]!, a[5]!, b[3]!, b[4]!, b[6]!, b[7]!, b[8]!,
          b[9]!, a[6]!, a[7]!, a[9]!]
    if a[8]!.isAppOfArity ``mapThen 8 then
      let q := a[8]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!, ls[2]!]
      return mkAppN (mkConst ``mapBoth9mapThen us)
        #[b[0]!, b[1]!, a[1]!, a[2]!, b[5]!, a[5]!, b[2]!, b[3]!, b[4]!, b[6]!, b[7]!, a[6]!,
          a[7]!, a[9]!]
    if a[9]!.isAppOfArity ``mapThen 8 then
      let q := a[9]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[0]!, ls[2]!]
      return mkAppN (mkConst ``mapBoth10mapThen us)
        #[b[0]!, b[1]!, a[0]!, a[2]!, b[5]!, a[5]!, b[2]!, b[3]!, b[4]!, b[6]!, b[7]!, a[3]!,
          a[4]!, a[8]!]
    if a[9]!.isAppOfArity ``mapBoth 10 then
      let q := a[9]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[0]!, ls[2]!]
      return mkAppN (mkConst ``mapBoth10mapBoth us)
        #[b[0]!, b[1]!, b[2]!, a[0]!, a[2]!, b[5]!, a[5]!, b[3]!, b[4]!, b[6]!, b[7]!, b[8]!,
          b[9]!, a[3]!, a[4]!, a[8]!]
    if a[8]!.isAppOfArity ``chain 8 then
      let q := a[8]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!, ls[2]!]
      return mkAppN (mkConst ``mapBoth9chain us)
        #[b[0]!, a[1]!, a[2]!, a[5]!, b[1]!, b[2]!, b[3]!, b[4]!, b[5]!, b[6]!, b[7]!, a[6]!,
          a[7]!, a[9]!]
    if a[8]!.isAppOfArity ``thenMap 8 then
      let q := a[8]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!, ls[2]!]
      return mkAppN (mkConst ``mapBoth9thenMap us)
        #[b[0]!, b[1]!, a[1]!, a[2]!, b[5]!, a[5]!, b[2]!, b[3]!, b[4]!, b[6]!, b[7]!, a[6]!,
          a[7]!, a[9]!]
    if a[9]!.isAppOfArity ``chain 8 then
      let q := a[9]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[0]!, ls[2]!]
      return mkAppN (mkConst ``mapBoth10chain us)
        #[b[0]!, a[0]!, a[2]!, a[5]!, b[1]!, b[2]!, b[3]!, b[4]!, b[5]!, b[6]!, b[7]!, a[3]!,
          a[4]!, a[8]!]
    if a[9]!.isAppOfArity ``thenMap 8 then
      let q := a[9]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[0]!, ls[2]!]
      return mkAppN (mkConst ``mapBoth10thenMap us)
        #[b[0]!, b[1]!, a[0]!, a[2]!, b[5]!, a[5]!, b[2]!, b[3]!, b[4]!, b[6]!, b[7]!, a[3]!,
          a[4]!, a[8]!]
  if n == `Eq.mp && e.getAppNumArgs == 4 && ls == [.zero] then
    let a := e.getAppArgs
    if a[2]!.isAppOfArity `congrArg 6 then
      let q := a[2]!
      let b := q.getAppArgs
      let us := (q.getAppFn.constLevels!.dropLast)
      return mkAppN (mkConst ``Eqmp3congrArg us)
        #[b[0]!, b[4]!, b[2]!, b[3]!, b[5]!, a[3]!]
    if a[2]!.isAppOfArity ``mapLeft 8 then
      let q := a[2]!
      let b := q.getAppArgs
      let us := (q.getAppFn.constLevels!.dropLast)
      return mkAppN (mkConst ``Eqmp3mapLeft us)
        #[b[0]!, b[1]!, b[5]!, b[3]!, b[4]!, b[6]!, b[7]!, a[3]!]
    if a[2]!.isAppOfArity ``mapBoth 10 then
      let q := a[2]!
      let b := q.getAppArgs
      let us := (q.getAppFn.constLevels!.dropLast)
      return mkAppN (mkConst ``Eqmp3mapBoth us)
        #[b[0]!, b[1]!, b[5]!, b[3]!, b[4]!, b[6]!, b[7]!, b[8]!, b[9]!, a[3]!]
  if n == ``mapThen && e.getAppNumArgs == 8 then
    let a := e.getAppArgs
    if a[6]!.isAppOfArity `Eq.trans 6 then
      let q := a[6]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!]
      return mkAppN (mkConst ``mapThen7Eqtrans us)
        #[b[0]!, a[1]!, a[5]!, b[1]!, b[2]!, b[3]!, b[4]!, b[5]!, a[4]!, a[7]!]
    if a[6]!.isAppOfArity ``mapThen 8 then
      let q := a[6]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!]
      return mkAppN (mkConst ``mapThen7mapThen us)
        #[b[0]!, b[1]!, a[1]!, b[5]!, a[5]!, b[2]!, b[3]!, b[4]!, b[6]!, b[7]!, a[4]!, a[7]!]
    if a[6]!.isAppOfArity ``chain 8 then
      let q := a[6]!
      let b := q.getAppArgs
      let us := q.getAppFn.constLevels! ++ [ls[1]!]
      return mkAppN (mkConst ``mapThen7chain us)
        #[b[0]!, a[1]!, a[5]!, b[1]!, b[2]!, b[3]!, b[4]!, b[5]!, b[6]!, b[7]!, a[4]!, a[7]!]
  return e

def clean (e : Expr) : CoreM Expr :=
  Core.transform e (pre := splitCast) (post := fun t => return .done (peel (fuse (tidy t))))

/-- Contract applications of explicit lambdas and remove redundant abstractions.
On the first pass we can also expand local lets. The depth bounds limit the
growth of intermediate terms when the same variable occurs many times. -/
def reduce (e : Expr) (expandLets : Bool) : CoreM Expr := do
  Core.transform e (post := fun t => do
    let t := t.consumeMData
    let t := if expandLets && t.isLet && t.approxDepth ≤ 280 &&
        t.letValue!.approxDepth ≤ 80 then t.letBody!.instantiate1 t.letValue! else t
    let t := if t.approxDepth ≤ 128 && t.isHeadBetaTarget then t.headBeta else t
    -- Reduction can expose adjacent equality steps that were separated
    -- by a local definition or by the application of a lemma.
    return .done (peel (fuse (tidy (Meta.Sym.etaReduce t)))))

/-- Count distinct subexpressions as a local heuristic. Each pass keeps the
old term in case of a tie. -/
def weight (e : Expr) : CoreM Nat := do
  let n ← IO.mkRef 0
  e.forEach fun t => n.modify (· + match t with
    | .app .. | .lam .. | .forallE .. => 9
    | .bvar .. | .sort .. => 5
    | .const _ us => 9 + 4 * us.length
    | .letE .. | .proj .. => 13
    | .lit (.natVal _) => 6
    | .lit (.strVal s) => 5 + s.utf8ByteSize
    | _ => 0)
  n.get

def smaller (a b : Expr) : CoreM Expr := do
  if a == b then return a
  return if (← weight b) < (← weight a) then b else a

/-- Open a block of local bindings in one substitution into its continuation.
The values are indexed in source order. Avoid specializing applications here. -/
def openBlocks (e : Expr) : CoreM Expr :=
  Core.transform e (pre := fun t => do
    if !t.isLet || t.approxDepth > 512 then return .continue
    let mut rest := t
    let mut values := #[]
    while rest.isLet && values.size < 64 do
      let v := rest.letValue!.instantiateRev values
      if v.approxDepth > 160 then break
      values := values.push v
      rest := rest.letBody!
    if values.isEmpty then return .continue
    return .visit (rest.instantiateRev values))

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


/-! ## Templates

An open subterm that occurs with different bound variables cannot be shared.
We abstract such a subterm over its free variables (and those its binder types
need) into a closed lambda, and apply it to the variables. The applied lambda
reduces to the original subterm by beta, and every occurrence shares the same
closed lambda. We choose a template when the nodes that would disappear
outweigh the new applications. -/
namespace Templ


def nodeCost : Expr → Nat
  | .app .. | .lam .. | .forallE .. => 9
  | .bvar .. | .sort .. => 5
  | .const _ us => 9 + 4 * us.length
  | .letE .. | .proj .. => 13
  | .lit (.natVal _) => 6
  | .lit (.strVal s) => 5 + s.utf8ByteSize
  | _ => 0

/-- Cost of the nodes of `e` that have loose bound variables (open part). -/
partial def openCost (e : Expr) : Nat := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut st := [e]
  let mut c := 0
  while true do
    match st with
    | [] => break
    | x :: rest =>
      st := rest
      if !x.hasLooseBVars || seen.contains x then continue
      seen := seen.insert x
      c := c + nodeCost x
      match x with
      | .app f a => st := f :: a :: st
      | .lam _ t b _ | .forallE _ t b _ => st := t :: b :: st
      | .letE _ t v b _ => st := t :: v :: b :: st
      | .proj _ _ b | .mdata _ b => st := b :: st
      | _ => pure ()
  return c

partial def dagCostT (es : Array Expr) : Nat := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut st := es.toList
  let mut c := 0
  while true do
    match st with
    | [] => break
    | x :: rest =>
      st := rest
      if seen.contains x then continue
      seen := seen.insert x
      c := c + nodeCost x
      match x with
      | .app f a => st := f :: a :: st
      | .lam _ t b _ | .forallE _ t b _ => st := t :: b :: st
      | .letE _ t v b _ => st := t :: v :: b :: st
      | .proj _ _ b | .mdata _ b => st := b :: st
      | _ => pure ()
  return c

/-- Loose bound variables of `e`, as indices relative to `e`. -/
def looseSet (e : Expr) : Array Nat := Id.run do
  let n := e.looseBVarRange
  let mut out := #[]
  for i in [:n] do
    if e.hasLooseBVar i then out := out.push i
  return out

/-- Context entry: binder type (relative to its own position) and whether it is a let. -/
abbrev Ctx := List (Expr × Bool)   -- head = innermost (bvar 0)

/-- Build the closed template of `s` in context `ctx`, with its argument indices
(outermost first). `none` if a free variable is let-bound or out of context. -/
def template (s : Expr) (ctx : Ctx) : Option (Expr × Array Nat) := Id.run do
  let mut vs : Std.HashSet Nat := {}
  let mut todo := (looseSet s).toList
  while true do
    match todo with
    | [] => break
    | i :: rest =>
      todo := rest
      if vs.contains i then continue
      let some (ty, isLet) := ctx[i]? | return none
      if isLet then return none
      vs := vs.insert i
      for j in looseSet ty do todo := (i + 1 + j) :: todo
  let order := (vs.toArray.qsort (· > ·))      -- outermost first
  let f := order.size
  let mut pos : Std.HashMap Nat Nat := {}
  for k in [:f] do pos := pos.insert order[k]! k
  -- binder types
  let mut tys : Array Expr := #[]
  for k in [:f] do
    let v := order[k]!
    let (ty, _) := ctx[v]!
    let r := ty.looseBVarRange
    let args := (List.range r).toArray.map fun j =>
      match pos[v + 1 + j]? with
      | some m => mkBVar (k - 1 - m)
      | none => mkBVar 0
    tys := tys.push (ty.instantiate args)
  let r := s.looseBVarRange
  let args := (List.range r).toArray.map fun i =>
    match pos[i]? with
    | some m => mkBVar (f - 1 - m)
    | none => mkBVar 0
  let mut body := s.instantiate args
  for k' in [:f] do
    let k := f - 1 - k'
    body := mkLambda (Name.mkSimple s!"x{k}") .default tys[k]! body
  return some (body, order)

structure Cfg where
  minDepth : Nat := 3
  maxDepth : Nat := 24
  minOpen : Nat := 60
  minSave : Int := 0

def candidate (cfg : Cfg) (e : Expr) : Bool :=
  e.hasLooseBVars && e.approxDepth.toNat ≥ cfg.minDepth && e.approxDepth.toNat ≤ cfg.maxDepth &&
    !e.isBVar && !e.getAppFn.isLambda

/-- Pass 1: collect distinct members of each template. -/
partial def count (cfg : Cfg) (root : Expr) : Std.HashMap Expr (Array Expr × Nat) := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut groups : Std.HashMap Expr (Array Expr × Nat) := {}
  let mut st : List (Expr × Ctx) := [(root, [])]
  while true do
    match st with
    | [] => break
    | (e, ctx) :: rest =>
      st := rest
      if seen.contains e then continue
      seen := seen.insert e
      if candidate cfg e then
        if let some (t, order) := template e ctx then
          match groups[t]? with
          | some (ms, f) => groups := groups.insert t (ms.push e, f)
          | none => groups := groups.insert t (#[e], order.size)
      match e with
      | .app f a => st := (f, ctx) :: (a, ctx) :: st
      | .lam _ t b _ | .forallE _ t b _ =>
        st := (t, ctx) :: (b, (t, false) :: ctx) :: st
      | .letE _ t v b _ =>
        st := (t, ctx) :: (v, ctx) :: (b, (t, true) :: ctx) :: st
      | .proj _ _ b | .mdata _ b => st := (b, ctx) :: st
      | _ => pure ()
  return groups

def children : Expr → List Expr
  | .app f a => [f, a]
  | .lam _ t b _ | .forallE _ t b _ => [t, b]
  | .letE _ t v b _ => [t, v, b]
  | .proj _ _ b | .mdata _ b => [b]
  | _ => []

/-- In-degree of every distinct node (number of distinct parents). -/
partial def indegrees (root : Expr) : Std.HashMap Expr Nat := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut deg : Std.HashMap Expr Nat := {}
  let mut st := [root]
  while true do
    match st with
    | [] => break
    | x :: rest =>
      st := rest
      if seen.contains x then continue
      seen := seen.insert x
      for c in children x do
        deg := deg.insert c (deg.getD c 0 + 1)
        st := c :: st
  return deg

/-- Cost of the nodes that disappear when every member is replaced. -/
partial def removedCost (deg : Std.HashMap Expr Nat) (ms : Array Expr) : Nat := Id.run do
  let mut removed : Std.HashSet Expr := {}
  let mut hits : Std.HashMap Expr Nat := {}
  let mut st := ms.toList
  let mut c := 0
  for m in ms do removed := removed.insert m
  c := ms.foldl (fun a m => a + nodeCost m) 0
  while true do
    match st with
    | [] => break
    | x :: rest =>
      st := rest
      for ch in children x do
        if removed.contains ch then continue
        let h := hits.getD ch 0 + 1
        hits := hits.insert ch h
        if h ≥ deg.getD ch 0 then
          removed := removed.insert ch
          c := c + nodeCost ch
          st := ch :: st
  return c

def choose (cfg : Cfg) (deg : Std.HashMap Expr Nat)
    (groups : Std.HashMap Expr (Array Expr × Nat)) :
    Std.HashSet Expr × Int := Id.run do
  let mut out : Std.HashSet Expr := {}
  let mut tot : Int := 0
  for (t, (ms, f)) in groups.toList do
    if ms.size < 2 then continue
    let c := openCost t.getLambdaBody
    if c < cfg.minOpen then continue
    let u := removedCost deg ms
    let sav : Int := (u : Int) - c - ms.size * (9 * f + 5) - 9 * f - 30
    if sav > cfg.minSave then
      out := out.insert t
      tot := tot + sav
  return (out, tot)

structure RS where
  memo : Std.HashMap (Expr × Nat) Expr := {}
  next : Nat := 1
  tmemo : Std.HashMap Expr Expr := {}

abbrev RM := StateM RS

/-- Pass 2: rebuild, replacing chosen occurrences by applied templates.
`cid` identifies the context; closed terms are memoized independently of it. -/
partial def rebuild (cfg : Cfg) (chosen : Std.HashSet Expr) (e : Expr) (ctx : Ctx) (cid : Nat)
    (forbid : Option Expr) : RM Expr := do
  let key := (e, if e.hasLooseBVars then cid else 0)
  if forbid.isNone then
    if let some r := (← get).memo[key]? then return r
  let r ← go
  if forbid.isNone then modify fun s => { s with memo := s.memo.insert key r }
  return r
where
  fresh : RM Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })
  go : RM Expr := do
    if candidate cfg e then
      if let some (t, order) := template e ctx then
        if chosen.contains t && forbid != some t then
          let t' ← match (← get).tmemo[t]? with
            | some r => pure r
            | none => do
              let r ← rebuildTempl t order.size [] t
              modify fun s => { s with tmemo := s.tmemo.insert t r }
              pure r
          return mkAppN t' (order.map mkBVar)
    match e with
    | .app f a =>
      return e.updateApp! (← rebuild cfg chosen f ctx cid none)
        (← rebuild cfg chosen a ctx cid none)
    | .lam _ t b _ =>
      let c ← fresh
      return e.updateLambdaE! (← rebuild cfg chosen t ctx cid none)
        (← rebuild cfg chosen b ((t, false) :: ctx) c none)
    | .forallE _ t b _ =>
      let c ← fresh
      return e.updateForallE! (← rebuild cfg chosen t ctx cid none)
        (← rebuild cfg chosen b ((t, false) :: ctx) c none)
    | .letE _ t v b _ =>
      let c ← fresh
      return e.updateLetE! (← rebuild cfg chosen t ctx cid none)
        (← rebuild cfg chosen v ctx cid none)
        (← rebuild cfg chosen b ((t, true) :: ctx) c none)
    | .proj _ _ b => return e.updateProj! (← rebuild cfg chosen b ctx cid none)
    | .mdata _ b => rebuild cfg chosen b ctx cid none
    | _ => return e
  rebuildTempl (t : Expr) (n : Nat) (ctx : Ctx) (self : Expr) : RM Expr := do
    match n, t with
    | 0, body => rebuild cfg chosen body ctx (← fresh) (some self)
    | n + 1, .lam nm ty b bi =>
      let ty' ← rebuild cfg chosen ty ctx (← fresh) none
      let b' ← rebuildTempl b n ((ty, false) :: ctx) self
      return .lam nm ty' b' bi
    | _, _ => return t


/-- One round: abstract repeated open subterms into shared closed templates. -/
def round (cfg : Cfg) (v : Expr) : Expr :=
  let g := count cfg v
  let deg := indegrees v
  let (ch, _) := choose cfg deg g
  ((rebuild cfg ch v [] 0 none).run {}).1

def templatize (v : Expr) : Expr :=
  let cfg : Cfg := { maxDepth := 48, minSave := 0, minOpen := 30 }
  round cfg (round cfg v)

end Templ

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
      if v.approxDepth ≤ 700 then
        v ← smaller v (← openBlocks v)
      v ← Core.transform v (pre := fun t => return .continue (some (pack t)))
      v := sub v tab
      v ← smaller v (← reduce v false)
      if n != src && single && (← weight v) ≤ 12000 then
        tab := tab.insert n (c.levelParams, v)
      else
        v := sub v shared
        if n != src && c.levelParams.isEmpty && uses ≤ 96 then
          shared := shared.insert n ([], v)
        else if v != a.value || ty != a.type || n == src then
          let name := if n == src then dest else dest ++ `lemmas ++ n
          if n == src then v := Templ.templatize v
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
      else if c.levelParams.isEmpty && uses ≤ 24 &&
          !(`OAI.NumberTheory.Beal.Jets).isPrefixOf (privateToUserName n) then
        shared := shared.insert n ([], v)
      else if v != a.value || ty != a.type then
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
