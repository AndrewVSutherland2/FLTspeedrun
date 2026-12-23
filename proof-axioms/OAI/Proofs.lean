import Lean.Elab.Command
import Lean.Meta.AppBuilder
import Lean.Meta.Sym.Eta
import Lean.Meta.Transform
import Lean.Util.ForEachExpr
import Lean.Util.InstantiateLevelParams
import Lean.Util.ShareCommon

/-!
# Passes that shorten a proof

Each pass takes the value of a declaration and returns another term of the same type.
The passes simplify equality transports, open and introduce local names, and choose
shorter forms of case splits and introductions. `OAI.World` applies them to the proof
together with the part of the library below it.
-/

namespace ShortFLT.Proofs
open Lean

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
    -- Partial application of equality needs no motive or extra lambda.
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
  if n == `rfl && t.isConst then return mkConst `Eq.refl us
  if n == `trivial && t.isConst then return mkConst `True.intro
  if n == `OfNat.ofNat && t.getAppNumArgs == 3 && t.appArg!.isAppOfArity `instOfNatNat 1 then
    return t.appArg!.appArg!
  if n == `id && t.getAppNumArgs ≥ 2 then
    let args := t.getAppArgs
    return mkAppRange args[1]! 2 args.size args
  if (n == `Eq.mp || n == `Eq.mpr) && us == [.zero] && t.getAppNumArgs ≥ 4 then
    let v := t.getAppArgs
    let p := transport (n == `Eq.mpr) v[0]! v[1]! v[2]! v[3]!
    return mkAppRange p 4 v.size v
  if (n == `Eq.mp || n == `Eq.mpr || n == `cast) && t.getAppNumArgs == 4 then
    let #[x, y, p, v] := t.getAppArgs | unreachable!
    if x == y || p.isAppOfArity `Eq.refl 2 then return v
  if (n == `Eq.ndrec || n == `Eq.ndrec_symm || n == `Eq.rec) && t.getAppNumArgs == 6 then
    let #[_, x, _, v, y, p] := t.getAppArgs | unreachable!
    if x == y || p.isAppOfArity `Eq.refl 2 then return v
  if (n == `And.left || n == `And.right) && t.getAppNumArgs == 3 then
    if t.appArg!.isAppOfArity `And.intro 4 then
      return if n == `And.left then t.appArg!.appFn!.appArg! else t.appArg!.appArg!
  if (n == `Iff.mp || n == `Iff.mpr) && t.getAppNumArgs == 4 then
    let #[a, b, p, v] := t.getAppArgs | unreachable!
    if a == b then return v
    if p.isAppOfArity `Iff.intro 4 then
      return mkApp (if n == `Iff.mp then p.appFn!.appArg! else p.appArg!) v
    if p.isAppOfArity `iff_of_eq 3 then return transport (n == `Iff.mpr) a b p.appArg! v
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
  -- A simplifier proof ends at True. Move the proof back one step at
  -- a time so that the same transport rules apply to its entire path.
  if e.isAppOfArity `of_eq_true 2 then
    let h := e.appArg!
    if h.isAppOfArity `eq_true 2 then return .visit h.appArg!
    if h.isAppOfArity `eq_self 2 then
      return .visit (mkAppN (mkConst `Eq.refl h.getAppFn.constLevels!) h.getAppArgs)
    if h.isAppOfArity `Eq.trans 6 then
      let #[_,a,b,_,p,q] := h.getAppArgs | unreachable!
      return .visit (mkApp4 (mkConst `Eq.mpr [.zero]) a b p (mkApp2 (mkConst `of_eq_true) b q))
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
  if back && h.isAppOfArity `eq_true 2 then return .visit h.appArg!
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

/- A nested introduction already specifies the predicates at the outer
binder. Avoid spelling them again after substituting the witness. -/
section
universe u v
variable {α : Sort u}

theorem existsAnd {p q : α → Prop} (x : α) (h : p x) (k : q x) :
    ∃ a, p a ∧ q a :=
  ⟨x, h, k⟩

theorem existsPair {β : α → Sort v} {p : (a : α) → β a → Prop}
    (x : α) (y : β x) (h : p x y) : ∃ a b, p a b :=
  ⟨x, y, h⟩

theorem andThree {p q r : Prop} (a : p) (b : q) (c : r) : p ∧ q ∧ r :=
  ⟨a, b, c⟩

end

/-- Combine two introductions before packing their subproofs. The predicates
under the witness binder already have the right de Bruijn indices. -/
def packIntro (e : Expr) : Expr := Id.run do
  if e.isAppOfArity `Exists.intro 4 then
    let #[ty, p, x, h] := e.getAppArgs | unreachable!
    unless p.isLambda do return e
    let f (b : Expr) := Meta.Sym.etaReduce (mkLambda `a .default ty b)
    let body := p.bindingBody!
    let us := e.getAppFn.constLevels!
    if body.isAppOfArity `And 2 && h.isAppOfArity `And.intro 4 then
      let #[_, _, a, b] := h.getAppArgs | unreachable!
      return mkApp6 (mkConst ``existsAnd us) ty (f body.appFn!.appArg!) (f body.appArg!) x a b
    if body.isAppOfArity `Exists 2 && h.isAppOfArity `Exists.intro 4 then
      let #[_, _, y, a] := h.getAppArgs | unreachable!
      let ls := us ++ body.getAppFn.constLevels!
      return mkApp6 (mkConst ``existsPair ls) ty (f body.appFn!.appArg!) (f body.appArg!) x y a
  if e.isAppOfArity `And.intro 4 && e.appArg!.isAppOfArity `And.intro 4 then
    let #[p, _, a, h] := e.getAppArgs | unreachable!
    let #[q, r, b, c] := h.getAppArgs | unreachable!
    return mkApp6 (mkConst ``andThree) p q r a b c
  return e

/-- Omit a constant motive binder. For proof-valued case splits on pairs,
the two projections also suffice in the dependent case. The rebuilt pair is
definitionally equal to the scrutinee by structure eta or proof irrelevance. -/
def useFields (e : Expr) : Expr := Id.run do
  let .const (.str ind k) us := e.getAppFn | return e
  if k != "casesOn" && k != "rec" && k != "recOn" then return e
  let constant (m : Expr) : Option Expr := do
    guard (m.isLambda && !m.bindingBody!.hasLooseBVar 0)
    return m.bindingBody!.lowerLooseBVars 1 1
  if ind == `Or && e.getAppNumArgs == 6 then
    let #[a, b, m, x, y, z] := e.getAppArgs | unreachable!
    let some c := constant m | return e
    let (h, l, r) := if k == "rec" then (z, x, y) else (x, y, z)
    return mkApp6 (mkConst `Or.elim) a b c h l r
  if ind == `Nonempty && e.getAppNumArgs == 4 then
    let #[a, m, x, y] := e.getAppArgs | unreachable!
    let some c := constant m | return e
    let (h, f) := if k == "rec" then (y, x) else (x, y)
    return mkApp4 (mkConst `Nonempty.elim us) a c h f
  -- A case split may return a function. Preserve any arguments supplied
  -- after the minor premise, including equations introduced by cases.
  if e.getAppNumArgs < 5 then return e
  let args := e.getAppArgs
  let #[a, b, m, x, y] := args.extract 0 5 | unreachable!
  let (v, f) := if k == "rec" then (y, x) else (x, y)
  if ind == `Exists then
    let some c := constant m | return e
    return mkAppRange (mkApp5 (mkConst `Exists.elim us) a b c v f) 5 args.size args
  unless us.head? == some .zero do return e
  unless [`And, `Iff, `Prod, `Subtype, `Sigma, `PProd, `PSigma].contains ind do return e
  let body := mkApp2 f (.proj ind 0 v) (.proj ind 1 v)
  let body := mkAppRange body 5 args.size args
  return if body.approxDepth ≤ 320 then body.headBeta else body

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

/-- A recursor with a proposition-valued motive is substitution. In particular,
a reversed equality can be used directly by Eq.substr. Ordinary data casts
keep the recursor, which has the same definitional equation in either form. -/
def shortenStep (e : Expr) : Expr := Id.run do
  let .const n us := e.getAppFn | return e
  if (n == `Eq.ndrec || n == `Eq.ndrec_symm) && e.getAppNumArgs == 6 then
    let #[a, x, f, h, y, p] := e.getAppArgs | unreachable!
    let rev := n == `Eq.ndrec_symm
    let sym := p.isAppOfArity `Eq.symm 4
    let p := if sym then p.appArg! else p
    if us[0]! == .zero then
      if f.isLambda && !f.bindingBody!.hasLooseBVar 0 then return h
      let k := if rev != sym then `Eq.substr else `Eq.subst
      return peel (mkApp6 (mkConst k [us[1]!]) a f x y p h)
    if sym then
      let k := if rev then `Eq.ndrec else `Eq.ndrec_symm
      return mkApp6 (mkConst k us) a x f h y p
  -- A single reversed congruence already has a packed form. This also
  -- handles the two orientations not contracted by peel.
  if n == ``leftRev && e.getAppNumArgs == 8 && e.appArg!.isAppOfArity `Eq.refl 2 then
    let #[a, b, x, y, _, f, p, _] := e.getAppArgs | unreachable!
    return mkApp6 (mkConst ``congrArg6Eqsymm us) a b f x y p
  if n == ``rightRev && e.getAppNumArgs == 8 && e.appArg!.isAppOfArity `Eq.refl 2 then
    let #[a, b, x, y, _, f, p, _] := e.getAppArgs | unreachable!
    return mkApp6 (mkConst ``congrArg6Eqsymm us) a b f y x p
  if n == `Eq.symm && e.getAppNumArgs == 4 then
    let h := e.appArg!
    if h.isAppOfArity ``commonLeft 6 || h.isAppOfArity ``commonRight 6 then
      let #[ty, x, y, z, p, q] := h.getAppArgs | unreachable!
      return mkApp6 h.getAppFn ty z y x q p
    if h.isAppOfArity `congrArg 6 then
      let #[a, b, x, y, f, p] := h.getAppArgs | unreachable!
      return mkApp6 (mkConst ``congrArg6Eqsymm h.getAppFn.constLevels!) a b f x y p
    if h.isAppOfArity ``mapLeft 8 then
      let #[a, b, c, x, y, f, p, z] := h.getAppArgs | unreachable!
      return mkAppN (mkConst ``mapLeft7Eqsymm h.getAppFn.constLevels!) #[a, b, c, f, x, y, p, z]
  -- Casting an equation by congruence of Eq itself is transitivity.
  if (n == `Eq.mpr || n == `Eq.mp) && us == [.zero] && e.getAppNumArgs == 4 then
    let #[_, _, h, v] := e.getAppArgs | unreachable!
    let back := n == `Eq.mpr
    let refl := v.isAppOfArity `Eq.refl 2
    if h.isAppOfArity ``mapLeft 8 then
      let #[ty, _, _, x, y, f, p, z] := h.getAppArgs | unreachable!
      unless f.isAppOfArity `Eq 1 do return e
      let ls := f.getAppFn.constLevels!
      if back then
        if refl then return p
        return tidy (mkApp6 (mkConst `Eq.trans ls) ty x y z p v)
      if refl then return mkApp4 (mkConst `Eq.symm ls) ty x y p
      return mkApp6 (mkConst ``commonLeft ls) ty y x z p v
    if refl && h.isAppOfArity ``mapBoth 10 then
      let #[ty, _, _, x, y, f, z, t, p, q] := h.getAppArgs | unreachable!
      unless f.isAppOfArity `Eq 1 do return e
      let ls := f.getAppFn.constLevels!
      if back then return mkApp6 (mkConst ``commonRight ls) ty x y z p q
      return mkApp6 (mkConst ``commonLeft ls) ty y x t p q
  return e

/-- When the result is a proof, a case split can keep its two branches
without retaining a decision procedure. A branch that proves the goal
independently of its hypothesis already suffices on its own. -/
def logicStep (e : Expr) : Expr := Id.run do
  let .const n us := e.getAppFn | return e
  let cases (p c l r : Expr) :=
    if l.isLambda && !l.bindingBody!.hasLooseBVar 0 then l.bindingBody!.lowerLooseBVars 1 1
    else if r.isLambda && !r.bindingBody!.hasLooseBVar 0 then r.bindingBody!.lowerLooseBVars 1 1
    else mkApp4 (mkConst `Classical.byCases) p c l r
  if n == `Decidable.em && e.getAppNumArgs == 2 then
    return mkApp (mkConst `Classical.em) e.appFn!.appArg!
  if n == `Decidable.byContradiction && e.getAppNumArgs == 3 then
    let #[p, _, h] := e.getAppArgs | unreachable!
    return mkApp2 (mkConst `Classical.byContradiction) p h
  if n == `Or.elim && e.getAppNumArgs == 6 then
    let #[p, _, c, h, l, r] := e.getAppArgs | unreachable!
    if h.isAppOfArity `Classical.em 1 || h.isAppOfArity `Decidable.em 2 then
      return cases p c l r
  if us != [.zero] || e.getAppNumArgs != 5 then return e
  if n == `ite then
    let l := e.appFn!.appArg!
    let r := e.appArg!
    return if l.approxDepth < r.approxDepth then l else r
  if n == `Decidable.byCases || n == `dite then
    let #[a, b, _, l, r] := e.getAppArgs | unreachable!
    let (p, c) := if n == `dite then (b, a) else (a, b)
    return cases p c l r
  if n == `Decidable.casesOn || n == `Decidable.recOn || n == `Decidable.rec then
    let #[p, m, x, y, z] := e.getAppArgs | unreachable!
    unless m.isLambda && !m.bindingBody!.hasLooseBVar 0 do return e
    let c := m.bindingBody!.lowerLooseBVars 1 1
    return if n == `Decidable.rec then cases p c y x else cases p c z y
  return e

def clean (e : Expr) : CoreM Expr :=
  Core.transform e (pre := splitCast) (post := fun t =>
    return .done (logicStep (shortenStep (peel (fuse (tidy t))))))

/-- When inlining exposes a concrete constructor, retain only the selected
field. A function-valued field can have further arguments of its own. -/
def reduceField (env : Environment) (t : Expr) : Expr := Id.run do
  let .proj ind i x := t.getAppFn | return t
  let .const n _ := x.getAppFn | return t
  let some (.ctorInfo a) := env.find? n | return t
  if a.induct != ind || i ≥ a.numFields then return t
  if x.getAppNumArgs != a.numParams + a.numFields then return t
  return mkAppN x.getAppArgs[a.numParams + i]! t.getAppArgs

/-- The predicate of `Nat.Primes` occurs inside the types of all p-adic numbers.
Keep it as it is written in the statements: otherwise the kernel has to compare the
two forms by unfolding the constructions of these fields. -/
def etaReduce (e : Expr) : Expr :=
  if e.isLambda && e.bindingBody! == mkApp (mkConst `Nat.Prime) (mkBVar 0) then e
  else Meta.Sym.etaReduce e

/-- Contract applications of explicit lambdas and remove redundant abstractions.
On the first pass we can also expand local lets. The depth bounds limit the
growth of intermediate terms when the same variable occurs many times. -/
def reduce (e : Expr) (expandLets : Bool) : CoreM Expr := do
  let env ← getEnv
  Core.transform e (post := fun t => do
    let t := t.consumeMData
    let t := if expandLets && t.isLet && t.approxDepth ≤ 280 &&
        t.letValue!.approxDepth ≤ 80 then t.letBody!.instantiate1 t.letValue! else t
    let t := if t.approxDepth ≤ 128 && t.isHeadBetaTarget then t.headBeta else t
    let t := reduceField env t
    -- Reduction can expose adjacent equality steps that were separated
    -- by a local definition or by the application of a lemma.
    return .done (shortenStep (peel (fuse (tidy (etaReduce t))))))

/-- Count distinct subexpressions as a local heuristic. Each pass keeps the
old term in case of a tie. -/
def weight (e : Expr) : CoreM Nat := do
  let n ← IO.mkRef 0
  e.forEach fun _ => n.modify (· + 1)
  n.get

def smaller (a b : Expr) : CoreM Expr := do
  if a == b then return a
  return if (← weight b) < (← weight a) then b else a

/-- Estimate the byte cost of the expression nodes changed by zeta reduction.
Bound variable indices, constants and levels are typically shared across the
project. Each let and projection costs more than one application. -/
def localCost (v : Expr) : CoreM Nat := do
  let n ← IO.mkRef 0
  v.forEach fun t => do
    match t with
    | .app .. | .lam .. | .forallE .. => n.modify (· + 9)
    | .letE .. | .proj .. => n.modify (· + 13)
    | _ => pure ()
  n.get

/-- The two fields of one subtype witness can replace both bound variables
of an existential elimination. Compare the cost with and without a local name
for the witness, and keep the original if neither form pays for itself. -/
def witnessStep (e : Expr) : CoreM Expr := do
  let .const n us := e.getAppFn | return e
  if n == `Nonempty.elim && e.getAppNumArgs == 4 then
    let #[a, _, h, f] := e.getAppArgs | unreachable!
    return mkApp f (mkApp2 (mkConst `Classical.choice us) a h)
  if n != `Exists.elim || e.getAppNumArgs < 5 || e.approxDepth > 280 then return e
  let args := e.getAppArgs
  let #[a, p, _, h, f] := args.extract 0 5 | unreachable!
  if !f.isLambda || !f.bindingBody!.isLambda then return e
  let w := mkApp3 (mkConst `Classical.indefiniteDescription us) a p h
  let apply (k x : Expr) :=
    (mkApp2 k (.proj `Subtype 0 x) (.proj `Subtype 1 x)).headBeta
  let named := mkLet `w (mkApp2 (mkConst `Subtype us) a p) w
    (apply (f.liftLooseBVars 0 1) (mkBVar 0))
  let mut result := e
  let mut cost ← localCost e
  let options := if w.approxDepth > 72 then #[named] else #[named, apply f w]
  for body in options do
    let t := mkAppRange body 5 args.size args
    if t.approxDepth > e.approxDepth + 16 then continue
    let size ← localCost t
    if size < cost then
      result := t
      cost := size
  return result

/-- Substitution can expose another case split at the root. Visit it
before packing introductions and equalities in the remaining proof. -/
def packProof (v : Expr) : CoreM Expr :=
  Core.transform v (pre := fun t => do
    let r := useFields t
    if r != t then return .visit r
    return .continue (some (pack (packIntro t))))
    (post := fun t => return .done (← witnessStep t))

/-- Projection and inlining can remove uses of a shared term. Try eliminating
individual bindings from the inside out, limiting the work on large proofs. -/
def pruneLets (v : Expr) : CoreM Expr := do
  if v.approxDepth > 480 || (v.find? Expr.isLet).isNone then return v
  let left ← IO.mkRef 16
  let r ← Core.transform v (post := fun t => do
    let .letE _ _ x b _ := t | return .done t
    if !b.hasLooseBVar 0 then return .done (b.lowerLooseBVars 1 1)
    if t.approxDepth > 240 || x.approxDepth > 80 || (← left.get) == 0 then
      return .done t
    left.modify (· - 1)
    let u := b.instantiate1 x
    return .done (if (← localCost u) < (← localCost t) then u else t))
  if r == v then return v
  return if (← localCost r) < (← localCost v) then r else v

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

section
open Lean.Meta

/-- Find expressions that recur under different numbers of binders. -/
partial def factors (v : Expr) : MetaM (Array Expr) := do
  let seen ← IO.mkRef ({} : Std.HashMap Expr Nat)
  let found ← IO.mkRef #[]
  let rec visit (t : Expr) (d : Nat) : MetaM Unit := do
    unless t.hasFVar do return
    if let some k := (← seen.get)[t]? then
      if k != d && k != 0 && !t.isFVar && !t.hasLooseBVars then
        found.modify (·.push t)
        seen.modify (·.insert t 0)
      return
    seen.modify (·.insert t d)
    match t with
    | .lam _ a b _ | .forallE _ a b _ => visit a d; visit b (d+1)
    | .letE _ a e b _ => visit a d; visit e d; visit b (d+1)
    | .app f x => visit f d; visit x d
    | .proj _ _ x | .mdata _ x => visit x d
    | _ => pure ()
  visit v 1
  found.get

/-- Give repeated calculations local names, starting with the smallest.
The variable numbers in a term normally shift every time we introduce a
hypothesis. Naming the term once lets all those uses share the calculation.
Keep small applications inline to pay for the type of each new let. -/
def shareBody (v : Expr) (minSize := 3) (maxLets := 0) : MetaM Expr := do
  let mut tab : Std.HashMap Expr Expr := {}
  let mut lets := #[]
  let replace (m : Std.HashMap Expr Expr) (e : Expr) :=
    e.replace fun x => if x.hasFVar then m[x]? else some x
  for t in (← factors v).qsort (·.approxDepth < ·.approxDepth) do
    if maxLets != 0 && lets.size ≥ maxLets then break
    let x := replace tab t
    let n ← IO.mkRef 0
    x.forEach' fun y => do
      if !y.hasFVar || y.isFVar then return false
      n.modify (· + 1)
      return true
    if (← n.get) < minSize then continue
    let f := mkFVar (← mkFreshFVarId)
    let ty ← inferType t
    lets := lets.push (f, replace tab ty, x)
    tab := tab.insert t f
  if lets.isEmpty then return v
  let xs := lets.map (·.1)
  let mut out := (replace tab v).abstract xs
  for i in [:lets.size] do
    let j := lets.size - 1 - i
    let (_, ty, x) := lets[j]!
    let as := xs.extract 0 j
    out := mkLet `s (ty.abstract as) (x.abstract as) out
  return out

/-- A term involving an inner hypothesis only becomes a candidate when we
open that binder. Work outwards from nested functions and keep a local
binding only when it reduces the number of distinct subexpressions. -/
def shareNested (v : Expr) : MetaM Expr :=
  Meta.transform v
    (pre := fun t => return if t.approxDepth < 16 then .done t else .continue)
    (post := fun t => do
      if !t.isLambda && !t.isLet then return .done t
      lambdaLetTelescope t fun xs b => do
        let x ← shareBody b 5 8
        if x == b then return .done t
        let r ← mkLambdaFVars xs x (generalizeNondepLet := false)
        return .done (← smaller t r))

/-- More selective factoring can avoid paying for the types of small lets. -/
def shareTop (v : Expr) : MetaM Expr :=
  lambdaTelescope v fun xs b => do
    let a ← mkLambdaFVars xs (← shareBody b)
    let c ← mkLambdaFVars xs (← shareBody b 7)
    let d ← mkLambdaFVars xs (← shareBody b 2)
    let e ← mkLambdaFVars xs (← shareBody b 5)
    smaller (← smaller a c) (← smaller d e)

def shareTheorem (v : Expr) : MetaM Expr := do
  let top ← shareTop v
  -- Keep the nested pass out of large expressions and bound the extra
  -- binder depth even if several nested scopes each benefit from sharing.
  if v.approxDepth > 220 || (← weight v) > 3600 then return top
  let nested ← shareNested v
  if nested.approxDepth > v.approxDepth + 16 then return top
  smaller top nested

/-- In a proof that will be inlined, a hypothesis type can still contain a
long expression also used in the proof or the types of other hypotheses.
Name it before the last few binders, so the types share the same calculation.
Compare closed candidates, where the actual variable indices are visible. -/
def shareHypotheses (v best : Expr) : MetaM Expr := do
  let n := v.getNumHeadLambdas
  if n < 2 || v.approxDepth > 480 then return best
  let mut out := best
  let mut cost ← localCost best
  for k in [n-1, n/2, 3*n/4, n/3].eraseDups do
    if k == 0 then continue
    let candidate ← lambdaBoundedTelescope v k fun xs b => do
      let x ← shareBody b 3 32
      if x == b then return v
      mkLambdaFVars xs x
    if candidate == v || candidate == out then continue
    let score ← localCost candidate
    if score < cost then
      out := candidate
      cost := score
  return out

end

/-- Fully applied projections carry explicit structure parameters.
The primitive projection needs just the receiver. This also applies to
class methods, with the instance as receiver. -/
abbrev Fields := Std.HashMap Name (Nat × Name × Nat)

/-- Replace fully applied field functions by primitive projections. -/
def project (fields : Fields) (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun t => do
    let .app f _ := t | return .done t
    let .const n _ := f.getAppFn | return .done t
    let some (k, ind, i) := fields[n]? | return .done t
    if f.getAppNumArgs < k then return .done t
    let args := t.getAppArgs
    return .done (mkAppRange (.proj ind i args[k]!) (k+1) args.size args))

/-! ### Repeated proofs and steps that hold by computation -/

section
open Meta

/-- The proof found for each proposition, and the terms already rewritten. -/
structure Known where
  proofs : Std.HashMap Expr Expr := {}
  done : Std.HashMap Expr Expr := {}
  last : Std.HashMap Expr (Nat × FVarId) := {}
  /-- The number of terms visited so far. -/
  count : Nat := 0

/-- What holds under the hypotheses of one theorem, and what holds without any. -/
structure Tables where
  here : IO.Ref Known
  all : IO.Ref Known

/-- The hypothesis of a term that was introduced last, with its position. -/
partial def innermost (s : Tables) (e : Expr) : MetaM (Option (Nat × FVarId)) := do
  if !e.hasFVar then return none
  if let .fvar x := e then
    let some d := (← getLCtx).find? x | return some (1000000, x)
    return some (d.index, x)
  if let some r := (← s.here.get).last[e]? then return some r
  let later (a b : Option (Nat × FVarId)) := match a, b with
    | some x, some y => if x.1 < y.1 then some y else some x
    | some x, none => some x
    | none, y => y
  let r ← match e with
    | .app f a => return ← save (later (← innermost s f) (← innermost s a))
    | .lam _ t b _ | .forallE _ t b _ => pure (later (← innermost s t) (← innermost s b))
    | .letE _ t v b _ =>
      pure (later (← innermost s t) (later (← innermost s v) (← innermost s b)))
    | .mdata _ b | .proj _ _ b => innermost s b
    | _ => pure none
  save r
where save (r : Option (Nat × FVarId)) : MetaM (Option (Nat × FVarId)) := do
  if let some x := r then s.here.modify fun st => { st with last := st.last.insert e x }
  return r

/-- Whether the hypotheses of a term are all available here. The scopes are nested, so it is
enough to look at the last one. -/
def inScope (s : Tables) (e : Expr) : MetaM Bool := do
  match ← innermost s e with
  | none => return true
  | some (_, x) => return (← getLCtx).contains x

/-- The table for a proof. One without hypotheses serves the whole library, unless it mentions
a universe that its proposition does not. -/
def Tables.at (s : Tables) (proof type : Expr) : IO.Ref Known :=
  if proof.hasFVar || type.hasFVar then s.here
  else if !proof.hasLevelParam then s.all
  else
    let known := (collectLevelParams {} type).params
    if (collectLevelParams {} proof).params.all known.contains then s.all else s.here

/-- Any two proofs of a proposition are equal by definition. Take the first one, or a hypothesis,
whenever the same proposition is proved again. Very large proofs are left alone after a while. -/
partial def unify (s : Tables) (e : Expr) : MetaM Expr := do
  if e.isAtomic || (← s.here.get).count > 150000 then return e
  s.here.modify fun st => { st with count := st.count + 1 }
  if let some r := (← s.here.get).done[e]? then
    if ← inScope s r then return r
  let r ← match e with
    | .lam n t b i =>
      let t ← unify s t
      withLocalDecl n i t fun x => do
        hypothesis x t
        mkLambdaFVars #[x] (← unify s (b.instantiate1 x))
    | .forallE n t b i =>
      let t ← unify s t
      withLocalDecl n i t fun x => do
        hypothesis x t
        mkForallFVars #[x] (← unify s (b.instantiate1 x))
    | .letE n t v b _ =>
      let t ← unify s t
      let v ← unify s v
      withLetDecl n t v fun x => do
        hypothesis x t
        mkLetFVars (usedLetOnly := false) (generalizeNondepLet := false) #[x]
          (← unify s (b.instantiate1 x))
    | .mdata _ b => unify s b
    | .proj n i b => known (.proj n i (← unify s b))
    | .app .. =>
      let f ← unify s e.getAppFn
      known (mkAppN f (← e.getAppArgs.mapM (unify s)))
    | _ => return e
  discard <| innermost s r
  s.here.modify fun st => { st with done := st.done.insert e r }
  return r
where
  hypothesis (x t : Expr) : MetaM Unit := do
    if ← isProp t then
      s.here.modify fun st => { st with proofs := st.proofs.insert t.headBeta x }
  known (r : Expr) : MetaM Expr := do
    let t := (← inferType r).headBeta
    unless ← isProp t do return r
    if let some p := (← s.all.get).proofs[t]? then return p
    if let some p := (← s.here.get).proofs[t]? then
      if ← inScope s p then return p
    discard <| innermost s r
    (s.at r t).modify fun st => { st with proofs := st.proofs.insert t r }
    return r

end

section
open Lean.Meta

/-- Whether two terms agree by computation, with a small budget for each call and for all calls
that share `spent`. -/
def agree (spent : IO.Ref Nat) (a b : Expr) : MetaM Bool := do
  if a == b then return true
  if a.hasLooseBVars || b.hasLooseBVars || (← spent.get) > 20000000 then return false
  let start ← IO.getNumHeartbeats
  let r ← tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 500000 }) <|
      withTransparency .default <| withNewMCtxDepth <| isDefEq a b)
    fun _ => return false
  let stop ← IO.getNumHeartbeats
  spent.modify (· + (stop - start))
  return r

/-- Drop the steps of a proof that hold by computation. -/
def dropSteps (v : Expr) (known : Option (Array Nat)) (found : IO.Ref (Array Nat)) :
    MetaM Expr := do
  let spent ← IO.mkRef 0
  let count ← IO.mkRef 0
  -- Only the comparisons in `known` succeed, by their numbers. This saves the time for the others.
  let agree (a b : Expr) : MetaM Bool := do
    if a == b then return true
    let i ← count.modifyGet fun i => (i, i + 1)
    if let some l := known then unless l.contains i do return false
    let r ← agree spent a b
    if r then found.modify (·.push i)
    return r
  Meta.transform v (pre := fun t => do
    let args := t.getAppArgs
    let .const n _ := t.getAppFn | return .continue
    if n == ``Eq.refl then return .done t
    if n == ``id && args.size == 2 then return .visit args[1]!
    if n == ``Eq.trans && args.size == 6 then
      if ← agree args[1]! args[2]! then return .visit args[5]!
      if ← agree args[2]! args[3]! then return .visit args[4]!
    if (n == ``Eq.mp || n == ``Eq.mpr || n == ``Iff.mp || n == ``Iff.mpr) && args.size == 4 then
      if ← agree args[0]! args[1]! then return .visit args[3]!
    unless (← getEnv).find? n matches some (.thmInfo _) do return .continue
    let some (_, a, b) := (← inferType t).headBeta.eq? | return .continue
    if ← agree a b then return .done (← mkEqRefl a)
    return .continue)

end

/-- `unify` for one proof by itself. -/
def unifyAll (v : Expr) : CoreM Expr := do
  try (do unify ⟨← IO.mkRef {}, ← IO.mkRef {}⟩ (ShareCommon.shareCommon' v) : MetaM Expr).run'
  catch _ => return v

end ShortFLT.Proofs
