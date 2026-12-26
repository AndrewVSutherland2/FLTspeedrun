/-
Compare Lean.Expr.
The truth helper parallels reflBoolTrue. See also truePf in Numerics.

Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Rate.Pair
public meta import OAI.NumberTheory.Beal.Rate.Pair
public meta import Lean.Elab.Tactic.ElabTerm

/-!
# Rates tactic

For explicit quantitative estimates in the entropy calibration and synthesis.
See `rates`. Similar goal to the nat slack-bound tactic in
Transcendence.Tensor.Diagonal.Bound. We enclose real expressions in intervals
with endpoints on a geometric scale (`OAI.NumberTheory.Beal.Rate.Ladder`).
The tactic propagates these bounds through expressions and inequalities
and assembles proofs from the `Fits` lemmas. For exponentials use the
one-sided estimates `Rate.r_le_exp` and `Rate.exp_le_r` below.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Rate.Ladder

meta section

open Lean Elab Tactic

private def ap (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

private def truth : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def intExpr : Int → Expr
  | .ofNat n => ap ``Int.ofNat #[mkRawNatLit n]
  | .negSucc n => ap ``Int.negSucc #[mkRawNatLit n]

private def uExpr : U → Expr
  | .pos i => ap ``U.pos #[intExpr i]
  | .neg i => ap ``U.neg #[intExpr i]
  | .zero => mkConst ``U.zero
  | .any => mkConst ``U.any

private def boxExpr (a : Box) : Expr := ap ``Box.mk #[uExpr a.l, uExpr a.u]

/-- Head beta/zeta reduction only. No delta or instance matching. -/
private def head (Γ : LocalContext) : Nat → Expr → Expr
  | 0, e => e.consumeMData
  | k+1, e =>
    let e := e.consumeMData
    if e.isHeadBetaTarget then head Γ k e.headBeta else
    match e.getAppFn with
    | .mdata _ f => head Γ k (mkAppN f e.getAppArgs)
    | .letE _ _ x b _ => head Γ k (mkAppN (b.instantiate1 x) e.getAppArgs)
    | .fvar i =>
      match (Γ.find? i).bind fun d => d.value? with
      | some f => head Γ k (mkAppN f e.getAppArgs)
      | none => e
    | _ => e

private def wh (Γ : LocalContext) := head Γ 16

/-- A proof of a box enclosure. -/
private structure Cert where
  b : Box
  pr : Expr
  deriving Inhabited

private def Cert.be (a : Cert) := boxExpr a.b

private inductive Ty
  | nat
  | real
  deriving BEq, Inhabited

private def ty? (e : Expr) : Option Ty :=
  if e.isConstOf ``Nat then some .nat
  else if e.isConstOf ``Real then some .real
  else none

private def Ty.embed : Ty → Expr → Expr
  | .nat, e => ap ``Fits.cast #[e]
  | .real, e => e

/-- Node number, expression (in its original type), and real expression
certified by the table there. -/
private structure Ref where
  idx : Nat
  x : Expr
  real : Expr
  deriving Inhabited

private abbrev Table := Array Cert

/-- A step of bound propagation. -/
private structure Rule where
  out : Ref
  eval : Table → Cert

private structure Graph where
  memo : Std.HashMap Expr Ref := {}
  initial : Table := #[]
  rules : Array Rule := #[]

private abbrev Build := StateM Graph

private def node (s : Expr) (ty : Ty) (e : Expr) : Build Ref := do
  let x := ty.embed e
  let init : Cert := match ty with
    | .nat => ⟨.nn, ap ``Fits.natNN #[s, e]⟩
    | .real => ⟨.any, ap ``Fits.any #[s, x]⟩
  modifyGet fun g =>
    let r : Ref := ⟨g.initial.size, e, x⟩
    (r, {g with initial := g.initial.push init, memo := g.memo.insert e r})

private def addRule (r : Ref) (f : Table → Cert) : Build Unit :=
  modify fun g => { g with rules := g.rules.push ⟨r, f⟩ }

private def propagateLe (s : Expr) (x y : Ref) (h : Expr) : Build Unit := do
  unless x.idx == y.idx do
    addRule x fun t =>
      let a := t[y.idx]!
      ⟨a.b.below, ap ``Fits.below #[s, x.real, y.real, a.be, a.pr, h]⟩
    addRule y fun t =>
      let a := t[x.idx]!
      ⟨a.b.above, ap ``Fits.above #[s, x.real, y.real, a.be, a.pr, h]⟩

private structure Unary where
  op : Box → Box
  lemmaName : Name
  back? : Option ((Box → Box) × Name) := none

private structure Binary where
  op : Box → Box → Box
  lemmaName : Name

private def Unary.insert (s : Expr) (u : Unary) (r x : Ref) : Build Unit := do
  addRule r fun t =>
    let a := t[x.idx]!
    ⟨u.op a.b, ap u.lemmaName #[s, x.x, a.be, a.pr]⟩
  if let some (op, n) := u.back? then
    addRule x fun t =>
      let a := t[r.idx]!
      ⟨op a.b, ap n #[s, x.x, a.be, a.pr]⟩

private def Binary.insert (s : Expr) (u : Binary) (r x y : Ref) : Build Unit :=
  addRule r fun t =>
    let a := t[x.idx]!
    let b := t[y.idx]!
    ⟨u.op a.b b.b, ap u.lemmaName #[s, x.x, y.x, a.be, b.be, a.pr, b.pr]⟩

private def negU : Unary := ⟨Box.neg, ``Fits.neg, none⟩
private def absU : Unary := ⟨Box.abs, ``Fits.abs, some (fun a => ⟨a.u, a.u⟩, ``Fits.abs_back)⟩

private def lit? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?

/-- Closed indices in calibration are literals and sums or products from r_add and r_pow. -/
private def atom? (e : Expr) : Option Int := do
  match_expr (meta := false) e.consumeMData with
  | Nat.cast _ _ j => (lit? j).map Int.ofNat
  | Int.ofNat j => (lit? j).map Int.ofNat
  | _ => e.consumeMData.int?

private def exponent? (e : Expr) : Option Int := do
  match_expr (meta := false) e.consumeMData with
  | HMul.hMul _ _ _ _ x y => return (← atom? x) * (← atom? y)
  | HAdd.hAdd _ _ _ _ x y => return (← atom? x) + (← atom? y)
  | _ => atom? e

private structure Config where
  s : Expr
  Γ : LocalContext

private def Config.rate (cfg : Config) (t : Expr) (i : Int) : Option Cert := do
  let s := cfg.s
  let k := intExpr i
  guard (wh cfg.Γ t == wh cfg.Γ s)
  return ⟨Box.home i, ap ``Fits.home #[s, k]⟩

private inductive Op where
  | known (c : Cert)
  | un (u : Unary) (α : Ty) (x : Expr)
  | bi (u : Binary) (α : Ty) (x y : Expr)
  | natCast (x : Expr)

private def natLit (s : Expr) (n : Nat) : Op :=
  .known ⟨Box.lit n, ap ``Fits.lit #[s, mkRawNatLit n]⟩

private def Config.opReal (cfg : Config) (e : Expr) : Option Op := do
  if let some n := lit? e then
    return match n with
      | 0 => .known ⟨.zero, ap ``Fits.zero #[cfg.s]⟩
      | 1 => .known ⟨.one, ap ``Fits.one #[cfg.s]⟩
      | n => natLit cfg.s n
  let bi (op : Box → Box → Box) (lem : Name) (α β x y : Expr) := do
    guard (α.isConstOf ``Real && β.isConstOf ``Real)
    return Op.bi ⟨op,lem⟩ .real x y
  match_expr (meta := false) e with
  | Rate.r t k => return .known (← cfg.rate t (← exponent? k))
  | Nat.cast _ _ x => return .natCast x
  | Neg.neg _ _ x => return .un negU .real x
  | HMul.hMul α β _ _ x y => bi Box.mul ``Fits.mul α β x y
  | HAdd.hAdd α β _ _ x y => bi Box.add ``Fits.add α β x y
  | HSub.hSub α β _ _ x y => bi Box.sub ``Fits.sub α β x y
  | HDiv.hDiv α β _ _ x y => bi Box.div ``Fits.div α β x y
  | Max.max _ _ x y => return .bi ⟨Box.max, ``Fits.max⟩ .real x y
  | Inv.inv _ _ x =>
    return .un ⟨Box.inv, ``Fits.inv, none⟩ .real x
  | abs _ _ _ x => return .un absU .real x
  | Norm.norm α _ x =>
    guard (α.isConstOf ``Real)
    return .un absU .real x
  | HPow.hPow α β _ _ x k =>
    guard (α.isConstOf ``Real && β.isConstOf ``Nat && lit? k == some 2)
    return .un ⟨Box.sq, ``Fits.sq, none⟩ .real x
  | _ => none

private def Config.opNat (cfg : Config) (e : Expr) : Option Op := do
  if let some n := lit? e then return natLit cfg.s n
  match_expr (meta := false) e with
  | Rate.n t k =>
    let b ← cfg.rate t (← lit? k)
    return .known ⟨b.b, ap ``Fits.viaN #[cfg.s, t, k, b.be, b.pr]⟩
  | Nat.zero => return natLit cfg.s 0
  | _ => none

private def Config.op (cfg : Config) : Ty → Expr → Option Op
  | .nat => cfg.opNat
  | .real => cfg.opReal

private def Config.parse (cfg : Config) : Nat → Ty → Expr → Build Ref
  | 0, ty, e => do
    if let some r ← modifyGet (fun g => (g.memo[e]?, g))   then return { r with x := e }
    node cfg.s ty e
  | k+1, ty, e0 => do
    let e := wh cfg.Γ e0
    if let some r ← modifyGet (fun g => (g.memo[e]?, g))   then return { r with x := e0 }
    let s := cfg.s
    let r ← match cfg.op ty e with
    | some (.natCast x) =>
      let rx ← cfg.parse k .nat x
      modify fun g => {g with memo := g.memo.insert e rx}
      pure rx
    | some (.known c) =>
      let r ← node s ty e
      addRule r (fun _ => c)
      pure r
    | some (.un u α x) =>
      let rx ← cfg.parse k α x
      let r ← node s ty e
      u.insert s r rx
      pure r
    | some (.bi b α x y) =>
      let rx ← cfg.parse k α x
      let ry ← cfg.parse k α y
      let r ← node s ty e
      b.insert s r rx ry
      pure r
    | none => node s ty e
    return { r with x := e0 }

private inductive Rel
  | le | lt | eq

private structure Ineq where
  α : Expr
  rel : Rel
  x : Expr
  y : Expr

private def ineq? (e : Expr) : Option Ineq :=
  match_expr e with
  | LE.le α _ x y => some ⟨α, .le, x, y⟩
  | LT.lt α _ x y => some ⟨α, .lt, x, y⟩
  | GE.ge α _ y x => some ⟨α, .le, x, y⟩
  | GT.gt α _ y x => some ⟨α, .lt, x, y⟩
  | Eq α x y => some ⟨α, .eq, x, y⟩
  | Nat.le x y => some ⟨mkConst ``Nat, .le, x, y⟩
  | Nat.lt x y => some ⟨mkConst ``Nat, .lt, x, y⟩
  | _ => none

private structure Hint where
  c : Ineq
  pr : Expr

private def collect (Γ : LocalContext) : Nat → Expr → Expr → Array Hint → Array Hint
  | 0, _, _, hs => hs
  | k+1, e, h, hs =>
    let e := wh Γ e
    let h₁ := Expr.proj ``And 0 h
    let h₂ := Expr.proj ``And 1 h
    match_expr e with
    | And p q => collect Γ k q h₂ (collect Γ k p h₁ hs)
    | Membership.mem α _ _ domain x =>
      let add (l u : Rel) (a b : Expr) := (hs.push ⟨⟨α, l, a, x⟩, h₁⟩).push ⟨⟨α, u, x, b⟩, h₂⟩
      match_expr wh Γ domain with
      | Set.Icc _ _ a b => add .le .le a b
      | Set.Ioc _ _ a b => add .lt .le a b
      | Set.Ico _ _ a b => add .le .lt a b
      | Set.Ioo _ _ a b => add .lt .lt a b
      | _ => hs
    | _ =>
      match ineq? e with
      | some c => hs.push ⟨c,h⟩
      | none => hs

private def Config.hint (cfg : Config) (h : Hint) : Build Unit := do
  let some ty := ty? h.c.α | return ()
  let parse := cfg.parse 48 ty
  let x := h.c.x
  let y := h.c.y
  let rx ← parse x
  let ry ← parse y
  match h.c.rel with
  | .eq =>
    if ty == .real then
      propagateLe cfg.s rx ry (ap ``Helper.eqToLe #[x,y,h.pr])
      propagateLe cfg.s ry rx (ap ``Helper.eqToGe #[x,y,h.pr])
  | .le =>
    let hle := match ty with
      | .nat => ap ``Helper.nToLe #[x, y, h.pr]
      | .real => h.pr
    propagateLe cfg.s rx ry hle
  | .lt =>
    match ty with
    | .real =>
      propagateLe cfg.s rx ry (ap ``Helper.toLe #[x, y, h.pr])
    | .nat =>
      let hle := ap ``Nat.le_of_lt #[x, y, h.pr]
      propagateLe cfg.s rx ry (ap ``Helper.nToLe #[x, y, hle])
      let sx := ap ``Nat.succ #[x]
      let rsx ← parse sx
      propagateLe cfg.s rsx ry (ap ``Helper.nToLe #[sx, y, h.pr])

private def update (s : Expr) (step : Rule) (changed : Bool) (t : Table) : Bool × Table :=
  let a := t[step.out.idx]!
  let b := step.eval t
  let i := a.b.inter b.b
  if i == a.b then
    (changed, t)
  else
    let c : Cert := if i == b.b then b else ⟨i, ap ``Fits.inter
      #[s, step.out.real, a.be, b.be, a.pr, b.pr]⟩
    (true, t.set! step.out.idx c)

private def finish (s : Expr) (ty : Ty) (rel : Rel) (x y : Ref) (t : Table) : Option Expr := do
  let a := t[x.idx]!
  let b := t[y.idx]!
  let lem ← match rel with
    | .lt => do guard (a.b.lt b.b); pure ``Fits.lt
    | .le => do guard (ty == .real && a.b.le b.b); pure ``Fits.le
    | .eq => none
  let pr := ap lem #[s, x.real, y.real, a.be, b.be, a.pr, b.pr, truth]
  return if ty == .real then pr else ap ``Helper.nOfLt #[x.x, y.x, pr]

private def solve (cfg : Config) (hs : Array Hint) (ty : Ty) (goal : Ineq) : Option Expr := do
  let build : Build (Ref × Ref) := do
    let x ← cfg.parse 48 ty goal.x
    let y ← cfg.parse 48 ty goal.y
    for h in hs do cfg.hint h
    return (x,y)
  let ((x,y), g) := build.run {}
  let mut t := g.initial
  for _ in [:8] do
    let (changed, t') := g.rules.foldl (fun (changes,b) r => update cfg.s r changes b) (false,t)
    t := t'
    if let some pr := finish cfg.s ty goal.rel x y t then return pr
    unless changed do break
  none

end

public meta section
open Lean Elab Tactic

syntax rate_hints := " [" term,* "]"

/-- Compare two real expressions or prove a strict natural inequality at a single rate.
Use `rates [h₁, h₂]` for additional bounds, `rates only` to ignore context inequalities,
and `rates r` to specify a rate by name. Exponents must be literals or of the form used
by Rate.r_pow. Bounds propagate through arithmetic operations and inequalities in the
local hypotheses. They round outwards to powers of the rate at resolution 10⁻⁶.
The syntax and matching here cover the standard arithmetic instances in this proof. -/
elab (name := rates) &"rates" only:(&" only")? arg:(ppSpace colGt ident)?
    hints:(rate_hints)? : tactic => do
  closeMainGoalUsing ``rates fun goal _ => do
    let Γ ← getLCtx
    let e ← instantiateMVars goal
    if e.hasMVar then throwError "rates: solve goal metavariables first"
    let some g := ineq? (wh Γ e) | throwError "rates: expected inequality"
    let some ty := ty? g.α | throwError "rates: expected inequality over ℝ or ℕ"
    let mut hs := #[]
    let mut scales := #[]
    for d in Γ do
      unless d.isImplementationDetail do
        let tp ← instantiateMVars d.type
        if tp.isConstOf ``Rate then
          scales := scales.push d.toExpr
        else if only.isNone && !tp.hasMVar then
          hs := collect Γ 8 tp d.toExpr hs
    if let some arg := arg then
      scales := #[← elabTermEnsuringType arg (some (mkConst ``Rate))]
    if scales.isEmpty then throwError "rates: no Rate variable; supply it explicitly"
    if let some hints := hints then
      let `(rate_hints| [$ts,*]) := hints | throwUnsupportedSyntax
      for t in ts.getElems do
        let h ← instantiateMVars (← elabTerm t none)
        if h.hasMVar then throwErrorAt t "rates: unresolved hint metavariable"
        hs := collect Γ 8 (← instantiateMVars (← Meta.inferType h)) h hs
    for s in scales.reverse do
      if let some pr := solve ⟨s, Γ⟩ hs ty g then return pr
    throwError "rates could not bound the goal"

end
end OAI.NumberTheory.Beal.Rate.Ladder

namespace OAI.NumberTheory.Beal.Rate
open Real

/-- Outside the polynomial scale a single coarse estimate suffices. -/
public theorem r_le_exp (g : Rate) {x : ℝ} (hx : g.r 2 ≤ x) : g.r 10000000000 ≤ exp x := by
  rw [← log_le_log_iff (g.r_pos _) (exp_pos _), log_exp, g.log_r]
  norm_num
  rates [log_le_sub_one_of_pos (g.r_pos 1)]

public theorem exp_le_r (g : Rate) {x : ℝ} (hx : x ≤ -g.r 2) : exp x ≤ g.r (-10000000000) := by
  rw [g.r_neg, ← inv_inv (exp x), ← exp_neg]
  exact inv_anti₀ (g.r_pos _) (g.r_le_exp (le_neg.mpr hx))

end OAI.NumberTheory.Beal.Rate
