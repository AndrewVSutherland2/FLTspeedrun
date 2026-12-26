module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
public meta import OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
public meta import Lean.Elab.Tactic.ElabTerm

/-!
# Slack bound tactic for the tensor-network diagonal

Implementation: the two passes `proveIneq`, direct and log, recursively
construct certificates for coarse upper bounds on the LHS and lower bounds
on the RHS. Bounds in direct mode are single monomials `c*T^t*B(b)*N^n`;
in log mode two to the power of such a monomial. See `Cert`, `G`.
The `derive` procedure handles operations on naturals (shallow pattern
matching plus unfolding), whole constant subexpressions where needed, and
`Scale` projections. Also provided are hints on compound expressions or
variables. The output is an ordinary proof term, using in particular the
monomial comparison rules in BoundCore.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

section

variable (s : Scale) (x y : ℕ) (a b : G)

/-- A strictly smaller grade contributes at most one unit of the larger.
Only one coefficient needs to change. -/
public theorem addSmallLeft (h : x ≤ v s a) (h' : y ≤ v s b)
    (hd : dom a (b.coef 1) = true) : x+y ≤ v s (b.coef (1+b.c)) := by
  rw [v_add]
  exact Nat.add_le_add (h.trans (lt_of_dom s _ _ hd).le) h'

public theorem addSmallRight (h : x ≤ v s a) (h' : y ≤ v s b)
    (hd : dom b (a.coef 1) = true) : x+y ≤ v s (a.coef (a.c+1)) := by
  rw [v_add]
  exact Nat.add_le_add h (h'.trans (lt_of_dom s _ _ hd).le)

public theorem compareGrades (h : x ≤ v s a) (h' : v s b ≤ y)
    (hd : dom a b = true) : x < y :=
  h.trans_lt ((lt_of_dom s _ _ hd).trans_le h')

end

public meta section

open Lean Elab Meta Tactic

/-- A leaf bound to use (supplied hypothesis or lemma). -/
private structure Hint where
  lhs : Expr
  rhs : Expr
  le : Expr

/-- Proof of `R upper x z`, where `z` is `v s gr` if in direct mode,
`2^(v s gr)` in logarithmic mode. -/
private structure Cert where
  x : Expr
  gr : G
  pr : Expr
deriving Inhabited

private def app (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

/-- The scale indices are sums and differences of a few powers of ten.
Keep that structure in the proof term. Balanced digits encode a subtraction
such as 10^1000 − 10^900 without a long string of nines. -/
private def lit (n : Nat) : Expr := Id.run do
  if n.log2 < 160 then return mkRawNatLit n
  let base := 10^20
  let mut terms := []
  let mut x := n
  let mut k := 0
  while x != 0 do
    let d := x % base
    let neg := decide (base / 2 < d)
    x := x / base + (if neg then 1 else 0)
    if d != 0 then
      terms := (k, if neg then base - d else d, neg) :: terms
      if terms.length > 6 then return mkRawNatLit n
    k := k + 20
  -- Starting with the most significant digit, every partial sum is positive.
  let mut e := none
  for (i, c, neg) in terms do
    let power := app ``Nat.pow #[mkRawNatLit 10, mkRawNatLit i]
    let t := if i == 0 then mkRawNatLit c else if c == 1 then power
      else app ``Nat.mul #[mkRawNatLit c, power]
    e := some (match e with
      | none => t
      | some y => app (if neg then ``Nat.sub else ``Nat.add) #[y,t])
  return e.getD (mkRawNatLit n)

private def truth : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``true)

private def ge (g : G) := app ``G.mk #[lit g.n, lit g.b, lit g.t, lit g.c]

private def ve (s : Expr) (log : Bool) (g : G) : Expr :=
  let v := app ``v #[s, ge g]
  if log then app ``Nat.pow #[lit 2, v] else v

private def lexLE (a b : G) : Bool := a.c == 0 || a == b || dom a b

private def cmp (s : Expr) (log strict : Bool) (a b : G) : MetaM Expr := do
  let x := ve s log a
  let y := ve s log b
  if !strict && a == b then return app ``Nat.le_refl #[x]
  if dom a b then
    let mut h := app ``lt_of_dom #[s, ge a, ge b, truth]
    if log then h := app ``two_lt #[ve s false a, ve s false b, h]
    if strict then return h
    return app ``Nat.le_of_lt #[x, y, h]
  if !strict && a.c == 0 && b.c == 0 then
    let h := app ``le_of_zeros #[s, ge a, ge b]
    if log then return app ``R_two #[toExpr true, ve s false a, ve s false b, h]
    return h
  throwError "not enough slack comparing {repr a} to {repr b}"

private structure Mode where
  s : Expr
  log : Bool
  up : Bool

private def Mode.v (m : Mode) (a : G) : Expr := ve m.s m.log a

private def changeGrade (m : Mode) (a : Cert) (g : G) : MetaM Cert := do
  if a.gr == g then return a
  let h ← if m.up then cmp m.s m.log false a.gr g else cmp m.s m.log false g a.gr
  return ⟨a.x, g, app ``R_trans #[toExpr m.up, a.x, m.v a.gr, m.v g, a.pr, h]⟩

private def trans (m : Mode) (x h : Expr) (a : Cert) : Cert :=
  ⟨x, a.gr, app ``R_trans #[toExpr m.up, x, a.x, m.v a.gr, h, a.pr]⟩

private def unitCoef (m : Mode) (a : Cert) : MetaM Cert :=
  if a.gr.c ≤ 1 then pure a
  else if m.up then changeGrade m a {a.gr with c := 1, t := a.gr.t + 1}
  else changeGrade m a (a.gr.coef 1)

private def trim (m : Mode) (a : Cert) : MetaM Cert :=
  if a.gr.c.log2 > 6000 then unitCoef m a else pure a

private def align (m : Mode) (a b : Cert) : MetaM (Cert × Cert) := do
  if a.gr.coef 0 == b.gr.coef 0 then return (a,b)
  let newCoef (c : Nat) := if c == 0 || !m.up then 0 else 1
  if lexLE a.gr b.gr then
    return (← changeGrade m a (b.gr.coef (newCoef a.gr.c)), b)
  else
    return (a, ← changeGrade m b (a.gr.coef (newCoef b.gr.c)))

private def ofEq (m : Mode) (x : Expr) (g : G) (e : Expr) : Cert :=
  ⟨x, g, app ``R_of_eq #[toExpr m.up, x, m.v g, e]⟩

private def litDirect (s : Expr) (up : Bool) (x : Expr) (c : Nat) : Cert :=
  ofEq ⟨s,false,up⟩ x ⟨0,0,0,c⟩ (app ``v_lit #[s, lit c])

private def litCert (m : Mode) (x : Expr) (c : Nat) : MetaM Cert := do
  if !m.log then return litDirect m.s m.up x c
  if m.up then return ⟨x,⟨0,0,0,c⟩,app ``L_lit #[m.s,lit c]⟩
  if c == 2 then return ofEq m x ⟨0,0,0,1⟩ (app ``L_two #[m.s])
  throwError "expected a power of two on the right"

private def addGrades (m : Mode) (x : Expr) (a b : Cert) : MetaM Cert := do
  if m.up && !m.log && a.gr.c != 0 && b.gr.c != 0 then
    let args := #[m.s, a.x, b.x, ge a.gr, ge b.gr, a.pr, b.pr, truth]
    if dom a.gr (b.gr.coef 1) then
      return ⟨x, b.gr.coef (1 + b.gr.c), app ``addSmallLeft args⟩
    if dom b.gr (a.gr.coef 1) then
      return ⟨x, a.gr.coef (a.gr.c + 1), app ``addSmallRight args⟩
  let (a,b) ← align m a b
  let pr := app (if m.log then ``L_mul else ``R_add)
    #[m.s, toExpr m.up, a.x, b.x, ge a.gr, lit a.gr.c, lit b.gr.c, a.pr, b.pr]
  return ⟨x, a.gr.coef (a.gr.c+b.gr.c), pr⟩

/-- Only reduce closed scale indices and small exponents. -/
private def num (x : Expr) : MetaM Nat := do
  if x.hasFVar then throwError "variable exponent {x}"
  let some n := (← withTransparency .all <| whnf x).rawNatLit?
    | throwError "expected a closed numeral, got {x}"
  return n

private def topPair (m : Mode) (a b : Cert) : MetaM (Cert × Cert) := do
  if lexLE a.gr b.gr then return (← changeGrade m a b.gr, b)
  return (a, ← changeGrade m b a.gr)

private def logAdd (m : Mode) (x : Expr) (a b : Cert) : MetaM Cert := do
  let (a,b) ← topPair m a b
  let y := ve m.s false a.gr
  let z := app ``Nat.add #[y,lit 1]
  let h := app ``L_add #[a.x,b.x,y,a.pr,b.pr]
  let d ← addGrades {m with log := false} z
    ⟨y,a.gr,app ``Nat.le_refl #[y]⟩ (litDirect m.s true (lit 1) 1)
  return trans m x h
    ⟨app ``Nat.pow #[lit 2,z],d.gr,app ``R_two #[toExpr true,z,ve m.s false d.gr,d.pr]⟩

private abbrev M := StateRefT (Std.HashMap (Bool × Bool × Expr) (Option Cert)) MetaM

private def clean (x : Expr) := x.cleanupAnnotations.headBeta.cleanupAnnotations

/-- A single unfolding or head reduction (avoid calling whnf on a
potentially enormous arithmetic expression). -/
private def step? (e : Expr) : MetaM (Option Expr) := e.withApp fun f as => do
  match f with
  | .letE _ _ v b _ => return some (mkAppN (b.instantiate1 v) as)
  | .mdata _ b => return some (mkAppN b as)
  | .lam .. => return if as.isEmpty then none else some e.headBeta
  | .fvar id => return (← id.getDecl).value? |>.map (mkAppN · as)
  | .const .. => delta? e
  | .proj .. => return (← reduceProj? f).map (mkAppN · as)
  | _ => return none

/-- Ordinary and exponential estimates share one recursion. After taking
a logarithm, multiplication adds grades and exponentiation multiplies them.
Retain shared subexpressions across the estimate of each side. -/
private partial def derive (hs : Array Hint) (m : Mode) (x : Expr) : M Cert := withIncRecDepth do
  checkSystem "diag_bound"
  let x := clean x
  let k := (m.up, m.log, x)
  if let some oc := (← get).get? k then
    let some c := oc | throwError "recursion at {x}"
    return c
  modify (·.insert k none)
  let c ← trim m (← go x)
  modify (·.insert k (some c))
  return c
where
  go (x : Expr) : M Cert := do
    let recCall := derive hs m
    if m.up then
      if let some h := hs.find? (·.lhs == x) then
        return trans m x h.le (← recCall h.rhs)
    if let some c := x.nat? <|> x.rawNatLit? then return ← litCert m x c
    let add (y z : Expr) : M Cert := do
      let a ← recCall y
      let b ← recCall z
      if !m.log then addGrades m x a b
      else if m.up then logAdd m x a b
      else throwError "unsupported lower log estimate {x}"
    let mul (y z : Expr) : M Cert := do
      let a ← recCall y
      let b ← recCall z
      if m.log then addGrades m x a b
      else return ⟨x,a.gr.mul b.gr,app ``R_mul #[m.s,toExpr m.up,y,z,ge a.gr,ge b.gr,a.pr,b.pr]⟩
    let pow (y z : Expr) : M Cert := do
      let a ← recCall y
      if m.log then
        let b ← derive hs {m with log := false} z
        return ⟨x,a.gr.mul b.gr,app ``L_pow #[m.s,toExpr m.up,y,z,ge a.gr,ge b.gr,a.pr,b.pr]⟩
      let k ← num z
      if k > 6000 then throwError "exponent exceeds cap"
      let a ← if k * (a.gr.c.log2+1) > 15000 then unitCoef m a else pure a
      return ⟨x,a.gr.pow k,app ``R_pow #[m.s,toExpr m.up,y,lit k,ge a.gr,a.pr]⟩
    let loss (y z : Expr) (th : Name) : M Cert := do
      if !x.hasFVar then return ← litCert m x (← num x)
      unless m.up do throwError "unsupported lower bound {x}"
      return trans m x (app th #[y,z]) (← recCall y)
    let check (s : Expr) : MetaM Unit := do
      unless ← isDefEq s m.s do throwError "scale mismatch"
    match_expr x with
    | Scale.B s i =>
      check s
      let n ← num i
      if m.log then return ofEq m x ⟨0,0,1,n⟩ (app ``L_B #[m.s,lit n])
      return ofEq m x ⟨0,n,0,1⟩ (app ``v_B #[m.s,lit n])
    | Scale.N s =>
      check s
      if m.log then return ofEq m x ⟨0,1000000,0,1⟩ (app ``L_N #[m.s])
      return ofEq m x ⟨1,0,0,1⟩ (app ``v_N #[m.s])
    | Scale.T s =>
      check s
      if m.log && !m.up then throwError "unsupported lower log estimate {x}"
      if m.log then return ⟨x,⟨0,0,1,1⟩,app ``L_T #[m.s]⟩
      return ofEq m x ⟨0,0,1,1⟩ (app ``v_T #[m.s])
    | HAdd.hAdd _ _ _ _ y z => add y z
    | HMul.hMul _ _ _ _ y z => mul y z
    | HPow.hPow _ _ _ _ y z => pow y z
    | HSub.hSub _ _ _ _ y z => loss y z ``Nat.sub_le
    | HDiv.hDiv _ _ _ _ y z => loss y z ``Nat.div_le_self
    | Max.max _ _ y z =>
      if !m.up then return trans m x (app ``Nat.le_max_right #[y,z]) (← recCall z)
      let (a,b) ← topPair m (← recCall y) (← recCall z)
      return ⟨x,a.gr,app ``Nat.max_le_of_le_of_le #[y,z,m.v a.gr,a.pr,b.pr]⟩
    | Nat.add y z => add y z
    | Nat.mul y z => mul y z
    | Nat.pow y z => pow y z
    | Nat.succ y => add y (lit 1)
    | Nat.zero => litCert m x 0
    | _ =>
      let some y ← step? x
        | throwError "unsupported term {x}"
      return { (← recCall y) with x }

private def ineq (e : Expr) : MetaM (Bool × Expr × Expr) := do
  let r ← match_expr clean e with
  | LE.le _ _ x y => pure (false,x,y)
  | LT.lt _ _ x y => pure (true,x,y)
  | GE.ge _ _ x y => pure (false,y,x)
  | GT.gt _ _ x y => pure (true,y,x)
  | Nat.le x y => pure (false,x,y)
  | Nat.lt x y => pure (true,x,y)
  | _ => throwError "expected Nat inequality, got {e}"
  unless ← isDefEq (← inferType r.2.1) (mkConst ``Nat) do
    throwError "expected Nat inequality, got {e}"
  return r

private def proveIneq (hs : Array Hint) (s : Expr) (log strict : Bool) (x y : Expr) :
    MetaM Expr := do
  let (pr, _) ← StateRefT'.run (s := ({} : Std.HashMap _ _)) do
    let a ← derive hs ⟨s,log,true⟩ x
    let b ← derive hs ⟨s,log,false⟩ y
    if !log && dom a.gr b.gr then
      let h := app ``compareGrades #[s, x, y, ge a.gr, ge b.gr, a.pr, b.pr, truth]
      if strict then return h
      return app ``Nat.le_of_lt #[x, y, h]
    let h ← cmp s log strict a.gr b.gr
    let x' := ve s log a.gr
    let y' := ve s log b.gr
    if strict then
      return app ``Nat.lt_of_le_of_lt #[x,x',y,a.pr,
        app ``Nat.lt_of_lt_of_le #[x',y',y,h,b.pr]]
    return app ``Nat.le_trans #[x,x',y,a.pr,app ``Nat.le_trans #[x',y',y,h,b.pr]]
  return pr

/--
`diag_bound s [h₁, h₂, ...]` attempts a slack `Nat` growth comparison.

* Goal: ≤ or <, no metavariables. `s` is the scale.
* Hints (brackets optional if none): upper bounds. Used
  by matching the pertinent side **syntactically** (first match). Strictness ignored.
  Do not introduce cycles.
* Plus, times, small natural powers, max (on the right only the second argument is used).
    `s.B i` with `i` closed evaluable, `s.T`, `s.N`.
  Subtraction and division: coarse upper bound unless constant.
  Unfolds definitions (so keep the goal tidy, all extra terms covered by hints).
  Fallback via log estimates when the right side is a power of two,
  a scale budget, or the processor count.
* Coarse lexicographic monomial arithmetic, so allow plenty of slack.
  If there are large common factors (especially with the fallback), consider
  cancelling first.
* Use only on ordinary natural arithmetic. E.g., if a notation like `x^k`
  uses other types or nonstandard instances, may yield a kernel type error.
  Suggest file-local `set_option exponentiation.threshold 6000` to help
  definitional equality checks *during elaboration* of statements involving
  large concrete numbers like `10^1000`. As throughout, keep concrete numbers
  (after unfolding) modest in bit-size, and take care around unary recursion.
  In particular aim to keep any huge concrete arithmetic subexpressions
  (including B indices) syntactically closed, to mitigate defeq risks.
-/
syntax (name := diagBound) "diag_bound " term:max (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| diag_bound $s $[[$hs,*]]?) =>
      closeMainGoalUsing `diagBound fun goal _ => do
        let goal ← instantiateMVars goal
        if goal.hasMVar then throwError "expected goal without metavariables"
        let (strict,x,y) ← ineq goal
        let scale ← elabTermEnsuringType s (some (mkConst ``Scale))
        let scale ← instantiateMVars scale
        if scale.hasMVar then throwError "unexpected metavariable in scale"
        let hints ← ((hs.map (·.getElems)).getD #[]).mapM fun t => do
          let h ← instantiateMVars (← elabTerm t none)
          if h.hasMVar then throwErrorAt t "unexpected metavariable in hint"
          let ty ← instantiateMVars (← inferType h)
          let (strict,x,y) ← ineq ty
          return Hint.mk (clean x) (clean y) (if strict then app ``Nat.le_of_lt #[x,y,h] else h)
        try
          proveIneq hints scale false strict x y
        catch a =>
          try proveIneq hints scale true strict x y
          catch b => throwError
              "diag_bound failed. Direct: {a.toMessageData}\nLog: {b.toMessageData}"

end

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
