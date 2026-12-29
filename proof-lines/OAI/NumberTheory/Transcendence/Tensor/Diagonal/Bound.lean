module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

/-!
# Slack bounds for the tensor-network diagonal

`diag_bound s rfl` proves a slack `Nat` growth comparison `x ≤ y` or `x < y` at the scale `s`.
The last argument is the computed comparison; use `by decide +kernel` instead of `rfl` where that
exceeds the recursion depth of the elaborator.

Implementation: instance search for `Est s x e` reads the two sides as expressions `e : Exp`.
Two passes over these expressions, direct and log, compute coarse upper bounds on the LHS and
lower bounds on the RHS. Bounds in direct mode are single monomials `c*T^t*B(b)*N^n`; in log mode
two to the power of such a monomial. See `G`, `Exp.direct`, `Exp.log`. The kernel evaluates the
passes and compares the results, by the monomial comparison rules in BoundCore.

* Goal: ≤ or <, no metavariables. `s` is the scale.
* Hints are upper bounds, given before by `haveI := diag_hint s h` with `h : a ≤ b`. Used
  by matching `a` **syntactically** (last match) on the left side and in `b` of later hints.
* Plus, times, small natural powers, max (on the right only the second argument is used).
    `s.B i` with `i` closed evaluable, `s.T`, `s.N`.
  Subtraction and division: coarse upper bound unless constant.
  Definitions are unfolded if they have an instance of `Unfold`; other terms have to be closed or
  covered by hints. Fallback via log estimates when the right side is a power of two,
  a scale budget, or the processor count.
* Coarse lexicographic monomial arithmetic, so allow plenty of slack.
  If there are large common factors (especially with the fallback), consider
  cancelling first.
* Suggest file-local `set_option exponentiation.threshold 6000` to help
  definitional equality checks *during elaboration* of statements involving
  large concrete numbers like `10^1000`. As throughout, keep concrete numbers
  (after unfolding) modest in bit-size, and take care around unary recursion.
  In particular aim to keep any huge concrete arithmetic subexpressions
  (including B indices) syntactically closed, to mitigate defeq risks.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
@[expose] public section

def same (a b : G) : Bool := a.n == b.n && a.b == b.b && a.t == b.t && a.c == b.c

/-- Comparison of grades, with everything above zero. -/
def lexLE (a b : G) : Bool := a.c == 0 || same a b || dom a b

/-- Replace the grade `a` by the weaker `g`. -/
def change (up : Bool) (a g : G) : Option G :=
  if cond up (lexLE a g) (lexLE g a) then some g else none

def unitCoef (up : Bool) (a : G) : Option G :=
  if a.c ≤ 1 then some a
  else change up a (if up then {a with c := 1, t := a.t + 1} else a.coef 1)

/-- Drop the coefficient if it is too large. -/
def trim (up : Bool) (a : G) : Option G := if a.c.log2 > 6000 then unitCoef up a else some a

def newCoef (up : Bool) (c : ℕ) : ℕ := if c == 0 || !up then 0 else 1

/-- Grade of a sum. The smaller grade is first changed to the larger one. -/
def add (up : Bool) (a b : G) : Option G :=
  if same (a.coef 0) (b.coef 0) then some (a.coef (a.c + b.c))
  else if lexLE a b then
    (change up a (b.coef (newCoef up a.c))).map fun _ => b.coef (newCoef up a.c + b.c)
  else (change up b (a.coef (newCoef up b.c))).map fun _ => a.coef (a.c + newCoef up b.c)

/-- A common upper bound. -/
def top (a b : G) : Option G :=
  if lexLE a b then some b else if lexLE b a then some a else none

/-- Expressions in the scale. -/
inductive Exp
  | lit (n : ℕ) | T | N | B (i : ℕ)
  | add (a b : Exp) | mul (a b : Exp) | pow (a b : Exp) | max (a b : Exp)
  | sub (a b : Exp) | div (a b : Exp)
  /-- A term known only up to an upper bound. -/
  | bound (a : Exp)

namespace Exp
/-- Value of a constant. -/
def num : Exp → Option ℕ
  | lit n => some n
  | add a b => a.num.bind fun x => b.num.map fun y => x + y
  | mul a b => a.num.bind fun x => b.num.map fun y => x * y
  | pow a b => a.num.bind fun x => b.num.map fun y => x ^ y
  | sub a b => a.num.bind fun x => b.num.map fun y => x - y
  | div a b => a.num.bind fun x => b.num.map fun y => x / y
  | _ => none

/-- Direct estimate, from above if `up`, else from below. -/
def direct (up : Bool) : Exp → Option G
  | lit n => trim up ⟨0,0,0,n⟩
  | T => some ⟨0,0,1,1⟩
  | N => some ⟨1,0,0,1⟩
  | B i => some ⟨0,i,0,1⟩
  | add a b => (a.direct up).bind fun g => (b.direct up).bind fun h =>
      (BoundCore.add up g h).bind (trim up)
  | mul a b => (a.direct up).bind fun g => (b.direct up).bind fun h => trim up (g.mul h)
  | pow a b => b.num.bind fun k => if k > 6000 then none else (a.direct up).bind fun g =>
      (if k * (g.c.log2 + 1) > 15000 then unitCoef up g else some g).bind fun g => trim up (g.pow k)
  | max a b => if up then (a.direct up).bind fun g => (b.direct up).bind (top g) else b.direct up
  | sub a b => match (sub a b).num with
    | some n => trim up ⟨0,0,0,n⟩
    | none => if up then a.direct up else none
  | div a b => match (div a b).num with
    | some n => trim up ⟨0,0,0,n⟩
    | none => if up then a.direct up else none
  | bound a => if up then a.direct up else none

def litLog (up : Bool) (n : ℕ) : Option G :=
  if up then trim up ⟨0,0,0,n⟩ else if n = 2 then some ⟨0,0,0,1⟩ else none

/-- Estimate of the logarithm. Multiplication adds grades and exponentiation multiplies them. -/
def log (up : Bool) : Exp → Option G
  | lit n => litLog up n
  | T => if up then some ⟨0,0,1,1⟩ else none
  | N => some ⟨0,1000000,0,1⟩
  | B i => some ⟨0,0,1,i⟩
  | add a b => if up then (a.log up).bind fun g => (b.log up).bind fun h =>
      (top g h).bind fun g => (BoundCore.add up g ⟨0,0,0,1⟩).bind (trim up) else none
  | mul a b => (a.log up).bind fun g => (b.log up).bind fun h =>
      (BoundCore.add up g h).bind (trim up)
  | pow a b => (a.log up).bind fun g => (b.direct up).bind fun h => trim up (g.mul h)
  | max a b => if up then (a.log up).bind fun g => (b.log up).bind (top g) else b.log up
  | sub a b => match (sub a b).num with
    | some n => litLog up n
    | none => if up then a.log up else none
  | div a b => match (div a b).num with
    | some n => litLog up n
    | none => if up then a.log up else none
  | bound a => if up then a.log up else none

def compare (strict : Bool) : Option G → Option G → Bool
  | some a, some b => cond strict (dom a b) (lexLE a b)
  | _, _ => false

/-- There is enough slack between `a` and `b`, directly or after taking logarithms. -/
def check (strict : Bool) (a b : Exp) : Bool :=
  compare strict (a.direct true) (b.direct false) || compare strict (a.log true) (b.log false)
end Exp

section
variable {s : Scale} {up : Bool} {a b g : G} {x y : ℕ}

theorem eq_of_same (h : same a b = true) : a = b := by
  cases a; cases b
  simpa [same, and_assoc] using h

theorem v_le (h : lexLE a b = true) : v s a ≤ v s b := by
  simp only [lexLE, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · simp [v_eq, h]
  · rw [eq_of_same h]
  · exact (lt_of_dom s a b h).le

variable {f : ℕ → ℕ} (hf : Monotone f)
include hf

theorem R_change (h : change up a b = some g) (hx : R up x (f (v s a))) : R up x (f (v s g)) := by
  unfold change at h
  split at h <;> [skip; contradiction]
  obtain rfl := Option.some.inj h
  refine R_trans _ _ _ _ hx ?_
  cases up <;> exact hf (v_le ‹_›)

theorem R_unitCoef (h : unitCoef up a = some g) (hx : R up x (f (v s a))) :
    R up x (f (v s g)) := by
  unfold unitCoef at h
  split at h
  · rwa [← Option.some.inj h]
  · exact R_change hf h hx

theorem R_trim (h : trim up a = some g) (hx : R up x (f (v s a))) : R up x (f (v s g)) := by
  unfold trim at h
  split at h
  · exact R_unitCoef hf h hx
  · rwa [← Option.some.inj h]

theorem R_top (h : top a b = some g) (hx : R true x (f (v s a))) (hy : R true y (f (v s b))) :
    R true x (f (v s g)) ∧ R true y (f (v s g)) := by
  unfold top at h
  split at h
  · obtain rfl := Option.some.inj h
    exact ⟨hx.trans (hf (v_le ‹_›)), hy⟩
  split at h <;> [skip; contradiction]
  obtain rfl := Option.some.inj h
  exact ⟨hx, hy.trans (hf (v_le ‹_›))⟩

/-- The grade of a sum, for the operation `op` that corresponds to addition under `f`. -/
theorem R_sum {op : ℕ → ℕ → ℕ} (ho : ∀ {a b c d}, a ≤ b → c ≤ d → op a c ≤ op b d)
    (hfo : ∀ m n, f (m + n) = op (f m) (f n)) (h : add up a b = some g)
    (hx : R up x (f (v s a))) (hy : R up y (f (v s b))) : R up (op x y) (f (v s g)) := by
  have key {a : G} {p q} (hx : R up x (f (v s (a.coef p)))) (hy : R up y (f (v s (a.coef q)))) :
      R up (op x y) (f (v s (a.coef (p + q)))) := by
    rw [v_add, hfo]
    cases up <;> exact ho hx hy
  unfold add at h
  split at h
  · have e : a.coef b.c = b := by
      have e := eq_of_same ‹_›
      cases a; cases b; simp_all [G.coef]
    obtain rfl := Option.some.inj h
    exact key hx (e.symm ▸ hy)
  split at h <;> obtain ⟨g', hg, rfl⟩ := Option.map_eq_some_iff.mp h
  · have e : g' = b.coef (newCoef up a.c) := by
      unfold change at hg; split at hg <;> [exact (Option.some.inj hg).symm; contradiction]
    exact key (e ▸ R_change hf hg hx) hy
  · have e : g' = a.coef (newCoef up b.c) := by
      unfold change at hg; split at hg <;> [exact (Option.some.inj hg).symm; contradiction]
    exact key hx (e ▸ R_change hf hg hy)
end

/-- The expression `e` describes the number `x`, up to an upper bound for `Exp.bound`. -/
class Est (s : Scale) (x : ℕ) (e : outParam Exp) : Prop where
  num {n} : e.num = some n → x = n
  direct {up g} : e.direct up = some g → R up x (v s g)
  log {up g} : e.log up = some g → R up x (2 ^ v s g)

/-- Unfold the definition `x` to `y` in slack bounds. -/
class Unfold (x : ℕ) (y : outParam ℕ) : Prop where
  eq : x = y

section
variable {s : Scale} {x y : ℕ} {e f : Exp}
theorem id_mono : Monotone (id : ℕ → ℕ) := monotone_id
theorem two_mono : Monotone (2 ^ · : ℕ → ℕ) := fun _ _ => Nat.pow_le_pow_right (by decide)

theorem direct_lit {up n g} (h : trim up ⟨0,0,0,n⟩ = some g) : R up n (v s g) :=
  R_trim (f := id) id_mono h (R_of_eq _ _ _ (v_lit s n))
theorem log_lit {up n g} (h : Exp.litLog up n = some g) : R up n (2 ^ v s g) := by
  unfold Exp.litLog at h
  cases up
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> [skip; contradiction]
    obtain rfl := Option.some.inj h
    subst n
    exact R_of_eq _ _ _ (L_two s)
  · exact R_trim (f := (2 ^ ·)) two_mono h (L_lit s n)

/-- Any other term has to be a closed numeral that the kernel can evaluate. -/
instance (priority := 10) : Est s x (.lit x) where
  num h := Option.some.inj h
  direct := direct_lit
  log := log_lit

instance (priority := 50) [h : Unfold x y] [Est s y e] : Est s x e := h.eq ▸ ‹Est s y e›

instance : Est s s.T .T where
  num h := nomatch h
  direct h := Option.some.inj h ▸ R_of_eq _ _ _ (v_T s)
  log {up _} h := by
    cases up
    · contradiction
    · exact Option.some.inj h ▸ L_T s

instance : Est s s.N .N where
  num h := nomatch h
  direct h := Option.some.inj h ▸ R_of_eq _ _ _ (v_N s)
  log h := Option.some.inj h ▸ R_of_eq _ _ _ (L_N s)

instance {i} : Est s (s.B i) (.B i) where
  num h := nomatch h
  direct h := Option.some.inj h ▸ R_of_eq _ _ _ (v_B s i)
  log h := Option.some.inj h ▸ R_of_eq _ _ _ (L_B s i)

theorem num₂ {op : ℕ → ℕ → ℕ} [hx : Est s x e] [hy : Est s y f] {n}
    (h : (e.num.bind fun x => f.num.map fun y => op x y) = some n) : op x y = n := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [hx.num ha, hy.num hb]

instance [hx : Est s x e] [hy : Est s y f] : Est s (x + y) (.add e f) where
  num := num₂ (op := (· + ·)) (s := s)
  direct h := by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    exact R_trim (f := id) id_mono h (R_sum (f := id) id_mono (op := (· + ·)) Nat.add_le_add
      (fun _ _ => rfl) hc (hx.direct ha) (hy.direct hb))
  log {up _} h := by
    cases up <;> [contradiction; skip]
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    have ht := R_top (f := (2 ^ ·)) two_mono hc (hx.log ha) (hy.log hb)
    refine R_trim (f := (2 ^ ·)) two_mono h ((L_add _ _ _ ht.1 ht.2).trans (two_mono ?_))
    exact R_sum (f := id) id_mono (op := (· + ·)) Nat.add_le_add (fun _ _ => rfl) hd
      le_rfl (v_lit s 1).le

instance [hx : Est s x e] [hy : Est s y f] : Est s (x * y) (.mul e f) where
  num := num₂ (op := (· * ·)) (s := s)
  direct h := by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    exact R_trim (f := id) id_mono h (R_mul s _ _ _ _ _ (hx.direct ha) (hy.direct hb))
  log h := by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    exact R_trim (f := (2 ^ ·)) two_mono h (R_sum (f := (2 ^ ·)) two_mono (op := (· * ·))
      Nat.mul_le_mul (fun _ _ => Nat.pow_add ..) hc (hx.log ha) (hy.log hb))

instance [hx : Est s x e] [hy : Est s y f] : Est s (x ^ y) (.pow e f) where
  num := num₂ (op := (· ^ ·)) (s := s)
  direct h := by
    obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := hy.num hk
    split at h <;> [contradiction; skip]
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    refine R_trim (f := id) id_mono h (R_pow s _ _ _ _ ?_)
    split at hb
    · exact R_unitCoef (f := id) id_mono hb (hx.direct ha)
    · exact Option.some.inj hb ▸ hx.direct ha
  log h := by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    exact R_trim (f := (2 ^ ·)) two_mono h (L_pow s _ _ _ _ _ (hx.log ha) (hy.direct hb))

instance [hx : Est s x e] [hy : Est s y f] : Est s (max x y) (.max e f) where
  num h := nomatch h
  direct {up _} h := by
    cases up
    · exact (hy.direct (up := false) h).trans (Nat.le_max_right ..)
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    exact max_le_iff.mpr (R_top (f := id) id_mono h (hx.direct ha) (hy.direct hb))
  log {up _} h := by
    cases up
    · exact (hy.log (up := false) h).trans (Nat.le_max_right ..)
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    exact max_le_iff.mpr (R_top (f := (2 ^ ·)) two_mono h (hx.log ha) (hy.log hb))

/-- For `x - y` and `x / y` use the value of a constant, else bound by `x`. -/
theorem Est.lossy {z : ℕ} {e' : Exp} [hx : Est s x e] (hz : z ≤ x)
    (num : ∀ {n}, e'.num = some n → z = n)
    (direct : ∀ up, e'.direct up = match e'.num with
      | some n => trim up ⟨0,0,0,n⟩
      | none => if up then e.direct up else none)
    (log : ∀ up, e'.log up = match e'.num with
      | some n => Exp.litLog up n
      | none => if up then e.log up else none) : Est s z e' where
  num := num
  direct {up _} h := by
    rw [direct] at h
    split at h
    · exact num ‹_› ▸ direct_lit h
    cases up <;> [contradiction; exact hz.trans (hx.direct (up := true) h)]
  log {up _} h := by
    rw [log] at h
    split at h
    · exact num ‹_› ▸ log_lit h
    cases up <;> [contradiction; exact hz.trans (hx.log (up := true) h)]

instance [Est s x e] [Est s y f] : Est s (x - y) (.sub e f) :=
  .lossy (x := x) (e := e) (Nat.sub_le ..) (num₂ (op := (· - ·)) (s := s))
    (fun _ => rfl) (fun _ => rfl)
instance [Est s x e] [Est s y f] : Est s (x / y) (.div e f) :=
  .lossy (x := x) (e := e) (Nat.div_le_self ..) (num₂ (op := (· / ·)) (s := s))
    (fun _ => rfl) (fun _ => rfl)

variable (s) in
/-- Use `x ≤ y` in upper bounds. -/
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.diag_hint (h : x ≤ y)
    [hy : Est s y e] : Est s x (.bound e) where
  num h := nomatch h
  direct {up _} hg := by
    cases up <;> [contradiction; exact h.trans (hy.direct (up := true) hg)]
  log {up _} hg := by
    cases up <;> [contradiction; exact h.trans (hy.log (up := true) hg)]
end

/-- The proposition `p` is `x ≤ y` or, if `strict`, `x < y`. -/
class Ineq (p : Prop) (strict : outParam Bool) (x y : outParam ℕ) : Prop where
  of : cond strict (x < y) (x ≤ y) → p
instance {x y : ℕ} : Ineq (x ≤ y) false x y := ⟨id⟩
instance {x y : ℕ} : Ineq (x < y) true x y := ⟨id⟩

theorem of_compare {s : Scale} {strict} {x y : ℕ} {f : ℕ → ℕ} (hf : StrictMono f) {a b : Option G}
    (h : Exp.compare strict a b = true) (ha : ∀ {g}, a = some g → R true x (f (v s g)))
    (hb : ∀ {g}, b = some g → R false y (f (v s g))) : cond strict (x < y) (x ≤ y) := by
  match a, b with
  | some a, some b =>
    cases strict
    · exact (ha rfl).trans ((hf.monotone (v_le h)).trans (hb rfl))
    · exact (ha rfl).trans_lt ((hf (lt_of_dom s _ _ h)).trans_le (hb rfl))
  | none, _ => contradiction
  | some _, none => contradiction

/-- Slack growth comparison at the scale `s`, see above. -/
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.diag_bound (s : Scale)
    {p : Prop} {strict : Bool} {x y : ℕ} {e f : Exp} [hp : Ineq p strict x y]
    [hx : Est s x e] [hy : Est s y f] (h : Exp.check strict e f = true) : p := by
  refine hp.of ?_
  rcases (Bool.or_eq_true ..).mp h with h | h
  · exact of_compare (f := id) strictMono_id h hx.direct hy.direct
  · exact of_compare (f := (2 ^ ·)) (fun _ _ => two_lt) h hx.log hy.log
end
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
