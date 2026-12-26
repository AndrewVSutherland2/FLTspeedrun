module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Spectral
import OAI.Arithmetic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal

section

open Real

variable {p : ℕ} {a b c : ℝ}

variable {K : Type*} [NormedField K] {x y : K}

theorem VBound.zero : VBound p (0 : K) a := by
  rw [VBound, norm_zero]
  positivity

theorem VExact.one : VExact p (1 : K) 0 := by simp [VExact]

theorem VBound.of_norm_le (hx : VBound p x a) (h : ‖y‖ ≤ ‖x‖) : VBound p y a := h.trans hx

theorem VExact.bound (hx : VExact p x a) : VBound p x a := le_of_eq hx

theorem VBound.neg (hx : VBound p x a) : VBound p (-x) a := by rwa [VBound, norm_neg]

theorem VExact.neg (hx : VExact p x a) : VExact p (-x) a := by rwa [VExact, norm_neg]

theorem VBound.add [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x + y) a :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem VBound.sub [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable [hp : Fact p.Prime]

private theorem p_one : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

private theorem p_pos : 0 < (p : ℝ) := zero_lt_one.trans p_one

theorem VBound.mono (hx : VBound p x a) (h : b ≤ a) : VBound p x b :=
  le_trans hx ((Real.rpow_le_rpow_left_iff p_one).2 (neg_le_neg h))

theorem VBound.add_min [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y b) : VBound p (x + y) (min a b) :=
  (hx.mono (min_le_left ..)).add (hy.mono (min_le_right ..))

theorem VBound.sub_min [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y b) : VBound p (x - y) (min a b) :=
  (hx.mono (min_le_left ..)).sub (hy.mono (min_le_right ..))

theorem VExact.bound_iff (hx : VExact p x a) : VBound p x b ↔ b ≤ a := by
  rw [VBound, hx, Real.rpow_le_rpow_left_iff p_one, neg_le_neg_iff]

theorem VExact.unique (hx : VExact p x a) (hx' : VExact p x b) : a = b :=
  le_antisymm (hx'.bound_iff.mp hx.bound) (hx.bound_iff.mp hx'.bound)

theorem VExact.norm_lt (hx : VExact p x a) (hy : VBound p y b) (h : a < b) : ‖y‖ < ‖x‖ := by
  rw [hx]
  exact lt_of_le_of_lt hy ((Real.rpow_lt_rpow_left_iff p_one).mpr (neg_lt_neg h))

theorem VExact.add_of_lt [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VBound p y b) (h : a < b) : VExact p (x + y) a := by
  have hlt := hx.norm_lt hy h
  rw [VExact, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hx]

theorem VExact.sub_of_ne [IsUltrametricDist K] (hx : VExact p x a) (hy : VExact p y b) (h : a ≠ b) :
    VExact p (x - y) (min a b) := by
  rw [sub_eq_add_neg]
  rcases h.lt_or_gt with h|h
  · rw [min_eq_left h.le]
    exact hx.add_of_lt hy.neg.bound h
  · rw [add_comm, min_eq_right h.le]
    exact hy.neg.add_of_lt hx.bound h

theorem VExact.ne (hx : VExact p x a) : x ≠ 0 := by
  rw [← norm_pos_iff, hx]
  exact Real.rpow_pos_of_pos p_pos _

theorem VBound.mul (hx : VBound p x a) (hy : VBound p y b) : VBound p (x * y) (a + b) := by
  rw [VBound, norm_mul, neg_add, Real.rpow_add p_pos]
  exact mul_le_mul hx hy (norm_nonneg _) (by positivity)

theorem VExact.mul (hx : VExact p x a) (hy : VExact p y b) : VExact p (x * y) (a + b) := by
  rw [VExact, norm_mul, neg_add, Real.rpow_add p_pos, hx, hy]

theorem VExact.inv (hx : VExact p x a) : VExact p x⁻¹ (-a) := by
  rw [VExact, norm_inv, hx, ← Real.rpow_neg p_pos.le]

theorem VBound.div (hx : VBound p x a) (hy : VExact p y b) : VBound p (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.bound

theorem VExact.div (hx : VExact p x a) (hy : VExact p y b) : VExact p (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

theorem VExact.cancel_left (hx : VExact p x a) (h : VBound p (x * y) (a + b)) : VBound p y b := by
  simpa only [mul_div_cancel_left₀ _ hx.ne, add_sub_cancel_left] using h.div hx

theorem VExact.pow (hx : VExact p x a) (n : ℕ) : VExact p (x^n) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact VExact.one
  | succ n ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul hx

theorem VExact.log_eq (hx : VExact p x a) : -log ‖x‖ / log p = a := by
  rw [hx, Real.log_rpow p_pos, neg_mul, neg_neg, mul_div_cancel_right₀ _
    (Real.log_pos p_one).ne']

theorem VExact.exists (hx : x ≠ 0) : ∃ a, VExact p x a := by
  refine ⟨-log ‖x‖ / log p, ?_⟩
  rw [VExact, Real.rpow_def_of_pos p_pos, neg_div, neg_neg, mul_div_cancel₀ _
    (Real.log_pos p_one).ne', Real.exp_log (norm_pos_iff.mpr hx)]

theorem VExact.of_pow {n : ℕ} (hx : VExact p (x^n) a) (hn : n ≠ 0) : VExact p x (a/n) := by
  obtain ⟨b,hb⟩ := VExact.exists (p:=p) (x:=x) (fun h => hx.ne (by rw [h, zero_pow hn]))
  rwa [hx.unique (hb.pow n), mul_div_cancel_left₀ _ (by exact_mod_cast hn)]

theorem VBound.coe {x : PadicAlgCl p} (h : VBound p x a) :
    VBound p (x : ℂ_[p]) a := by simpa [VBound] using h

theorem VExact.coe {x : PadicAlgCl p} (h : VExact p x a) :
    VExact p (x : ℂ_[p]) a := by simpa [VExact] using h

theorem VExact.natCast {n : ℕ} (hn : n ≠ 0) : VExact p (n : PadicAlgCl p) (padicValNat p n) := by
  rw [VExact, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn),
    ← Real.rpow_intCast, Int.cast_neg, Padic.valuation_natCast, Int.cast_natCast]

theorem VExact.self : VExact p (p : PadicAlgCl p) 1 := by
  simpa only [padicValNat.self hp.out.one_lt, Nat.cast_one] using
    VExact.natCast (p:=p) hp.out.ne_zero

theorem VExact.prime {q : ℕ} (hq : Nat.Prime q) :
    VExact p (q : PadicAlgCl p) (if p = q then 1 else 0) := by
  split
  next h => subst q; exact VExact.self
  next h =>
    have hv : padicValNat p q = 0 := padicValNat.eq_zero_of_not_dvd
      ((Nat.prime_dvd_prime_iff_eq hp.out hq).not.mpr h)
    simpa only [hv, Nat.cast_zero] using VExact.natCast (p:=p) hq.ne_zero

end

section

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b c d e f : ℝ}

/-! ## Fixed jet, linear proxy for the derivative -/

theorem VBound.congr {K : Type*} [Norm K] {x y : K} {p : ℕ}
    (hx : VBound p x a) (h : y = x) : VBound p y a := h.symm ▸ hx

namespace Jet

/-- Value and linear proxy for its jet at a given precision. -/
structure Proxy (j : Jet p) (x : PadicAlgCl p) (dx : ℂ_[p]) (a : ℝ) : Prop where
  val : VBound p x a
  err : VBound p (j.D x - dx) a

theorem D_zero (j : Jet p) : j.D 0 = 0 := by simpa using j.add 0 0

theorem D_one (j : Jet p) : VBound p (j.D 1) 0 := by
  simpa [VBound, PadicComplex.coe_eq] using j.mul 1 1

theorem add_err (j : Jet p) (hx : VBound p x a) (hy : VBound p y a) :
    VBound p (j.D (x + y) - j.D x - j.D y) a := (j.add x y).trans (max_le hx hy)

theorem proxy (j : Jet p) (hx : VBound p x a) : j.Proxy x (j.D x) a :=
  ⟨hx, by rw [sub_self]; exact VBound.zero⟩

namespace Proxy

variable {j : Jet p} {dx dy : ℂ_[p]}

theorem mono (hx : j.Proxy x dx a) (h : b ≤ a) : j.Proxy x dx b := ⟨hx.val.mono h, hx.err.mono h⟩

theorem one : j.Proxy 1 0 0 := ⟨VExact.one.bound, by rw [sub_zero]; exact j.D_one⟩

-- The errors in the two linear terms can be added before using the jet error.
private theorem combine {s u v du dv : ℂ_[p]} (h : VBound p (s - u - v) a)
    (hu : VBound p (u - du) a) (hv : VBound p (v - dv) a) :
    VBound p (s - (du + dv)) a := by
  have e := h.add (hu.add hv)
  rwa [sub_sub, sub_add_sub_comm u, sub_add_sub_cancel] at e

theorem add (hx : j.Proxy x dx a) (hy : j.Proxy y dy a) : j.Proxy (x+y) (dx+dy) a := by
  refine ⟨hx.val.add hy.val, ?_⟩
  exact combine (j.add_err hx.val hy.val) hx.err hy.err

theorem neg (hx : j.Proxy x dx a) : j.Proxy (-x) (-dx) a := by
  refine ⟨hx.val.neg, ?_⟩
  have h := j.add_err hx.val.neg hx.val
  rw [neg_add_cancel, D_zero] at h
  apply ((h.add hx.err).neg).congr
  rw [zero_sub, sub_add_sub_cancel, neg_sub, sub_neg_eq_add, sub_neg_eq_add, add_comm]

theorem sub (hx : j.Proxy x dx a) (hy : j.Proxy y dy a) : j.Proxy (x-y) (dx-dy) a := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : j.Proxy x dx a) (hy : j.Proxy y dy b) : j.Proxy (x*y) (x*dy+y*dx) (a+b) := by
  refine ⟨hx.val.mul hy.val, ?_⟩
  have h := j.mul x y
  rw [← norm_mul] at h
  have err : VBound p _ (a+b) := h.trans (hx.val.mul hy.val)
  exact combine err (by rw [← mul_sub]; exact hx.val.coe.mul hy.err)
    (by rw [← mul_sub, mul_comm]; exact hx.err.mul hy.val.coe)

theorem der_iff (hx : j.Proxy x dx a) (h : b ≤ a) : VBound p (j.D x) b ↔ VBound p dx b := by
  constructor
  · intro hD
    simpa using hD.sub (hx.err.mono h)
  · intro hd
    simpa using (hx.err.mono h).add hd

theorem inv (hx : j.Proxy x dx a) (he : VExact p x a) :
    j.Proxy x⁻¹ (-(x : ℂ_[p])⁻¹^2 * dx) (-a) := by
  have hv := he.inv.bound
  refine ⟨hv, ?_⟩
  have h := hx.mul (j.proxy hv)
  rw [mul_inv_cancel₀ he.ne, add_neg_cancel] at h
  apply he.coe.cancel_left
  rw [add_neg_cancel]
  apply ((h.der_iff le_rfl).mp j.D_one).congr
  rw [PadicComplex.coe_eq, PadicComplex.coe_eq, map_inv₀, mul_sub, ← mul_assoc, mul_neg, sq,
    mul_inv_cancel_left₀ ((map_ne_zero _).mpr he.ne), neg_mul, sub_neg_eq_add]

end Proxy

end Jet

/-! ## Rules for uniform bounds -/

theorem JExact.bound (hx : JExact x a d) : JBound x a d := ⟨hx.val.bound, hx.der⟩

theorem JBound.exact (hx : JBound x a d) (h : VExact p x b) : JExact x b d := ⟨h, hx.der⟩

theorem JBound.mono (hx : JBound x a d) (h : b ≤ a) (h' : e ≤ d) : JBound x b e :=
  ⟨hx.val.mono h, fun j => (hx.der j).mono h'⟩

theorem JExact.mono (hx : JExact x a d) (h : e ≤ d) : JExact x a e :=
  ⟨hx.val, fun j => (hx.der j).mono h⟩

theorem JBound.der_val (hx : JBound x a d) : VBound p x d := by
  let j : Jet p := {
    D := fun x => (x : ℂ_[p])
    add := by simp [PadicComplex.coe_eq, map_add, add_sub_cancel_left, sub_self, norm_zero]
    mul := by
      intro x y
      simp only [PadicComplex.coe_eq, map_mul, sub_self, zero_sub, norm_neg, norm_mul,
        norm_algebraMap']
      exact (mul_comm ..).le
  }
  simpa [VBound, j] using hx.der j

theorem JExact.le (hx : JExact x a d) : d ≤ a := hx.val.bound_iff.mp hx.bound.der_val

theorem JBound.zero : JBound (0 : PadicAlgCl p) a d :=
  ⟨VBound.zero, fun j => by rw [j.D_zero]; exact VBound.zero⟩

theorem JExact.one : JExact (1 : PadicAlgCl p) 0 0 := ⟨VExact.one, Jet.D_one⟩

theorem JBound.add (hx : JBound x a d) (hy : JBound y a d) : JBound (x+y) a d := by
  refine ⟨hx.val.add hy.val, fun j => ?_⟩
  have h := (j.proxy hx.der_val).add (j.proxy hy.der_val)
  exact (h.der_iff le_rfl).mpr ((hx.der j).add (hy.der j))

theorem JBound.neg (hx : JBound x a d) : JBound (-x) a d :=
  ⟨hx.val.neg, fun j =>
    ((j.proxy hx.der_val).neg.der_iff le_rfl).mpr (hx.der j).neg⟩

theorem JExact.neg (hx : JExact x a d) : JExact (-x) a d := hx.bound.neg.exact hx.val.neg

theorem JBound.sub (hx : JBound x a d) (hy : JBound y a d) : JBound (x-y) a d := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem JExact.add_of_lt (hx : JExact x a d) (hy : JBound y b e) (h : a < b) :
    JExact (x+y) a (min d e) :=
  ((hx.bound.mono le_rfl (min_le_left ..)).add (hy.mono h.le (min_le_right ..))).exact
    (hx.val.add_of_lt hy.val h)

theorem JBound.mul (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x*y) (a+b) (min (a+e) (b+d)) := by
  refine ⟨hx.val.mul hy.val, fun j => ?_⟩
  have h := (j.proxy hx.val).mul (j.proxy hy.der_val)
  exact (h.der_iff (min_le_left ..)).mpr
    ((hx.val.coe.mul (hy.der j)).add_min (hy.val.coe.mul (hx.der j)))

theorem JExact.mul (hx : JExact x a d) (hy : JExact y b e) : JExact (x*y) (a+b) (min (a+e) (b+d)) :=
  (hx.bound.mul hy.bound).exact (hx.val.mul hy.val)

theorem JExact.inv (hx : JExact x a d) : JExact x⁻¹ (-a) (d - 2*a) := by
  refine ⟨hx.val.inv, fun j => ?_⟩
  have bound : d - 2*a ≤ -a := calc
    _ ≤ a - 2*a := sub_le_sub_right hx.le _
    _ = -a := by rw [two_mul, ← sub_sub, sub_self, zero_sub]
  rw [((j.proxy hx.val.bound).inv hx.val).der_iff bound]
  simpa only [Nat.cast_ofNat, mul_neg, neg_add_eq_sub] using
    ((hx.val.coe.inv.pow 2).neg.bound).mul (hx.der j)

-- Products and reciprocals preserve the loss d. In the product rule the
-- two competing bounds coincide, so taking their minimum costs nothing.
private lemma product_loss (a b d : ℝ) :
    a + b - d ≤ min (a + (b-d)) (b + (a-d)) := by
  rw [← add_sub_assoc, ← add_sub_assoc, add_comm b a, min_self]

private lemma inverse_loss (b d : ℝ) : -b - d ≤ b - d - 2*b := by
  rw [sub_right_comm b d, two_mul, ← sub_sub, sub_self, zero_sub]

theorem JBound.mul_loss (hx : JBound x a (a-d)) (hy : JBound y b (b-d)) :
    JBound (x*y) (a+b) (a+b-d) := (hx.mul hy).mono le_rfl (product_loss a b d)

theorem JBound.div_loss (hx : JBound x a (a-d)) (hy : JExact y b (b-d)) :
    JBound (x/y) (a-b) (a-b-d) := by
  rw [div_eq_mul_inv, sub_eq_add_neg a b]
  exact hx.mul_loss (hy.inv.bound.mono le_rfl (inverse_loss b d))

theorem JExact.mul_loss (hx : JExact x a (a-d)) (hy : JExact y b (b-d)) :
    JExact (x*y) (a+b) (a+b-d) := (hx.mul hy).mono (product_loss a b d)

theorem JExact.div_loss (hx : JExact x a (a-d)) (hy : JExact y b (b-d)) :
    JExact (x/y) (a-b) (a-b-d) := by
  rw [div_eq_mul_inv, sub_eq_add_neg a b]
  exact hx.mul_loss (hy.inv.mono (inverse_loss b d))

theorem JExact.pow_loss (hx : JExact x a (a-d)) (n : ℕ) : JExact (x^n) (n*a) (n*a-d) := by
  induction n with
  | zero =>
    have hd : 0 ≤ d := by
      have hi : a + 0 ≤ a + d := by rw [add_zero]; exact sub_le_iff_le_add.mp hx.le
      exact le_of_add_le_add_left hi
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact one.mono (sub_le_self _ hd)
  | succ n ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul_loss hx

theorem JExact.of_sq (hx : JExact (x^2) a (a-d)) (ht : VExact p (2 : PadicAlgCl p) b) :
    JExact x (a/2) (a/2-d-b) := by
  have he : VExact p x (a/2) := by simpa using hx.val.of_pow (by decide)
  refine ⟨he, fun j => ?_⟩
  apply (ht.coe.mul he.coe).cancel_left
  have h := (j.proxy he.bound).mul (j.proxy he.bound)
  rw [← sq, ← two_mul, ← mul_assoc, add_halves] at h
  rw [PadicComplex.coe_eq, map_ofNat]
  apply ((h.der_iff hx.le).mp (hx.der j)).mono
  rw [← add_sub_assoc, add_comm b, add_right_comm, add_sub_cancel_right,
    ← add_sub_assoc, add_halves]

end

section

variable {p : ℕ} [Fact p.Prime]

theorem JBound.natCast (n : ℕ) : JBound (n : PadicAlgCl p) 0 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ n ih => simpa only [Nat.cast_succ] using ih.add JExact.one.bound

theorem JBound.intCast (n : ℤ) : JBound (n : PadicAlgCl p) 0 0 := by
  cases n with
  | ofNat n => simpa using (natCast (p:=p) n)
  | negSucc n => simpa using (natCast (p:=p) (n+1)).neg

theorem JExact.self : JExact (p : PadicAlgCl p) 1 (1-1) := by
  rw [sub_self]
  exact (JBound.natCast p).exact VExact.self

theorem JExact.natCast {n : ℕ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValNat p n) (padicValNat p n - 1 : ℝ) := by
  refine ⟨VExact.natCast hn, ?_⟩
  generalize hm : padicValNat p n = m
  obtain ⟨k,hk⟩ : p^m ∣ n := hm ▸ pow_padicValNat_dvd
  rw [hk, Nat.cast_mul, Nat.cast_pow]
  have h := (self (p:=p)).pow_loss m
  have h' := h.bound.mul_loss ((JBound.natCast k).mono le_rfl (by norm_num))
  rw [mul_one, add_zero] at h'
  exact h'.der

theorem JExact.intCast {n : ℤ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValInt p n) (padicValInt p n - 1 : ℝ) := by
  cases n with
  | ofNat n => simpa [padicValInt] using (natCast (p:=p) (n:=n) (by simpa using hn))
  | negSucc n => simpa [padicValInt] using (natCast (p:=p) (Nat.succ_ne_zero n)).neg

end

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {h m w : ℝ}

theorem VExact.two : VExact p (2 : PadicAlgCl p) (if p = 2 then 1 else 0) := by
  simpa only [Nat.cast_ofNat] using VExact.prime (p:=p) Nat.prime_two

theorem VExact.two_le (h : VExact p (2 : PadicAlgCl p) w) : w ≤ 1 := by
  rw [h.unique two]
  split <;> norm_num

theorem JExact.two_of (h : VExact p (2 : PadicAlgCl p) w) : JExact (2 : PadicAlgCl p) w (w-1) := by
  have hb := JBound.natCast (p:=p) 2
  rw [Nat.cast_ofNat] at hb
  exact (hb.exact h).mono (sub_nonpos.mpr h.two_le)

private theorem peel_sq_aux (hx : JExact (x^2 - y^2) m (m-1))
    (hy : JExact y 0 (0-1)) (ht : VExact p (2 : PadicAlgCl p) w) (hm : w < m) (hm' : w ≤ m-w)
    (hl : ‖x-y‖ ≤ ‖x+y‖) : JExact (x-y) (m-w) (m-w-1) := by
  have he : JExact (2*y) w (w-1) := by simpa only [add_zero] using (JExact.two_of ht).mul_loss hy
  have eq : x+y - (x-y) = 2*y := by
    rw [sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left, two_mul]
  have hle : ‖2*y‖ ≤ ‖x+y‖ := by
    rw [← eq, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg, max_eq_left hl]
  have near : VBound p (x-y) (m-w) := by
    apply he.val.cancel_left
    rw [add_sub_cancel]
    apply hx.val.bound.of_norm_le
    rw [sq_sub_sq, norm_mul, norm_mul (x+y)]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  -- Keep full precision by differentiating the product z(z + 2y) at z = x - y.
  -- The coefficient of dz is 2x and the remaining term z d(2y) has order m-1.
  have h₁ : JBound (x-y) (m-w) (m-w-1) := by
    refine ⟨near, fun j => ?_⟩
    have unit : VExact p x 0 := by simpa using hy.val.add_of_lt near (sub_pos.mpr hm)
    have h := (j.proxy near).mul (((j.proxy near).mono hm').add (j.proxy he.val.bound))
    have factor : x-y + 2*y = x+y := by rw [← eq, add_sub_cancel]
    rw [factor, mul_comm _ (x+y), ← sq_sub_sq, sub_add_cancel] at h
    have low := (h.der_iff (sub_le_self m zero_le_one)).mp (hx.der j)
    have rem := near.coe.mul (he.der j)
    rw [← add_sub_assoc, sub_add_cancel] at rem
    apply (ht.coe.mul unit.coe).cancel_left
    rw [add_zero, ← add_sub_assoc, add_sub_cancel]
    apply (low.sub rem).congr
    rw [mul_add, add_right_comm, add_sub_cancel_right, ← add_mul]
    simp only [PadicComplex.coe_eq, map_add, map_sub, map_ofNat, sub_add_add_cancel, two_mul]
  have h₂v : VExact p (x+y) w := by
    refine le_antisymm ?_ (by rwa [← he.val])
    rw [← sub_add_cancel (x+y) (x-y), eq]
    exact he.val.bound.add (near.mono hm')
  have h₁v := hx.val.div h₂v
  rw [sq_sub_sq, mul_div_cancel_left₀ _ h₂v.ne] at h₁v
  exact h₁.exact h₁v

theorem JExact.peel_sq (hx : JExact (x^2 - y^2) m (m-1))
    (hy : JExact y 0 (0-1)) (ht : VExact p (2 : PadicAlgCl p) w) (hm : w < m) (hm' : w ≤ m-w) :
    JExact (x-y) (m-w) (m-w-1) ∨ JExact (x+y) (m-w) (m-w-1) := by
  rcases le_total ‖x-y‖ ‖x+y‖ with h|h
  · exact Or.inl (peel_sq_aux hx hy ht hm hm' h)
  · right
    rw [← sub_neg_eq_add]
    exact peel_sq_aux (by rwa [neg_sq]) hy.neg ht hm hm' (by rwa [sub_neg_eq_add, ← sub_eq_add_neg])

theorem JExact.peel_sq_one (hx : JExact (x^2 - 1) m (m-1)) (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w) :
    JExact (x-1) (m-w) (m-w-1) ∨ JExact (x+1) (m-w) (m-w-1) :=
  peel_sq (by rwa [one_pow]) (one.mono (by norm_num)) ht hm hm'

end OAI.NumberTheory.Beal
