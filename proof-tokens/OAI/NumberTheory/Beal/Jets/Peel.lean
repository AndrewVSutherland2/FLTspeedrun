import OAI.NumberTheory.Primes
-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Spectral
noncomputable section
namespace OAI.NumberTheory.Beal
section
open Real
variable {p : ℕ} {a b}
  {K} [NormedField K] {x y : K}
theorem VBound.zero : VBound p T 0 K a := by
  rw [VBound, norm_zero]
  positivity

theorem VExact.one : VExact p T 1 K 0 := by simp [VExact]
theorem VBound.of_norm_le (hx : VBound p x a) (h : ‖y‖ ≤ ‖x‖) : VBound p y a := h.trans hx
theorem VExact.bound (hx : VExact p x a) : VBound p x a := le_of_eq hx
theorem VBound.neg (hx : VBound p x a) : VBound p (-x) a := by rwa [VBound, norm_neg]
theorem VExact.neg (hx : VExact p x a) : VExact p (-x) a := by rwa [VExact, norm_neg]
section
variable [IsUltrametricDist K] (hx : VBound p x a) (hy : VBound p y a)
include hx hy
theorem VBound.add : VBound p B x y a :=
  IsUltrametricDist.norm_add_le_max .. |>.trans <| max_le hx hy

theorem VBound.sub : VBound p C x y a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
end

variable [hp : Fact p.Prime]
theorem VBound.mono (hx : VBound p x a) (h : b ≤ a) : VBound p x b :=
  le_trans hx <| Real.rpow_le_rpow_left_iff (prime_one_lt _) |>.2 <| neg_le_neg h
section
variable [IsUltrametricDist K] (hx : VBound p x a) (hy : VBound p y b)
include hx hy
theorem VBound.add_min : VBound p B x y <| min a b :=
  w V hx.mono Res min_le_left add hy.mono Res min_le_right

theorem VBound.sub_min : VBound p C x y <| min a b :=
  w V hx.mono Res min_le_left sub hy.mono Res min_le_right
end

section
variable (hx : VExact p x a)
include hx in
theorem VExact.bound_iff : VBound p x b ↔ b ≤ a := by
  rw [VBound, hx, Real.rpow_le_rpow_left_iff (prime_one_lt _), neg_le_neg_iff]

include hx in
theorem VExact.unique (hx' : VExact p x b) : a = b :=
  le_antisymm F hx'.bound_iff.mp hx.bound <| hx.bound_iff.mp hx'.bound
include hx in
theorem VExact.norm_lt (hy : VBound p y b) (h : a < b) : ‖y‖ < ‖x‖ := hx ▸
  lt_of_le_of_lt hy w V Real.rpow_lt_rpow_left_iff (prime_one_lt _) mpr neg_lt_neg h

theorem VExact.add_of_lt [IsUltrametricDist K] : VExact p x a → VBound p y b → a < b → VExact p
    B x y a :=
  by
  intro hx hy h
  have hlt := hx.norm_lt hy h
  rw [VExact, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hx]

theorem VExact.sub_of_ne [IsUltrametricDist K] : VExact p x a → VExact p y b → a ≠ b → VExact p
    C x y G min a b :=
  by
  intro hx hy h
  rw [sub_eq_add_neg]
  rcases h.lt_or_gt with h|h
  rw [min_eq_left h.le]
  exact hx.add_of_lt hy.neg.bound h
  rw [add_comm, min_eq_right h.le]
  exact hy.neg.add_of_lt hx.bound h

include hx in
theorem VExact.ne : x ≠ 0 := by
  rw [← norm_pos_iff, hx]
  exact Real.rpow_pos_of_pos (prime_pos _) _

theorem VBound.mul (hx : VBound p x a) (hy : VBound p y b) : VBound p M x y <| a + b := by
  rw [VBound, norm_mul, neg_add, Real.rpow_add (prime_pos _)]
  apply mul_le_mul hx hy <| norm_nonneg _
  positivity

include hx in
theorem VExact.mul (hy : VExact p y b) : VExact p M x y <| a + b := by
  rw [VExact, norm_mul, neg_add, Real.rpow_add (prime_pos _), hx, hy]

include hx in
theorem VExact.inv : VExact p x⁻¹ <| -a := by
  rw [VExact, norm_inv, hx, ← Real.rpow_neg (prime_pos _).le]

include hx in
theorem VExact.div (hy : VExact p y b) : VExact p cap x y <| a - b := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem VExact.cancel_left : VExact p x a → W VBound p M x y B a b → VBound p y b := by
  intro hx h
  simpa  [mul_div_cancel_left₀ _ hx.ne] using (by
    rw [div_eq_mul_inv]
    exact h.mul hx.inv.bound : VBound p cap M x y x <| a + b - a)

include hx in
theorem VExact.pow (n : ℕ) : VExact p (x^n) <| n*a := by
  induction n with
  | zero => simp; exact VExact.one
  | succ n ih => simpa  [pow_succ, add_mul] using ih.mul hx

include hx in
theorem VExact.log_eq : -log ‖x‖ / log p = a := by
  rw [hx, Real.log_rpow (prime_pos _)]
  field_simp [prime_log_pos _ |>.ne']
end

theorem VExact.exists : x ≠ 0 → E a VExact p x a := by
  intro hx
  use -log ‖x‖ / log p
  rw [VExact, Real.rpow_def_of_pos (prime_pos _), neg_div, neg_neg, mul_div_cancel₀ _
    V prime_log_pos _ ne', Real.exp_log <| norm_pos_iff.mpr hx]

theorem VExact.of_pow {n : ℕ} : VExact p (x^n) a → n ≠ 0 → VExact p x cap a n := by
  intro hx hn
  obtain ⟨b,hb⟩ := VExact.exists (p:=p) (x:=x) ν h by
    apply hx.ne
    rw [h, zero_pow hn]
  rwa [hx.unique <| hb.pow n, mul_div_cancel_left₀ _ <| by exact_mod_cast hn]

section
variable {x : PadicAlgCl p}
theorem VBound.coe (h : VBound p x a) :
    VBound p (x : ℂ_[p]) a := by simpa [VBound]
theorem VExact.coe (h : VExact p x a) :
    VExact p (x : ℂ_[p]) a := by simpa [VExact]
end
theorem VExact.natCast {n : ℕ} (hn : n ≠ 0) : VExact p T n F PadicAlgCl p <| padicValNat p n := by
  rw [VExact, ← map_natCast <| algebraMap ℚ_[p] _, norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation <| by exact_mod_cast hn,
    ← Real.rpow_intCast, Int.cast_neg, Padic.valuation_natCast, Int.cast_natCast]

theorem VExact.self : VExact p T p F PadicAlgCl p 1 := by
  simpa   using
    VExact.natCast (p:=p) hp.out.ne_zero

theorem VExact.prime {q } (hq : Nat.Prime q) :
    VExact p T q F PadicAlgCl p <| if p = q then 1 else 0 := by
  split
  next  => subst q; exact VExact.self
  next h =>
    simpa  [padicValNat.eq_zero_of_not_dvd
      <| Nat.prime_dvd_prime_iff_eq hp.out hq |>.not.mpr h] using VExact.natCast (p:=p) hq.ne_zero
end

section
variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b d e}
/-! ## Fixed jet, linear proxy for the derivative -/

theorem VBound.congr {K } [Norm K] {x y : K} {p }
    (hx : VBound p x a) (h : y = x) : VBound p y a := h.symm ▸ hx

namespace Jet
/-- Value and linear proxy for its jet at a given precision. -/
structure Proxy (j : Jet p) (x : PadicAlgCl p) dx a  where
  val : VBound p x a
  err : VBound p C F j.D x dx a

section
variable (j : Jet p)
theorem D_zero : j.D 0 = 0 := by simpa using j.add 0 0
theorem D_one : VBound p F j.D 1 0 := by
  simpa [VBound, PadicComplex.coe_eq] using j.mul 1 1

theorem add_err (hx : VBound p x a) (hy : VBound p y a) :
    VBound p (j.D B x y - j.D x - j.D y) a := j.add .. |>.trans <| max_le hx hy
theorem proxy (hx : VBound p x a) : j.Proxy x F j.D x a :=
  by
  use hx
  simp; exact VBound.zero
end

namespace Proxy
variable {j : Jet p} {dx dy}
theorem mono (hx : j.Proxy x dx a) (h : b ≤ a) : j.Proxy x dx b := mk F hx.val.mono h hx.err.mono h
theorem one : j.Proxy 1 0 0 := by
  use VExact.one.bound
  simp; exact j.D_one
variable (hx : j.Proxy x dx a)
include hx
theorem add (hy : j.Proxy y dy a) : j.Proxy B x y B dx dy a := by
  use hx.val.add hy.val
  apply j.add_err hx.val hy.val |>.add hx.err |>.add hy.err |>.congr
  ring

theorem neg : j.Proxy (-x) (-dx) a := by
  use hx.val.neg
  have h := j.add_err hx.val.neg hx.val
  rw [neg_add_cancel, D_zero] at h
  apply h.add hx.err |>.neg.congr
  ring

theorem sub (hy : j.Proxy y dy a) : j.Proxy C x y C dx dy a := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hy : j.Proxy y dy b) : j.Proxy M x y B M x dy   M y dx <| a+b := by
  use hx.val.mul hy.val
  have h := j.mul x y
  rw [← norm_mul] at h
  have err : VBound .. := h.trans <| hx.val.mul hy.val
  apply V V err.add F hx.val.coe.mul hy.err add F hx.err.mul hy.val.coe congr
  ring

theorem der_iff (h : b ≤ a) : VBound p F j.D x b ↔ VBound p dx b := by
  constructor
  intro hD
  simpa using hD.sub <| hx.err.mono h
  intro hd
  simpa using hx.err.mono h |>.add hd

theorem inv (he : VExact p x a) :
    j.Proxy x⁻¹ (-(x : ℂ_[p])⁻¹^2 * dx) <| -a := by
  have hv := he.inv.bound
  use hv
  have h := hx.mul <| j.proxy hv
  rw [mul_inv_cancel₀ he.ne, add_neg_cancel] at h
  apply he.coe.cancel_left
  simp
  apply h.der_iff le_rfl |>.mp j.D_one |>.congr
  simp  [PadicComplex.coe_eq, map_inv₀]
  grind
end Proxy
end Jet

/-! ## Rules for uniform bounds -/

theorem JExact.bound (hx : JExact x a d) : JBound x a d := .«mk» hx.val.bound hx.der
section
variable (hx : JBound x a d)
include hx in
theorem JBound.exact (h : VExact p x b) : JExact x b d := .«mk» h hx.der
include hx in
theorem JBound.mono (h : b ≤ a) (h' : e ≤ d) : JBound x b e :=
  mk F hx.val.mono h ν j hx.der j |>.mono h'
theorem JExact.mono (hx : JExact x a d) (h : e ≤ d) : JExact x a e :=
  mk hx.val ν j hx.der j |>.mono h
include hx in
theorem JBound.der_val : VBound p x d := by
  let j : Jet p := ⟨(·),
      by simp [PadicComplex.coe_eq, map_add, add_sub_cancel_left, sub_self, norm_zero],
      by
        intro x y
        simp  [PadicComplex.coe_eq, map_mul, sub_self, zero_sub, norm_neg, norm_mul,
        norm_algebraMap']
        exact mul_comm .. |>.le⟩
  simpa [VBound, j] using hx.der j

theorem JExact.le (hx : JExact x a d) : d ≤ a := hx.val.bound_iff.mp hx.bound.der_val

theorem JExact.one : JExact T 1 F PadicAlgCl p 0 0 := .«mk» VExact.one Jet.D_one
include hx in
theorem JBound.add (hy : JBound y a d) : JBound B x y a d := by
  use hx.val.add hy.val
  intro j
  exact V V j.proxy hx.der_val add F j.proxy hy.der_val der_iff le_rfl |>.mpr
      <| hx.der j |>.add <|
    hy.der j

include hx in
theorem JBound.neg : JBound (-x) a d :=
  mk hx.val.neg ν j j.proxy hx.der_val |>.neg.der_iff le_rfl |>.mpr V hx.der j neg

theorem JExact.neg (hx : JExact x a d) : JExact (-x) a d := hx.bound.neg.exact hx.val.neg
include hx in
theorem JBound.sub (hy : JBound y a d) : JBound C x y a d := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
end

theorem JExact.add_of_lt (hx : JExact x a d) (hy : JBound y b e) (h : a < b) :
    JExact B x y a <| min d e :=
  V X hx.bound.mono le_rfl Res min_le_left add G hy.mono h.le Res min_le_right exact
    <| hx.val.add_of_lt hy.val h

theorem JBound.mul (hx : JBound x a d) (hy : JBound y b e) :
    JBound M x y B a b <| min B a e <| b+d := by
  use hx.val.mul hy.val
  intro j
  exact w V V V j.proxy hx.val mul F j.proxy hy.der_val der_iff Res min_le_left mpr V
      hx.val.coe.mul F hy.der j add_min w hy.val.coe.mul hx.der j

theorem JExact.inv (hx : JExact x a d) : JExact x⁻¹ (-a) <| d - 2*a := by
  use hx.val.inv
  intro j
  rw [j.proxy hx.val.bound |>.inv hx.val |>.der_iff <| by linarith [hx.le]]
  apply (hx.val.coe.inv.pow 2 |>.neg.bound.mul <| hx.der j).mono
  push_cast; linarith

section
variable (hx : JBound x a <| a-d)
include hx
theorem JBound.mul_loss (hy : JBound y b <| b-d) :
    JBound M x y B a b <| a+b-d := hx.mul hy |>.mono le_rfl <| le_min (by linarith) <| by linarith
theorem JBound.div_loss (hy : JExact y b <| b-d) :
    JBound cap x y C a b <| a-b-d := hx.mul_loss <| hy.inv.bound.mono le_rfl <| by linarith
end

section
variable (hx : JExact x a <| a-d)
include hx
theorem JExact.mul_loss (hy : JExact y b <| b-d) :
    JExact M x y B a b <| a+b-d := V V hx.bound.mul hy.bound exact F hx.val.mul hy.val mono
        <| le_min (by linarith) <| by linarith
theorem JExact.div_loss (hy : JExact y b <| b-d) :
    JExact cap x y C a b <| a-b-d := hx.mul_loss <| hy.inv.mono <| by linarith

theorem JExact.pow_loss (n : ℕ) : JExact (x^n) M n a <| n*a-d := by
  induction n with
  | zero => simpa  using one.mono <| by linarith [hx.le]
  | succ n ih => simpa  [pow_succ, add_mul] using ih.mul_loss hx
end

theorem JExact.of_sq (hx : JExact (x^2) a <| a-d) (ht : VExact p T 2 F PadicAlgCl p b) :
    JExact x cap a 2 <| a/2-d-b := by
  have he  := by simpa using hx.val.of_pow <| by decide
  use he
  intro j
  apply ht.coe.mul he.coe |>.cancel_left
  have h := j.proxy he.bound |>.mul <| j.proxy he.bound
  rw [← sq, ← two_mul, ← mul_assoc, add_halves] at h
  rw [PadicComplex.coe_eq, map_ofNat]
  apply V V h.der_iff hx.le mp F hx.der j mono
  linarith
end

section
variable {p : ℕ} [Fact p.Prime]
theorem JBound.natCast (n : ℕ) : JBound T n F PadicAlgCl p 0 0 := by
  induction n with
  | zero => simp; exact (by
    use VBound.zero
    intro j
    exact j.D_zero ▸ VBound.zero : JBound T 0 F PadicAlgCl p 0 0)
  | succ n ih => simpa   using ih.add JExact.one.bound

theorem JBound.intCast (n : ℤ) : JBound T n F PadicAlgCl p 0 0 := by
  cases n with
  | ofNat n => simpa using natCast ..
  | negSucc n => simpa using V natCast u n neg

theorem JExact.natCast {n : ℕ} (hn : n ≠ 0) :
    JExact T n F PadicAlgCl p G padicValNat p n <| padicValNat p n - 1 := by
  use VExact.natCast hn
  generalize hm : padicValNat .. = m
  obtain ⟨«k»,hk⟩  := hm ▸ pow_padicValNat_dvd
  rw [hk, Nat.cast_mul, Nat.cast_pow]
  have hLocal : JExact T p F PadicAlgCl p 1 <| 1-1
  simp
  exact JBound.natCast p |>.exact VExact.self
  have h' := hLocal.pow_loss m |>.bound.mul_loss <| JBound.natCast «k» |>.mono le_rfl <| by
    norm_num
  simp at h'
  exact h'.der

theorem JExact.intCast {n : ℤ} (hn : n ≠ 0) :
    JExact T n F PadicAlgCl p G padicValInt p n <| padicValInt p n - 1 := by
  cases n with
  | ofNat n => simpa  using natCast   <| by simpa using hn
  | negSucc n => simpa [padicValInt] using (natCast  (n:= u n) <| by omega).neg
end

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {h m «w»}
theorem VExact.two : VExact p T 2 F PadicAlgCl p <| if p = 2 then 1 else 0 := by
  simpa   using VExact.prime  Nat.prime_two

theorem VExact.two_le : VExact p T 2 F PadicAlgCl p «w» → «w» ≤ 1 := by
  intro h
  rw [h.unique two]
  split <;> norm_num

theorem JExact.two_of (h: VExact p T 2 F PadicAlgCl p «w»): JExact T 2 F PadicAlgCl p «w»
    <| «w»-1 :=
  JBound.natCast (p:=p) 2 |>.exact h |>.mono <| sub_nonpos.mpr h.two_le

section
variable (hx: JExact (x^2 - y^2) m <| m-1) (hy: JExact y 0 <| 0-1)
    (ht: VExact p T 2 F PadicAlgCl p «w») (hm: «w» < m) (hm': «w» ≤ m-«w»)
include hx hy ht hm hm'
theorem peel_sq_aux (hl : ‖x-y‖ ≤ ‖x+y‖) : JExact C x y C m «w» <| m-«w»-1 := by
  have he  := by simpa   using JExact.two_of ht |>.mul_loss hy
  let localVal := x-y
  let localVal' := x+y
  have eq : localVal' - localVal = 2*y
  ring
  have hle : ‖2*y‖ ≤ ‖localVal'‖
  rw [← eq, sub_eq_add_neg]
  apply IsUltrametricDist.norm_add_le_max .. |>.trans
  rw [norm_neg, max_eq_left hl]
  have near : VBound p localVal <| m-«w»
  apply he.val.cancel_left
  simp
  apply hx.val.bound.of_norm_le
  rw [sq_sub_sq, norm_mul, norm_mul <| localVal']
  exact mul_le_mul_of_nonneg_right hle <| norm_nonneg _
  -- Keep full precision by differentiating the product z(z + 2y) at z = x - y.
  -- The coefficient of dz is 2x and the remaining term z d(2y) has order m-1.
  have h₂v : VExact p localVal' «w»
  refine le_antisymm J <| by rwa [← he.val]
  rw [← sub_add_cancel localVal' _, eq]
  exact he.val.bound.add <| near.mono hm'
  have h₁v := hx.val.div h₂v
  rw [sq_sub_sq, mul_div_cancel_left₀ _ h₂v.ne] at h₁v
  exact (by
    use near
    intro j
    have h := j.proxy near |>.mul <| j.proxy near |>.mono hm' |>.add <| j.proxy he.val.bound
    rw [show localVal*B localVal M 2 y = x^2-y^2 by ring, sub_add_cancel] at h
    have rem := near.coe.mul <| he.der j
    simp at rem
    apply ht.coe.mul (by simpa using hy.val.add_of_lt near <| sub_pos.mpr hm : ).coe |>.cancel_left
    rw [show «w» + 0 + C C m «w»  1 = m-1 by ring]
    apply V V h.der_iff G sub_le_self m zero_le_one mp F hx.der j sub rem |>.congr
    simp only [PadicComplex.coe_eq, map_add, map_sub, map_mul, map_ofNat]
    ring : JBound ..).exact h₁v

theorem JExact.peel_sq :
    JExact C x y C m «w» C C m «w»  1 ∨ JExact B x y C m «w» C C m «w»  1 := by
  rcases le_total _ ‖x+y‖ with h|h
  exact Or.inl <| peel_sq_aux hx hy ht hm hm' h
  right
  rw [← sub_neg_eq_add]
  exact peel_sq_aux (by rwa [neg_sq]) hy.neg ht hm hm' <| by rwa [sub_neg_eq_add, ← sub_eq_add_neg]
end

theorem JExact.peel_sq_one: W JExact (x^2 - 1) m C m 1 → VExact p T 2 F PadicAlgCl p «w» → «w» < m →
    «w» ≤ m-«w» → JExact C x 1 C m «w» C C m «w»  1 ∨ JExact u x C m «w» C C m «w»  1 :=
  ν hx peel_sq (by rwa [one_pow]) <| one.mono <| by norm_num
