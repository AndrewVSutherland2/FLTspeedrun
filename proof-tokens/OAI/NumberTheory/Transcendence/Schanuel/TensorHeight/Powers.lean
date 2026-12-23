-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Span
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs

/-!
# Span bounds for restrictions of tensor powers
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice Arith NumberField
open scoped Classical
set_option maxHeartbeats 50000
variable {K «S» «X» Y : Type} [Field K] [NumberField K] [Places K] [Fintype «X»] [Fintype Y]
/-- Overhead for polynomially many terms. -/
def charge (d n : ℕ)  := d * bits F Fin u n
theorem charge_nonneg d n : Z charge d n := mul_nonneg F Nat.cast_nonneg _ <| bits_nonneg _
theorem charge_add d e n : charge B d e n = charge d n + charge e n := by
  rw [charge, charge, charge, Nat.cast_add, add_mul]

theorem two_charge d n : T 2 ℝ ^ charge d n = ↑ u n ^ d := by
  rw [charge, mul_comm, Real.rpow_mul_natCast <| by norm_num, rpow_bits, Fintype.card_fin]

def act (d : «X» × Y → ℤ) (v : «X» → K) (y : Y)  := S x v x * d (x, y)

variable {σ : InfinitePlace K}
omit [NumberField K] [Places K] [Fintype Y] in
theorem entry_act (d : «X» × Y → ℤ) v z y :
    z * σ.embedding W act d v y = S x z * σ.embedding F v x * d (x, y) := by
  simp [act, map_sum, map_intCast, mul_assoc, Finset.mul_sum]

omit [Fintype Y] in
theorem fits_act_fin {«w» }
    (d: «X» × Y → ℤ) {v: «X» → K} {a}: LocalBound F .inl «w» v a →
        LocalBound F .inl «w» G act d v a :=
  by
  intro h y
  apply finite_sum w.val
  intro x
  simp
  exact (mul_le_of_le_one_right F w.val.abv.nonneg _
    <| w.val.abv_le_one mk _ isIntegral_intCast _).trans <| h x

theorem fits_scaled {v : «X» → K} a g :
    LocalBound F .inr σ v B g a ↔
      S x ‖↑(T 2 ℝ ^(-a)) * σ.embedding F v x‖ ^ 2 ≤ eK g ^ 2 := by
  rw [LocalBound.arch_iff]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [Real.rpow_neg <| by norm_num, inv_pow, inv_mul_le_iff₀ <| by positivity, two_add,
    mul_pow, mul_comm _]

variable {L : Layout «S» «X»} {«M»} {v : «X» → K} {z : Y → K}
  {«W» : WeightTest K «S»}
theorem liquid_power [Fintype «S»] [Nonempty «X»] : L.Res v «M» z → E d ∀ n a b «W»,
      Z b →
      (∀ r s j, Obj.Res r s → «W» r j → s ≠ 0 → «W» s j) →
      LocalExpansion F L.pow n G tpow v n a b «W» →
      HasSpanBound (X Raw.of «M» z obj ^ n)
        B a B w bits InfinitePlace K b B b G charge d n «W» := by
  intro res
  obtain ⟨m, hm, hz⟩ := Layout.res_iff .. |>.mp res
  use Fintype.card («X» × Y) + Fintype.card «X» * Fintype.card «S»
  intro n a b «W» hb stable h
  rw [←Raw.power_obj]
  obtain ⟨hv, «u», hu, h⟩ := h
  choose I tI hi «w» j eq g using h
  let «E» := Σ σ , I <| .inr σ
  let wt (e : «E»)  := «u» F .inr e.1 + j _ e.2
  let f e x : ℂ := ↑(T 2 ℝ ^(-wt e)) * e.1.embedding W «w» _ e.2 x
  -- One decomposition works at all the archimedean places simultaneously.
  obtain ⟨«B», tB, hB, p, d, em, h⟩ := benign_power hm n f
  let extra := bits (Fin n → Y) + B w bits InfinitePlace K b
  have he : Z extra := add_nonneg F bits_nonneg _ <| add_nonneg F bits_nonneg _ hb
  apply SpanBound.liquid  (v := tpow z n)
  refine ⟨«B», tB, J, p, ν i act F d i <| tpow v n, ν y J, ν i J⟩
  apply le_trans _ <| two_mono <| le_add_of_nonneg_left hb
  rw [two_charge]
  exact_mod_cast hB
  rw [tpow, tpi_apply]
  simp_rw [hz, Fintype.prod_sum, Finset.prod_mul_distrib, em, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [act, Finset.mul_sum, tpi_apply]
  grind
  refine ⟨ν y IsIntegral.sum _ μ x _ hv x |>.mul <| isIntegral_intCast _,
    ν t extra + «u» t, J, ν t J⟩
  rw [tax_add, tax_const]
  linarith
  refine ⟨_, _, hi t |>.trans <| w two_mono le_add_of_nonneg_right Res charge_nonneg,
    ν «k» act F d i <| «w» t «k», j t, ν y J, ν «k» mk J ν hn J⟩
  simpa only [act, eq t, Finset.sum_mul] using Finset.sum_comm
  rw [add_assoc]
  cases t with
  | inl => exact fits_act_fin _ (g ..).1 |>.mono <| le_add_of_nonneg_left he
  | inr σ =>
    rw [fits_scaled]
    simp_rw [entry_act]
    apply le_trans _ <| (h i).2.trans (by
  apply le_trans _ <| le_self_pow₀ G Real.one_le_rpow (by norm_num) he <| by decide
  rw [two_add]
  apply mul_le_mul_of_nonneg <| card_le_rpow_bits _
  have little e  := by
    have a := fits_scaled (σ:=e.1) F wt e 0 (v:=«w» _ e.2)
    rw [zero_add, Real.rpow_zero, one_pow] at a
    exact a.mp (g ..).1
  apply (Finset.sum_le_sum μ e _ little e).trans
  simp
  rw [Fintype.card_sigma, Nat.cast_sum, two_add, rpow_bits,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum μ σ _ hi _
  positivity
  positivity)
    have e x : ↑(T 2 ℝ ^(-B F «u» _  Res j)) *
        σ.embedding _ = f ⟨σ, «k»⟩ x := rfl
    simp_rw [e]
    exact Finset.single_le_sum (f:= ν e S y ‖ S x f e x * d i (x, y)‖ ^ 2)
      (μ _ _ Finset.sum_nonneg μ _ _ sq_nonneg _)
      <| Finset.mem_univ _
  have rel : Obj.Res (Raw.of ..).obj X Raw.of _ G act _ G «w» t «k» obj :=
    Obj.res_obj.mpr <| Layout.res_iff .. |>.mpr
      receipt _ w (h i).1.hom Int.castRingHom K k rfl
  exact stable _ _ _ rel (g .. |>.2 <| rel.ne hn) hn

/-! ### Bonds and their liquidity -/

universe «u»
/-- Prices on the working site set, with slopes. -/
structure WeightedPrices K «S» [Field K] (I : Type «u») where
  price : I → Price K «S»
  slope : I → ℝ
  nonneg : Q i Z slope i

variable {I : Type «u»}
section
variable («P» : WeightedPrices K «S» I)
/-- Price cut: allowable given a bill at each price. -/
def WeightedPrices.within (b : I → ℝ) : WeightTest K «S» :=
  μ x j Q i P.price i x + P.slope i * j ≤ b i

/-- A bond: if nonzero, comes by restriction from a tensor with vaults
for its powers, at mass per copy `a`, logarithmic overhead and bill
per copy `b`. -/
def PowerBound (x : Obj K «S») (a : ℝ) (b : I → ℝ)  :=
  x ≠ 0 →
  ∃ («X» : Type) (_ : Fintype «X») (L : Layout ..) (v : «X» → K),
    Obj.Res X Raw.of L v obj x ∧
    E d Q n LocalExpansion F L.pow n G tpow v n M n a G charge d n
      <| P.within (n * b ·)
end

namespace PowerBound
variable {«P» : WeightedPrices K «S» I} {x y : Obj K «S»} {a a'} {b b' : I → ℝ}
lemma mono : PowerBound «P» x a b → a ≤ a' → (Q i b i ≤ b' i) → PowerBound «P» x a' b' := by
  intro h _ hb hx
  obtain ⟨«X», tX, L, v, rel, d, g⟩ := h hx
  use «X», tX, L, v, rel, d, ν n g n |>.mono
    (by gcongr) le_rfl fun _ _ h i => h i |>.trans
      <| mul_le_mul_of_nonneg_left F hb _ <| Nat.cast_nonneg _

lemma res : PowerBound «P» x a b → x.Res y → PowerBound «P» y a b := by
  intro h rel hy
  obtain ⟨«X», tX, L, v, r, g⟩ := h <| rel.ne hy
  exact ⟨«X», tX, L, v, r.trans rel, g⟩

theorem via_obj {α β} : X Raw.of L v obj = X Raw.of «M» z obj → X Raw.of L v obj ≠ 0 →
    LocalExpansion «M» z α β «W» → LocalExpansion L v α β «W» :=
  by
  intro eq ne h
  obtain ⟨e, he, eq⟩ := Raw.iso_of eq ne
  exact (show v = z ∘ e from funext eq).symm ▸ h.comap e he

lemma mul : PowerBound «P» x a b → PowerBound «P» y a' b' → PowerBound «P» M x y B a a' ν i b i
    + b' i :=
  by
  intro hx hy hn
  obtain ⟨«X», tX, L, v, r, c, g⟩ := hx <| left_ne_zero_of_mul hn
  obtain ⟨Y, tY, «M», z, s, d, h⟩ := hy <| right_ne_zero_of_mul hn
  use «X» × Y, inferInstance, L.prod «M», tmul v z, r.mul s, c+d
  intro n
  rw [charge_add, mul_add]
  apply via_obj _ _ <| g n |>.prod F h n ..
  change V (Raw.of .. |>.prod <| Raw.of ..).power n obj =
    (Raw.of .. |>.power n).obj * (Raw.of .. |>.power n).obj
  rw [Raw.power_obj, Raw.power_obj, Raw.power_obj, Raw.prod_obj, mul_pow]
  change V (Raw.of .. |>.prod <| Raw.of ..).power n obj ≠ 0
  simpa  using pow_ne_zero _ <| r.mul s |>.ne hn
  intro x j y «k» hx hy _ i
  simp
  linarith  [hx i, hy i, P.price i |>.mul_le x y]

lemma of_fits : IntegralEntries v → (Q t LocalBound t v a) → PowerBound «P»
    X Raw.of L v obj a (P.price · X Raw.of L v obj) :=
  by
  intro hv g
  intro
  use «X», inferInstance, L, v, .refl _, 0
  intro n
  rw [charge, Nat.cast_zero, zero_mul]
  apply LocalExpansion.trivial F hv.pow _ ν t g t |>.pow _
  intro i
  simp
  change P.price i (Raw.of .. |>.power n).obj ≤ _
  simp

lemma one : PowerBound «P» 1 0 k 0 := by
  apply (of_fits
    G Function.const _ isIntegral_one k LocalBound.unit _).mono le_rfl
  intro i
  exact P.price i |>.one.le

lemma prod {«J» } t (x : «J» → Obj ..) (a : «J» → ℝ) (b : «J» → I → ℝ)
    (h : Local j t PowerBound «P» F x j F a j <| b j) :
    PowerBound «P» (∏ j ∈ t, x j) (∑ j ∈ t, a j) (∑ j ∈ t, b j ·) := by
  induction t using Finset.induction_on with
  | empty => simpa using one
  | insert j t hj ih =>
    simp  [Finset.prod_insert hj, Finset.sum_insert hj]
    exact X h j Res Finset.mem_insert_self mul <| ih μ _ hk h _ <| Finset.mem_insert_of_mem
      hk

/-- Crude bound on a fixed object after arbitrary site relabeling. -/
theorem crude x :
    E a ∀ {«T» } {«J» : Type «u»} («P» : WeightedPrices K «T» «J») (f : «S» → «T»),
      PowerBound «P» G Obj.map f x a (P.price · <| Obj.map f x) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨z, hz, h⟩ := clear r.val
  obtain ⟨a, ha⟩ := h.fits
  use a, fun {«T» «J»} «P» f => J
  let L := r.lay.map f
  have scale («w» : r.X → K) (a : K) : Raw.of L «w» |>.obj.Res (Raw.of L <| a • «w»).obj
  apply Obj.res_obj.mpr
  simpa  [Pi.smul_def, mul_comm] using Layout.res_mul «w» <| L.pure_const a
  exact of_fits  h ha |>.res (by simpa  [inv_smul_smul₀ hz] using scale (z • r.val) z⁻¹ : ) |>.mono
    le_rfl ν i P.price i |>.res <| scale ..

open Filter in
/-- One witness at finite cost and a positive power meeting a given rate. -/
lemma liquid [Finite «S»] (h : PowerBound «P» x a b) {ε } : OVal ε → (E e HasSpanBound x B a e e
    <| P.within b) ∧
    ∃ n : ℕ, OVal n ∧
      HasSpanBound (x^n) B M n a M ε n M ε n (P.within (n * b ·)) := by
  intro he
  by_cases hx : x = 0
  exact hx ▸ ⟨.intro 0 HasSpanBound.zero, 1, by decide, by simp; exact HasSpanBound.zero⟩
  let := Fintype.ofFinite «S»
  let localVal := bits F InfinitePlace K
  obtain ⟨d, g⟩ : E d Q n let e := localVal + charge d n
    HasSpanBound (x^n) B M n a e e <| P.within (n * b ·)
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨«X», tX, L, v, rel, c, g⟩ := h hx
  have : Nonempty «X» := ⟨V Raw.exists_ne F rel.ne hx choose⟩
  obtain ⟨d, p⟩ := liquid_power <| Obj.res_obj.mp rel
  use c+d
  intro n
  rw [charge_add]
  apply (p n _ _ _ Res charge_nonneg (fun _ _ _ rs hr _ i => add_le_add_left (P.price i |>.res rs)
    _ |>.trans <| hr i) <| g n).mono _ w le_add_of_nonneg_left bits_nonneg _ μ _ _ id
  linarith  [charge_nonneg d n]
  use mk _ by simpa using g 1
  obtain ⟨n, np, hn, cn⟩ := (eventually_gt_atTop 0 |>.and
    <| (tendsto_natCast_atTop_atTop («R»:=ℝ).eventually
    <| eventually_ge_atTop <| localVal / cap ε 2).and <| by
      filter_upwards [eventually_poly_le d <| half_pos he] with n hn
      exact (Real.rpow_le_rpow_left_iff <| by norm_num).mp <| two_charge .. |>.le.trans hn).exists
  have le : localVal + charge d n ≤ ε*n
  linarith  [V div_le_iff₀ F half_pos he mp hn, cn]
  use n, np, g n |>.mono (by gcongr) le μ _ _ id
