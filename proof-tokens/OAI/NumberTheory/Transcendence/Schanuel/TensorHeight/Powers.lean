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
variable {K S X Y : Type} [Field K] [NumberField K] [Places K] [Fintype X] [Fintype Y]
/-- Overhead for polynomially many terms. -/
def charge (d n : ℕ)  := d * bits (Fin <| n+1)
theorem charge_nonneg d n : 0 ≤ charge d n := mul_nonneg (Nat.cast_nonneg _) <| bits_nonneg _
theorem charge_add d e n : charge (d+e) n = charge d n + charge e n := by
  rw [charge, charge, charge, Nat.cast_add, add_mul]

theorem two_charge d n : (2:ℝ) ^ charge d n = ↑(n+1) ^ d := by
  rw [charge, mul_comm, Real.rpow_mul_natCast <| by norm_num, rpow_bits, Fintype.card_fin]

open Filter in
theorem eventually_charge_le d {ε } (hε : 0 < ε) : ∀ᶠ n in atTop, charge d n ≤ ε * n := by
  filter_upwards [eventually_poly_le d hε] with n hn
  exact (Real.rpow_le_rpow_left_iff <| by norm_num).mp <| (two_charge ..).le.trans hn

def act (d : X × Y → ℤ) (v : X → K) (y : Y)  := ∑ x, v x * d (x, y)

variable {σ : InfinitePlace K}
omit [NumberField K] [Places K] [Fintype Y] in
theorem entry_act (d : X × Y → ℤ) v z y :
    z * σ.embedding (act d v y) = ∑ x, z * σ.embedding (v x) * d (x, y) := by
  simp [act, map_sum, map_intCast, mul_assoc, Finset.mul_sum]

omit [Fintype Y] in
theorem fits_act_fin {w }
    (d : X × Y → ℤ) {v : X → K} {a}
    (h : LocalBound (.inl w) v a) : LocalBound (.inl w) (act d v) a := by
  intro y
  apply finite_sum w.val
  intro x
  simp
  exact (mul_le_of_le_one_right (w.val.abv.nonneg _)
    <| w.val.abv_le_one ⟨_,isIntegral_intCast _⟩).trans <| h x

theorem fits_scaled {v : X → K} a g :
    LocalBound (.inr σ) v (g+a) ↔
      ∑ x, ‖↑((2:ℝ)^(-a)) * σ.embedding (v x)‖ ^ 2 ≤ (2^g) ^ 2 := by
  rw [LocalBound.arch_iff]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [Real.rpow_neg <| by norm_num, inv_pow, inv_mul_le_iff₀ <| by positivity, two_add,
    mul_pow, mul_comm _]

variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {W : WeightTest K S}
theorem liquid_power [Fintype S] [Nonempty X] (res : L.Res v M z) :
    ∃ d, ∀ n a b W,
      0 ≤ b →
      (∀ r s j, Obj.Res r s → W r j → s ≠ 0 → W s j) →
      LocalExpansion (L.pow n) (tpow v n) a b W →
      HasSpanBound ((Raw.of M z).obj ^ n)
        (a + (bits (InfinitePlace K) + b)) (b + charge d n) W := by
  obtain ⟨m, hm, hz⟩ := (Layout.res_iff ..).mp res
  use Fintype.card (X × Y) + Fintype.card X * Fintype.card S
  intro n a b W hb stable h
  rw [←Raw.power_obj]
  obtain ⟨hv, u, hu, h⟩ := h
  choose I tI hi w j eq g using h
  let E := Σ σ , I <| .inr σ
  let wt (e : E)  := u (.inr e.1) + j _ e.2
  let f e x : ℂ := ↑((2:ℝ)^(-wt e)) * e.1.embedding (w _ e.2 x)
  -- One decomposition works at all the archimedean places simultaneously.
  obtain ⟨B, tB, hB, p, d, em, h⟩ := benign_power hm n f
  let extra := bits (Fin n → Y) + (bits (InfinitePlace K) + b)
  have he : 0 ≤ extra := add_nonneg (bits_nonneg _) <| add_nonneg (bits_nonneg _) hb
  apply SpanBound.liquid  (v := tpow z n)
  refine ⟨B, tB, ?_, p, fun i => act (d i) <| tpow v n, fun y => ?_, fun i => ?_⟩
  apply le_trans _ <| two_mono <| le_add_of_nonneg_left hb
  rw [two_charge]
  exact_mod_cast hB
  rw [tpow_apply]
  simp_rw [hz, Fintype.prod_sum, Finset.prod_mul_distrib, em, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [act, Finset.mul_sum, tpow_apply]
  grind
  refine ⟨fun y => IsIntegral.sum _ fun x _ => (hv x).mul <| isIntegral_intCast _,
    fun t => extra + u t, ?_, fun t => ?_⟩
  rw [tax_add, tax_const]
  linarith  
  refine ⟨_, _, (hi t).trans <| two_mono <| le_add_of_nonneg_right <| charge_nonneg ..,
    fun k => act (d i) <| w t k, j t, fun y => ?_, fun k => ⟨?_, fun hn => ?_⟩⟩
  simpa only [act, eq t, Finset.sum_mul] using Finset.sum_comm
  rw [add_assoc]
  cases t with
  | inl => exact (fits_act_fin _ (g ..).1).mono <| le_add_of_nonneg_left he
  | inr σ =>
    rw [fits_scaled]
    simp_rw [entry_act]
    apply le_trans _ <| (h i).2.trans (by
  apply le_trans _ <| le_self_pow₀ (Real.one_le_rpow (by norm_num) he) <| by decide
  rw [two_add]
  apply mul_le_mul_of_nonneg <| card_le_rpow_bits _
  have little e  := by
    have a := fits_scaled (σ:=e.1) (wt e) 0 (v:=w _ e.2)
    rw [zero_add, Real.rpow_zero, one_pow] at a
    exact a.mp (g ..).1
  apply (Finset.sum_le_sum fun e _ => little e).trans
  simp
  rw [Fintype.card_sigma, Nat.cast_sum, two_add, rpow_bits,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun σ _ => hi _
  positivity
  positivity)
    have e x : ↑((2:ℝ)^(-(u _+ j ..))) *
        σ.embedding _ = f ⟨σ, k⟩ x := rfl
    simp_rw [e]
    exact Finset.single_le_sum (f:=fun e =>
      ∑ y, ‖∑ x, f e x * d i (x, y)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      <| Finset.mem_univ _
  have rel : Obj.Res (Raw.of ..).obj (Raw.of _ <| act _ <| w t k).obj :=
    Obj.res_obj.mpr <| (Layout.res_iff ..).mpr
      ⟨_, (h i).1.hom <| Int.castRingHom K, fun _ => rfl⟩
  exact stable _ _ _ rel ((g ..).2 <| rel.ne hn) hn

/-! ### Bonds and their liquidity -/

universe u
/-- Prices on the working site set, with slopes. -/
structure WeightedPrices K S [Field K] (I : Type u) where
  price : I → Price K S
  slope : I → ℝ
  nonneg : ∀ i, 0 ≤ slope i

variable {I : Type u}
/-- Price cut: allowable given a bill at each price. -/
def WeightedPrices.within (P : WeightedPrices K S I) (b : I → ℝ) : WeightTest K S :=
  fun x j => ∀ i, P.price i x + P.slope i * j ≤ b i

/-- A bond: if nonzero, comes by restriction from a tensor with vaults
for its powers, at mass per copy `a`, logarithmic overhead and bill
per copy `b`. -/
def PowerBound (P : WeightedPrices K S I) (x : Obj K S) (a : ℝ) (b : I → ℝ)  :=
  x ≠ 0 →
  ∃ (X : Type) (_ : Fintype X) (L : Layout ..) (v : X → K),
    Obj.Res (Raw.of L v).obj x ∧
    ∃ d, ∀ n , LocalExpansion (L.pow n) (tpow v n) (n*a) (charge d n)
      <| P.within fun i => n * b i

namespace PowerBound
variable {P : WeightedPrices K S I} {x y : Obj K S} {a a' : ℝ} {b b' : I → ℝ}
lemma mono (h : PowerBound P x a b) (ha : a ≤ a') (hb : ∀ i, b i ≤ b' i) :
    PowerBound P x a' b' := by
  intro hx
  obtain ⟨X, tX, L, v, rel, d, g⟩ := h hx
  use X, tX, L, v, rel, d, fun n => (g n).mono
    (by gcongr) le_rfl fun _ _ h i => (h i).trans
      <| mul_le_mul_of_nonneg_left (hb _) <| Nat.cast_nonneg _

lemma res (h : PowerBound P x a b) (rel : x.Res y) : PowerBound P y a b := by
  intro hy
  obtain ⟨X, tX, L, v, r, g⟩ := h <| rel.ne hy
  exact ⟨X, tX, L, v, r.trans rel, g⟩

theorem via_obj {α β} (eq : (Raw.of L v).obj = (Raw.of M z).obj) (ne : (Raw.of L v).obj ≠ 0)
    (h : LocalExpansion M z α β W) : LocalExpansion L v α β W := by
  obtain ⟨e, he, eq⟩ := Raw.iso_of eq ne
  exact (show v = z ∘ e from funext eq).symm ▸ h.comap e he

lemma mul (hx : PowerBound P x a b) (hy : PowerBound P y a' b') :
    PowerBound P (x*y) (a+a') fun i => b i + b' i := by
  intro hn
  obtain ⟨X, tX, L, v, r, c, g⟩ := hx <| left_ne_zero_of_mul hn
  obtain ⟨Y, tY, M, z, s, d, h⟩ := hy <| right_ne_zero_of_mul hn
  use X × Y, inferInstance, L.prod M, tmul v z, r.mul s, c+d
  intro n
  rw [charge_add, mul_add]
  apply via_obj _ _ <| (g n).prod (h n) ..
  change (((Raw.of ..).prod <| Raw.of ..).power n).obj =
    ((Raw.of ..).power n).obj * ((Raw.of ..).power n).obj
  rw [Raw.power_obj, Raw.power_obj, Raw.power_obj, Raw.prod_obj, mul_pow]
  change (((Raw.of ..).prod <| Raw.of ..).power n).obj ≠ 0
  simpa  using pow_ne_zero _ <| (r.mul s).ne hn
  intro x j y k hx hy _ i
  simp
  linarith  [hx i, hy i, (P.price i).mul_le x y]

lemma of_fits (hv : IntegralEntries v) (g : ∀ t, LocalBound t v a) :
    PowerBound P (Raw.of L v).obj a fun i => P.price i (Raw.of L v).obj := by
  intro 
  use X, inferInstance, L, v, .refl _, 0
  intro n
  rw [charge, Nat.cast_zero, zero_mul]
  apply LocalExpansion.trivial (hv.pow _) fun t => (g t).pow _
  intro i
  simp
  change P.price i ((Raw.of ..).power n).obj ≤ _
  simp

lemma one : PowerBound P 1 0 fun _ => 0 := by
  apply (of_fits  
    (fun _ => isIntegral_one) fun _ => LocalBound.unit _).mono le_rfl
  intro i
  exact (P.price i).one.le

lemma prod {J } t (x : J → Obj ..) (a : J → ℝ) (b : J → I → ℝ)
    (h : ∀ j ∈ t, PowerBound P (x j) (a j) <| b j) :
    PowerBound P (∏ j ∈ t, x j) (∑ j ∈ t, a j) fun i => ∑ j ∈ t, b j i := by
  induction t using Finset.induction_on with
  | empty => simpa using one 
  | insert j t hj ih =>
    simp  [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j <| Finset.mem_insert_self ..).mul <| ih fun _ hk => h _ <| Finset.mem_insert_of_mem
      hk

/-- Crude bound on a fixed object after arbitrary site relabeling. -/
theorem crude x :
    ∃ a, ∀ {T } {J : Type u} (P : WeightedPrices K T J) (f : S → T),
      PowerBound P (Obj.map f x) a fun i => P.price i <| Obj.map f x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨z, hz, h⟩ := clear r.val
  obtain ⟨a, ha⟩ := h.fits
  use a, fun {T J} P f => ?_
  let L := r.lay.map f
  have scale (w : r.X → K) (a : K) : (Raw.of L w).obj.Res (Raw.of L <| a • w).obj
  apply Obj.res_obj.mpr
  simpa  [Pi.smul_def, mul_comm] using Layout.res_mul w <| L.pure_const a
  exact ((of_fits  h ha).res (by simpa  [inv_smul_smul₀ hz] using scale (z • r.val) z⁻¹ : )).mono
    le_rfl fun i => (P.price i).res <| scale ..

theorem liquidity_core [Fintype S] (h : PowerBound P x a b) (hx : x ≠ 0) :
    ∃ d, ∀ n ,
      let e := bits (InfinitePlace K) + charge d n
      HasSpanBound (x^n) (n*a + e) e <| P.within fun i => n * b i := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨X, tX, L, v, rel, c, g⟩ := h hx
  have : Nonempty X := ⟨(Raw.exists_ne <| rel.ne hx).choose⟩
  obtain ⟨d, p⟩ := liquid_power <| Obj.res_obj.mp rel
  use c+d
  intro n
  rw [charge_add]
  apply (p n _ _ _ (charge_nonneg ..) (fun _ _ _ rs hr _ i => (add_le_add_left ((P.price i).res rs)
    _).trans <| hr i) <| g n).mono _ (le_add_of_nonneg_left <| bits_nonneg _) fun _ _ => id
  linarith  [charge_nonneg d n]

open Filter in
/-- One witness at finite cost and a positive power meeting a given rate. -/
lemma liquid [Finite S] (h : PowerBound P x a b) {ε } (he : 0 < ε) :
    (∃ e, HasSpanBound x (a+e) e <| P.within b) ∧
    ∃ n : ℕ, 0 < n ∧
      HasSpanBound (x^n) (n*a + ε*n) (ε*n) (P.within fun i => n * b i) := by
  by_cases hx : x = 0
  exact hx ▸ ⟨.intro 0 HasSpanBound.zero, 1, by decide, by simp; exact HasSpanBound.zero⟩
  let := Fintype.ofFinite S
  obtain ⟨d, g⟩ := h.liquidity_core hx
  use ⟨_, by simpa using g 1⟩
  obtain ⟨n, np, hn, cn⟩ := ((eventually_gt_atTop 0).and
    <| (tendsto_natCast_atTop_atTop (R:=ℝ).eventually
    <| eventually_ge_atTop <| bits (InfinitePlace K) / (ε/2)).and <| eventually_charge_le d <|
      half_pos he).exists
  have le : bits (InfinitePlace K) + charge d n ≤ ε*n
  linarith  [(div_le_iff₀ <| half_pos he).mp hn, cn]
  use n, np, (g n).mono (by gcongr) le fun _ _ => id
end PowerBound
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
