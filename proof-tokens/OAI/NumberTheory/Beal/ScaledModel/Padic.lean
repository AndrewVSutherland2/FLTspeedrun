-- Revised for ShortFLT6, adapted from OpenAI.
import OAI.NumberTheory.Beal.ScaledModel
import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
import OAI.NumberTheory.Beal.Gauss.PriceAt
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter
namespace OAI.NumberTheory.Beal.ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
namespace CPLift
variable {p : ℕ} [Fact p.Prime] {«F» : Type}
section
variable [NormedField «F»] [IsAlgClosed «F»] [CompleteSpace «F»]
variable («w» : PPlace K p) (e : K →+* «F») (he : Q x ‖e x‖ = w.place.abv x)
include he
lemma algCl : ∃ f : PadicAlgCl p →+* «F», (Q x ‖f x‖ = ‖x‖) ∧ Q x f F w.embedding x = e x := by
  -- The closure of K inside the algebraic closure contains ℚp, by density of ℚ.
  let «S» := w.embedding.fieldRange
  have mem x : algebraMap ℚ_[p] _ x ∈ S.topologicalClosure
  refine Padic.denseRange_ratCast p |>.induction_on x
    F S.isClosed_topologicalClosure.preimage Res continuous_algebraMap J
  simp
  let «E» := S.topologicalClosure.toIntermediateField mem
  let i:= (w.embedding.codRestrict «E» ν x S.le_topologicalClosure
      <| w.embedding.mem_fieldRange_self x).comp
      V WithAbs.equiv w.place.abv toRingHom
  let j := e.comp V WithAbs.equiv w.place.abv toRingHom
  have hi : Isometry i := AddMonoidHomClass.isometry_of_norm _ ν x w.norm_embedding x.ofAbs
  have hj : Isometry j := AddMonoidHomClass.isometry_of_norm _ ν x he x.ofAbs
  have hd : DenseRange i
  intro x
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_mono _ <| x.prop
  rintro _ ⟨a, rfl⟩
  use i <| WithAbs.toAbs _ a
  constructor
  exact Set.mem_range_self _
  rfl
  let g := IsDenseInducing.extendRingHom hi.isUniformInducing hd hj.uniformContinuous
  have hgi x : g _ = j x :=
    hi.isUniformInducing.isDenseInducing hd |>.extend_eq hj.continuous x
  have hg x  := by
    have hc : Continuous g :=
      uniformContinuous_uniformly_extend hi.isUniformInducing hd hj.uniformContinuous |>.continuous
    refine hd.induction_on x G isClosed_eq hc.norm continuous_norm ν a J
    rw [hgi, hj.norm_map_of_map_zero <| map_zero _, hi.norm_map_of_map_zero <| map_zero _]
  let := g.toAlgebra
  let f : PadicAlgCl p →ₐ[«E»] «F» := IsAlgClosed.lift
  refine ⟨f.toRingHom, ν x J, ν x J⟩
  change NumberField.place f.toRingHom x = spectralNorm ..
  apply spectralNorm_unique_field_norm_ext ..
  intro y
  change ‖f <| algebraMap «E» _ <| algebraMap _ «E» y‖ = ‖y‖
  rw [f.commutes]
  exact hg _ |>.trans <| norm_algebraMap' ..
  exact V f.commutes F i _ trans <| hgi _

open UniformSpace.Completion in
lemma complex : ∃ f : ℂ_[p] →+* «F», (Q x ‖f x‖ = ‖x‖) ∧ Q x f F w.embedding x = e x := by
  obtain ⟨g, hg, h⟩ := algCl «w» e he
  have hi  := AddMonoidHomClass.isometry_of_norm _ hg
  let f := extensionHom g hi.continuous
  use f, hi.completion_extension.norm_map_of_map_zero <| map_zero f, ν x extensionHom_coe
    .. |>.trans <| h _
end

section
variable {A «B» : Type} [Field A] [CharZero A] [Field «B»] [CharZero «B»]
lemma mem_range [IsAlgClosed A] (g : A →+* «B») {x} : IsAlgebraic ℚ x → x ∈ g.range := by
  intro hx
  let := g.toAlgebra
  have h  := mem_algebraicClosure_iff.mpr <| hx.tower_top A
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic <| algebraicClosure ..] at h
  assumption

def map_alg (g : A →+* «B») [Algebra.IsAlgebraic ℚ A] x :=
  Algebra.IsAlgebraic.isAlgebraic («R» := ℚ) x |>.algHom g.toRatAlgHom

open IsUltrametricDist
variable [NormedField «F»] [IsUltrametricDist «F»]
section
variable {r } {x y x' y' z : «F»} (hx : ‖x - x'‖ ≤ r) (hy : ‖y - y'‖ ≤ r)
include hx hy
def add_error (hz: ‖x + y - z‖ ≤ r):= show z - B x' y' = -C B x y z
    + B C x x' C y y' by abel ▸ norm_add_le_max .. |>.trans
    <| max_le (norm_neg _ |>.le.trans hz) <| norm_add_le_max .. |>.trans <| by simp_all

lemma mul_error (hz : ‖x * y - z‖ ≤ r) (hx' : ‖x'‖ ≤ 1) (hy' : ‖y‖ ≤ 1) : ‖z - x' * y'‖ ≤ r := by
  rw [show z - x' * y' = -C M x y z + B M C x x' y M x' C y y' by ring]
  refine norm_add_le_max .. |>.trans <| max_le (norm_neg _ |>.le.trans hz)
    <| norm_add_le_max .. |>.trans <| max_le J J <;> rw [norm_mul]
  exact mul_le_of_le_one_right F norm_nonneg _ hy' |>.trans hx
  exact mul_le_of_le_one_left F norm_nonneg _ hx' |>.trans hy
end

lemma approx {A : Type} [Field A] (g : A →+* «F») (hg : DenseRange g) {ε } (he : OVal ε) x :
    E y ‖x - g y‖ ≤ ε ∧ ‖g y‖ = ‖x‖ ∧ Q z x = g z → y = z := by
  by_cases hx : x ∈ Set.range g
  obtain ⟨y, rfl⟩ := hx
  exact ⟨y, by simpa using he.le, rfl, μ _ h g.injective h⟩
  obtain ⟨y, hy⟩ := hg.exists_dist_lt x <| lt_min he (norm_pos_iff.mpr <| by
    rintro rfl; exact hx ⟨0, map_zero _⟩ : OVal ‖x‖)
  rw [dist_eq_norm, lt_min_iff] at hy
  refine ⟨y, hy.1.le, J, by grind⟩
  have : ‖x‖ = ‖-g y‖
  apply norm_eq_of_add_norm_lt_max
  rw [← sub_eq_add_neg]; simp_all
  simp_all
end

section
variable {A : Type} [NormedField A] [IsUltrametricDist A]
  [IsAlgClosed A] [CharZero A]

open UniformSpace
lemma approx_complex («w» : PPlace K p) (e : K →+* A)
    (he : Q x ‖e x‖ = w.place.abv x) {r } : OVal r → ∃ f : ℂ_[p] → A, (Q x f F w.embedding x
        = e x) ∧
      (Q x ‖f x‖ = ‖x‖) ∧
      (R x y ‖f B x y - (f x + f y)‖ ≤ r) ∧
      R x y ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖f M x y - f x * f y‖ ≤ r := by
  intro hr
  let g := algebraMap A <| Completion A
  obtain ⟨x0,hx0⟩  := w.place.isNontrivial.exists_abv_gt_one
  let : NontriviallyNormedField <| Completion A := .«mk» mk F e x0 by
    simp_all
  have  := RingHom.charZero_iff g.injective |>.mp inferInstance
  have : IsUltrametricDist <| Completion A := IsUltrametricDist.of_normedAlgebra A
  have  :=
    IsAlgClosed.of_denseRange  (L:=Completion A) Completion.denseRange_coe
  have norm x : ‖g x‖ = ‖x‖ := Completion.norm_coe _
  obtain ⟨ι, hi, hi'⟩ := complex «w» F g.comp e <| by simp_all
  choose f err val exact_ using ν x approx g Completion.denseRange_coe hr _
  refine ⟨f, (exact_ _ _ <| hi' ·), ν x J, μ x y J, fun x y hx hy => J⟩
  rw [← norm, val, hi]
  rw [← norm, map_sub, map_add]
  apply add_error F err x <| err y
  rw [← map_add]; tauto
  rw [← norm, map_sub, map_mul]
  apply mul_error F err x F err y <| by rw [← map_mul]; tauto
  rwa [val, hi]
  rwa [hi]
end

variable {κ}
structure Spec (L : ScaledModel v κ) i n (c : ℂ_[v.resPrime] → L.B)  where
  alg x : IsAlgebraic ℚ <| c x
  emb x : c F v.embedding x = L.emb x
  val x : V L.lab i av F c x = ‖x‖ ^ L.t i
  add x y :
    V L.lab i av C F c B x y (c x + c y) ≤ V L.lab i av v.resPrime.val ^ n
  mul {x y} : ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → V L.lab i av (c M x y - c x * c y) ≤
      V L.lab i av v.resPrime.val ^ n

lemma exists_spec (L : ScaledModel v κ) i n : E c Spec L i n c := by
  let localVal := L.lab i
  obtain ⟨g⟩ := localVal |>.hasQbar
  obtain ⟨e, he⟩ : ∃ e : K →+* _, Q x g F e x = L.emb x
  let h := RingEquiv.ofLeftInverse <| Function.leftInverse_invFun g.injective
  use h.symm.toRingHom.comp <| L.emb.codRestrict g.range ν x mem_range _
      <| map_alg .., ν x congrArg Subtype.val <| h.apply_symm_apply _
  have ht := inv_pos.mpr <| L.t_pos i
  let a := powAbs _ localVal.ultra ht
  let := a.comp g.injective |>.toNormedField
  have : IsUltrametricDist <| AlgebraicClosure ℚ
  apply IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mpr
  intro x y
  change a F g _ ≤ _
  rw [map_add]
  apply powAbs_ultra
  have gn x : ‖x‖ = localVal.av F g x ^ (L.t i)⁻¹ := rfl
  let «w» : PPlace .. := .«mk» v rfl
  have he' x : ‖e x‖ = w.place.abv x
  rw [gn, he, L.av_emb, ← Real.rpow_mul <| v.abv.nonneg _,
    mul_inv_cancel₀ <| by grind, Real.rpow_one]
  rfl
  have hp := pow_pos localVal.av_p_pos n
  obtain ⟨f, hfe, hf, ha, hm⟩ := approx_complex «w» e he' <| Real.rpow_pos_of_pos hp _
  refine ⟨g ∘ f, ν x @map_alg _ _ _ _ _ _ g
    _ _, ν x X congrArg g F hfe x trans <| he _, ν x J, μ x y J, fun {x y} hx hy => J⟩
  rw [← hf, gn, ← Real.rpow_mul <| by simp,
    inv_mul_cancel₀ V L.t_pos i ne', Real.rpow_one]
  rfl
  all_goals apply Real.rpow_le_rpow_iff (by simp) hp.le ht |>.mp
  simpa  [gn] using! ha ..
  simpa  [gn] using! hm x y hx hy
end CPLift

variable {κ} (L : ScaledModel v κ)
section
variable (i n)
/-- A copy of `ℂ_[p]` in the lab, accurate to precision `n`. -/
def cp  := CPLift.exists_spec L i n |>.choose
theorem cp_spec : CPLift.Spec L i n <| L.cp i n := CPLift.exists_spec .. |>.choose_spec
theorem cp_alg x : IsAlgebraic ℚ <| L.cp i n x := L.cp_spec .. |>.alg x
@[simp] theorem cp_embedding x :
    L.cp i n F v.embedding x = L.emb x := L.cp_spec .. |>.emb x
@[simp] theorem av_cp x : V L.lab i av W L.cp i n x = ‖x‖ ^ L.t i := L.cp_spec .. |>.val x
@[simp] theorem cp_zero : L.cp i n 0 = 0 := by simpa using L.cp_embedding i n 0
@[simp] theorem cp_one : L.cp i n 1 = 1 := by
  simpa [PadicComplex.coe_eq] using L.cp_embedding i n 1

theorem cp_mem_O {x} : ‖x‖ ≤ 1 → L.cp i n x ∈ V L.lab i O := by
  intro hx
  apply L.lab i |>.mem_O_of_alg _ <| L.cp_spec .. |>.alg _
  simp
  exact Real.rpow_le_one F norm_nonneg _ hx V L.t_pos i le
end

section
/-- p-adic shadows in the stage rings. Used within the closed unit ball.
At fixed precision n, ring operations are respected modulo p^n. -/
def sec (n : ℕ) (x : ℂ_[v.resPrime]) j  := L.red j <| L.cp j.1 n x

variable {x y} (n)
@[simp] theorem sec_zero j : L.sec n 0 j = 0 := by simp [sec]
@[simp] theorem sec_one j : L.sec n 1 j = 1 := by simp [sec]
@[simp] theorem sec_embedding (x : 𝓞 K) j :
    L.sec n F v.embedding x j = L.glob j x := by simp [sec]
theorem dvd_red i {a b } : a ∈ V L.lab i O → a ≠ 0 → G IsAlgebraic ℚ cap b a → V L.lab i av b ≤
    V L.lab i av a → tail j F LocalModel.U L.B V L.lab i red j a ∣ V L.lab i red j b :=
  by
  intro ha hn alg h
  filter_upwards [L.lab i |>.eventually_mem_S ha, L.lab i |>.eventually_mem_S <| L.lab
    i |>.mem_O_of_alg (by
    simp
    apply div_le_one_of_le₀ <;> simp_all) alg] with j hx hy
  exact mk _ by rw [← LocalModel.red_mul _ hx hy, mul_div_cancel₀ _ hn]

local notation "p" => v.resPrime.val
theorem dvd_error i {b } : IsAlgebraic ℚ b → V L.lab i av b ≤ V L.lab i av p ^ n →
    tail j F LocalModel.U L.B (p : L.lab i |>.«R» j)^n ∣ V L.lab i red j b :=
  by
  intro hb h
  filter_upwards [L.dvd_red i G pow_mem Res natCast_mem _ G pow_ne_zero n F Nat.cast_ne_zero.mpr
      v.resPrime.prop.ne_zero (by
    rw [div_eq_mul_inv]; exact hb.mul (isAlgebraic_natCast .. |>.pow n).inv)
    <| by grind] with j hj
  rwa [LocalModel.red_pow _ <| natCast_mem .., LocalModel.red_natCast] at hj

theorem sec_add : ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → tail j L.U.toFilter T p F L.R j ^n ∣ L.sec n B x y j -
    (L.sec n x j + L.sec n y j) :=
  by
  intro hx hy
  refine eventually_tensor.mpr <| Eventually.of_forall ν i J
  filter_upwards [L.dvd_error n i (L.cp_alg .. |>.sub <| L.cp_alg .. |>.add <| L.cp_alg ..) <|
    L.cp_spec .. |>.add ..,
    L.lab i |>.eventually_mem_S <| L.cp_mem_O i n hx, L.lab i |>.eventually_mem_S <| L.cp_mem_O i n
      hy,
    L.lab i |>.eventually_mem_S <| L.cp_mem_O i n
        <| IsUltrametricDist.norm_add_le_max .. |>.trans <|
      max_le hx hy] with j hd h1 h2 h3
  rwa [LocalModel.red_sub _ h3 <| add_mem h1 h2, LocalModel.red_add _ h1 h2] at hd

theorem sec_mul : ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → tail j L.U.toFilter T p F L.R j ^n ∣ L.sec n
    M x y j - L.sec n x j * L.sec n y j :=
  by
  intro hx hy
  refine eventually_tensor.mpr <| Eventually.of_forall ν i J
  filter_upwards [L.dvd_error n i (L.cp_alg .. |>.sub <| L.cp_alg .. |>.mul <| L.cp_alg ..) <|
    L.cp_spec .. |>.mul hx hy,
    L.lab i |>.eventually_mem_S <| L.cp_mem_O i n hx, L.lab i |>.eventually_mem_S <| L.cp_mem_O i n
      hy,
    L.lab i |>.eventually_mem_S <| L.cp_mem_O i n <| by rw [norm_mul]; exact
        X mul_le_of_le_one_left F norm_nonneg _ hx trans hy] with j hd h1 h2 h3
  rwa [LocalModel.red_sub _ h3 <| mul_mem h1 h2, LocalModel.red_mul _ h1 h2] at hd
