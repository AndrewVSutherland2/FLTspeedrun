module -- Revised for ShortFLT6, adapted from OpenAI.

public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding

import Mathlib.Analysis.Normed.Field.Instances
import OAI.NumberTheory.Beal.Gauss.PriceAt

noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter

namespace OAI.NumberTheory.Beal.ScaledModel

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}

namespace CPLift

variable {p : ℕ} [Fact p.Prime] {F : Type}

section

variable [NormedField F] [IsAlgClosed F] [CompleteSpace F]
variable (w : PPlace K p) (e : K →+* F) (he : ∀ x, ‖e x‖ = w.place.abv x)
include he

lemma algCl : ∃ f : PadicAlgCl p →+* F, (∀ x, ‖f x‖ = ‖x‖) ∧ ∀ x, f (w.embedding x) = e x := by
  -- The closure of K inside the algebraic closure contains ℚp, by density of ℚ.
  let S := w.embedding.fieldRange
  have mem (x : ℚ_[p]) : algebraMap ℚ_[p] (PadicAlgCl p) x ∈ S.topologicalClosure := by
    refine (Padic.denseRange_ratCast p).induction_on x
      (S.isClosed_topologicalClosure.preimage (continuous_algebraMap ..)) ?_
    intro q
    exact S.le_topologicalClosure (RingHom.mem_fieldRange.mpr ⟨q, map_ratCast w.embedding q⟩)
  let E := S.topologicalClosure.toIntermediateField mem
  let i := (w.embedding.codRestrict E (fun x =>
    S.le_topologicalClosure (w.embedding.mem_fieldRange_self x))).comp
      (WithAbs.equiv w.place.abv).toRingHom
  let j := e.comp (WithAbs.equiv w.place.abv).toRingHom
  have hi : Isometry i := AddMonoidHomClass.isometry_of_norm _ fun x => w.norm_embedding x.ofAbs
  have hj : Isometry j := AddMonoidHomClass.isometry_of_norm _ fun x => he x.ofAbs
  have hd : DenseRange i := by
    intro x
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    change x.val ∈ closure _
    apply closure_mono _ (show x.val ∈ closure (Set.range w.embedding) from x.prop)
    rintro _ ⟨a, rfl⟩
    exact ⟨i (WithAbs.toAbs _ a), Set.mem_range_self _, rfl⟩
  let g := IsDenseInducing.extendRingHom hi.isUniformInducing hd hj.uniformContinuous
  have hgi (x) : g (i x) = j x :=
    (hi.isUniformInducing.isDenseInducing hd).extend_eq hj.continuous x
  have hg (x) : ‖g x‖ = ‖x‖ := by
    have hc : Continuous g :=
      (uniformContinuous_uniformly_extend hi.isUniformInducing hd hj.uniformContinuous).continuous
    refine hd.induction_on x (isClosed_eq hc.norm continuous_norm) fun a => ?_
    rw [hgi, hj.norm_map_of_map_zero (map_zero _), hi.norm_map_of_map_zero (map_zero _)]
  let := g.toAlgebra
  let f : PadicAlgCl p →ₐ[E] F := IsAlgClosed.lift
  refine ⟨f.toRingHom, fun x => ?_, fun x => ?_⟩
  · change NumberField.place f.toRingHom x = spectralNorm ℚ_[p] _ x
    refine spectralNorm_unique_field_norm_ext (fun y => ?_) x
    change ‖f (algebraMap E _ (algebraMap ℚ_[p] E y))‖ = ‖y‖
    rw [f.commutes]
    exact (hg _).trans (norm_algebraMap' ..)
  · exact (f.commutes (i (WithAbs.toAbs _ x))).trans (hgi _)

open UniformSpace.Completion in
lemma complex : ∃ f : ℂ_[p] →+* F, (∀ x, ‖f x‖ = ‖x‖) ∧ ∀ x, f (w.embedding x) = e x := by
  obtain ⟨g, hg, h⟩ := algCl w e he
  have hi : Isometry g := AddMonoidHomClass.isometry_of_norm _ hg
  let f := extensionHom g hi.continuous
  have hf : Isometry f := hi.completion_extension
  exact ⟨f, hf.norm_map_of_map_zero (map_zero f), fun x => (extensionHom_coe ..).trans (h _)⟩
end

section

variable {A B : Type} [Field A] [CharZero A] [Field B] [CharZero B]

lemma mem_range [IsAlgClosed A] (g : A →+* B) {x} (hx : IsAlgebraic ℚ x) : x ∈ g.range := by
  let := g.toAlgebra
  have h : x ∈ algebraicClosure A B := mem_algebraicClosure_iff.mpr (hx.tower_top A)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure A B),
    IntermediateField.mem_bot] at h
  exact h

lemma map_alg (g : A →+* B) [Algebra.IsAlgebraic ℚ A] (x : A) : IsAlgebraic ℚ (g x) :=
  (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom g.toRatAlgHom

lemma factor [IsAlgClosed A] (g : A →+* B) (f : K →+* B) : ∃ e : K →+* A, ∀ x, g (e x) = f x := by
  let f₁ := f.codRestrict g.range fun x => mem_range _ (map_alg f x)
  let h := RingEquiv.ofLeftInverse (Function.leftInverse_invFun g.injective)
  exact ⟨h.symm.toRingHom.comp f₁, fun x => congrArg Subtype.val (h.apply_symm_apply (f₁ x))⟩

open IsUltrametricDist

variable [NormedField F] [IsUltrametricDist F]

lemma add_error {r : ℝ} {x y x' y' z : F} (hx : ‖x - x'‖ ≤ r) (hy : ‖y - y'‖ ≤ r)
    (hz : ‖x + y - z‖ ≤ r) : ‖z - (x' + y')‖ ≤ r := by
  rw [show z - (x' + y') = -(x + y - z) + ((x - x') + (y - y')) by abel]
  exact (norm_add_le_max ..).trans
    (max_le ((norm_neg _).le.trans hz) ((norm_add_le_max ..).trans (max_le hx hy)))

lemma mul_error {r : ℝ} {x y x' y' z : F} (hx : ‖x - x'‖ ≤ r) (hy : ‖y - y'‖ ≤ r)
    (hz : ‖x * y - z‖ ≤ r) (hx' : ‖x'‖ ≤ 1) (hy' : ‖y‖ ≤ 1) : ‖z - x' * y'‖ ≤ r := by
  rw [show z - x' * y' = -(x * y - z) + ((x - x') * y + x' * (y - y')) by grobner]
  refine (norm_add_le_max ..).trans (max_le ((norm_neg _).le.trans hz)
    ((norm_add_le_max ..).trans (max_le ?_ ?_))) <;> rw [norm_mul]
  · exact (mul_le_of_le_one_right (norm_nonneg _) hy').trans hx
  · exact (mul_le_of_le_one_left (norm_nonneg _) hx').trans hy

lemma approx {A : Type} [Field A] (g : A →+* F) (hg : DenseRange g) {ε : ℝ} (he : 0 < ε) (x : F) :
    ∃ y, ‖x - g y‖ ≤ ε ∧ ‖g y‖ = ‖x‖ ∧ (∀ z, x = g z → y = z) := by
  by_cases hx : x ∈ Set.range g
  · obtain ⟨y, rfl⟩ := hx
    exact ⟨y, by simpa using he.le, rfl, fun _ h => g.injective h⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; exact hx ⟨0, map_zero _⟩)
  obtain ⟨y, hy⟩ := hg.exists_dist_lt x (lt_min he hn)
  rw [dist_eq_norm, lt_min_iff] at hy
  refine ⟨y, hy.1.le, ?_, fun z e => (hx ⟨z,e.symm⟩).elim⟩
  have : ‖x‖ = ‖-g y‖ :=
    norm_eq_of_add_norm_lt_max (by rw [← sub_eq_add_neg]; exact hy.2.trans_le (le_max_left ..))
  simpa using this.symm

end

section

variable {A : Type} [NormedField A] [IsUltrametricDist A]
  [IsAlgClosed A] [CharZero A]

open UniformSpace
lemma approx_complex (w : PPlace K p) (e : K →+* A)
    (he : ∀ x, ‖e x‖ = w.place.abv x) {r : ℝ} (hr : 0 < r) :
    ∃ f : ℂ_[p] → A, (∀ x, f (w.embedding x) = e x) ∧
      (∀ x, ‖f x‖ = ‖x‖) ∧
      (∀ x y, ‖f (x+y) - (f x + f y)‖ ≤ r) ∧
      (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖f (x*y) - f x * f y‖ ≤ r) := by
  let g := algebraMap A (Completion A)
  obtain ⟨x0,hx0⟩ : ∃ x, 1 < w.place.abv x := w.place.isNontrivial.exists_abv_gt_one
  let : NontriviallyNormedField (Completion A) := .mk ⟨(e x0 : A), by
    rwa [Completion.norm_coe, he]⟩
  have : CharZero (Completion A) := (RingHom.charZero_iff g.injective).mp inferInstance
  have : IsUltrametricDist (Completion A) := IsUltrametricDist.of_normedAlgebra A
  have : IsAlgClosed (Completion A) :=
    IsAlgClosed.of_denseRange (K:=A) (L:=Completion A) Completion.denseRange_coe
  have norm (x) : ‖g x‖ = ‖x‖ := Completion.norm_coe _
  obtain ⟨ι, hi, hi'⟩ := complex w (g.comp e) fun x => (norm _).trans (he x)
  choose f err val exact_ using fun x => approx g Completion.denseRange_coe hr (ι x)
  refine ⟨f, fun x => exact_ _ _ (hi' x), fun x => ?_, fun x y => ?_, fun x y hx hy => ?_⟩
  · rw [← norm, val, hi]
  · rw [← norm, map_sub, map_add]
    exact add_error (err x) (err y) (by rw [← map_add]; exact err _)
  · rw [← norm, map_sub, map_mul]
    apply mul_error (err x) (err y) (by rw [← map_mul]; exact err _)
    · rwa [val, hi]
    · rwa [hi]

end

variable {κ : ℝ}

structure Spec (L : ScaledModel v κ) (i : L.I) (n : ℕ) (c : ℂ_[v.resPrime] → L.B) : Prop where
  alg (x) : IsAlgebraic ℚ (c x)
  emb (x : K) : c (v.embedding x) = L.emb x
  val (x) : (L.lab i).av (c x) = ‖x‖ ^ L.t i
  add (x y) :
    (L.lab i).av (c (x+y) - (c x + c y)) ≤ (L.lab i).av v.resPrime.val ^ n
  mul {x y} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (L.lab i).av (c (x*y) - c x * c y) ≤ (L.lab i).av v.resPrime.val ^ n

lemma exists_spec (L : ScaledModel v κ) (i : L.I) (n : ℕ) : ∃ c, Spec L i n c := by
  obtain ⟨g⟩ := (L.lab i).hasQbar
  obtain ⟨e, he⟩ := factor g L.emb
  have ht := inv_pos.mpr (L.t_pos i)
  let a := powAbs _ (L.lab i).ultra ht
  let := (a.comp g.injective).toNormedField
  have : IsUltrametricDist (AlgebraicClosure ℚ) := by
    refine IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mpr fun x y => ?_
    change a (g (x+y)) ≤ _
    rw [map_add]
    exact powAbs_ultra _ _ _ _ _
  have gn (x) : ‖x‖ = (L.lab i).av (g x) ^ (L.t i)⁻¹ := powAbs_apply ..
  let w : PPlace K v.resPrime := ⟨v,rfl⟩
  have he' (x) : ‖e x‖ = w.place.abv x := by
    rw [gn, he, L.av_emb, ← Real.rpow_mul (v.abv.nonneg _),
      mul_inv_cancel₀ (L.t_pos i).ne', Real.rpow_one]
    rfl
  have hp := pow_pos (L.lab i).av_p_pos n
  obtain ⟨f, hfe, hf, ha, hm⟩ := approx_complex w e he' (Real.rpow_pos_of_pos hp (L.t i)⁻¹)
  refine ⟨g ∘ f, fun x => @map_alg _ _ _ _ _ _ g
    (AlgebraicClosure.isAlgebraic ℚ) (f x), fun x =>
    (congrArg g (hfe x)).trans (he _), fun x => ?_, fun x y => ?_, fun {x y} hx hy => ?_⟩
  · rw [← hf, gn, ← Real.rpow_mul ((L.lab i).av.nonneg _),
      inv_mul_cancel₀ (L.t_pos i).ne', Real.rpow_one]
    rfl
  all_goals apply (Real.rpow_le_rpow_iff ((L.lab i).av.nonneg _) hp.le ht).mp
  · simpa only [gn, map_add, map_sub] using! ha x y
  · simpa only [gn, map_mul, map_sub] using! hm x y hx hy

end CPLift

variable {κ : ℝ} (L : ScaledModel v κ)

section
variable (i : L.I) (n : ℕ)

/-- A copy of `ℂ_[p]` in the lab, accurate to precision `n`. -/
public def cp : ℂ_[v.resPrime] → L.B := (CPLift.exists_spec L i n).choose

theorem cp_spec : CPLift.Spec L i n (L.cp i n) := (CPLift.exists_spec L i n).choose_spec

public theorem cp_alg (x) : IsAlgebraic ℚ (L.cp i n x) := (L.cp_spec ..).alg x

@[simp] public theorem cp_embedding (x : K) :
    L.cp i n (v.embedding x) = L.emb x := (L.cp_spec ..).emb x

@[simp] public theorem av_cp (x) : (L.lab i).av (L.cp i n x) = ‖x‖ ^ L.t i := (L.cp_spec ..).val x

@[simp] public theorem cp_zero : L.cp i n 0 = 0 := by simpa using L.cp_embedding i n 0

@[simp] public theorem cp_one : L.cp i n 1 = 1 := by
  simpa [PadicComplex.coe_eq] using L.cp_embedding i n 1

public theorem cp_mem_O {x} (hx : ‖x‖ ≤ 1) : L.cp i n x ∈ (L.lab i).O := by
  apply (L.lab i).mem_O_of_alg _ ((L.cp_spec ..).alg _)
  rw [av_cp]
  exact Real.rpow_le_one (norm_nonneg _) hx (L.t_pos i).le

end

@[expose] public section

/-- p-adic shadows in the stage rings. Used within the closed unit ball.
At fixed precision n, ring operations are respected modulo p^n. -/
def sec (n : ℕ) (x : ℂ_[v.resPrime]) (j : L.ι) : L.R j := L.red j (L.cp j.1 n x)

variable {x y : ℂ_[v.resPrime]} (n : ℕ)

@[simp] theorem sec_zero (j : L.ι) : L.sec n 0 j = 0 := by simp [sec]
@[simp] theorem sec_one (j : L.ι) : L.sec n 1 j = 1 := by simp [sec]

@[simp] theorem sec_embedding (x : 𝓞 K) (j : L.ι) :
    L.sec n (v.embedding x) j = L.glob j x := by simp [sec]

theorem dvd_red (i : L.I) {a b : L.B} (ha : a ∈ (L.lab i).O) (hn : a ≠ 0)
    (alg : IsAlgebraic ℚ (b / a)) (h : (L.lab i).av b ≤ (L.lab i).av a) :
    ∀ᶠ j in LocalModel.U L.B, (L.lab i).red j a ∣ (L.lab i).red j b := by
  have hc : b / a ∈ (L.lab i).O := (L.lab i).mem_O_of_alg (by
    rw [map_div₀]
    exact div_le_one_of_le₀ h ((L.lab i).av.nonneg _)) alg
  filter_upwards [(L.lab i).eventually_mem_S ha, (L.lab i).eventually_mem_S hc] with j hx hy
  exact ⟨_, by rw [← LocalModel.red_mul _ hx hy, mul_div_cancel₀ _ hn]⟩

local notation "p" => v.resPrime.val

private theorem dvd_error (i : L.I) {b : L.B} (hb : IsAlgebraic ℚ b)
    (h : (L.lab i).av b ≤ (L.lab i).av p ^ n) :
    ∀ᶠ j in LocalModel.U L.B, (p : (L.lab i).R j)^n ∣ (L.lab i).red j b := by
  have hm : (p : L.B)^n ∈ (L.lab i).O := pow_mem (natCast_mem ..) _
  have hn := pow_ne_zero n (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero : (p : L.B) ≠ 0)
  filter_upwards [L.dvd_red i hm hn (b := b) (by
    rw [div_eq_mul_inv]; exact hb.mul ((isAlgebraic_natCast ..).pow n).inv)
    (by rwa [map_pow])] with j hj
  rwa [LocalModel.red_pow _ (natCast_mem ..), LocalModel.red_natCast] at hj

theorem sec_add (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, (p : L.R j)^n ∣ L.sec n (x+y) j - (L.sec n x j + L.sec n y j) := by
  refine L.eventually_iff.mpr (Eventually.of_forall fun i => ?_)
  have hg := (L.cp_alg i n (x+y)).sub ((L.cp_alg i n x).add (L.cp_alg i n y))
  have hz := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  filter_upwards [L.dvd_error n i hg ((L.cp_spec ..).add x y),
    (L.lab i).eventually_mem_S (L.cp_mem_O i n hx), (L.lab i).eventually_mem_S (L.cp_mem_O i n hy),
    (L.lab i).eventually_mem_S (L.cp_mem_O i n hz)] with j hd h1 h2 h3
  rwa [LocalModel.red_sub _ h3 (add_mem h1 h2), LocalModel.red_add _ h1 h2] at hd

theorem sec_mul (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, (p : L.R j)^n ∣ L.sec n (x*y) j - L.sec n x j * L.sec n y j := by
  refine L.eventually_iff.mpr (Eventually.of_forall fun i => ?_)
  have hg := (L.cp_alg i n (x*y)).sub ((L.cp_alg i n x).mul (L.cp_alg i n y))
  have hz : ‖x*y‖ ≤ 1 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  filter_upwards [L.dvd_error n i hg ((L.cp_spec ..).mul hx hy),
    (L.lab i).eventually_mem_S (L.cp_mem_O i n hx), (L.lab i).eventually_mem_S (L.cp_mem_O i n hy),
    (L.lab i).eventually_mem_S (L.cp_mem_O i n hz)] with j hd h1 h2 h3
  rwa [LocalModel.red_sub _ h3 (mul_mem h1 h2), LocalModel.red_mul _ h1 h2] at hd

end
end OAI.NumberTheory.Beal.ScaledModel
