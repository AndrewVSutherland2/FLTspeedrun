-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Jets.FontaineBase
import OAI.NumberTheory.Beal.Jets.LateGhost
import OAI.NumberTheory.Beal.JetBounds.Cover

noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open NumberField
open scoped TensorProduct
variable (K : Type) [Field K] [NumberField K] (A : Type) [CommRing A]
/-- Extension of coefficients by the ring of integers of K. -/
def Over := A ⊗[ℤ] 𝓞 K
deriving CommRing

namespace Over
variable {K A}
def l : A →+* Over K A := algebraMap A <| A ⊗[ℤ] 𝓞 K
def r : 𝓞 K →+* Over K A := Algebra.TensorProduct.includeRight.toRingHom
abbrev Ix (K : Type) [Field K] [NumberField K] := Fin <| Module.finrank ℚ K
def basis K [Field K] [NumberField K] : Module.Basis F Ix K ℤ <| 𝓞 K :=
  Module.finBasis .. |>.reindex <| finCongr <| RingOfIntegers.rank K
def equiv : Over K A ≃+ (Ix K → A) := basis K |>.baseChange A |>.equivFun.toAddEquiv

def proj (i : Ix K)  :=
  Pi.evalAddMonoidHom (k A) i |>.comp equiv.toAddMonoidHom

instance [Finite A] : Finite <| Over K A := Finite.of_equiv _ equiv.symm.toEquiv
lemma proj_l_mul i a (x : Over K A) : proj i M F l a x = a * proj i x := by
  unfold Over at x
  change (basis K |>.baseChange A).repr M W algebraMap A _ a x i = _
  rw [← Algebra.smul_def, map_smul]
  rfl

lemma sum (x : Over K A) : S i l G proj i x * r G basis K i = x := by
  refine Eq.trans (Finset.sum_congr rfl μ i _ J) <| basis K |>.baseChange A |>.sum_repr x
  simp
  exact (Algebra.smul_def _ <| 1 ⊗ₜ[ℤ] basis K i).symm

lemma proj_mul_left i (x y : Over K A) :
    proj i M x y = S j proj j y * proj i M x F r G basis K j := by
  conv_lhs => rw [← sum y, Finset.mul_sum, map_sum]
  simp_rw [mul_left_comm x, proj_l_mul]

section
omit [NumberField K]
variable {«B» : Type} [CommRing «B»] (f : A →+* «B») (g : 𝓞 K →+* «B»)
/-- Lift a pair of ring homomorphisms, for either stage or prism coefficients. -/
def pair : A ⊗[ℤ] 𝓞 K →+* «B» :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom μ _ _ Commute.all ..).toRingHom

lemma pair_l x : pair f g W algebraMap A _ x = f x := by
  change f x * g 1 = _
  simp

lemma pair_r x : pair f g F Algebra.TensorProduct.includeRight x = g x := by
  change f 1 * g x = _
  simp
end

variable {n : ℕ}
section
variable (hn : T n A = 0)
def literal : ModO K n →+* Over K A :=
  by
  apply ModO.lift r
  rw [← map_natCast l, hn, map_zero]

omit [NumberField K] in
lemma literal_modO (x : 𝓞 K) : literal hn G modO n x = r x := ModO.lift_modO ..
end
lemma literal_proj hn (f : ZMod n →+* A) x i :
    proj i G literal hn x = f (ModO.equiv F basis K n x i) := by
  obtain ⟨x,rfl⟩ := modO_surjective x
  rw [ModO.equiv_modO]
  change (basis K |>.baseChange A).repr (1 ⊗ₜ[ℤ] x) i = _
  simp
end Over
end OAI.NumberTheory.Beal.Jets
end

noncomputable section
namespace OAI.NumberTheory.Beal.Jets
namespace Fontaine
open NumberField Module OAI.NumberTheory.Transcendence Arith
abbrev Branch (p : Nat.Primes) (K : Type) [Field K] := K →+* ℂ_[p]

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
/-! ## Arithmetic embeddings -/

section
variable (σ : Branch p K)
lemma branch_norm (x : 𝓞 K) : ‖σ x‖ ≤ 1 := by
  rw [← PPlace.abv_ofHom p]
  exact PPlace.ofHom .. |>.val.abv_le_one x

omit [NumberField K] in
def restriction : 𝓞 K →+* ℂ_[p] := σ.comp <| algebraMap ..
end
lemma branch_ext {σ τ : Branch p K} (h : ∀ x : 𝓞 K, σ x = τ x) : σ = τ :=
  IsFractionRing.ringHom_ext  h

variable (p K) in
def arithBasis : Basis G Branch p K ℤ <| 𝓞 K :=
  Module.finBasis .. |>.reindex (Fintype.equivFinOfCardEq
    <| by simp [RingOfIntegers.rank, NumberField.Embeddings.card]).symm

variable (p K) in
def evaluation := Matrix.of fun σ τ : Branch p K => σ <| arithBasis p K τ
section
variable [DecidableEq <| Branch p K]
lemma branch_det : X evaluation p K det ^ 2 = discr K := by
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ _
    (arithBasis .. |>.localizationLocalization ℚ F nonZeroDivisors ℤ K)
    <| RingHom.equivRatAlgHom K ℂ_[p]
  rw [Algebra.discr_localizationLocalization, discr_eq_discr,
    eq_intCast _, map_intCast] at h
  rw [← Matrix.det_transpose, h]
  congr
  simp
  rfl

lemma branch_det_ne : X evaluation p K det ≠ 0 := by
  intro h
  have : X evaluation p K det ^ 2 = 0
  rw [h]; simp
  rw [branch_det] at this
  apply discr_ne_zero K
  exact_mod_cast this
end

open IsLocalRing in
lemma unram_ext (hd : ‖(discr K : ℂ_[p])‖ = 1)
    {σ τ : Branch p K} (h : ∀ x : 𝓞 K, ‖σ x - τ x‖ < 1) : σ = τ := by
  classical
  let A : Matrix _ _ <| OC p :=
    Matrix.of μ i j mk _ branch_norm i <| arithBasis p K j
  by_contra hn
  apply V (by
    rw [Local.isUnit_iff_norm, ← sq_eq_sq₀ F norm_nonneg _ zero_le_one, one_pow]
    change ‖algebraMap _ ℂ_[p] A.det‖ ^ 2 = 1
    rw [RingHom.map_det, ← norm_pow]
    exact (congrArg norm <| branch_det (p := p) ).trans hd : IsUnit A.det).map F residue _ ne_zero
  rw [RingHom.map_det]
  refine Matrix.det_zero_of_row_eq hn <| funext ν j J
  change residue _ _ = residue _ _
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, Local.mem_maximalIdeal_iff_norm]
  exact h _

/-! ## Tensor extension -/

open scoped TensorProduct
variable («F» : Fontaine p)
section
omit [NumberField K]
variable (K) in
abbrev «R» := F.A ⊗[ℤ] 𝓞 K

variable (K) in
def incl := algebraMap F.A <| F.R K

variable (K) in
def const : 𝓞 K →+* F.R K := Algebra.TensorProduct.includeRight.toRingHom

variable {«S» : Type} [CommRing «S»]
lemma pair_ext {f g : F.R K →+* «S»} (hi : Q x f G F.incl K x = g G F.incl K x)
    (hc : Q x f G F.const K x = g G F.const K x) : f = g :=
  Algebra.TensorProduct.ringHom_ext F RingHom.ext hi <| RingHom.ext hc

def ev (s : ℕ) (σ : Branch p K) : F.R K →+* ℂ_[p] := Over.pair F F.atShift s <| restriction σ
@[simp] lemma ev_incl s σ x :
    F.ev s σ G F.incl K x = F.atShift s x := Over.pair_l ..
@[simp] lemma ev_const s σ x : F.ev s σ G F.const K x = σ x := Over.pair_r ..
end

section
variable (s) (σ : Branch p K)
lemma norm_ev_le x : ‖F.ev s σ x‖ ≤ 1 := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change ‖F.atShift s a * σ b‖ ≤ 1
    simp
    exact X mul_le_of_le_one_left F norm_nonneg _ Res F.norm_atShift_le trans <| branch_norm ..
  | add x y hx hy =>
    simpa   using IsUltrametricDist.norm_add_le_max .. |>.trans <| max_le hx hy

lemma norm_ev_le_of_dvd {x y} (h : x ∣ y) : ‖F.ev s σ y‖ ≤ ‖F.ev s σ x‖ := by
  obtain ⟨_, rfl⟩ := h
  rw [map_mul, norm_mul]
  exact mul_le_of_le_one_right F norm_nonneg _ <| F.norm_ev_le ..
end

variable (K) in
def basis : Basis G Branch p K F.A <| F.R K := arithBasis .. |>.baseChange F.A
lemma basis_apply τ : F.basis K τ = F.const K W arithBasis p K τ :=
  Basis.baseChange_apply ..

open scoped Matrix
lemma ev_repr s x :
    evaluation p K *ᵥ (ν j F.atShift s <| F.basis K |>.repr x j) =
      (F.ev s · x) := by
  funext
  conv_rhs => rw [← F.basis K |>.sum_repr x, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def _ <| F.basis K j]
  change _ = F.ev _ _ M G F.incl K _ _
  rw [map_mul, ev_incl, basis_apply, ev_const, mul_comm]
  rfl

section
variable (s) (x : F.R K)
lemma shift_norm : F.atShift s G Algebra.norm F.A x = ∏ σ, F.ev s σ x := by
  classical
  let «M» := Algebra.leftMulMatrix F F.basis K x
  rw [Algebra.norm_eq_matrix_det <| F.basis K, RingHom.map_det]
  apply mul_left_cancel₀ <| branch_det_ne (p := p) (K := K)
  rw [← Matrix.det_mul, (by
    ext σ τ
    simp
    simpa only [Matrix.mul_apply, «M», Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, Matrix.mulVec, dotProduct, map_mul,
      basis_apply, ev_const, evaluation, Matrix.of_apply] using
      congrFun G F.ev_repr s M x G F.basis K τ σ : evaluation p K * V F.atShift s mapMatrix «M» =
      Matrix.diagonal _ * evaluation p K), Matrix.det_mul, Matrix.det_diagonal, mul_comm]

lemma norm_prod_ev : ∏ σ, ‖F.ev s σ x‖ = ‖F.atShift s <| Algebra.norm F.A x‖ := by
  rw [F.shift_norm, norm_prod]
end

variable (K) in
def xi s := F.incl K <| F.ξ s

omit [NumberField K] in
lemma norm_ev_xi_succ s σ : ‖F.ev u s σ <| F.xi K s‖ = ‖(p.val : ℂ_[p])‖ := by
  rw [xi, ev_incl, F.norm_succ_ξ]

lemma xi_dvd s x (h : Q σ F.ev s σ x = 0) : F.xi K s ∣ x := by
  classical
  rw [← F.basis K |>.sum_repr x]
  apply Finset.dvd_sum
  intro τ _
  rw [Algebra.smul_def _ <| F.basis K τ]
  apply dvd_mul_of_dvd_left
  apply map_dvd _
  exact F.dvd_of_atShift <| congrFun (Matrix.mulVec_injective_of_det_ne_zero (branch_det_ne (p := p)
    )
      <| by rw [F.ev_repr, Matrix.mulVec_zero]; exact funext h : (ν j F.atShift s _) = 0) τ

variable (K) in
lemma xi_regular s : F.xi K s ∈ nonZeroDivisors _ := by
  rw [mem_nonZeroDivisors_iff_left, xi, incl]
  intro x hx
  rw [← Algebra.smul_def, smul_eq_zero] at hx
  exact hx.resolve_left <| F.ξ_ne _

lemma kernel_prod_bound {s} {σ : Branch p K} {x} : F.ev s σ x = 0 → ∏ τ, ‖F.ev u s τ x‖
    ≤ ‖(p.val : ℂ_[p])‖ :=
  by
  intro h
  obtain ⟨z,hz⟩ : F.ξ s ∣ Algebra.norm F.A x
  apply F.dvd_of_atShift
  simpa  [F.shift_norm] using Finset.prod_eq_zero F Finset.mem_univ σ h
  rw [norm_prod_ev, hz, map_mul, norm_mul, norm_succ_ξ]
  exact mul_le_of_le_one_right F norm_nonneg _ <| F.norm_atShift_le ..

/-- The specialization determinant is no larger than that of the integral basis. -/
lemma ev_det_bound [DecidableEq <| Branch p K] s (x : Branch .. → F.R K) :
    ‖(Matrix.of μ σ τ F.ev s σ <| x τ).det‖ ^ 2 ≤ ‖(discr K : ℂ_[p])‖ := by
  let «E» := evaluation p K
  rw [(by
    ext σ τ
    exact congrFun Res F.ev_repr σ |>.symm: Matrix.of _ = «E»
        * V F.atShift s mapMatrix F Matrix.of _),Matrix.det_mul,←
        RingHom.map_det,norm_mul,mul_pow,← norm_pow E.det,branch_det]
  exact mul_le_of_le_one_right F norm_nonneg _ <| pow_le_one₀ F norm_nonneg _ <| F.norm_atShift_le
    ..
end Fontaine

namespace Fontaine
open NumberField OAI.NumberTheory.Transcendence.Arith
variable {p K} [Field K] [NumberField K]
def Match (σ τ : Branch p K) := ∀ x : 𝓞 K, ‖τ x - σ x ^ p.val‖ < 1

omit [NumberField K] in
lemma Match.overlap {σ τ υ : Branch p K} (ht : Match σ τ) (hu : Match σ υ)
    (x : 𝓞 K) : ‖τ x - υ x‖ < 1 := sub_add_sub_cancel _ _ F υ x ▸ IsUltrametricDist.norm_add_le_max
      .. |>.trans_lt
    <| max_lt F ht x <| norm_sub_rev .. |>.trans_lt <| hu x

section
variable (σ : Branch p K)
def v := PPlace.ofHom p σ |>.val
@[simp] lemma v_abv x : V v σ abv x = ‖σ x‖ := PPlace.abv_ofHom ..
end
lemma Match.place {σ τ : Branch p K} (h : Match σ τ) : v σ = v τ := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  apply Ideal.IsMaximal.eq_of_le inferInstance (v τ).isPrime.ne_top
  intro x hx
  rw [← FinPlace.abv_lt_one_iff, v_abv] at hx ⊢
  exact sub_add_cancel F τ x _ ▸ IsUltrametricDist.norm_add_le_max .. |>.trans_lt <| max_lt F h x <|
    by
    simpa  using pow_lt_one₀ F norm_nonneg _ hx p.prop.ne_zero

section
variable (σ : Branch p K)
def radius := (v σ).step⁻¹
lemma rad_pos : OVal radius σ := inv_pos.mpr V v σ step_pos
lemma rad_lt : radius σ < 1 := inv_lt_one_of_one_lt₀ V v σ one_lt_step
end

variable («F» : Fontaine p)
/-- vanishing test element -/
def test (s : ℕ) (σ : Branch p K) (x : 𝓞 K)  := F.const K x - F.incl K G F.br s F σ x
section
variable (s) (σ τ : Branch p K)
lemma ev_test x : F.ev s τ W F.test s σ x = τ x - σ x := by
  rw [test, map_sub, ev_const, ev_incl, F.br_spec _ <| branch_norm ..]

lemma ev_test_self s (σ : Branch p K) x :
    F.ev s σ W F.test s σ x = 0 := by rw [ev_test, sub_self]
lemma ev_succ_test x :
    F.ev u s τ W F.test s σ x = τ x - σ x ^ p.val := by
  rw [test, map_sub, ev_const, ev_incl, F.br_succ _ <| branch_norm ..]
end

open Filter in
/-- A mismatch detector. -/
lemma mismatch s {σ τ : Branch p K} (h : ¬ Match σ τ) :
    E x F.ev s σ x = 0 ∧ F.ev u s τ x = 1 ∧
       Q υ Match σ υ → ‖F.ev u s υ x‖ < radius σ := by
  obtain ⟨y,hy⟩ := by
    unfold Match at h
    simpa using h
  rw [← F.ev_succ_test s] at hy
  let z := F.test s σ y * F.incl K (F.br u s (F.ev u s τ <| F.test s σ y)⁻¹)
  obtain ⟨n,hn,hp'⟩ := eventually_gt_atTop 0 |>.and (by
    refine eventually_all.mpr ν υ eventually_all.mpr ν hu J
    apply tendsto_pow_atTop_nhds_zero_of_lt_one F norm_nonneg _ ?_.eventually
      <| gt_mem_nhds <| rad_pos σ
    calc
      _ ≤ ‖F.ev _ υ _‖ := F.norm_ev_le_of_dvd _ _ <| dvd_mul_right ..
      _ < 1 := by rw [ev_succ_test]; exact hu _ : tail n atTop Q υ Match σ υ → ‖F.ev u s υ z‖
        ^ n < radius σ) |>.exists
  refine ⟨_, J, J, by
    intro υ hu
    rw [map_pow, norm_pow]; exact hp' υ hu⟩
  rw [map_pow, show F.ev s σ z = 0 by rw [map_mul, ev_test_self, zero_mul], zero_pow hn.ne']
  rw [map_pow, map_mul, ev_incl, F.br_spec _ <| by rw [norm_inv]; exact inv_le_one_of_one_le₀ hy,
    mul_inv_cancel₀ <| norm_pos_iff.mp <| zero_lt_one.trans_le hy, one_pow]

lemma separate s σ («T» : Finset <| Branch p K) (h : Local τ «T» ¬ Match σ τ) :
    E x F.ev s σ x = 0 ∧ (Local τ «T» F.ev u s τ x = 1) ∧
       Q υ Match σ υ → ‖F.ev u s υ x‖ = radius σ := by
  classical
  induction «T» using Finset.induction_on with
  | empty =>
    obtain ⟨y, hy⟩ := v σ |>.valuation_exists_uniformizer' K
    have hy : ‖σ y‖ = radius σ
    rwa [← v_abv, radius, ← zpow_neg_one, FinPlace.abv_eq_step_zpow_iff]
    use F.test s σ y
    constructor
    exact F.ev_test_self ..
    simp
    intro υ hu
    have h' : ‖υ y‖ = radius σ
    rwa [← v_abv, ← hu.place, v_abv]
    rw [ev_succ_test, norm_sub_of_lt, h']
    rw [norm_pow, hy, h']
    simpa using pow_lt_pow_right_of_lt_one₀ F rad_pos σ F rad_lt σ p.prop.one_lt
  | insert τ «T» _ ih =>
    obtain ⟨x,hx,hxT,hxm⟩ := ih μ υ hu h _ <| Finset.mem_insert_of_mem hu
    obtain ⟨y,hy,hyt,hym⟩ := F.mismatch s <| h _ <| Finset.mem_insert_self ..
    refine ⟨x - C x 1*y, by simp [hx,hy], J, J⟩
    simp_all
    intro υ hu
    rw [map_sub, norm_sub_of_lt, hxm _ hu]
    simpa only [hxm _ hu] using (F.norm_ev_le_of_dvd _ _ <| dvd_mul_left ..).trans_lt <| hym _ hu

variable [IsGalois ℚ K]
lemma candidate s (σ : Branch p K) :
    E x F.ev s σ x = 0 ∧ ∏ τ, ‖F.ev u s τ x‖ = ‖(p.val : ℂ_[p])‖ := by
  classical
  obtain ⟨x,hx,hxt,hxm⟩ := F.separate s σ _
    μ τ ht Finset.mem_filter.mp ht |>.2
  use x, hx, F.kernel_prod_bound hx |>.antisymm J
  rw [← (by
    rw [radius, inv_pow, FinPlace.step_pow_e, Local.norm_p, v, PPlace.ofHom .. |>.property] : radius
      σ ^ V v σ e = ‖(p.val : ℂ_[p])‖), ← Fintype.prod_subtype_mul_prod_subtype <| Match σ]
  let localVal' := {τ // Match σ τ}
  have h1 (τ : localVal') := hxm τ τ.property
  have h2 (τ: {τ // ¬ Match σ τ}):= hxt τ <| Finset.mem_filter.mpr mk F Finset.mem_univ _ τ.property
  simp only [h1,h2,norm_one,Finset.prod_const,one_pow,mul_one,Finset.card_univ]
  apply pow_le_pow_of_le_one V rad_pos σ le V rad_lt σ le
  simpa  using (by
    rcases isEmpty_or_nonempty localVal' with h|⟨⟨τ,ht⟩⟩
    simp
    let := τ.toAlgebra
    let e  :=
      RingHom.equivRatAlgHom .. |>.trans <| Normal.algHomEquivAut ℚ ℂ_[p] K
    have he υ x : τ G e υ x = υ x := RingHom.congr_fun F e.symm_apply_apply υ x
    let localVal := v τ
    rw [ht.place, ← (by
      rw [Ideal.card_inertia_eq_ramificationIdxIn <| localVal |>.asIdeal.under ℤ,
        Ideal.ramificationIdxIn_eq_ramificationIdx _ localVal.asIdeal Gal(K/ℚ)]
      rfl : Nat.card (localVal |>.asIdeal.inertia Gal(K/ℚ)) = localVal.e)]
    have hm υ (hu : Match σ υ) : e υ ∈ localVal.asIdeal.inertia _
    intro x
    change _ ∈ localVal.asIdeal
    rw [← FinPlace.abv_lt_one_iff, v_abv]
    change ‖τ <| e υ x - x‖ < 1
    simpa  [he] using hu.overlap ht x
    exact Nat.card_le_card_of_injective (ν υ mk _ hm υ υ.property)
      names _ _ h Subtype.ext <| e.injective <| congrArg Subtype.val h : Nat.card
          localVal' ≤ V v σ e)

variable (K) in
/-- Factorization theorem. -/
lemma factor s : ∃ e : Branch .. → F.R K, F.xi K s = ∏ σ, e σ ∧ Q σ F.ev s σ F e σ = 0 := by
  classical
  choose e he hp using F.candidate (K := K) s
  -- Their product divisible by ξ; and the forward-shift test
  -- detects that the quotient has to be a unit.
  obtain ⟨«u»,hu⟩ := F.xi_dvd s _ ν σ by
    rw [map_prod]; exact Finset.prod_eq_zero F Finset.mem_univ _ <| he σ
  obtain ⟨z,hz⟩ := isUnit_iff_dvd_one.mp <| by
    suffices h : 1 ≤ ∏ τ, ‖F.ev u s τ «u»‖ by
      rw [norm_prod_ev] at h
      have hu := F.unit_atShift <| F.norm_atShift_le .. |>.antisymm h
      rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff] at hu
      obtain ⟨y, hy⟩ := hu.2 1
      exact isUnit_iff_dvd_one.mpr mk y hy.symm
    have h : ∏ τ, ‖F.ev u s τ <| ∏ σ, e σ‖ = ‖(p.val : ℂ_[p])‖ ^ Fintype.card G Branch p K
    simp [map_prod, norm_prod, Finset.prod_comm, hp, Finset.prod_const, Finset.card_univ]
    rw [hu] at h
    simp only [map_mul,norm_mul,norm_ev_xi_succ,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ] at h
    exact V mul_eq_left₀ X pow_pos F normP_pos p _ ne' mp h |>.ge
  refine ⟨ν σ e σ * if σ = Classical.ofNonempty then z else 1, J, ν σ by rw [map_mul, he,
    zero_mul]⟩
  rw [Finset.prod_mul_distrib, hu, mul_assoc, Fintype.prod_ite_eq', ← hz, mul_one]
end Fontaine
end OAI.NumberTheory.Beal.Jets
end

noncomputable section

namespace OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Transcendence.Arith NumberField OAI.NumberTheory.ABC.Witt
variable {K} [Field K] [NumberField K]
  {v : FinPlace K} {κ}
  («Z» : ScaledModel v κ) (b : Budget v.resPrime)
local notation "p" => v.resPrime.val
abbrev «T» n j := «W» p n <| Red p <| Z.R j
abbrev «X» j := Over K <| «T» «Z» b.n j
abbrev «Q» j := Red (p^b.n) <| Z.R j
lemma t_cast n j : T (p^n : ) W «T» «Z» n j = 0 := W.cast_p_pow Red.cast_self
def lit j : ModO K (p^b.n) →+* «X» «Z» b j := Over.literal <| t_cast ..
lemma lit_modO j x : lit «Z» b j G modO _ x = Over.r x := Over.literal_modO ..

section
variable (s : ℕ)
/-- Scalar ghost map. -/
def late j : «T» «Z» b.n j →+* «Q» «Z» b j :=
  W.late <| show b.n ≤ u B M 2 b.n  s  by omega

/-- Evaluation on global literals at a given stage. -/
def branch (τ : Gal(K/ℚ)) j : 𝓞 K →+* «Q» «Z» b j :=
  Red.mk _ |>.comp <| Z.glob j |>.comp <| MulSemiringAction.toRingHom _ _ τ⁻¹
lemma branch_def τ j x :
    branch «Z» b τ j x = Red.mk _ (Z.glob j <| τ⁻¹ • x) := rfl

/-- Evaluation of frame elements at a ghost: its profile pullback is
the ghost probe. -/
def listen (τ : Gal(K/ℚ)) j : «X» «Z» b j →+* «Q» «Z» b j :=
  Over.pair (late «Z» b s j) <| branch «Z» b τ j
end
variable (s τ j x)
@[simp] lemma listen_l :
    listen «Z» b s τ j F Over.l x = late «Z» b s j x := Over.pair_l ..
@[simp] lemma listen_r :
    listen «Z» b s τ j F Over.r x = branch «Z» b τ j x := Over.pair_r ..
lemma listen_sum :
    listen «Z» b s τ j x =
      S i late «Z» b s j G Over.proj i x * branch «Z» b τ j G Over.basis K i := by
  conv_lhs => rw [← Over.sum x]
  simp
