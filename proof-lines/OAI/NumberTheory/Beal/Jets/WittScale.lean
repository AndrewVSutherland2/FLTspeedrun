-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.JetBounds.BoundedProbes
import OAI.NumberTheory.Beal.LocalModel.Construction
import OAI.NumberTheory.Beal.Rate
import OAI.NumberTheory.Beal.Profile.Saturation
noncomputable section
open Classical
section
open NumberField Classical
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (p : Nat.Primes) (E : Type) [Field E] [NumberField E]
abbrev _root_.Nat.Primes.jetsSlot :=
  ℕ × (E →+* ℂ_[p])
structure _root_.Nat.Primes.Prism where
  R : Type
  [ring : CommRing R]
  of : 𝓞 E →+* R
  ev : p.jetsSlot E → R →+* ℂ_[p]
  ev_of i x : ev i (of x) = i.2 x
  norm_ev_le_one i x : ‖ev i x‖ ≤ 1
  T : Submonoid R
  teich_ne {x} : x ∈ T → x ≠ 0 → ∀ i, ev i x ≠ 0
  teich_consistent {x} (hx : x ∈ T) s n σ τ : ev (s + n, τ) x = ev (s, σ) x ^ p.val ^ n
  teich : ℕ → ℂ_[p] → R
  isTeich_teich s x : teich s x ∈ T
  ev_teich s σ x : ‖x‖ ≤ 1 → ev (s, σ) (teich s x) = x
  xi : ℕ → R
  xi_def s : xi s = p.val - teich s p.val
  eta : p.jetsSlot E → R
  xi_eq_prod s : xi s = ∏ σ, eta (s, σ)
  ker i x : ev i x = 0 ↔ eta i ∣ x
  ev_eta_ne {i j} : i ≠ j → ev i (eta j) ≠ 0
  D : ℂ_[p] → ℂ_[p]
  D_add x y : ‖D (x + y) - D x - D y‖ ≤ Max.max ‖x‖ ‖y‖
  D_mul x y : ‖D (x * y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖
  clear i (a b : 𝓞 E) x z :
    ‖x‖ ≤ 1 →
      ‖z‖ ≤ 1 →
        ‖z * D x‖ ≤ 1 →
          i.2 b = i.2 a * x →
            eta i ^ 2 ∣
              teich i.1 z * of b -
                of a * (teich i.1 z * teich i.1 x + xi i.1 * teich i.1 (z * D x))
  contact_discr [LinearOrder <| E →+* ℂ_[p]] s :
    Real.log ‖(discr E : ℂ_[p])‖ ≥
      2 * ∑ σ, ∑ τ ∈ Finset.univ.filter (· < σ), Real.log ‖ev (s, σ) (eta (s, τ))‖
  contact_unram (hu : ‖(discr E : ℂ_[p])‖ = 1) s {σ τ} : σ ≠ τ → ‖ev (s, σ) (eta (s, τ))‖ = 1
  contact_frob (hu : ‖(discr E : ℂ_[p])‖ = 1) s (σ τ : E →+* ℂ_[p])
    (hf : ∀ x : 𝓞 E, ‖τ x - σ x ^ p.val‖ < 1) :
    ‖ev (s + 1, τ) (eta (s, σ))‖ = ‖(p.val : ℂ_[p])‖
attribute [instance] Nat.Primes.Prism.ring
variable {p E} (P : p.Prism E)
abbrev _root_.Nat.Primes.Prism.isTeich x :=
  x ∈ P.T
def _root_.Nat.Primes.Prism.w i x :=
  -Real.log ‖P.ev i x‖ / p.val ^ i.1
variable (i x)
lemma _root_.Nat.Primes.Prism.w_nonneg : 0 ≤ P.w i x := div_nonneg (neg_nonneg.mpr
    (Real.log_nonpos norm_nonneg.infer1 P.norm_ev_le_one.infer2)) <| by positivity
lemma _root_.Nat.Primes.Prism.w_pow (n : ℕ) : P.w i (x ^ n) = n * P.w i x := by
  simp [Nat.Primes.Prism.w, ← mul_div_assoc]
lemma _root_.Nat.Primes.Prism.teich_w {x} (hx : P.isTeich x) i j : P.w i x = P.w j x := by
  let ⟨s, σ⟩ := i
  let ⟨n, τ⟩ := j
  unfold Nat.Primes.Prism.w
  rw [← zero_add s, ← zero_add n, P.teich_consistent hx, P.teich_consistent hx _ _ σ]
  simp
  have := p.prop.pos
  field_simp
lemma _root_.Nat.Primes.Prism.eta_dvd_xi : P.eta i ∣ P.xi i.1 := by
  simpa [P.xi_eq_prod] using Finset.dvd_prod_of_mem.infer1 <| by simp
lemma _root_.Nat.Primes.Prism.ev_eta_self : P.ev i (P.eta i) = 0 :=
  P.ker .. |>.mpr dvd_rfl
lemma _root_.Nat.Primes.Prism.common_teich {ι} s (f : ι → _) (n : ℕ) c
    (h : ∀ i ∈ s, P.ev (f i) c ≠ 0) :
    ∃ z b,
      P.isTeich z ∧
        z ≠ 0 ∧
          (∀ j, P.w j z = n * ∑ i ∈ s, (P.w (f i)) c) ∧
            (∏ i ∈ s, P.eta (f i)) ^ n ∣ z - c * b := by
  let t i := P.teich (f i |>.1) <| P.ev (f i) c
  have tt i : P.isTeich <| t i := P.isTeich_teich.infer2
  have et i : P.ev _ (t i) = _ := P.ev_teich.infer1 (f i).2 _ P.norm_ev_le_one.infer2
  have nt j i (hi : i ∈ s) : P.ev j (t i) ≠ 0
  apply P.teich_ne (by solve_by_elim)
  grind
  obtain ⟨b, hb⟩ : c ∣ (∏ i ∈ s, t i) ^ n - (∏ i ∈ s, (t i - c)) ^ n
  simp [← Ideal.Quotient.eq_zero_iff_dvd]
  refine ⟨(∏ i ∈ s, t i) ^ n, b, ⟨pow_mem (prod_mem (by solve_by_elim)) _, ?_, ?_, ?_⟩⟩
  let : p.jetsSlot E := Classical.ofNonempty
  apply ne_zero_of_map (f := P.ev this)
  simp_all [Finset.prod_ne_zero_iff.mpr]
  intro
  rw [Nat.Primes.Prism.w_pow]
  unfold Nat.Primes.Prism.w
  rw [map_prod, norm_prod, Real.log_prod (by simp_all), Finset.sum_neg_distrib.infer1.symm,
    Finset.sum_div]
  congr with this
  simpa [Nat.Primes.Prism.w, et] using P.teich_w (tt this) _ <| f this
  simp_all [hb.symm, Finset.prod_dvd_prod_of_dvd, pow_dvd_pow_of_dvd, ← P.ker]
def _root_.Nat.Primes.Prism.coeta (i : p.jetsSlot E) :=
  ∏ τ ∈ Finset.univ.erase i.2, P.eta (i.1, τ)
lemma _root_.Nat.Primes.Prism.coeta_mul : P.coeta i * P.eta i = P.xi i.1 := by
  rw [mul_comm, P.xi_eq_prod]
  exact Finset.mul_prod_erase.infer1 (fun τ => P.eta (i.1, τ)) (by simp)
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Local.integers K [NormedField K] [IsUltrametricDist K] : ValuationSubring K :=
  NormedField.valuation.valuationSubring
variable (p : ℕ) [Fact p.Prime] {K} [NormedField K] [IsUltrametricDist K]
theorem _root_.Local.valuation_integers :
    NormedField.valuation.Integers (R := K) («Local».integers K) :=
  Valuation.integer.integers.infer1
theorem _root_.Local.dvd_iff_norm_le {x y : «Local».integers K} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ :=
  «Local».valuation_integers.dvd_iff_le
theorem _root_.Local.isUnit_iff_norm {x : «Local».integers K} : IsUnit x ↔ ‖x‖ = 1 :=
  «Local».valuation_integers.isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm
theorem _root_.Local.mem_maximalIdeal_iff_norm {x} :
    x ∈ IsLocalRing.maximalIdeal («Local».integers K) ↔ ‖x‖ < 1 :=
  (not_congr «Local».isUnit_iff_norm).trans <| .intro x.prop.lt_of_le_of_ne ne_of_lt
variable (K) [NormedAlgebra ℚ_[p] K]
def _root_.Local.norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast <| Algebra.algebraMap ℚ_[p] K, norm_algebraMap', Padic.norm_p]
def _root_.Nat.norm_p_lt_one : ‖(p : K)‖ < 1 := by
  simpa only [← map_natCast <| Algebra.algebraMap ℚ_[p] K, norm_algebraMap'] using
      Padic.norm_p_lt_one
theorem _root_.Local.p_mem_maximalIdeal :
    (p : «Local».integers K) ∈ IsLocalRing.maximalIdeal _ :=
  «Local».mem_maximalIdeal_iff_norm.mpr (Nat.norm_p_lt_one ..)
instance [CompleteSpace K] :
    IsAdicComplete (Ideal.span {(p : «Local».integers K)}) («Local».integers K) := by
  have :=
    (show («Local».integers K : Set K) = Metric.closedBall 0 1
            by
            ext
            simp
            rfl ▸
          Metric.isClosed_closedBall :).completeSpace_coe
  let := Ideal.span {(p : «Local».integers K)}
  have ball n :
    (↑(this ^ n) : Set («Local».integers K)) = Metric.closedBall 0 (‖(p : K)‖ ^ n)
  rw [Ideal.span_singleton_pow]
  exact Set.ext fun _ => by simp [Ideal.mem_span_singleton, «Local».dvd_iff_norm_le]
  exact
    (by refine isAdic_iff.mpr ⟨fun n => ?_, fun s hs => ?_⟩
        apply this ^ n |>.toAddSubgroup.isOpen_of_mem_nhds
        change (↑(this ^ n) ∈ nhds (0 : «Local».integers K))
        rw [ball, «Local».norm_p]
        exact
          Metric.closedBall_mem_nhds 0
            (pow_pos (inv_pos.mpr (by exact_mod_cast Fact.out (p := p.Prime).pos)) _)
        let ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
        let ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (p.norm_p_lt_one K)
        grind [Trans.trans (Metric.closedBall_subset_closedBall hn.le) hs] :
        IsAdic this) |>.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
end
section
open NumberField
  -- From OAI/NumberTheory/Beal/Jets/FontaineBase.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
abbrev _root_.Nat.Primes.OC (p : Nat.Primes) :=
  «Local».integers ℂ_[p]
variable {p K} [Field K] [NumberField K]
structure _root_.Nat.Primes.Prism.Lifts (P : Nat.Primes.Prism p K) where
  lift m {A B : Type} [CommRing A] [CommRing B] (hp : (p.val : B) = 0)
    (c : p.OC →+* B) (o : 𝓞 K →+* A) (f : WittVector .. →+* A) :
    ∃ φ : P.R →+* A,
      (∀ x, φ (P.of x) = o x) ∧
        ∀ x,
          P.isTeich x →
            ∃ z,
              φ x = f (WittVector.teichmuller p (c z)) ∧ ∀ σ, P.ev (0, σ) x = z ^ p.val ^ m
  hom_ext {A : Type} [CommRing A] (hp : IsNilpotent (p.val : A)) (f g : P.R →+* A) :
    (∀ x, f (P.of x) = g (P.of x)) → (∀ x, P.isTeich x → f x = g x) → f = g
structure _root_.Nat.Primes.Fontaine (p : Nat.Primes) where
  A : Type
  [ring : CommRing A]
  [domain : IsDomain A]
  θ : A →+* ℂ_[p]
  norm_le x : ‖θ x‖ ≤ 1
  unit {x} : ‖θ x‖ = 1 → IsUnit x
  T : Submonoid A
  T_zero : 0 ∈ T
  T_dvd {x y} : x ∈ T → y ∈ T → ‖θ y‖ ≤ ‖θ x‖ → x ∣ y
  bracket : ℂ_[p] → A
  bracket_mem x : bracket x ∈ T
  bracket_spec {x} : ‖x‖ ≤ 1 → θ (bracket x) = x
  ker x : θ x = 0 → p.val - bracket p.val ∣ x
  frob s : A ≃+* A
  frob_mem s {x} : x ∈ T → (frob s).symm x ∈ T
  frob_teich s {x} : x ∈ T → frob s x = x ^ p.val ^ s
  lift m {B : Type} [CommRing B] (hp : (p.val : B) = 0) (c : p.OC →+* B) :
    ∃ f : A →+* WittVector ..,
      ∀ x ∈ T, ∃ z, f x = WittVector.teichmuller p (c z) ∧ θ x = z ^ p.val ^ m
  hom_ext {B : Type} [CommRing B] (hp : IsNilpotent (p.val : B)) (f g : A →+* B) :
    (∀ x ∈ T, f x = g x) → f = g
attribute [instance] Nat.Primes.Fontaine.ring Nat.Primes.Fontaine.domain
variable (F : Nat.Primes.Fontaine p)
def _root_.Nat.Primes.Fontaine.T_zero_of {x} h (hx : F.θ x = 0) :=
  zero_dvd_iff.mp <| F.T_dvd F.T_zero h (by simp_all)
lemma _root_.Nat.Primes.Fontaine.bracket_zero : F.bracket 0 = 0 :=
  F.T_zero_of F.bracket_mem.infer1 (F.bracket_spec (by simp))
@[simps! -isSimp]
def _root_.Nat.Primes.Fontaine.atShift s :=
  F.θ.comp (F.frob s).toRingHom
variable (s x)
lemma _root_.Nat.Primes.Fontaine.norm_atShift_le : ‖F.atShift s x‖ ≤ 1 :=
  F.norm_le.infer1
variable {x}
lemma _root_.Nat.Primes.Fontaine.atShift_T :
    x ∈ F.T → F.atShift s x = F.θ x ^ p.val ^ s := by
  grind [Nat.Primes.Fontaine.atShift_apply, F.frob_teich]
lemma _root_.Nat.Primes.Fontaine.atShift_add_T n {x} :
    x ∈ F.T → F.atShift (s + n) x = F.atShift s x ^ p.val ^ n := by
  grind [F.atShift_T, pow_mul]
def _root_.Nat.Primes.Fontaine.br x :=
  (F.frob s).symm (F.bracket x)
lemma _root_.Nat.Primes.Fontaine.br_mem x : F.br s x ∈ F.T :=
  F.frob_mem.infer1 F.bracket_mem.infer1
lemma _root_.Nat.Primes.Fontaine.frob_br x : F.frob s (F.br s x) = F.bracket x :=
  F.frob.infer1 |>.apply_symm_apply _
attribute [simp] Nat.Primes.Prism.w_pow Nat.Primes.Fontaine.bracket_zero
  Nat.Primes.Fontaine.frob_br
lemma _root_.Nat.Primes.Fontaine.br_spec : ‖x‖ ≤ 1 → F.atShift s (F.br s x) = x := by
  simp_all [Nat.Primes.Fontaine.atShift_apply, F.bracket_spec]
lemma _root_.Nat.Primes.Fontaine.br_succ :
    ‖x‖ ≤ 1 → F.atShift (s + 1) (F.br s x) = x ^ p.val := by
  grind [F.atShift_add_T, F.br_mem, F.br_spec]
def _root_.Nat.Primes.Fontaine.param :=
  p.val - F.bracket p.val
lemma _root_.Nat.Primes.Fontaine.θ_param : F.θ F.param = 0 := by
  simp [Nat.Primes.Fontaine.param, F.bracket_spec Nat.norm_p_lt_one.infer3.le]
def _root_.Nat.Primes.Fontaine.ξ :=
  p.val - F.br s p.val
lemma _root_.Nat.Primes.Fontaine.frob_ξ : F.frob s (F.ξ s) = F.param := by
  simp [Nat.Primes.Fontaine.ξ, Nat.Primes.Fontaine.param]
lemma _root_.Nat.Primes.Fontaine.dvd_of_atShift {s x} : F.atShift s x = 0 → F.ξ s ∣ x :=
    fun hx => by
  simpa [Nat.Primes.Fontaine.ξ, Nat.Primes.Fontaine.br] using
  (F.ker _ hx).map_dvd (F.frob s).symm
lemma _root_.LT.lt.norm_sub_of_lt {y : ℂ_[p]} : ‖y‖ < ‖x‖ → ‖x - y‖ = ‖x‖ := by
  grind [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_neg]
lemma _root_.Nat.Primes.normP_pos (p : Nat.Primes) : 0 < ‖(p.val : ℂ_[p])‖ := norm_pos_iff.mpr
    <| mod_cast p.prop.ne_zero
lemma _root_.LT.lt.normP_pow_lt {k} :
    1 < k → ‖(p.val : ℂ_[p]) ^ k‖ < ‖(p.val : ℂ_[p])‖ := by
  exact fun hk => by simpa using p.normP_pos.pow_lt_pow_right_of_lt_one₀ Nat.norm_p_lt_one.infer3 hk
lemma _root_.Nat.Primes.Fontaine.norm_succ_ξ :
    ‖F.atShift (s + 1) (F.ξ s)‖ = ‖(p.val : ℂ_[p])‖ := by
  simp [Nat.Primes.Fontaine.ξ, F.br_succ.infer1 Nat.norm_p_lt_one.infer3.le,
    p.prop.one_lt.normP_pow_lt.norm_sub_of_lt]
lemma _root_.Nat.Primes.Fontaine.atShift_ξ_ne {s t} : t ≠ s → F.atShift t (F.ξ s) ≠ 0 := by
  simp [Nat.Primes.Fontaine.ξ]
  have := F.br_spec s (Nat.norm_p_lt_one p _).le
  have {i j} (h : i < j) (hi : F.atShift i _ = p.val)
    (hj : F.atShift j (F.br s p.val) = p.val) : False
  obtain ⟨n, rfl⟩ := h.le.exists_eq_add_of_le
  rw [F.atShift_add_T.infer2 (F.br_mem ..), hi] at hj
  grind [LT.lt.normP_pow_lt, p.prop.one_lt.one_lt_pow₀]
  grind
lemma _root_.Nat.Primes.Fontaine.ξ_ne : F.ξ s ≠ 0 := fun _ => F.atShift_ξ_ne s.succ_ne_self
    <| by grind
end
section
  /-
  For the free module construction, compare Mathlib.LinearAlgebra.FreeModule.ModN.
  -/
open NumberField
def _root_.Nat.ModO K [Field K] (n : ℕ) :=
  _ ⧸ Ideal.span {(n : 𝓞 K)}
deriving CommRing
variable {K : Type*} [Field K] {n : ℕ}
def _root_.Nat.modO n : 𝓞 K →+* Nat.ModO K n :=
  Ideal.Quotient.mk.infer1
theorem _root_.Nat.ModO.modO_surjective : Function.Surjective <| n.modO (K := K) :=
  Ideal.Quotient.mk_surjective
theorem _root_.Beal.modO_eq_zero {x} : n.modO x = 0 ↔ (n : 𝓞 K) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
theorem _root_.Nat.ModO.cast_self n : (n : Nat.ModO K n) = 0 := by
  rw [← map_natCast n.modO, Beal.modO_eq_zero]
variable {G} [AddGroup G] (f : 𝓞 K →+ G)
def _root_.Function.liftAdd (h : ∀ x : G, n • x = 0) : n.ModO K →+ G :=
  n.modO.toAddMonoidHom.liftOfSurjective Nat.ModO.modO_surjective
    <| .mk f fun x hx => by
      obtain ⟨y, rfl⟩ := Beal.modO_eq_zero.mp hx
      rw [nsmul_eq_mul.infer2.symm, AddMonoidHom.mem_ker, map_nsmul, h]
theorem _root_.Nat.ModO.liftAdd_modO h x : Function.liftAdd f h (n.modO x) = f x :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..
variable {R} [Ring R] (f : 𝓞 K →+* R)
def _root_.RingHom.modOLift : (n : R) = 0 → n.ModO K →+* R := fun h =>
  Ideal.Quotient.lift.infer1 f fun _ hx =>
    by
    obtain ⟨⟩ := Ideal.mem_span_singleton.mp hx
    simp_all
variable {ι} [Finite ι] (b : Module.Basis ι ℤ <| 𝓞 K)
def _root_.Module.Basis.modOCoords n : Nat.ModO K n →+ ι → n.ZMod :=
  Function.liftAdd
    (AddMonoidHom.pi fun i => Int.castAddHom.infer1 |>.comp (b.coord i).toAddMonoidHom) fun _ =>
    funext (by simp)
attribute [simp] Nat.Primes.Fontaine.θ_param Nat.Primes.Fontaine.frob_ξ Nat.ModO.cast_self
  Nat.ModO.liftAdd_modO
theorem _root_.Nat.ModO.coords_modO n x i : b.modOCoords n (n.modO x) i = b.equivFun x i := by
  simp [Module.Basis.modOCoords]
def _root_.Nat.modOEquiv n : Nat.ModO K n ≃+ (ι → n.ZMod) :=
  AddEquiv.ofBijective (b.modOCoords n) <| by
    constructor
    rw [injective_iff_map_eq_zero]
    intro x h
    obtain ⟨x, rfl⟩ := x.modO_surjective
    have hd i : _ ∣ b.equivFun x i
    apply ZMod.intCast_zmod_eq_zero_iff_dvd.infer2 |>.mp
    rw [← Nat.ModO.coords_modO, h]
    rfl
    choose y hy using hd
    rw [Beal.modO_eq_zero]
    use b.equivFun.symm y, b.equivFun.injective ?_
    simpa only [nsmul_eq_mul.infer2.symm, map_nsmul] using funext fun _ => by simp_all
    exact fun z => ⟨n.modO (b.equivFun.symm (ZMod.cast <| z ·)), funext fun _ => by simp
        [Nat.ModO.coords_modO]⟩
@[simp]
theorem _root_.Nat.ModO.equiv_modO n x i : Nat.modOEquiv b n (n.modO x) i = b.equivFun x i :=
  Nat.ModO.coords_modO ..
instance [NumberField K] [NeZero n] : Finite (n.ModO K) :=
  Finite.of_equiv.infer1 (n.modOEquiv (RingOfIntegers.basis K)).symm.toEquiv
theorem _root_.Nat.ModO.card K [Field K] [NumberField K] n :
    Nat.card (n.ModO K) = n ^ Module.finrank ℚ K := by
  simp [Nat.card_congr (n.modOEquiv RingOfIntegers.basis.infer1).toEquiv, Nat.card_fun,
    ← RingOfIntegers.rank, Module.finrank_eq_card_basis <| RingOfIntegers.basis.infer1]
def _root_.Module.Basis.modORep x :=
  b.equivFun.symm (ZMod.cast <| Nat.modOEquiv b n x ·)
theorem _root_.Nat.ModO.modO_rep x : n.modO (b.modORep x) = x :=
  (n.modOEquiv b).injective (funext fun i => by simp [Module.Basis.modORep])
theorem _root_.Module.Basis.rep_bound [NeZero n] (x : n.ModO K) i :
    b.equivFun (b.modORep x) i ∈ Set.Ico 0 (n : ℤ) := by
  grind [Module.Basis.modORep, b.equivFun.apply_symm_apply, ZMod.cast_eq_val]
end
section
  -- From OAI/NumberTheory/Beal/JetBounds/Frame.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/JetBounds/Strip.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  /-
  Compare Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber.
  Boilerplate for sup_apply and inf_apply.

  Copyright (c) 2020 Yury Kudryashov. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Yury Kudryashov
  -/
variable (p : Nat.Primes)
structure _root_.Nat.Primes.Budget where
  energy : ℝ
  pos : 0 < energy
  shifts : ℕ
  n : ℕ
  big : 2 ≤ n
  enough :
    ∃ d ≤ n,
      p.val ^ shifts * energy ≤ d * Real.log p.val ∧ p.val ^ (d - 1) * d.factorial ∣ n
def _root_.Nat.Primes.Period (D : Band) :=
  D.hi = p.val * D.lo
variable {p} (b : Nat.Primes.Budget p)
@[ext]
structure _root_.Nat.Primes.Budget.Strip where
  val : ℝ → ℝ
  win : val.Window 0
  low {r} : 0 < r → r * val r ≤ b.energy
  off {r} : r ≤ 0 → val r = 0
variable {b}
instance : CoeFun b.Strip (ℝ → ℝ) :=
  .mk Nat.Primes.Budget.Strip.val
variable (g : b.Strip) (D : Band)
def _root_.Nat.Primes.Budget.Strip.area :=
  ∫ r, g r ∂Profile.logHaar
def _root_.Nat.Primes.Budget.Strip.Flat t :=
  0 ≤ t ∧ ∀ r, 0 < r → g r = D.up 0 t r
def _root_.Nat.Primes.Budget.Strip.Low E :=
  ∀ r, 0 < r → r * g r ≤ E
def _root_.Angle.Gate (a : Angle) (g₁ g₂ g : b.Strip) :=
  ∀ {r₁ r₂ r},
    0 < r →
      r₁ + r₂ = r →
        r₁ ∈ Set.Icc (((1 - a.η) / 2) * r) ((1 + a.η) / 2 * r) →
          r₂ ∈ Set.Icc (((1 - a.η) / 2) * r) ((1 + a.η) / 2 * r) →
            r * g r ≤ r₁ * g₁ r₁ + r₂ * g₂ r₂
def _root_.Nat.Primes.Budget.Strip.Chord t (f g h : b.Strip) :=
  t ∈ Set.Icc 0 1 ∧ ∀ r, 0 < r → h r = (1 - t) * f r + t * g r
variable {ι : Type} (u : Ultrafilter ι) (R : Type) (X : TyOn ι)
structure _root_.Ultrafilter.Coeff [CommRing R] [CommRing.Each X] where
  rep : R → ∀ i, X i
  one : ∀ᶠ i in u, rep 1 i = 1
  add a b : ∀ᶠ i in u, rep (a + b) i = rep a i + rep b i
  mul a b : ∀ᶠ i in u, rep (a * b) i = rep a i * rep b i
variable {u R X}
@[simps! -isSimp]
def _root_.Ultrafilter.Coeff.act [CommRing R] [CommRing.Each X] (C : u.Coeff R X)
    (a : R) i : X i →+ X i :=
  .mulLeft <| C.rep a i
def _root_.Jets.Curved {b : Nat.Primes.Budget p} {L : u.Series} {I X} [FiniteGroups X]
    (P : b.Strip → L.BProbe I X) :=
  ∀ {t f g h},
    f.Chord t g h →
      ∀ {Y} [Finite.Each Y] [Nonempty.Each Y] x,
        Ultrafilter.Series.Read.Interp t (P f |>.raw.read x : L.Read (I.atom <| Y ·))
            ((P g).raw.read x) <|
          P h |>.raw.read x
variable {K} [Field K] [NumberField K]
structure _root_.Ultrafilter.Series.Frame (L : u.Series) (P : p.Prism K)
    (b : Nat.Primes.Budget p) where
  X : ι → Type
  [ring : CommRing.Each X]
  [finite : Finite.Each X]
  literal i : Nat.ModO K (p.val ^ b.n) →+* X i
  C : u.Coeff P.R X
  compatible a : ∀ᶠ i in u, C.rep (P.of a) i = literal i (Nat.modO _ a)
  F I : b.Strip → L.BProbe I X
  cap_F I g : (F I g).cap = b.n * (Module.finrank ℚ K * g.area)
  ceil_F I g {t} : (∀ r, 0 < r → g r ≤ t) → (F I g).Ceil t
  sup_F I {f g h} : (∀ r, 0 < r → h r = Max.max (f r) (g r)) → F I h = F I f ⊔ F I g
  cool_F I {f g t} : 0 ≤ t → (∀ r, 0 < r → g r = Max.max 0 (f r - t)) → (F I f).cool t = F I g
  interp_F I : Jets.Curved <| F I
  saturate I g {D t} :
    p.Period D → g.Flat D t → (F I g).pull (literal · |>.toAddMonoidHom) = t.bProbeTap
  stable I g (x : ∀ i, X i) : (F I g).pull (.mulLeft <| x ·) ≤ F I g
  teich I {c} s {f g} :
    P.isTeich c →
      c ≠ 0 →
        (∀ r, 0 < r → g r = Max.max 0 (f r - P.w s c / r)) →
          (F I f).pull (C.act c) = F I g
  gate a {f g h} {W : L.World} {x y} :
    Angle.Gate a f g h →
      W.Has (F a.left f).raw x →
        W.Has (F a.right g).raw y → W.Has (F a.mid h |>.raw.focus a.all 0) (x * y)
  ghost s I g : L.BProbe I X
  ghost_le {s : p.jetsSlot K} (hs : s.1 ≤ b.shifts) I g : ghost s I g ≤ F I g
  ghost_killed {s} (hs : s.1 ≤ b.shifts) I g : (ghost s I g).pull (C.act (P.eta s)) = ⊥
  sup_ghost {s} (hs : s.1 ≤ b.shifts) I {f g h} :
    (∀ r, 0 < r → h r = Max.max (f r) (g r)) → ghost s I h = ghost s I f ⊔ ghost s I g
  interp_ghost {s} (hs : s.1 ≤ b.shifts) I : Jets.Curved <| ghost s I
  cap_ghost_le {s} (hs : s.1 ≤ b.shifts) I g : (ghost s I g).cap ≤ g.area
  le_cap_ghost {s} (hs : s.1 ≤ b.shifts) I g {D t} :
    p.Period D → g.Flat D t → g.area ≤ (ghost s I g).cap
attribute [instance] Ultrafilter.Series.Frame.ring Ultrafilter.Series.Frame.finite
theorem _root_.Nat.Primes.Period.len {D} : p.Period D → D.len = Real.log p.val := fun h => by rw
    [Band.len, h, D.pos.ne'.mul_div_cancel_right₀]
theorem _root_.Function.ext_pos {f g : b.Strip} (h : ∀ r, 0 < r → f r = g r) : f = g :=
    Nat.Primes.Budget.Strip.ext <| by grind [f.off, g.off]
theorem _root_.Nat.Primes.Budget.Strip.nonneg r : 0 ≤ g r := by grind [g.win.le, g.off]
def _root_.Nat.Primes.Budget.Strip.measurable :=
  g.win.measurable
def _root_.Nat.Primes.Budget.Strip.On :=
  ∀ ⦃r⦄, r ∉ D → g r = 0
variable {D}
theorem _root_.Nat.Primes.Budget.Strip.on_of_pos {g : b.Strip}
    (h : ∀ r, 0 < r → r ∉ D → g r = 0) : g.On D := fun _ hr =>
  lt_or_ge .. |>.elim (by solve_by_elim) g.off
theorem _root_.Nat.Primes.Budget.Strip.exists_on : ∃ D, g.On D := by
  let ⟨l, u, ⟨hl, hlu, hu⟩⟩ := g.win.band.compactRange
  use .mk l _ hl (hlu.trans lt_add_one.infer1), Nat.Primes.Budget.Strip.on_of_pos fun r hr hd => ?_
  by_contra h
  have := hu <| .intro hr h
  exact hd ⟨this.1, this.2.trans_lt lt_add_one.infer1⟩
def _root_.Nat.Primes.Budget.Strip.Ceil t :=
  ∀ r, 0 < r → g r ≤ t
variable {t} {g : b.Strip}
def _root_.Nat.Primes.Budget.Strip.Ceil.nonneg (h : g.Ceil t) :=
  Trans.trans (g.nonneg 1) (h.infer1 one_pos)
theorem _root_.Nat.Primes.Budget.Strip.Low.mono {E E'} : g.Low E → E ≤ E' → g.Low E' :=
  fun h hle r hr => Trans.trans (by solve_by_elim) hle
theorem _root_.Nat.Primes.Budget.Strip.On.low : g.On D → g.Ceil t → g.Low (D.hi * t) :=
    fun h hc r hr => by
  by_cases hd : r ∈ D
  exact hd.2.le.mul_le_mul (by solve_by_elim) g.nonneg.infer1 D.hi_pos.le
  simpa [h hd] using D.hi_pos.le.mul_nonneg hc.nonneg
variable (h : g.Flat D t)
def _root_.Nat.Primes.Budget.Strip.Flat.onBand :=
  Nat.Primes.Budget.Strip.on_of_pos fun r hr hd =>
    Trans.trans (h.2 r hr) (D.up_of_notMem.infer2 hd)
variable {r}
theorem _root_.Nat.Primes.Budget.Strip.Flat.of_mem {g : b.Strip} (h : g.Flat D t) :
    r ∈ D → g r = t := by
  exact fun hr => by rw [h.2 r <| D.mem_pos hr, D.up_of_mem.infer2 hr, h.1.max_eq_right]
include h in
theorem _root_.Nat.Primes.Budget.Strip.Flat.ceil : g.Ceil t := fun r hr => by
  by_cases hd : r ∈ D
  exact h.of_mem hd |>.le
  exact h.onBand hd |>.le.trans h.1
instance : PartialOrder b.Strip :=
  PartialOrder.lift Nat.Primes.Budget.Strip.val fun _ _ => Nat.Primes.Budget.Strip.ext
variable {f g : b.Strip}
theorem _root_.Nat.Primes.Budget.Strip.le_of_pos (h : ∀ r, 0 < r → f r ≤ g r) : f ≤ g :=
    fun _ => by grind [f.off, g.off]
theorem _root_.Nat.Primes.Budget.Strip.On.of_le : g.On D → f ≤ g → f.On D := fun h hle r hr =>
  (Trans.trans (hle r) (h hr)).antisymm f.nonneg.infer1
instance : OrderBot b.Strip
    where
  bot := ⟨_, ⟨Real.radialConst.infer1, by simp⟩, by simpa using b.pos.le, by simp⟩
  bot_le g := g.nonneg
theorem _root_.Nat.Primes.Budget.Strip.bot_apply r : (⊥ : b.Strip) r = 0 :=
  rfl
instance : Max b.Strip where
  max f
    g :=
    .mk _ (f.win.sup g.win)
      (@fun r hr => by
        exact mul_max_of_nonneg _ _ hr.le ▸ max_le (f.low hr) <| g.low hr)
      fun hr => by simp_all [f.off, g.off]
instance : Min b.Strip where
  min f
    g :=
    .mk _ (f.win.inf g.win)
      (fun hr => Trans.trans (mul_le_mul_of_nonneg_left (by simp) hr.le) (f.low hr)) fun hr => by
      simp_all [f.off, g.off]
instance : Lattice b.Strip :=
  (Function.Injective.lattice Nat.Primes.Budget.Strip.val fun _ _ => Nat.Primes.Budget.Strip.ext)
      .rfl .rfl
    (fun _ _ => rfl) fun _ _ => rfl
section
variable (f g)
theorem _root_.Nat.Primes.Budget.Strip.sup_apply r : (f ⊔ g) r = Max.max (f r) (g r) :=
  rfl
theorem _root_.Nat.Primes.Budget.Strip.inf_apply r : (f ⊓ g) r = Min.min (f r) (g r) :=
  rfl
end
attribute [simp] Nat.ModO.modO_rep Nat.Primes.Budget.Strip.bot_apply
  Nat.Primes.Budget.Strip.sup_apply Nat.Primes.Budget.Strip.inf_apply
theorem _root_.Nat.Primes.Budget.Strip.disjoint_iff : Disjoint f g ↔ ∀ r, f r = 0 ∨ g r = 0 := by
  rw [disjoint_iff_inf_le]
  exact forall_congr' fun r => by simp [f.nonneg.infer1.ge_iff_eq', g.nonneg.infer1.ge_iff_eq']
theorem _root_.Nat.Primes.Budget.Strip.On.disjoint {D'} {f g : b.Strip} :
    f.On D → g.On D' → Disjoint (D : Set ℝ) D' → Disjoint f g :=
        fun h h' hd => Nat.Primes.Budget.Strip.disjoint_iff.mpr fun _ => by
      exact
      Classical.or_iff_not_imp_left.mpr fun hr =>
        h' (Set.disjoint_left.mp hd (Classical.not_not.mp (h.mt hr)))
section
variable (b : p.Budget)
def _root_.Nat.Primes.Budget.stripClip φ (hφ : Function.Window 0 φ) : b.Strip
    where
  val r := if 0 < r then Min.min _ <| b.energy / r else 0
  win :=
    hφ.of_le
      (Measurable.ite measurableSet_Ioi (hφ.measurable.min (measurable_const.div measurable_id'))
        measurable_const)
      fun r hr => by exact ite_eq_left hr ▸ le_min (hφ.le hr) (div_nonneg b.pos.le hr.le)
      (by simp_all)
  low hr := by simp [hr, ← hr.le_div_iff₀']
  off hr := hr.not_gt.ite_eq_right
def _root_.Nat.Primes.Budget.stripRect (D : Band) t :=
  b.stripClip (D.up 0 t) (D.window_up ..)
end
theorem _root_.LE.le.le_rect (ht : 0 ≤ t) : g ≤ b.stripRect D t ↔ g.On D ∧ g.Ceil t := by
  constructor
  intro h
  have le r (hr : 0 < r) :=
    Trans.trans (h r)
      (by
        simp [Nat.Primes.Budget.stripRect, Nat.Primes.Budget.stripClip, hr]
        exact min_le_left.infer2)
  constructor
  refine
    Nat.Primes.Budget.Strip.on_of_pos fun r hr hd =>
      (Trans.trans (le r hr) (D.up_of_notMem _ _ hd)).antisymm (g.nonneg r)
  refine fun r hr => le r hr |>.trans ?_
  by_cases hd : r ∈ D
  rw [D.up_of_mem.infer2 hd, ht.max_eq_right]
  rwa [D.up_of_notMem.infer2 hd]
  refine fun ⟨ho, hc⟩ => Nat.Primes.Budget.Strip.le_of_pos fun r hr => ?_
  simp only [Nat.Primes.Budget.stripRect, Nat.Primes.Budget.stripClip, hr]
  apply le_min.infer1 (hr.le_div_iff₀'.mpr (g.low hr))
  by_cases hd : r ∈ D
  simpa [D.up_of_mem _ _ hd] using Or.inr (hc r hr)
  rw [D.up_of_notMem _ _ hd, ho hd]
theorem _root_.LE.le.rect_flat (ht : 0 ≤ t) (he : D.hi * t ≤ b.energy) :
    (b.stripRect D t).Flat D t := by
  use ht, fun r hr => ?_
  simp only [Nat.Primes.Budget.stripRect, Nat.Primes.Budget.stripClip, hr]
  apply min_eq_left <| hr.le_div_iff₀'.mpr ?_
  by_cases hd : r ∈ D
  simpa [D.up_of_mem.infer2 hd, ht.max_eq_right] using Trans.trans
      (hd.2.le.mul_le_mul_of_nonneg_right ht) he
  simp_all [D.up_of_notMem, b.pos.le]
variable (g)
def _root_.Nat.Primes.Budget.Strip.lower φ :
    Measurable φ → (∀ r, 0 < r → 0 ≤ φ r ∧ φ r ≤ g r) → (∀ r ≤ 0, φ r = 0) → b.Strip :=
  fun hm h ho =>
  .mk φ (g.win.of_le hm (by simp_all) (by simp_all))
    (fun {r} hr => Trans.trans (mul_le_mul_of_nonneg_left (h r hr) hr.le) (g.low hr)) <| ho _
def _root_.Nat.Primes.Budget.Strip.cool t := by
  apply
    g.lower (Max.max 0 <| g · - Max.max t 0)
      (measurable_const.max (g.measurable.sub measurable_const)) fun r _ =>
      .intro le_max_left.infer2 <| max_le g.nonneg.infer1 <| (by simp)
  exact fun _ hr => by simp_all [g.off]
theorem _root_.Nat.Primes.Budget.Strip.cool_apply (ht : 0 ≤ t) r :
    g.cool t r = Max.max 0 (g r - t) := by
  grind [Nat.Primes.Budget.Strip.cool, Nat.Primes.Budget.Strip.lower]
def _root_.Nat.Primes.Budget.Strip.tilt t := by
  apply
    g.lower (fun r => Max.max 0 <| _ - Max.max (t / r) 0)
      (measurable_const.max
        (g.measurable.sub ((measurable_const.div measurable_id').max measurable_const)))
      fun r _ => ⟨le_max_left .., max_le (g.nonneg r) <| (by simp)⟩
  simp_all [g.off]
theorem _root_.Nat.Primes.Budget.Strip.tilt_apply :
    0 ≤ t → 0 < r → g.tilt t r = Max.max 0 (g r - t / r) := by
  exact fun ht hr => by simp [Nat.Primes.Budget.Strip.tilt, Nat.Primes.Budget.Strip.lower,
      ht.div_nonneg hr.le]
theorem _root_.Nat.Primes.Budget.Strip.tilt_le t : g.tilt t ≤ g := fun r =>
  max_le g.nonneg.infer1 (by simp)
theorem _root_.Nat.Primes.Budget.Strip.tilt_zero : g.tilt 0 = g := Function.ext_pos <| by grind
    [g.tilt_apply, g.nonneg]
variable {g}
theorem _root_.Nat.Primes.Budget.Strip.Low.tilt_eq_bot : g.Low t → g.tilt t = ⊥ :=
    fun h => Function.ext_pos fun r hr => by
  erw [g.tilt_apply (Trans.trans (zero_le_one.mul_nonneg g.nonneg.infer1) (h 1 one_pos)) hr,
    max_eq_left_iff, sub_nonpos, hr.le_div_iff₀']
  exact h r hr
section
variable (g) (D : Band)
def _root_.Nat.Primes.Budget.Strip.cut := by
  apply
    g.lower.infer1 (g.measurable.indicator D.measurableSet) _ fun r hr =>
      Set.indicator_of_notMem (hr.not_gt <| D.mem_pos ·) _
  intro r _
  by_cases hd : r ∈ D
  rw [hd.indicator_of_mem]
  use g.nonneg.infer1
  simp [hd.indicator_of_notMem, g.nonneg]
theorem _root_.Nat.Primes.Budget.Strip.cut_on : g.cut D |>.On D := fun _ hd =>
  hd.indicator_of_notMem.infer1
def _root_.Nat.Primes.Budget.Strip.Simple :=
  ∃ D, p.Period D ∧ g.On D
variable (p)
def _root_.Nat.Primes.period (l : ℝ) : 0 < l → Band := fun hl =>
  .mk l (p.val * l) hl <| lt_mul_of_one_lt_left hl Nat.prime_one_lt.infer1
end
theorem _root_.Nat.Primes.Budget.Strip.On.simple : g.On D → D.hi ≤ p.val * D.lo → g.Simple :=
  fun h hD =>
  ⟨p.period D.lo D.pos, rfl, fun _ hr => h fun hd => hr ⟨hd.1, hd.2.trans_le hD⟩⟩
theorem _root_.Nat.Primes.Budget.Strip.integral (g : b.Strip) : Profile.logHaar.Integrable g := by
  simpa using g.win.logIntegrable
theorem _root_.Nat.Primes.Budget.Strip.Flat.area : g.Flat D t → g.area = D.len * t := fun h => by
  have := D.integral_up 0 t
  simp [h.1.max_eq_right] at this
  exact Trans.trans (MeasureTheory.integral_congr_ae (Profile.logHaar_ae_pos.mono h.2)) this
theorem _root_.Disjoint.area_sup : Disjoint f g → (f ⊔ g).area = f.area + g.area := fun _ => by
  simp [Nat.Primes.Budget.Strip.area, ← f.integral.integral_add g.integral]
  have := g.nonneg
  have := f.nonneg
  grind [Nat.Primes.Budget.Strip.disjoint_iff]
end
section
open NumberField BigOperators
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (K) [Field K]
structure _root_.Calibration.Rebate [CharZero K] (A : Type) where
  slot : Slot K
  active : Finset A
  f : A → ℝ
  (F C D : Matrix A A <| 𝓞 K)
variable {K} [NumberField K] {q A J} [Fintype A] [DecidableEq A] [Fintype J]
structure _root_.Calibration.Rebate.Valid (r : Calibration.Rebate K A)
    (B : Matrix A A <| 𝓞 K) (h : FnR A) where
  factor : r.F * B = r.C
  inv : r.D * r.C = 1
  active_C : ∀ a ∈ r.active, ∀ b, r.C a b ≠ 0 → b ∈ r.active
  active_D : ∀ a ∈ r.active, ∀ b, r.D a b ≠ 0 → b ∈ r.active
  tri : ∀ a ∈ r.active, ∀ b, r.F a b ≠ 0 → r.f a ≤ h b
variable (K)
structure _root_.Nat.SweepData q (A J : Type) where
  P : Nat.Packet K q A
  B : Matrix A A <| 𝓞 K
  h : A → ℝ
  top : ℝ
  slots : A → Multiset (Slot K)
  reb : J → Calibration.Rebate K A
  len : (K →+* ℂ) → A → ℝ
  lo : (K →+* ℂ) → Matrix A A ℂ
  rank : A → ℕ
  base : ℝ
section
variable {K} (s : Nat.SweepData K q A J)
def _root_.Nat.SweepData.test :=
  s.P.markers s.slots s.top + s.P.taps s.B s.h
def _root_.Nat.SweepData.pred :=
  𝔼 a,
    (s.h a * ∑ σ, s.len σ a +
      ∑ j,
        if a ∈ (s.reb j).active then 2 * (s.reb j).slot.band.len * (s.top - (s.reb j).f a) else 0)
structure _root_.Nat.SweepData.Valid (g : OAI.NumberTheory.Beal.Rate) where
  q_pos : 0 < q
  angle : s.P.angle.η = g.r (-1000000000)
  tame : ∀ a, s.P.stage.Tame (s.P.leaf a) <| g.r 10
  width : ∀ a, (s.P.leaf a).width ∈ Set.Icc (g.r 490000) (g.r 510000)
  base : s.base ∈ Set.Icc 0 (g.r 12000)
  depth : ∀ a, s.h a ≤ g.r 12000
  top : s.top = g.r 200000
  slots : ∀ a, s.slots a = ∑ j, if a ∈ (s.reb j).active then {(s.reb j).slot} else 0
  rebate : ∀ j, (s.reb j).Valid s.B s.h
  freq_lo : ∀ j, Real.exp (-g.r 70000) ≤ (s.reb j).slot.band.lo
  freq_hi : ∀ j, (s.reb j).slot.band.hi ≤ Real.exp (g.r 70000)
  apart :
    ∀ j k,
        j ≠ k →
          (s.reb j).slot.band = (s.reb k).slot.band ∧ (s.reb j).slot.σ ≠ (s.reb k).slot.σ ∨
            (s.reb j).slot.band.hi ≤ (s.reb k).slot.band.lo ∨
              (s.reb k).slot.band.hi ≤ (s.reb j).slot.band.lo
  count : Fintype.card J ≤ g.n 12000
  diag : ∀ σ a, s.lo σ a a = 1
  tri : ∀ σ a b, s.lo σ a b ≠ 0 → a = b ∨ s.rank b < s.rank a ∧ s.h a ≤ s.h b
  norm_sq :
    ∀ σ a,
        ∑ b, ‖(s.lo σ * s.B.map (σ ·)) a b‖ ^ 2 * Real.exp (2 * (2 * (s.P.leaf b).width)) ≤
          Real.exp (2 * s.len σ a)
  total : ∀ σ, ∑ a, s.len σ a = ∑ a, 2 * (s.P.leaf a).width
  len : ∀ σ a, s.len σ a ∈ Set.Icc 0 (g.r 600000)
  mean : 𝔼 a, s.h a ≤ s.base + g.r 6000
  «tail» : 𝔼 a, Max.max (s.base - s.h a) 0 ≤ g.r (-9000000)
end
def _root_.OAI.NumberTheory.Beal.Rate.SweepUpper g
    (cost : ∀ {X} [Finite X] [Nonempty X] {e : Cone.Env X}, e.Test K → ℝ) :=
  ∀ {q A J} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J]
    (s : Nat.SweepData K q A J),
    s.Valid g → cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤ s.pred + g.r 7500
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K} [Field K] [NumberField K] {q A J} (s : Nat.SweepData K q A J)
def _root_.Nat.SweepData.labels [DecidableEq A] [Fintype J] a :=
  Finset.univ.filter fun j => a ∈ (s.reb j).active
variable (a)
def _root_.Nat.SweepData.depth :=
  Max.max s.base <| s.h a
def _root_.Nat.SweepData.level j :=
  Max.max s.base <| s.reb j |>.f a
def _root_.Nat.SweepData.vol :=
  ∑ σ, s.len σ a
def _root_.Nat.SweepData.band j :=
  s.reb j |>.slot.band
variable [Fintype A]
def _root_.Nat.SweepData.leafCost :=
  2 * s.base * s.P.angle.ω * ∑ a, Real.log (Fintype.card (s.P.leaf a).α)
def _root_.Nat.SweepData.entropy c e :=
  q * (s.P.angle.ω * ∑ a, (s.depth a - s.base) * (s.vol a + c)) + q * Fintype.card A * e
variable [DecidableEq A] [Fintype J]
def _root_.Nat.SweepData.markerCost :=
  2 * q * s.P.angle.ω * ∑ a, ∑ j ∈ s.labels a, (s.P.angle.leaf (s.band j)).len * (s.top - s.base)
def _root_.Nat.SweepData.reward H :=
  q * s.P.angle.ω * ∑ a, ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.base)
def _root_.Nat.SweepData.padding H :=
  q * s.P.angle.ω * ∑ a, ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.level a j)
variable {g} {s : q.SweepData K A J} (hs : s.Valid g)
def _root_.Nat.SweepData.Valid.base_nonneg :=
  hs.base.1
def _root_.Nat.SweepData.Valid.depth_le a :=
  hs.base.2.max_le (hs.depth a)
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {ι} {u : Ultrafilter ι} {L : u.Series}
section
open NumberField
variable {K} [Field K]
structure _root_.Ultrafilter.Series.World.HasTapMod (W : L.World) (c : Beal.Cut) d (m : ℕ)
    x where
  typed : W.Typed c.I x
  floor : W.At 0 x
  send {G : TyOn ι} [Finite.Each G] [AddCommGroup.Each G] (φ : ∀ i, 𝓞 K →+ G i) :
    (∀ i z, (φ i <| m • z) = 0) →
      W.Has ((Plane.probeMask (I := c.I) c.J) (Real.coneUp d)) fun i w => φ i (x i w)
def _root_.Ultrafilter.sectorTapSeq (u : Ultrafilter ι) i := by
  exact
    if h : ¬_ then (u.not_countableInterFilter_iff_exists_tendsto_atTop h).choose i + 1 else 1
instance (i) : NeZero (u.sectorTapSeq i) := by
  constructor
  unfold Ultrafilter.sectorTapSeq
  grind
variable [NumberField K] {X} [FiniteNE X] {A : Cone.Env X}
def _root_.Beal.Cut.tapMod : Beal.Cut → ℝ → ℕ → (X → 𝓞 K) → L.Read fun _ => A :=
  fun c d m x =>
  if h : m = 0 then
    Plane.probeMask (I := c.I) c.J d.coneUp |>.read fun i y =>
      Nat.modO (u.sectorTapSeq i) <| x y
  else
    letI : NeZero m := by solve_by_elim
    Plane.probeMask (I := c.I) c.J d.coneUp |>.read fun _ y => m.modO <| x y
theorem _root_.Beal.Cut.tapMod_ne_zero c d m [NeZero m] (x : X → 𝓞 K) :
    (Beal.Cut.tapMod c d m x : Ultrafilter.Series.Read L fun _ => A) =
      (Plane.probeMask (I := c.I) c.J (Real.coneUp d)).read fun _ y => Nat.modO m <| x y :=
  by simp_all [Beal.Cut.tapMod, NeZero.ne]
theorem _root_.Ultrafilter.Series.Read.tapMod_exact c d (x : X → 𝓞 K) :
    (Beal.Cut.tapMod c d 0 x : Ultrafilter.Series.Read L fun _ => A) =
      (Plane.probeMask (I := c.I) c.J <| Real.coneUp d).read fun i y =>
        Nat.modO (Ultrafilter.sectorTapSeq u i) <| x y :=
  rfl
end
open NumberField
variable {W : L.World} {K} [Field K] {c d e} {m n : ℕ} {x y : W.Val (𝓞 K)}
theorem _root_.Ultrafilter.Series.World.hasTapMod_const (W : L.World) c d m (x : ι → 𝓞 K) :
    W.HasTapMod c d m fun i _ => x i :=
  .mk Ultrafilter.Series.World.typed_const.infer3 (Ultrafilter.Series.World.at_const ..) fun _ _ =>
    Ultrafilter.Series.World.has_const.infer3
theorem _root_.Ultrafilter.Series.World.hasTapMod_zero :
    W.HasTapMod c d m (0 : W.Val fun _ => 𝓞 K) :=
  Ultrafilter.Series.World.hasTapMod_const ..
theorem _root_.Ultrafilter.Series.World.HasTapMod.congr (hx : W.HasTapMod c d m x) (h :
    (∀ᶠ i in u, x i = y i)) : W.HasTapMod c d m y :=
    ⟨hx.typed.congr h, hx.floor.congr h, fun φ hφ => (hx.send φ hφ).congr (h.mono (by grind))⟩
theorem _root_.Ultrafilter.Series.World.HasTapMod.mono :
    W.HasTapMod c d m x → e ≤ d → W.HasTapMod c e m x := fun hx h =>
  .mk hx.typed hx.floor fun φ hφ =>
    (hx.send.infer1 hφ).mono (c.le.focus_mono (Cone.Sector.Probe.tap_mono (by simp_all)))
theorem _root_.Ultrafilter.Series.World.HasTapMod.dvd :
    W.HasTapMod c d m x → n ∣ m → W.HasTapMod c d n x := fun hx h =>
  .mk hx.typed hx.floor fun φ hφ =>
    hx.send.infer1 <| by
      obtain ⟨⟩ := h
      simp_all [SemigroupAction.mul_smul]
theorem _root_.Ultrafilter.Series.World.HasTapMod.send_exact {G} [Finite.Each G]
    [AddCommGroup.Each G] (hx : W.HasTapMod c d 0 x) (φ : ∀ i, _ →+ G i) :
    W.Has (Plane.probeMask (I := c.I) c.J d.coneUp) fun i w => φ i <| x i w := by
  apply hx.send
  simp
theorem _root_.Ultrafilter.Series.World.HasTapMod.add (hx : W.HasTapMod c d m <| x)
    (hy : W.HasTapMod c d m <| y) : W.HasTapMod c d m <| x + y
    where
  typed := hx.typed.add hy.typed
  floor := hx.floor.add hy.floor
  send φ
    hφ := by
    simp
    exact (hx.send.infer1 hφ).add (hy.send φ hφ)
theorem _root_.Ultrafilter.Series.World.HasTapMod.map {K'} [Field K']
    (hx : W.HasTapMod c d m <| x) (f : ι → _ →+ 𝓞 K') :
    W.HasTapMod c d m <| fun i w => f i (x i w) :=
  .mk hx.typed.map.infer1 hx.floor.map.infer1 fun φ hφ =>
    hx.send (fun i => φ.infer1.comp.infer1) <| fun i z => by rw
        [AddMonoidHom.comp_apply, map_nsmul, hφ]
section
variable (hx : W.HasTapMod c d m x)
def _root_.Ultrafilter.Series.World.HasTapMod.sub (hy : W.HasTapMod c d m <| y) :=
  sub_eq_add_neg x y ▸ hx.add <| hy.map fun _ => -AddMonoidHom.id.infer1
def _root_.Ultrafilter.Series.World.HasTapMod.mul_left a :=
  hx.map fun _ => AddMonoidHom.mulLeft a
end
theorem _root_.Ultrafilter.Series.World.hasTapMod_pointwise_sum {κ}
    {x : κ → W.Val fun _ => 𝓞 K} {s} (h : ∀ j ∈ s, W.HasTapMod c d m <| x j) :
    W.HasTapMod c d m <| fun i w => ∑ j ∈ s, x j i w := by
  induction s using Finset.induction
  exact Ultrafilter.Series.World.hasTapMod_const ..
  rename_i j s hj hs
  simp [hj.sum_insert]
  exact (h j (by simp)).add (by simp_all)
theorem _root_.LE.le.has_mask_of_ker_le {X G H} [AddGroup.Each X] [FiniteGroups G]
    [FiniteGroups H] {I J} (hle : J ≤ I) {b} {x : W.Val X} (p : ∀ i, _ →+ G i)
    (q : ∀ i, _ →+ H i) (h : ∀ i z, p i z = 0 → q i z = 0)
    (hp : W.Has (Plane.probeMask (I := I) J b) fun i w => p i <| x i w) :
    W.Has (Plane.probeMask (I := I) J b) fun i w => q i <| x i w := by
  let f i :=
    p.infer1.rangeRestrict.liftOfSurjective p.infer1.rangeRestrict_surjective
      <| .mk _ fun z hz => h i z <| congrArg Subtype.val hz
  refine
    ((hle.has_mask_of_injective (p · |>.range.subtype) (by simp) hp).mask_map hle f).congr
      (.of_forall fun i => funext fun _ => AddMonoidHom.liftOfRightInverse_comp_apply ..)
theorem _root_.Ultrafilter.Series.World.HasTapMod.of_mul [NumberField K] {a : 𝓞 K}
    (hx : W.HasTapMod c d 0 fun i w => a * x i w) (ha : a ≠ 0) : W.HasTapMod c d 0 x
    where
  typed := hx.typed.of_factors (by simp_all)
  floor := hx.floor.of_factors (by simp_all)
  send {G} _ _ φ
    _ := by
    let p i := Ideal.span {a * Nat.card (G i)}
    have (i) : Finite <| _ ⧸ p i
    apply Ideal.finiteQuotientOfFreeOfNeBot
    simp [p, ha, Nat.card_pos.ne']
    let q i := (Ideal.Quotient.mk (p i)).toAddMonoidHom
    apply
      c.le.has_mask_of_ker_le (fun i => (q i).comp (AddMonoidHom.mulLeft a)) φ _ (hx.send_exact q)
    intro i z hz
    obtain ⟨t, rfl⟩ :=
      mul_dvd_mul_iff_left ha (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz))
    simp [← nsmul_eq_mul]
section
variable [NumberField K] [NeZero m]
theorem _root_.Ultrafilter.Series.World.HasTapMod.send_mod (hx : W.HasTapMod c d m x) : W.Has
    (Plane.probeMask (I := c.I) c.J d.coneUp) fun i w => m.modO (x i w) :=
    (hx.send fun _ => m.modO.toAddMonoidHom) (by simp)
theorem _root_.Ultrafilter.Series.World.hasTapMod_iff_mod (ht : W.Typed c.I x) (hf : W.At 0 x) :
    (W.HasTapMod c d m x ↔
          W.Has (Plane.probeMask (I := c.I) c.J d.coneUp) fun i w => m.modO (x i w)) := by
  use Ultrafilter.Series.World.HasTapMod.send_mod, fun h =>
    .mk ht hf fun φ hφ => c.le.has_mask_of_ker_le (fun _ => m.modO.toAddMonoidHom) φ ?_ h
  intro i z hz
  obtain ⟨⟩ := Beal.modO_eq_zero.mp hz
  simp_all
end
theorem _root_.Ultrafilter.Series.World.At.hasTapMod_of_at (ht : W.Typed c.I x)
    (hf : W.At 0 x) {a} (ha : W.At a x) (hd : ∀ r ∈ c.J, d ≤ r.temp a) : W.HasTapMod c d m x
    where
  typed := ht
  floor := hf
  send φ
    _ := by
    have := ht.map (φ ·)
    apply
      Ultrafilter.Series.World.has_sup.mpr
          ⟨Ultrafilter.Series.World.has_tap.mpr <| .intro this hf.map.infer1,
            Ultrafilter.Series.World.has_tap.mpr <| .intro this ha.map.infer1⟩ |>.mono
    simpa [Plane.probeMask, c.le.focus_le_iff le_sup_left, Cone.Sector.Probe.res_sup.infer2 c.le,
      c.le.res_tap a] using le_sup_of_le_right (Cone.Sector.Probe.tap_mono (by simp_all))
theorem _root_.LE.le.hasTapMod_of_nonpos :
    W.Typed c.I x → W.At 0 x → d ≤ 0 → W.HasTapMod c d m x :=
        fun ht hf hd => hf.hasTapMod_of_at ht hf (by simp_all)
variable {G}
section
variable [Finite.Each G]
theorem _root_.LE.le.at_of_mask [AddCommGroup.Each G] {x : W.Val G} {I J b} :
    J ≤ I → W.Typed J x → W.Has (Plane.probeMask (I := I) J b) x → W.At b x := fun h ht hx => by
      have := h.has_res.mpr (by solve_by_elim)
      erw [h.res_focus] at this
      grind [Ultrafilter.Series.World.has_tap.mp]
theorem _root_.Ultrafilter.Series.World.Has.change_focus [AddCommGroup.Each G] {x I J a b}
    {P : Cone.Sector.Probe L J G} :
    W.Has (P.focus I a) x → J ≤ I → W.At b x → W.Has (P.focus I b) x := by
  intro hx h hb
  apply
    (Ultrafilter.Series.World.has_sup.mpr
        ⟨hx, Ultrafilter.Series.World.has_tap.mpr <| .intro hx.typed hb⟩).mono
  simp_all [h.focus_le_iff, Cone.Sector.Probe.res_sup, h.res_focus]
end
variable [NumberField K] {X} [FiniteNE X] {A z} {f : X → 𝓞 K}
theorem _root_.Cone.Env.Typed.sees_tapMod_ne_zero [NeZero m] (hf : A.Typed c.I f) :
    W.Sees (Beal.Cut.tapMod (A := A) c d m f) z ↔
      W.Assigns A z ∧ W.HasTapMod c d m fun i w => f <| z i w := by
  rw [Beal.Cut.tapMod_ne_zero,
    Filter.Eventually.worldSees_read <| by exact .of_forall fun _ => hf.post.infer1]
  exact and_congr_right fun hz => by simp_all
      [Ultrafilter.Series.World.hasTapMod_iff_mod, hz.typed, hz.zero.map]
theorem _root_.Ultrafilter.Series.World.Assigns.sees_tapMod_of :
    A.Typed c.I f →
      W.Assigns (fun _ => A) z →
        (W.HasTapMod c d m fun i w => f <| z i w) → W.Sees (c.tapMod (A := A) d m f) z :=
            fun hf hz h => by
          rcases eq_or_ne m 0 with rfl | hm
          rw [Ultrafilter.Series.Read.tapMod_exact,
            Filter.Eventually.worldSees_read <| by exact .of_forall fun _ => hf.post.infer1]
          use hz, h.send_exact fun i => Nat.modO.infer1 |>.toAddMonoidHom
          have := NeZero.mk hm
          exact hf.sees_tapMod_ne_zero.mpr (by solve_by_elim)
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open NumberField Matrix
variable {ι} {u : Ultrafilter ι} {L : u.Series} {W : L.World} {I J K} [Field K]
  [NumberField K] {N : ℕ} [NeZero N]
def _root_.Ultrafilter.Series.World.HasResidue W
    (P : Cone.Sector.Probe L I fun _ => Nat.ModO K N)
    (x : Ultrafilter.Series.World.Val W fun _ => 𝓞 K) :=
  W.Has P fun i w => N.modO (x i w)
def _root_.Cone.Sector.Probe.ScalarStable
    (P : Cone.Sector.Probe L I fun _ => Nat.ModO K N) :=
  ∀ c, P.pull 0 (fun _ => .mulLeft c) ≤ P
theorem _root_.Cone.Sector.Probe.ScalarStable.focus
    {P : Cone.Sector.Probe L J fun _ => Nat.ModO K N} :
    P.ScalarStable → J ≤ I → (P.focus I 0).ScalarStable := fun h hle c => by
      simpa [Cone.Sector.Probe.pull_focus _ _ _ hle] using hle.focus_mono (by solve_by_elim)
variable {P : Cone.Sector.Probe L I (N.ModO K)} {x y c d}
theorem _root_.Ultrafilter.Series.World.hasResidue_zero : W.HasResidue P 0 := (by simp : W.Has P 0)
theorem _root_.Ultrafilter.Series.World.HasResidue.sub :
    W.HasResidue P x → W.HasResidue P y → W.HasResidue P (x - y) :=
  Ultrafilter.Series.World.Has.sub
def _root_.Ultrafilter.Series.World.HasResidue.smul (hx : W.HasResidue P x)
    (h : P.ScalarStable) a :=
  Ultrafilter.Series.World.has_pull.mp (hx.mono (h (N.modO a))) |>.2
theorem _root_.Ultrafilter.Series.World.hasResidue_pointwise_sum {A} {x : A → _} {s}
    (h : ∀ a ∈ s, W.HasResidue P <| x a) :
    W.HasResidue P fun i w => ∑ a ∈ s, x a i w :=
  (Ultrafilter.Series.World.has_sum h).congr (.of_forall fun _ => funext (by simp))
theorem _root_.Ultrafilter.Series.World.hasResidue_mulVec {A B} [Fintype B]
    (hp : P.ScalarStable) M (z : ∀ _, W.Ω → B → _) (a : A)
    (hz : ∀ b, M a b ≠ 0 → W.HasResidue P fun i w => z i w b) :
    W.HasResidue P fun i w => M *ᵥ z i w <| a :=
        Ultrafilter.Series.World.hasResidue_pointwise_sum fun b _ => by
      by_cases h : M a b = 0
      simp [h]
      exact Ultrafilter.Series.World.hasResidue_zero
      exact hz b h |>.smul hp _
theorem _root_.Ultrafilter.Series.World.HasTapMod.hasResidue {m}
    {P : Cone.Sector.Probe L c.J fun _ => Nat.ModO K N} :
    W.HasTapMod c d m x →
      N ∣ m → P ≤ d.coneUp.probeTap → W.HasResidue (P.focus c.I 0) x :=
  fun hx hd hp => hx.dvd hd |>.send_mod.mono (c.le.focus_mono hp)
theorem _root_.Ultrafilter.Series.World.HasTapMod.hasResidue_exact
    {P : Cone.Sector.Probe L c.J fun _ => Nat.ModO K N} :
    W.HasTapMod c d 0 x → P ≤ d.coneUp.probeTap → W.HasResidue (P.focus c.I 0) x :=
  fun hx => hx.hasResidue dvd_zero.infer1
end
section
open NumberField Matrix
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (K : Type) [Field K]
structure _root_.Nat.SweepData.Noise where
  α : Type
  [fin : Finite α]
  [ne : Nonempty α]
  play : α → 𝓞 K
attribute [instance] Nat.SweepData.Noise.fin Nat.SweepData.Noise.ne
variable {K} [NumberField K] {q A J} [Fintype A] (s : Nat.SweepData K q A J) (n :
  Nat.SweepData.Noise K) (i) {Y ι} {u : Ultrafilter ι} (L : u.Series)
abbrev _root_.Nat.SweepData.noise : Cone.Env <| q.Fin × A → n.α :=
  Function.Each.envPi (s.P.angle.mid.atom n.α)
abbrev _root_.Nat.SweepData.Assign :=
  s.P.Assign × (q.Fin × A → n.α)
abbrev _root_.Nat.SweepData.context : Cone.Env <| s.Assign n :=
  s.P.env.prod <| s.noise n
def _root_.Nat.SweepData.output x a :=
  s.P.out a i x
def _root_.Nat.SweepData.Noise.vec (z : q.Fin × A → n.α) a :=
  n.play (z (i, a))
def _root_.Nat.SweepData.mix (y : s.Assign n) :=
  s.output i y.1 + n.vec i y.2
section
variable (f : _ → Y)
theorem _root_.Nat.SweepData.noise_typed : s.noise n |>.Typed s.P.angle.mid f :=
    fun _ _ h => congrArg f (funext (by solve_by_elim))
theorem _root_.Nat.SweepData.context_typed : s.context n |>.Typed s.P.angle.all f := fun _ _ h =>
  congrArg f (Prod.ext (s.P.typed id h.1) ((s.noise_typed n id).mono s.P.angle.mid_le h.2))
end
abbrev _root_.Nat.SweepData.OnPacket :=
  L.Read fun _ => s.P.env
abbrev _root_.Nat.SweepData.OnNoise :=
  Ultrafilter.Series.Read L fun _ => s.noise n
abbrev _root_.Nat.SweepData.OnBoth :=
  Ultrafilter.Series.Read L fun _ => s.context n
def _root_.Nat.SweepData.raw : s.OnPacket L :=
  Finset.univ.sup fun a =>
    Finset.univ.sup fun i => s.P.angle.cut.tapMod (s.h a) 0 fun x => s.B *ᵥ s.output i x <| a
def _root_.Nat.SweepData.basal : s.OnPacket L :=
  s.base.coneUp.readTap fun _ => id
def _root_.Nat.SweepData.noiseTap : ℝ → s.OnNoise n L := fun d => d.coneUp.readTap fun _ => id
def _root_.Nat.SweepData.jointBasal : s.OnBoth n L :=
  s.base.coneUp.readTap fun _ => id
def _root_.Nat.SweepData.noisy : s.OnBoth n L :=
  Finset.univ.sup fun i =>
    Finset.univ.sup fun a => s.P.angle.cut.tapMod (s.depth a) 0 fun y => s.B *ᵥ s.mix n i y <| a
structure _root_.Nat.SweepData.NoiseBound c e where
  taps {W : L.World} {y} (h : W.Sees (s.noisy ..) y) i a :
    W.HasTapMod s.P.angle.cut (s.depth a) 0 fun k w => (s.B *ᵥ s.mix n i (y k w)) a
  bound : s.noisy .. |>.Bound (s.jointBasal n L) (u.asymptoticConst (s.entropy c e))
structure _root_.Nat.SweepData.Tags where
  markers : s.OnPacket L
  N : ℕ
  [ne : NeZero N]
  probe : J → ℝ → s.P.angle.mid.Probe L (N.ModO K)
attribute [instance] Nat.SweepData.Tags.ne
section
variable (s : q.SweepData K A J) (n : Nat.SweepData.Noise K) (L : u.Series)
abbrev _root_.Nat.SweepData.OnAtom :=
  Ultrafilter.Series.Read L fun _ => Cone.Sector.atom s.P.angle.mid n.α
def _root_.Nat.SweepData.atomTap : s.OnAtom n L :=
  s.base.coneUp.readTap fun _ => id
end
variable {s L} (t : s.Tags L) [DecidableEq A] [Fintype J]
def _root_.Nat.SweepData.Tags.single : ℝ → A → s.OnAtom n L := fun H a =>
  (s.labels a).sup fun j => (t.probe j H).read fun _ z => t.N.modO <| n.play z
structure _root_.Nat.SweepData.Tags.Valid H where
  markers : t.markers.Bound (s.basal L) (u.asymptoticConst s.markerCost)
  supply {W : L.World} {x} (hx : W.Sees t.markers x) {a j} (ha : j ∈ s.labels a) {d}
    (hd : d ∈ Set.Icc s.base H) i :
    W.HasResidue ((t.probe j d).focus s.P.angle.all 0) fun k w => s.output i (x k w) a
  joint a :
    (s.atomTap .. ⊔ t.single n H a).cost =
      (s.atomTap n L).cost +
        u.asymptoticConst (s.P.angle.ω * ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.base))
  defect j {d} :
    d ∈ Set.Icc s.base H →
      (t.probe j H).defect (t.probe j d) ≤
        u.asymptoticConst (s.P.angle.ω * (2 * (s.band j).len * (H - d)))
  ceil j {d} : d ∈ Set.Icc s.base H → t.probe j d ≤ d.coneUp.probeTap
  stable j {d} (hd : d ∈ Set.Icc s.base H) : t.probe j d |>.ScalarStable
end
section
open NumberField
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K : Type*} [Field K] [NumberField K] {ι} [Fintype ι] (b : Module.Basis ι ℤ <| 𝓞 K)
def _root_.Module.Basis.repConstant :=
  ∑ σ : K →+* ℂ, ∑ i, ‖σ (b i)‖
theorem _root_.Nat.ModO.repConstant_nonneg : 0 ≤ b.repConstant := by
  unfold Module.Basis.repConstant
  positivity
theorem _root_.Module.Basis.modONorm_le x (σ : K →+* ℂ) {M} :
    0 ≤ M → (∀ i, |(b.equivFun x i : ℝ)| ≤ M) → ‖σ x‖ ≤ b.repConstant * M := by
  intro hM hx
  trans (∑ i, ‖σ (b i)‖) * M
  rw [← b.sum_repr x, Finset.sum_mul]
  simp
  exact norm_sum_le_of_le _ fun i => by simpa
      [mul_comm] using mul_le_mul_of_nonneg_left hx.infer1 norm_nonneg.infer1
  exact
    mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (f := fun τ => ∑ i, ‖τ (b i)‖) fun _ _ => by positivity)
        (Finset.mem_univ σ))
      hM
end
section
  -- From OAI/NumberTheory/Beal/Calibration/SweepPrime.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/Calibration/SweepInstantiate.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K : Type} [Field K] [NumberField K]
structure _root_.OAI.NumberTheory.Beal.Rate.PrimeOK (g : OAI.NumberTheory.Beal.Rate)
    (v : FinPlace K) where
  large : Real.exp (2 * g.r 70000) ≤ v.resPrime.val
  small :
    ∀ (σ : K →+* ℂ) (z : Nat.ModO K (v.resPrime.val ^ 2)),
      ‖σ ((Module.Basis.modORep (NumberField.RingOfIntegers.basis K)) z)‖ ≤
        Real.exp (g.r 490000)
abbrev _root_.FinPlace.sweepDataTile : FinPlace K → Nat.SweepData.Noise K := fun v =>
  ⟨Nat.ModO K (v.resPrime.val ^ 2), Module.Basis.modORep (NumberField.RingOfIntegers.basis K)⟩
def _root_.OAI.NumberTheory.Beal.Rate.sweepDataSpan : OAI.NumberTheory.Beal.Rate → Band :=
  fun g =>
  ⟨Real.exp (-_), Real.exp (g.r 70000), Real.exp_pos.infer1,
    Real.exp_lt_exp.mpr (neg_lt_self_iff.mpr g.r_pos.infer1)⟩
variable {q A J g} [Fintype A] [DecidableEq A] [Fintype J] {s : Nat.SweepData K q A J}
  (hs : s.Valid g)
include hs
theorem _root_.Nat.SweepData.Valid.slot_le j : (s.reb j).slot.band ≤ g.sweepDataSpan :=
  Band.le_iff.mpr <| .intro hs.freq_lo.infer1 hs.freq_hi.infer1
theorem _root_.Nat.SweepData.Valid.slot_injective : Function.Injective (s.reb · |>.slot) :=
    fun j => by grind [hs.apart, Band.lo_mem (s.reb j).slot.band |>.2]
theorem _root_.Nat.SweepData.Valid.base_le_top : s.base ≤ s.top := by
  simpa [hs.top] using hs.base.2.trans (g.r_strictMono.monotone (by linarith))
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
section
variable {ι u} {L : Ultrafilter.Series u} {I} {X : TyOn ι} [CommRing.Each X]
  [Finite.Each X] {P Q : L.BProbe I X} {κ} {s : Finset κ}
def _root_.Ultrafilter.Series.BProbe.Stable (P : L.BProbe I X) :=
  ∀ c : ∀ i, _, P.pull (.mulLeft <| c ·) ≤ P
theorem _root_.Ultrafilter.Series.BProbe.Stable.pull {Y} [CommRing.Each Y] [Finite.Each Y]
    (h : P.Stable) (f : ∀ i, Y i →+* _) : P.pull (f · |>.toAddMonoidHom) |>.Stable := fun c => by
      apply le_trans.infer1 <| LE.le.bProbePull_mono.infer1 <| h fun i => f i <| c i
      simpa [Ultrafilter.Series.BProbe.pull_pull] using Eq.le
          <| Ultrafilter.Series.BProbe.pull_congr _ (by simp)
variable {R} [CommRing R] (C : u.Coeff R X) {a b}
def _root_.Ultrafilter.Coeff.star a (P : L.BProbe I X) :=
  P.pull <| C.act a
theorem _root_.Ultrafilter.Coeff.star_mono a : P ≤ Q → C.star a P ≤ C.star a Q :=
  LE.le.bProbePull_mono.infer1
theorem _root_.Ultrafilter.Coeff.star_le (h : P.Stable) a : C.star a P ≤ P :=
  by solve_by_elim
theorem _root_.Ultrafilter.Coeff.stable_star (h : P.Stable) a : C.star a P |>.Stable :=
  (fun d => by
    apply le_trans.infer1 (LE.le.bProbePull_mono.infer1 (h d))
    simp [Ultrafilter.Series.BProbe.pull_pull]
    exact
      Ultrafilter.Series.BProbe.pull_congr _
          (Filter.Eventually.of_forall fun _ _ => mul_left_comm.infer3) |>.le :
    P.pull.infer1 |>.Stable)
theorem _root_.Ultrafilter.Coeff.star_bot a : C.star a (⊥ : L.BProbe I X) = ⊥ :=
  Ultrafilter.Series.BProbe.pull_bot.infer1
theorem _root_.Ultrafilter.Coeff.star_sup a (P Q : L.BProbe I X) :
    C.star a (P ⊔ Q) = C.star a P ⊔ C.star a Q :=
  Ultrafilter.Series.BProbe.pull_sup.infer3
theorem _root_.Ultrafilter.Coeff.star_one (P : L.BProbe I X) : C.star 1 P = P := by
  refine
    Trans.trans (P.pull_congr ?_)
      (Ultrafilter.Series.BProbe.eq_semantic <| by simp_all [Ultrafilter.Series.BProbe.has_pull] :
          (P.pull fun i => .id _) = P)
  exact C.one.mono <| by simp_all [Ultrafilter.Coeff.act_apply]
section
variable (a b) (P : L.BProbe I X)
theorem _root_.Ultrafilter.Coeff.star_mul : C.star (a * b) P = C.star b (C.star a P) := by
  simp only [Ultrafilter.Coeff.star, Ultrafilter.Series.BProbe.pull_pull]
  apply Ultrafilter.Series.BProbe.pull_congr
  filter_upwards [C.mul a b]
  simp_all [Ultrafilter.Coeff.act_apply, mul_assoc]
theorem _root_.Ultrafilter.Coeff.star_swap :
    C.star a (C.star b P) = C.star b (C.star a P) := by
  simp [← Ultrafilter.Coeff.star_mul, mul_comm]
end
theorem _root_.Ultrafilter.Coeff.star_anti :
    P.Stable → a ∣ b → C.star b P ≤ C.star a P := by
  rintro h ⟨_, rfl⟩
  rw [Ultrafilter.Coeff.star_mul]
  exact C.stable_star h _ _
attribute [simp] Nat.Primes.Budget.Strip.tilt_zero Ultrafilter.Coeff.star_bot
  Ultrafilter.Coeff.star_one
theorem _root_.Ultrafilter.Coeff.kill_dvd : C.star a P = ⊥ → a ∣ b → C.star b P = ⊥ := by
  rintro h ⟨⟩
  simp_all [Ultrafilter.Coeff.star_mul]
def _root_.Ultrafilter.Coeff.kill_down (h : P ≤ Q) (hk : C.star a Q = ⊥) :=
  le_bot_iff.mp <| Trans.trans (C.star_mono a h) hk
section
variable (P : L.BProbe I X)
theorem _root_.Ultrafilter.Coeff.star_zero_of (h : ∀ᶠ i in u, C.rep a i = 0) :
    C.star a P = ⊥ := by
  refine
    Trans.trans (Ultrafilter.Series.BProbe.pull_congr.infer1 ?_)
      Ultrafilter.Series.BProbe.pull_zero.infer1
  exact h.mono <| by simp_all [Ultrafilter.Coeff.act_apply]
@[simp]
theorem _root_.Ultrafilter.Coeff.star_zero : C.star 0 P = ⊥ :=
  C.star_zero_of.infer1 <| by simpa using C.add 0
end
theorem _root_.Ultrafilter.Coeff.star_add a b (P : L.BProbe I X) :
    C.star (a + b) P ≤ C.star a P ⊔ C.star b P := by
  refine
    Trans.trans (Ultrafilter.Series.BProbe.pull_congr _ ?_)
      Ultrafilter.Series.BProbe.pull_add_le.infer3
  filter_upwards [C.add a b]
  simp_all [Ultrafilter.Coeff.act_apply, add_mul]
theorem _root_.Ultrafilter.Coeff.star_sum s (f : κ → R) (P : L.BProbe I X) :
    C.star (∑ i ∈ s, f i) P ≤ s.sup fun i => C.star (f i) P := by
  induction s using Finset.induction_on
  simp
  rename_i ih
  grind [Trans.trans C.star_add.infer3 le_rfl.sup_le_sup.infer1]
theorem _root_.Ultrafilter.Coeff.star_congr :
    C.star (a - b) P = ⊥ → C.star a P = C.star b P := fun h => by
      have {a b} (h : C.star (a - b) P = ⊥) := by simpa [h] using C.star_add (a - b) b P
      exact le_antisymm (by grind) (this (C.kill_dvd h <| by rw [← neg_sub a, dvd_neg]))
def _root_.Ultrafilter.Coeff.ker : R → L.BProbe I X → L.BProbe I X := fun a P =>
  ⟨P.raw.transfer (C.act a) _,
    (le_rfl.le_transfer_iff.infer2 _).mpr ⟨P.floor, Plane.pull_tap .. |>.le⟩,
    LE.le.bd_of_le (Cone.Sector.Probe.transfer_le.infer1 _ _)⟩
theorem _root_.Ultrafilter.Coeff.le_ker : P ≤ C.ker a Q ↔ P ≤ Q ∧ C.star a P = ⊥ := by
  rw [le_bot_iff.symm]
  exact le_rfl.le_transfer_iff.infer3
section
variable (a) (P : L.BProbe I X)
theorem _root_.Ultrafilter.Coeff.ker_le : C.ker a P ≤ P :=
  C.le_ker.mp le_rfl |>.1
@[simp]
theorem _root_.Ultrafilter.Coeff.kill_ker : C.star a (C.ker a P) = ⊥ :=
  C.le_ker.mp le_rfl |>.2
end
def _root_.Ultrafilter.Coeff.ker_interval (hl : C.ker a Q ≤ P) hu :=
  le_antisymm (C.le_ker.mpr ⟨C.ker_le.infer2 |>.trans hu, C.kill_ker ..⟩) <|
    C.le_ker.mpr ⟨hl, C.kill_ker ..⟩
def _root_.Ultrafilter.Coeff.loss a (P : L.BProbe I X) :=
  P.cap - (C.star a P).cap
section
variable (a) (P : L.BProbe I X)
theorem _root_.Ultrafilter.Coeff.cap_star : (C.star a P).cap = P.cap - C.loss a P :=
  sub_sub_cancel.infer2.symm
theorem _root_.Ultrafilter.Coeff.cap_ker : (C.ker a P).cap = C.loss a P := by
  rw [Ultrafilter.Coeff.loss, ← Ultrafilter.Series.BProbe.defect_bot (C.star ..)]
  apply Ultrafilter.scale_inj
  rw [map_sub, Ultrafilter.Series.BProbe.scale_cap, Ultrafilter.Series.BProbe.scale_cap,
    Ultrafilter.Series.BProbe.scale_defect]
  exact le_rfl.len_transfer.infer2
theorem _root_.Ultrafilter.Coeff.cap_add : (C.star a P).cap + (C.ker a P).cap = P.cap :=
  by simp [Ultrafilter.Coeff.cap_ker, Ultrafilter.Coeff.loss]
end
theorem _root_.Ultrafilter.Coeff.cap_ker_sup {A} :
    A = C.ker a P → Q ≤ P → (A ⊔ Q).cap = (C.star a Q).cap + A.cap := by
  rintro rfl h
  rw [C.cap_add.infer2.symm, C.ker_interval le_sup_left (sup_le C.ker_le.infer2 h), C.star_sup,
    C.kill_ker, bot_sup_eq]
@[simp]
theorem _root_.Ultrafilter.Coeff.loss_one (P : L.BProbe I X) : C.loss 1 P = 0 := by
  simp [Ultrafilter.Coeff.loss]
theorem _root_.Ultrafilter.Coeff.loss_of_kill : C.star a P = ⊥ → C.loss a P = P.cap :=
  by simp [Ultrafilter.Coeff.loss]
theorem _root_.Ultrafilter.Coeff.loss_mul_eq a b (P : L.BProbe I X) :
    C.loss (a * b) P = C.loss a P + C.loss b (C.star a P) := by
  simp [Ultrafilter.Coeff.loss, Ultrafilter.Coeff.star_mul]
theorem _root_.Ultrafilter.Coeff.loss_mul (h : P.Stable) a b :
    C.loss (a * b) P ≤ C.loss a P + C.loss b P := by
  rw [Ultrafilter.Coeff.loss_mul_eq]
  exact le_rfl.add_le_add (Ultrafilter.Series.BProbe.pull_loss_mono.infer1 (by solve_by_elim))
theorem _root_.Ultrafilter.Coeff.loss_pow (h : P.Stable) a (n : ℕ) :
    C.loss (a ^ n) P ≤ n * C.loss a P := by
  induction n
  simp
  rename_i ih
  grind [add_mul, Trans.trans C.loss_mul.infer3 (ih.add_le_add le_rfl)]
structure _root_.Ultrafilter.Coeff.Full x n (P : L.BProbe I X) where
  stable : P.Stable
  nilp : C.star (x ^ n) P = ⊥
  rank : P.cap = n * C.loss x P
variable {C x n} (h : C.Full x n P) {i j}
include h
theorem _root_.Ultrafilter.Coeff.Full.loss_pow_eq :
    i ≤ n → C.loss (x ^ i) P = i * C.loss x P := fun hi => by
      obtain ⟨j, rfl⟩ := hi.exists_eq_add_of_le
      apply le_antisymm <| C.loss_pow h.stable ..
      apply le_of_add_le_add_right
      rw [add_mul.infer3.symm, Nat.cast_add.infer2.symm, h.rank.symm, ← C.loss_of_kill h.nilp,
        pow_add]
      exact Trans.trans (C.loss_mul h.stable ..) (le_rfl.add_le_add <| C.loss_pow h.stable ..)
theorem _root_.Ultrafilter.Coeff.Full.ker_pow :
    i ≤ n → C.ker (x ^ i) P = C.star (x ^ (n - i)) P := by
  refine fun hi => .symm <| LE.le.eq_of_cap_le (C.le_ker.mpr ⟨C.star_le h.stable _, by rw
      [← Ultrafilter.Coeff.star_mul, pow_add.infer3.symm, hi.sub_add_cancel, h.nilp]⟩) ?_
  rw [Ultrafilter.Coeff.cap_ker, Ultrafilter.Coeff.cap_star, h.loss_pow_eq hi,
    h.loss_pow_eq (by simp), hi.cast_sub, h.rank]
  grind
theorem _root_.Ultrafilter.Coeff.Full.loss_mul_eq_of_dvd (hn : 2 ≤ n) (hd : a * b ∣ x) : C.loss
    (a * b) P = C.loss a P + C.loss b P := by
  suffices hle : C.ker b P ≤ C.star a P by
    grind [Ultrafilter.Coeff.loss_mul_eq, C.ker_interval hle h.stable.infer1,
      Ultrafilter.Coeff.cap_ker]
  apply (C.le_ker.mpr ⟨C.ker_le.infer2, C.kill_dvd (by simp) hd.dvd_of_mul_left_dvd⟩).trans
  rw [← pow_one x, h.ker_pow (by omega)]
  exact
    C.star_anti h.stable <| Trans.trans (dvd_of_mul_right_dvd hd) (dvd_pow_self x (by omega))
end
variable {ι} {u : Ultrafilter ι} {L : u.Series} {I}
section
variable {X Y Z : TyOn ι} [FiniteGroups X] [FiniteGroups Y] [FiniteFamily Z]
def _root_.Ultrafilter.Series.BProbe.read (P : L.BProbe I X) : (∀ i, Z i → X i) → L.Read (I.atom
    <| Z ·) := P.raw.read
theorem _root_.Ultrafilter.Series.BProbe.cost_read_id (P : L.BProbe I X) :
    (P.read fun _ => id).cost = u.bProbeScale I P.cap := by
  simpa [Ultrafilter.Series.BProbe.read, Cone.Sector.Probe.cost_read_id] using
    (P.scale_defect ⊥).symm
theorem _root_.Ultrafilter.Series.BProbe.read_pull (P : L.BProbe I Y) f
    (g : ∀ i, Z i → X i) : (P.pull f).read g = P.read fun i z => f i <| g i z :=
        Ultrafilter.Series.Read.ext fun W z hz => by
      let ⟨ht, ha⟩ := Ultrafilter.Series.World.assigns_atom.mp hz
      simp [Ultrafilter.Series.BProbe.read, Beal.etype.worldSees_read,
        Ultrafilter.Series.BProbe.has_pull, Ultrafilter.Series.World.has_tap, ht.map, ha.map]
variable (g : ∀ i, Z i → X i)
theorem _root_.Ultrafilter.Series.BProbe.read_bot :
    (⊥ : Ultrafilter.Series.BProbe L I X).read g = ⊥ := by
  simp [Ultrafilter.Series.BProbe.read, Beal.etype.probeRead_tap]
theorem _root_.Ultrafilter.Series.BProbe.cost_read_sub (P Q : L.BProbe I X) :
    (P.read g).cost - (Q.read g).cost ≤ u.bProbeScale I (P.defect Q) := by
  rw [sub_le_iff_le_add', Ultrafilter.Series.BProbe.scale_defect]
  exact Beal.etype.probeRead_ub.infer2 |>.cost
theorem _root_.Ultrafilter.Series.BProbe.cost_read_le (P : L.BProbe I X) :
    (P.read g).cost ≤ u.bProbeScale I P.cap := by
  simpa [Ultrafilter.Series.BProbe.read_bot] using P.cost_read_sub g ⊥
theorem _root_.LE.le.cost_read_eq_of_le {P Q : L.BProbe I X} :
    P ≤ Q →
      (Q.read g).cost = u.bProbeScale I Q.cap →
        (P.read g).cost = u.bProbeScale I P.cap := by
  refine fun h he => Ultrafilter.Series.BProbe.cost_read_le.infer2 |>.antisymm ?_
  simpa only [he, h.bProbeDefect_of_ge, map_sub, sub_le_sub_iff_left] using
    Q.cost_read_sub g P
end
variable {p} {b : Nat.Primes.Budget p} {t E f g k}
section
variable {X Y : TyOn ι} [FiniteGroups X] [FiniteGroups Y] {P : b.Strip → L.BProbe I X}
theorem _root_.Jets.Curved.pull (h : Jets.Curved P) (e : ∀ i, Y i →+ _) :
    Jets.Curved fun g => P g |>.pull e := by
  intro t f g k hc Z _ _ z
  change
    Ultrafilter.Series.Read.Interp.infer1 (Ultrafilter.Series.BProbe.read ..)
      (Ultrafilter.Series.BProbe.read ..) (Ultrafilter.Series.BProbe.read ..)
  simp [Ultrafilter.Series.BProbe.read_pull]
  tauto
theorem _root_.Jets.Curved.cost_sat {Z : TyOn ι} [FiniteFamily Z] (h : Jets.Curved P) c
    (y : ∀ i, Z i → X i) :
    0 < E →
      (∀ g, ((P g).read y).cost ≤ u.bProbeScale I (c * g.area)) →
        (∀ g {D t},
            p.Period D →
              g.Flat D t → g.Low E → u.bProbeScale I (c * g.area) ≤ ((P g).read y).cost) →
          g.Simple → ((P g).read y).cost = u.bProbeScale I (c * g.area) := by
  intro hE upper lower ⟨D, hd, ho⟩
  let v := Min.min E b.energy / D.hi
  have hv := div_pos (hE.lt_min b.pos) D.hi_pos
  obtain ⟨hvE, hvb⟩ : D.hi * v ≤ E ∧ D.hi * v ≤ b.energy
  rw [le_min_iff.symm, D.hi_pos.ne'.mul_div_cancel₀]
  let r := b.stripRect D v
  have hr : r.Flat .. := hv.le.rect_flat hvb
  let ⟨M, hM⟩ := g.win.bdd
  let a := v / Max.max M 1
  have : 0 < Max.max M 1 := one_pos.lt_max_of_lt_right
  have ha := hv.div_pos this
  have ha1 := one_pos.add_pos ha
  have ag x hx : a * g x ≤ r x
  by_cases hd : x ∈ D
  rw [hr.of_mem hd]
  apply mul_le_mul_of_nonneg_left ((hM x hx).trans le_max_left.infer2) ha.le |>.trans_eq
  exact this.ne'.div_mul_cancel₀.infer1
  simp [ho hd, hr.onBand hd]
  let := v / (1 + a)
  have hu :=
    mul_le_mul_of_nonneg_left (hv.le.div_le_self ha.le.le_add_of_nonneg_right) D.hi_pos.le
  have hk : Nat.Primes.Budget.stripRect .. |>.Flat D this :=
    LE.le.rect_flat (by positivity) (by linarith)
  let t := a / (1 + a)
  have ht := ha.div_pos ha1
  let f :=
    r.lower (fun x => _ - a * _) (r.measurable.sub (measurable_const.mul g.measurable))
      (fun x hx => ⟨by grind, sub_le_self _ (ha.le.mul_nonneg g.nonneg.infer1)⟩) fun _ hx => by
      grind [r.off, g.off]
  let := b.stripRect D this
  have hc : f.Chord t g this := by
    refine .intro ⟨ht.le, ha1.div_le_one.mpr (by linarith)⟩ fun x _ => ?_
    change _ = _ * (_ - _) + _
    by_cases hd : x ∈ D
    grind [hk.of_mem, hr.of_mem]
    grind [hk.onBand hd, hr.onBand hd]
  apply upper g |>.antisymm
  by_contra! lt
  exact
    lt_irrefl.infer1 <|
      calc
        _ ≤ ((P this).read y).cost :=
          lower _ hd hk
            (Nat.Primes.Budget.Strip.Low.mono (hk.onBand.low hk.ceil) (hu.trans hvE))
        _ ≤ _ := (h hc y).cost hc.1
        _ < _ :=
          add_lt_add_of_le_of_lt
            ((smul_le_smul_of_nonneg_left (upper f)) (sub_nonneg.mpr hc.1.2))
            (smul_lt_smul_of_pos_left lt ht)
        _ = _ := by
          simp [map_smul.infer3.symm,
            show this.area = (1 - t) * f.area + t * g.area
                by
                simp [Nat.Primes.Budget.Strip.area, MeasureTheory.integral_const_mul.infer2.symm,
                  ← MeasureTheory.integral_add f.integral.const_mul.infer1
                      g.integral.const_mul.infer1]
                exact MeasureTheory.integral_congr_ae <| Profile.logHaar_ae_pos.mono hc.2]
          grind
end
variable {K} [Field K] [NumberField K] {P : p.Prism K} (T : L.Frame P b) (I)
def _root_.Ultrafilter.Series.Frame.stable_F g :=
  T.stable I g
@[simp]
theorem _root_.Ultrafilter.Series.Frame.F_bot : T.F I ⊥ = ⊥ := .symm <| bot_le.eq_of_cap_le
    (by simp [Ultrafilter.Series.Frame.cap_F, Nat.Primes.Budget.Strip.area])
theorem _root_.Ultrafilter.Series.Frame.F_sup f g :
    (T.F I <| f ⊔ g) = T.F I f ⊔ T.F I g :=
  T.sup_F I (by simp)
theorem _root_.Ultrafilter.Series.Frame.F_mono : Monotone (T.F I) := fun _ _ h =>
  sup_eq_right.mp ((T.F_sup ..).symm.trans (by simp_all))
theorem _root_.Ultrafilter.Series.Frame.cap_split (hd : Disjoint f g) {A B} :
    A ≤ T.F I f → B ≤ T.F I g → (A ⊔ B).cap = A.cap + B.cap := by
  intro ha hb
  have aux (a b : Ultrafilter.Series.BProbe L I T.X) :
    (a ⊔ b).cap + (a ⊓ b).cap = a.cap + b.cap
  apply u.scale_inj I
  simp [Cone.Sector.Probe.len_sup_add_len_inf]
  have := aux (T.F I f) (T.F I g)
  simp [← Ultrafilter.Series.Frame.F_sup, Ultrafilter.Series.Frame.cap_F, hd.area_sup,
    mul_add] at this
  simp [← aux, le_bot_iff.mp ((inf_le_inf ha hb).trans_eq this)]
theorem _root_.Ultrafilter.Series.Frame.saturation {A} (curved : Jets.Curved A)
    (sub : ∀ g, A g ≤ T.F I g) (sup : ∀ f g, A (f ⊔ g) = A f ⊔ A g) c (hE : 0 < E)
    (upper : ∀ g, (A g).cap ≤ c * g.area)
    (lower : ∀ g {D t}, p.Period D → g.Flat D t → g.Low E → c * g.area ≤ (A g).cap) g :
    (A g).cap = c * g.area := by
  have base f hs : (A f).cap = c * f.area
  apply Ultrafilter.scale_inj.infer2
  rw [← Ultrafilter.Series.BProbe.cost_read_id]
  apply curved.cost_sat.infer2 hE _ _ hs <;>
      simp only [Ultrafilter.Series.BProbe.cost_read_id, Ultrafilter.Series.BProbe.scale_le] <;>
    assumption
  let ⟨D, hg⟩ := g.exists_on
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt.infer1 <| Nat.prime_one_lt p
  rw [D.pos.div_lt_iff₀] at hn
  induction n generalizing D g
  simp at hn
  exact lt_asymm D.lt hn |>.elim
  rename_i ih
  rcases le_or_gt D.hi _ with h | h
  exact base g <| hg.simple h
  let B := p.period _ D.pos
  let : Band := .mk B.hi D.hi B.hi_pos h
  rw [(by
      ext r
      have := g.nonneg
      have := @hg r
      simp [Nat.Primes.Budget.Strip.cut, Nat.Primes.Budget.Strip.lower, Set.indicator,
        Band.mem_iff] at this ⊢
      have : B.lo = D.lo := rfl
      grind : g = g.cut B ⊔ g.cut this)]
  have hd : _
  exact
    g.cut_on.infer1.disjoint (g.cut_on this) <|
      Set.disjoint_left.mpr fun _ ha hb => ha.2.not_ge hb.1
  rw [sup, T.cap_split I hd (by solve_by_elim) (by solve_by_elim),
    base _ ⟨B, rfl, Nat.Primes.Budget.Strip.cut_on.infer2⟩,
    ih _ _ Nat.Primes.Budget.Strip.cut_on.infer2, hd.area_sup, mul_add]
  rwa [pow_succ, mul_assoc] at hn
theorem _root_.Ultrafilter.Series.Frame.cap_ghost {s} (hs : s.1 ≤ b.shifts) g :
    (T.ghost s I g).cap = g.area :=
  one_mul g.area ▸
    T.saturation I (T.interp_ghost hs I) (T.ghost_le hs I)
      (fun _ _ => T.sup_ghost hs I (by simp)) 1 b.pos (by grind [T.cap_ghost_le])
      (fun g _ _ hd hf => Trans.trans one_mul.infer1 (T.le_cap_ghost hs I g hd hf)) g
def _root_.Ultrafilter.Series.Frame.lit i : Nat.ModO K (p.val ^ b.n) →+ T.X i :=
  T.literal i |>.toAddMonoidHom
variable {I}
theorem _root_.Ultrafilter.Series.Frame.lit_star a (A : L.BProbe I T.X) :
    (T.C.star (P.of a) A).pull T.lit =
      (A.pull T.lit).pull fun _ => .mulLeft <| Nat.modO _ a := by
  simp [Ultrafilter.Coeff.star, Ultrafilter.Series.BProbe.pull_pull]
  apply Ultrafilter.Series.BProbe.pull_congr
  filter_upwards [T.compatible a]
  simp_all [Ultrafilter.Series.Frame.lit, Ultrafilter.Coeff.act_apply]
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Nat.Red (k : ℕ) (R : Type) [CommRing R] :=
  R ⧸ Ideal.span {(k : R)}
deriving CommRing
variable {R} [CommRing R] (k)
def _root_.Nat.redMk : R →+* Nat.Red k R :=
  Ideal.Quotient.mk.infer1
lemma _root_.Nat.redSurj : Function.Surjective <| Nat.redMk k (R := R) :=
  Ideal.Quotient.mk_surjective
instance [Finite R] : Finite <| Nat.Red k R :=
  Finite.of_surjective.infer1 k.redSurj
@[simp]
lemma _root_.Nat.Red.mk_eq_zero {k x} : Nat.redMk k x = 0 ↔ (k : R) ∣ x :=
  Ideal.Quotient.eq_zero_iff_dvd.infer2
@[simp]
lemma _root_.Nat.Red.cast_self {k} : (k : Nat.Red k R) = 0 := by
  rw [← map_natCast k.redMk, Nat.Red.mk_eq_zero]
variable {R T : Type} [CommRing R] [CommRing T] {p : ℕ} [Fact p.Prime] {n m}
lemma _root_.Nat.wittW.map_surj (f : R →+* T) :
    Function.Surjective f → Function.Surjective (Nat.wittW.map (p := p) (s := n) f) :=
        fun hf x => ⟨TruncatedWittVector.mk.infer1 (Function.surjInv hf <| x.coeff ·),
      TruncatedWittVector.ext fun _ => Function.surjInv_eq ..⟩
lemma _root_.Eq.slot_p_pow (hp : (p : R) = 0) i j :
    ((p : p.wittW n R) ^ i).coeff j = if j.val = i then 1 else 0 := by
  cases subsingleton_or_nontrivial R
  exact Subsingleton.elim.infer2
  have := CharP.charP_iff_prime_eq_zero Fact.out |>.mpr hp
  rw [← map_natCast Nat.wittW.ofFull, map_pow.infer3.symm]
  split
  subst i
  exact WittVector.coeff_p_pow ..
  rename_i h
  exact WittVector.coeff_p_pow_eq_zero.infer2 h
variable (h : n ≤ m + 1)
lemma _root_.LE.le.ker_late :
    RingHom.ker ((Nat.wittW.map p.redMk).comp h.wTrunc) ≤
      RingHom.ker ((Nat.redMk (p ^ n)).comp (Nat.wittW.ghost (p := p) (R := R))) := fun x hx => by
        simp
        refine (Finset.dvd_sum fun i _ => ?_ : _ ∣ x.ghostFun)
        by_cases hi : i.val < n
        have hh := congrArg (·.coeff <| .mk _ hi) hx
        simp at hh
        let localVal := m - i.val
        have : localVal < _ := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
        apply pow_dvd_pow (n := i.val + p ^ localVal) _ (by omega) |>.trans
        simpa [pow_add] using mul_dvd_mul_left.infer1 hh.pow_dvd_pow_of_dvd.infer1
        exact dvd_mul_of_dvd_left (pow_dvd_pow.infer1 (le_of_not_gt hi)) _
def _root_.LE.le.wLate : p.wittW n (p.Red R) →+* Nat.Red (p ^ n) R :=
  RingHom.liftOfSurjective ((Nat.wittW.map _).comp _)
    ((Nat.wittW.map_surj.infer1 Nat.redSurj.infer1).comp (Nat.wittW.trunc_surjective h))
        <| .mk _ h.ker_late
lemma _root_.LE.le.late_trunc (x : p.wittW _ R) :
    LE.le.wLate h (Nat.wittW.map p.redMk (h.wTrunc x)) = Nat.redMk _ (Nat.wittW.ghost x) :=
  RingHom.liftOfSurjective_comp_apply ..
lemma _root_.Nat.wittW.late_teich (x : R) :
    h.wLate (Nat.wittW.teich (p.redMk x)) = (Nat.redMk _) (x ^ p ^ m) := by
  simpa using h.late_trunc (p := p) (Nat.wittW.teich x)
end
  -- Revised for ShortFLT9, adapted from OpenAI.
class _root_.Profiles where
  bose : Bose
abbrev _root_.FinPlace.ScaledModel.WindowLaws {K} [Field K] [NumberField K]
    {v : FinPlace K} {κ} (_Z : v.ScaledModel κ) :=
  Profiles
attribute [local instance] Profiles.bose
section
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ}
section
variable (Z : v.ScaledModel κ) {I J} {S : Profile.Shape} {a b f g}
section
variable (i)
abbrev _root_.FinPlace.ScaledModel.phys (f : ℝ → ℝ) r :=
  f <| Z.b i * r
def _root_.FinPlace.ScaledModel.zoomingRadial (hf : Real.Radial a f) i :
    Real.Radial a fun r => f (Z.b i * r) :=
  hf.dilate <| Z.b_pos i
abbrev _root_.FinPlace.ScaledModel.zoomingFrame I S a f :=
  (Z.lab i).raster I S a (Z.phys i f)
lemma _root_.FinPlace.ScaledModel.Zooming.win :
    Z.win I S a f = Z.u.probePack (FinPlace.ScaledModel.zoomingFrame Z · I S a f) :=
  rfl
lemma _root_.FinPlace.ScaledModel.Zooming.view {D} :
    Z.view D S a f = Z.u.probePack fun i => (Z.lab i).layer D S a (Z.phys i f) := by
  rw [FinPlace.ScaledModel.view, FinPlace.ScaledModel.Zooming.win]
  refine .symm <| D.le.eq_focus (by simp [←
      Cone.Sector.Probe.pack_res _ _ D.le, D.le.res_focus]) fun K k ha => ?_
  simp [← Cone.Sector.Probe.pack_res _ _ k,
    Cone.Sector.Probe.res_focus_apart.infer2 D.le k ha, Cone.Sector.Probe.pack_tap]
abbrev _root_.FinPlace.ScaledModel.zooming_ν I S :=
  Z.lab i |>.μShape I S <| Z.b i
variable [Profiles]
lemma _root_.FinPlace.ScaledModel.Zooming.map i :
    MeasureTheory.Measure.map (Z.b i * ·) ((Z.lab i).μShape I S 1) =
      Z.zooming_ν i I S := by
  rw [Nat.Primes.LocalModel.μShape, MeasureTheory.Measure.map_sum (by fun_prop)]
  congr
  ext1
  rw [← Z.lab.infer1 |>.bose.μ_mul _ _ <| Z.b_pos.infer1, div_mul_eq_mul_div, one_mul]
lemma _root_.FinPlace.ScaledModel.tendsto_ν I S (hf : Profile.logHaar.Integrable f) :
    Filter.Tendsto (∫ r, f r ∂FinPlace.ScaledModel.zooming_ν Z · I S) Z.u
      (nhds (Nat.card S.D * I.mass * ∫ r, f r ∂Profile.logHaar)) := by
  unfold FinPlace.ScaledModel.zooming_ν Nat.Primes.LocalModel.μShape
  cases nonempty_fintype S.D
  simp_rw [MeasureTheory.Measure.sum_fintype,
    MeasureTheory.integral_finsetSum_measure fun _ _ =>
      hf.mono_measure ((Z.lab _).bose.μ_le_logHaar _ _),
    mul_assoc, Nat.card_eq_fintype_card, nsmul_eq_mul.infer2.symm, Finset.card_univ.symm,
    Finset.sum_const.infer1.symm]
  apply tendsto_finsetSum
  simp_all [Bose.tends_μ, Z.tendsto_b.atTop_div_const, S.pos]
variable {Z}
lemma _root_.FinPlace.ScaledModel.win_const : Z.win I S a a = a.coneUp.probeTap := by
  simp [FinPlace.ScaledModel.Zooming.win, Nat.Primes.LocalModel.raster_const,
    Cone.Sector.Probe.pack_tap]
section
variable (hf : Real.Radial a f)
include hf
lemma _root_.FinPlace.ScaledModel.win_mono_ae (hg : b.Radial g) (hab : a ≤ b)
    (h : ∀ᵐ r ∂Profile.logHaar, f r ≤ g r) : Z.win I S a f ≤ Z.win I S b g := by
  refine
    Cone.Sector.Probe.pack_mono
      (.of_forall fun i =>
        Real.Radial.raster_mono_ae (Z.zoomingRadial hf i) (Z.zoomingRadial hg i) hab ?_)
  apply MeasureTheory.ae_of_ae_map (p := fun r => _ ≤ _) (by fun_prop)
  rw [FinPlace.ScaledModel.Zooming.map]
  exact
    MeasureTheory.Measure.ae_sum_iff.mpr fun _ =>
      MeasureTheory.ae_mono ((Z.lab i).bose.μ_le_logHaar _ _) h
lemma _root_.FinPlace.ScaledModel.win_sup (hg : a.Radial g) : Z.win I S a f ⊔ Z.win I S a g =
        Z.win I S a fun r => Max.max (f r) <| g r := Cone.Sector.Probe.pack_sup .. |>.symm.trans <|
  Cone.Sector.Probe.pack_congr
    (.of_forall fun i =>
      Real.Radial.raster_sup (Z.zoomingRadial hf i) (Z.zoomingRadial hg i))
lemma _root_.FinPlace.ScaledModel.win_raise (hab : a ≤ b) : Z.win I S a f ⊔ b.coneUp.probeTap
    = Z.win I S b (Max.max b <| f ·) := by
  simp [← FinPlace.ScaledModel.win_const, FinPlace.ScaledModel.Zooming.win,
    ← Cone.Sector.Probe.pack_sup]
  exact Cone.Sector.Probe.pack_congr <| .of_forall fun i => by
    simpa [FinPlace.ScaledModel.zoomingFrame, Nat.Primes.LocalModel.raster_const] using
    hab.raster_raise (Z.zoomingRadial hf i)
lemma _root_.FinPlace.ScaledModel.win_res :
    J ≤ I → (Z.win I S a f).res J = Z.win J S a f := by
  intro h
  rw [FinPlace.ScaledModel.Zooming.win, ← Cone.Sector.Probe.pack_res _ _ h]
  exact
    Cone.Sector.Probe.pack_congr
      (.of_forall fun i => by
        let L := Z.lab i
        have hm : L.μShape J S 1 ≤ L.μShape I S 1
        · let := Fintype.ofFinite S.D
          simp [Nat.Primes.LocalModel.μShape]
          apply Finset.sum_le_sum
          intros
          induction h using Cone.Sector.subsector_induction
          rfl
          rename_i v _ _ ih
          apply ih.trans
          rcases v with v | v <;> rw [L.bose.μ_split v]
          all_goals exact fun _ => by simp
        have := Z.zoomingRadial hf i
        refine Real.Completion.uniq ⟨this, fun ε hε => ?_⟩ this.raster_completion
        let ⟨g, R, ⟨cg, h₁, ⟨h₂, h₃, h₄⟩⟩⟩ :=
          this.raster_completion.step (L := L) (I := I) (S := S) ε hε
        refine
          ⟨_, _, ?_,
            Trans.trans
              (MeasureTheory.integral_mono_measure hm (Filter.Eventually.of_forall (by simp))
                (this.cost_int _ cg.radial))
              h₁,
            Trans.trans
              (MeasureTheory.integral_mono_measure hm (Filter.Eventually.of_forall (by simp))
                (cg.radial.cost_int _ this))
              h₂,
            Trans.trans h.defect_res_le.infer2 h₃, Trans.trans h.defect_res_le.infer2 h₄⟩
        let ⟨h₀, s, ⟨c₀, k₀, ⟨hs, ⟨hc₀, hk, he⟩⟩⟩⟩ := cg.test
        use cg.radial, h₀, s, c₀, k₀, hs, hc₀, hk
        filter_upwards [he]
        intro b ⟨X, xl, .intro xu <| .intro xa ⟨_, he, he'⟩⟩
        refine ⟨X.res J, ⟨by simpa [L.bose.res_query le_rfl h] using h.res_mono xl, ?_⟩⟩
        refine ⟨by
          simpa [L.bose.res_query le_rfl h, L.bose.res_query hs.le h,
          Cone.Sector.Probe.res_sup _ _ h] using h.res_mono xu, .intro ?_ ?_⟩
        rw [xa.symm, Cone.Sector.Probe.res_sup _ _ h, h.res_tap]
        rw [← Cone.Sector.Probe.res_pull _ _ _ h]
        refine ⟨_, ?_, he'⟩
        clear * - he h
        generalize X.pull b.coneUp (Z.lab.infer1.sc S c₀) = Y at he
        induction he
        rename_i hs
        exact L.bose.res_query hs.le h ▸ by tauto
        rw [Cone.Sector.Probe.res_sup _ _ h]
        tauto
        rename_i P Q _ _ x y
        suffices (P ⊓ Q).res J = _ from this ▸ by solve_by_elim
        apply le_antisymm (le_inf (h.res_mono inf_le_left) (h.res_mono inf_le_right))
        obtain ⟨R, rj, rk⟩ := h.surgery (_ ⊓ Q.res J) _
        exact
          rj ▸
            h.res_mono
              (le_inf
                (h.le_of_res (by simp_all) fun N k ha =>
                  rk N k ha |>.le.trans (k.res_mono inf_le_left))
                (h.le_of_res (by simp_all) fun N k ha =>
                  rk N k ha |>.le.trans (k.res_mono inf_le_right))))
lemma _root_.FinPlace.ScaledModel.win_shift t :
    (Z.win I S a f).shift t.coneUp = Z.win I S (a + t) (f · + t) :=
  Cone.Sector.Probe.pack_shift .. |>.symm.trans <|
    Cone.Sector.Probe.pack_congr
      (.of_forall fun i => Real.Radial.raster_shift (Z.zoomingRadial hf i) _)
lemma _root_.FinPlace.ScaledModel.tap_le_win : a.coneUp.probeTap ≤ Z.win I S a f :=
  FinPlace.ScaledModel.win_const (Z := Z) ▸
    FinPlace.ScaledModel.win_mono_ae Real.radialConst.infer1 hf le_rfl
      (Profile.logHaar_ae_pos.mono fun _ hr => hf.le hr)
end
lemma _root_.FinPlace.ScaledModel.view_shift {c} (hf : a.Radial f) t :
    (Z.view c S a f).shift t.coneUp = Z.view c S (a + t) (f · + t) := by
  simpa [FinPlace.ScaledModel.Zooming.view, FinPlace.ScaledModel.Zooming.view,
    ← Cone.Sector.Probe.pack_shift] using Cone.Sector.Probe.pack_congr (.of_forall fun i =>
        (Z.zoomingRadial hf i).layer_shift _)
lemma _root_.FinPlace.ScaledModel.win_cap_μ (hf : a.Radial f) : (Z.win I S a f).cap a.coneUp =
        Z.U.asymptoticMk fun j => ∫ r, f r - a ∂Z.zooming_ν j.1 I S := by
  rw [← LE.le.defect_tap_right <| FinPlace.ScaledModel.tap_le_win hf,
    FinPlace.ScaledModel.win_const.symm, FinPlace.ScaledModel.Zooming.win,
    FinPlace.ScaledModel.Zooming.win, Cone.Sector.Probe.defect_pack, ←
    Ultrafilter.pack_mk (f := fun i _ => ∫ r, f r - a ∂Z.zooming_ν i I S)]
  congr with i
  have := Z.zoomingRadial hf i
  erw [this.raster_defect Real.radialConst.infer1, this.cost_base _, ←
    FinPlace.ScaledModel.Zooming.map, (LT.lt.mul_me Z.b_pos.infer1).integral_map,
    Ultrafilter.Asymptotic.mk_const]
lemma _root_.FinPlace.ScaledModel.win_len_sub (hf : a.Radial f) (hg : a.Radial g) (hi :
    Profile.logHaar.Integrable (fun r => f r - g r)) : (Z.win I S a f).len - (Z.win I S a g).len =
            Z.U.asymptoticConst (Nat.card S.D * I.mass * ∫ r, f r - g r ∂Profile.logHaar) := by
              rw [sub_sub_sub_cancel_right.infer3.symm, ← Cone.Sector.Probe.cap, ←
                  Cone.Sector.Probe.cap,
                FinPlace.ScaledModel.win_cap_μ hf, FinPlace.ScaledModel.win_cap_μ hg,
                Ultrafilter.Asymptotic.mk_sub.infer2.symm, Ultrafilter.Asymptotic.mk_eq_const]
              exact Z.tendsto_ν.infer2 hi |>.comp Z.tendsto_fst |>.congr <| by simp
                  [← MeasureTheory.integral_sub (hf.integrable_base _) (hg.integrable_base _)]
lemma _root_.FinPlace.ScaledModel.win_hinge {s} (hs : 0 < s) : Z.win I S a (fun ξ₁ => Max.max a
    (b - s / ξ₁)) =
        Z.u.probePack fun i => (Z.lab i).query I S a.coneUp b.coneUp <| s / Z.b i := by
  simp_rw [FinPlace.ScaledModel.win, div_div.infer3.symm]
  exact
    Cone.Sector.Probe.pack_congr
      (.of_forall fun ξ₁ => LT.lt.raster_line (hs.div_pos (Z.b_pos ξ₁)))
end
section
lemma _root_.FinPlace.ScaledModel.Zooming.pull (T : Profile.Shape)
    (g : ∀ j, T.X (Z.R j) →+ _) :
    (Z.win I S a f).pull a.coneUp g =
      Z.u.probePack fun i => Z.zoomingFrame i I S a f |>.pull a.coneUp fun j => g (i, j) := by
  simp [FinPlace.ScaledModel.Zooming.win, Cone.Sector.Probe.pull, Cone.Sector.Probe.pack_ask,
    Cone.Sector.Probe.pack_tap]
variable {Z} [Profiles] {T V m n}
lemma _root_.FinPlace.ScaledModel.win_pull_bilin_le (hf : a.Radial f) (g : Profile.Shape.Bilin ..)
    (c : ∀ j, S.X _) : (Z.win I V a f).pull a.coneUp (g.f <| c ·) ≤ Z.win I T a f := by
  rw [FinPlace.ScaledModel.Zooming.pull]
  refine Cone.Sector.Probe.pack_mono (.of_forall fun i => ?_)
  let := Z.lab i
  suffices I.Law 1 _ by simpa +unfoldPartialApp [Real.hRe] using this.le (Z.zoomingRadial hf i)
  constructor
  simp
  intro a b s hs
  simp
  exact fun W x hx => Ultrafilter.Series.World.has_pull.mpr ⟨hx.mono hs.le.tap_le_q,
      (by simpa using this.bose.has_query_bilin g le_rfl hs.le W.has_const.infer2 hx)⟩
  grind [this.exists_score, Filter.Eventually.of_forall, g.scale_r]
end
variable [Profiles] {Z}
section
variable {D : Beal.Cut} {h T V} {X : TyOn Z.ι} [FiniteFamily X] {A : Cone.Env.Each X}
  {x}
lemma _root_.FinPlace.ScaledModel.interp_view {c m t} :
    Real.Radial a f →
      Real.Radial b g →
        Real.Radial m h →
          t ∈ Set.Icc 0 1 →
            (∀ r, 0 < r → h r ≤ (1 - t) * f r + t * g r) →
              (∀ᶠ j in Z.U, (A j).Typed c.I (x j)) →
                Ultrafilter.Series.Read.Interp t
                  (Z.view c S a f |>.read x : Ultrafilter.Series.Read Z.series A)
                  ((Z.view c S b g).read x) ((Z.view c S m h).read x) := by
  intro hf hg hh _ht hle hx
  simp [FinPlace.ScaledModel.Zooming.view, ← Ultrafilter.Series.Read.pack_read _ hx]
  refine Ultrafilter.Series.Read.interp_pack ((Beal.eventually_tensor.mp hx).mono fun i hx => ?_)
  let L := Z.lab i
  let f' := Z.phys i f
  let g' := Z.phys i g
  have hf := Z.zoomingRadial hf i
  have hg := Z.zoomingRadial hg i
  have hh := Z.zoomingRadial hh i
  have hle r (hr : 0 < r) := hle.infer1 (mul_pos (Z.b_pos i) hr)
  let y := fun j => x (i, j)
  let p (P : L.Screen c.I S) :=
    Ultrafilter.Series.Read.Interp t
      (L.layer c S a f' |>.read y : Ultrafilter.Series.Read L.series fun j => A (i, j))
      ((L.layer c S b g').read y) (P.read y)
  have psup {P R} (hp : p P) (hr : p R) : p <| P ⊔ R
  unfold p
  rw [hx.read_sup]
  simpa using
    hp.sup
      hr
        -- Suffices that two balanced shifts fit under the endpoints.

  let := t - 1
  have fit {n j} (hj : Real.Radial n j) d (h₀ : ∀ r, 0 < r → j r ≤ f' r + t * d)
    (h₁ : ∀ r, 0 < r → j r ≤ g' r + this * d) := by
    have h :=
      hx.interp_read_shift (L.layer c S n j) <| by
        rw [Cone.up_mul.infer2.symm, Cone.up_mul.infer2.symm, Cone.up_add.infer2.symm,
          show (1 - t) * -(t * d) + t * -(this * d) = 0 by ring]
    simp [Cone.Sector.Probe.shift_zero, Real.Radial.layer_shift hj] at h
    have aux {a b f g} (hf : Real.Radial a f) (hg : Real.Radial b g)
      (h : ∀ r, 0 < r → f r ≤ g r) : L.layer c S a f ≤ L.layer c S b g
    let ⟨r, e, hr⟩ := hg.near.and self_mem_nhdsWithin |>.exists
    have := Trans.trans (hf.le hr) (Trans.trans (by solve_by_elim) e)
    apply le_sup_left (b := _).trans
    rw [hf.layer_raise this]
    exact
      c.le.focus_mono
        (Real.Radial.raster_mono (hf.raise this) hg fun r hr => max_le (hg.le hr) (h r hr))
    refine
      h.mono (hx.read_mono (aux (hj.shift _) hf (by grind)))
        (hx.read_mono (aux (hj.shift _) hg (by grind)))
        le_rfl
          -- This gives the tap, since m is also bounded by the combination.

  let j d r := Min.min (Z.phys i h r) <| Min.min (f' r + t * d) <| g' r + this * d
  let j' d r := Max.max m <| j d r
  intro ε hε
  obtain ⟨j, hj, hp, he⟩ :=
    LT.lt.approx_of_countable (L.μShape c.J S 1) hh (fun j => p (L.layer c S m j))
      (@fun f g hf hg => by
        unfold Nat.Primes.LocalModel.layer
        rw [← hf.raster_sup hg, Cone.Sector.Probe.focus_sup _ _ _ c.le]
        grind)
      (fun d : ℚ => j' d)
      fun d => by
        have : Real.Radial _ <| j d := hh.inf₂ (hf.shift.infer1.inf₂ hg.shift.infer1)
        use this.raise min_le_left.infer2
        rw [← Real.Radial.layer_raise this min_le_left.infer2]
        refine psup (by apply fit this d <;> simp [j]) ?_
        let ⟨r, ea, eb, hr⟩ := hf.near.and (hg.near.and self_mem_nhdsWithin) |>.exists
        have := Trans.trans (hh.le hr) (by solve_by_elim)
        rw [ea, eb] at this
        exact
          Nat.Primes.LocalModel.layer_const (L := L) ▸
            fit Real.radialConst.infer1 (b - a) (fun r hr => by linarith [hf.le hr]) fun r hr => by
              linarith [hg.le hr]
      fun r hr y _ hy => by
        let ⟨d, hd⟩ :=
          Rat.denseRange_cast.exists_mem_open
            (isOpen_lt continuous_const <| by fun_prop : IsOpen {d | y < j' d r})
            ⟨g' r - f' r, by grind⟩
        grind
      hε.half_pos
  let ⟨_, _, ⟨_, bk, ⟨k₀, k₁, km⟩⟩⟩ := hp _ hε.half_pos
  rw [← add_halves ε, map_add]
  refine ⟨_, _, _, bk, k₀.weaken ?_, k₁.weaken ?_, Ultrafilter.Series.Read.UB.trans ?_ km⟩
  all_goals try simp [Ultrafilter.Asymptotic.const_nonneg.mpr hε.half_pos.le]
  apply hx.probeRead_ub.infer2 |>.weaken
  rwa [Cone.Sector.Probe.defect_focus _ _ _ c.le, hh.raster_defect hj,
    Ultrafilter.Asymptotic.const_le]
variable {W : Z.series.World} {u v'} (hf : u.Radial f) (hg : v'.Radial g)
  (hh : Real.Radial a h) (hu : a ≤ u) (hv : a ≤ v') (hI : I ≤ D.I) (hJ : J ≤ D.I)
  (he : I.EnergyLe J D.J f g h) (β : S.Bilin T V)
include hf hg hh hu hv hI hJ he
lemma _root_.FinPlace.ScaledModel.has_view_bilin_mixed {x y} :
    W.Has (Z.win I S u f) x →
      W.Has (Z.win J T v' g) y →
        W.Has (Z.view D V a h) fun j ω => β.f (x j ω) <| y j ω := fun hx hy => by
          wlog ha : 0 ≤ a generalizing a u v' f g h W
          rw [← Ultrafilter.Series.World.has_shift (a := Real.coneUp <| -a)] at hx hy ⊢
          simp only [FinPlace.ScaledModel.win_shift hf, FinPlace.ScaledModel.win_shift hg,
            FinPlace.ScaledModel.view_shift hh] at hx hy ⊢
          apply this hf.shift.infer1 hg.shift.infer1 hh.shift.infer1 _ _ _ hx hy _
          gcongr
          gcongr
          intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hsum heq
          rw [mul_add, mul_add, mul_add, add_add_add_comm, add_mul.infer3.symm, hsum]
          exact add_le_add (he x hx y hy z hz _ _ _ h₁ h₂ hr hsum heq) le_rfl
          simp
          let A j := (Cone.Sector.atom I (S.X (Z.R j))).prod (Cone.Sector.atom J (T.X (Z.R j)))
          have h₁ : ∀ᶠ j in Z.U, (A j).Typed .. :=
            Filter.Eventually.of_forall fun _ _ _ h => h.1 le_rfl
          have h₂ : ∀ᶠ j in Z.U, (A j).Typed .. :=
            Filter.Eventually.of_forall fun _ _ _ h => h.2 le_rfl
          have h₃ : ∀ᶠ j in Z.U, (A j).Typed D.I fun w => β.f w.1 w.2 :=
            Filter.Eventually.of_forall fun _ _ _ h => by simp [h.1 hI, h.2 hJ]
          have : W.Assigns A fun j ω => (_, _)
          rw [Ultrafilter.Series.World.assigns_prod, Ultrafilter.Series.World.assigns_atom,
            Ultrafilter.Series.World.assigns_atom, Ultrafilter.Series.World.has_tap.symm, ←
            Ultrafilter.Series.World.has_tap]
          exact
            .intro (hx.mono <|
                Trans.trans (Cone.Sector.Probe.tap_mono (ha.trans hu).up_le)
                  (FinPlace.ScaledModel.tap_le_win hf))
              <| hy.mono <|
                Trans.trans (Cone.Sector.Probe.tap_mono (ha.trans hv).up_le)
                  (FinPlace.ScaledModel.tap_le_win hg)
          have :=
            Ultrafilter.Series.Read.le_iff.mp
              (by
                rw [FinPlace.ScaledModel.Zooming.view, ← Ultrafilter.Series.Read.pack_read _ <| h₃,
                  FinPlace.ScaledModel.Zooming.win, ← Ultrafilter.Series.Read.pack_read _ <| h₁,
                  FinPlace.ScaledModel.Zooming.win, ← Ultrafilter.Series.Read.pack_read _ <| h₂, ←
                  Ultrafilter.Series.Read.pack_sup, Ultrafilter.Series.Read.le_iff_ub_zero, ←
                  map_zero (Ultrafilter.asymptoticPack ..)]
                apply Ultrafilter.Series.Read.ub_pack
                filter_upwards [Beal.eventually_tensor.mp h₁, Beal.eventually_tensor.mp h₂,
                  Beal.eventually_tensor.mp h₃] with i hx hy hz
                let := Z.lab i
                have hf := Z.zoomingRadial hf i
                have hg := Z.zoomingRadial hg i
                refine Ultrafilter.Series.Read.ub_of_approx fun ε hε => ?_
                let ⟨f', h₁, k₁⟩ := hf.exists_lsc (this.μShape I S 1) hε.half_pos
                let ⟨g', h₂, k₂⟩ := hg.exists_lsc (this.μShape J T 1) hε.half_pos
                refine
                  ((Ultrafilter.Series.Read.UB.sup ((hx.probeRead_ub ((this.raster I S u) f')) _)
                            ((hy.probeRead_ub (this.raster J T v' g')) _)).mono
                        ?_ le_rfl).weaken
                    ?_
                · intro W x
                  rw [Ultrafilter.Series.World.sees_sup, hx.worldSees_read, hy.worldSees_read,
                    hz.worldSees_read]
                  intro ⟨.intro a hx, _, hy⟩
                  refine .intro a <| β.product_lsc h₁ h₂
                      (Z.zoomingRadial hh i) hu hv hI hJ ?_ k₁ k₂ hx hy
                  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
                  refine
                    (he.dilate (Z.b_pos i) x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs).trans
                      (add_le_add ?_ ?_)
                  rcases h₁.eq_or_lt with rfl | h
                  simp
                  simp_all
                  rcases h₂.eq_or_lt with rfl | h
                  simp
                  simp_all
                · rw [h₁.raster_defect hf, h₂.raster_defect hg, Pi.zero_apply, zero_add,
                    map_add.infer3.symm, Ultrafilter.Asymptotic.const_le]
                  linarith :
                (Z.view ..).read _ ≤ (Z.win I S ..).read _ ⊔ (Z.win ..).read fun _ => Prod.snd)
              W fun j ω => (x j ω, y j ω)
          simp_all [Filter.Eventually.worldSees_read]
end
variable {F} [FiniteNE F] [Field F] {s q t} (hs : s.IsBand)
  (hq : ∃ n : ℕ, 0 < n ∧ q = v.resPrime.val ^ n) (hc : Real.Covers q s) (l : Z.I → F → Z.B)
include hs hq hc
theorem _root_.FinPlace.ScaledModel.at_of_win
    (hl : ∀ᶠ i in Z.u, Nat.Labels (Z.lab i) q <| l i)
    {W : Ultrafilter.Series.World Z.series} {x}
    (hx : W.Has (Z.win I .id 0 <| Real.rise 0 t s) fun j ω => Z.red j <| l j.1 <| x j ω) :
    W.At (Real.coneUp t) x := by
  have h :=
    Ultrafilter.Series.World.has_tap.mp
      (hx.mono (FinPlace.ScaledModel.tap_le_win hs.window_rise.infer2.toRadial))
  simp at h
  have hi :
    ∀ᶠ j in Z.U,
      ∀ w w', Z.red j (l j.1 (x j w)) = Z.red j (l j.1 (x j w')) → x j w = x j w' :=
    hl.mono fun j h =>
      h.sep_code.mono fun i hi ω ω' e => by
        by_contra!
        have := hi this
        simp_all [Nat.Primes.LocalModel.saturationCode]
  have :=
    Ultrafilter.Series.Read.le_iff.mp
      (by
        let ⟨l₀, d, ⟨_, _, hd⟩⟩ := hs.compactRange
        let A := d + 1
        have hA : 0 < A := by linarith
        have hq' : 1 < (q : ℝ)
        obtain ⟨n, hn, rfl⟩ := hq
        exact_mod_cast v.resPrime.prop.one_lt.one_lt_pow₀ hn.ne'
        have :
          Z.u.readPack
              (fun i =>
                (_ :
                  Ultrafilter.Series.Read (Z.lab i).series fun _ => Cone.Sector.atom I F)) =
            t.coneUp.readTap _ :=
          Ultrafilter.Series.Read.pack_eq_mk (p := fun i =>
            Ultrafilter.Series.ProbeRequest.tap (Function.const _ _) fun _ => id) _
            (.of_forall fun _ => rfl)
        rw [FinPlace.ScaledModel.Zooming.win, ←
          Ultrafilter.Series.Read.pack_read (f := fun i j x => Z.red (i, j) (l i x)) _
            (.of_forall fun _ => .of_forall fun _ => Cone.Env.typed_atom),
          this.symm, Ultrafilter.Series.Read.le_iff_ub_zero, ←
          (by
            rw [Ultrafilter.Asymptotic.pack_const,
              Ultrafilter.Asymptotic.mk_eq_const.mpr <| by
                simpa using
                  tendsto_const_nhds.div_atTop Z.tendsto_b (a := A).const_mul _ |>.mul_const _,
              map_zero, map_zero] :
            (Z.u.asymptoticPack _ fun i =>
                Ultrafilter.asymptoticConst _ <| (Nat.card F - 1) * _ * max 0 t) =
              0)]
        exact Ultrafilter.Series.Read.ub_pack <| hl.mono fun i hi => by
          apply
            Nat.Labels.saturationBound hi (hq.imp fun _ h => h.2) (hs.dilate (Z.b_pos i)) <|
              hA.div_pos <| Z.b_pos i
          intro r this
          have := (div_le_iff₀' (Z.b_pos i)).mp this
          let ⟨n, hn⟩ := hc _ (hA.trans_le this)
          have : n ≤ 0
          by_contra!
          nlinarith [hd hn |>.2, one_le_zpow₀ hq'.le this.le]
          obtain ⟨n, rfl⟩ : ∃ j : ℕ, n = -j := ⟨n.natAbs, by omega⟩
          simp at hn
          grind : Plane.readTap .. ≤ (Z.win I .id 0 <| Real.rise 0 t s).read _)
  simp_all [Ultrafilter.Series.World.sees_tap, Filter.Eventually.worldSees_read,
    Ultrafilter.Series.World.assigns_atom, h.1.of_factors, h.2.of_factors]
end
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {Z : v.ScaledModel κ} [Z.WindowLaws]
section
variable {W : Z.series.World} {I : Cone.Sector} {c : Beal.Cut} {S T : Profile.Shape}
  {a t : ℝ} {f g : FnR ℝ}
def _root_.FinPlace.ScaledModel.view_full : Z.view I.cutFull S a f = Z.win I S a f :=
  Cone.Sector.Probe.focus_self.infer2
section
variable (hf : a.Radial f) (hg : a.Radial g)
include hf hg
lemma _root_.FinPlace.ScaledModel.win_mono (h : (∀ r, 0 < r → f r ≤ g r)) : Z.win I S a f
    ≤ Z.win I S a g := FinPlace.ScaledModel.win_mono_ae hf hg le_rfl
    <| Profile.logHaar_ae_pos.mono h
lemma _root_.FinPlace.ScaledModel.win_congr (h : ∀ r, 0 < r → f r = g r) :
    Z.win I S a f = Z.win I S a g := by
  apply le_antisymm <;> apply FinPlace.ScaledModel.win_mono <;> grind
end
lemma _root_.FinPlace.ScaledModel.tap_le_win_zero :
    Real.Radial 0 f → Plane.probeTap 0 ≤ Z.win I S 0 f := fun h =>
  Cone.up_zero ▸ FinPlace.ScaledModel.tap_le_win h
lemma _root_.FinPlace.ScaledModel.win_le_tap :
    a.Radial f → (∀ r, 0 < r → f r ≤ t) → Z.win I S a f ≤ t.coneUp.probeTap := fun hf h =>
  Trans.trans
    (FinPlace.ScaledModel.win_mono_ae hf Real.radialConst.infer1 ((hf.le one_pos).trans (by grind))
      (Profile.logHaar_ae_pos.mono h))
    FinPlace.ScaledModel.win_const.le
lemma _root_.FinPlace.ScaledModel.view_const : Z.view c S a a = a.coneUp.probeTap := by
  rw [FinPlace.ScaledModel.view, FinPlace.ScaledModel.win_const, c.le.focus_tap]
def _root_.FinPlace.ScaledModel.view_res : (Z.view c S a f).res c.J = Z.win c.J S a f :=
  c.le.res_focus.infer2
section
variable (hf : a.Radial f) {x d}
include hf
lemma _root_.FinPlace.ScaledModel.tap_le_view : a.coneUp.probeTap ≤ Z.view c S a f :=
  c.le.focus_tap.infer1 |>.ge.trans <| c.le.focus_mono (FinPlace.ScaledModel.tap_le_win hf)
lemma _root_.FinPlace.ScaledModel.view_le_win : Z.view c S a f ≤ Z.win c.I S a f :=
  (c.le.focus_le_iff (FinPlace.ScaledModel.tap_le_win hf)).mpr
    (FinPlace.ScaledModel.win_res hf c.le).ge
lemma _root_.FinPlace.ScaledModel.view_mono (hg : a.Radial g) (h : (∀ r, 0 < r → f r ≤ g r)) :
    Z.view c S a f ≤ Z.view c S a g := c.le.focus_mono (FinPlace.ScaledModel.win_mono hf hg h)
lemma _root_.FinPlace.ScaledModel.view_congr :
    a.Radial g → (∀ r, 0 < r → f r = g r) → Z.view c S a f = Z.view c S a g := by
  grind [FinPlace.ScaledModel.view, FinPlace.ScaledModel.win_congr]
lemma _root_.FinPlace.ScaledModel.view_sup (hg : a.Radial g) : Z.view c S a f ⊔ Z.view c S a g =
        Z.view c S a fun r => Max.max (f r) <| g r := by
  simp only [FinPlace.ScaledModel.view, ← Cone.Sector.Probe.focus_sup _ _ _ c.le,
      FinPlace.ScaledModel.win_sup hf hg]
lemma _root_.FinPlace.ScaledModel.view_pull_scale :
    Z.Val x d →
      (Z.view c S a f).pull a.coneUp (S.scale <| x ·) =
        Z.view c S a fun r => Max.max a <| f r - d / r := by
  let (l : _ → _) := Z.u.probePack fun i => Z.zoomingFrame i c.J S a (a.bend (l i) f)
  have auxLemma {k l} (hk : ∀ᶠ i in Z.u, 0 ≤ k i) (hl : ∀ᶠ i in Z.u, 0 ≤ l i)
    (ht : Filter.Tendsto k Z.u <| nhds d) (ht' : Filter.Tendsto l Z.u <| nhds d) :
    this k ≤ this l
  let ⟨m, hm, hfm⟩ := hf.lower
  let g := Set.Ici m |>.indicator (·⁻¹)
  have hg := measurableSet_Ici.integrable_indicator_iff.mpr hm.logHaar_integrableOn_Ici_inv
  let e := fun i => |l i - k i| * ∫ r, g r ∂Z.zooming_ν i c.J S
  rw [Cone.Sector.Probe.defect_le_zero.symm, Cone.Sector.Probe.defect_pack, ←
    (by
      grind [Ultrafilter.Asymptotic.pack_const,
        Ultrafilter.Asymptotic.mk_eq_const.mpr <| by
            simpa using ht'.sub ht |>.abs.mul (Z.tendsto_ν c.J S hg)] :
      Ultrafilter.asymptoticPack Z.u _ (Ultrafilter.asymptoticConst.infer1 <| e ·) = 0)]
  apply Filter.EventuallyLE.asymptoticPack_mono
  filter_upwards [hk, hl] with i hk hl
  have h₁ := hf.radial_bend le_rfl hk
  have := hf.radial_bend le_rfl hl
  unfold e
  simp [Real.Radial.raster_defect (Z.zoomingRadial h₁ i) (Z.zoomingRadial this i),
    MeasureTheory.integral_const_mul.infer2.symm]
  trans Function.gCost (Z.zooming_ν i c.J S) (a.bend (k i) f) (a.bend (l i) f)
  simp [Function.gCost, ← FinPlace.ScaledModel.Zooming.map,
    (LT.lt.mul_me (Z.b_pos i)).integral_map]
  apply
    MeasureTheory.Measure.integral_le _ (h₁.cost_int _ this) <|
      by
      let := Fintype.ofFinite S.D
      simp [Nat.Primes.LocalModel.μShape]
      exact
        MeasureTheory.integrable_finsetSum_measure.mpr fun _ _ =>
          hg.mono_measure ((Z.lab i).bose.μ_le_logHaar _ _) |>.const_mul _
  intro r hr
  unfold g Real.bend
  by_cases h : r ∈ Set.Ici m
  rw [h.indicator_of_mem]
  apply max_le ((max_sub_max_le_max ..).trans _) (by positivity)
  rw [sub_self, sub_sub_sub_cancel_left, sub_div.infer3.symm, div_eq_mul_inv.infer2.symm]
  exact max_le (by positivity) (div_le_div_of_nonneg_right le_abs_self.infer1 hr.le)
  simp [h.indicator_of_notMem, hfm r hr <| not_le.mp h, sub_le_self _ (hk.div_nonneg hr.le)]
  intro hc
  have hd := hc.nonneg
  let ⟨x, ⟨hx, hc, ht⟩⟩ := hc
  let k i := -Real.log ((Z.lab i).av (x i))
  have hk : ∀ᶠ i in Z.u, (Z.lab i).Score (x i) (k i)
  exact hx.mono fun i hi => ⟨hi.1, by simp [k, Real.exp_log ((Z.lab i).av.pos hi.2)]⟩
  have := hk.mono fun i hi => mul_nonneg (Z.b_pos i).le hi.nonneg
  unfold FinPlace.ScaledModel.view
  rw [Cone.Sector.Probe.pull_focus.infer2 _ c.le, FinPlace.ScaledModel.Zooming.pull]
  congr 1
  apply
    Eq.trans.infer1 <|
      le_antisymm (auxLemma this hd ht tendsto_const_nhds) <|
        auxLemma hd this tendsto_const_nhds ht
  apply Cone.Sector.Probe.pack_congr
  filter_upwards [hk, Beal.eventually_tensor.mp hc] with i hk hi
  unfold FinPlace.ScaledModel.zoomingFrame
  rw [(by
      funext
      unfold FinPlace.ScaledModel.phys Real.bend
      rw [(mul_div_mul_left _ _) (Z.b_pos i)] :
      FinPlace.ScaledModel.phys Z i (Real.bend a _ f) = Real.bend a _ _),
    ← le_rfl.raster_pull (Z.zoomingRadial hf i) hk]
  apply Cone.Sector.Probe.ext
  intros
  simp [Ultrafilter.Series.World.has_pull]
  intro
  constructor <;> exact fun h => h.congr (hi.mono (by grind))
lemma _root_.FinPlace.ScaledModel.view_pull_unary_le {m n} (g : Profile.Shape.Unary m n ..) (hm :
    0 < m) (hn : 0 < n) : (Z.view c T a f |>.pull a.coneUp fun _ => g.f) ≤
          Z.view c S a (f <| n / m * ·) := Cone.Sector.Probe.pull_focus.infer2.infer1
              c.le |>.trans_le
      <| c.le.focus_mono (by
              rw [FinPlace.ScaledModel.Zooming.pull]
              refine Cone.Sector.Probe.pack_mono <| .of_forall fun i => ?_
              simpa [mul_left_comm] using hm.raster_pull_unary_le hn (Z.zoomingRadial hf i) g)
lemma _root_.Real.Radial.has_view_of_range (hx : Z.Val x d)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ d) {y : W.Val fun j => _} (hy : W.Typed c.I y) (hy' :
        W.At a.coneUp y) (hr : (∀ᶠ j in Z.U, ∀ ω, y j ω ∈ Set.range (S.scale (x j)))) : W.Has
        (Z.view c S a f) y := by
            refine
              (Ultrafilter.Series.World.has_pull.mp <|
                      Ultrafilter.Series.World.Has.mono ?_
                        (FinPlace.ScaledModel.view_pull_scale hf hx).le).2.congr
                (hr.mono fun _ hj => funext fun _ => Function.invFun_eq <| by solve_by_elim)
            rw [FinPlace.ScaledModel.view_congr (hf.tilt hx.nonneg) a.radialConst fun r hr =>
                max_eq_left (sub_le_comm.mpr (hr.le_div_iff₀'.mpr (by solve_by_elim))),
              FinPlace.ScaledModel.view_const]
            exact Ultrafilter.Series.World.has_tap.mpr ⟨hy.map.infer1, hy'.map
                fun ξ₁ => Function.invFun (S.scale (x ξ₁))⟩
lemma _root_.Real.Radial.has_view_of_dvd (hx : Z.Val x d) (he : ∀ r, 0 < r → r * (f r - a) ≤ d)
    {y} :
    W.Typed c.I y →
      W.At a.coneUp y → (∀ᶠ j in Z.U, ∀ ω, x j ∣ y j ω) → W.Has (Z.view c .id a f) y :=
  fun hy hy' hr =>
  hf.has_view_of_range hx he hy hy' (hr.mono fun _ hj ω => hj.infer1.imp (by solve_by_elim))
lemma _root_.MeasureTheory.Integrable.view_len_sub (hg : a.Radial g) (hi :
    Profile.logHaar.Integrable (fun r => f r - g r)) : (Z.view c S a f).len - (Z.view c S a g).len =
          Z.U.asymptoticConst (Nat.card S.D * c.J.mass * ∫ r, f r - g r ∂Profile.logHaar) := by
  rw [sub_sub_sub_cancel_right.infer3.symm, ← Cone.Sector.Probe.cap, ←
      Cone.Sector.Probe.cap,
  FinPlace.ScaledModel.view, FinPlace.ScaledModel.view, c.le.cap_focus, c.le.cap_focus,
  Cone.Sector.Probe.cap, Cone.Sector.Probe.cap, sub_sub_sub_cancel_right,
  FinPlace.ScaledModel.win_len_sub hf hg hi]
lemma _root_.FinPlace.ScaledModel.view_defect (hg : a.Radial g) (hi : Profile.logHaar.Integrable
    (fun r => (Max.max (f r - g r)) 0)) : (Z.view c S a f).defect ((Z.view c S a) g) =
          Z.U.asymptoticConst
            (Nat.card S.D * c.J.mass * ∫ r, Max.max (f r - g r) 0 ∂Profile.logHaar) := by
  rw [(by grind : (fun r => _) = fun r => max (f r) (g r) - g r)] at hi ⊢
  rw [Cone.Sector.Probe.defect, FinPlace.ScaledModel.view_sup hf hg,
    hi.view_len_sub (hf.sup hg) hg]
end
lemma _root_.FinPlace.ScaledModel.win_cap (hf : f.Window a) : (Z.win I S a f).cap a.coneUp =
        Z.U.asymptoticConst (Nat.card S.D * I.mass * ∫ r, f r - a ∂Profile.logHaar) := by
  grind [Cone.Sector.Probe.cap, FinPlace.ScaledModel.win_const,
  FinPlace.ScaledModel.win_len_sub hf.toRadial Real.radialConst.infer1 hf.logIntegrable]
lemma _root_.FinPlace.ScaledModel.win_cap_up (D : Band) :
    (Z.win I .id a (D.up a t)).cap a.coneUp =
      Z.U.asymptoticConst (I.mass * D.len * (Max.max a t - a)) :=
  by simp [FinPlace.ScaledModel.win_cap D.window_up.infer2, D.integral_up, mul_assoc]
variable [Bose]
lemma _root_.FinPlace.ScaledModel.realizes_hinge {I t s} (hs : 0 < s) {u : Z.I → Z.B}
    (hu : ∀ᶠ i in Z.u, (Z.lab i).av (u i) = Real.exp (-(s / Z.b i))) {X}
    [FiniteFamily X] {A} {x : ∀ j, X j → Z.B}
    (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j) ∧ ∀ z, x j z ∈ (Z.lab j.1).S j.2) :
    (Z.win I .id 0 (Max.max 0 <| t - s / ·) |>.read fun j z => Z.red j <| x j z :
        Z.series.Read A) |>.Realizes
      fun j => (Cone.PriceModel.legPower _ (u j.1 * x j ·)).atSite t.coneUp := by
  rw [FinPlace.ScaledModel.win_hinge hs, ←
    Ultrafilter.Series.Read.pack_read (A₁ := fun _ _ => A _) (f := fun i k z =>
      Z.red (i, k) (x (i, k) z))]
  simp
  apply
    Ultrafilter.Series.Read.realizes_pack (b := fun i k =>
      Cone.PriceModel.legPower (Z.lab i |>.series.lab k) (u i * x.infer1 ·) |>.atSite _)
  filter_upwards [hu, hx] with i hu hx
  exact Z.lab.infer1.bose.realizes_read_ask hx hu (hs.div_pos (Z.b_pos i))
  filter_upwards [Beal.eventually_tensor.mp hx] with i hx
  filter_upwards [hx]
  tauto
theorem _root_.Beal.profiles : Profiles :=
  by solve_by_elim
end
variable {c a f} {p : ℕ} [Fact p.Prime] {m n} (hf : Real.Radial a f)
include hf
lemma _root_.FinPlace.ScaledModel.view_pull_final :
    (Z.view c (p.wShape (n + 1)) a f |>.pull a.coneUp fun _ => Nat.wittW.final) =
      Z.view c .id a fun ξ₁ => f (((p : ℝ) ^ n)⁻¹ * ξ₁) := by
  have := Fact.out (p := p.Prime).pos
  rw [FinPlace.ScaledModel.view, Cone.Sector.Probe.pull_focus.infer2.infer1 c.le]
  congr 1
  refine (FinPlace.ScaledModel.Zooming.pull Z .id _).trans <| Cone.Sector.Probe.pack_congr
      <| .of_forall fun i => ?_
  simpa [mul_left_comm] using
    Real.Radial.raster_pull_unary (by positivity) one_pos (Z.zoomingRadial hf i) _
      p.reflects_final.infer1
lemma _root_.FinPlace.ScaledModel.view_pull_trunc_le h :
    (Z.view c (Nat.wShape p m) a f).pull (Real.coneUp a) fun _ =>
        LE.le.wTrunc h |>.toAddMonoidHom ≤
      Z.view c (Nat.wShape p n) a f :=
  by simpa using Z.view_pull_unary_le hf (Nat.wittW.trunc_op ..)
lemma _root_.Real.Radial.view_push_trunc_succ (hi : MeasureTheory.Integrable
    (f · - a) Profile.logHaar) : (Z.view c (Nat.wShape p (n + 1)) a f).push fun _ =>
          LE.le.wTrunc n.le_succ |>.toAddMonoidHom =
        Z.view c (Nat.wShape ..) a f := by
  apply
    LE.le.push_eq_of_exact.infer1 (fun _ => Nat.wittW.trunc_surjective.infer1)
      (fun _ => Nat.wittW.exact_final) (FinPlace.ScaledModel.tap_le_view hf)
      (FinPlace.ScaledModel.view_pull_trunc_le hf _)
  have := (Fact.out : p.Prime).pos
  have : 0 < ((p : ℝ) ^ n)⁻¹ := by positivity
  rw [FinPlace.ScaledModel.view_pull_final hf]
  have h {S f} (hf : Real.Radial a f) (hi : Profile.logHaar.Integrable _) :=
    hi.view_len_sub (S := S) (c := c) hf Real.radialConst.infer1
  have hd : a.Radial fun r => f (((p : ℝ) ^ n)⁻¹ * r) := hf.dilate this
  simp_all only [FinPlace.ScaledModel.view_const]
  simp_all [Cone.Sector.Probe.cap,
    h hd <| LT.lt.logHaar_integrable_mul this _ |>.mpr hi,
    LT.lt.logHaar_integral_mul this (f · - a), add_mul]
variable (L : v.ScaledModel κ) {x}
omit hf
lemma _root_.FinPlace.ScaledModel.cp_ne (h : x ≠ 0) i n : L.cp i n x ≠ 0 :=
  L.lab.infer1.av.ne_zero_iff.mp <| by
    rw [L.av_cp]
    positivity
lemma _root_.FinPlace.ScaledModel.val_sec m :
    ‖x‖ ≤ 1 → x ≠ 0 → L.Val (L.sec m x) (κ * -Real.log ‖x‖) := by
  intro hx h
  use (L.cp · m x),
    Filter.Eventually.of_forall fun _ => ⟨L.cp_mem_O.infer2 hx, L.cp_ne h _ _⟩,
    Filter.Eventually.of_forall fun _ => rfl
  simp [L.tendsto_bt.mul_const.infer1.congr, Real.log_rpow <| norm_pos_iff.mpr h, mul_assoc]
end
section
open NumberField
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {ι} {u : Ultrafilter ι} {L : u.Series} {t}
section
variable {K} [Field K] [NumberField K] {c Z} [FiniteNE Z] {A} {g : Z → 𝓞 K} {a b M m}
lemma _root_.Cone.Sector.cap_modO I M [NeZero M] a b :
    (b.coneUp.probeTap : Cone.Sector.Probe L I fun _ => Nat.ModO K M).cap a.coneUp =
      u.asymptoticConst (I.mass * (b - a) * (Module.finrank ℚ K * Real.log M)) := by
  simp [Cone.Sector.Probe.cap, Cone.Sector.Probe.len_tap, Ultrafilter.Asymptotic.mk_const,
    ← map_sub, Nat.ModO.card]
  grind
lemma _root_.Dvd.dvd.tapMod_upgrade_probe (hg : A.Typed c.I g) (hab : a ≤ b) (hM : M ≠ 0)
    (hm : m ∣ M) [NeZero m] {Q : c.J.Probe L _} (h₀ : a.coneUp.probeTap ≤ Q) (h₁ : Q
        ≤ b.coneUp.probeTap) : (c.tapMod b M g : L.Read fun _ => A).UB
          (Beal.Cut.tapMod c a M g ⊔ (Q.focus c.I 0).read fun _ z => m.modO (g z))
          (u.asymptoticConst (c.J.mass * (b - a) * (Module.finrank ℚ K * Real.log M)) -
            Q.cap a.coneUp) := by
  let := NeZero.mk hM
  have hk (y : m.ModO K) : M • y = 0
  cases hm
  simp_all
  let f := hk.liftAdd m.modO.toAddMonoidHom
  have hf : Function.Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := y.modO_surjective
    use M.modO x, Nat.ModO.liftAdd_modO.infer3
  have hg : ∀ᶠ i in u.toFilter, A.Typed c.I (M.modO <| g ·) :=
    .of_forall fun _ => hg.post M.modO
  simp [Beal.Cut.tapMod_ne_zero]
  rw [← c.J.cap_modO, show (fun _ z => _) = fun _ z => f (M.modO (g z)) by simp [f]]
  have := hg.probeRead_ub (Plane.probeMask c.J b.coneUp)
      ((Q.pull a.coneUp f).focus c.I 0)
  rw [← h₀.cap_pull_of_surjective (fun _ => f) Q hf, Cone.Sector.Probe.cap,
    Cone.Sector.Probe.cap, sub_sub_sub_cancel_right]
  rw [Plane.probeMask, Cone.Sector.Probe.defect_focus.infer2 _ c.le,
    LE.le.probeDefect_of_ge <|
      Trans.trans h₁.probePull_mono.infer1
        (sup_le_iff.mp <| by
            rw [← Cone.Sector.Probe.pull_raise .., Plane.pull_tap]
            simp_all).1] at this
  refine this.mono le_rfl <| fun W z => ?_
  rw [Ultrafilter.Series.World.sees_sup, hg.worldSees_read, hg.worldSees_read,
    Filter.Eventually.worldSees_read <| by exact hg.mono fun i hi => hi.post.infer1]
  rintro ⟨⟨ha, hx⟩, -, hy⟩
  use ha
  apply
    (Ultrafilter.Series.World.has_sup.mpr
        ⟨hx,
          Ultrafilter.Series.World.has_pull.mpr
            ⟨Ultrafilter.Series.World.has_tap.mpr ⟨hx.typed, ha.zero.map fun _ =>
                M.modO ∘ g⟩,
              hy⟩⟩).mono
  simp [c.le.focus_le_iff (le_sup_of_le_right (Plane.tap_le_pull.infer2 _)),
    Cone.Sector.Probe.res_sup _ _ c.le, Plane.probeMask, c.le.res_focus,
    Cone.Sector.Probe.res_pull.infer2 _ c.le]
  exact fun W z hz => by simp_all [Ultrafilter.Series.World.has_pull]
lemma _root_.Ne.tapMod_grow (hg : A.Typed c.I g) (hab : a ≤ b) (hM : M ≠ 0) :
    (Beal.Cut.tapMod c b M g : Ultrafilter.Series.Read L fun _ => A).UB
            (Beal.Cut.tapMod c a M g)
            (Ultrafilter.asymptoticConst u
              (c.J.mass * (b - a) * (Module.finrank ℚ K * Real.log M))) := by
                let := NeZero.mk hM
                have :=
                  dvd_rfl.tapMod_upgrade_probe (L := L) hg hab hM le_rfl
                    (Cone.Sector.Probe.tap_mono (by simp_all))
                simpa [Cone.Sector.cap_modO, Plane.probeMask, Beal.Cut.tapMod_ne_zero]
end
theorem _root_.LE.le.interp_read_mask {X Y} [FiniteFamily X] {A} [FiniteGroups Y] {I J}
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (hle : J ≤ I) {a b c}
    (h : c = (1 - t) • a + t • b) :
    Ultrafilter.Series.Read.Interp t (Plane.probeMask (I := I) J a |>.read f : L.Read A)
        ((Plane.probeMask (I := I) J b).read f) <|
      Plane.probeMask (I := I) J c |>.read f := by
  let P : J.Probe L Y := Plane.probeTap 0
  let g r := Max.max (r.temp a) (Max.max (r.temp b) (Real.temp r c))
  obtain ⟨M, hM⟩ :=
    CompactIccSpace.isCompact_Icc.image ((by fun_prop) : Continuous g) |>.bddAbove
  have hm r (hr : r ∈ I) := by simpa [g] using hM <| Set.mem_image_of_mem g hr
  have := hf.interp_read_shift (P.focus I (Real.coneUp <| -M)) h
  have aux a b (h : ∀ r ∈ I, r.temp (b + a) ≤ 0) :
    (P.focus I b |>.shift a |>.read f : L.Read A) = ((P.shift a).focus I 0).read f := by
    rw [Cone.Sector.Probe.shift_focus _ _ _ hle]
    exact Ultrafilter.Series.Read.ext fun W x hx => by
      simp only [hf.worldSees_read]
      have := hx.zero.map f
      use fun ⟨_, h⟩ => .intro hx <| h.change_focus hle this, fun ⟨_, h⟩ =>
        .intro hx
          <| h.change_focus hle (Ultrafilter.Series.World.At.cool_on this (hx.typed hf)
              (by simp_all))
  simp_all [P, Plane.probeMask, Cone.Sector.Probe.shift_tap]
theorem _root_.Cone.Env.Typed.interp_tapMod {K X} [Field K] [NumberField K] [FiniteNE X] {A c}
    {f : X → 𝓞 K} (hf : A.Typed c.I f) {d₀ d₁ d m} (h : d = (1 - t) * d₀ + t * d₁) :
    Ultrafilter.Series.Read.Interp t (c.tapMod d₀ m f : L.Read fun _ => A) (c.tapMod d₁ m f) <|
      Beal.Cut.tapMod c d m f := by
  cases m <;> try simp [Beal.Cut.tapMod_ne_zero]
  all_goals
    exact c.le.interp_read_mask (.of_forall fun _ => hf.post.infer1) <| by grind
        [Cone.up_add, Cone.up_mul]
end
  -- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.LE.le.cost_tap_drift {ι u} {L : Ultrafilter.Series u} {X : TyOn ι}
    {A : Cone.Env.Each X} [FiniteFamily X] {t} [Cone.Costs] :
    0 ≤ t →
      (t.coneUp.readTap fun _ => id : Ultrafilter.Series.Read L A).cost =
        u.asymptoticMk fun i => (A i).drift (Real.coneUp t) := fun _ => by
          rw [← zero_add (Ultrafilter.asymptoticMk _ _), ← Ultrafilter.Series.Read.cost_bot (A :=
              A), ←
            (le_bot_iff.mp fun W x hx =>
                W.sees_tap.mpr ⟨hx.assigns, hx.assigns.zero.cool <| by simp_all⟩ :
              (Plane.readTap (-Real.coneUp t) fun _ => id : Ultrafilter.Series.Read L A) = ⊥),
            Plane.realizes_tap.infer2.cost, Plane.realizes_tap.infer2 |>.cost,
            Ultrafilter.Asymptotic.mk_add.infer2.symm]
          simp [← Cone.Costs.cost_shift.infer1 Plane.sep_tap.infer1.add_right.infer1, add_comm]
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ} {L : v.ScaledModel κ}
  {W : L.series.World} {c f a x}
theorem _root_.Sensor.has_piece_iff (hx : W.Typed c.J x) :
    W.Has (L.view c .id a f) x ↔ W.Has (L.win c.J .id a f) x := by
  simp [L.view_res.symm, c.le.has_res, hx]
variable [L.WindowLaws] {u d}
theorem _root_.Real.Radial.has_mul_iff :
    Real.Radial 0 f →
      0 ≤ a →
        L.Val u d →
          W.Typed c.I x →
            W.At a.coneUp x →
              ((W.Has (L.view c .id 0 f) fun k w => u k * x k w) ↔
                (W.shift (-a.coneUp)).Has (L.view c .id 0 (f.sensorListen a d)) x) := by
  intro hf ha hu hx ht
  have : W.At 0 x
  apply ht.cool
  simp_all
  have := L.view_pull_scale (c := c) (S := .id) hf hu
  unfold FinPlace.ScaledModel.view at this
  rw [← Ultrafilter.Series.World.has_shift (W := W.shift.infer1),
    Ultrafilter.Series.World.shift_shift, neg_add_cancel, Ultrafilter.Series.World.shift_zero,
    L.view_shift (hf.radial_listen ha hu.nonneg), zero_add,
    (by grind [Function.sensorListen] : (fun r => _) = fun r => max a <| max 0 <| f r - d / r),
    FinPlace.ScaledModel.view, FinPlace.ScaledModel.view, ←
    FinPlace.ScaledModel.win_raise (hf.tilt hu.nonneg) ha, ←
    c.le.focus_raise _ (a := Real.coneUp 0) (by simp_all), this.symm,
    Ultrafilter.Series.World.has_sup, Ultrafilter.Series.World.has_pull]
  simp_all [Ultrafilter.Series.World.has_tap]
theorem _root_.Real.Radial.has_mul_auto (hf : Real.Radial 0 f) (ha : 0 ≤ a) (hu : L.Val u d) :
    W.Typed c.I x →
            W.At a.coneUp x →
              (∀ r, 0 < r → f.sensorListen a d r = 0) →
                W.Has (L.view c .id 0 f) fun k w => u k * x k w := by
  simp_all [hf.has_mul_iff ha hu,
  L.view_congr (hf.radial_listen ha hu.nonneg) Real.radialConst.infer1, L.view_const,
  Ultrafilter.Series.World.has_tap, Ultrafilter.Series.World.shift_at]
    -- Revised for ShortFLT9, adapted from OpenAI.
section
variable [Bose] {B} [Field B] [CharZero B] {p} (L : Nat.Primes.LocalModel B p) (I b)
def _root_.Sensor.μ_ae_pos :=
  Profile.logHaar_ae_pos.filter_mono (MeasureTheory.ae_mono (L.bose.μ_le_logHaar I b))
theorem _root_.Cone.Sector.integral_ready {f} (hf : Real.Radial 0 f) : MeasureTheory.Integrable f
    (L.μ I b) := by
  simpa using hf.integrable Sensor.μ_ae_pos.infer3 fun _ => L.bose.μ_Ici_lt_top.infer2
end
variable (L : v.ScaledModel κ) {g}
def _root_.FinPlace.ScaledModel.sensorToll I (f : ℝ → ℝ) :=
  L.U.asymptoticMk fun k => ∫ r, f r ∂(L.lab k.1).μ I (L.b k.1)
variable [L.WindowLaws]
theorem _root_.Sensor.len_win I (hf : Real.Radial 0 f) : (L.win I .id 0 f).len
    = L.sensorToll I f := by
  simpa [FinPlace.ScaledModel.sensorToll] using L.win_cap_μ (S := .id) hf
theorem _root_.FinPlace.ScaledModel.slot_defect p (hf : f.Window 0) (hg : g.Window 0) :
    (L.view p .id 0 f).defect ((L.view p .id 0) g) ≤
          L.U.asymptoticConst (p.J.mass * ∫ r, |f r - g r| ∂Profile.logHaar) := by
  have hi := by simpa using hf.logIntegrable.sub' hg.logIntegrable
  have : Profile.logHaar.Integrable fun r => Max.max (f r - _) 0
  fun_prop
  simp [L.view_defect hf.toRadial hg.toRadial this]
  exact mul_le_mul_of_nonneg_left (this.integral_mono hi.abs
      fun _ => by grind) MeasureTheory.measureReal_nonneg
