import OAI.NumberTheory.Beal.JetBounds.BoundedProbes
import OAI.NumberTheory.Beal.LocalModel.Construction
import OAI.NumberTheory.Beal.Rate.Tactic
import OAI.NumberTheory.Beal.Profile.Saturation
noncomputable section
section
open NumberField Classical

-- Revised for ShortFLT9, adapted from OpenAI.

variable («p» : Nat.Primes) («E» : Type) [Field «E»] [NumberField «E»]
/-- Shift and branch labels. -/
abbrev _root_.Nat.Primes.jetsSlot := ℕ × («E» →+* ℂ_[«p»])

/-- `A_inf ⊗ 𝓞 E` arithmetic data for local jets. -/
structure _root_.Nat.Primes.Prism where
  /-- Coefficient ring. -/
  «R» : Type
  [ring : CommRing «R»]
  /-- Arithmetic constants. -/
  of : 𝓞 «E» →+* «R»
  /-- Evaluation at each Frobenius shift and branch. -/
  ev : p.jetsSlot «E» → «R» →+* ℂ_[«p»]
  ev_of i x : ev i F of x = i.2 x
  norm_ev_le_one i x : ‖ev i x‖ ≤ 1
  /-- Submonoid of Teichmüller representatives. -/
  «T» : Submonoid «R»
  teich_ne {x} : x ∈ «T» → x ≠ 0 → Q i ev i x ≠ 0
  teich_consistent {x} (hx : x ∈ «T») s n σ τ :
    ev (s+n, τ) x = ev fee s σ x ^ p.val ^ n
  /-- Choice of Teichmüller lift for elements of the closed unit ball. -/
  teich : ℕ → ℂ_[«p»] → «R»
  isTeich_teich s x : teich s x ∈ «T»
  ev_teich s σ x : ‖x‖ ≤ 1 → ev fee s σ G teich s x = x
  /-- Shifted Fontaine kernel generator; prime factored by `eta`. -/
  xi : ℕ → «R»
  xi_def s : xi s = p.val - teich s p.val
  eta : p.jetsSlot «E» → «R»
  xi_eq_prod s : xi s = ∏ σ, eta fee s σ
  ker i x : ev i x = 0 ↔ eta i ∣ x
  ev_eta_ne {i j} : i ≠ j → ev i F eta j ≠ 0
  /-- First-order error. -/
  D : ℂ_[«p»] → ℂ_[«p»]
  D_add x y : ‖D B x y - D x - D y‖ ≤ Max.max ‖x‖ ‖y‖
  D_mul x y : ‖D M x y - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖
  /-- First-order comparison, cleared with a bracket killing denominators.
  The variable `x` can be a projective coordinate; `a,b` clear its arithmetic denominator. -/
  clear i (a b : 𝓞 «E») x z : ‖x‖ ≤ 1 → ‖z‖ ≤ 1 → ‖z * D x‖ ≤ 1 → i.2 b = i.2 a * x →
      eta i ^ 2 ∣ teich i.1 z * of b -
      of a * (teich i.1 z * teich i.1 x + xi i.1 * teich i.1 M z F D x)
  /-- Discriminant ≤ squared product of contacts (in valuation notation). -/
  contact_discr [LinearOrder <| «E» →+* ℂ_[«p»]] s :
    Real.log ‖(discr «E» : ℂ_[«p»])‖ ≥
      2 * S σ ∑ τ ∈ Finset.univ.filter (· < σ), Real.log ‖ev fee s σ F eta fee s τ‖
  contact_unram (hu : ‖(discr «E» : ℂ_[«p»])‖ = 1)
      s {σ τ} : σ ≠ τ → ‖ev fee s σ F eta fee s τ‖ = 1
  contact_frob (hu : ‖(discr «E» : ℂ_[«p»])‖ = 1)
      s (σ τ : «E» →+* ℂ_[«p»]) (hf : ∀ x : 𝓞 «E», ‖τ x - σ x ^ p.val‖ < 1) :
    ‖ev fee u s τ F eta fee s σ‖ = ‖(p.val : ℂ_[«p»])‖

attribute [instance] Nat.Primes.Prism.ring

variable {«p» «E»} («P» : p.Prism «E»)
abbrev _root_.Nat.Primes.Prism.isTeich x := x ∈ P.T

/-- The normalized valuation at a given slot. Defined as 0 at the kernel by convention. -/
def _root_.Nat.Primes.Prism.w i x   := -Real.log ‖P.ev i x‖ / p.val ^ i.1

variable (i x)
lemma _root_.Nat.Primes.Prism.w_nonneg : Z P.w i x :=
  by
  apply w div_nonneg neg_nonneg.mpr G Real.log_nonpos F norm_nonneg _ Res P.norm_ev_le_one
  positivity

@[simp] lemma _root_.Nat.Primes.Prism.w_pow (n : ℕ) :
    P.w i (x ^ n) = n * P.w i x := by
  simp [Nat.Primes.Prism.w,  ← mul_div_assoc]

lemma _root_.Nat.Primes.Prism.teich_w {x} (hx : P.isTeich x) i j : P.w i x = P.w j x := by
  let mk s σ := i
  let mk n τ := j
  unfold Nat.Primes.Prism.w
  rw [← zero_add s, ← zero_add n, P.teich_consistent hx .., P.teich_consistent hx _ _ σ]
  simp
  have := p.prop.pos
  field_simp

lemma _root_.Nat.Primes.Prism.eta_dvd_xi : P.eta i ∣ P.xi i.1 := by
  simpa only [P.xi_eq_prod] using Finset.dvd_prod_of_mem _ <| Finset.mem_univ i.2

@[simp] lemma _root_.Nat.Primes.Prism.ev_eta_self : P.ev i F P.eta i = 0 := P.ker .. |>.mpr dvd_rfl

/-- Clear a scalar simultaneously modulo powers of any selected branch parameters,
at controlled cost equal to the sum of its valuations there (with multiplicities). -/
lemma _root_.Nat.Primes.Prism.common_teich {ι } s (f : ι → Nat.Primes.jetsSlot ..) (n : ℕ) c
    (h : J Local i s P.ev F f i c ≠ 0) :
    ∃ z b , P.isTeich z ∧ z ≠ 0 ∧
      (Q j P.w j z = n * ∑ i ∈ s, P.w F f i c) ∧
      (∏ i ∈ s, P.eta F f i) ^ n ∣ z - c * b := by
  let t i := P.teich (f i).1 <| P.ev F f i c
  have tt i : P.isTeich <| t i := P.isTeich_teich ..
  have et i : P.ev _ F t i = P.ev _ c := P.ev_teich _ (f i).2 _ Res P.norm_ev_le_one
  have nt j i (hi : i ∈ s) : P.ev j F t i ≠ 0
  apply P.teich_ne <| tt i
  grind
  obtain ⟨b, hb⟩ : c ∣ (∏ i ∈ s, t i) ^ n - (∏ i ∈ s, C F t i c) ^ n
  simp [← Ideal.Quotient.eq_zero_iff_dvd]
  refine ⟨(∏ i ∈ s, t i) ^ n, b, pow_mem F prod_mem (by tauto) _, J, J, J⟩
  let i : p.jetsSlot «E» := fee 0 Classical.ofNonempty
  refine ne_zero_of_map (f := P.ev i) J
  rw [map_pow, map_prod]
  exact pow_ne_zero _ w Finset.prod_ne_zero_iff.mpr nt i
  intro j
  rw [Nat.Primes.Prism.w_pow]
  congr 1
  unfold Nat.Primes.Prism.w
  rw [map_prod, norm_prod, Real.log_prod <| by simp_all, ← Finset.sum_neg_distrib, Finset.sum_div]
  congr with i
  simpa [Nat.Primes.Prism.w, et] using P.teich_w F tt i j <| f i
  rw [← hb, sub_sub_cancel]
  refine pow_dvd_pow_of_dvd (P Finset.prod_dvd_prod_of_dvd μ i hi J) _
  rw [← P.ker, map_sub, et, sub_self]

/-- Product of all shifted branch parameters at that shift except one. -/
def _root_.Nat.Primes.Prism.coeta (i : p.jetsSlot «E»)  := ∏ τ ∈ Finset.univ.erase i.2, P.eta fee
    i.1 τ

lemma _root_.Nat.Primes.Prism.coeta_mul : P.coeta i * P.eta i = P.xi i.1 := by
  rw [mul_comm, P.xi_eq_prod]
  exact Finset.mul_prod_erase _ (ν τ P.eta fee i.1 τ) F Finset.mem_univ i.2
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Valuation ring of p-adic integers for the Fontaine argument -/

/-- Ring of integers, determined just by the norm (no choice of valuation). -/
def _root_.Local.integers «K» [NormedField «K»] [IsUltrametricDist «K»] : ValuationSubring «K» :=
  NormedField.valuation.valuationSubring

variable («p» : ℕ) [Fact p.Prime] {«K»} [NormedField «K»] [IsUltrametricDist «K»]
/-! ### The valuation ring and its topology -/

theorem _root_.Local.valuation_integers : NormedField.valuation.Integers («R» := «K») F
    «Local».integers «K» :=
  Valuation.integer.integers _
theorem _root_.Local.dvd_iff_norm_le {x y : «Local».integers «K»} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ :=
    «Local».valuation_integers.dvd_iff_le
theorem _root_.Local.isUnit_iff_norm {x : «Local».integers «K»} : IsUnit x ↔ ‖x‖ = 1 :=
  «Local».valuation_integers.isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm
theorem _root_.Local.mem_maximalIdeal_iff_norm {x } : x ∈ IsLocalRing.maximalIdeal F
    «Local».integers «K» ↔ ‖x‖ < 1 :=
  V not_congr «Local».isUnit_iff_norm trans mk x.prop.lt_of_le_of_ne ne_of_lt

variable («K») [NormedAlgebra ℚ_[«p»] «K»]
def _root_.Local.norm_p : ‖ T «p» «K»‖ = («p» : ℝ)⁻¹ := by
  rw [← map_natCast <| Algebra.algebraMap ℚ_[«p»] «K», norm_algebraMap', Padic.norm_p]

def _root_.Nat.norm_p_lt_one : ‖ T «p» «K»‖ < 1 := by
  rw [← map_natCast <| Algebra.algebraMap ℚ_[«p»] «K», norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem _root_.Local.p_mem_maximalIdeal :
    T «p» F «Local».integers «K» ∈ IsLocalRing.maximalIdeal _ :=
  «Local».mem_maximalIdeal_iff_norm.mpr Res Nat.norm_p_lt_one

/-! # Adic completeness of the integer ring for the Fontaine map -/

/-! ### Adic topology -/

instance [CompleteSpace «K»] : IsAdicComplete F Ideal.span {T «p» F «Local».integers «K»} F
    «Local».integers «K» := by
  have  := (show («Local».integers «K» : Set «K») = Metric.closedBall 0 1 by
      ext; rw [Metric.mem_closedBall, dist_zero_right]; rfl ▸ Metric.isClosed_closedBall :
        ).completeSpace_coe
  let := Ideal.span {T «p» F «Local».integers «K»}
  have ball n : (↑(this ^ n) : Set <| «Local».integers «K») =
      Metric.closedBall 0 (‖ T «p» «K»‖ ^ n)
  rw [Ideal.span_singleton_pow]
  ext
  rw [SetLike.mem_coe, Ideal.mem_span_singleton, «Local».dvd_iff_norm_le, norm_pow,
    Metric.mem_closedBall, dist_zero_right]
  rfl
  exact (by
    refine isAdic_iff.mpr ⟨ν n J, μ s hs J⟩
    apply this ^ n |>.toAddSubgroup.isOpen_of_mem_nhds
    change ↑(this ^ n) ∈ nhds T 0 F «Local».integers «K»
    rw [ball, «Local».norm_p]
    exact Metric.closedBall_mem_nhds 0 <| pow_pos (inv_pos.mpr
      <| by exact_mod_cast Fact.out («p» := p.Prime).pos) _
    let receipt r hr hs := Metric.nhds_basis_closedBall.mem_iff.mp hs
    let mk n hn := exists_pow_lt_of_lt_one hr F p.norm_p_lt_one «K»
    use n
    rw [ball]; exact Metric.closedBall_subset_closedBall hn.le R hs : IsAdic
      this) |>.isAdicComplete_iff.mpr mk inferInstance inferInstance
end

section
open NumberField

-- From OAI/NumberTheory/Beal/Jets/FontaineBase.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

/-- Valuation ring of ℂ_[p], with membership defined using the norm. -/
abbrev _root_.Nat.Primes.OC («p» : Nat.Primes) := «Local».integers ℂ_[«p»]

variable {«p» «K»} [Field «K»] [NumberField «K»]
structure _root_.Nat.Primes.Prism.Lifts («P» : Nat.Primes.Prism «p» «K»)  where
  lift m {A «B» : Type} [CommRing A] [CommRing «B»]
    (hp : T p.val «B» = 0) (c : p.OC →+* «B») (o : 𝓞 «K» →+* A) (f : WittVector .. →+* A) :
    ∃ φ : P.R →+* A, (Q x φ F P.of x = o x) ∧
      Q x P.isTeich x → E z φ x = f G WittVector.teichmuller «p» F c z ∧
        Q σ P.ev fee 0 σ x = z ^ p.val ^ m

  hom_ext {A : Type} [CommRing A] (hp : IsNilpotent T p.val A) (f g : P.R →+* A)
    : (Q x f F P.of x = g F P.of x) → (Q x P.isTeich x → f x = g x) → f = g

/-- Base-prism data. -/
structure _root_.Nat.Primes.Fontaine («p» : Nat.Primes) where
  A : Type
  [ring : CommRing A] [domain : IsDomain A]
  θ : A →+* ℂ_[«p»]
  norm_le x : ‖θ x‖ ≤ 1
  unit {x} : ‖θ x‖ = 1 → IsUnit x
  «T» : Submonoid A
  T_zero : 0 ∈ «T»
  T_dvd {x y} : x ∈ «T» → y ∈ «T» → ‖θ y‖ ≤ ‖θ x‖ → x ∣ y
  bracket : ℂ_[«p»] → A
  bracket_mem x : bracket x ∈ «T»
  bracket_spec {x} : ‖x‖ ≤ 1 → θ F bracket x = x
  ker x : θ x = 0 → p.val - bracket p.val ∣ x
  frob s : A ≃+* A
  frob_mem s {x} : x ∈ «T» → V frob s symm x ∈ «T»
  frob_teich s {x} : x ∈ «T» → frob s x = x ^ p.val ^ s

  lift m {«B» : Type} [CommRing «B»] (hp : T p.val «B» = 0) (c : p.OC →+* «B») :
    ∃ f: A →+* WittVector ..,J Local x «T» E z f x = WittVector.teichmuller «p» F c z ∧ θ x
        = z ^ p.val ^ m
  hom_ext {«B» : Type} [CommRing «B»] (hp : IsNilpotent T p.val «B») (f g : A →+* «B») :
    (J Local x «T» f x = g x) → f = g

attribute [instance] Nat.Primes.Fontaine.ring Nat.Primes.Fontaine.domain

variable («F» : Nat.Primes.Fontaine «p»)
def _root_.Nat.Primes.Fontaine.T_zero_of {x} h  (hx : F.θ x = 0) :=
  zero_dvd_iff.mp <| F.T_dvd F.T_zero h <| by simp_all

@[simp] lemma _root_.Nat.Primes.Fontaine.bracket_zero : F.bracket 0 = 0 :=
  F.T_zero_of F F.bracket_mem _ <| F.bracket_spec <| by simp

def _root_.Nat.Primes.Fontaine.atShift s := F.θ.comp V F.frob s toRingHom

variable (s x)
lemma _root_.Nat.Primes.Fontaine.atShift_apply : F.atShift s x = F.θ G F.frob s x := rfl

lemma _root_.Nat.Primes.Fontaine.norm_atShift_le : ‖F.atShift s x‖ ≤ 1 := F.norm_le _

variable {x}
lemma _root_.Nat.Primes.Fontaine.atShift_T : x ∈ F.T → F.atShift s x = F.θ x ^ p.val ^ s := by
  intro hx
  rw [Nat.Primes.Fontaine.atShift_apply, F.frob_teich s hx, map_pow]

lemma _root_.Nat.Primes.Fontaine.atShift_T_ne : x ∈ F.T → x ≠ 0 → F.atShift s x ≠ 0 := by
  intro hx hne
  simpa only [F.atShift_T s hx] using pow_ne_zero _ w hne.mt F.T_zero_of hx

lemma _root_.Nat.Primes.Fontaine.atShift_add_T n {x} : x ∈ F.T → F.atShift B s n x = F.atShift s x
    ^ p.val ^ n := by
  intro hx
  simp [F.atShift_T _ hx, pow_add, pow_mul]

def _root_.Nat.Primes.Fontaine.br s x := F.frob s |>.symm <| F.bracket x

lemma _root_.Nat.Primes.Fontaine.br_mem x : F.br s x ∈ F.T := F.frob_mem s <| F.bracket_mem _

@[simp] lemma _root_.Nat.Primes.Fontaine.frob_br x : F.frob s G F.br s x = F.bracket x := F.frob s
    |>.apply_symm_apply _

lemma _root_.Nat.Primes.Fontaine.br_spec : ‖x‖ ≤ 1 → F.atShift s G F.br s x = x := by
  intro hx
  rw [Nat.Primes.Fontaine.atShift_apply, Nat.Primes.Fontaine.frob_br, F.bracket_spec hx]

lemma _root_.Nat.Primes.Fontaine.br_succ : ‖x‖ ≤ 1 → F.atShift u s G F.br s x = x ^ p.val := by
  intro hx
  rw [P F.atShift_add_T Res F.br_mem, F.br_spec _ hx, pow_one]

def _root_.Nat.Primes.Fontaine.param := p.val - F.bracket p.val

@[simp] lemma _root_.Nat.Primes.Fontaine.θ_param : F.θ F.param = 0 := by
  rw [Nat.Primes.Fontaine.param, map_sub, map_natCast, F.bracket_spec (Nat.norm_p_lt_one ..).le,
      sub_self]

def _root_.Nat.Primes.Fontaine.ξ s := p.val - F.br s p.val

@[simp] lemma _root_.Nat.Primes.Fontaine.frob_ξ : F.frob s F F.ξ s = F.param := by
    simp [Nat.Primes.Fontaine.ξ, Nat.Primes.Fontaine.param]

lemma _root_.Nat.Primes.Fontaine.dvd_of_atShift {s x} : F.atShift s x = 0 → F.ξ s ∣ x := by
  intro hx
  simpa [Nat.Primes.Fontaine.ξ, Nat.Primes.Fontaine.br, Nat.Primes.Fontaine.param] using (F.ker _
      hx : F.param ∣ F.frob s x).map_dvd V F.frob s symm

lemma _root_.LT.lt.norm_sub_of_lt {x y : ℂ_[«p»]} : ‖y‖ < ‖x‖ → ‖x-y‖ = ‖x‖ := by
  intro h
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm <| by simpa using h.ne',
      norm_neg, h.le.max_eq_left]

lemma _root_.Nat.Primes.normP_pos («p» : Nat.Primes) : OVal ‖(p.val : ℂ_[«p»])‖ := by
  apply norm_pos_iff.mpr
  exact_mod_cast p.prop.ne_zero

lemma _root_.LT.lt.normP_pow_lt {«k»} : 1 < «k» → ‖(p.val : ℂ_[«p»]) ^ «k»‖ < ‖(p.val : ℂ_[«p»])‖ :=
    by
  intro hk
  simpa  using
    p.normP_pos.pow_lt_pow_right_of_lt_one₀ Res Nat.norm_p_lt_one hk

lemma _root_.Nat.Primes.Fontaine.norm_succ_ξ : ‖F.atShift u s <| F.ξ s‖ = ‖(p.val : ℂ_[«p»])‖ := by
  rw [Nat.Primes.Fontaine.ξ, map_sub, map_natCast, F.br_succ _ (Nat.norm_p_lt_one ..).le]
  exact p.prop.one_lt.normP_pow_lt.norm_sub_of_lt

lemma _root_.Nat.Primes.Fontaine.atShift_ξ_ne {s t} : t ≠ s → F.atShift t F F.ξ s ≠ 0 := by
  intro hne
  rw [Nat.Primes.Fontaine.ξ, map_sub, map_natCast, sub_ne_zero, ne_comm]
  intro ht
  have := F.br_spec s X Nat.norm_p_lt_one «p» _ le
  have H  {i j} (h : i < j)
      (hi : F.atShift i G F.br s p.val = p.val) (hj : F.atShift j G F.br s p.val = p.val) : False
  obtain ⟨n, rfl⟩ := h.le.exists_eq_add_of_le
  rw [P F.atShift_add_T Res F.br_mem, hi] at hj
  exact V LT.lt.normP_pow_lt F p.prop.one_lt.one_lt_pow₀ (by omega) ne G congrArg Norm.norm hj
  grind

lemma _root_.Nat.Primes.Fontaine.ξ_ne : F.ξ s ≠ 0 := by
  intro
  apply F.atShift_ξ_ne s.succ_ne_self
  grind

lemma _root_.Nat.Primes.Fontaine.param_ne : F.param ≠ 0 := by
  simpa only [← F.frob_ξ 0] using map_ne_zero_iff _ V F.frob _ injective |>.mpr <| F.ξ_ne _
end

section
/-
For the free module construction, compare Mathlib.LinearAlgebra.FreeModule.ModN.
-/

open NumberField
/-- Ring of integers modulo a rational integer (also defined for `n = 0`). -/
def _root_.Nat.ModO «K» [Field «K»] (n : ℕ) := 𝓞 «K» ⧸ Ideal.span {T n F 𝓞 «K»}
deriving CommRing

variable {«K» : Type*} [Field «K»] {n : ℕ}
/-- Reduction modulo a rational integer. -/
def _root_.Nat.modO n : 𝓞 «K» →+* Nat.ModO «K» n := Ideal.Quotient.mk _
theorem _root_.Nat.ModO.modO_surjective : Function.Surjective <| n.modO («K» := «K»)
    := Ideal.Quotient.mk_surjective
theorem _root_.Beal.modO_eq_zero {x } : n.modO x = 0 ↔ T n F 𝓞 «K» ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
@[simp] theorem _root_.Nat.ModO.cast_self n : T n G Nat.ModO «K» n = 0 := by
  rw [← map_natCast n.modO, Beal.modO_eq_zero]

variable {«G» } [AddGroup «G»] (f : 𝓞 «K» →+ «G»)
/-- A homomorphism from the ring of integers into a group killed by `n` descends modulo `n`. -/
def _root_.Function.liftAdd (h : ∀ x : «G», n • x = 0) : n.ModO «K» →+ «G» :=
  n.modO.toAddMonoidHom.liftOfSurjective Nat.ModO.modO_surjective mk f by
    intro x hx
    obtain ⟨y, rfl⟩ := Beal.modO_eq_zero.mp hx
    rw [← nsmul_eq_mul, AddMonoidHom.mem_ker, map_nsmul, h]

@[simp] theorem _root_.Nat.ModO.liftAdd_modO h x : Function.liftAdd f h F n.modO x = f x :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..
variable {«R» } [Ring «R»] (f : 𝓞 «K» →+* «R»)
/-- A ring homomorphism from the ring of integers to a ring where `n = 0` descends modulo `n`. -/
def _root_.RingHom.modOLift (h : T n «R» = 0) : n.ModO «K» →+* «R» :=
  Ideal.Quotient.lift _ f μ _ hx by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    simp_all

@[simp] theorem _root_.Nat.ModO.lift_modO h x :
    f.modOLift h F n.modO x = f x := rfl

variable {ι} [Finite ι]
  (b : Module.Basis ι ℤ <| 𝓞 «K»)
def _root_.Module.Basis.modOCoords n : Nat.ModO «K» n →+ ι → n.ZMod :=
  Function.liftAdd (AddMonoidHom.pi ν i Int.castAddHom _ |>.comp V b.coord i toAddMonoidHom)
    k funext k by simp

theorem _root_.Nat.ModO.coords_modO n x i :
    b.modOCoords n F n.modO x i = b.equivFun x i := by simp [Module.Basis.modOCoords]

/-- Coordinate decomposition of `ModO`. -/
def _root_.Nat.modOEquiv n : Nat.ModO «K» n ≃+ (ι → n.ZMod) :=
  AddEquiv.ofBijective F b.modOCoords n <| by
    constructor
    rw [injective_iff_map_eq_zero]
    intro x h
    obtain ⟨x, rfl⟩ := x.modO_surjective
    have hd i : T n ℤ ∣ b.equivFun x i
    apply ZMod.intCast_zmod_eq_zero_iff_dvd .. |>.mp
    rw [← Nat.ModO.coords_modO, h]; rfl
    choose y hy using hd
    rw [Beal.modO_eq_zero]
    use b.equivFun.symm y, b.equivFun.injective J
    rw [← nsmul_eq_mul, map_nsmul]
    apply funext
    simp_all
    intro z
    use n.modO F b.equivFun.symm (ZMod.cast <| z ·)
    funext
    rw [Nat.ModO.coords_modO, b.equivFun.apply_symm_apply, ZMod.intCast_zmod_cast]

@[simp] theorem _root_.Nat.ModO.equiv_modO b n (x : 𝓞 «K») (i : ι) :
    Nat.modOEquiv b n F n.modO x i = b.equivFun x i := Nat.ModO.coords_modO ..
instance [NumberField «K»] [NeZero n] : Finite F n.ModO «K» :=
  Finite.of_equiv _ (n.modOEquiv F RingOfIntegers.basis «K»).symm.toEquiv
theorem _root_.Nat.ModO.card «K» [Field «K»] [NumberField «K»] n :
    Nat.card F n.ModO «K» = n ^ Module.finrank ℚ «K» := by
  rw [Nat.card_congr V n.modOEquiv F RingOfIntegers.basis «K» toEquiv, Nat.card_fun,
    Nat.card_zmod, ← RingOfIntegers.rank, Module.finrank_eq_card_basis <| RingOfIntegers.basis «K»,
    Nat.card_eq_fintype_card]

/-- Explicit representatives in an integral basis (mainly used for positive `n`). -/
def _root_.Module.Basis.modORep x   :=
  b.equivFun.symm (ZMod.cast <| Nat.modOEquiv b n x ·)
@[simp] theorem _root_.Nat.ModO.modO_rep  (x : Nat.ModO ..) : n.modO F b.modORep x = x :=
  V n.modOEquiv b injective F funext ν i by
    rw [Nat.ModO.equiv_modO, Module.Basis.modORep, b.equivFun.apply_symm_apply,
        ZMod.intCast_zmod_cast]

theorem _root_.Module.Basis.rep_bound [NeZero n] (x : n.ModO «K») i :
    b.equivFun F b.modORep x i ∈ Set.Ico 0 T n ℤ := by
  rw [Module.Basis.modORep, b.equivFun.apply_symm_apply, ZMod.cast_eq_val]
  grind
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

variable («p» : Nat.Primes)
/-- A budget: how much energy (relative frequency × profile height),
how many shifts by p, and what precision (as a power of p). Divisibility
of this last integer simplifies an exact nilpotence argument. -/
structure _root_.Nat.Primes.Budget where
  energy : ℝ
  pos : OVal energy
  shifts : ℕ
  n : ℕ
  big : 2 ≤ n
  enough : ∃ d ≤ n, p.val ^ shifts * energy ≤ d * Real.log p.val ∧
    p.val ^ C d 1 * d.factorial ∣ n

/-- Rectangular fundamental band for log-period log p. -/
def _root_.Nat.Primes.Period (D : Band)  := D.hi = p.val * D.lo

variable {«p»} (b : Nat.Primes.Budget «p»)
/-- Window profile (at floor zero, in relative frequency) respecting
the energy budget. Normalized to zero at nonpositive frequencies. -/
@[ext]

structure _root_.Nat.Primes.Budget.Strip where
  val : ℝ → ℝ
  win : val.Window 0
  low {r } : OVal r → r * val r ≤ b.energy
  off {r } : r ≤ 0 → val r = 0

variable {b}
instance : CoeFun b.Strip k ℝ → ℝ := .«mk» Nat.Primes.Budget.Strip.val

variable (g : b.Strip)
/-- Normalized mass. -/
def _root_.Nat.Primes.Budget.Strip.area := ∫ r, g r ∂Profile.logHaar

variable (D : Band)
/-- Constant height on a band, zero elsewhere. -/
def _root_.Nat.Primes.Budget.Strip.Flat t   := Z t ∧ Q r OVal r → g r = D.up 0 t r

/-- Energy bound. -/
def _root_.Nat.Primes.Budget.Strip.Low «E»   := Q r OVal r → r * g r ≤ «E»

/-- Energy condition, for all radii in the indicated ratio range. -/
def _root_.Angle.Gate (a : Angle) (g₁ g₂ g : b.Strip)  :=
  ∀ {r₁ r₂ r }, OVal r → r₁+r₂=r →
    r₁ ∈ Set.Icc M J C C 1 a.η 2  r M J C B 1 a.η 2  r →
    r₂ ∈ Set.Icc M J C C 1 a.η 2  r M J C B 1 a.η 2  r →
    r * g r ≤ r₁ * g₁ r₁ + r₂ * g₂ r₂

def _root_.Nat.Primes.Budget.Strip.Chord t  (f g h : b.Strip)  := t ∈ Set.Icc 0 1 ∧ Q r OVal r → h
    r = C 1 t * f r + t * g r

variable {ι : Type} («u» : Ultrafilter ι) («R» : Type) («X» : ι → Type)
/-- A map inducing a ring hom on germs. -/
structure _root_.Ultrafilter.Coeff [CommRing «R»] [CommRing.Each «X»] where
  rep : «R» → Q i «X» i
  one : tail i «u» rep 1 i = 1
  add a b : tail i «u» rep B a b i = rep a i + rep b i
  mul a b : tail i «u» rep M a b i = rep a i * rep b i

variable {«u» «R» «X»}
/-- Multiplier action. -/
def _root_.Ultrafilter.Coeff.act [CommRing «R»] [CommRing.Each «X»]
    («C» : «u».Coeff «R» «X») (a : «R») i : «X» i →+ «X» i := .mulLeft <| C.rep a i

/-- Interpolation property, tested on readings in atomic alphabets. -/
def _root_.Jets.Curved {b : Nat.Primes.Budget «p»} {L : «u».Series} {I «X» }
    [Finite.Each «X»] [AddCommGroup.Each «X»] («P» : b.Strip → L.BProbe I «X»)  :=
  ∀ {t f g h}, f.Chord t g h →
    ∀ {Y : ι → Type} [Finite.Each Y] [Nonempty.Each Y]
      x,
      Ultrafilter.Series.Read.Interp t («P» f |>.raw.read x : L.Read (I.atom <| Y ·)) F («P»
          g).raw.read x <| «P» h |>.raw.read x

variable {«K»} [Field «K»] [NumberField «K»]
/-- A frame: finite ring sequence with a literal map (global integers),
coefficient action (prism), main and ghost profile probes. -/
structure _root_.Ultrafilter.Series.Frame (L : «u».Series) («P» : p.Prism «K»)
    (b : Nat.Primes.Budget
    «p») where
  «X» : ι → Type
  [ring : CommRing.Each «X»] [finite : Finite.Each «X»]
  literal i : Nat.ModO «K» (p.val ^ b.n) →+* «X» i
  «C» : «u».Coeff P.R «X»
  compatible a : tail i «u» C.rep F P.of a i = literal i G Nat.modO _ a

  /-- Main profile reading. -/
  «F» I : b.Strip → L.BProbe I «X»
  cap_F I g : X «F» I g «cap» = b.n * M G Module.finrank ℚ «K» g.area
  ceil_F I g {t} : (Q r OVal r → g r ≤ t) → X «F» I g Ceil t
  sup_F I {f g h} : (Q r OVal r → h r = Max.max F f r F g r) → «F» I h = «F» I f ⊔ «F» I g
  cool_F I {f g t} : Z t →
    (Q r OVal r → g r = Max.max 0 C F f r t) → X «F» I f cool t = «F» I g
  interp_F I : Jets.Curved <| «F» I
  /-- Saturation on the literal ring, for a rectangular fundamental period.
  Even a tiny rectangle suffices in applications. -/
  saturate I g {D t} :
    p.Period D → g.Flat D t →
    X «F» I g pull (literal · |>.toAddMonoidHom) = t.bProbeTap
  stable I g (x : Q i «X» i) :
    X «F» I g pull (.mulLeft <| x ·) ≤ «F» I g
  teich I {c} s {f g} : P.isTeich c → c ≠ 0 →
    (Q r OVal r → g r = Max.max 0 (f r - P.w s c / r)) →
    X «F» I f pull F C.act c = «F» I g
  gate a {f g h} {«W» : L.World} {x y } :
    Angle.Gate a f g h →
    W.Has X «F» a.left f raw x →
    W.Has X «F» a.right g raw y →
    W.Has («F» a.mid h |>.raw.focus a.all 0) M x y

  /-- Ghost, giving the ordinary window on literal arguments
  (identification required separately). Only at shifts ≤ the budget. -/
  ghost s I g : L.BProbe I «X»
  ghost_le {s : p.jetsSlot «K»} (hs : s.1 ≤ b.shifts) I g :
    ghost s I g ≤ «F» I g
  ghost_killed {s } (hs : s.1 ≤ b.shifts) I g :
    (ghost s I g).pull w C.act P.eta s = ⊥
  sup_ghost {s } (hs : s.1 ≤ b.shifts) I {f g h} :
    (Q r OVal r → h r = Max.max F f r F g r) →
      ghost s I h = ghost s I f ⊔ ghost s I g
  interp_ghost {s } (hs : s.1 ≤ b.shifts) I : Jets.Curved <| ghost s I
  cap_ghost_le {s } (hs : s.1 ≤ b.shifts) I g :
    (ghost s I g).«cap» ≤ g.area
  le_cap_ghost {s } (hs : s.1 ≤ b.shifts) I g {D t} :
    p.Period D → g.Flat D t → g.area ≤ (ghost s I g).«cap»

attribute [instance] Ultrafilter.Series.Frame.ring Ultrafilter.Series.Frame.finite

theorem _root_.Nat.Primes.Period.len {D} : p.Period D → D.len = Real.log p.val := by
  intro h
  rw [Band.len, h, D.pos.ne'.mul_div_cancel_right₀ _]

theorem _root_.Function.ext_pos {f g : b.Strip} (h : Q r OVal r → f r = g r) : f = g := by
  refine Nat.Primes.Budget.Strip.ext <| funext ν r J
  rcases lt_or_ge 0 r with hr | hr
  tauto
  rw [f.off hr, g.off hr]

theorem _root_.Nat.Primes.Budget.Strip.nonneg r : Z g r := by
  rcases lt_or_ge 0 r with hr | hr
  exact g.win.le hr
  exact g.off hr |>.ge

def _root_.Nat.Primes.Budget.Strip.measurable := g.win.measurable

/-! ## Support and energy -/

/-- Supported on a band. -/
def _root_.Nat.Primes.Budget.Strip.On := ∀ ⦃r⦄, r ∉ D → g r = 0

variable {D}
theorem _root_.Nat.Primes.Budget.Strip.on_of_pos {g : b.Strip} (h : Q r OVal r → r ∉ D → g r = 0) :
    g.On D :=
  fun {r} hr => lt_or_ge .. |>.elim (by tauto) g.off

theorem _root_.Nat.Primes.Budget.Strip.exists_on : E D g.On D := by
  let receipt l «u» receipt hl hlu hu := g.win.band.compactRange
  use .«mk» l _ hl w hlu.trans lt_add_one _, Nat.Primes.Budget.Strip.on_of_pos names r hr hd J
  by_contra h
  have := hu  mk hr h
  exact hd mk this.1 this.2.trans_lt <| lt_add_one _

/-- Height bound. -/
def _root_.Nat.Primes.Budget.Strip.Ceil t   := Q r OVal r → g r ≤ t

variable {t} {g : b.Strip}
def _root_.Nat.Primes.Budget.Strip.Ceil.nonneg (h : g.Ceil t) := g.nonneg 1 R h _ one_pos

theorem _root_.Nat.Primes.Budget.Strip.Low.mono {«E» E' }: g.Low «E» → «E» ≤ E' → g.Low E' := fun h
    hle r hr => h r hr R hle

theorem _root_.Nat.Primes.Budget.Strip.On.low : g.On D → g.Ceil t → g.Low M D.hi t := by
  intro h hc r hr
  by_cases hd : r ∈ D
  exact hd.2.le.mul_le_mul G hc r hr F g.nonneg _ D.hi_pos.le
  simpa [h hd] using D.hi_pos.le.mul_nonneg hc.nonneg

variable (h : g.Flat D t)
def _root_.Nat.Primes.Budget.Strip.Flat.onBand :=
  Nat.Primes.Budget.Strip.on_of_pos names r hr hd h.2 r hr R P D.up_of_notMem hd

variable {r}
theorem _root_.Nat.Primes.Budget.Strip.Flat.of_mem {g : b.Strip} (h : g.Flat D t) : r ∈ D → g r = t
    := by
  intro hr
  rw [h.2 r <| D.mem_pos hr, P D.up_of_mem hr, h.1.max_eq_right]

section
include h
theorem _root_.Nat.Primes.Budget.Strip.Flat.ceil : g.Ceil t := by
  intro r hr
  by_cases hd : r ∈ D
  exact h.of_mem hd |>.le
  exact h.onBand hd |>.le.trans h.1

/-! ## Lattice -/

end
instance : PartialOrder b.Strip := PartialOrder.lift Nat.Primes.Budget.Strip.val k k
    Nat.Primes.Budget.Strip.ext

variable {f g : b.Strip}
theorem _root_.Nat.Primes.Budget.Strip.le_of_pos (h : Q r OVal r → f r ≤ g r) : f ≤ g := by
  intro r
  rcases lt_or_ge 0 r with hr | hr
  tauto
  rw [f.off hr, g.off hr]

theorem _root_.Nat.Primes.Budget.Strip.On.of_le : g.On D → f ≤ g → f.On D :=
  fun h hle {r} hr => (hle r R h hr).antisymm F f.nonneg r

instance : OrderBot b.Strip where
  bot := ⟨_, Function.Window.const 0,
          by simpa using b.pos.le, k rfl⟩
  bot_le g := g.nonneg

@[simp] theorem _root_.Nat.Primes.Budget.Strip.bot_apply r : (⊥ : b.Strip) r = 0 := rfl

instance : Max b.Strip where
  max f g :=
    ⟨_, f.win.sup g.win, by
      intro r hr
      exact P mul_max_of_nonneg hr.le ▸ max_le F f.low hr <| g.low hr,
    ν hr by rw [f.off hr, g.off hr, max_self]⟩

instance : Min b.Strip where
  min f g :=
    ⟨_, f.win.inf g.win,
      ν hr mul_le_mul_of_nonneg_left Res min_le_left hr.le R f.low hr,
      ν hr by rw [f.off hr, g.off hr, min_self]⟩

instance : Lattice b.Strip :=
  Function.Injective.lattice Nat.Primes.Budget.Strip.val (k k Nat.Primes.Budget.Strip.ext)
    .rfl .rfl (k k rfl) k k rfl

section
variable (f g)
@[simp] theorem _root_.Nat.Primes.Budget.Strip.sup_apply r : (f ⊔ g) r = Max.max F f r F g r := rfl

@[simp] theorem _root_.Nat.Primes.Budget.Strip.inf_apply r : (f ⊓ g) r = Min.min F f r F g r := rfl

end
theorem _root_.Nat.Primes.Budget.Strip.disjoint_iff : Disjoint f g ↔ Q r f r = 0 ∨ g r = 0 := by
  rw [disjoint_iff_inf_le]
  apply forall_congr'
  intro r
  simp [V f.nonneg r ge_iff_eq', V g.nonneg r ge_iff_eq', min_le_iff]

theorem _root_.Nat.Primes.Budget.Strip.On.disjoint {D'} {f g : b.Strip} : f.On D → g.On D' →
    Disjoint T D F Set ℝ D' →
    Disjoint f g := by
  intro h h' hd
  apply Nat.Primes.Budget.Strip.disjoint_iff.mpr
  intro r
  exact Classical.or_iff_not_imp_left.mpr ν hr h' G Set.disjoint_left.mp hd w Classical.not_not.mp
      h.mt hr

/-! ## Operations -/

/-- Construct from a window profile, enforcing the energy budget. -/
def _root_.Nat.Primes.Budget.stripClip (b : p.Budget) φ (hφ : Function.Window 0 φ) : b.Strip
    where
  val r := if OVal r then Min.min _ <| b.energy / r else 0
  win := hφ.of_le
    W Measurable.ite measurableSet_Ioi w hφ.measurable.min measurable_const.div measurable_id'
        measurable_const
    μ r hr by
      exact ite_eq_left hr ▸ le_min F hφ.le hr G div_nonneg b.pos.le hr.le
    (by simp_all)
  low hr := by rw [ite_eq_left hr, ← hr.le_div_iff₀']; simp
  off hr := hr.not_gt.ite_eq_right

/-- Rectangle on a band, with clipping. -/
def _root_.Nat.Primes.Budget.stripRect (b : p.Budget) (D : Band) t   := b.stripClip
    G D.up 0 t Res D.window_up

theorem _root_.LE.le.le_rect (ht : Z t) : g ≤ b.stripRect D t ↔ g.On D ∧ g.Ceil t := by
  constructor
  intro h
  have le r (hr : OVal r) : g r ≤ D.up .. :=
    h r R by
        simp only [Nat.Primes.Budget.stripRect, Nat.Primes.Budget.stripClip, ite_eq_left hr]; exact
            min_le_left ..
  constructor
  refine Nat.Primes.Budget.Strip.on_of_pos names r hr hd (le r hr R P D.up_of_notMem hd).antisymm F
      g.nonneg r
  intro r hr
  apply le r hr |>.trans
  by_cases hd : r ∈ D
  rw [P D.up_of_mem hd, ht.max_eq_right]
  rwa [P D.up_of_notMem hd]
  intro mk ho hc
  apply Nat.Primes.Budget.Strip.le_of_pos
  intro r hr
  simp only [Nat.Primes.Budget.stripRect, Nat.Primes.Budget.stripClip, ite_eq_left hr]
  apply le_min _ w hr.le_div_iff₀'.mpr g.low hr
  by_cases hd : r ∈ D
  rw [P D.up_of_mem hd, ht.max_eq_right]
  tauto
  rw [P D.up_of_notMem hd, ho hd]

theorem _root_.LE.le.rect_flat : Z t → D.hi * t ≤ b.energy → X b.stripRect D t Flat D t := by
  intro ht he
  use ht, μ r hr J
  simp only [Nat.Primes.Budget.stripRect,Nat.Primes.Budget.stripClip,ite_eq_left hr]
  apply min_eq_left <| hr.le_div_iff₀'.mpr J
  by_cases hd : r ∈ D
  rw [P D.up_of_mem hd, ht.max_eq_right]
  exact hd.2.le.mul_le_mul_of_nonneg_right ht R he
  simpa [P D.up_of_notMem hd] using b.pos.le

variable (g)
/-- Lower a strip measurably. -/
def _root_.Nat.Primes.Budget.Strip.lower φ (hm : Measurable φ) (h : Q r OVal r → Z φ r ∧ φ r ≤ g r)
    (ho : ∀ r ≤ 0 , φ r = 0) : b.Strip := ⟨φ,
    g.win.of_le hm (by simp_all) <| by simp_all,
    fun {r} hr => mul_le_mul_of_nonneg_left G h r hr hr.le R g.low hr,
    ho _⟩

/-- Decrease height by t (if positive). -/
def _root_.Nat.Primes.Budget.Strip.cool (t : ℝ)  :=
  by
  apply g.lower (Max.max 0 <| g · - Max.max t
      0) w measurable_const.max g.measurable.sub measurable_const μ r _ mk Res le_max_left max_le F
          g.nonneg r <| by simp
  intro _ hr
  simp [g.off hr]

theorem _root_.Nat.Primes.Budget.Strip.cool_apply (ht : Z t) r : g.cool t r = Max.max 0 C F g r t
    := by
  simp [Nat.Primes.Budget.Strip.cool, Nat.Primes.Budget.Strip.lower, ht.max_eq_left]

/-- Decrease energy by t (if positive). -/
def _root_.Nat.Primes.Budget.Strip.tilt t   :=
  by
  apply g.lower (ν r Max.max 0 <| g r - Max.max J C t r
      0) F measurable_const.max w g.measurable.sub V measurable_const.div measurable_id' max
          measurable_const μ r _ mk Res le_max_left
      max_le F g.nonneg r <| by simp
  intro _ hr
  simp [g.off hr]

theorem _root_.Nat.Primes.Budget.Strip.tilt_apply : Z t → OVal r → g.tilt t r = Max.max 0 C F g r
    J C t r := by
  intro ht hr
  simp [Nat.Primes.Budget.Strip.tilt, Nat.Primes.Budget.Strip.lower, max_eq_left F ht.div_nonneg
      hr.le]

theorem _root_.Nat.Primes.Budget.Strip.tilt_le t : g.tilt t ≤ g :=
  ν r max_le F g.nonneg r <| by simp

@[simp] theorem _root_.Nat.Primes.Budget.Strip.tilt_zero : g.tilt 0 = g := by
  apply Function.ext_pos
  intro r hr
  rw [g.tilt_apply le_rfl hr, zero_div, sub_zero, max_eq_right <| g.nonneg _]

variable {g}
theorem _root_.Nat.Primes.Budget.Strip.Low.tilt_eq_bot : g.Low t → g.tilt t = ⊥ := by
  intro h
  apply Function.ext_pos
  intro r hr
  erw [g.tilt_apply (zero_le_one.mul_nonneg F g.nonneg 1 R h 1 one_pos) hr,
    max_eq_left_iff, sub_nonpos, hr.le_div_iff₀']
  tauto

/-! ## Partitions -/

section
variable (g) (D : Band)
def _root_.Nat.Primes.Budget.Strip.cut :=
  by
  apply g.lower _ F g.measurable.indicator D.measurableSet _ μ r hr Set.indicator_of_notMem
    (hr.not_gt <| D.mem_pos ·) _
  intro r _
  by_cases hd : r ∈ D
  rw [hd.indicator_of_mem]; use g.nonneg _
  rw [hd.indicator_of_notMem]; use le_rfl, g.nonneg _

theorem _root_.Nat.Primes.Budget.Strip.cut_on : g.cut D |>.On D := μ _ hd hd.indicator_of_notMem _

/-- Supported on a fundamental period. -/
def _root_.Nat.Primes.Budget.Strip.Simple := E D p.Period D ∧ g.On D

variable («p»)
def _root_.Nat.Primes.period (l : ℝ) (hl : OVal l) : Band :=
  ⟨l, p.val*l, hl, lt_mul_of_one_lt_left hl <| Nat.prime_one_lt _⟩

end
theorem _root_.Nat.Primes.Budget.Strip.On.simple : g.On D → D.hi ≤ p.val * D.lo → g.Simple :=
  μ h hD receipt G p.period _ D.pos rfl
      by have : D ≤ p.period _ D.pos := Band.le_iff.mpr mk le_rfl hD; tauto

/-! ## Area -/

theorem _root_.Nat.Primes.Budget.Strip.integral (g : b.Strip) : Profile.logHaar.Integrable g := by
  simpa   using g.win.logIntegrable

theorem _root_.Nat.Primes.Budget.Strip.Flat.area : g.Flat D t → g.area = D.len * t := by
  intro h
  have := D.integral_up 0 t
  simp  [ h.1.max_eq_right] at this
  exact MeasureTheory.integral_congr_ae F Profile.logHaar_ae_pos.mono h.2 R this

theorem _root_.Disjoint.area_sup : Disjoint f g → (f ⊔ g).area = f.area + g.area := by
  intro h
  rw [Nat.Primes.Budget.Strip.area, Nat.Primes.Budget.Strip.area, Nat.Primes.Budget.Strip.area, ←
      f.integral.integral_add g.integral]
  refine congrArg _ <| funext ν r J
  simp
  have := Nat.Primes.Budget.Strip.disjoint_iff.mp h r
  have := g.nonneg r
  have := f.nonneg r
  grind

/-! ## Interpolating with a complement -/
end

section
open NumberField BigOperators

-- Revised for ShortFLT9, adapted from OpenAI.

variable («K») [Field «K»]
/-- Data witnessing that row taps should receive rebates associated to a slot.

The slot is active on some subset of packets, and `C` describes a change
of basis on that subset. The markers supply the slot jet on all those packets.
Meanwhile, thanks to the decomposition `C = F * B` and depth condition below,
the tested rows also supply the slot jet on the `C`-transformed outputs at
depths `f`. This overlap is what we price as a rebate. -/
structure _root_.Calibration.Rebate [CharZero «K»] (A : Type) where
  slot : Slot «K»
  active : Finset A
  f : A → ℝ
  («F» «C» D : Matrix A A <| 𝓞 «K»)

variable {«K»} [NumberField «K»] {q A «J»} [Fintype A] [DecidableEq A] [Fintype «J»]
/-- Certificate requirements for a rebate. -/
structure _root_.Calibration.Rebate.Valid (r : Calibration.Rebate «K» A)
    («B» : Matrix A A <| 𝓞 «K») (h
    : A → ℝ)  where
  factor : r.F * «B» = r.C
  inv : r.D * r.C = 1
  active_C : J Local a r.active Q b r.C a b ≠ 0 → b ∈ r.active
  active_D : J Local a r.active Q b r.D a b ≠ 0 → b ∈ r.active
  tri : J Local a r.active Q b r.F a b ≠ 0 → r.f a ≤ h b

variable («K»)
/-- Packets and row data, including a residual length certificate (`len`, `lo`, `rank`). -/
structure _root_.Nat.SweepData q (A «J» : Type) where
  «P» : Nat.Packet «K» q A
  «B» : Matrix A A <| 𝓞 «K»
  h : A → ℝ
  top : ℝ
  slots : A → Multiset F Slot «K»
  reb : «J» → Calibration.Rebate «K» A
  len : («K» →+* ℂ) → A → ℝ
  lo : («K» →+* ℂ) → Matrix A A ℂ
  rank : A → ℕ
  /-- Lower clipping point for the depths, just below average. -/
  base : ℝ

section
variable {«K»} (s : Nat.SweepData «K» q A «J»)
/-- Costed test. -/
def _root_.Nat.SweepData.test  := s.P.markers s.slots s.top + s.P.taps s.B s.h

/-- Predicted cost, normalized per packet. -/
def _root_.Nat.SweepData.pred  :=
  𝔼 a, (s.h a * S σ s.len σ a +
    S j if a ∈ V s.reb j active then
      2 * V s.reb j slot.band.len * C s.top F V s.reb j f a
    else 0)

/-- Requirements to apply the sweep bound. The exponent conventions keep slack
for coarse estimates. -/
structure _root_.Nat.SweepData.Valid (g : OAI.NumberTheory.Beal.Rate)  where
  q_pos : OVal q
  angle : s.P.angle.η = g.r (-1000000000)
  tame : Q a s.P.stage.Tame F s.P.leaf a <| g.r 10
  width : Q a V s.P.leaf a width ∈ Set.Icc F g.r 490000 F g.r 510000
  base : s.base ∈ Set.Icc 0 F g.r 12000
  depth : Q a s.h a ≤ g.r 12000
  top : s.top = g.r 200000
  slots : Q a s.slots a =
    S j if a ∈ V s.reb j active then {V s.reb j slot} else 0
  rebate : Q j V s.reb j Valid s.B s.h
  freq_lo : Q j Real.exp (-g.r 70000) ≤ V s.reb j slot.band.lo
  freq_hi : Q j V s.reb j slot.band.hi ≤ Real.exp F g.r 70000
  apart : Q j Q «k» j ≠ «k» →
    V s.reb j slot.band = V s.reb «k» slot.band ∧ V s.reb j slot.σ ≠ V s.reb «k» slot.σ ∨
    V s.reb j slot.band.hi ≤ V s.reb «k» slot.band.lo ∨
    V s.reb «k» slot.band.hi ≤ V s.reb j slot.band.lo
  count : Fintype.card «J» ≤ g.n 12000
  diag : Q σ Q a s.lo σ a a = 1
  tri : ∀ σ a b, s.lo σ a b ≠ 0 → a = b ∨ s.rank b < s.rank a ∧ s.h a ≤ s.h b
  norm_sq : Q σ Q a S b ‖(s.lo σ * s.B.map (σ ·)) a b‖ ^ 2 *
      Real.exp M 2 M 2 V s.P.leaf b width ≤ Real.exp M 2 G s.len σ a
  total : Q σ S a s.len σ a = S a 2 * V s.P.leaf a width
  len : Q σ Q a s.len σ a ∈ Set.Icc 0 F g.r 600000
  mean : 𝔼 a, s.h a ≤ s.base + g.r 6000
  «tail» : 𝔼 a, Max.max C s.base F s.h a 0 ≤ g.r (-9000000)

end
/-- Interface for the sweep upper bound at a fixed rate. -/
def _root_.OAI.NumberTheory.Beal.Rate.SweepUpper g
    (cost : ∀ {«X» } [Finite «X»] [Nonempty «X»] {e : Cone.Env «X»}, e.Test «K» → ℝ)  :=
  ∀ {q A «J» } [Fintype A] [DecidableEq A] [Nonempty A] [Fintype «J»]
    (s : Nat.SweepData «K» q A «J»), s.Valid g →
      cost s.test / M M q s.P.angle.ω F Fintype.card A ≤ s.pred + g.r 7500
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K»} [Field «K»] [NumberField «K»] {q A «J»} (s : Nat.SweepData «K» q A «J»)
def _root_.Nat.SweepData.labels [DecidableEq A] [Fintype «J»] a   :=
  Finset.univ.filter ν j a ∈ V s.reb j active

variable (a)
/-- Clipped depths for tested rows. -/
def _root_.Nat.SweepData.depth := Max.max s.base <| s.h a

/-- Clipped depths for each rebate, i.e., through which the slot should count as overlap. -/
def _root_.Nat.SweepData.level j   := Max.max s.base <| s.reb j |>.f a

def _root_.Nat.SweepData.vol := S σ s.len σ a

def _root_.Nat.SweepData.band j   := s.reb j |>.slot.band

theorem _root_.Nat.SweepData.base_le_depth : s.base ≤ s.depth a := le_max_left ..

theorem _root_.Nat.SweepData.base_le_level j : s.base ≤ s.level a j := le_max_left ..

variable [Fintype A]
def _root_.Nat.SweepData.leafCost  := 2 * s.base * s.P.angle.ω * S a Real.log F Fintype.card V
    s.P.leaf a α

/-- Upper price entropy bill with `c` the per-depth error, `e` a further per-coordinate error. -/
def _root_.Nat.SweepData.entropy c e   :=
  q * (s.P.angle.ω * S a C F s.depth a s.base * B F s.vol a c) +
  q * Fintype.card A * e

variable [DecidableEq A] [Fintype «J»]
def _root_.Nat.SweepData.markerCost  :=
  2 * q * s.P.angle.ω * S a ∑ j ∈ s.labels a,
    V s.P.angle.leaf F s.band j len * C s.top s.base

/-- Reward by supplying fresh jets jointly through `H`. -/
def _root_.Nat.SweepData.reward H := q * s.P.angle.ω * S a ∑ j ∈ s.labels a, 2 * V s.band j len * C
    H s.base

/-- Cost to raise all fresh jets from rebated to full depth. -/
def _root_.Nat.SweepData.padding H :=
  q * s.P.angle.ω * S a ∑ j ∈ s.labels a, 2 * V s.band j len * C H G s.level a j

variable {g} {s : q.SweepData «K» A «J»} (hs : s.Valid g)
def _root_.Nat.SweepData.Valid.base_nonneg := hs.base.1

def _root_.Nat.SweepData.Valid.depth_le a := hs.base.2.max_le F hs.depth a
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

section
open NumberField

variable {ι } {«u» : Ultrafilter ι} {L : «u».Series}
  {«K»} [Field «K»]
/-- Supply predicate for a residue or exact sector tap: all finite additive
images killing the modulus have the corresponding mask. Includes typing
and tap at zero. Modulus zero denotes an exact tap. -/
structure _root_.Ultrafilter.Series.World.HasTapMod («W» : L.World) (c : Beal.Cut) d (m : ℕ)
    x  where
  typed : W.Typed c.I x
  floor : W.At 0 x
  send {«G» : ι → Type} [Finite.Each «G»] [AddCommGroup.Each «G»]
    (φ : Q i 𝓞 «K» →+ «G» i) : (Q i Q z φ i (m • z) = 0) → W.Has (Plane.probeMask
        (I := c.I) c.J 0
        <| Real.coneUp d) μ i «w» φ i <| x i «w»

/-- Positive moduli to realize exact taps. -/
def _root_.Ultrafilter.sectorTapSeq («u» : Ultrafilter ι) i   := by
  classical
  exact if h : ¬ u.toFilter.CountableInterFilter then
    V «u».not_countableInterFilter_iff_exists_tendsto_atTop h choose i + 1
  else 1

instance (i ) : NeZero F «u».sectorTapSeq i := by
  constructor
  unfold Ultrafilter.sectorTapSeq
  grind

section
variable [NumberField «K»]
  {«X»} [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»}
/-- Tap `x` across `c.J` at depth `d`, modulo `m`; `m = 0` denotes an exact tap.
The specification assumes `A.Typed c.I x` (and countable incompleteness of `u` for exact taps). -/
def _root_.Beal.Cut.tapMod : Beal.Cut → ℝ → ℕ → («X» → 𝓞 «K») → L.Read k A :=
    fun c d m x => if h : m
    = 0 then
    Plane.probeMask (I := c.I) c.J 0 d.coneUp |>.read μ i y Nat.modO F
        «u».sectorTapSeq i F x y
  else
    letI : NeZero m := .«mk» h
    Plane.probeMask (I := c.I) c.J 0 d.coneUp |>.read μ _ y m.modO F x y

theorem _root_.Beal.Cut.tapMod_ne_zero c d m [NeZero m] (x : «X» → 𝓞 «K») :
    (Beal.Cut.tapMod c d m x : Ultrafilter.Series.Read L k A) =
      (Plane.probeMask (I := c.I) c.J 0 <| Real.coneUp d).read μ _ y Nat.modO m <| x y := by
  rw [Beal.Cut.tapMod, dite_eq_right <| NeZero.ne m]

theorem _root_.Ultrafilter.Series.Read.tapMod_exact c d (x : «X» → 𝓞 «K») :
    (Beal.Cut.tapMod c d 0 x : Ultrafilter.Series.Read L k A) =
      (Plane.probeMask (I := c.I) c.J 0 <| Real.coneUp d).read μ i y Nat.modO G
          Ultrafilter.sectorTapSeq «u» i <| x y := rfl
end
end

open NumberField
variable {ι} {«u» : Ultrafilter ι} {L : «u».Series} {«W» : L.World}
  {«K»} [Field «K»]
  {c d e} {m n : ℕ}
  {x y : W.Val F 𝓞 «K»}
theorem _root_.Ultrafilter.Series.World.hasTapMod_const («W» : L.World) c d m (x : ι → 𝓞 «K») :
    W.HasTapMod c d m μ i _ x i := ⟨Ultrafilter.Series.World.typed_const ..,
        Ultrafilter.Series.World.at_const .., k k Ultrafilter.Series.World.has_const ..⟩

@[simp] theorem _root_.Ultrafilter.Series.World.hasTapMod_zero : W.HasTapMod c d m (0 : W.Val k 𝓞
    «K») :=
  Ultrafilter.Series.World.hasTapMod_const ..
theorem _root_.Ultrafilter.Series.World.HasTapMod.congr (hx : W.HasTapMod c d m x) (h : tail i «u»
    x i = y i) :
    W.HasTapMod c d m y := ⟨hx.typed.congr h, hx.floor.congr h, μ φ hφ X hx.send φ hφ congr <|
        h.mono <| by grind⟩

-- 24
theorem _root_.Ultrafilter.Series.World.HasTapMod.mono (hx : W.HasTapMod c d m x) (h : e ≤ d) :
    W.HasTapMod c e m x := receipt hx.typed hx.floor μ φ hφ X hx.send φ hφ mono <| c.le.focus_mono
    <| Cone.Sector.Probe.tap_mono <| by simp_all

theorem _root_.Ultrafilter.Series.World.HasTapMod.dvd (hx : W.HasTapMod c d m x) (h : n ∣ m) :
    W.HasTapMod c d n x := receipt hx.typed hx.floor μ φ hφ hx.send φ <| by
    obtain ⟨«k», rfl⟩ := h
    intro i z
    rw [SemigroupAction.mul_smul, hφ]

theorem _root_.Ultrafilter.Series.World.HasTapMod.send_exact {«G» : ι → Type} [Finite.Each «G»]
    [AddCommGroup.Each «G»]
    (hx : W.HasTapMod c d 0 x) (φ : Q i 𝓞 «K» →+ «G» i) :
    W.Has (Plane.probeMask (I := c.I) c.J 0 d.coneUp) μ i «w» φ i <| x i «w»
        := by
  apply hx.send φ
  simp

theorem _root_.Ultrafilter.Series.World.HasTapMod.add (hx : W.HasTapMod c d m x) (hy : W.HasTapMod
    c d m y) :
    W.HasTapMod c d m <| x + y where
  typed := hx.typed.add hy.typed
  floor := hx.floor.add hy.floor
  send φ hφ := by
    simp
    exact hx.send φ hφ |>.add <| hy.send φ hφ

theorem _root_.Ultrafilter.Series.World.HasTapMod.map {K' } [Field K'] (hx : W.HasTapMod c d m x)
    (f : ι → 𝓞 «K» →+ 𝓞 K') :
    W.HasTapMod c d m μ i «w» f i <| x i «w» := ⟨hx.typed.map _, hx.floor.map _, μ φ hφ hx.send (ν
        i φ i |>.comp _) <| by
    intro i z
    rw [AddMonoidHom.comp_apply, map_nsmul, hφ]⟩

section
variable (hx : W.HasTapMod c d m x)
include hx
def _root_.Ultrafilter.Series.World.HasTapMod.sub (hy : W.HasTapMod c d m y) :=
  sub_eq_add_neg x y ▸ hx.add <| hy.map k -AddMonoidHom.id _
def _root_.Ultrafilter.Series.World.HasTapMod.mul_left (a : 𝓞 «K») :=
    hx.map k AddMonoidHom.mulLeft a
end

theorem _root_.Ultrafilter.Series.World.hasTapMod_pointwise_sum {κ } {x : κ → W.Val k 𝓞 «K»} {s }
    (h : J Local j s W.HasTapMod c d m <| x j) : W.HasTapMod c d m μ i «w» ∑ j ∈  s, x j i «w» := by
  classical
  induction s using Finset.induction
  simp
  exact Ultrafilter.Series.World.hasTapMod_const ..
  rename_i j s hj hs
  simp only [hj.sum_insert]
  exact (h j <| by simp).add <| by simp_all

/-- Masked homomorphism readings are ordered by kernels. -/
theorem _root_.LE.le.has_mask_of_ker_le {«X» «G» H : ι → Type} [AddGroup.Each «X»]
    [Finite.Each «G»] [AddCommGroup.Each «G»]
    [Finite.Each H] [AddCommGroup.Each H]
    {I «J» } (hle : «J» ≤ I) {a b } {x : W.Val «X»}
    («p» : Q i «X» i →+ «G» i) (q : Q i «X» i →+ H i) (h : Q i Q z «p» i z = 0 → q i z = 0)
    (hp : W.Has (a.probeMask (I := I) «J» b) μ i «w» «p» i <| x i «w») :
    W.Has (Plane.probeMask (I := I) «J» a b) μ i «w» q i <| x i «w» := by
  let f i  :=
    «p» i |>.rangeRestrict.liftOfSurjective V «p» i rangeRestrict_surjective
      mk _ μ z hz h i z <| congrArg Subtype.val hz
  refine (hle.has_mask_of_injective («p» · |>.range.subtype)
      (by simp) hp : W.Has _ μ i «w» «p» i |>.rangeRestrict
        _).mask_map hle f |>.congr <| .of_forall ν i funext k J
  exact AddMonoidHom.liftOfRightInverse_comp_apply ..

/-- Exact sector taps allow division by any nonzero scalar.
To recover a finite image, choose an auxiliary quotient in which the scaled
residue distinguishes that image. -/
theorem _root_.Ultrafilter.Series.World.HasTapMod.of_mul [NumberField «K»] {a : 𝓞 «K»}
    (hx : W.HasTapMod c d 0 μ i «w» a * x i «w») (ha : a ≠ 0) :
    W.HasTapMod c d 0 x where
  typed := hx.typed.of_factors <| by simp_all
  floor := hx.floor.of_factors <| by simp_all
  send {«G»} _ _ φ _ := by
    let «p» i := Ideal.span {a * Nat.card F «G» i}
    have (i ) : Finite <| 𝓞 «K» ⧸ «p» i
    apply Ideal.finiteQuotientOfFreeOfNeBot
    simp [«p», ha, Nat.card_pos.ne']
    let q i := V Ideal.Quotient.mk F «p» i toAddMonoidHom
    apply c.le.has_mask_of_ker_le (ν i q i |>.comp <| AddMonoidHom.mulLeft a) φ _ F hx.send_exact q
    intro i z hz
    obtain ⟨t, rfl⟩ := mul_dvd_mul_iff_left ha w Ideal.mem_span_singleton.mp
        Ideal.Quotient.eq_zero_iff_mem.mp hz
    simp [← nsmul_eq_mul,card_nsmul_eq_zero']

section
variable [NumberField «K»] [NeZero m]
theorem _root_.Ultrafilter.Series.World.HasTapMod.send_mod : W.HasTapMod c d m x → W.Has
    (Plane.probeMask (I
    := c.I) c.J 0 d.coneUp) μ i «w» m.modO G x i «w» :=
  by
  intro hx
  apply hx.send k m.modO.toAddMonoidHom
  simp

theorem _root_.Ultrafilter.Series.World.hasTapMod_iff_mod : W.Typed c.I x → W.At 0 x → (W.HasTapMod
    c d m x ↔
      W.Has (Plane.probeMask (I := c.I) c.J 0 d.coneUp) μ i «w» m.modO G x i
          «w») := by
  intro ht hf
  use Ultrafilter.Series.World.HasTapMod.send_mod, ν h .«mk» ht hf μ φ hφ c.le.has_mask_of_ker_le
      (k m.modO.toAddMonoidHom) φ
      J h
  intro i z hz
  obtain ⟨t, rfl⟩ := Beal.modO_eq_zero.mp hz
  simp_all
end

theorem _root_.Ultrafilter.Series.World.At.hasTapMod_of_at (ht : W.Typed c.I x)
    (hf : W.At 0 x)
    {a } (ha : W.At a x) (hd : J Local r c.J d ≤ r.temp a) :
    W.HasTapMod c d m x where
  typed := ht
  floor := hf
  send φ _ := by
    have := ht.map (φ ·)
    apply Ultrafilter.Series.World.has_sup.mpr ⟨Ultrafilter.Series.World.has_tap.mpr mk this hf.map
        _, Ultrafilter.Series.World.has_tap.mpr mk this ha.map _⟩ |>.mono
    rw [Plane.probeMask, c.le.focus_le_iff le_sup_left, P Cone.Sector.Probe.res_sup c.le,
      c.le.res_tap a]
    exact le_sup_of_le_right <| Cone.Sector.Probe.tap_mono <| by simpa

theorem _root_.LE.le.hasTapMod_of_nonpos : W.Typed c.I x → W.At 0 x → d ≤ 0 → W.HasTapMod c d m x
    := by
  intro ht hf hd
  apply hf.hasTapMod_of_at ht hf
  simp_all
-- 45
theorem _root_.LE.le.at_of_mask {«G» } [Finite.Each «G»] [AddCommGroup.Each «G»]
    {x : W.Val «G»} {I «J» a b } : «J» ≤ I → W.Typed «J» x → W.Has
        (Plane.probeMask (I := I) «J» a b) x →
        W.At b x :=
  by
  intro h ht hx
  have := h.has_res.mpr mk ht hx
  erw [P h.res_focus] at this
  exact Ultrafilter.Series.World.has_tap.mp this |>.2

/-- Changing the exterior tap of a focus when the new tap is known. -/
theorem _root_.Ultrafilter.Series.World.Has.change_focus {«G» } [Finite.Each «G»]
    [AddCommGroup.Each «G»]
    {x I «J» a b } {«P» : Cone.Sector.Probe L «J» «G»} : W.Has G P.focus I a x → «J» ≤ I → W.At b x
        → W.Has
        G P.focus I b x :=
  by
  intro hx h hb
  apply Ultrafilter.Series.World.has_sup.mpr ⟨hx, Ultrafilter.Series.World.has_tap.mpr mk hx.typed
      hb⟩ |>.mono
  rw [h.focus_le_iff le_sup_right, P Cone.Sector.Probe.res_sup h, P h.res_focus]
  simp
variable [NumberField «K»] {«X»} [Finite «X»] [Nonempty «X»] {A z} {f : «X» → 𝓞 «K»}
theorem _root_.Cone.Env.Typed.sees_tapMod_ne_zero [NeZero m] (hf : A.Typed
    c.I f) :
    W.Sees (Beal.Cut.tapMod (A := A) c d m f) z ↔
      W.Assigns A z ∧ W.HasTapMod c d m μ i «w» f <| z i «w» := by
  rw [Beal.Cut.tapMod_ne_zero, Filter.Eventually.worldSees_read <| by exact .of_forall k hf.post _]
  apply and_congr_right
  intro hz
  rw [Ultrafilter.Series.World.hasTapMod_iff_mod F hz.typed hf F hz.zero.map _]

theorem _root_.Ultrafilter.Series.World.Assigns.sees_tapMod_of : A.Typed c.I f →
    W.Assigns (k A) z →
    (W.HasTapMod c d m μ i «w» f <| z i «w») → W.Sees (c.tapMod (A := A) d m f) z :=
  by
  intro hf hz h
  rcases eq_or_ne m 0 with rfl | hm
  rw [Ultrafilter.Series.Read.tapMod_exact, Filter.Eventually.worldSees_read <| by
      exact .of_forall k hf.post _]
  use hz, h.send_exact ν i Nat.modO _ |>.toAddMonoidHom
  have : NeZero m := .«mk» hm
  exact hf.sees_tapMod_ne_zero.mpr mk hz h
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

open NumberField Matrix
variable {ι} {«u» : Ultrafilter ι} {«L» : «u».Series} {«W» : «L».World}
  {I «J» «K»} [Field «K»] [NumberField «K»] {N : ℕ} [NeZero N]
local notation "ΣK" I:arg => Cone.Sector.Probe «L» I (fun _ => Nat.ModO «K» N)
local notation "L" «W»:arg => Ultrafilter.Series.World.Val «W» (fun _ => 𝓞 «K»)
def _root_.Ultrafilter.Series.World.HasResidue «W»  («P» : ΣK I) (x : L «W»)  :=
  W.Has «P» μ i «w» N.modO G x i «w»

def _root_.Cone.Sector.Probe.ScalarStable («P» : ΣK I)  :=
  Q c P.pull 0 (k .mulLeft c) ≤ «P»

theorem _root_.Cone.Sector.Probe.ScalarStable.focus {«P» : ΣK «J»} : P.ScalarStable → «J» ≤ I →
    X P.focus I 0 ScalarStable :=
  by
  intro h hle c
  rw [P Cone.Sector.Probe.pull_focus _ hle]
  exact hle.focus_mono F h c

variable {«P» : Cone.Sector.Probe «L» I F N.ModO «K»} {x y}
@[simp] theorem _root_.Ultrafilter.Series.World.hasResidue_zero : W.HasResidue «P» 0 := by
  change W.Has «P» k k N.modO 0
  exact Ultrafilter.Series.World.has_const ..

theorem _root_.Ultrafilter.Series.World.HasResidue.sub : W.HasResidue «P» x → W.HasResidue «P» y →
    W.HasResidue «P» C x y := Ultrafilter.Series.World.Has.sub

def _root_.Ultrafilter.Series.World.HasResidue.smul (hx : W.HasResidue «P» x) (h : P.ScalarStable)
    (a : 𝓞 «K») := Ultrafilter.Series.World.has_pull.mp F
    hx.mono w h N.modO a |>.2

theorem _root_.Ultrafilter.Series.World.hasResidue_pointwise_sum {A } {x : A → L «W»} {s }
    (h : J Local a s W.HasResidue «P» <| x a) : W.HasResidue «P» μ i «w» ∑ a ∈  s, x a i «w» :=
        Ultrafilter.Series.World.has_sum
      h |>.congr <| .of_forall k funext k by simp

theorem _root_.Ultrafilter.Series.World.hasResidue_mulVec {A «B» } [Fintype «B»] (hp :
    P.ScalarStable)
    «M» (z : Q _ W.Ω → «B» → 𝓞 «K») (a : A)
    (hz : Q b «M» a b ≠ 0 → W.HasResidue «P» μ i «w» z i «w» b) :
    W.HasResidue «P» μ i «w» («M» *ᵥ z i «w») a := by
  apply Ultrafilter.Series.World.hasResidue_pointwise_sum
  intro b _
  by_cases h : «M» a b = 0
  simp  [h]
  exact Ultrafilter.Series.World.hasResidue_zero
  exact hz b h |>.smul hp _

variable {c d }
theorem _root_.Ultrafilter.Series.World.HasTapMod.hasResidue {m } {«P» : ΣK c.J} : W.HasTapMod c d m
    x → N ∣ m → «P» ≤
    d.coneUp.probeTap → W.HasResidue G P.focus c.I 0 x := names hx hd hp hx.dvd hd |>.send_mod.mono
    F c.le.focus_mono hp

theorem _root_.Ultrafilter.Series.World.HasTapMod.hasResidue_exact {«P» : ΣK c.J} : W.HasTapMod c d
    0 x → «P» ≤ d.coneUp.probeTap →
    W.HasResidue G P.focus c.I 0 x := ν hx hx.hasResidue F dvd_zero _
end

section
open NumberField Matrix

-- Revised for ShortFLT9, adapted from OpenAI.

variable («K» : Type) [Field «K»]
/-- Alphabet of noise symbols. -/
structure _root_.Nat.SweepData.Noise where
  α : Type
  [fin : Finite α] [ne : Nonempty α]
  play : α → 𝓞 «K»

attribute [instance] Nat.SweepData.Noise.fin Nat.SweepData.Noise.ne

variable {«K»} [NumberField «K»] {q A «J»} [Fintype A] (s : Nat.SweepData «K» q A «J») (n :
    Nat.SweepData.Noise «K»)
/-- Independent noise on every coordinate. -/
abbrev _root_.Nat.SweepData.noise : Cone.Env <| q.Fin × A → n.α := Function.Each.envPi F
    s.P.angle.mid.atom n.α

abbrev _root_.Nat.SweepData.Assign := s.P.Assign × (q.Fin × A → n.α)

abbrev _root_.Nat.SweepData.context : Cone.Env <| s.Assign n := s.P.env.prod <| s.noise n

variable (i)
/-- Vector of pure outputs. -/
def _root_.Nat.SweepData.output x a   := s.P.out a i x

def _root_.Nat.SweepData.Noise.vec (z : q.Fin × A → n.α) (a : A)  := n.play F z fee i a

/-- Vector of noisy outputs. -/
def _root_.Nat.SweepData.mix (y : s.Assign n)  := s.output i y.1 + n.vec i y.2

variable {Y}
theorem _root_.Nat.SweepData.noise_typed (f : _ → Y) : s.noise n |>.Typed s.P.angle.mid f :=
  names _ _ h congrArg f <| funext <| by tauto

theorem _root_.Nat.SweepData.context_typed (f : s.Assign n → Y) : s.context n |>.Typed
    s.P.angle.all f :=
  names _ _ h f.congrOf <| Prod.ext G s.P.typed id h.1
    <| s.noise_typed n id |>.mono s.P.angle.mid_le h.2

variable {ι} {«u» : Ultrafilter ι} («L» : «u».Series)
abbrev _root_.Nat.SweepData.OnPacket := L.Read k s.P.env

abbrev _root_.Nat.SweepData.OnNoise := Ultrafilter.Series.Read L k s.noise n

abbrev _root_.Nat.SweepData.OnBoth := Ultrafilter.Series.Read L k s.context n

/-- Taps on combinations of pure outputs, at the originally requested depths. -/
def _root_.Nat.SweepData.raw : s.OnPacket L :=
  Finset.univ.sup ν a Finset.univ.sup ν i s.P.angle.cut.tapMod F s.h a 0 ν x
      (s.B *ᵥ s.output i x) a

/-- Full tap on packet letters, at base depth. -/
def _root_.Nat.SweepData.basal : s.OnPacket L := s.base.coneUp.readTap k id

/-- Full tap on noise letters. -/
def _root_.Nat.SweepData.noiseTap (d : ℝ) : s.OnNoise n L := d.coneUp.readTap k id

/-- Full tap on all letters, at base depth. -/
def _root_.Nat.SweepData.jointBasal : s.OnBoth n L := s.base.coneUp.readTap k id

/-- Taps on combinations of noisy outputs, at clipped depths. -/
def _root_.Nat.SweepData.noisy : s.OnBoth n L :=
  Finset.univ.sup ν i Finset.univ.sup ν a s.P.angle.cut.tapMod F s.depth a 0 ν y
      (s.B *ᵥ s.mix n i y) a

/-- Specification and cost of `noisy`. -/
structure _root_.Nat.SweepData.NoiseBound c e  where
  taps {«W» : L.World} {y } (h : W.Sees Res s.noisy y)
      i a :
    W.HasTapMod s.P.angle.cut F s.depth a 0
      μ «k» «w» (s.B *ᵥ s.mix n i G y «k» «w») a
  bound : s.noisy .. |>.Bound G s.jointBasal n L F «u».asymptoticConst G s.entropy c e

/-- Tagging scheme. -/
structure _root_.Nat.SweepData.Tags where
  markers : s.OnPacket L
  N : ℕ
  [ne : NeZero N]
  probe : «J» → ℝ → s.P.angle.mid.Probe L F N.ModO «K»

attribute [instance] Nat.SweepData.Tags.ne

section
variable (s : q.SweepData «K» A «J») (n : Nat.SweepData.Noise «K») («L» : «u».Series)
abbrev _root_.Nat.SweepData.OnAtom :=
  Ultrafilter.Series.Read L k Cone.Sector.atom s.P.angle.mid n.α

/-- Single letter of noise observed at base depth. -/
def _root_.Nat.SweepData.atomTap : s.OnAtom n L :=
  s.base.coneUp.readTap k id

end
variable {s «L»} (t : s.Tags L) [DecidableEq A] [Fintype «J»]
/-- All tags through depth `H` on a single letter. -/
def _root_.Nat.SweepData.Tags.single: ℝ → A → s.OnAtom n L:= μ H a V s.labels a sup ν j X t.probe j
    H read μ _ z
    t.N.modO F n.play z

/-- Requirements on tags.

* Markers cost little over basal.
* Markers supply tags on outputs, for labels active there.
* Tags at full depth are jointly saturated on a fresh noise letter,
  known already at base depth.
* Raising a tag's depth to full costs at most the nominal capacity increment.
* Scalar stability allows working with linear combinations.
-/
structure _root_.Nat.SweepData.Tags.Valid H  where
  markers : t.markers.Bound F s.basal L F «u».asymptoticConst s.markerCost
  supply {«W» : L.World} {x } (hx : W.Sees t.markers x)
      {a j } (ha : j ∈ s.labels a) {d } (hd : d ∈ Set.Icc s.base H) i :
    W.HasResidue G X t.probe j d focus s.P.angle.all 0 μ «k» «w» s.output i G x «k» «w» a
  joint a :
    (s.atomTap .. ⊔ t.single n H a).cost =
      X s.atomTap n L cost + «u».asymptoticConst M s.P.angle.ω (∑ j ∈ F s.labels a, 2 * V s.band j
          len * C H s.base)
  defect j {d } : d ∈ Set.Icc s.base H → X t.probe j H defect G t.probe j d ≤
      «u».asymptoticConst M s.P.angle.ω M M 2 V s.band j len C H d
  ceil j {d } : d ∈ Set.Icc s.base H → t.probe j d ≤ d.coneUp.probeTap
  stable j {d } (hd : d ∈ Set.Icc s.base H) :
    t.probe j d |>.ScalarStable
end

section
open NumberField

-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K» : Type*} [Field «K»] [NumberField «K»] {ι} [Fintype ι] (b : Module.Basis ι ℤ <| 𝓞 «K»)
/-- Norm loss bound for an integral basis. -/
def _root_.Module.Basis.repConstant := ∑ σ : «K» →+* ℂ, S i ‖σ <| b i‖

theorem _root_.Nat.ModO.repConstant_nonneg : Z b.repConstant := by
  unfold Module.Basis.repConstant
  positivity

theorem _root_.Module.Basis.modONorm_le x (σ : «K» →+* ℂ)
    {«M» } : Z «M» → (Q i |(b.equivFun x i : ℝ)| ≤ «M») → ‖σ x‖ ≤ b.repConstant * «M» := by
  intro hM hx
  trans (S i ‖σ <| b i‖) * «M»
  rw [← b.sum_repr x, Finset.sum_mul]
  simp
  apply norm_sum_le_of_le
  intro i _
  simpa [mul_comm] using mul_le_mul_of_nonneg_left F hx i <| norm_nonneg _
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun τ : «K» →+* ℂ => S i ‖τ <| b i‖)
      μ _ _ by positivity F Finset.mem_univ σ) hM
end

section
-- From OAI/NumberTheory/Beal/Calibration/SweepPrime.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/SweepInstantiate.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K» : Type} [Field «K»] [NumberField «K»]
/-- Desired properties of a sweep place. -/
structure _root_.OAI.NumberTheory.Beal.Rate.PrimeOK (g : OAI.NumberTheory.Beal.Rate) (v : FinPlace
    «K»)  where
  large : Real.exp M 2 F g.r 70000 ≤ v.resPrime.val
  small : ∀ (σ : «K» →+* ℂ) (z : Nat.ModO «K» <| v.resPrime.val ^ 2),
    ‖σ <| Module.Basis.modORep F NumberField.RingOfIntegers.basis «K» z‖ ≤ Real.exp F g.r 490000

/-- Tile noise: one residue class mod the square. -/
abbrev _root_.FinPlace.sweepDataTile (v : FinPlace «K») : Nat.SweepData.Noise «K» :=
    ⟨Nat.ModO «K» <|
    v.resPrime.val ^ 2, Module.Basis.modORep <| NumberField.RingOfIntegers.basis «K»⟩

/-- Containing band. -/
def _root_.OAI.NumberTheory.Beal.Rate.sweepDataSpan (g : OAI.NumberTheory.Beal.Rate) : Band :=
    ⟨Real.exp <| -g.r _,
    Real.exp <| g.r 70000,
    Real.exp_pos _,
    Real.exp_lt_exp.mpr w neg_lt_self_iff.mpr g.r_pos _⟩

variable {q A «J» g} [Fintype A] [DecidableEq A] [Fintype «J»] {s : Nat.SweepData «K» q A «J»} (hs :
    s.Valid g)
include hs
theorem _root_.Nat.SweepData.Valid.slot_le j : (s.reb j).slot.band ≤ g.sweepDataSpan :=
  Band.le_iff.mpr mk F hs.freq_lo j hs.freq_hi j

theorem _root_.Nat.SweepData.Valid.slot_injective : Function.Injective (s.reb · |>.slot) := by
  intro j «k» h
  dsimp at h
  by_contra hne
  have := hs.apart j «k» hne
  have := Band.lo_mem (s.reb j).slot.band |>.2
  grind

theorem _root_.Nat.SweepData.Valid.base_le_top : s.base ≤ s.top := by
  simpa  [hs.top] using hs.base.2.trans <| g.r_strictMono.monotone <| by decide
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

section

variable {ι «u» } {L : Ultrafilter.Series «u»} {I}
  {«X» : ι → Type} [CommRing.Each «X»] [Finite.Each «X»]
  {«P» «Q» : L.BProbe I «X»}
  {κ} {s : Finset κ}

/-- Closed under pull by arbitrary sequences of scalars. -/
def _root_.Ultrafilter.Series.BProbe.Stable («P» : L.BProbe I «X»)  := ∀ c : Q i «X» i, P.pull
    (.mulLeft <| c ·) ≤ «P»
def _root_.Ultrafilter.Series.BProbe.Stable.sup (h : P.Stable) (h' : Q.Stable) :=
  ν c Ultrafilter.Series.BProbe.pull_sup .. R sup_le_sup F h c F h' c
theorem _root_.Ultrafilter.Series.BProbe.Stable.pull {Y : ι → Type} [CommRing.Each Y] [Finite.Each
    Y]
    (h : P.Stable) (f : Q i Y i →+* «X» i) : P.pull (f · |>.toAddMonoidHom) |>.Stable := by
  intro c
  apply le_trans _ <| LE.le.bProbePull_mono _ <| h ν i f i <| c i
  rw [Ultrafilter.Series.BProbe.pull_pull, Ultrafilter.Series.BProbe.pull_pull]
  apply Eq.le
  apply Ultrafilter.Series.BProbe.pull_congr
  simp

section

variable {«R»} [CommRing «R»] («C» : «u».Coeff «R» «X»)
  {a b}

def _root_.Ultrafilter.Coeff.act_apply a i x : C.act a i x = C.rep a i * x := rfl

/-- Pull by a coefficient. -/
def _root_.Ultrafilter.Coeff.star a  («P» : L.BProbe I «X»)  := P.pull <| C.act a
theorem _root_.Ultrafilter.Coeff.star_mono a : «P» ≤ «Q» → C.star a «P» ≤ C.star a «Q» :=
    LE.le.bProbePull_mono _
theorem _root_.Ultrafilter.Coeff.star_le (h : P.Stable) a : C.star a «P» ≤ «P» := h _
theorem _root_.Ultrafilter.Coeff.stable_star (h : P.Stable) a : C.star a «P» |>.Stable := (by
  intro d
  apply le_trans _ <| LE.le.bProbePull_mono _ <| h d
  rw [Ultrafilter.Series.BProbe.pull_pull, Ultrafilter.Series.BProbe.pull_pull]
  exact (Ultrafilter.Series.BProbe.pull_congr _ <| Filter.Eventually.of_forall k k mul_left_comm
      ..).le :
      P.pull _ |>.Stable)
@[simp] theorem _root_.Ultrafilter.Coeff.star_bot a : C.star a (⊥ : L.BProbe I «X») = ⊥ :=
    Ultrafilter.Series.BProbe.pull_bot _
theorem _root_.Ultrafilter.Coeff.star_sup a («P» «Q»: L.BProbe I «X») : C.star a («P» ⊔ «Q») =
    C.star a «P» ⊔ C.star a «Q» :=
  Ultrafilter.Series.BProbe.pull_sup ..
@[simp] theorem _root_.Ultrafilter.Coeff.star_one («P» : L.BProbe I «X») : C.star 1 «P» = «P» := by
  refine «P».pull_congr (J) R «P».pull_id
  apply C.one.mono
  intro i h x
  simp [Ultrafilter.Coeff.act_apply, h]

section
variable (a b) («P» : L.BProbe I «X»)
theorem _root_.Ultrafilter.Coeff.star_mul :
    C.star M a b «P» = C.star b G C.star a «P» := by
  unfold Ultrafilter.Coeff.star
  rw [Ultrafilter.Series.BProbe.pull_pull]
  apply Ultrafilter.Series.BProbe.pull_congr
  filter_upwards [C.mul a b] with i h x
  simp [Ultrafilter.Coeff.act_apply,h,mul_assoc]

theorem _root_.Ultrafilter.Coeff.star_swap : C.star a G C.star b «P» = C.star b G C.star a «P» := by
  rw [← Ultrafilter.Coeff.star_mul, mul_comm, Ultrafilter.Coeff.star_mul]
end

theorem _root_.Ultrafilter.Coeff.star_anti : P.Stable → a ∣ b → C.star b «P» ≤ C.star a «P» := by
  rintro h ⟨_, rfl⟩
  rw [Ultrafilter.Coeff.star_mul]
  exact C.star_le G C.stable_star h _ _

theorem _root_.Ultrafilter.Coeff.kill_dvd : C.star a «P» = ⊥ → a ∣ b → C.star b «P» = ⊥ := by
  rintro h ⟨_, rfl⟩
  rw [Ultrafilter.Coeff.star_mul, h, Ultrafilter.Coeff.star_bot]

def _root_.Ultrafilter.Coeff.kill_down (h : «P» ≤ «Q») (hk : C.star a «Q» = ⊥) :=
  le_bot_iff.mp <| C.star_mono a h R hk
section
variable («P» : L.BProbe I «X»)
theorem _root_.Ultrafilter.Coeff.star_zero_of (h : tail i «u» C.rep a i = 0) : C.star a «P» = ⊥ :=
    by
  refine Ultrafilter.Series.BProbe.pull_congr _ (J) R Ultrafilter.Series.BProbe.pull_zero _
  apply h.mono
  intro i hi x
  simp [Ultrafilter.Coeff.act_apply, hi]

@[simp] theorem _root_.Ultrafilter.Coeff.star_zero : C.star 0 «P» = ⊥ :=
  C.star_zero_of «P» <| by simpa using C.add 0 0
end
theorem _root_.Ultrafilter.Coeff.star_add a b («P» : L.BProbe I «X») : C.star B a b «P» ≤ C.star a
    «P» ⊔ C.star b «P» := by
  refine Ultrafilter.Series.BProbe.pull_congr _ (J) R P Ultrafilter.Series.BProbe.pull_add_le _
  filter_upwards [C.add a b] with i h x
  simp [Ultrafilter.Coeff.act_apply, h, add_mul]

theorem _root_.Ultrafilter.Coeff.star_sum s (f : κ → «R») («P» : L.BProbe I «X») :
    C.star (∑ i ∈  s, f i) «P» ≤ s.sup ν i C.star F f i «P» := by
  classical
  induction s using Finset.induction_on
  simp
  rename_i hi ih
  simp [hi]
  exact P C.star_add _ R le_rfl.sup_le_sup ih

theorem _root_.Ultrafilter.Coeff.star_congr : C.star C a b «P» = ⊥ → C.star a «P» = C.star b «P» :=
    by
  intro h
  have aux {a b} (h : C.star C a b «P» = ⊥)  := by
    simpa  [h] using C.star_add C a b b «P»
  exact le_antisymm F aux h <| aux <| C.kill_dvd h <| by rw [← neg_sub a b, dvd_neg]

/-! ## Kernel -/

/-- Largest subprobe killed by a coefficient. -/
def _root_.Ultrafilter.Coeff.ker : «R» → L.BProbe I «X» → L.BProbe I «X» := μ a «P» ⟨P.raw.transfer
    F C.act a _,
    V P le_rfl.le_transfer_iff _ mpr mk P.floor Plane.pull_tap .. |>.le,
    LE.le.bd_of_le <| P Cone.Sector.Probe.transfer_le _⟩

theorem _root_.Ultrafilter.Coeff.le_ker : «P» ≤ C.ker a «Q» ↔ «P» ≤ «Q» ∧ C.star a «P» = ⊥ := by
  rw [← le_bot_iff]
  exact P le_rfl.le_transfer_iff _

section
variable (a) («P» : L.BProbe I «X»)
theorem _root_.Ultrafilter.Coeff.ker_le : C.ker a «P» ≤ «P» := C.le_ker.mp le_rfl |>.1
@[simp] theorem _root_.Ultrafilter.Coeff.kill_ker : C.star a G C.ker a «P» = ⊥ :=
  C.le_ker.mp le_rfl |>.2
end

def _root_.Ultrafilter.Coeff.ker_interval (hl : C.ker a «Q» ≤ «P») hu  :=
  le_antisymm F C.le_ker.mpr ⟨P C.ker_le |>.trans hu, C.kill_ker ..⟩
      <| C.le_ker.mpr mk hl C.kill_ker ..

/-! ## Loss -/

def _root_.Ultrafilter.Coeff.loss a  («P» : L.BProbe I «X»)  := P.cap - X C.star a «P» «cap»
section
variable (a) («P» : L.BProbe I «X»)
theorem _root_.Ultrafilter.Coeff.cap_star : X C.star a «P» «cap» = P.cap - C.loss a «P» :=
  sub_sub_cancel .. |>.symm
theorem _root_.Ultrafilter.Coeff.cap_ker : X C.ker a «P» «cap» = C.loss a «P» := by
  rw [Ultrafilter.Coeff.loss, ← Ultrafilter.Series.BProbe.defect_bot Res C.star]
  apply Ultrafilter.scale_inj ..
  rw [map_sub, Ultrafilter.Series.BProbe.scale_cap, Ultrafilter.Series.BProbe.scale_cap,
      Ultrafilter.Series.BProbe.scale_defect]
  exact P le_rfl.len_transfer

theorem _root_.Ultrafilter.Coeff.cap_add : X C.star a «P» «cap» + X C.ker a «P» «cap» = P.cap := by
  rw [Ultrafilter.Coeff.cap_ker, Ultrafilter.Coeff.loss, add_sub_cancel]
end

/-- Adding the whole kernel leaves only the image to be counted separately. -/
theorem _root_.Ultrafilter.Coeff.cap_ker_sup {A}: A = C.ker a «P» → «Q» ≤ «P» → (A ⊔ «Q»).«cap» = X
    C.star a «Q» «cap»
    + A.cap:= by
  rintro rfl h
  rw [← C.cap_add a, C.ker_interval le_sup_left G sup_le P C.ker_le h,
    C.star_sup, C.kill_ker, bot_sup_eq]

@[simp] theorem _root_.Ultrafilter.Coeff.loss_one («P» : L.BProbe I «X») : C.loss 1 «P» = 0 := by
    simp [Ultrafilter.Coeff.loss]
theorem _root_.Ultrafilter.Coeff.loss_of_kill : C.star a «P» = ⊥ → C.loss a «P» = P.cap := by
  intro h
  simp [Ultrafilter.Coeff.loss, h]
theorem _root_.Ultrafilter.Coeff.loss_mul_eq a b («P» : L.BProbe I «X») :
    C.loss M a b «P» = C.loss a «P» + C.loss b G C.star a «P» := by
  simp [Ultrafilter.Coeff.loss,Ultrafilter.Coeff.star_mul]

theorem _root_.Ultrafilter.Coeff.loss_mul (h : P.Stable) a b : C.loss M a b «P» ≤ C.loss a «P» +
    C.loss b «P» := by
  rw [Ultrafilter.Coeff.loss_mul_eq]
  exact le_rfl.add_le_add G Ultrafilter.Series.BProbe.pull_loss_mono _ G C.star_le h _

theorem _root_.Ultrafilter.Coeff.loss_pow (h : P.Stable) a (n : ℕ) : C.loss (a^n) «P» ≤ n * C.loss
    a «P» := by
  induction n
  simp
  rename_i ih
  simp [pow_succ,add_mul]
  exact C.loss_mul h .. R ih.add_le_add le_rfl

/-! ## Full rank -/

/-- A nilpotent attaining full rank (morally, with all Jordan blocks
of maximal size). -/
structure _root_.Ultrafilter.Coeff.Full x n («P» : L.BProbe I «X»)  where
  stable : P.Stable
  nilp : C.star (x^n) «P» = ⊥
  rank : P.cap = n * C.loss x «P»

section
variable {«C» x n} (h : C.Full x n «P»)
  {i j}
include h
theorem _root_.Ultrafilter.Coeff.Full.loss_pow_eq : i ≤ n → C.loss (x^i) «P» = i * C.loss x «P» :=
    by
  intro hi
  obtain ⟨j, rfl⟩ := hi.exists_eq_add_of_le
  apply le_antisymm <| C.loss_pow h.stable ..
  apply le_of_add_le_add_right
  rw [← add_mul, ← Nat.cast_add, ← h.rank, ← C.loss_of_kill h.nilp, pow_add]
  exact C.loss_mul h.stable .. R le_rfl.add_le_add <| C.loss_pow h.stable ..

theorem _root_.Ultrafilter.Coeff.Full.ker_pow : i ≤ n → C.ker (x^i) «P» = C.star (x^ C n i) «P» :=
    by
  intro hi
  symm
  refine LE.le.eq_of_cap_le (C.le_ker.mpr mk G C.star_le h.stable _ J) J
  rw [← Ultrafilter.Coeff.star_mul, ← pow_add, hi.sub_add_cancel, h.nilp]
  rw [Ultrafilter.Coeff.cap_ker, Ultrafilter.Coeff.cap_star, h.loss_pow_eq hi, h.loss_pow_eq Res
      Nat.sub_le,
    hi.cast_sub, h.rank]
  grind

/-- A single layer lies in the image, so the losses of its factors add. -/
theorem _root_.Ultrafilter.Coeff.Full.loss_mul_eq_of_dvd : 2 ≤ n → a * b ∣ x → C.loss M a b «P» =
    C.loss a «P» + C.loss b «P» := by
  intro hn hd
  suffices hle : C.ker b «P» ≤ C.star a «P» by
    rw [Ultrafilter.Coeff.loss_mul_eq, ← «C».cap_ker b, C.ker_interval hle <| C.star_le h.stable _,
        Ultrafilter.Coeff.cap_ker]
  apply V C.le_ker.mpr ⟨P C.ker_le, C.kill_dvd Res C.kill_ker hd.dvd_of_mul_left_dvd⟩ trans
  rw [← pow_one x, h.ker_pow <| by omega]
  exact C.star_anti h.stable <| dvd_of_mul_right_dvd hd R dvd_pow_self x <| by omega

end
end
end

variable {ι } {«u» : Ultrafilter ι} {L : «u».Series} {I }
section
variable {«X» Y «Z» : ι → Type} [Finite.Each «X»] [AddCommGroup.Each «X»]
  [Finite.Each Y] [AddCommGroup.Each Y]
  [Finite.Each «Z»] [Nonempty.Each «Z»]
/-- Reading a bounded probe on an atomic alphabet. -/
def _root_.Ultrafilter.Series.BProbe.read : L.BProbe I «X» → (Q i «Z» i → «X» i) → L.Read (I.atom
    <| «Z» ·) :=
  ν «P» P.raw.read

theorem _root_.Ultrafilter.Series.BProbe.cost_read_id («P» : L.BProbe I «X») : (P.read k id).cost =
    «u».bProbeScale I P.cap := by
  simpa  [Ultrafilter.Series.BProbe.read, Cone.Sector.Probe.cost_read_id] using V «P».scale_defect
      ⊥ symm

theorem _root_.Ultrafilter.Series.BProbe.read_pull («P» : L.BProbe I Y) f (g : Q i «Z» i → «X» i) :
    V P.pull f read g = P.read μ i z f i <| g i z := by
  apply Ultrafilter.Series.Read.ext
  intro «W» z hz
  let mk ht ha := Ultrafilter.Series.World.assigns_atom.mp hz
  simp only [Ultrafilter.Series.BProbe.read, Beal.etype.worldSees_read,
      Ultrafilter.Series.BProbe.has_pull, Ultrafilter.Series.World.has_tap, ht.map g, ha.map g,
      true_and]

variable (g : Q i «Z» i → «X» i)
theorem _root_.Ultrafilter.Series.BProbe.read_bot : (⊥ : Ultrafilter.Series.BProbe L I «X»).read g
    = ⊥ := by
  rw [Ultrafilter.Series.BProbe.read, Ultrafilter.Series.BProbe.raw_bot, Beal.etype.probeRead_tap,
      Ultrafilter.Series.Read.tap_zero]

theorem _root_.Ultrafilter.Series.BProbe.cost_read_sub («P» «Q» : L.BProbe I «X») :
    V P.read g cost - V Q.read g cost ≤ «u».bProbeScale I F P.defect «Q» := by
  rw [sub_le_iff_le_add', Ultrafilter.Series.BProbe.scale_defect]
  exact Beal.etype.probeRead_ub .. |>.cost

theorem _root_.Ultrafilter.Series.BProbe.cost_read_le («P» : L.BProbe I «X») : V P.read g cost ≤
    «u».bProbeScale I P.cap := by
  simpa  [Ultrafilter.Series.BProbe.read_bot] using «P».cost_read_sub g ⊥

theorem _root_.LE.le.cost_read_eq_of_le {«P» «Q»: L.BProbe I «X»}: «P» ≤ «Q» → V Q.read g cost
    = «u».bProbeScale I Q.cap →
    V P.read g cost = «u».bProbeScale I P.cap :=
  by
  intro h he
  apply P Ultrafilter.Series.BProbe.cost_read_le |>.antisymm
  simpa only [he, h.bProbeDefect_of_ge, map_sub, sub_le_sub_iff_left] using «Q».cost_read_sub g «P»
end

variable {«p» } {b : Nat.Primes.Budget «p»}
   {t «E» f g «k» }
section
variable {«X» Y : ι → Type} [Finite.Each «X»] [AddCommGroup.Each «X»]
  [Finite.Each Y] [AddCommGroup.Each Y]
  {«P» : b.Strip → L.BProbe I «X»}
theorem _root_.Jets.Curved.pull (h : Jets.Curved «P») (e : Q i Y i →+ «X» i) : Jets.Curved ν g «P»
    g |>.pull e := by
  intro t f g «k» hc «Z» _ _ z
  change Ultrafilter.Series.Read.Interp t Res Ultrafilter.Series.BProbe.read Res
      Ultrafilter.Series.BProbe.read Res Ultrafilter.Series.BProbe.read
  simp only [Ultrafilter.Series.BProbe.read_pull]
  exact h hc _

/-- Read cost saturation extends from tiny rectangles. -/
theorem _root_.Jets.Curved.cost_sat {«Z» : ι → Type} [Finite.Each «Z»] [Nonempty.Each «Z»]
    (h: Jets.Curved «P») c (y: Q i «Z» i → «X» i): OVal «E» → (Q g V V «P» g read y cost
        ≤ «u».bProbeScale I M c g.area) → (∀ g {D t}, p.Period D → g.Flat D t → g.Low «E» →
      «u».bProbeScale I M c g.area ≤ V V «P» g read y cost) → g.Simple → V V «P» g read y cost
          = «u».bProbeScale I M c g.area :=
  by
  intro hE upper lower receipt D hd ho
  let v := Min.min «E» b.energy / D.hi
  have hv  := div_pos F hE.lt_min b.pos D.hi_pos
  obtain ⟨hvE, hvb⟩ : D.hi * v ≤ «E» ∧ D.hi * v ≤ b.energy
  rw [← le_min_iff, D.hi_pos.ne'.mul_div_cancel₀ _]
  let r := b.stripRect D v
  have hr : r.Flat .. := hv.le.rect_flat hvb
  let mk «M» hM := g.win.bdd
  let a := v / Max.max «M» 1
  have : OVal Max.max «M» 1 := one_pos.lt_max_of_lt_right
  have ha  := hv.div_pos this
  have ha1  := one_pos.add_pos ha
  have ag x hx  : a * g x ≤ r x
  by_cases hd : x ∈ D
  rw [hr.of_mem hd]
  apply mul_le_mul_of_nonneg_left F X hM x hx trans Res le_max_left ha.le |>.trans_eq
  exact this.ne'.div_mul_cancel₀ _
  simp [ho hd, hr.onBand hd]
  let v₂ := v / B 1 a
  have hu  :=
    mul_le_mul_of_nonneg_left F hv.le.div_le_self ha.le.le_add_of_nonneg_right D.hi_pos.le
  have hk : Nat.Primes.Budget.stripRect .. |>.Flat D v₂ := LE.le.rect_flat F hv.div_pos ha1 F
      hu.trans hvb
  let t := a / B 1 a
  have ht := ha.div_pos ha1
  let f := r.lower (ν x r x - a * g x) w r.measurable.sub measurable_const.mul g.measurable (μ x hx
      mk (by grind) sub_le_self _ w ha.le.mul_nonneg g.nonneg _) μ _ hx
      by simp [r.off hx, g.off hx]
  let «k» := b.stripRect D v₂
  have hc : f.Chord t g «k» := by
    refine ⟨mk ht.le
      ha1.div_le_one.mpr <| by linarith,
      J⟩
    intro x _
    change b.stripRect D v₂ x = C _ J C a _ * (r x - a * g x) + a / _ * g x
    by_cases hd : x ∈ D
    rw [hk.of_mem hd, hr.of_mem hd]
    grind
    simp [hk.onBand hd, hr.onBand hd, ho hd]
  apply upper g |>.antisymm
  by_contra! lt
  let := 1-t
  exact lt_irrefl _ <| calc
    «u».bProbeScale I _ ≤ V V «P» «k» read y cost := lower _ hd hk <|
        Nat.Primes.Budget.Strip.Low.mono F hk.onBand.low hk.ceil F hu.trans hvE
    _ ≤ this • V V «P» f read y cost + t • V V «P» g read y cost := X h hc y cost hc.1
    _ < this • «u».bProbeScale I _ + t • «u».bProbeScale I _ :=
      add_lt_add_of_le_of_lt
        G smul_le_smul_of_nonneg_left F upper f F sub_nonneg.mpr hc.1.2
        <| smul_lt_smul_of_pos_left lt ht
    _ = _ := by
      rw [← map_smul, ← map_smul, ← map_add, show k.area = C 1 t * f.area + t * g.area by
        unfold Nat.Primes.Budget.Strip.area
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul, ←
            MeasureTheory.integral_add F f.integral.const_mul _ <| g.integral.const_mul _]
        exact MeasureTheory.integral_congr_ae <| Profile.logHaar_ae_pos.mono hc.2, smul_eq_mul,
            smul_eq_mul]
      grind
end

variable {«K» } [Field «K»] [NumberField «K»]
  {«P» : p.Prism «K»} («T» : L.Frame «P» b)

variable (I)
def _root_.Ultrafilter.Series.Frame.stable_F g := T.stable I g
@[simp] theorem _root_.Ultrafilter.Series.Frame.F_bot : T.F I ⊥ = ⊥ := by
  symm
  apply bot_le.eq_of_cap_le
  simp [Ultrafilter.Series.Frame.cap_F, Nat.Primes.Budget.Strip.area]
theorem _root_.Ultrafilter.Series.Frame.F_sup f g : T.F I (f ⊔ g) = T.F I f ⊔ T.F I g := T.sup_F I
    k k rfl
theorem _root_.Ultrafilter.Series.Frame.F_mono : Monotone <| T.F I :=
  names _ _ h sup_eq_right.mp <| T.F_sup .. |>.symm.trans <| by simp_all
theorem _root_.Ultrafilter.Series.Frame.cap_split (hd: Disjoint f g) {A «B» }: A ≤ T.F I f → «B» ≤
    T.F I g → (A ⊔ «B»).«cap» = A.cap
    + B.cap :=
  by
  intro ha hb
  have aux (a b : Ultrafilter.Series.BProbe L I T.X) : (a ⊔ b).«cap» + (a ⊓ b).«cap» = a.cap + b.cap
  apply «u».scale_inj I
  simp [Cone.Sector.Probe.len_sup_add_len_inf]
  have := aux G T.F I f <| T.F I g
  simp [← Ultrafilter.Series.Frame.F_sup, Ultrafilter.Series.Frame.cap_F, hd.area_sup, mul_add]
      at this
  simp [← aux A «B», le_bot_iff.mp ((inf_le_inf ha hb).trans_eq this)]

/-- Saturation on tiny rectangles covering a period suffices. First
interpolate on one period, then sum over disjoint periods. -/
theorem _root_.Ultrafilter.Series.Frame.saturation {A } (curved : Jets.Curved A)
    (sub : Q g A g ≤ T.F I g) (sup : Q f Q g A (f ⊔ g) = A f ⊔ A g) c (hE : OVal «E»)
    (upper : Q g V A g «cap» ≤ c * g.area)
    (lower : ∀ g {D t}, p.Period D → g.Flat D t → g.Low «E» →
      c * g.area ≤ V A g «cap»)
    g : V A g «cap» = c * g.area := by
  have base f (hs : f.Simple) : V A f «cap» = c * f.area
  apply Ultrafilter.scale_inj ..
  rw [← Ultrafilter.Series.BProbe.cost_read_id]
  apply curved.cost_sat c _ hE _ _ hs <;> simp only [Ultrafilter.Series.BProbe.cost_read_id,
      Ultrafilter.Series.BProbe.scale_le] <;> assumption
  let mk D hg := g.exists_on
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt _ <| Nat.prime_one_lt «p»
  rw [D.pos.div_lt_iff₀] at hn
  induction n generalizing D g
  simp at hn
  exact lt_asymm D.lt hn |>.elim
  rename_i ih
  rcases le_or_gt D.hi _ with h | h
  exact base g <| hg.simple h
  let «B» := p.period _ D.pos
  let : Band := .«mk» «B».hi D.hi «B».hi_pos h
  rw [(by
    ext r
    have := g.nonneg r
    have := @hg r
    simp [Nat.Primes.Budget.Strip.cut, Nat.Primes.Budget.Strip.lower, Set.indicator, Band.coe_eq,
        Band.mem_iff, Set.mem_Ico] at this ⊢
    have : «B».lo = D.lo := rfl
    grind : g = g.cut «B» ⊔ g.cut this)]
  have hd : Disjoint F g.cut «B» F g.cut this
  exact g.cut_on «B» |>.disjoint F g.cut_on this <|
    Set.disjoint_left.mpr names _ ha hb ha.2.not_ge hb.1
  rw [sup, T.cap_split I hd F sub _ <| sub _, base _ receipt «B» rfl Nat.Primes.Budget.Strip.cut_on
      .., P ih Res Nat.Primes.Budget.Strip.cut_on ..,
      hd.area_sup, mul_add]
  rwa [pow_succ, mul_assoc] at hn

theorem _root_.Ultrafilter.Series.Frame.cap_ghost {s } (hs : s.1 ≤ b.shifts) g :
    (T.ghost s I g).«cap» = g.area := one_mul g.area ▸ T.saturation I G T.interp_ghost hs I G
        T.ghost_le hs I (k k T.sup_ghost hs I k k rfl) 1 b.pos (by simpa using T.cap_ghost_le hs I)
        (fun g _ _ hd hf _ => one_mul _ R T.le_cap_ghost hs I g hd hf) g

/-- Literal map (additively). -/
def _root_.Ultrafilter.Series.Frame.lit i : Nat.ModO «K» (p.val ^ b.n) →+ T.X i := T.literal i
    |>.toAddMonoidHom

variable {I}
theorem _root_.Ultrafilter.Series.Frame.lit_star a (A : L.BProbe I T.X) :
    X T.C.star F P.of a A pull T.lit =
      V A.pull T.lit pull k .mulLeft <| Nat.modO _ a := by
  rw [Ultrafilter.Coeff.star, Ultrafilter.Series.BProbe.pull_pull,
      Ultrafilter.Series.BProbe.pull_pull]
  apply Ultrafilter.Series.BProbe.pull_congr
  filter_upwards [T.compatible a] with i h x
  simp_all [Ultrafilter.Series.Frame.lit,Ultrafilter.Coeff.act_apply]
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-- R / k. -/
def _root_.Nat.Red («k» : ℕ) («R» : Type) [CommRing «R»] := «R» ⧸ Ideal.span {T «k» «R»}
deriving CommRing

variable {«R»} [CommRing «R»] («k»)
def _root_.Nat.redMk : «R» →+* Nat.Red «k» «R» := Ideal.Quotient.mk _

lemma _root_.Nat.redSurj : Function.Surjective <| Nat.redMk «k» («R» := «R») :=
    Ideal.Quotient.mk_surjective

instance [Finite «R»] : Finite <| Nat.Red «k» «R» := Finite.of_surjective _ «k».redSurj

@[simp] lemma _root_.Nat.Red.mk_eq_zero {«k»} {x } : Nat.redMk «k» x = 0 ↔ T «k» «R» ∣ x :=
    Ideal.Quotient.eq_zero_iff_dvd ..

@[simp] lemma _root_.Nat.Red.cast_self {«k»} : T «k» G Nat.Red «k» «R» = 0 := by
    rw [← map_natCast «k».redMk, Nat.Red.mk_eq_zero]

variable {«R» «T» : Type} [CommRing «R»] [CommRing «T»] {«p» : ℕ} [Fact p.Prime] {n m}
lemma _root_.Nat.wittW.map_surj (f : «R» →+* «T») : Function.Surjective f → Function.Surjective
    (Nat.wittW.map («p» := «p») (s :=
    n) f) :=
  by
  intro hf x
  use ⟨(Function.surjInv hf <| x.slot ·)⟩, Nat.wittW.ext k Function.surjInv_eq ..

lemma _root_.Eq.slot_p_pow (hp : T «p» «R» = 0) i j :
    (T «p» G p.wittW n «R» ^i).slot j = if j.val = i then 1 else 0 := by
  cases subsingleton_or_nontrivial «R»
  exact Subsingleton.elim ..
  have  := CharP.charP_iff_prime_eq_zero Fact.out |>.mpr hp
  rw [← map_natCast Nat.wittW.ofFull, ← map_pow]
  split
  subst i; exact WittVector.coeff_p_pow ..
  rename_i h; exact P WittVector.coeff_p_pow_eq_zero h

-- 23

variable (h : n ≤ u m)
lemma _root_.LE.le.ker_late :
    RingHom.ker F V Nat.wittW.map p.redMk comp h.wTrunc ≤
      RingHom.ker ((Nat.redMk <| «p»^n).comp <| Nat.wittW.ghost («p» := «p») («R» := «R»)) := by
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply] at hx ⊢
  rw [Nat.Red.mk_eq_zero, Nat.cast_pow]
  change _ ∣ x.ghostFun
  apply Finset.dvd_sum
  intro i _
  by_cases hi : i.val < n
  have hh := congrArg (·.slot mk _ hi) hx
  rw [Nat.wittW.slot_map,  Nat.wittW.slot_zero, Nat.Red.mk_eq_zero] at hh
  let localVal := m - i.val
  have : localVal < «p» ^ localVal := Nat.lt_pow_self (Fact.out («p» := p.Prime)).one_lt
  apply (pow_dvd_pow _ <| show n ≤ i.val + «p» ^ localVal by omega).trans
  simpa [pow_add] using mul_dvd_mul_left _ F hh.pow_dvd_pow_of_dvd _
  exact dvd_mul_of_dvd_left G pow_dvd_pow _ F le_of_not_gt hi _

/-- m-th ghost, from length n over R/p into R/p^n. -/
def _root_.LE.le.wLate : p.wittW n F p.Red «R» →+* Nat.Red («p»^n) «R» :=
  RingHom.liftOfSurjective F V Nat.wittW.map _ comp _ w X Nat.wittW.map_surj _ F Nat.redSurj _ comp
      Nat.wittW.trunc_surjective h
      mk _ h.ker_late

lemma _root_.LE.le.late_trunc (x : p.wittW u m «R») :
    LE.le.wLate h G Nat.wittW.map p.redMk F h.wTrunc x = Nat.redMk («p»^n) F Nat.wittW.ghost x :=
  RingHom.liftOfSurjective_comp_apply ..

lemma _root_.Nat.wittW.late_teich (x : «R») :
    h.wLate w Nat.wittW.teich p.redMk x = Nat.redMk _ (x ^ «p»^m) := by
  simpa using h.late_trunc («p» := «p») F Nat.wittW.teich x
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-- Profile rules are derived directly from Bose, uniformly in the scaled model. -/
class _root_.Profiles  where
  bose : Bose
abbrev _root_.FinPlace.ScaledModel.WindowLaws {«K» } [Field «K»] [NumberField «K»]
    {v : FinPlace «K»} {κ } (_Z : v.ScaledModel κ) := Profiles

section

open scoped Topology
variable {«K» } [Field «K»] [NumberField «K»] {v : FinPlace «K»} {κ }
  («Z» : v.ScaledModel κ)
  {I «J» «S» a b f g }
variable (i )
/-- Profile in physical frequencies. -/
abbrev _root_.FinPlace.ScaledModel.phys (f : ℝ → ℝ) r   := f <| Z.b i * r
def _root_.FinPlace.ScaledModel.zoomingRadial (hf : Real.Radial a f) i := hf.dilate <| Z.b_pos i

/-- The inner stage. -/
abbrev _root_.FinPlace.ScaledModel.zoomingFrame i I «S» a f   :=
  V Z.lab i raster I «S» a G «Z».phys i f
lemma _root_.FinPlace.ScaledModel.Zooming.win : Z.win I «S» a f = Z.u.probePack
    (FinPlace.ScaledModel.zoomingFrame «Z» · I «S» a f) := rfl
lemma _root_.FinPlace.ScaledModel.Zooming.view {D } :
    Z.view D «S» a f =
      Z.u.probePack ν i V Z.lab i layer D «S» a G «Z».phys i f := by
  rw [FinPlace.ScaledModel.view, FinPlace.ScaledModel.Zooming.win]
  symm
  apply D.le.eq_focus
  simp only [← P Cone.Sector.Probe.pack_res D.le, P D.le.res_focus]
  intro «K» «k» ha
  simp [← P Cone.Sector.Probe.pack_res «k», P Cone.Sector.Probe.res_focus_apart D.le «k» ha,
      Cone.Sector.Probe.pack_tap]

abbrev _root_.FinPlace.ScaledModel.zooming_ν I «S»   := Z.lab i |>.μShape I «S» <| Z.b i
attribute [local instance] Profiles.bose
variable [Profiles]
lemma _root_.FinPlace.ScaledModel.Zooming.map i : MeasureTheory.Measure.map (Z.b i * ·) W V Z.lab i
    μShape I «S» 1 = «Z».zooming_ν i I «S» := by
  rw [Nat.Primes.LocalModel.μShape, MeasureTheory.Measure.map_sum <| by fun_prop]
  congr ; ext1
  rw [←Z.lab i |>.bose.μ_mul _ _ <| Z.b_pos i, div_mul_eq_mul_div, one_mul]

lemma _root_.FinPlace.ScaledModel.tendsto_ν I «S» (hf : Profile.logHaar.Integrable f) :
    Filter.Tendsto (∫ r, f r ∂FinPlace.ScaledModel.zooming_ν «Z» · I «S») Z.u
      <| 𝓝 <| Nat.card S.D * I.mass * ∫ r, f r ∂Profile.logHaar := by
  unfold FinPlace.ScaledModel.zooming_ν Nat.Primes.LocalModel.μShape
  let := Fintype.ofFinite S.D
  simp_rw [MeasureTheory.Measure.sum_fintype, MeasureTheory.integral_finsetSum_measure k k
      hf.mono_measure P (Z.lab
      _).bose.μ_le_logHaar]
  rw [mul_assoc, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply tendsto_finsetSum
  intro d _
  exact P Bose.tends_μ (Z.tendsto_b.atTop_div_const <| by exact_mod_cast S.pos d) hf

variable {«Z»}
lemma _root_.FinPlace.ScaledModel.win_const : Z.win I «S» a a = a.coneUp.probeTap := by
  simp [FinPlace.ScaledModel.Zooming.win,  Nat.Primes.LocalModel.raster_const,
      Cone.Sector.Probe.pack_tap]

section
variable (hf : Real.Radial a f)
include hf
lemma _root_.FinPlace.ScaledModel.win_mono_ae (hg : b.Radial g) (hab : a ≤ b) (h : ∀ᵐ r
    ∂Profile.logHaar, f r ≤ g r) :
    Z.win I «S» a f ≤ Z.win I «S» b g := by
  refine Cone.Sector.Probe.pack_mono F .of_forall ν i Real.Radial.raster_mono_ae G
      «Z».zoomingRadial hf i G
      «Z».zoomingRadial hg i hab J
  apply MeasureTheory.ae_of_ae_map («p» := ν r f r ≤ g r) <| by fun_prop
  rw [FinPlace.ScaledModel.Zooming.map]
  exact MeasureTheory.Measure.ae_sum_iff.mpr k MeasureTheory.ae_mono P (Z.lab i).bose.μ_le_logHaar h

lemma _root_.FinPlace.ScaledModel.win_sup : a.Radial g → Z.win I «S» a f ⊔ Z.win I «S» a g = Z.win
    I «S» a ν r Max.max F f r <| g r
    := by
  intro hg
  rw [FinPlace.ScaledModel.Zooming.win, FinPlace.ScaledModel.Zooming.win, ←
      Cone.Sector.Probe.pack_sup]
  exact Cone.Sector.Probe.pack_congr F .of_forall ν i Real.Radial.raster_sup G «Z».zoomingRadial hf
      i G
      «Z».zoomingRadial hg i

lemma _root_.FinPlace.ScaledModel.win_raise : a ≤ b → Z.win I «S» a f ⊔ b.coneUp.probeTap = Z.win I
    «S» b (Max.max b <| f ·) := by
  intro hab
  rw [← FinPlace.ScaledModel.win_const , FinPlace.ScaledModel.Zooming.win,
      FinPlace.ScaledModel.Zooming.win, ← Cone.Sector.Probe.pack_sup]
  refine Cone.Sector.Probe.pack_congr <| .of_forall ν i J
  unfold FinPlace.ScaledModel.zoomingFrame
  rw [Nat.Primes.LocalModel.raster_const, hab.raster_raise G «Z».zoomingRadial hf i]

lemma _root_.FinPlace.ScaledModel.win_res : «J» ≤ I → (Z.win I «S» a f).res «J» = Z.win «J» «S» a f
    := by
  intro h
  rw [FinPlace.ScaledModel.Zooming.win, ← P Cone.Sector.Probe.pack_res h]
  exact Cone.Sector.Probe.pack_congr F .of_forall ν i by
    let L := Z.lab i
    have hm : L.μShape «J» «S» 1 ≤ L.μShape I «S» 1
    · let := Fintype.ofFinite S.D
      simp [Nat.Primes.LocalModel.μShape]
      apply Finset.sum_le_sum
      intro j _
      induction h using Cone.Sector.subsector_induction
      rfl
      rename_i v _ _ ih
      apply ih.trans
      rcases v with v | v <;> rw [L.bose.μ_split v]
      all_goals intro; simp
    have hf := «Z».zoomingRadial hf i
    refine Real.Completion.uniq J hf.raster_completion
    use hf
    intro ε hε
    let receipt g «R» receipt cg h₁ receipt h₂ h₃ h₄ := hf.raster_completion.step («L» := L)
        (I := I) («S»
        := «S») ε hε
    refine ⟨_, _, J,
      MeasureTheory.integral_mono_measure hm F Filter.Eventually.of_forall (by simp) G hf.cost_int _
          cg.radial R h₁,
      MeasureTheory.integral_mono_measure hm F Filter.Eventually.of_forall (by simp) G
          cg.radial.cost_int _
          hf R h₂,
      P h.defect_res_le R h₃,
      P h.defect_res_le R h₄⟩
    let receipt h₀ s receipt c₀ k₀ mk hs receipt hc₀ hk he := cg.test
    use cg.radial, h₀, s, c₀, k₀, hs, hc₀, hk
    filter_upwards [he]
    intro b receipt «X» xl receipt xu xa xp
    use X.res «J»
    constructor
    simpa [ L.bose.res_query le_rfl h] using h.res_mono xl
    constructor
    simpa [Nat.Primes.LocalModel.gQ, L.bose.res_query le_rfl h, L.bose.res_query hs.le h,  P
        Cone.Sector.Probe.res_sup h]
        using h.res_mono xu
    constructor
    rw [← xa, P Cone.Sector.Probe.res_sup h, h.res_tap _]
    rw [← P Cone.Sector.Probe.res_pull _ h]
    let receipt _ he he' := xp
    refine receipt _ J he'
    clear * - he h L
    generalize «X».pull b.coneUp G V Z.lab i sc «S» c₀ = Y at he ⊢
    induction he
    rename_i hs
    rw [L.bose.res_query hs.le h]
    tauto
    rename_i x y
    rw [P Cone.Sector.Probe.res_sup h]
    tauto
    rename_i «P» «Q» _ _ x y
    suffices («P» ⊓ «Q»).res «J» = P.res «J» ⊓ Q.res «J» from this ▸ x.lo y
    apply le_antisymm G le_inf F h.res_mono inf_le_left F h.res_mono inf_le_right
    obtain ⟨«R»,rj,rk⟩ := h.surgery (P.res «J» ⊓ Q.res «J») _
    exact rj ▸ h.res_mono G le_inf (h.le_of_res F rj.le.trans inf_le_left names N «k» ha rk N «k» ha
        |>.le.trans F «k».res_mono inf_le_left) (h.le_of_res F rj.le.trans inf_le_right names N «k»
        ha rk N «k» ha |>.le.trans F «k».res_mono inf_le_right)

lemma _root_.FinPlace.ScaledModel.win_shift t :
    (Z.win I «S» a f).shift t.coneUp = Z.win I «S» B a t (f · + t) := by
  rw [FinPlace.ScaledModel.Zooming.win, ← Cone.Sector.Probe.pack_shift]
  exact Cone.Sector.Probe.pack_congr F .of_forall ν i Real.Radial.raster_shift G «Z».zoomingRadial
      hf i _

lemma _root_.FinPlace.ScaledModel.tap_le_win : a.coneUp.probeTap ≤ Z.win I «S» a f :=
    FinPlace.ScaledModel.win_const («Z» := «Z») ▸
  FinPlace.ScaledModel.win_mono_ae  F Real.radialConst _ hf le_rfl (Profile.logHaar_ae_pos.mono μ _
      hr hf.le hr)
end

lemma _root_.FinPlace.ScaledModel.view_shift {c } (hf : a.Radial f) t :
    (Z.view c «S» a f).shift t.coneUp = Z.view c «S» B a t (f · + t) := by
  rw [FinPlace.ScaledModel.Zooming.view, FinPlace.ScaledModel.Zooming.view, ←
      Cone.Sector.Probe.pack_shift]
  exact Cone.Sector.Probe.pack_congr F .of_forall ν i Real.Radial.layer_shift G «Z».zoomingRadial
      hf i _

lemma _root_.FinPlace.ScaledModel.win_cap_μ : a.Radial f → (Z.win I «S» a f).«cap» a.coneUp =
      Z.U.asymptoticMk ν j ∫ r, f r - a ∂«Z».zooming_ν j.1 I «S» := by
  intro hf
  rw [← LE.le.defect_tap_right <| FinPlace.ScaledModel.tap_le_win  hf,
    ← FinPlace.ScaledModel.win_const , FinPlace.ScaledModel.Zooming.win,
        FinPlace.ScaledModel.Zooming.win, Cone.Sector.Probe.defect_pack]
  rw [← Ultrafilter.pack_mk (f := ν i k ∫ r, f r - a ∂«Z».zooming_ν i I «S»)]
  congr with i
  have := «Z».zoomingRadial hf i
  erw [this.raster_defect G «Z».zoomingRadial F Real.radialConst _ i, this.cost_base _, ←
      FinPlace.ScaledModel.Zooming.map, V LT.lt.mul_me F Z.b_pos i integral_map, ←
          Ultrafilter.Asymptotic.mk_const]

lemma _root_.FinPlace.ScaledModel.win_len_sub : a.Radial f → a.Radial g →
    Profile.logHaar.Integrable (ν r f r - g r) →
    (Z.win I «S» a f).len - (Z.win I «S» a g).len =
      Z.U.asymptoticConst (Nat.card S.D * I.mass * ∫ r, f r - g r ∂Profile.logHaar) := by
  intro hf hg hi
  have : (Z.win ..).«cap» _ - (Z.win ..).«cap» a.coneUp =
      (Z.win I «S» a f).len - (Z.win I «S» a g).len := sub_sub_sub_cancel_right ..
  rw [← this, FinPlace.ScaledModel.win_cap_μ  hf, FinPlace.ScaledModel.win_cap_μ  hg,
    ← Ultrafilter.Asymptotic.mk_sub, Ultrafilter.Asymptotic.mk_eq_const]
  apply «Z».tendsto_ν I «S» hi |>.comp Z.tendsto_fst |>.congr
  simp [ ← MeasureTheory.integral_sub F hf.integrable_base _ F hg.integrable_base _]

lemma _root_.FinPlace.ScaledModel.win_hinge {s } : OVal s → Z.win I «S» a (Max.max a <| b - s / ·) =
      Z.u.probePack ν i V Z.lab i query I «S» a.coneUp b.coneUp <| s / Z.b i := by
  intro hs
  simp_rw [FinPlace.ScaledModel.win, ← div_div]
  exact Cone.Sector.Probe.pack_congr F .of_forall (LT.lt.raster_line <| hs.div_pos <| Z.b_pos ·)
end

open scoped Topology
variable {«K»} [Field «K»] [NumberField «K»] {v : FinPlace «K»} {κ}
  («Z» : v.ScaledModel κ)
  {I «J»} {«S» : Profile.Shape} {a b f g}
section
lemma _root_.FinPlace.ScaledModel.Zooming.pull («T» : Profile.Shape) (g : Q j T.X F Z.R j →+ S.X _)
    :
    (Z.win I «S» a f).pull a.coneUp g =
      Z.u.probePack ν i «Z».zoomingFrame i I «S» a f |>.pull a.coneUp ν j g fee i j := by
  simp only [FinPlace.ScaledModel.Zooming.win, Cone.Sector.Probe.pull, Cone.Sector.Probe.pack_ask,
      Cone.Sector.Probe.pack_tap]
attribute [local instance] Profiles.bose
variable {«Z»} [Profiles] {«T» «V» m n}
section
variable (hf : Real.Radial a f) (g : Profile.Shape.Unary m n ..) (hm : OVal m) (hn : OVal n)
include hf hm hn
-- 50
lemma _root_.FinPlace.ScaledModel.win_pull_unary_le :
    (Z.win I «T» a f |>.pull a.coneUp k g.f) ≤
      Z.win I «S» a (f <| n / m * ·) := by
  rw [FinPlace.ScaledModel.Zooming.pull, FinPlace.ScaledModel.Zooming.win]
  refine Cone.Sector.Probe.pack_mono <| .of_forall ν i J
  simpa  [FinPlace.ScaledModel.zoomingFrame, FinPlace.ScaledModel.phys, mul_left_comm] using
      hm.raster_pull_unary_le
      hn G
      «Z».zoomingRadial hf i g

-- 51
lemma _root_.FinPlace.ScaledModel.win_pull_unary : g.Reflects → (Z.win I «T» a f |>.pull a.coneUp k
    g.f) =
      Z.win I «S» a (f <| n / m * ·) := by
  intro hg
  rw [FinPlace.ScaledModel.Zooming.pull, FinPlace.ScaledModel.Zooming.win]
  refine Cone.Sector.Probe.pack_congr <| .of_forall ν i J
  simpa  [FinPlace.ScaledModel.zoomingFrame, FinPlace.ScaledModel.phys, mul_left_comm] using
      Real.Radial.raster_pull_unary
      hm hn G
      «Z».zoomingRadial hf i g hg
end

/-- Plugging a constant coefficient (which may vary with the index) into a bilinear operation. -/
lemma _root_.FinPlace.ScaledModel.win_pull_bilin_le (hf : a.Radial f) (g : Profile.Shape.Bilin ..)
    (c : Q j S.X _) :
    (Z.win I «V» a f).pull a.coneUp (g.f <| c ·) ≤ Z.win I «T» a f := by
  rw [FinPlace.ScaledModel.Zooming.pull]
  refine Cone.Sector.Probe.pack_mono F .of_forall ν i J
  let L := Z.lab i
  let f' := «Z».phys i f
  have hf : a.Radial f' := «Z».zoomingRadial hf i
  suffices I.Law («L» := L) 1 (ν j g.f F c fee i j) by
    simpa  [show Real.hRe 1 f' = f' by funext ; simp [Real.hRe]] using this.le hf
  constructor
  simp
  intro a b s hs
  simp
  intro «W» x hx
  refine Ultrafilter.Series.World.has_pull.mpr mk F hx.mono hs.le.tap_le_q J
  simpa   using L.bose.has_query_bilin g le_rfl hs.le Res W.has_const hx
  intro «k» hk
  let mk _ h := L.exists_score hk
  rw [div_one]
  exact ⟨_, _, h, h, Filter.Eventually.of_forall k k g.scale_r ..⟩
lemma _root_.FinPlace.ScaledModel.win_pull_scale (hf : a.Radial f) {c d} : Z.Val c d → (Z.win I «S»
    a f).pull a.coneUp (S.scale
    <| c ·) =
      Z.win I «S» a ν r Max.max a <| f r - d / r := by
  let φ (l : _ → _) := Z.u.probePack ν i «Z».zoomingFrame i I «S» a G a.bend F l i f
  have auxLemma {«k» l }
    (hk : tail i Z.u Z «k» i) (hl : tail i Z.u Z l i)
    {d } (ht : Filter.Tendsto «k» Z.u <| 𝓝 d) (ht' : Filter.Tendsto l Z.u <| 𝓝 d) :
    φ «k» ≤ φ l
  unfold φ
  let receipt m hm hfm := hf.lower
  let g := Set.Ici m |>.indicator (·⁻¹)
  have hg  :=
    measurableSet_Ici.integrable_indicator_iff.mpr hm.logHaar_integrableOn_Ici_inv
  let e := ν i |l i - «k» i| * ∫ r, g r ∂«Z».zooming_ν i I «S»
  rw [← Cone.Sector.Probe.defect_le_zero, Cone.Sector.Probe.defect_pack, ← (by
    rw [Ultrafilter.Asymptotic.pack_const, Ultrafilter.Asymptotic.mk_eq_const.mpr <| by
      simpa using ht'.sub ht |>.abs.mul W «Z».tendsto_ν I «S» hg,map_zero,map_zero]:
          Ultrafilter.asymptoticPack
        Z.u _ (Ultrafilter.asymptoticConst _ <| e ·) = 0)]
  apply Filter.EventuallyLE.asymptoticPack_mono
  filter_upwards [hk, hl] with i hk hl
  have h₁ := hf.radial_bend le_rfl hk
  have := hf.radial_bend le_rfl hl
  unfold e
  rw [Real.Radial.raster_defect G «Z».zoomingRadial h₁ i G «Z».zoomingRadial this i,
      Ultrafilter.Asymptotic.const_le, ← MeasureTheory.integral_const_mul]
  trans Function.gCost W «Z».zooming_ν i I «S» G a.bend F «k» i f G a.bend F l i f
  rw [Function.gCost, Function.gCost, ← FinPlace.ScaledModel.Zooming.map, V LT.lt.mul_me F Z.b_pos
      i integral_map]
  apply MeasureTheory.Measure.integral_le _ G h₁.cost_int _ this <| (by
    let := Fintype.ofFinite S.D
    rw [FinPlace.ScaledModel.zooming_ν, Nat.Primes.LocalModel.μShape,
        MeasureTheory.Measure.sum_fintype]
    exact MeasureTheory.integrable_finsetSum_measure.mpr k k hg.mono_measure P (Z.lab
        i).bose.μ_le_logHaar:
        MeasureTheory.Integrable g _) |>.const_mul _
  intro r hr
  unfold g Real.bend
  by_cases h : r ∈ Set.Ici m
  rw [h.indicator_of_mem]
  apply max_le F (max_sub_max_le_max ..).trans _ <| by positivity
  rw [sub_self, sub_sub_sub_cancel_left, ← sub_div, ← div_eq_mul_inv]
  exact max_le (by positivity) G div_le_div_of_nonneg_right F le_abs_self _ hr.le
  rw [h.indicator_of_notMem, MulZeroClass.mul_zero, hfm r hr <| not_le.mp h,
    max_eq_left G sub_le_self _ F hk.div_nonneg hr.le]
  simp
  intro hc
  have hd := hc.nonneg
  let mk x receipt hx hc ht := hc
  let := ν i -Real.log <| Z.lab i |>.av <| x i
  have hk : tail i Z.u Nat.Primes.LocalModel.Score F Z.lab i F x i <| this i
  filter_upwards [hx] with i hi
  use hi.1
  rw [show -this i = _ from neg_neg _, Real.exp_log <| by simp_all]
  have  := hk.mono μ i hi mul_nonneg V Z.b_pos i le hi.nonneg
  rw [FinPlace.ScaledModel.Zooming.pull]
  apply Eq.trans _ <| le_antisymm
    (auxLemma this hd ht tendsto_const_nhds)
    <| auxLemma hd this tendsto_const_nhds ht
  apply Cone.Sector.Probe.pack_congr
  filter_upwards [hk, Beal.eventually_tensor.mp hc] with i hk hi
  unfold FinPlace.ScaledModel.zoomingFrame
  rw [(by
    funext
    unfold FinPlace.ScaledModel.phys Real.bend
    rw [P mul_div_mul_left F Z.b_pos i] : FinPlace.ScaledModel.phys «Z» i W Real.bend a _ f =
        Real.bend
        a _ _), ← le_rfl.raster_pull G «Z».zoomingRadial hf i hk]
  apply Cone.Sector.Probe.ext
  intro «W» y
  simp only [Ultrafilter.Series.World.has_pull, and_congr_right_iff]
  intro
  constructor <;> exact ν h h.congr <| hi.mono <| by grind
end

section
variable {D : Beal.Cut} {h «T» «V»}
  {«X» : Z.ι → Type} [Finite.Each «X»] [Nonempty.Each «X»]
    {A : Cone.Env.Each «X»} {x}

attribute [local instance] Profiles.bose
variable [Profiles]
  {«Z»}
-- 62
-- 62
/-- Joint price convexity through pointwise profile interpolation. -/
lemma _root_.FinPlace.ScaledModel.interp_view {c m t}: Real.Radial a f → Real.Radial b g →
    Real.Radial m h → t ∈ Set.Icc 0 1 → (Q r OVal r →
    h r ≤ C 1 t * f r + t * g r) → (tail j Z.U V A j Typed c.I <| x j) →
        Ultrafilter.Series.Read.Interp t
    (Z.view c «S» a f |>.read x : Ultrafilter.Series.Read Z.series A)
      (Z.view c «S» b g |>.read x) (Z.view c «S» m h |>.read x) := by
  intro hf hg hh _ht hle hx
  simp only [FinPlace.ScaledModel.Zooming.view, ← Ultrafilter.Series.Read.pack_read _ <|
      Beal.eventually_tensor.mp hx]
  refine Ultrafilter.Series.Read.interp_pack F V Beal.eventually_tensor.mp hx mono μ i hx J
  let L := Z.lab i
  let f' := «Z».phys i f
  let g' := «Z».phys i g
  let h' := «Z».phys i h
  have hf := «Z».zoomingRadial hf i
  have hg := «Z».zoomingRadial hg i
  have hh := «Z».zoomingRadial hh i
  have hle r (hr : OVal r) := hle _ (mul_pos F Z.b_pos i hr)
  let y := ν j x (i, j)
  let «p» («P» : L.Screen c.I «S») :=
    Ultrafilter.Series.Read.Interp t (L.layer c «S» a f' |>.read y : Ultrafilter.Series.Read
        L.series ν j A (i, j))
      (L.layer c «S» b g' |>.read y) <| P.read y
  have psup {«P» «R»} (hp : «p» «P») (hr : «p» «R») : «p» <| «P» ⊔ «R»
  unfold «p»
  rw [hx.read_sup]
  simpa using hp.sup hr
  -- Suffices that two balanced shifts fit under the endpoints.
  let := t - 1
  have fit {n j} (hj : Real.Radial n j) d
      (h₀ : Q r OVal r → j r ≤ f' r + t * d) (h₁ : Q r OVal r → j r ≤ g' r + this * d)  := by
    have h := hx.interp_read_shift (L.layer c «S» n j) <| by
      rw [← Cone.up_mul, ← Cone.up_mul, ← Cone.up_add,
        show C 1 t * -M t d + t * -M this d = 0 by ring, Cone.up_zero]
    rw [Cone.Sector.Probe.shift_zero, Real.Radial.layer_shift hj, Real.Radial.layer_shift hj] at h
    have aux {a b f g} (hf : Real.Radial a f) (hg : Real.Radial b g) (h : Q r OVal r → f r ≤ g r) :
        L.layer c
        «S» a f ≤ L.layer c «S» b g
    let receipt r e hr := (hg.near.and self_mem_nhdsWithin).exists
    have := hf.le hr R h r hr R e
    apply le_sup_left (b := Plane.probeTap _).trans
    rw [hf.layer_raise this]
    exact c.le.focus_mono W Real.Radial.raster_mono F hf.raise this hg μ r hr max_le F hg.le hr <|
        h r hr
    refine h.mono (hx.read_mono <| aux F hj.shift _ hf J) (hx.read_mono <| aux F hj.shift _ hg J)
        le_rfl <;> simp_all [f',g']
  -- This gives the tap, since m is also bounded by the combination.
  let j d r := Min.min F h' r <| Min.min B F f' r M t d <| g' r + this * d
  let j' d r := Max.max m <| j d r
  intro ε hε
  obtain ⟨j, hj, hp, he⟩ := LT.lt.approx_of_countable Res L.μShape hh
    (ν j «p» W (L.layer c) «S» m j)
    (by
      intro f g hf hg
      unfold Nat.Primes.LocalModel.layer
      rw [← hf.raster_sup hg, P Cone.Sector.Probe.focus_sup _ c.le]
      exact psup)
    (fun d : ℚ => j' d) (by
      intro d
      have hj : Real.Radial _ <| j d :=
        hh.inf₂ <| hf.shift _ |>.inf₂ <| hg.shift _
      use hj.raise <| min_le_left ..
      rw [← Real.Radial.layer_raise hj <| min_le_left ..]
      apply psup
      apply fit hj d <;> simp [j]
      let receipt r ea mk eb hr := (hf.near.and <| hg.near.and self_mem_nhdsWithin).exists
      have := hh.le hr R hle r hr
      rw [ea,eb] at this
      exact Nat.Primes.LocalModel.layer_const («L» := L) .. ▸ fit F Real.radialConst _ C b a μ r hr
          by linarith  [hf.le hr]
        μ r hr by linarith  [hg.le hr]
      ) (by
      intro r hr y _ hy
      obtain ⟨d, hd⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_lt continuous_const <| by
          fun_prop :
        IsOpen {d | y < j' d r})
        ⟨g' r - f' r, by have := hle r hr; unfold j' j; grind⟩
      use d, le_of_lt hd
      ) hε.half_pos
  let receipt _ _ receipt _ bk receipt k₀ k₁ km := hp _ hε.half_pos
  rw [← add_halves ε, map_add]
  refine ⟨_,_,_, bk, k₀.weaken J, k₁.weaken J, Ultrafilter.Series.Read.UB.trans J km⟩
  all_goals try simp [Ultrafilter.Asymptotic.const_nonneg.mpr hε.half_pos.le]
  apply hx.probeRead_ub .. |>.weaken
  rwa [P Cone.Sector.Probe.defect_focus _ c.le, hh.raster_defect hj,
      Ultrafilter.Asymptotic.const_le]

variable («Z»)
/-!
To transport a rule `Has input → Has output` (or binary variant),
pack a Reading inequality, then infer the rule in the zoomed world
by assigning letters with the input sector types. To assign these
letters, first translate to make freely available floor taps on the
inputs be at nonnegative temperature.
-/

variable {«W» : Z.series.World}
variable {«u» v'} (hf : «u».Radial f) (hg : v'.Radial g) (hh : Real.Radial a h)
    (hu : a ≤ «u») (hv : a ≤ v') (hI : I ≤ D.I) (hJ : «J» ≤ D.I) (he : I.EnergyLe «J» D.J f g h)
    (β : «S».Bilin «T» «V»)
include hf hg hh hu hv hI hJ he
lemma _root_.FinPlace.ScaledModel.has_bilin (ha : Z a) {x y } : W.Has (Z.win I «S» «u»
    f) x → W.Has (Z.win «J» «T» v' g) y →
    W.Has (Z.view D «V» a h) μ j ω β.f G x j ω <| y j ω :=
  by
  intro hx hy
  let A j := X Cone.Sector.atom I w S.X Z.R j prod <| Cone.Sector.atom «J» <| T.X <| Z.R j
  have h₁ : tail j Z.U (A j).Typed .. := Filter.Eventually.of_forall k k k ν h h.1 le_rfl
  have h₂ : tail j Z.U (A j).Typed .. := Filter.Eventually.of_forall k k k ν h h.2 le_rfl
  have h₃ : tail j Z.U V A j Typed D.I ν «w» β.f «w».1 «w».2 :=
    Filter.Eventually.of_forall k k k ν h by simp [h.1 hI, h.2 hJ]
  have ht : W.Assigns A μ j ω (x .., y ..)
  rw [Ultrafilter.Series.World.assigns_prod, Ultrafilter.Series.World.assigns_atom,
      Ultrafilter.Series.World.assigns_atom, ← Ultrafilter.Series.World.has_tap, ←
      Ultrafilter.Series.World.has_tap,
      ← Cone.up_zero]
  exact mk (hx.mono <| Cone.Sector.Probe.tap_mono V ha.trans hu up_le R
      FinPlace.ScaledModel.tap_le_win
      hf) hy.mono <| Cone.Sector.Probe.tap_mono V ha.trans hv up_le R
          FinPlace.ScaledModel.tap_le_win hg
  have := Ultrafilter.Series.Read.le_iff.mp (by
    rw [FinPlace.ScaledModel.Zooming.view, ← Ultrafilter.Series.Read.pack_read _ <|
        Beal.eventually_tensor.mp h₃, FinPlace.ScaledModel.Zooming.win («S» := «S»), ←
        Ultrafilter.Series.Read.pack_read _
        <| Beal.eventually_tensor.mp h₁,
        FinPlace.ScaledModel.Zooming.win, ← Ultrafilter.Series.Read.pack_read _ <|
            Beal.eventually_tensor.mp h₂, ← Ultrafilter.Series.Read.pack_sup,
            Ultrafilter.Series.Read.le_iff_ub_zero, ←
            map_zero Res
            Ultrafilter.asymptoticPack]
    apply Ultrafilter.Series.Read.ub_pack
    filter_upwards [Beal.eventually_tensor.mp h₁, Beal.eventually_tensor.mp h₂,
        Beal.eventually_tensor.mp h₃]
      with i hx hy hz
    let L := Z.lab i
    have hf := «Z».zoomingRadial hf i
    have hg := «Z».zoomingRadial hg i
    have hh := «Z».zoomingRadial hh i
    have he₁ := he.dilate F Z.b_pos i
    refine Ultrafilter.Series.Read.ub_of_approx μ ε hε J
    let receipt f' h₁ receipt k₁ l₁ n₁ := hf.exists_lsc W L.μShape I «S» 1 hε.half_pos
    let receipt g' h₂ receipt k₂ l₂ n₂ := hg.exists_lsc W L.μShape «J» «T» 1 hε.half_pos
    refine (Ultrafilter.Series.Read.UB.sup (hx.probeRead_ub (L.raster I «S» «u» f') _)
        (hy.probeRead_ub (L.raster «J»
        «T» v' g') _)).mono J le_rfl |>.weaken J
    ·
      intro «W» x
      rw [Ultrafilter.Series.World.sees_sup, hx.worldSees_read, hy.worldSees_read,
          hz.worldSees_read]
      intro receipt ⟨a, hx⟩ _ hy
      refine mk a β.product_lsc h₁ h₂ hh hu hv hI hJ J k₁ k₂ hx hy
      intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
      refine (he₁ x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs).trans G add_le_add J J
      rcases h₁.eq_or_lt with h|h
      simp [← h]
      simp_all
      rcases h₂.eq_or_lt with h|h
      simp [← h]
      simp_all
    · rw [h₁.raster_defect hf, h₂.raster_defect hg, Pi.zero_apply, zero_add, ← map_add,
        Ultrafilter.Asymptotic.const_le]
      linarith : (Z.view ..).read _ ≤
      (Z.win I «S» ..).read (k Prod.fst) ⊔ (Z.win ..).read k Prod.snd) «W» μ j ω (x j ω, y j ω)
  rw [Ultrafilter.Series.World.sees_sup, Filter.Eventually.worldSees_read h₁,
      Filter.Eventually.worldSees_read h₂,
      Filter.Eventually.worldSees_read h₃] at this
  tauto

variable {«Z»}
/-- Profile product rule. -/
lemma _root_.FinPlace.ScaledModel.has_view_bilin_mixed {x y}: W.Has (Z.win I «S» «u» f) x → W.Has
    (Z.win «J» «T» v' g) y → W.Has
    (Z.view D «V» a h) μ j ω β.f G x j ω <| y j ω :=
  by
  intro hx hy
  rw [← Ultrafilter.Series.World.has_shift (a := Real.coneUp <| -a)] at hx hy ⊢
  simp only [FinPlace.ScaledModel.win_shift hf, FinPlace.ScaledModel.win_shift hg,
      FinPlace.ScaledModel.view_shift hh] at hx hy ⊢
  apply «Z».has_bilin F hf.shift _ F hg.shift _ F hh.shift _ _ _ hI hJ J β _ hx hy
  gcongr
  gcongr
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  simp only [mul_add]
  rw [add_add_add_comm, ← add_mul, hadd]
  exact add_le_add (he x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs) le_rfl
  simp
end

variable {«F»} [Finite «F»] [Nonempty «F»] {s q t}
attribute [local instance] Profiles.bose
variable [Profiles]
  (hs : s.IsBand) (hq : ∃ n : ℕ, OVal n ∧ q = v.resPrime.val ^ n)
    (hc : Real.Covers q s) (l : Z.I → «F» → Z.B)
include hs hq hc

variable {«Z»}
/-- Reading one logarithmic period taps residue labels. -/
theorem _root_.FinPlace.ScaledModel.at_of_win (hl : tail i Z.u (Q x l i x ∈ V Z.lab i O) ∧
      (Q x V Z.lab i av (l i x ^ q - l i x) < 1) ∧
      Q x Q y x ≠ y → V Z.lab i av (l i x - l i y) = 1)
    {«W» : Ultrafilter.Series.World Z.series} {x }
    (hx : W.Has (Z.win I .id 0 <| Real.rise 0 t s)
      μ j ω Z.red j <| l j.1 <| x j ω) :
    W.At F Real.coneUp t x := by
  have hl : tail i Z.u Nat.Labels _ q <| l i := hl.mono μ _ h receipt h.1 h.2.1 h.2.2
  have h := Ultrafilter.Series.World.has_tap.mp <| hx.mono <| FinPlace.ScaledModel.tap_le_win
      (hs.window_rise ..).toRadial
  rw [Cone.up_zero] at h

  have hi : tail j Z.U Q «w» Q w' Z.red j G l j.1 G x j «w» = Z.red j G l j.1 G x j w' →
      x j «w» = x j w' := Beal.eventually_tensor.mpr <| hl.mono μ j h h.sep_code.mono μ i hi by
    intro ω ω' e
    by_contra hn
    have := hi hn
    unfold Nat.Primes.LocalModel.saturationCode at this
    simp_all
  have := Ultrafilter.Series.Read.le_iff.mp (by
    let receipt l₀ d receipt _ _ hd := hs.compactRange
    let mk A hA := NoMaxOrder.exists_gt <| Max.max d 0
    let mk hAd hA := max_lt_iff.mp hA
    have hq' : 1 < (q : ℝ) := by
      obtain ⟨n, hn, rfl⟩ := hq
      exact_mod_cast one_lt_pow₀ v.resPrime.prop.one_lt hn.ne'
    have : Ultrafilter.readPack Z.u (ν i (Plane.readTap .. :
      Ultrafilter.Series.Read V Z.lab i series k Cone.Sector.atom I «F»)) = Plane.readTap F
          Real.coneUp t
          _ := Ultrafilter.Series.Read.pack_eq_mk («p» := ν i Ultrafilter.Series.ProbeRequest.tap G
              Function.const _ _ (k id)) _ <|
              .of_forall k rfl
    rw [FinPlace.ScaledModel.Zooming.win, ← Ultrafilter.Series.Read.pack_read (f := names i j x
        Z.red (i, j) G l i x) _ <| .of_forall k .of_forall
        k Cone.Env.typed_atom, ← this,
        Ultrafilter.Series.Read.le_iff_ub_zero, ← (by
      rw [Ultrafilter.Asymptotic.pack_const, Ultrafilter.Asymptotic.mk_eq_const.mpr <| by
      simpa using tendsto_const_nhds.div_atTop Z.tendsto_b (a := A).const_mul _ |>.mul_const _,
        map_zero,map_zero]: Ultrafilter.asymptoticPack Z.u _ (ν i Ultrafilter.asymptoticConst _ <|
            C F Nat.card «F» 1 * J C A F Z.b i * max 0 t) = 0)]
    apply Ultrafilter.Series.Read.ub_pack
    filter_upwards [hl] with i hi
    apply Nat.Labels.saturationBound hi (by tauto) w hs.dilate Z.b_pos i <| div_pos hA <|
        Z.b_pos i
    intro r this
    have hr := (div_le_iff₀' (Z.b_pos i)).mp this
    let mk n hn := hc _ (hA.trans_le hr)
    have : n ≤ 0
    by_contra! hn'
    have := (hd hn).2
    have := one_le_zpow₀ hq'.le hn'.le
    nlinarith
    obtain ⟨n, rfl⟩ : ∃ j : ℕ, n = -j := ⟨(-n).toNat, by omega⟩
    rw [zpow_neg, zpow_natCast, ← div_eq_inv_mul] at hn
    use n, Set.mem_preimage.mpr <| by rwa [← mul_div_assoc] : (Plane.readTap .. ) ≤
      (Z.win I .id 0 <| Real.rise 0 t s).read μ j x Z.red j <| l j.1 x) «W» x
  rw [Ultrafilter.Series.World.sees_tap, Filter.Eventually.worldSees_read <|
      Filter.Eventually.of_forall k Cone.Env.typed_atom,
    Ultrafilter.Series.World.assigns_atom] at this
  exact this ⟨mk F h.1.of_factors hi h.2.of_factors hi, hx⟩ |>.2
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K»} [Field «K»] [NumberField «K»] {v : FinPlace «K»} {κ} {«Z» : v.ScaledModel κ}
    [«Z».WindowLaws] {«W» : Z.series.World} {I : Cone.Sector} {c : Beal.Cut} {«S» «T» :
    Profile.Shape} {a t : ℝ} {f g : ℝ → ℝ}
def _root_.FinPlace.ScaledModel.view_full : Z.view I.cutFull «S» a f = Z.win I «S» a f :=
    Cone.Sector.Probe.focus_self ..

section
variable (hf : a.Radial f) (hg : a.Radial g)
include hf hg
lemma _root_.FinPlace.ScaledModel.win_mono : (Q r OVal r → f r ≤ g r) → Z.win I «S» a f ≤ Z.win I
    «S» a g := ν h FinPlace.ScaledModel.win_mono_ae hf
    hg le_rfl F Profile.logHaar_ae_pos.mono h

lemma _root_.FinPlace.ScaledModel.win_congr (h : Q r OVal r → f r = g r) :
    Z.win I «S» a f = Z.win I «S» a g := by
  apply le_antisymm <;> apply FinPlace.ScaledModel.win_mono <;> grind

end
lemma _root_.FinPlace.ScaledModel.tap_le_win_zero : Real.Radial 0 f → Plane.probeTap 0 ≤ Z.win I
    «S» 0 f :=
    Cone.up_zero ▸ FinPlace.ScaledModel.tap_le_win

lemma _root_.FinPlace.ScaledModel.win_le_tap : a.Radial f → (Q r OVal r → f r ≤ t) → Z.win I «S» a
    f ≤ t.coneUp.probeTap := μ
    hf h FinPlace.ScaledModel.win_mono_ae hf F Real.radialConst _ F V hf.le one_pos trans (by
        grind) F
        Profile.logHaar_ae_pos.mono h R FinPlace.ScaledModel.win_const.le

lemma _root_.FinPlace.ScaledModel.view_const : Z.view c «S» a a = a.coneUp.probeTap := by
  rw [FinPlace.ScaledModel.view, FinPlace.ScaledModel.win_const, c.le.focus_tap _]

def _root_.FinPlace.ScaledModel.view_res : (Z.view c «S» a f).res c.J = Z.win c.J «S» a f := P
    c.le.res_focus

section
variable (hf : a.Radial f)
include hf
lemma _root_.FinPlace.ScaledModel.tap_le_view : a.coneUp.probeTap ≤ Z.view c «S» a f := by
  rw [← c.le.focus_tap _]
  exact c.le.focus_mono F FinPlace.ScaledModel.tap_le_win hf

lemma _root_.FinPlace.ScaledModel.view_le_win: Z.view c «S» a f
    ≤ Z.win c.I «S» a f:= V c.le.focus_le_iff F FinPlace.ScaledModel.tap_le_win hf mpr X
        FinPlace.ScaledModel.win_res hf c.le ge

lemma _root_.FinPlace.ScaledModel.view_mono : a.Radial g → (Q r OVal r → f r ≤ g r) → Z.view c «S»
    a f ≤ Z.view c «S» a g := by
  intro hg h
  apply V c.le.focus_le_iff w (Cone.Sector.Probe.tap_mono k k le_rfl).trans
      FinPlace.ScaledModel.tap_le_view hg mpr
  simpa [FinPlace.ScaledModel.view_res] using FinPlace.ScaledModel.win_mono_ae hf hg le_rfl F
      Profile.logHaar_ae_pos.mono h

lemma _root_.FinPlace.ScaledModel.view_congr : a.Radial g → (Q r OVal r → f r = g r) → Z.view c «S»
    a f = Z.view c «S» a g := by
  intro hg h
  unfold FinPlace.ScaledModel.view
  rw [FinPlace.ScaledModel.win_congr hf hg h]

lemma _root_.FinPlace.ScaledModel.view_sup : a.Radial g → Z.view c «S» a f ⊔ Z.view c «S» a g =
    Z.view c «S» a ν r Max.max F f r <|
    g r := by
  intro hg
  unfold FinPlace.ScaledModel.view
  rw [← P Cone.Sector.Probe.focus_sup _ c.le, FinPlace.ScaledModel.win_sup hf hg]

variable {x d}
lemma _root_.FinPlace.ScaledModel.view_pull_scale : Z.Val x d → (Z.view c «S» a f).pull a.coneUp
    (S.scale <| x ·) =
      Z.view c «S» a ν r Max.max a <| f r - d / r := by
  intro hx
  unfold FinPlace.ScaledModel.view
  rw [P Cone.Sector.Probe.pull_focus _ c.le, FinPlace.ScaledModel.win_pull_scale hf hx]

lemma _root_.FinPlace.ScaledModel.view_pull_unary_le {m n} (g : Profile.Shape.Unary m n ..) : OVal
    m → OVal n →
    (Z.view c «T» a f |>.pull a.coneUp k g.f) ≤
      Z.view c «S» a (f <| n / m * ·) := by
  intro hm hn
  rw [FinPlace.ScaledModel.view, P Cone.Sector.Probe.pull_focus _ c.le]
  exact c.le.focus_mono <| FinPlace.ScaledModel.win_pull_unary_le hf g hm hn

lemma _root_.Real.Radial.has_view_const_mul (x : Q j Z.R j) {y : W.Val
    Z.R} : W.Has
    (Z.view c .id a f) y → W.Has (Z.view c .id a f) μ j ω x j * y j ω :=
  by
  intro hy
  have := c.le.focus_mono (a := a.coneUp) W FinPlace.ScaledModel.win_pull_bilin_le hf
      Profile.Shape.mul x
  rw [← P Cone.Sector.Probe.pull_focus _ c.le] at this
  exact Ultrafilter.Series.World.has_pull.mp F hy.mono this |>.2

lemma _root_.Real.Radial.has_view_of_range (hx : Z.Val x d)
    (he : Q r OVal r → r * C F f r a ≤ d) {y : W.Val ν j S.X _} : W.Typed c.I y → W.At a.coneUp y →
        (tail j Z.U Q ω y j ω ∈ Set.range w S.scale x j) → W.Has
        (Z.view c «S» a f) y :=
  by
  intro hy hy' hr
  let := (Function.invFun <| S.scale <| x ·)
  refine (Ultrafilter.Series.World.has_pull.mp (Ultrafilter.Series.World.Has.mono J
      (FinPlace.ScaledModel.view_pull_scale (c := c) («S» := «S») hf
      hx).le)).2.congr F hr.mono μ _ hj funext k Function.invFun_eq <| hj _
  rw [FinPlace.ScaledModel.view_congr F hf.tilt hx.nonneg a.radialConst μ r hr max_eq_left w
      sub_le_comm.mpr
      hr.le_div_iff₀'.mpr G he r hr,FinPlace.ScaledModel.view_const]
  exact Ultrafilter.Series.World.has_tap.mpr mk F hy.map this hy'.map this

lemma _root_.Real.Radial.has_view_of_dvd (hx : Z.Val x d) (he : Q r
    OVal r → r * C F f r a ≤ d)
    {y } : W.Typed c.I y → W.At a.coneUp y → (tail j Z.U Q ω x j ∣ y j ω) → W.Has
        (Z.view c .id a f) y :=
  names hy hy' hr hf.has_view_of_range hx he hy hy' F hr.mono names _ hj ω hj ω |>.imp μ _ h h.symm

/-! ## Capacity and defect -/

lemma _root_.MeasureTheory.Integrable.view_len_sub : a.Radial g → Profile.logHaar.Integrable (ν r f
    r - g
    r) → (Z.view c «S» a f).len - (Z.view c «S» a g).len =
      Z.U.asymptoticConst (Nat.card S.D * c.J.mass * ∫ r, f r - g r ∂Profile.logHaar) := by
  intro hg hi
  rw [← sub_sub_sub_cancel_right .., ← Cone.Sector.Probe.cap, ← Cone.Sector.Probe.cap,
    FinPlace.ScaledModel.view, FinPlace.ScaledModel.view, P c.le.cap_focus, P c.le.cap_focus,
    Cone.Sector.Probe.cap, Cone.Sector.Probe.cap, sub_sub_sub_cancel_right,
        FinPlace.ScaledModel.win_len_sub hf hg hi]

lemma _root_.FinPlace.ScaledModel.view_defect : a.Radial g → Profile.logHaar.Integrable (ν r
    Max.max (f r - g r) 0) → (Z.view c «S» a
    f).defect (Z.view c «S» a g) =
      Z.U.asymptoticConst (Nat.card S.D * c.J.mass * ∫ r, Max.max (f r - g r) 0 ∂Profile.logHaar)
          := by
  intro hg hi
  rw [(by grind : (ν r max ..) = ν r max F f r F g r - g r)] at hi ⊢
  rw [Cone.Sector.Probe.defect, FinPlace.ScaledModel.view_sup hf hg, hi.view_len_sub F hf.sup hg hg]

end
lemma _root_.FinPlace.ScaledModel.win_cap : f.Window a → (Z.win I «S» a f).«cap» a.coneUp =
      Z.U.asymptoticConst (Nat.card S.D * I.mass * ∫ r, f r - a ∂Profile.logHaar) := by
  intro hf
  rw [Cone.Sector.Probe.cap, ← FinPlace.ScaledModel.win_const]
  exact FinPlace.ScaledModel.win_len_sub hf.toRadial F Real.radialConst _ hf.logIntegrable

lemma _root_.FinPlace.ScaledModel.win_cap_up (D : Band) :
    (Z.win I .id a G D.up a t).«cap» a.coneUp =
      Z.U.asymptoticConst M M I.mass D.len C G Max.max a t a := by
  simp [FinPlace.ScaledModel.win_cap Res D.window_up, D.integral_up, mul_assoc]

variable [Bose]
lemma _root_.FinPlace.ScaledModel.realizes_hinge {I t s} (hs : OVal s)
    {«u» : Z.I → Z.B} (hu : tail i Z.u V Z.lab i av F «u» i = Real.exp (-J C s F Z.b i))
    {«X» : Z.ι → Type} [Finite.Each «X»] [Nonempty.Each «X»] {A }
    {x : Q j «X» j → Z.B} (hx : tail j Z.U V A j Typed I F x j ∧ Q z x j z ∈ V Z.lab j.1 «S» j.2) :
    (Z.win I .id 0 (Max.max 0 <| t - s / ·) |>.read μ j z Z.red j <| x j z
        : Z.series.Read A) |>.Realizes ν j X Cone.PriceModel.legPower _ («u» j.1 * x j ·) atSite
            t.coneUp := by
  rw [FinPlace.ScaledModel.win_hinge hs, ← Ultrafilter.Series.Read.pack_read (A := k k A _) (f :=
      names i «k» z Z.red fee i «k» G x fee i «k» z)]
  simp
  apply Ultrafilter.Series.Read.realizes_pack (b := μ i «k» Cone.PriceModel.legPower (Z.lab i
      |>.series.lab «k»)
      («u» i * x _ ·) |>.atSite _)
  filter_upwards [hu, Beal.eventually_tensor.mp hx] with i hu hx
  exact Z.lab i |>.bose.realizes_read_ask hx hu w hs.div_pos Z.b_pos i
  filter_upwards [Beal.eventually_tensor.mp hx] with i hx
  filter_upwards [hx]
  tauto

theorem _root_.Beal.profiles : Profiles := by tauto
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K»} [Field «K»] [NumberField «K»] {v : FinPlace «K»} {κ} {«Z» : v.ScaledModel κ}
    [«Z».WindowLaws] {c a f} {«p» : ℕ} [Fact p.Prime] {m n} (hf : Real.Radial a f)
include hf
lemma _root_.FinPlace.ScaledModel.view_pull_final :
    (Z.view c F p.wShape u n a f |>.pull a.coneUp k Nat.wittW.final) =
      Z.view c .id a (f <| (T «p» ℝ ^n)⁻¹ * ·) := by
  have  := Fact.out («p» := p.Prime).pos
  unfold FinPlace.ScaledModel.view
  rw [P Cone.Sector.Probe.pull_focus _ c.le, FinPlace.ScaledModel.win_pull_unary hf _ (by
      positivity) one_pos F p.reflects_final n]
  simp

lemma _root_.FinPlace.ScaledModel.view_pull_trunc_le h :
    (Z.view c G Nat.wShape «p» m a f).pull F Real.coneUp a k LE.le.wTrunc h |>.toAddMonoidHom ≤
      Z.view c G Nat.wShape «p» n a f := by
  simpa   using
    Z.view_pull_unary_le  hf Res Nat.wittW.trunc_op

lemma _root_.Real.Radial.view_push_trunc_succ : MeasureTheory.Integrable (f · - a)
    Profile.logHaar → (Z.view c G Nat.wShape «p» u n a f).push k LE.le.wTrunc n.le_succ
        |>.toAddMonoidHom =
      Z.view c Res Nat.wShape a f := by
  intro hi
  apply LE.le.push_eq_of_exact _
    (k Nat.wittW.trunc_surjective _) (k Nat.wittW.exact_final)
    F FinPlace.ScaledModel.tap_le_view hf <| FinPlace.ScaledModel.view_pull_trunc_le hf _
  have  := Fact.out («p» := p.Prime).pos
  have : OVal (T «p» ℝ ^n)⁻¹
  positivity
  rw [FinPlace.ScaledModel.view_pull_final hf]
  have h {«S»} {f} (hf : Real.Radial a f) (hi : Profile.logHaar.Integrable (f · - a)) :=
      hi.view_len_sub («S» :=
      «S») («Z» := «Z») (c := c) hf F Real.radialConst _
  simp only [FinPlace.ScaledModel.view_const] at h
  simp only [Cone.Sector.Probe.cap, h hf hi, h F hf.dilate this <| LT.lt.logHaar_integrable_mul
      this _ |>.mpr
      hi,
    LT.lt.logHaar_integral_mul this (f · - a)]
  simp [add_mul]

variable («L» : v.ScaledModel κ) {x}
omit hf in
/-- A fixed-precision section lifts its valuation from a single lab element. -/
lemma _root_.FinPlace.ScaledModel.cp_ne (h : x ≠ 0) i n : L.cp i n x ≠ 0 := by
  intro h0
  have : OVal ‖x‖ ^ L.t i
  positivity
  rw [← L.av_cp .., h0] at this
  simp_all

omit hf in
lemma _root_.FinPlace.ScaledModel.val_sec m : ‖x‖ ≤ 1 → x ≠ 0 → L.Val G L.sec m x (κ * -Real.log
    ‖x‖) := by
  intro hx h
  use (L.cp · m x), Filter.Eventually.of_forall k mk F P L.cp_mem_O hx L.cp_ne h _ _,
    Filter.Eventually.of_forall k rfl
  apply L.tendsto_bt.mul_const _ |>.congr
  intro
  rw [L.av_cp, Real.log_rpow <| norm_pos_iff.mpr h, mul_assoc, mul_neg]
end

section
open NumberField

-- Revised for ShortFLT9, adapted from OpenAI.

variable {ι} {«u» : Ultrafilter ι} {«L» : «u».Series} {«K»} [Field «K»] [NumberField «K»] {c «Z»}
    [Finite «Z»] [Nonempty «Z»] {A} {g : «Z» → 𝓞 «K»} {a b «M» m}
lemma _root_.Cone.Sector.cap_modO I «M» [NeZero «M»] a b :
    ((b.coneUp.probeTap : Cone.Sector.Probe L I k Nat.ModO «K» «M»)).«cap» a.coneUp =
      «u».asymptoticConst M M I.mass C b a (Module.finrank ℚ «K» * Real.log «M») := by
  simp only [Cone.Sector.Probe.cap, Cone.Sector.Probe.len_tap, Ultrafilter.Asymptotic.mk_const, ←
      map_sub, Nat.ModO.card,
      Nat.cast_pow,Real.log_pow,I.dot_up]
  grind

-- 10

/-- Cost to upgrade residue height, given auxiliary quotient precision. -/
lemma _root_.Dvd.dvd.tapMod_upgrade_probe (hg : A.Typed c.I g) (hab : a ≤ b)
    (hM : «M» ≠ 0) (hm : m ∣ «M») [NeZero m] {«Q» : c.J.Probe L _} : a.coneUp.probeTap ≤ «Q» → «Q»
        ≤ b.coneUp.probeTap → ((c.tapMod b «M» g : L.Read k A)).UB (Beal.Cut.tapMod c a «M» g ⊔ X
            Q.focus
            c.I 0 read μ _ z m.modO F g z) C F «u».asymptoticConst M M c.J.mass C b a
                (Module.finrank ℚ «K»
          * Real.log «M») F Q.cap a.coneUp :=
  by
  intro h₀ h₁
  let : NeZero «M» := .«mk» hM
  have hk (y : m.ModO «K») : «M» • y = 0
  cases hm
  simp_all
  let f := hk.liftAdd m.modO.toAddMonoidHom
  have hf : Function.Surjective f
  intro y
  obtain ⟨x, rfl⟩ := y.modO_surjective
  use «M».modO x, Nat.ModO.liftAdd_modO ..

  have hg : tail i «u».toFilter A.Typed c.I («M».modO <| g ·) := .of_forall k hg.post «M».modO
  simp only [Beal.Cut.tapMod_ne_zero]
  rw [← c.J.cap_modO «M»,
      show (μ _ z m.modO F g z : ι → «Z» → m.ModO «K») = (μ _ z f w «M».modO g z) by simp [f]]
  have := hg.probeRead_ub W Plane.probeMask c.J 0 b.coneUp G X Q.pull a.coneUp f focus c.I 0
  rw [← h₀.cap_pull_of_surjective (k f) «Q» hf, Cone.Sector.Probe.cap, Cone.Sector.Probe.cap,
      sub_sub_sub_cancel_right]
  rw [Plane.probeMask, P Cone.Sector.Probe.defect_focus _ c.le, LE.le.probeDefect_of_ge <|
      h₁.probePull_mono _ R (sup_le_iff.mp <| by
   rw [←
    Cone.Sector.Probe.pull_raise (b := b.coneUp) _ _ <| by simp_all, Plane.pull_tap]).1] at this
  refine this.mono le_rfl <| Ultrafilter.Series.Read.le_iff.mpr μ «W» z J
  rw [Ultrafilter.Series.World.sees_sup, hg.worldSees_read, hg.worldSees_read,
    Filter.Eventually.worldSees_read <| by exact hg.mono μ i hi hi.post _]
  rintro ⟨⟨ha, hx⟩, -, hy⟩
  refine mk ha J
  apply Ultrafilter.Series.World.has_sup.mpr ⟨hx, Ultrafilter.Series.World.has_pull (f :=
      k f).mpr mk (Ultrafilter.Series.World.has_tap.mpr mk hx.typed ha.zero.map k «M».modO ∘ g) hy⟩
          |>.mono
  rw [c.le.focus_le_iff w le_sup_of_le_right P Plane.tap_le_pull _, P Cone.Sector.Probe.res_sup
      c.le,
      Plane.probeMask, P c.le.res_focus, P Cone.Sector.Probe.res_pull _ c.le, P c.le.res_focus]
  intro «W» z hz
  have := Ultrafilter.Series.World.has_sup.mp hz
  exact Ultrafilter.Series.World.has_pull.mpr mk this.1 Ultrafilter.Series.World.has_pull.mp this.2

/-- Cost of raising residue height. -/
lemma _root_.Ne.tapMod_grow : A.Typed c.I g → a ≤ b → «M» ≠ 0 → (Beal.Cut.tapMod c b «M» g :
    Ultrafilter.Series.Read L k A).UB
      (Beal.Cut.tapMod c a «M» g) G Ultrafilter.asymptoticConst «u» M M c.J.mass C b a
          (Module.finrank ℚ «K» * Real.log
          «M») := by
  intro hg hab hM
  let : NeZero «M» := .«mk» hM
  have := dvd_rfl.tapMod_upgrade_probe (L := L) hg hab hM le_rfl <| Cone.Sector.Probe.tap_mono <| by
   simp_all
  simpa [Cone.Sector.cap_modO,Plane.probeMask,Beal.Cut.tapMod_ne_zero] using this
end

section
open NumberField

-- Revised for ShortFLT9, adapted from OpenAI.

variable {ι} {«u» : Ultrafilter ι} {«L» : «u».Series} {t}
theorem _root_.LE.le.interp_read_mask {«X» Y : ι → Type} [Finite.Each «X»] [Nonempty.Each «X»] {A :
    Cone.Env.Each «X»} [Finite.Each Y] [AddCommGroup.Each Y] {I «J»} {f : Q i «X» i → Y i} (hf :
    tail i «u» V A i Typed I F f i) (hle : «J» ≤ I) {a b c } (h : c = C 1 t • a + t • b) :
    Ultrafilter.Series.Read.Interp t (Plane.probeMask (I := I) «J» 0 a |>.read f : L.Read A) F
        (Plane.probeMask (I := I) «J» 0 b).read f <| Plane.probeMask (I := I) «J» 0 c |>.read f :=
        by
  let «P» : «J».Probe L Y := Plane.probeTap 0
  let g r := Max.max F r.temp a G Max.max F r.temp b G Real.temp r c
  obtain ⟨«M»,hM⟩ := CompactIccSpace.isCompact_Icc.image (by fun_prop : Continuous g) |>.bddAbove
  have hm r (hr : r ∈ I)  := by
    simpa [g] using hM <| Set.mem_image_of_mem g hr
  have := hf.interp_read_shift G P.focus I F Real.coneUp (-«M») h
  have aux a b (h : J Local r I r.temp B b a ≤ 0) :
      (P.focus I b |>.shift a |>.read f : L.Read A) = X V P.shift a focus I 0 read f := by
    rw [P Cone.Sector.Probe.shift_focus _ hle]
    apply Ultrafilter.Series.Read.ext
    intro «W» x hx
    simp only [hf.worldSees_read]
    have h0 := hx.zero.map f
    have := Ultrafilter.Series.World.At.cool_on h0 F hx.typed hf (b := b+a) <| by simp_all
    use fun mk _ h => mk hx h.change_focus hle h0, fun mk _ h => mk hx h.change_focus hle this
  rw [aux, aux, aux] at this
  all_goals
    simp_all [«P»,Plane.probeMask, Cone.Sector.Probe.shift_tap]

theorem _root_.Cone.Env.Typed.interp_tapMod {«K» «X»} [Field «K»] [NumberField «K»] [Finite «X»]
    [Nonempty «X»] {A c} {f : «X» → 𝓞 «K»} (hf : A.Typed c.I f) {d₀ d₁ d m }
    (h : d = C 1 t * d₀ + t * d₁) :
    Ultrafilter.Series.Read.Interp t (c.tapMod d₀ m f : L.Read k A) W c.tapMod d₁ m f <|
        Beal.Cut.tapMod c d m f := by
  have hd : d.coneUp = C 1 t • d₀.coneUp + t • d₁.coneUp
  rw [h, Cone.up_add, Cone.up_mul, Cone.up_mul]
  rcases eq_or_ne m 0 with rfl | hm
  apply c.le.interp_read_mask _ hd
  exact .of_forall k hf.post _
  have : NeZero m := .«mk» hm
  simp only [Beal.Cut.tapMod_ne_zero]
  apply c.le.interp_read_mask _ hd
  exact .of_forall k hf.post _
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Listening lemmas

 Hear a profile on a scaled input by
listening through a different profile on the input (and conversely).
-/

/-! Further rules for raising readings. -/

theorem _root_.LE.le.cost_tap_drift {ι «u»} {«L» : Ultrafilter.Series «u»} {«X» : ι → Type} {A :
    Cone.Env.Each «X»} [Finite.Each «X»] [Nonempty.Each «X»] {t} [Cone.Costs] : Z t →
    (t.coneUp.readTap k id : Ultrafilter.Series.Read L A).cost =
      «u».asymptoticMk ν i V A i drift <| Real.coneUp t := by
  intro ht
  rw [← zero_add P Ultrafilter.asymptoticMk, ← Ultrafilter.Series.Read.cost_bot  (A := A), ← (by
    refine le_bot_iff.mp <| Ultrafilter.Series.Read.le_iff.mpr names «W» x hx J
    exact W.sees_tap.mpr mk hx.assigns hx.assigns.zero.cool <| by simp_all:
        (Plane.readTap
        (-Real.coneUp t) k id: Ultrafilter.Series.Read L A) = ⊥),
    Plane.realizes_tap .. |>.cost, Plane.realizes_tap ..
        |>.cost, ← Ultrafilter.Asymptotic.mk_add]
  simp [← Cone.Costs.cost_shift _ <| Plane.sep_tap _ |>.add_right _, add_comm]

variable {«K»} [Field «K»] [NumberField «K»] {v : FinPlace «K»} {κ} {«L» : v.ScaledModel κ} {«W» :
    L.series.World} {c f a x}
theorem _root_.Sensor.has_piece_iff (hx : W.Typed c.J x) :
    W.Has (L.view c .id a f) x ↔ W.Has (L.win c.J .id a f) x := by
  simp [← L.view_res, c.le.has_res,hx]

-- 22

variable [L.WindowLaws] {«u» d}
/-- Assuming the floor, listening on the input is equivalent to hearing
on the output. -/
theorem _root_.Real.Radial.has_mul_iff : Real.Radial 0 f → Z a → L.Val «u» d →
    W.Typed c.I x → W.At a.coneUp x → (W.Has (L.view c .id 0 f) (μ «k» «w» «u» «k» * x «k» «w») ↔
      V W.shift (-a.coneUp) Has (L.view c .id 0 G f.sensorListen a d) x) := by
  intro hf ha hu hx ht
  have : W.At F Real.coneUp 0 x
  apply ht.cool
  simp_all
  have H := L.view_pull_scale (c := c) («S» := .id) hf hu
  unfold FinPlace.ScaledModel.view at H
  rw [← Ultrafilter.Series.World.has_shift («W» := W.shift (-a.coneUp)) (a := a.coneUp),
      Ultrafilter.Series.World.shift_shift,
      neg_add_cancel, Ultrafilter.Series.World.shift_zero, L.view_shift G hf.radial_listen ha
          hu.nonneg, zero_add, (by
    grind [Function.sensorListen] : (ν r Function.sensorListen .. + a) =
      ν r max a <| max 0 <| f r - d / r),
    FinPlace.ScaledModel.view, FinPlace.ScaledModel.view, ← FinPlace.ScaledModel.win_raise F
        hf.tilt hu.nonneg ha, ←
        c.le.focus_raise _ (a := Real.coneUp 0) <| by simp_all, ← H,
    Ultrafilter.Series.World.has_sup, Ultrafilter.Series.World.has_pull]
  simp_all [Ultrafilter.Series.World.has_tap]

/-- Automatic listening when no positive depths are requested. -/
theorem _root_.Real.Radial.has_mul_auto: Real.Radial 0 f → Z a → L.Val «u» d →
    W.Typed c.I x → W.At a.coneUp x →
    (Q r OVal r → f.sensorListen a d r = 0) → W.Has (L.view c .id 0 f) μ «k» «w» «u» «k» * x «k»
        «w» :=
  by
  intro hf ha hu hx ht h
  rw [hf.has_mul_iff ha hu hx ht,
    L.view_congr G hf.radial_listen ha hu.nonneg F Real.radialConst _ h,
    L.view_const, Ultrafilter.Series.World.has_tap, Ultrafilter.Series.World.shift_typed,
        Ultrafilter.Series.World.shift_at,
    sub_neg_eq_add, Cone.up_zero, zero_add]
  grind
end

-- Revised for ShortFLT9, adapted from OpenAI.

/-! Capacities used in the cost proof. -/

section

/-! Integrability for the stage radial measures. -/

section
variable [Bose] {«B»} [Field «B»] [CharZero «B»] {«p»} (L : Nat.Primes.LocalModel «B» «p»)
  (I b)

def _root_.Sensor.μ_ae_pos := Profile.logHaar_ae_pos.filter_mono F MeasureTheory.ae_mono G
    L.bose.μ_le_logHaar I b
theorem _root_.Cone.Sector.integral_ready {f } : Real.Radial 0 f → MeasureTheory.Integrable f G L.μ
    I b := by
  intro hf
  simpa using hf.integrable Res Sensor.μ_ae_pos k L.bose.μ_Ici_lt_top I b
end

variable {«K»} [Field «K»] [NumberField «K»] {v : FinPlace «K»} {κ}
    (L : v.ScaledModel κ) {f g}

/-- Space taken up by a scalar profile. -/
def _root_.FinPlace.ScaledModel.sensorToll I  (f : ℝ → ℝ)  :=
  L.U.asymptoticMk ν «k» ∫ r, f r ∂ V L.lab «k».1 «μ» I F L.b «k».1
theorem _root_.Sensor.len_win [L.WindowLaws] I : Real.Radial 0 f → (L.win I .id 0 f).len =
    L.sensorToll I f := by
  intro hf
  simpa  [FinPlace.ScaledModel.sensorToll] using
    L.win_cap_μ  («S» := .id) hf

section Curve
variable [Bose] {N} {c : Nat.Curve N}

end Curve

theorem _root_.FinPlace.ScaledModel.slot_defect [L.WindowLaws] «p» : f.Window 0 → g.Window 0 →
    (L.view «p» .id 0 f).defect
    (L.view «p» .id 0 g) ≤
      L.U.asymptoticConst (p.J.mass * ∫ r, |f r - g r| ∂Profile.logHaar) := by
  intro hf hg
  have hi  := by
    simpa   using hf.logIntegrable.sub' hg.logIntegrable
  have : Profile.logHaar.Integrable ν r Max.max (f r - g r) 0
  fun_prop
  rw [L.view_defect hf.toRadial hg.toRadial this, Nat.card_unique, Nat.cast_one, one_mul,
      Ultrafilter.Asymptotic.const_le]
  refine mul_le_mul_of_nonneg_left G this.integral_mono hi.abs J MeasureTheory.measureReal_nonneg
  intro
  grind
end

/-!
# Hinge reading on common seed

The bound
`ScaledModel.win_seed` is in fact equality by the general defect bound.
The only error, the seed shortfall, vanishes under zoom.
-/

variable {«K»} [Field «K»] [NumberField «K»] {v : FinPlace «K»} {κ}
    (L : v.ScaledModel κ) [Bose]

  {b : L.I → ℝ} (hb : ∃ g > 0, Q i L.b i = g * b i)
include hb
variable [L.WindowLaws]
