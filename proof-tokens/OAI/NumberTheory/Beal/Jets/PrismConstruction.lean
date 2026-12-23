-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Jets.FontaineWitt
import OAI.NumberTheory.Beal.Jets.FontaineDual
import OAI.NumberTheory.Beal.Jets.StageRings
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open NumberField
namespace Fontaine
variable {«p» } («F» : Fontaine «p»)
  {«K»} [Field «K»] [NumberField «K»] [IsGalois ℚ «K»]
def eta s   := F.factor «K» s |>.choose

variable («K») in
lemma xi_eq s : F.xi «K» s = ∏ σ, F.eta s σ := F.factor ..|>.choose_spec.1
lemma eta_dvd s σ : F.eta s σ ∣ F.xi «K» s := by
  simp_all [F.xi_eq, Finset.dvd_prod_of_mem]

section
variable (s) (σ : Branch «p» «K»)
lemma ev_eta : F.ev s σ G F.eta s σ = 0 := F.factor ..|>.choose_spec.2 σ
lemma kernel x : F.ev s σ x = 0 ↔ F.eta s σ ∣ x := by
  classical
  constructor
  intro
  let c := ∏ τ ∈ Finset.univ.erase σ, F.eta s τ
  have hc : F.xi .. = F.eta .. * c
  simpa  [F.xi_eq] using (P Finset.mul_prod_erase <| Finset.mem_univ σ).symm
  have := F.xi_regular «K» s
  rw [hc, mul_mem_nonZeroDivisors] at this
  have h τ : F.ev s τ M x c = 0
  simp
  by_cases h : τ = σ
  apply Or.inl
  rwa [h]
  right
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr mk h Finset.mem_univ _) <| F.ev_eta ..
  obtain ⟨y,hy⟩ := F.xi_dvd s _ h
  use y, mul_cancel_right_mem_nonZeroDivisors this.2 K mp by rw [hy, hc, mul_right_comm]
  rintro ⟨_,rfl⟩
  rw [map_mul, F.ev_eta, zero_mul]

lemma test_dvd x : F.eta s σ ∣ F.test s σ x :=
  F.kernel .. K mp F.ev_test_self ..
end
lemma ev_eta_ne {s t} {σ τ : Branch «p» «K»} : (s,σ) ≠ (t,τ) → F.ev s σ G F.eta t τ ≠ 0 := by
  intro hne h
  have vanish {x} (hx : F.eta t τ ∣ x) : F.ev s σ x = 0
  obtain ⟨_,rfl⟩ := hx
  rw [map_mul, h, zero_mul]
  by_cases hs : s = t
  subst t
  refine hne <| Prod.ext rfl <| branch_ext ν x sub_eq_zero.mp J
  simpa  [ F.ev_test s] using vanish <| F.test_dvd ..
  have := vanish <| F.eta_dvd ..
  rw [xi, F.ev_incl] at this
  exact F.atShift_ξ_ne hs this

lemma contact_unram (hd : ‖(discr «K» : ℂ_[«p»])‖ = 1)
    s {σ τ : Branch «p» «K»} : σ ≠ τ → ‖F.ev s σ <| F.eta s τ‖ = 1 := by
  intro hne
  apply F.norm_ev_le .. |>.eq_or_lt.resolve_right
  intro h
  refine hne <| unram_ext hd ν x J
  rw [← F.ev_test s]
  exact lt_of_le_of_lt W F.norm_ev_le_of_dvd _ _ Res F.test_dvd h

/-! ## First-order formula -/

open  TrivSqZeroExt
omit [NumberField «K»] [IsGalois ℚ «K»] in
def dualEv : ℕ → Branch «p» «K» → F.R «K» →+* DualNumber ℂ_[«p»] :=
  μ s σ Over.pair F F.dual.comp V F.frob s toRingHom
    <| algebraMap .. K comp restriction σ

section
omit [NumberField «K»] 
variable (s σ)
lemma dualEv_incl x :
    F.dualEv s σ G F.incl «K» x = F.dual G F.frob s x := Over.pair_l ..
lemma dualEv_const x :
    F.dualEv s σ G F.const «K» x = mk F σ x 0 := Over.pair_r ..
lemma fst_dualEv s (σ : Branch «p» «K») x : fst W F.dualEv s σ x = F.ev s σ x := by
  let := ℂ_[«p»]
  exact RingHom.congr_fun (by
    apply F.pair_ext <;> intro
    rw [RingHom.comp_apply, dualEv_incl, ev_incl]
    exact F.fst_dual _
    rw [RingHom.comp_apply, dualEv_const,
        ev_const]; rfl : (fstHom this this this |>.toRingHom).comp _ = F.ev ..) x

lemma dualEv_xi : F.dualEv s σ G F.xi «K» s = mk 0 -1 := by
  rw [xi, dualEv_incl]
  ext <;> simp

variable («K») in
def teich s x := F.incl «K» <| F.br s x
lemma dualEv_teich {x} : ‖x‖ ≤ 1 → F.dualEv s σ W F.teich «K» s x = mk x F.D x := by
  intro hx
  rw [teich, dualEv_incl, F.frob_br]
  exact TrivSqZeroExt.ext w V F.fst_dual _ trans F.bracket_spec hx <| F.D_of hx
end

lemma dualSq s (σ : Branch «p» «K») x : F.dualEv s σ x = 0 → F.eta s σ ^ 2 ∣ x := by
  intro h
  obtain ⟨y,rfl⟩ := F.kernel s σ x K mp by rw [← fst_dualEv, h]; rfl
  obtain ⟨z,hz⟩ := F.eta_dvd s σ
  have : snd W F.dualEv s σ M G F.xi «K» s y = 0
  simp [hz, mul_right_comm,  h]
  rw [map_mul, DualNumber.snd_mul, dualEv_xi, fst_dualEv] at this
  rw [sq]
  exact mul_dvd_mul_left _ <| F.kernel .. K mp by simpa

/-! ## Prism -/

variable («K»)
def prism : Prism «p» «K» := ⟨_,
    _,
    _,
    ν i F.ev_const i.1 i.2,
    ν i F.norm_ev_le i.1 i.2,
    F.T.map _,
    by
        rintro _ ⟨y,hy,rfl⟩ hn i
        simpa  using F.atShift_T_ne _ hy ν h by
          apply hn
          rw [h, map_zero],
    by
        simp_all [ev_incl, F.atShift_add_T],
    F.teich «K»,
    μ s x receipt _ Res F.br_mem rfl,
    fun s σ x hx => F.ev_incl .. K trans F.br_spec s hx,
    _,
    ν s by rw [xi, ξ, map_sub]; rfl,
    ν i F.eta i.1 i.2,
    F.xi_eq «K»,
    ν i F.kernel i.1 i.2,
    F.ev_eta_ne,
    F.D,
    F.D_add,
    F.D_mul,
    fun i a b x z hx hz h he => by
        apply F.dualSq
        simp
        apply TrivSqZeroExt.ext <;>
        simp only [fst_sub, snd_sub, fst_add, snd_add, fst_mul, DualNumber.snd_mul] <;>
        simp [P dualEv_teich _ hz, P dualEv_teich _ hx, P dualEv_teich _ h,
        dualEv_const, dualEv_xi, he] <;> ring,
    ν s by
      let «T» (σ : Branch «p» «K») := Finset.univ.filter (· < σ)
      let x σ := ∏ τ ∈ «T» σ, F.eta s τ
      let «M» := Matrix.of μ σ τ F.ev s σ <| x τ
      have hm σ : ‖«M» σ σ‖ = ∏ τ ∈ «T» σ, ‖F.ev s σ <| F.eta s τ‖
      rw [← norm_prod, ← map_prod]
      rfl
      have hp σ τ (h : τ ∈ «T» σ) : OVal ‖F.ev s σ <| F.eta s τ‖
      exact norm_pos_iff.mpr <| F.ev_eta_ne ν e (Finset.mem_filter.mp h).2.ne'
          <| congrArg Prod.snd
        e
      have hdiag σ  := V hm σ symm ▸ Finset.prod_pos <| hp σ
      have  := (by
        let «E» := evaluation «p» «K»
        rw [(by
          ext σ τ
          exact congrFun Res F.ev_repr σ |>.symm: Matrix.of _ = «E»
              * V F.atShift s mapMatrix F Matrix.of _),Matrix.det_mul,←
              RingHom.map_det,norm_mul,mul_pow,← norm_pow E.det,branch_det]
        exact mul_le_of_le_one_right F norm_nonneg _ <| pow_le_one₀ F norm_nonneg _ <|
            F.norm_atShift_le
          .. : ‖(Matrix.of μ σ τ F.ev s σ <| x τ).det‖ ^ 2 ≤ ‖(discr «K» : ℂ_[«p»])‖)
      rw [M.det_of_isLowerTriangular <| by
        intro σ τ this
        change F.ev s σ _ = 0
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr mk F Finset.mem_univ σ this) <|
            F.ev_eta ..,
          norm_prod] at this
      refine le_trans F le_of_eq J <| Real.log_le_log
        G pow_pos (Finset.prod_pos μ σ _ hdiag σ) _ this
      rw [Real.log_pow, Real.log_prod μ σ _ hdiag σ |>.ne']
      refine congrArg _ <| Finset.sum_congr rfl μ σ _ J
      rw [hm, Real.log_prod μ τ this hp σ τ this |>.ne'],
    F.contact_unram,
    fun hd s σ τ hm => by
      apply le_antisymm
      have := F.kernel_prod_bound <| F.ev_eta s σ
      rwa [Finset.prod_eq_single_of_mem τ F Finset.mem_univ _ ..] at this
      intro υ _ hne
      apply F.norm_ev_le .. |>.eq_or_lt.resolve_right
      intro this
      exact hne <| unram_ext hd <| (by
        intro
        simpa [ F.ev_succ_test s] using lt_of_le_of_lt W F.norm_ev_le_of_dvd _ _ Res F.test_dvd
            this :
          Match ..).overlap hm
      simpa [← F.norm_ev_xi_succ s τ] using F.norm_ev_le_of_dvd _ _ <| F.eta_dvd ..⟩

lemma lifts : F.prism «K» |>.Lifts where
  lift m A «B» _ _ hp c o f := by
    obtain ⟨g,hg⟩ := F.lift m hp c
    use Over.pair F f.comp g o, P Over.pair_r
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,hθ⟩ := hg y hy
    use z, Over.pair_l .. K trans congrArg f hz, ν σ F.ev_incl .. |>.trans J
    rw [F.atShift_T _ hy, hθ, pow_zero, pow_one]
  hom_ext hp f g ho ht:= F.pair_ext (RingHom.congr_fun
      <| F.hom_ext hp F f.comp _ F g.comp _ μ x hx ht _ receipt x hx rfl) ho
end Fontaine

/-- The coefficient prisms for the local jet construction. -/
theorem prisms «K» [Field «K»] [NumberField «K»] [IsGalois ℚ «K»] : Prisms «K» := by
  intro «p»
  obtain ⟨«F»⟩ := (⟨WittBuild.model «p»⟩ : Nonempty <| Fontaine «p»)
  exact mk _ F.lifts «K»
