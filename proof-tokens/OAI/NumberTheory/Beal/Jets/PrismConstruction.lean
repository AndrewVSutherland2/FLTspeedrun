-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Jets.FontaineWitt
import OAI.NumberTheory.Beal.Jets.FontaineDual
import OAI.NumberTheory.Beal.Jets.StageRings
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open NumberField
namespace Fontaine
variable {p : Nat.Primes} (F : Fontaine p)
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
def eta (s : ℕ)  := (F.factor K s).choose

variable (K) in
lemma xi_eq s : F.xi K s = ∏ σ, F.eta s σ := (F.factor ..).choose_spec.1
lemma eta_dvd s σ : F.eta s σ ∣ F.xi K s := by
  simp_all [F.xi_eq, Finset.dvd_prod_of_mem]

lemma ev_eta s (σ : Branch p K) : F.ev s σ (F.eta s σ) = 0 := (F.factor ..).choose_spec.2 σ
lemma kernel s (σ : Branch p K) x : F.ev s σ x = 0 ↔ F.eta s σ ∣ x := by
  classical
  constructor
  intro 
  let c := ∏ τ ∈ Finset.univ.erase σ, F.eta s τ
  have hc : F.xi K s = F.eta s σ * c
  simpa  [F.xi_eq] using (Finset.mul_prod_erase _ _ <| Finset.mem_univ σ).symm
  have reg := F.xi_regular K s
  rw [hc, mul_mem_nonZeroDivisors] at reg
  have h τ : F.ev s τ (x*c) = 0
  simp
  by_cases h : τ = σ
  apply Or.inl
  rwa [h]
  right
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩) <| F.ev_eta ..
  obtain ⟨y,hy⟩ := F.xi_dvd s _ h
  use y, (mul_cancel_right_mem_nonZeroDivisors reg.2).mp <| by rw [hy, hc, mul_right_comm]
  rintro ⟨_,rfl⟩
  rw [map_mul, F.ev_eta, zero_mul]

lemma test_dvd s (σ : Branch p K) x : F.eta s σ ∣ F.test s σ x :=
  (F.kernel ..).mp <| F.ev_test_self ..
lemma ev_eta_ne {s t} {σ τ : Branch p K} (hne : (s,σ) ≠ (t,τ)) : F.ev s σ (F.eta t τ) ≠ 0 := by
  intro h
  have vanish {x} (hx : F.eta t τ ∣ x) : F.ev s σ x = 0
  obtain ⟨_,rfl⟩ := hx
  rw [map_mul, h, zero_mul]
  by_cases hs : s = t
  subst t
  refine hne <| Prod.ext rfl <| branch_ext fun x => sub_eq_zero.mp ?_
  simpa only [ F.ev_test s] using vanish <| F.test_dvd ..
  have := vanish <| F.eta_dvd ..
  rw [xi, F.ev_incl] at this
  exact F.atShift_ξ_ne hs this

lemma contact_unram (hd : ‖(discr K : ℂ_[p])‖ = 1)
    s {σ τ : Branch p K} (hne : σ ≠ τ) : ‖F.ev s σ <| F.eta s τ‖ = 1 := by
  apply (F.norm_ev_le ..).eq_or_lt.resolve_right
  intro h
  refine hne <| unram_ext hd fun x => ?_
  rw [← F.ev_test s]
  exact lt_of_le_of_lt (F.norm_ev_le_of_dvd _ _ <| F.test_dvd ..) h

lemma contact_frob (hd : ‖(discr K : ℂ_[p])‖ = 1) s (σ τ : Branch p K) (hm : Match σ τ) :
    ‖F.ev (s+1) τ <| F.eta s σ‖ = ‖(p.val : ℂ_[p])‖ := by
  apply le_antisymm
  have := F.kernel_prod_bound <| F.ev_eta s σ
  rwa [Finset.prod_eq_single_of_mem τ (Finset.mem_univ _) ..] at this
  intro υ _ hne
  apply (F.norm_ev_le ..).eq_or_lt.resolve_right
  intro h
  exact hne <| unram_ext hd <| (by
    intro 
    simpa [ F.ev_succ_test s] using lt_of_le_of_lt (F.norm_ev_le_of_dvd _ _ <| F.test_dvd ..) h :
      Match ..).overlap hm
  simpa [← F.norm_ev_xi_succ s τ] using F.norm_ev_le_of_dvd _ _ <| F.eta_dvd ..

variable (K) in
lemma contact_discr [LinearOrder <| Branch p K] s :
    Real.log ‖(discr K : ℂ_[p])‖ ≥
      2 * ∑ σ : Branch p K, ∑ τ ∈ Finset.univ.filter (· < σ),
        Real.log ‖F.ev s σ <| F.eta s τ‖ := by
  let T (σ : Branch p K) := Finset.univ.filter (· < σ)
  let x σ := ∏ τ ∈ T σ, F.eta s τ
  let M := Matrix.of fun σ τ => F.ev s σ <| x τ
  have hm σ : ‖M σ σ‖ = ∏ τ ∈ T σ, ‖F.ev s σ <| F.eta s τ‖
  rw [← norm_prod, ← map_prod]
  rfl
  have hp σ τ (h : τ ∈ T σ) : 0 < ‖F.ev s σ <| F.eta s τ‖
  exact norm_pos_iff.mpr <| F.ev_eta_ne fun e => (Finset.mem_filter.mp h).2.ne' <| congrArg Prod.snd
    e
  have hdiag σ  := (hm σ).symm ▸ Finset.prod_pos <| hp σ
  have h  := F.ev_det_bound s x
  rw [M.det_of_isLowerTriangular <| by
    intro σ τ h
    change F.ev s σ _ = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ σ,h⟩) <| F.ev_eta ..,
      norm_prod] at h
  refine le_trans (le_of_eq ?_) <| Real.log_le_log
    (pow_pos (Finset.prod_pos fun σ _ => hdiag σ) _) h
  rw [Real.log_pow, Real.log_prod fun σ _ => (hdiag σ).ne']
  refine congrArg _ <| Finset.sum_congr rfl fun σ _ => ?_
  rw [hm, Real.log_prod fun τ h => (hp σ τ h).ne']

/-! ## First-order formula -/

open DualNumber TrivSqZeroExt
omit [NumberField K] [IsGalois ℚ K] in
def dualEv (s : ℕ) (σ : Branch p K) : F.R K →+* DualNumber ℂ_[p] :=
  Over.pair (F.dual.comp (F.frob s).toRingHom)
    <| (algebraMap ℂ_[p] _).comp <| restriction σ

section
omit [NumberField K] [IsGalois ℚ K]
lemma dualEv_incl s σ x :
    F.dualEv s σ (F.incl K x) = F.dual (F.frob s x) := Over.pair_l ..
lemma dualEv_const s σ x :
    F.dualEv s σ (F.const K x) = ⟨σ x, 0⟩ := Over.pair_r ..
lemma fst_dualEv s (σ : Branch p K) x : fst (F.dualEv s σ x) = F.ev s σ x := by
  let r := (fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom
  exact RingHom.congr_fun (by
    apply F.pair_ext <;> intro 
    rw [RingHom.comp_apply, dualEv_incl, ev_incl]
    exact F.fst_dual _
    rw [RingHom.comp_apply, dualEv_const, ev_const]; rfl : r.comp _ = F.ev ..) x

lemma dualEv_xi s σ : F.dualEv s σ (F.xi K s) = ⟨0,-1⟩ := by
  rw [xi, dualEv_incl]
  ext <;> simp

variable (K) in
def teich s x := F.incl K <| F.br s x
lemma dualEv_teich s σ {x} (hx : ‖x‖ ≤ 1) :
    F.dualEv s σ (F.teich K s x) = ⟨x, F.D x⟩ := by
  rw [teich, dualEv_incl, F.frob_br]
  exact TrivSqZeroExt.ext ((F.fst_dual _).trans <| F.bracket_spec hx) <| F.D_of hx
end

lemma dualSq s (σ : Branch p K) x (h : F.dualEv s σ x = 0) : F.eta s σ ^ 2 ∣ x := by
  obtain ⟨y,rfl⟩ := (F.kernel s σ x).mp <| by rw [← fst_dualEv, h]; rfl
  obtain ⟨z,hz⟩ := F.eta_dvd s σ
  have : snd (F.dualEv s σ <| F.xi K s * y) = 0
  simp [hz, mul_right_comm, map_mul, h, zero_mul]
  rw [map_mul, DualNumber.snd_mul, dualEv_xi, fst_dualEv] at this
  rw [sq]
  exact mul_dvd_mul_left _ <| (F.kernel ..).mp <| by simpa 

/-! ## Prism -/

variable (K)
def prism : Prism p K := ⟨_,
    _,
    _,
    fun i => F.ev_const i.1 i.2,
    fun i => F.norm_ev_le i.1 i.2,
    F.T.map _,
    by
        rintro _ ⟨y,hy,rfl⟩ hn i
        simpa  using F.atShift_T_ne _ hy fun h => by
          apply hn
          rw [h, map_zero],
    by
        simp_all [ev_incl, F.atShift_add_T],
    F.teich K,
    fun s x => ⟨_, F.br_mem .., rfl⟩,
    fun s σ x hx => (F.ev_incl ..).trans <| F.br_spec s hx,
    _,
    fun s => by rw [xi, ξ, map_sub]; rfl,
    fun i => F.eta i.1 i.2,
    F.xi_eq K,
    fun i => F.kernel i.1 i.2,
    F.ev_eta_ne,
    F.D,
    F.D_add,
    F.D_mul,
    fun i a b x z hx hz h he => by
        apply F.dualSq
        simp
        apply TrivSqZeroExt.ext <;>
        simp only [fst_sub, snd_sub, fst_add, snd_add, fst_mul, DualNumber.snd_mul] <;>
        simp [dualEv_teich _ _ _ hz, dualEv_teich _ _ _ hx, dualEv_teich _ _ _ h,
        dualEv_const, dualEv_xi, he] <;> ring,
    F.contact_discr K,
    F.contact_unram,
    F.contact_frob⟩

lemma lifts : (F.prism K).Lifts where
  lift m A B _ _ hp c o f := by
    obtain ⟨g,hg⟩ := F.lift m hp c
    use Over.pair (f.comp g) o, Over.pair_r _ _
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,hθ⟩ := hg y hy
    use z, (Over.pair_l ..).trans <| congrArg f hz, fun σ => (F.ev_incl ..).trans ?_
    rw [F.atShift_T _ hy, hθ, pow_zero, pow_one]
  hom_ext hp f g ho ht := F.pair_ext (RingHom.congr_fun <| F.hom_ext hp (f.comp _) (g.comp _) fun x
    hx =>
      ht _ ⟨x,hx,rfl⟩) ho
end Fontaine

/-- The coefficient prisms for the local jet construction. -/
theorem prisms K [Field K] [NumberField K] [IsGalois ℚ K] : Prisms K := by
  intro p
  obtain ⟨F⟩ := nonempty_fontaine p
  exact ⟨_, F.lifts K⟩
end OAI.NumberTheory.Beal.Jets
