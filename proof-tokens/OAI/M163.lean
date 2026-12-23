import OAI.NumberTheory.Beal.Jets.Prism
import OAI.NumberTheory.Transcendence.Arith.Local.Basic
-- From OAI/NumberTheory/Beal/Jets/FontaineBase.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open NumberField
section

/-- Valuation ring of ℂ_[p], with membership defined using the norm. -/
abbrev OC («p» : Nat.Primes) := OAI.NumberTheory.Transcendence.Arith.Local.integers ℂ_[«p»]
variable {«p» «K»} [Field «K»] [NumberField «K»]

structure Prism.Lifts («P» : Prism «p» «K»)  where
  lift m {A «B» : Type} [CommRing A] [CommRing «B»]
    (hp : T p.val «B» = 0) (c : OC «p» →+* «B») (o : 𝓞 «K» →+* A) (f : WittVector .. →+* A) :
    ∃ φ : P.R →+* A, (Q x φ F P.of x = o x) ∧
      Q x P.isTeich x → E z φ x = f G WittVector.teichmuller «p» F c z ∧
        Q σ P.ev (0, σ) x = z ^ p.val ^ m

  hom_ext {A : Type} [CommRing A] (hp : IsNilpotent T p.val A) (f g : P.R →+* A)
    : (Q x f F P.of x = g F P.of x) → (Q x P.isTeich x → f x = g x) → f = g
def Prisms «K» [Field «K»] [NumberField «K»]  := Q «p» ∃ «P» : Prism «p» «K», P.Lifts
end
open OAI.NumberTheory.Transcendence.Arith.Local

/-- Base-prism data. -/
structure Fontaine («p» : Nat.Primes) where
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

  lift m {«B» : Type} [CommRing «B»] (hp : T p.val «B» = 0) (c : OC «p» →+* «B») :
    ∃ f: A →+* WittVector ..,Local x «T» E z f x = WittVector.teichmuller «p» F c z ∧ θ x
        = z ^ p.val ^ m
  hom_ext {«B» : Type} [CommRing «B»] (hp : IsNilpotent T p.val «B») (f g : A →+* «B») :
    (Local x «T» f x = g x) → f = g
namespace Fontaine
attribute [instance] ring domain
variable {«p»} («F» : Fontaine «p»)

def T_zero_of {x} h  (hx : F.θ x = 0) :=
  zero_dvd_iff.mp <| F.T_dvd F.T_zero h <| by simp_all

@[simp] lemma bracket_zero : F.bracket 0 = 0 :=
  F.T_zero_of F F.bracket_mem _ p F.bracket_spec by simp
def atShift s := F.θ.comp V F.frob s toRingHom
lemma atShift_apply s x : F.atShift s x = F.θ G F.frob s x := rfl
lemma norm_atShift_le s x : ‖F.atShift s x‖ ≤ 1 := F.norm_le _

lemma unit_atShift {s x} : ‖F.atShift s x‖ = 1 → IsUnit x := by
  intro h
  simpa using F.unit h |>.map V F.frob s symm
variable (s) {x}

lemma atShift_T : x ∈ F.T → F.atShift s x = F.θ x ^ p.val ^ s := by
  intro hx
  rw [atShift_apply, F.frob_teich s hx, map_pow]

lemma atShift_T_ne : x ∈ F.T → x ≠ 0 → F.atShift s x ≠ 0 := by
  intro hx hne
  simpa only [F.atShift_T s hx] using pow_ne_zero _ <| mt F F.T_zero_of hx hne

lemma atShift_add_T s n {x} : x ∈ F.T → F.atShift B s n x = F.atShift s x ^ p.val ^ n := by
  intro hx
  rw [F.atShift_T _ hx, F.atShift_T _ hx, pow_add, pow_mul]
def br s x := F.frob s K symm F.bracket x
lemma br_mem s x : F.br s x ∈ F.T := F.frob_mem s <| F.bracket_mem _
@[simp] lemma frob_br s x : F.frob s G F.br s x = F.bracket x := F.frob s |>.apply_symm_apply _

lemma br_spec : ‖x‖ ≤ 1 → F.atShift s G F.br s x = x := by
  intro hx
  rw [atShift_apply, frob_br, F.bracket_spec hx]

lemma br_succ : ‖x‖ ≤ 1 → F.atShift u s G F.br s x = x ^ p.val := by
  intro hx
  rw [P F.atShift_add_T <| F.br_mem .., F.br_spec _ hx, pow_one]
def param := p.val - F.bracket p.val

@[simp] lemma θ_param : F.θ F.param = 0 := by
  rw [param, map_sub, map_natCast, F.bracket_spec (norm_p_lt_one ..).le, sub_self]
def ξ s := p.val - F.br s p.val
@[simp] lemma frob_ξ s : F.frob s F F.ξ s = F.param := by simp [ξ, param]

lemma dvd_of_atShift {s x} : F.atShift s x = 0 → F.ξ s ∣ x := by
  intro hx
  have : F.param ∣ F.frob s x := F.ker _ hx
  rw [← F.frob_ξ s] at this
  simpa only [RingEquiv.symm_apply_apply] using map_dvd V F.frob s symm this

lemma norm_sub_of_lt {x y : ℂ_[«p»]} : ‖y‖ < ‖x‖ → ‖x-y‖ = ‖x‖ := by
  intro h
  have : ‖-y‖ < ‖x‖
  simpa
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne',
    max_eq_left this.le]

lemma normP_pos («p» : Nat.Primes) : OVal ‖(p.val : ℂ_[«p»])‖ := by
  apply norm_pos_iff.mpr
  exact_mod_cast p.prop.ne_zero

lemma normP_pow_lt {«k»} : 1 < «k» → ‖(p.val : ℂ_[«p»]) ^ «k»‖ < ‖(p.val : ℂ_[«p»])‖ := by
  intro hk
  simpa  using
    pow_lt_pow_right_of_lt_one₀ F normP_pos «p» Res norm_p_lt_one hk

lemma norm_succ_ξ s : ‖F.atShift u s <| F.ξ s‖ = ‖(p.val : ℂ_[«p»])‖ := by
  rw [ξ, map_sub, map_natCast, F.br_succ _ (norm_p_lt_one ..).le]
  exact norm_sub_of_lt <| normP_pow_lt p.prop.one_lt

lemma atShift_ξ_ne {s t} : t ≠ s → F.atShift t F F.ξ s ≠ 0 := by
  intro hne
  rw [ξ, map_sub, map_natCast, sub_ne_zero, ne_comm]
  intro ht
  have := F.br_spec s X norm_p_lt_one «p» _ le
  have H {x} hx  {i j} (h : i < j)
      (hi : F.atShift i x = p.val) (hj : F.atShift j x = p.val) : False
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [P F.atShift_add_T hx, hi] at hj
  exact (normP_pow_lt <| one_lt_pow₀ p.prop.one_lt <| by omega).ne <| congrArg norm hj
  rcases hne.lt_or_gt with h|h
  exact H Res F.br_mem h ht this
  exact H Res F.br_mem h this ht

lemma ξ_ne s : F.ξ s ≠ 0 := by
  intro
  apply F.atShift_ξ_ne <| Nat.succ_ne_self s
  grind

lemma param_ne : F.param ≠ 0 := by
  simpa only [← F.frob_ξ 0] using map_ne_zero_iff _ V F.frob _ injective K mpr F.ξ_ne _
