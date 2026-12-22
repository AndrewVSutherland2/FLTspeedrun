-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Jets.StageRings
import OAI.NumberTheory.Beal.ScaledModel.Padic
import OAI.NumberTheory.Beal.Jets.WittGerm
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Transcendence.Arith NumberField Filter OAI.NumberTheory.ABC.Witt
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (b : Budget v.resPrime) {P : Prism v.resPrime K}
local notation "p" => v.resPrime.val
local notation "u" => Z.U.toFilter
local notation "G" => GermRing u
local notation "mk" => GermRing.mk u
/-- Properties of the placement needed in building the frame. -/
structure Placed (C : Coeff Z.U P.R <| X Z b)  where
  compatibility x :
    ∀ᶠ j in Z.U, C.rep (P.of x) j = lit Z b j (modO _ x)
  teich {x} (hx : P.isTeich x) (hne : x ≠ 0) :
    ∃ z , ‖z‖ ≤ 1 ∧ z ≠ 0 ∧
      (∀ i, P.w i x = p^(2*b.n) * -Real.log ‖z‖) ∧
      ∀ᶠ j in Z.U, C.rep x j = Over.l (W.teich <| Red.mk p <| Z.sec b.n z j)
  eta s τ :
    ∀ᶠ j in Z.U, listen Z b s τ j (C.rep (P.eta (s, emb v τ)) j) = 0

lemma mod_eq {j } {k } (hk : k ∣ p^b.n) {x y }
    (h : (p : Z.R j)^b.n ∣ x-y) : Red.mk k x = Red.mk k y := by
  rw [← sub_eq_zero, ← map_sub, Red.mk_eq_zero]
  apply (Nat.cast_dvd_cast hk).trans
  grind

def sectionRed {k } (hk : k ∣ p^b.n) : OC v.resPrime →+* G fun j => Red k <| Z.R j where
  toFun x := mk fun j => Red.mk k <| Z.sec b.n x j
  map_one' := by simp; rfl
  map_zero' := by simp; rfl
  map_add' x y := by
    rw [← map_add, GermRing.eq]
    filter_upwards [Z.sec_add b.n x.property y.property] with j h
    exact (mod_eq Z b hk h).trans <| map_add ..
  map_mul' x y := by
    rw [← map_mul, GermRing.eq]
    filter_upwards [Z.sec_mul b.n x.property y.property] with j h
    exact (mod_eq Z b hk h).trans <| map_mul ..

lemma sectionRed_def {k } hk x :
    sectionRed Z b hk x = mk fun j => Red.mk k <| Z.sec b.n x j := rfl
structure PlacedGerm (φ : P.R →+* G (X Z b))  where
  of x : φ (P.of x) = mk fun _ => Over.r x
  teich {x} (hx : P.isTeich x) :
    ∃ z : OC v.resPrime, φ x = mk (fun j => Over.l <| W.teich <| Red.mk p <| Z.sec b.n z j) ∧
      ∀ σ, P.ev (0, σ) x = z ^ p ^ (2*b.n)

theorem exists_germ (h : P.Lifts) : ∃ φ, PlacedGerm (P := P) Z b φ := by
  let f : WittVector .. →+* G (X Z b) :=
    (GermRing.map fun _ => Over.l).comp GermRing.witt
  obtain ⟨φ,ho,ht⟩ := h.lift _ (GermRing.cast_zero <| by simp)
    (sectionRed Z b <| dvd_pow_self _ <| by have := b.big; omega) ((mk).comp <| RingHom.pi fun _ =>
      Over.r) f
  use φ, ho, fun {x} hx => ?_
  obtain ⟨z,hz,he⟩ := ht x hx
  refine ⟨z,?_,he⟩
  simp [hz, sectionRed_def, RingHom.comp_apply, GermRing.witt_teich, GermRing.map_mk, f]

def evalHom (i : Slot v.resPrime K) : P.R →+* G (Q Z b) :=
  (sectionRed Z b dvd_rfl).comp <| (P.ev i).codRestrict _ <| P.norm_ev_le_one i
lemma evalHom_def i x :
    evalHom Z b i x = mk fun j => Red.mk _ <| Z.sec b.n (P.ev i x) j :=
  sectionRed_def Z b dvd_rfl _

lemma eval_germ (h : P.Lifts) {φ} (hφ : PlacedGerm (P := P) Z b φ)
    s τ : (GermRing.map <| listen Z b s τ).comp φ = evalHom Z b (s, emb v τ) := by
  apply h.hom_ext
  use b.n
  exact_mod_cast GermRing.cast_zero fun _ => Red.cast_self
  intro 
  rw [RingHom.comp_apply, hφ.of, GermRing.map_mk, evalHom_def, P.ev_of, GermRing.eq]
  apply Eventually.of_forall
  intro 
  rw [listen_r, branch_def, ← Z.sec_embedding b.n]
  rfl
  intro x hx
  obtain ⟨z,hz,he⟩ := hφ.teich hx
  rw [RingHom.comp_apply, hz, GermRing.map_mk, evalHom_def, (by
    rw [pow_add, pow_mul, ← he _]
    simpa   using P.teich_consistent hx 0 s (emb v τ) _ : P.ev _ x = z ^ p ^ (2*b.n+s)),
      GermRing.eq]
  have hm := map_pow (sectionRed Z b dvd_rfl) z <| p^(2*b.n+s)
  rw [sectionRed_def, sectionRed_def, ← map_pow, GermRing.eq] at hm
  filter_upwards [hm] 
  simp_all [listen_l, late, W.late_teich, map_pow]

theorem place (h : P.Lifts) : ∃ C, Placed (P := P) Z b C := by
  obtain ⟨φ,hφ⟩ := exists_germ Z b h
  choose f hf using fun x => GermRing.surj _ <| φ x
  let C : Coeff Z.U .. := ⟨f,
      GermRing.eq (y := 1).mp <| by simp_all,
      fun x y => by
    apply GermRing.eq (y := f x + f y).mp
    simp_all,
      fun x y => by
    apply GermRing.eq (y := f x * f y).mp
    simp_all⟩
  refine .intro C ⟨?_, ?_, ?_⟩
  intro x
  simpa  [lit_modO] using GermRing.eq.mp <| (hf _).trans <| hφ.of x
  intro x hx hne
  obtain ⟨z,hz,he⟩ := hφ.teich hx
  refine ⟨z, z.property, ?_, ?_, GermRing.eq.mp <| (hf _).trans hz⟩
  intro h0
  apply P.teich_ne hx hne (0, emb v 1)
  rw [he, h0, zero_pow <| pow_ne_zero _ v.resPrime.prop.ne_zero]
  intro i
  rw [P.teich_w hx i (0, i.2), Prism.w, he]
  simp
  intro s τ
  have := DFunLike.congr_fun (eval_germ Z b h hφ s τ) <| P.eta (s, emb v τ)
  rw [RingHom.comp_apply, ← hf, GermRing.map_mk, evalHom_def, GermRing.eq] at this
  simpa 
end OAI.NumberTheory.Beal.Jets.Build
