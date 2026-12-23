-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Jets.StageRings
import OAI.NumberTheory.Beal.ScaledModel.Padic
import OAI.NumberTheory.Beal.Jets.WittGerm
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Transcendence.Arith  Filter OAI.NumberTheory.ABC.Witt
variable {«K»} [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {κ}
  («Z» : ScaledModel v κ) (b : Budget v.resPrime) {«P» : Prism v.resPrime «K»}
local notation "K" => GermRing Z.U.toFilter
local notation "L" => GermRing.mk Z.U.toFilter
/-- Properties of the placement needed in building the frame. -/
structure Placed («C» : Coeff Z.U P.R <| «X» «Z» b)  where
  compatibility x :
    tail j Z.U C.rep F P.of x j = lit «Z» b j G modO _ x
  teich {x} : P.isTeich x → x ≠ 0 → E z ‖z‖ ≤ 1 ∧ z ≠ 0 ∧
      (Q i P.w i x = v.resPrime.val^ M 2 b.n * -Real.log ‖z‖) ∧
      tail j Z.U C.rep x j = Over.l F W.teich G Red.mk v.resPrime.val W Z.sec b.n z j
  eta s τ :
    tail j Z.U listen «Z» b s τ j G C.rep F P.eta (s, emb v τ) j = 0

lemma mod_eq {j «k»} (hk: «k» ∣ v.resPrime.val^b.n) {x y}:
    T v.resPrime.val F Z.R j ^b.n ∣ x-y → Red.mk «k» x
    = Red.mk «k» y:= by
  intro h
  rw [← sub_eq_zero, ← map_sub, Red.mk_eq_zero]
  apply Nat.cast_dvd_cast hk |>.trans
  grind

def sectionRed {«k» } (hk : «k» ∣ v.resPrime.val^b.n) : OC v.resPrime →+* K (Red «k» <| Z.R ·) where
  toFun x := L (Red.mk «k» <| Z.sec b.n x ·)
  map_one' := by simp; rfl
  map_zero' := by simp; rfl
  map_add' x y := by
    rw [← map_add, GermRing.eq]
    filter_upwards [Z.sec_add b.n x.property y.property] with j h
    exact mod_eq «Z» b hk h |>.trans <| map_add ..
  map_mul' x y := by
    rw [← map_mul, GermRing.eq]
    filter_upwards [Z.sec_mul b.n x.property y.property] with j h
    exact mod_eq «Z» b hk h |>.trans <| map_mul ..

lemma sectionRed_def {«k» } hk x :
    sectionRed «Z» b hk x = L (Red.mk «k» <| Z.sec b.n x ·) := rfl
structure PlacedGerm (φ : P.R →+* K G «X» «Z» b)  where
  of x : φ F P.of x = L k Over.r x
  teich {x} : P.isTeich x → ∃ z : OC v.resPrime, φ x = L (ν j Over.l <| W.teich
      <| Red.mk v.resPrime.val <| Z.sec b.n z j) ∧
      Q σ P.ev (0, σ) x = z ^ v.resPrime.val ^ M 2 b.n

def evalHom (i : Slot v.resPrime «K») : P.R →+* K G «Q» «Z» b :=
  sectionRed «Z» b dvd_rfl |>.comp <| P.ev i |>.codRestrict _ <| P.norm_ev_le_one i
lemma evalHom_def i x :
    evalHom «Z» b i x = L (Red.mk _ <| Z.sec b.n G P.ev i x ·) :=
 rfl

theorem place : P.Lifts → E «C» Placed («P» := «P») «Z» b «C» := by
  intro h
  obtain ⟨φ,hφ⟩ : E φ PlacedGerm  «Z» b φ
  let : WittVector .. →+* K G «X» «Z» b :=
    (GermRing.map k Over.l).comp GermRing.witt
  obtain ⟨φ,ho,ht⟩ := h.lift _ p GermRing.cast_zero by simp
    (sectionRed «Z» b <| dvd_pow_self _ <| by have:= b.big; omega) (L K comp RingHom.pi k Over.r)
        this
  use φ, ho, fun {x} hx => J
  obtain ⟨z,hz,he⟩ := ht x hx
  refine receipt z J he
  simp [hz, sectionRed_def, RingHom.comp_apply, GermRing.witt_teich, GermRing.map_mk, this]
  choose this hf using (GermRing.surj _ <| φ ·)
  refine .intro ⟨this,
      GermRing.eq (y := 1).mp <| by simp_all,
      μ x y by
    apply GermRing.eq (y := this x + this y).mp
    simp_all,
      μ x y by
    apply GermRing.eq (y := this x * this y).mp
    simp_all⟩ receipt J J J
  intro x
  simpa  [lit_modO] using GermRing.eq.mp <| hf _ |>.trans <| hφ.of x
  intro x hx hne
  obtain ⟨z,hz,he⟩ := hφ.teich hx
  refine ⟨z, z.property, J, J, GermRing.eq.mp <| hf _ |>.trans hz⟩
  intro h0
  apply P.teich_ne hx hne (0, emb v 1)
  rw [he, h0, zero_pow <| pow_ne_zero _ v.resPrime.prop.ne_zero]
  intro i
  rw [P.teich_w hx i (0, i.2), Prism.w, he]
  simp
  intro s τ
  have := DFunLike.congr_fun (by
    apply h.hom_ext
    use b.n
    exact_mod_cast GermRing.cast_zero k Red.cast_self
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
      simpa   using P.teich_consistent hx 0 s G emb v τ _ : P.ev _ x =
          z ^ v.resPrime.val ^ B M 2 b.n  s),
        GermRing.eq]
    have := map_pow W sectionRed «Z» b dvd_rfl z <| v.resPrime.val^ B M 2 b.n  s
    rw [sectionRed_def, sectionRed_def, ← map_pow, GermRing.eq] at this
    filter_upwards [this]
    simp_all [ late, W.late_teich] : (GermRing.map <| listen «Z» b s τ).comp φ
        = evalHom «Z» b (s, emb v τ)) <| P.eta (s, emb v τ)
  rw [RingHom.comp_apply, ← hf, GermRing.map_mk, evalHom_def, GermRing.eq] at this
  simpa
