module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Jets.StageRings
public import OAI.NumberTheory.Beal.ScaledModel.Padic
import OAI.NumberTheory.Beal.Jets.WittGerm
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Transcendence.Arith NumberField Filter OAI.NumberTheory.ABC.Witt
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (b : Budget v.resPrime) {P : Prism v.resPrime K}
/-- Properties of the placement needed in building the frame. -/
public structure Placed (C : Coeff Z.U P.R (X Z b)) : Prop where
  compatibility (x : 𝓞 K) :
    ∀ᶠ j in Z.U, C.rep (P.of x) j = lit Z b j (modO _ x)
  teich {x} (hx : P.isTeich x) (hne : x ≠ 0) :
    ∃ z : ℂ_[v.resPrime.val], ‖z‖ ≤ 1 ∧ z ≠ 0 ∧
      (∀ i, P.w i x = (v.resPrime.val:ℝ)^(2*b.n) * (-Real.log ‖z‖)) ∧
      ∀ᶠ j in Z.U, C.rep x j = Over.l (W.teich (Red.mk v.resPrime.val (Z.sec b.n z j)))
  eta (s : ℕ) (τ : Gal(K/ℚ)) :
    ∀ᶠ j in Z.U, listen Z b s τ j (C.rep (P.eta (s, emb v τ)) j) = 0

private lemma mod_eq {j : Z.ι} {k : ℕ} (hk : k ∣ v.resPrime.val^b.n) {x y : Z.R j}
    (h : (v.resPrime.val : Z.R j)^b.n ∣ x-y) : Red.mk k x = Red.mk k y := by
  rw [← sub_eq_zero, ← map_sub, Red.mk_eq_zero]
  exact (Nat.cast_dvd_cast hk).trans (by rwa [Nat.cast_pow])

private def sectionRed {k : ℕ} (hk : k ∣ v.resPrime.val^b.n) :
    OC v.resPrime →+* GermRing Z.U.toFilter (fun j => Red k (Z.R j)) where
  toFun x := GermRing.mk Z.U.toFilter (fun j => Red.mk k (Z.sec b.n x j))
  map_one' := by simp; exact map_one (GermRing.mk Z.U.toFilter)
  map_zero' := by simp; exact map_zero (GermRing.mk Z.U.toFilter)
  map_add' x y := by
    rw [← map_add, GermRing.eq]
    filter_upwards [Z.sec_add b.n x.property y.property] with j h
    exact (mod_eq Z b hk h).trans (map_add ..)
  map_mul' x y := by
    rw [← map_mul, GermRing.eq]
    filter_upwards [Z.sec_mul b.n x.property y.property] with j h
    exact (mod_eq Z b hk h).trans (map_mul ..)

private lemma sectionRed_def {k : ℕ} (hk : k ∣ v.resPrime.val^b.n) (x : OC v.resPrime) :
    sectionRed Z b hk x = GermRing.mk Z.U.toFilter (fun j => Red.mk k (Z.sec b.n x j)) := rfl
private structure PlacedGerm (φ : P.R →+* GermRing Z.U.toFilter (X Z b)) : Prop where
  of (x : 𝓞 K) : φ (P.of x) = GermRing.mk Z.U.toFilter (fun _ => Over.r x)
  teich {x} (hx : P.isTeich x) :
    ∃ z : OC v.resPrime, φ x = GermRing.mk Z.U.toFilter (fun j =>
      Over.l (W.teich (Red.mk v.resPrime.val (Z.sec b.n z j)))) ∧
      ∀ σ, P.ev (0, σ) x = (z : ℂ_[v.resPrime.val]) ^ (v.resPrime.val ^ (2*b.n))

private theorem exists_germ (h : P.Lifts) : ∃ φ, PlacedGerm (P := P) Z b φ := by
  let o : 𝓞 K →+* GermRing Z.U.toFilter (X Z b) :=
      (GermRing.mk Z.U.toFilter).comp (RingHom.pi (fun _ => Over.r))
  let f : WittVector v.resPrime.val (GermRing Z.U.toFilter (fun j => Red v.resPrime.val (Z.R j)))
      →+* GermRing Z.U.toFilter (X Z b) :=
    (GermRing.map (fun _ => Over.l)).comp GermRing.witt
  have hp : v.resPrime.val ∣ v.resPrime.val^b.n := dvd_pow_self _ (by have := b.big; omega)
  obtain ⟨φ,ho,ht⟩ := h.lift (2*b.n) (GermRing.cast_zero (fun _ => Red.cast_self))
    (sectionRed Z b hp) o f
  refine ⟨φ, ho, fun {x} hx => ?_⟩
  obtain ⟨z,hz,he⟩ := ht x hx
  refine ⟨z,?_,he⟩
  simp [hz, sectionRed_def, RingHom.comp_apply, GermRing.witt_teich, GermRing.map_mk, f]

private def evalHom (i : Slot v.resPrime K) : P.R →+* GermRing Z.U.toFilter (Q Z b) :=
  (sectionRed Z b dvd_rfl).comp ((P.ev i).codRestrict (OC v.resPrime) (P.norm_ev_le_one i))
private lemma evalHom_def (i : Slot v.resPrime K) (x : P.R) :
    evalHom Z b i x = GermRing.mk Z.U.toFilter (fun j => Red.mk _ (Z.sec b.n (P.ev i x) j)) :=
  sectionRed_def Z b dvd_rfl _

private lemma eval_germ (h : P.Lifts) {φ} (hφ : PlacedGerm (P := P) Z b φ)
    (s : ℕ) (τ : Gal(K/ℚ)) : (GermRing.map (listen Z b s τ)).comp φ = evalHom Z b (s, emb v τ) := by
  apply h.hom_ext
  · refine ⟨b.n, ?_⟩
    simpa [← Nat.cast_pow] using GermRing.cast_zero (fun _ => Red.cast_self)
  · intro x
    rw [RingHom.comp_apply, hφ.of, GermRing.map_mk, evalHom_def, P.ev_of, GermRing.eq]
    refine Eventually.of_forall fun j => ?_
    rw [listen_r, branch_def, emb_apply, ← Z.sec_embedding b.n]
    rfl
  · intro x hx
    obtain ⟨z,hz,he⟩ := hφ.teich hx
    have he' : P.ev (s, emb v τ) x = (z : ℂ_[v.resPrime.val]) ^ (v.resPrime.val ^ (2*b.n+s)) := by
      rw [pow_add, pow_mul, ← he (emb v τ)]
      simpa only [zero_add] using P.teich_consistent hx 0 s (emb v τ) (emb v τ)
    rw [RingHom.comp_apply, hz, GermRing.map_mk, evalHom_def, he', GermRing.eq]
    have hm := map_pow (sectionRed Z b dvd_rfl) z (v.resPrime.val^(2*b.n+s))
    rw [sectionRed_def, sectionRed_def, ← map_pow, GermRing.eq] at hm
    filter_upwards [hm] with j hj
    simpa [listen_l, late, W.late_teich, map_pow] using hj.symm

public theorem place (h : P.Lifts) : ∃ C, Placed (P := P) Z b C := by
  obtain ⟨φ,hφ⟩ := exists_germ Z b h
  choose f hf using fun x => GermRing.surj _ (φ x)
  let C : Coeff Z.U P.R (X Z b) := {
    rep := f
    one := (GermRing.eq (y := 1)).mp (by rw [hf, map_one, map_one])
    add := fun x y => (GermRing.eq (y := f x + f y)).mp (by rw [hf, map_add, map_add, hf, hf])
    mul := fun x y => (GermRing.eq (y := f x * f y)).mp (by rw [hf, map_mul, map_mul, hf, hf])
  }
  refine ⟨C, ⟨?_, ?_, ?_⟩⟩
  · intro x
    simpa only [lit_modO] using GermRing.eq.mp ((hf _).trans (hφ.of x))
  · intro x hx hne
    obtain ⟨z,hz,he⟩ := hφ.teich hx
    refine ⟨z, z.property, ?_, ?_, GermRing.eq.mp ((hf _).trans hz)⟩
    · intro h0
      exact P.teich_ne hx hne (0, emb v 1)
        (by rw [he, h0, zero_pow (pow_ne_zero _ v.resPrime.prop.ne_zero)])
    · intro i
      rw [P.teich_w hx i (0, i.2), Prism.w, he, norm_pow, Real.log_pow]
      simp
  · intro s τ
    have := DFunLike.congr_fun (eval_germ Z b h hφ s τ) (P.eta (s, emb v τ))
    rw [RingHom.comp_apply, ← hf, GermRing.map_mk, evalHom_def, P.ev_eta_self, GermRing.eq] at this
    simpa using this
end OAI.NumberTheory.Beal.Jets.Build
