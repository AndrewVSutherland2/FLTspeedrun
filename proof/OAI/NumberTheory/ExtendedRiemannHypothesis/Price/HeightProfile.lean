module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec
public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Existence

import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask
import OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade

/-!
# A cold price from a height obstruction

The arithmetic price realizes the plane metric and hence all label widths.
Test the height obstruction directly at all finite places
in the requested set, using the original tensor at the infinite places.
The tensor price uses bits, so divide the natural logarithms by log 2.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Flat Schanuel

open TensorHeight TensorPrice Arith NumberField

/-- The arithmetic price is already a price with the trivial absolute value.
The cap argument recovers its label widths over the number field itself. -/
public theorem exists_of_heightObstruction (hp : TensorHeight.HeightObstruction)
    (K : Type) [Field K] [NumberField K] : ∃ H : ColdPrice K, H.height := by
  obtain ⟨P, metric, hom, fence⟩ := hp K
  have ht : Flat.Tight P.overhead := fun a b =>
    (P.overhead_pair a b).trans (by rw [metric])
  have widths (s : Finset Plane) (hs : s.Nonempty) := ht.overhead P.asPrice hs
  let H : ColdPrice K := {
    toFlexPrice := P.flex
    width_nonneg s hs := by rw [← widths s hs]; exact P.asPrice.width_nonneg _ hs
    width_singleton a := by
      simpa only [← widths _ (Finset.singleton_nonempty a)] using P.asPrice.width_singleton _
    direct hs hL h := by rw [← widths _ hs]; exact P.asPrice.direct hs hL h
    hom := by
      intro X _ L T a ha
      rcases eq_or_ne T 0 with rfl | hT
      · simp
      rw [P.val_of_ne _ _ (Raw.obj_ne.mpr hT), P.val_of_ne _ _ (Raw.obj_ne.mpr hT),
        scaleBot_coe, ← mul_assoc]
      exact congrArg (fun x : ℝ => (↑(x * Real.log 2) : WithBot ℝ)) (hom a ha.le (Raw.of L T).obj)
  }
  refine ⟨H, ?_⟩
  intro X _ L T hT hi s a δ hd hall
  by_contra! hneg
  let : Places K := ⟨s⟩
  let := Fintype.ofFinite X
  have : Nonempty X := (Function.ne_iff.mp hT).nonempty
  have ht' : H.real L T = P (Raw.of L T).obj * Real.log 2 :=
    WithBot.coe_eq_coe.mp ((H.val_eq_real L hT).symm.trans
      (P.val_of_ne L T (Raw.obj_ne.mpr hT)))
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let r : LocalIndex K → ℝ := Sum.elim a (fun σ => Real.log (archEu σ T))
  let u := fun t => r t / Real.log 2
  have neg : tax u < 0 := by
    rw [tax_neg_iff]
    simp only [u, ← mul_div_assoc, ← Finset.sum_div]
    exact div_neg_of_neg_of_pos (by rwa [Fintype.sum_sum_type]) hp
  apply fence L T hT hi u neg (δ / Real.log 2) (by positivity)
  refine hall.mono fun n hn t => ?_
  have unit (i) : (2:ℝ)^(n*u i) = Real.exp (n * r i) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_left_comm]
    simp only [u, mul_div_cancel₀ _ hp.ne']
  cases t with
  | inl w =>
    obtain ⟨Z, hz, he⟩ := hn w
    refine ⟨tpow T n - Z, ?_, ?_⟩
    · rwa [LocalBound, unit]
    · rw [sub_sub_cancel]
      intro nz
      change P.flex.val _ _ ≤ _ at hz
      rw [P.val_of_ne _ _ nz, WithBot.coe_le_coe, ht'] at hz
      apply le_of_mul_le_mul_right _ hp
      rwa [mul_assoc (n:ℝ), sub_mul, div_mul_cancel₀ _ hp.ne']
  | inr σ =>
    refine ⟨tpow T n, ?_, ?_⟩
    · simp [LocalBound, unit, archEu_tpow, Real.exp_nat_mul, r, Real.exp_log (archEu_pos σ hT)]
    · rw [sub_self]
      exact fun nz => (nz (Raw.obj_zero.mpr rfl)).elim

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
