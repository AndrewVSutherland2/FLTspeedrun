-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Existence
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
theorem exists_of_heightObstruction (hp : TensorHeight.HeightObstruction)
    K [Field K] [NumberField K] : ∃ H : ColdPrice K, H.height := by
  obtain ⟨P, metric, hom, fence⟩ := hp K
  have widths (s : Finset Plane) (hs : s.Nonempty) := (by
    intro a b
    apply (P.overhead_pair ..).trans
    rw [metric] : Flat.Tight P.overhead).overhead P.asPrice hs
  let H : ColdPrice K := {
    toFlexPrice := P.flex
    width_nonneg s hs := widths s hs ▸ P.asPrice.width_nonneg _ hs
    width_singleton a := by
      simpa  [← widths ..] using P.asPrice.width_singleton _
    direct hs hL h := widths _ hs ▸ P.asPrice.direct hs hL h
    hom := by
      intro X _ L T a ha
      rcases eq_or_ne T 0 with rfl | hT
      simp
      rw [P.val_of_ne _ _ <| Raw.obj_ne.mpr hT, P.val_of_ne _ _ <| Raw.obj_ne.mpr hT,
        scaleBot_coe, ← mul_assoc]
      exact congrArg (fun x  => (↑x * Real.log 2 : WithBot ℝ)) <| hom a ha.le (Raw.of L T).obj
  }
  use H
  intro X _ L T hT hi s a δ hd hall
  by_contra! 
  let : Places K := .mk s
  let := Fintype.ofFinite X
  have hp : 0 < Real.log 2
  apply Real.log_pos
  norm_num
  let r  := Sum.elim a fun σ => Real.log <| archEu σ T
  let u := fun t => r t / Real.log 2
  apply fence L T hT hi u (by
    rw [tax_neg_iff]
    simp only [u, ← mul_div_assoc, ← Finset.sum_div]
    apply div_neg_of_neg_of_pos _ hp
    rwa [Fintype.sum_sum_type]) (δ / Real.log 2) <| by positivity
  apply hall.mono
  intro n hn t
  have unit i : 2^(n*u i) = Real.exp (n * r i)
  rw [Real.rpow_def_of_pos <| by norm_num, mul_left_comm]
  simp  [u, mul_div_cancel₀ _ hp.ne']
  cases t with
  | inl w =>
    obtain ⟨Z, hz, he⟩ := hn w
    use tpow T n - Z
    constructor
    rwa [LocalBound, unit]
    simp
    intro nz
    rw [P.val_of_ne _ _ nz, WithBot.coe_le_coe, WithBot.coe_eq_coe.mp <| (H.val_eq_real L
      hT).symm.trans
    <| P.val_of_ne L T <| Raw.obj_ne.mpr hT] at hz
    apply le_of_mul_le_mul_right _ hp
    rwa [mul_assoc _, sub_mul, div_mul_cancel₀ _ hp.ne']
  | inr σ =>
    use tpow T n
    constructor
    simp [LocalBound, unit, archEu_tpow, Real.exp_nat_mul, r, Real.exp_log <| archEu_pos σ hT]
    simp
    exact fun nz => (nz <| Raw.obj_zero.mpr rfl).elim
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
