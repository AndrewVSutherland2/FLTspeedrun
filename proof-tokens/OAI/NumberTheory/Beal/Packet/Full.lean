-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Packet
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples

noncomputable section
namespace OAI.NumberTheory.Beal.Packet
open NumberField Cone ProbeCalculus
variable {ι} {«u» : Ultrafilter ι} (L)
variable {K} [Field K] {q A} [Fintype A]
theorem cost_tap_id («P» : Packet K q A) {h } : Z h → (Read.tap F up h k id :
    Read L k P.env).cost =
      Asymptotic.const «u»
        (2 * h * P.angle.ω * S a Real.log F Fintype.card V P.leaf a α) := by
  intro hh
  simp only [env, Read.cost_tap_id_pi,
    Read.cost_tap_id_atom_up hh, Angle.mass_side, Nat.card_eq_fintype_card, ← map_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_ofNat,  Finset.mul_sum, Asymptotic.const_inj]
  ring
