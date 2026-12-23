-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ScaledModel
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith NumberField Filter
open scoped Topology
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ}
  («Z» : ScaledModel v κ)
/-- Zoomed valuation of a sequence lifted from the labs (depending on outer index). -/
def Val (x : Q j Z.R j) (d : ℝ)  :=
  ∃ c : Z.I → Z.B,
    (tail i Z.u c i ∈ V Z.lab i O ∧ c i ≠ 0) ∧
    (tail j Z.U Z.red j F c j.1 = x j) ∧
    Tendsto (ν i Z.b i * - Real.log w V Z.lab i av c i) Z.u F 𝓝 d

lemma val_glob {a } (ha : a ≠ 0) :
    Z.Val (Z.glob · a) <| κ * - Real.log F v.abv a := by
  have ha' : T a K ≠ 0
  simpa
  refine ⟨k Z.emb a, Eventually.of_forall ν i J,
    Eventually.of_forall ν j Z.red_emb .., J⟩
  obtain ⟨«k», _⟩ := LocalModel.U Z.B |>.toFilter.nonempty_of_mem univ_mem
  use Z.lab i |>.S_le_O «k» <| Z.emb_mem .., map_ne_zero _ |>.mpr ha'
  apply Z.tendsto_bt.mul_const _ |>.congr
  intro
  rw [Z.av_emb, Real.log_rpow <| v.abv.pos ha', mul_assoc, mul_neg]

lemma val_p : Z.Val (k v.resPrime.val) <| κ * Real.log v.resPrime.val := by
  simpa [v.abv_resPrime] using Z.val_glob <| Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero

variable {«Z» x y d e}
lemma Val.nonneg : Z.Val x d → Z d := by
  rintro ⟨c, hc, _, ht⟩
  exact ge_of_tendsto ht <| hc.mono μ i hi mul_nonneg V Z.b_pos i le <|
    neg_nonneg.mpr <| Real.log_nonpos (Z.lab i |>.av.nonneg _) <| Z.lab i |>.av_le_one hi.1

lemma Val.mul : Z.Val x d → Z.Val y e → Z.Val (ν j x j * y j) B d e := by
  rintro ⟨a, ha, hx, ht⟩ ⟨b, hb, hy, ht'⟩
  refine ⟨ν i a i * b i, J, J, J⟩
  filter_upwards [ha, hb] with i ha hb
  use mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2
  rw [eventually_tensor] at hx hy ⊢
  filter_upwards [ha, hb, hx, hy] with i ha hb hx hy
  filter_upwards [hx, hy, Z.lab i |>.eventually_mem_S ha.1, Z.lab i |>.eventually_mem_S hb.1]
    with j hx hy ha hb
  simpa  [ hx,  hy] using Z.lab i |>.red_mul ha hb
  apply ht.add ht' |>.congr'
  filter_upwards [ha, hb] with i ha hb
  rw [map_mul, Real.log_mul (Z.lab i |>.av.pos ha.2).ne' (Z.lab i |>.av.pos hb.2).ne',
    neg_add, mul_add]

lemma Val.pow (hx : Z.Val x d) (n : ℕ) : Z.Val (x · ^ n) <| n * d := by
  induction n with
  | zero => simpa using Z.val_glob one_ne_zero
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul hx
