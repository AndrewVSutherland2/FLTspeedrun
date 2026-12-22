-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ScaledModel
import OAI.NumberTheory.Beal.LocalModel.Construction

/-! Constructor for zoom laboratories. -/

noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped Classical
namespace OAI.NumberTheory.Beal.ScaledModel
open Cone
variable {K : Type} [Field K] [NumberField K]
variable (v : FinPlace K) (κ : ℝ)
variable {B : Type} [Field B] [CharZero B]
variable (emb : K →+* B)
open RingOfIntegers
def makeBase  := Finset.univ.image fun i => emb <| basis K i

variable (hq : Nonempty (AlgebraicClosure ℚ →+* B))
theorem make_mem P hp (x : 𝓞 K) j :
    emb x ∈ (LocalModel.make v.resPrime P hp hq <| makeBase emb).S j := by
  let e := emb.comp <| algebraMap (𝓞 K) K
  change e x ∈ _
  rw [← (basis K).sum_repr x, map_sum]
  apply Subring.sum_mem
  intro i hi
  rw [map_zsmul]
  apply Subring.zsmul_mem
  apply LocalModel.mem_make
  exact Finset.mem_image.mpr ⟨_, hi, rfl⟩
  exact LocalModel.mem_O_of_isIntegral _
    <| IsIntegral.map e.toIntAlgHom <| RingOfIntegers.isIntegral _

/-- Zoom lab from any family of prices, given the heated absolute value
identity and an algebraic closure of the rationals in the arena field. -/
def ofPrices {I } (u : Ultrafilter I) (P : I → PriceAt B) (b t : I → ℝ)
    (b_pos : ∀ i, 0 < b i) (t_pos : ∀ i, 0 < t i) (tendsto_b : Tendsto b u atTop)
    (tendsto_bt : Tendsto (fun i => b i * t i) u <| 𝓝 κ) (bt_eq : 0 < κ → ∀ i, b i * t i = κ)
    (av_emb : ∀ i x, (P i).av (emb x) = v.abv x ^ t i) : ScaledModel v κ where
  B 
  emb 
  I 
  u 
  lab i := LocalModel.make _ _ (by
    rw [← map_natCast emb, av_emb]
    exact Real.rpow_lt_one (v.abv.nonneg _) v.abv_resPrime_lt_one <| t_pos i)
    hq _
  b 
  t 
  b_pos 
  t_pos 
  tendsto_b 
  tendsto_bt 
  bt_eq 
  av_emb 
  emb_mem x i j := make_mem ..
end OAI.NumberTheory.Beal.ScaledModel
