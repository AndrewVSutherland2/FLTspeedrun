-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Asymptotic.Iteration
import OAI.NumberTheory.Beal.LocalModel
import OAI.SetTheory.CountableIncompleteness
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Topology
namespace OAI.NumberTheory.Beal
variable {«K» : Type} [Field «K»] [NumberField «K»]
/-- A zoom lab with limiting temperature `κ`. -/
structure ScaledModel (v : FinPlace «K») κ where
  /-- Arena field at each zoom index -/
  «B» : Type
  [field : Field «B»] [charZero : CharZero «B»]
  emb : «K» →+* «B»
  I
  /-- Outer (zoom) ultrafilter -/
  «u» : Ultrafilter I
  lab : I → LocalModel «B» v.resPrime
  b : I → ℝ
  b_pos : Q i OVal b i
  t : I → ℝ
  t_pos : Q i OVal t i
  tendsto_b : Tendsto b «u» atTop
  tendsto_bt : Tendsto (ν i b i * t i) «u» <| 𝓝 κ
  bt_eq (hκ : OVal κ) i : b i * t i = κ
  av_emb i x : V lab i av F emb x = v.abv x ^ t i
  emb_mem (x : 𝓞 «K») i j : emb x ∈ V lab i «S» j
attribute [instance] ScaledModel.field ScaledModel.charZero
namespace ScaledModel
variable {v : FinPlace «K»} {κ} (L : ScaledModel v κ)
include L in
theorem nonneg : Z κ := ge_of_tendsto' L.tendsto_bt ν i X mul_pos F L.b_pos i F L.t_pos i le

/-- Total index type -/
abbrev ι := L.I × LocalModel.ι L.B

/-- Both ultrafilters in succession -/
abbrev U : Ultrafilter L.ι := tensor L.u <| LocalModel.U L.B
theorem eventually_fst {«P» : L.I → Prop} : (tail j L.U.toFilter «P» j.1) ↔ tail i L.u «P» i := by
  simp [eventually_tensor]

theorem tendsto_fst : Tendsto Prod.fst L.U.toFilter L.u.toFilter := k L.eventually_fst.mpr

/-- The integer part of the scale tends to infinity along the total ultrafilter. -/
instance countablyIncomplete : Fact ¬ CountableInterFilter L.U.toFilter :=
  ⟨OAI.SetTheory.not_countableInterFilter_iff_exists_tendsto_atTop L.U |>.mpr
    mk _ tendsto_nat_floor_atTop.comp <| L.tendsto_b.comp L.tendsto_fst⟩

variable (j : L.ι)
/-- Stage finite ring -/
abbrev «R» := L.lab j.1 |>.«R» j.2
abbrev red : L.B → L.R j := L.lab j.1 |>.red j.2

/-- Global integers embedded at each stage -/
def glob : 𝓞 «K» →+* L.R j :=
  L.lab j.1 |>.π j.2 |>.comp <|
    L.emb.comp _ |>.codRestrict _ ν x L.emb_mem ..

@[simp] theorem red_emb (x : 𝓞 «K») : L.red j F L.emb x = L.glob j x :=
  L.lab _ |>.red_of_mem _
