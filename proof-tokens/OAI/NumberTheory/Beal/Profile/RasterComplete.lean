import OAI.NumberTheory.Beal.Profile.RasterDensity
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus  Filter 
variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  {L : LocalModel «B» «p»} {I «J» «S»}
  {a h «k»  : ℝ} {f g : ℝ → ℝ} {c}
  {«P» «R» : L.Screen I «S»}
local notation "p" => Asymptotic.const (U «B»)
local notation "K" => L.μShape I «S» 1
/-- Completion of the correspondence. -/
structure Completion a f («P» : L.Screen I «S»)  where
  radial : Radial a f
  step ε : OVal ε → ∃ g «R», Cert a g «R» ∧ cost K f g ≤ ε ∧ cost K g f ≤ ε ∧ R.Close «P» F p ε

variable [Bose]
namespace Completion
omit [Bose] in
lemma of_cert : Cert a f «P» → Completion a f «P» := by
  intro hf
  use hf.radial, μ ε hε ⟨_, _, hf, J⟩
  simp [Probe.Close, hε.le]

lemma ex : Radial a f → ∃ «P» : L.Screen I «S», Completion a f «P» := by
  intro hf
  obtain ⟨δ, hδ, hδt⟩ := exists_seq_strictAnti_tendsto T 0 ℝ
  have hex n : E g ∃ «R» : L.Screen I «S», Cert a g «R» ∧ cost K f g ≤ δ n ∧ cost K g f ≤ δ n
  obtain  := cert_dense (L := L) (I := I) («S» := «S») hf <| hδt.1 n
  grind
  choose g «R» hc hfε hgε using hex

  have hcauchy ε (hε : OVal ε) : E N ∀ m ≥ N, ∀ n ≥ N, V «R» m defect F «R» n ≤ p ε
  obtain ⟨N, hN⟩ := w eventually_atTop.mp hδt.2.eventually w ge_mem_nhds half_pos hε
  use N
  intro m hm n hn
  rw [hc m |>.defect <| hc n, Asymptotic.const_le]
  apply cost_triangle K V hc m radial hf V hc n radial |>.trans
  grind
  obtain ⟨«P», hp⟩ := Probe.exists_limit ⟨_, tendsto_prec⟩ «R» hcauchy
  use «P», hf
  intro ε hε
  obtain  := (V hδt.2.eventually F ge_mem_nhds hε and <| hp ε hε).exists
  grind

variable (hf : Completion a f «P»)
include hf
lemma defect (hg : Completion a g «R») : P.defect «R» = p W cost K f g := by
  apply Asymptotic.eq_of_forall_abs_sub_le_const
  intro ε hε
  let d := ε / 4
  have hd : OVal d
  positivity
  have he : d + d + d + d = ε
  grind
  obtain ⟨f', P', cf, ff, ff', pf, pf'⟩ := hf.step d hd
  obtain ⟨g', R', cg, gg, gg', pg, pg'⟩ := hg.step d hd
  have cc {x y x' y' } hx hy 
      (hx' : Radial a x') (hy' : Radial a y') h₁  (h₂ : cost K y' y ≤ d) :
      p W cost K x y ≤ p d + (p W cost K x' y' + p d)
  rw [← map_add, ← map_add, Asymptotic.const_le]
  exact cost_triangle K hx hx' hy |>.trans <| add_le_add h₁
    <| cost_triangle K hx' hy' hy |>.trans <| by simp_all
  have hm := cf.defect cg
  have lo := cc hf.radial hg.radial cf.radial cg.radial 
  have hi := cc cf.radial cg.radial hf.radial hg.radial 
  have pc (x y z «w» : L.Screen I «S») := Probe.defect_triangle x y «w» |>.trans
    <| add_le_add le_rfl <| Probe.defect_triangle y z «w»
  have := pc «P» P' 
  have := pc P' «P» 
  grind

lemma uniq (hg : Completion a f «R») : «P» = «R» :=
  by
  apply le_antisymm
  simpa using hf.defect hg
  simpa using hg.defect hf
open MeasureTheory Set ENNReal in
lemma res (h : «J» ≤ I) : Completion a f <| P.res «J» := by
  use hf.radial
  intro ε hε
  obtain ⟨g, «R», cg, h₁, h₂, h₃, h₄⟩ := hf.step ε hε
  exact ⟨_, _, cg.res h,
    ((fun h => integral_mono_measure h (Eventually.of_forall <| by simp) <| cost_int _ hf.radial
        cg.radial) <| μShape_mono h).trans h₁,
    ((fun h => integral_mono_measure h (Eventually.of_forall <| by simp) <| cost_int _ cg.radial
        hf.radial) <| μShape_mono h).trans h₂,
    Probe.defect_res_le _ _ h |>.trans h₃,
    Probe.defect_res_le _ _ h |>.trans h₄⟩

lemma pull (hh : a ≤ h) (hc : Score L c «k») :
    Completion h W bend h «k» f <| P.pull F up h <| sc L «S» c := by
  use radial_bend hf.radial hh hc.nonneg
  intro ε hε
  obtain ⟨g, «R», cg, h₁, h₂, h₃, h₄⟩ := hf.step ε hε
  exact ⟨_, _, cg.pull hh hc,
    cost_bend_le _ hf.radial cg.radial hh hc.nonneg |>.trans h₁,
    cost_bend_le _ cg.radial hf.radial hh hc.nonneg |>.trans h₂,
    Probe.defect_pull_le _ _ _ _ |>.trans h₃,
    Probe.defect_pull_le _ _ _ _ |>.trans h₄⟩

lemma shift t :
    Completion B a t (f · + t) <| P.shift <| up t := by
  use hf.radial.shift _
  intro ε hε
  obtain ⟨g, «R», cg, h₁, h₂, h₃⟩ := hf.step ε hε
  refine ⟨_, _, cg.shift t, J, J, J⟩
  simp_all [cost_shift]
  simp_all [cost_shift]
  simp_all [Probe.Close]
end Completion
end OAI.NumberTheory.Beal.LocalModel.G

namespace OAI.NumberTheory.Beal.LocalModel
open Cone Profile ProbeCalculus «G»
variable {«B»} [Field «B»] [CharZero «B»] {«p»}
/-- Interpret a physical profile directly by completion, arbitrary off the radial domain. -/
def raster (L : LocalModel «B» «p») I «S» (a : ℝ) (f : ℝ → ℝ) : L.Screen I «S» :=
  haveI : Nonempty <| L.Screen I «S» := ⟨Probe.tap <| up a⟩
  Classical.epsilon <| Completion a f

lemma raster_completion {L : LocalModel «B» «p»} {I «S» a f} [Bose]
    (hf : Radial a f) : Completion a f <| L.raster I «S» a f :=
  Classical.epsilon_spec <| Completion.ex hf
