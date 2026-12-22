-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Profile.RasterDensity
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
local notation "C" => Asymptotic.const (U B)
local notation "ν" => L.μShape I S 1
/-- Completion of the correspondence. -/
structure Completion a f (P : L.Screen I S)  where
  radial : Radial a f
  step ε (hε : 0 < ε) :
    ∃ g R, Cert a g R ∧ cost ν f g ≤ ε ∧ cost ν g f ≤ ε ∧ R.Close P (C ε)

variable [Bose]
namespace Completion
omit [Bose] in
lemma of_cert (hf : Cert a f P) : Completion a f P := by
  use hf.radial, fun ε hε => ⟨_, _, hf, ?_⟩
  simp [Probe.Close, hε.le]

lemma ex (hf : Radial a f) : ∃ P : L.Screen I S, Completion a f P := by
  obtain ⟨δ, hδ, hδt⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hex n : ∃ g, ∃ R : L.Screen I S, Cert a g R ∧ cost ν f g ≤ δ n ∧ cost ν g f ≤ δ n
  obtain  := cert_dense (L := L) (I := I) (S := S) hf <| hδt.1 n
  grind
  choose g R hc hfε hgε using hex

  have hcauchy ε (hε : 0 < ε) : ∃ N, ∀ m ≥ N, ∀ n ≥ N, (R m).defect (R n) ≤ C ε
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| hδt.2.eventually <| ge_mem_nhds <| half_pos hε
  use N
  intro m hm n hn
  rw [(hc m).defect <| hc n, Asymptotic.const_le]
  apply (cost_triangle ν (hc m).radial hf (hc n).radial).trans
  grind
  obtain ⟨P, hp⟩ := Probe.exists_limit ⟨_, tendsto_prec⟩ R hcauchy
  use P, hf
  intro ε hε
  obtain  := ((hδt.2.eventually <| ge_mem_nhds hε).and <| hp ε hε).exists
  grind

lemma defect (hf : Completion a f P) (hg : Completion a g R) : P.defect R = C (cost ν f g) := by
  apply Asymptotic.eq_of_forall_abs_sub_le_const
  intro ε hε
  let d := ε / 4
  have hd : 0 < d
  positivity
  have he : d + d + d + d = ε
  grind
  obtain ⟨f', P', cf, ff, ff', pf, pf'⟩ := hf.step d hd
  obtain ⟨g', R', cg, gg, gg', pg, pg'⟩ := hg.step d hd
  have cc {x y x' y' } (hx : Radial a x) (hy : Radial a y)
      (hx' : Radial a x') (hy' : Radial a y') (h₁ : cost ν x x' ≤ d) (h₂ : cost ν y' y ≤ d) :
      C (cost ν x y) ≤ C d + (C (cost ν x' y') + C d)
  rw [← map_add, ← map_add, Asymptotic.const_le]
  exact (cost_triangle ν hx hx' hy).trans <| add_le_add h₁
    <| (cost_triangle ν hx' hy' hy).trans <| by simp_all
  have hm := cf.defect cg
  have lo := cc hf.radial hg.radial cf.radial cg.radial ff gg'
  have hi := cc cf.radial cg.radial hf.radial hg.radial ff' gg
  have pc (x y z w : L.Screen I S) := (Probe.defect_triangle x y w).trans
    <| add_le_add le_rfl <| Probe.defect_triangle y z w
  have := pc P P' R' R
  have := pc P' P R R'
  grind

lemma uniq (hf : Completion a f P) (hg : Completion a f R) : P = R :=
  by
  apply le_antisymm
  simpa using hf.defect hg
  simpa using hg.defect hf
lemma res (hf : Completion a f P) (h : J ≤ I) : Completion a f <| P.res J := by
  use hf.radial
  intro ε hε
  obtain ⟨g, R, cg, h₁, h₂, h₃, h₄⟩ := hf.step ε hε
  exact ⟨_, _, cg.res h,
    (cost_mono_measure _ hf.radial cg.radial <| μShape_mono h).trans h₁,
    (cost_mono_measure _ cg.radial hf.radial <| μShape_mono h).trans h₂,
    (Probe.defect_res_le _ _ h).trans h₃,
    (Probe.defect_res_le _ _ h).trans h₄⟩

lemma pull (hf : Completion a f P) (hh : a ≤ h) (hc : Score L c k) :
    Completion h (bend h k f) <| P.pull (up h) <| sc L S c := by
  use radial_bend hf.radial hh hc.nonneg
  intro ε hε
  obtain ⟨g, R, cg, h₁, h₂, h₃, h₄⟩ := hf.step ε hε
  exact ⟨_, _, cg.pull hh hc,
    (cost_bend_le _ hf.radial cg.radial hh hc.nonneg).trans h₁,
    (cost_bend_le _ cg.radial hf.radial hh hc.nonneg).trans h₂,
    (Probe.defect_pull_le _ _ _ _).trans h₃,
    (Probe.defect_pull_le _ _ _ _).trans h₄⟩

lemma shift (hf : Completion a f P) t :
    Completion (a + t) (fun r => f r + t) <| P.shift <| up t := by
  use hf.radial.shift _
  intro ε hε
  obtain ⟨g, R, cg, h₁, h₂, h₃⟩ := hf.step ε hε
  refine ⟨_, _, cg.shift t, ?_, ?_, ?_⟩
  simp_all [cost_shift]
  simp_all [cost_shift]
  simp_all [Probe.Close, Probe.defect_shift]
end Completion
end OAI.NumberTheory.Beal.LocalModel.G

namespace OAI.NumberTheory.Beal.LocalModel
open Cone Profile ProbeCalculus G
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
/-- Interpret a physical profile directly by completion, arbitrary off the radial domain. -/
def raster (L : LocalModel B p) I S (a : ℝ) (f : ℝ → ℝ) : L.Screen I S :=
  haveI : Nonempty <| L.Screen I S := ⟨Probe.tap <| up a⟩
  Classical.epsilon <| Completion a f

lemma raster_completion {L : LocalModel B p} {I } {S } {a f} [Bose]
    (hf : Radial a f) : Completion a f <| L.raster I S a f :=
  Classical.epsilon_spec <| Completion.ex hf
end OAI.NumberTheory.Beal.LocalModel
