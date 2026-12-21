module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Gauss.System
import OAI.NumberTheory.Beal.Mean.Refine
import Mathlib.Order.Filter.Curry

/-!
## Existence of a simultaneous zoom

Choose the cold samples first, then take the thermal product over the same ultrafilter.
-/

namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Filter Topology

public theorem exists_zoom {K A : Type} [Field K] [NumberField K] [Field A]
    {i : K →+* A} (S : System i) : Nonempty (Zoom S) := by
  let F : Filter (ℕ × ℕ) := atTop.curry atTop
  have : F.NeBot := Mean.curry_neBot _ _
  let b (x : ℕ × ℕ) := x.1 + 1
  let t (m : ℕ) : ℝ := 1 / (m+1 : ℝ)
  have tp (m) : 0 < t m := by unfold t; positivity
  have tt : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tt' : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨tt, Eventually.of_forall tp⟩
  have tb : Tendsto b F atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_fst.mono_left curry_le_prod)
  have prod : Tendsto (fun x => b x * t x.2) F (𝓝 0) := by
    intro s hs
    apply mem_curry_iff.mpr
    refine Eventually.of_forall fun n => ?_
    have h := tt.const_mul (↑(n+1) : ℝ)
    rw [mul_zero] at h
    exact h hs
  obtain ⟨I,U,r,tr,z,calm⟩ := Mean.cold F (fun v x => S.mean v (t x.2))
    (fun x => tp x.2) (tt.comp (tendsto_snd.mono_left curry_le_prod))
  choose M hM using fun v (κ : ℝ) => Mean.product U (fun j => S.mean v (κ / b (r j)))
  refine ⟨{
    I, U
    b := b ∘ r
    b_pos := fun _ => Nat.succ_pos _
    tendsto_b := tb.comp tr
    t := fun j => t (r j).2
    t_pos := fun _ => tp _
    tendsto_t := prod.comp tr
    cold := z
    calm_cold := ?_
    mean := M
    fatou := fun {v κ} f hb {g} => hM v κ f hb g
  }⟩
  intro v f hb hn h
  refine calm v (fun x => f (b x) (t x.2))
    (fun x => hb _ (Nat.succ_pos _) _ (tp _))
    (fun x => hn _ (Nat.succ_pos _) _ (tp _)) ?_
  intro s hs
  exact mem_curry_iff.mpr (Eventually.of_forall fun n => ((h _ (Nat.succ_pos n)).comp tt') hs)

end OAI.NumberTheory.Beal.Gauss
