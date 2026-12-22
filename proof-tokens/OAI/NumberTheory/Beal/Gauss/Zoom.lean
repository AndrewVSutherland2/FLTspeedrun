-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Gauss.System
import OAI.NumberTheory.Beal.Mean.Refine

/-!
## Existence of a simultaneous zoom

An abstract refinement lemma applied to all laws (thermal and cold-simulating)
simultaneously, over an iterated-limit filter.
-/

namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Filter Topology
theorem exists_zoom {K A } [Field K] [NumberField K] [Field A]
    {i : K →+* A} (S : System i) : Nonempty <| Zoom S := by
  let F : Filter <| ℕ × ℕ := atTop.curry atTop
  have : F.NeBot := Mean.curry_neBot ..
  let b (x : ℕ × ℕ) := x.1 + 1
  let t (m : ℕ)  := 1 / (m+1 : ℝ)
  have tp m : 0 < t m
  positivity
  have tt : Tendsto t .. := tendsto_one_div_add_atTop_nhds_zero_nat
  let r (o : Option ℝ) x := o.elim (t x.2) fun κ => κ / b x
  obtain ⟨R⟩ := Mean.exists_refinement F fun (p : FinPlace K × Option ℝ) x => S.mean p.1 <| r p.2 x
  let z v := Classical.choice (R.mean (v, none)).nonempty
  refine ⟨R.I,
      R.U,
      _,
      fun _ => Nat.succ_pos _,
      ((tendsto_add_atTop_nat 1).comp <| tendsto_fst.mono_left curry_le_prod).comp R.tendsto,
      _,
      fun _ => tp _,
      (by
        intro s hs
        apply mem_curry_iff.mpr
        apply Eventually.of_forall
        intro n
        have h := tt.const_mul ↑(n+1)
        rw [mul_zero] at h
        exact h hs : Tendsto (fun x => b x * t x.2) ..).comp R.tendsto,
      fun v => R.pr <| z v,
      ?_,
      _,
      _,
      _,
      fun {v κ} f hb hn {g} => R.fatou (p := (v,some κ)) f hb hn g⟩
  intro v f hb hn h
  apply R.calm (z v) _ (fun x => hb _ (Nat.succ_pos _) _ <| tp _) fun x => hn _ (Nat.succ_pos _) _
    <| tp _
  intro s hs
  exact mem_curry_iff.mpr <| Eventually.of_forall fun n => (h _ <| Nat.succ_pos n).comp
    (tendsto_nhdsWithin_iff.mpr ⟨tt, Eventually.of_forall tp⟩) hs
end OAI.NumberTheory.Beal.Gauss
