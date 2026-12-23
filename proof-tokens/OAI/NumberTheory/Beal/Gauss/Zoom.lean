-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Gauss.System
import OAI.NumberTheory.Beal.Mean.Refine

/-!
## Existence of a simultaneous zoom

An abstract refinement lemma applied to all laws (thermal and cold-simulating)
simultaneously, over an iterated-limit filter.
-/

namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Filter 
theorem exists_zoom {«K» A } [Field «K»] [NumberField «K»] [Field A]
    {i : «K» →+* A} («S» : System i) : Nonempty <| Zoom «S» := by
  let «F» : Filter <| ℕ × ℕ := atTop.curry atTop
  have : F.NeBot := Mean.curry_neBot ..
  let b (x : ℕ × ℕ) := u x.1
  let t (m : ℕ)  := 1 / T u m ℝ
  have tp m : OVal t m
  positivity
  have tt : Tendsto t .. := tendsto_one_div_add_atTop_nhds_zero_nat
  let r (o : Option ℝ) x := o.elim F t x.2 (· / b x)
  obtain ⟨«R»⟩:= Mean.exists_refinement «F» fun («p»: FinPlace «K» × Option ℝ) x => S.mean «p».1
      <| r «p».2 x
  let z v := Classical.choice V R.mean (v, none) nonempty
  refine ⟨R.I,
      R.U,
      _,
      k Nat.succ_pos _,
      V V tendsto_add_atTop_nat 1 comp F tendsto_fst.mono_left curry_le_prod comp R.tendsto,
      _,
      k tp _,
      (by
        intro s hs
        apply mem_curry_iff.mpr
        apply Eventually.of_forall
        intro n
        have := tt.const_mul ↑ u n
        rw [mul_zero] at this
        exact this hs : Tendsto (ν x b x * t x.2) ..).comp R.tendsto,
      (R.pr <| z ·),
      J,
      _,
      _,
      _,
      fun {v κ} f hb hn {g} => R.fatou («p» := (v, κ)) f hb hn g⟩
  intro v f hb hn this
  apply R.calm F z v _ (ν x hb _ F Nat.succ_pos _ _ <| tp _) ν x hn _ F Nat.succ_pos _ _
    <| tp _
  intro s hs
  exact mem_curry_iff.mpr <| Eventually.of_forall ν n X this _ F Nat.succ_pos n comp
    (tendsto_nhdsWithin_iff.mpr mk tt Eventually.of_forall tp) hs
