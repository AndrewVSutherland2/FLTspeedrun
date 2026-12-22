module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Insert

/-!
# Coupling motions

An abstract bootstrapping lemma used to prove simultaneous convexity of price.
For a family of cost landscapes (functions of the placements of the moving legs),
we postulate the *splitting property* (`Splits`). In one leg, with endpoints
`a` and `b`, we can pass to a new landscape `g`; it is bounded above in two ways:
by the old landscape, and by “pulling” the leg to an endpoint and paying a
fraction of a shift `c` (if endpoint `b`) or `-c` (if endpoint `a`). Either
endpoint alone suffices; the shift can be prescribed, the endpoint need not be.
Importantly, `g` is as favorable as the old landscape (up to arbitrarily small
loss) at a prescribed target point.

To add a leg to the induction, hold the diagonal prices below ceilings P and Q.
Write A and B for the two mixed corners. Choose the shift so pulling to the
second endpoint gives the desired estimate to within ε. Pulling the other way
lowers the price at B by at least ε without raising the price at A. After
finitely many such steps the sum at A and B is at most P + Q, at which point
either branch gives the estimate.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open Function
open scoped Classical

variable {S M : Type} {d : S → S → ℝ} {a b x : S} {t : ℝ}

@[expose] public section

/-- Between-ness at fraction `t`. -/
def Between (d : S → S → ℝ) (a b x : S) (t : ℝ) := d a x = t * d a b ∧ d x b = (1 - t) * d a b

/-- Upper bounds on the branch pulling leg `i` to `b` with shift `c`. -/
def Pull (d : S → S → ℝ) (i : M) (a b : S) (c : ℝ) (f g : (M → S) → ℝ) :=
  ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 → Between d a b (z i) t →
    g z ≤ f z ∧ g z ≤ f (update z i b) + (1 - t) * c

/-- Can split any leg, prescribing the shift and (up to ε) preserving the
price at the target placement. -/
def Splits (d : S → S → ℝ) (F : ((M → S) → ℝ) → Prop) :=
  ∀ ⦃f⦄, F f → ∀ (i : M) (a b : S) (z : M → S) (c : ℝ) ⦃ε : ℝ⦄, 0 < ε →
    ∃ g, F g ∧ f z ≤ g z + ε ∧ (Pull d i a b c f g ∨ Pull d i b a (-c) f g)

end

lemma Between.swap (dsymm : ∀ x y, d x y = d y x) (h : Between d a b x t) :
    Between d b a x (1 - t) := by simp_all [Between, sub_sub_cancel]

variable {F : ((M → S) → ℝ) → Prop} {f g : (M → S) → ℝ} {i : M} {z : M → S}
variable (splitter : Splits d F) (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)

include dself in
lemma Pull.start {c : ℝ} (h : Pull d i a b c f g) (hz : z i = a) :
    g z ≤ f z ∧ g z ≤ f (update z i b) + c := by
  simpa only [sub_zero, one_mul] using
    h z 0 (Set.left_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])

include dself in
lemma Pull.stop {c : ℝ} (h : Pull d i a b c f g) (hz : z i = b) : g z ≤ f z :=
  (h z 1 (Set.right_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])).1

include splitter dself dsymm

/-- Joint convexity along simultaneous motion of any finite set of legs. -/
public theorem Splits.joint (s : Finset M) (ht : t ∈ Set.Icc (0 : ℝ) 1) {p q z : M → S}
    (hz : ∀ i, Between d (p i) (q i) (z i) t) (hstatic : ∀ i ∉ s, p i = z i ∧ q i = z i)
    (hf : F f) : f z ≤ (1 - t) * f p + t * f q := by
  induction s using Finset.induction_on generalizing p q z f with
  | empty =>
    have hp : p = z := funext fun i => (hstatic i (by simp)).1
    have hq : q = z := funext fun i => (hstatic i (by simp)).2
    rw [hp, hq, ← add_mul, sub_add_cancel, one_mul]
  | @insert i s _ ih =>
    let A := update q i (p i)
    let B := update p i (q i)
    have ht' := sub_nonneg.mpr ht.2
    generalize hP : f p = P, hQ : f q = Q
    replace hP := hP.le
    replace hQ := hQ.le
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ((f A + f B - (P + Q)) / ε)
    have hAB : f A + f B ≤ P + Q + n * ε :=
      sub_le_iff_le_add'.mp ((div_lt_iff₀ hε).mp hn).le
    clear hn
    -- Each unsuccessful split uses up at least one ε-unit of excess.
    induction n using Nat.strong_induction_on generalizing f with
    | h n hn =>
      have rest (a : S) : f (update z i a) ≤ (1 - t) * f (update p i a) + t * f (update q i a) := by
        refine ih ?_ ?_ hf
        · intro j
          by_cases h : j = i
          · simp [Between, h, dself]
          · simpa only [update_of_ne h] using hz j
        · intro j hj
          by_cases h : j = i
          · simp [h]
          · simp only [update_of_ne h]
            exact hstatic j (by simp [h,hj])
      -- The preservation loss δ is arbitrary, independent of the descent step ε.
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨g, hg, h, hp|hp⟩ := splitter hf i (p i) (q i) z (P - f B + ε) hδ
      · -- The shift cancels the price at B.
        apply h.trans
        refine add_le_add ((hp z t ht (hz i)).2.trans ?_) le_rfl
        have rq := rest (q i)
        rw [update_eq_self] at rq
        apply (add_le_add rq le_rfl).trans
        -- (1-t) f(B) + (1-t) c = (1-t)(P + ε).
        change (1 - t) * f B + t * f q + _ ≤ _
        rw [add_right_comm, ← mul_add, ← add_assoc (f B), add_comm (f B), sub_add_cancel,
          mul_add, add_right_comm]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hQ ht.1))
          (mul_le_of_le_one_left hε.le (sub_le_self 1 ht.1))
      · apply h.trans
        refine add_le_add ?_ le_rfl
        cases n with
        | zero =>
          -- Here the sum at the mixed corners is already small enough.
          have ht'' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht', sub_le_self _ ht.1⟩
          apply (hp z _ ht'' ((hz i).swap dsymm)).2.trans
          have rp := rest (p i)
          rw [update_eq_self] at rp
          rw [Nat.cast_zero, zero_mul, add_zero] at hAB
          apply (add_le_add rp le_rfl).trans
          rw [sub_sub_cancel, add_assoc, ← mul_add, ← sub_eq_add_neg]
          refine le_add_of_le_of_nonneg (add_le_add (mul_le_mul_of_nonneg_left hP ht')
            (mul_le_mul_of_nonneg_left ?_ ht.1)) hε.le
          -- f(A) + f(B) ≤ P + Q gives f(A) - c ≤ Q - ε.
          change f A - (P - f B + ε) ≤ Q
          rw [sub_le_iff_le_add, ← add_assoc, ← add_sub_assoc, add_comm Q P]
          exact le_add_of_le_of_nonneg (le_sub_iff_add_le.mpr hAB) hε.le
        | succ n =>
          -- B falls by at least ε and the other three corner prices do not rise.
          refine hn n (Nat.lt_succ_self _) hg ((hp.stop dself rfl).trans hP)
            ((hp.start dself rfl).1.trans hQ) ?_
          have hB := (hp.start dself (update_self i (q i) p)).2
          rw [update_idem, update_eq_self] at hB
          replace hB := hB.trans (add_le_add hP le_rfl)
          rw [← sub_eq_add_neg, ← sub_sub, sub_sub_cancel] at hB
          apply (add_le_add (hp.stop dself (update_self i (p i) q)) hB).trans
          rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hAB
          rw [← add_sub_assoc]
          exact sub_le_iff_le_add.mpr hAB

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
