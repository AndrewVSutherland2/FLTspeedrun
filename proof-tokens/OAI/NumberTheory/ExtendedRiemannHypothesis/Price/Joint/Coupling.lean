-- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib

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

Coupling follows the paper at `r:jointplacement` in its general-`t` form (not only
midpoints); cf. also the two-leg proof in `Crossing`. Balance the two branches
at the target to get separate convexity. To add a moving leg to the induction,
first combine separately to get a four-corner bound. Iterate: splitting (at the
same target) halves each off-diagonal coefficient of any such universal bound,
redistributing to the diagonal. Thus the bound with synchronized endpoints follows.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Function Filter Topology
open scoped Classical
variable {S M : Type} {d : S → S → ℝ} {a b x : S} {t : ℝ}
section
/-- Between-ness at fraction `t`. -/
def Between (d : S → S → ℝ) a b x t := d a x = t * d a b ∧ d x b = (1 - t) * d a b

/-- Upper bounds on the branch pulling leg `i` to `b` with shift `c`. -/
def Pull d i a b c (f g : (M → S) → ℝ) :=
  ∀ z t, t ∈ Set.Icc 0 1 → Between d a b (z i) t →
    g z ≤ f z ∧ g z ≤ f (update z i b) + (1 - t) * c

/-- Can split any leg, prescribing the shift and (up to ε) preserving the
price at the target placement. -/
def Splits d (F : ((M → S) → ℝ) → Prop) :=
  ∀ ⦃f⦄, F f → ∀ i a b z c ⦃ε ⦄, 0 < ε →
    ∃ g, F g ∧ f z ≤ g z + ε ∧ (Pull d i a b c f g ∨ Pull d i b a (-c) f g)
end

lemma Between.swap (dsymm : ∀ x y, d x y = d y x) (h : Between d a b x t) :
    Between d b a x <| 1 - t := by simp_all [Between, sub_sub_cancel]

variable {F : ((M → S) → ℝ) → Prop} {f g : (M → S) → ℝ} {i : M} {z : M → S}
variable (splitter : Splits d F) (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)
include splitter dsymm in
lemma single (hf : F f) (ht : t ∈ Set.Icc 0 1) (hz : Between d a b (z i) t) :
    f z ≤ (1 - t) * f (update z i a) + t * f (update z i b) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g, _, h, hp|hp⟩ := splitter hf i a b z (f (update z i a) - f (update z i b)) hε
  linarith  [h, (hp z t ht hz).2]
  linarith  [h, (hp z _ ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩ <| hz.swap dsymm).2]

include dself in
lemma Pull.start {c } (h : Pull d i a b c f g) (hz : z i = a) :
    g z ≤ f z ∧ g z ≤ f (update z i b) + c := by
  simpa   using
    h z 0 (Set.left_mem_Icc.mpr zero_le_one) <| by simp [Between, hz, dself]

include dself in
lemma Pull.stop {c } (h : Pull d i a b c f g) (hz : z i = b) : g z ≤ f z :=
  (h z 1 (Set.right_mem_Icc.mpr zero_le_one) <| by simp [Between, hz, dself]).1

include splitter dself in
lemma couple (hf : F f) i p q z {ε } (hε : 0 < ε) :
    ∃ g, F g ∧ f z ≤ g z + ε ∧
      g p ≤ f p ∧ g q ≤ f q ∧
      g (update q i <| p i) + g (update p i <| q i) ≤
        (f p + f q + f (update q i <| p i) + f (update p i <| q i)) / 2 := by
  have e₁ := update_self i (p i) q
  have e₂ := update_self i (q i) p
  obtain ⟨g,hg,h,hp|hp⟩ := splitter hf i _ _ z
    ((f p - f (update p i <| q i) + f (update q i <| p i) - f q) / 2) hε
  refine ⟨_, hg, h, (hp.start dself rfl).1, hp.stop dself rfl, ?_⟩
  have h₁ := (hp.start dself e₁).2
  simp at h₁
  linarith  [h₁, hp.stop dself e₂]
  refine ⟨_, hg, h, hp.stop dself rfl, (hp.start dself rfl).1, ?_⟩
  have h₂ := (hp.start dself e₂).2
  simp at h₂
  linarith  [h₂, hp.stop dself e₁]

include splitter dself dsymm
/-- Joint convexity along simultaneous motion of any finite set of legs. -/
theorem Splits.joint (s : Finset M) (ht : t ∈ Set.Icc 0 1) {p q z }
    (hz : ∀ i, Between d (p i) (q i) (z i) t) (hstatic : ∀ i ∉ s, p i = z i ∧ q i = z i)
    (hf : F f) : f z ≤ (1 - t) * f p + t * f q := by
  induction s using Finset.induction_on generalizing p q z f with
  | empty =>
    have hp  := funext fun i => (hstatic i <| by simp).1
    have hq  := funext fun i => (hstatic i <| by simp).2
    grind 
  | insert i s _ ih =>
    let u := fun n  => (1 - t) * t * (1 / 2) ^ n
    let avg := fun r (f : (M → S) → ℝ) =>
      (1 - t - r) * f p + (t - r) * f q + r * (f (update q i <| p i) + f (update p i <| q i))
    suffices h : ∀ n, f z ≤ avg .. by
      simpa [avg] using ge_of_tendsto ((by fun_prop : Continuous fun r => avg r
        f).continuousAt.tendsto.comp (by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num) <| by norm_num).const_mul <| (1 - t) * t : Tendsto u atTop <| 𝓝 0)) <|
            Eventually.of_forall h
    have ht' := sub_nonneg.mpr ht.2
    intro n
    induction n generalizing f with
    | zero =>
      have rest a : f (update z i a) ≤ (1 - t) * f (update p i a) + t * f (update q i a)
      apply ih _ _ hf
      intro j
      by_cases h : j = i
      simp [Between, h, dself]
      simpa  [update_of_ne h] using hz j
      grind
      have rp := rest <| p i
      have rq := rest <| q i
      simp at rp rq
      linarith  [single splitter dsymm hf ht <| hz i,
        mul_le_mul_of_nonneg_left rp ht', mul_le_mul_of_nonneg_left rq ht.1]
    | succ n hn =>
      have hu : u n ≤ (1 - t) * t := mul_le_of_le_one_right (mul_nonneg ht' ht.1)
        <| pow_le_one₀ (by norm_num) <| by norm_num
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨g, hg, h, hp, hq, hc⟩ := couple splitter dself hf i p q z hε
      rw [show u _ = u n * (1 / 2) by simp only [u, pow_succ, mul_assoc]]
      unfold avg 
      linarith  [h, hn hg, mul_le_mul_of_nonneg_left hp <| sub_nonneg.mpr <| hu.trans <|
        mul_le_of_le_one_right ht' ht.2, mul_le_mul_of_nonneg_left hq (by
          linarith  [hu, sq_nonneg t] : 0 ≤ t - u n),
        mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg ht' ht.1) <| by positivity : 0 ≤ u n)]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
