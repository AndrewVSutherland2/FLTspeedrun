module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Direct
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec

import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Minorant
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

@[expose] public noncomputable section

/-!
# The cost

For a cold price H and nonarchimedean absolute value v,
the raw cost of a tensor is H plus the log max v-norm.
It is a flexible price for v.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

section

open OAI.NumberTheory.Transcendence.Tensor

variable {K S X Y : Type} [Field K] (v : AbsoluteValue K ℝ)

/-- Logarithm of supremal absolute value among entries (finite format). -/
def logSup (T : X → K) : WithBot ℝ := ⨆ x, logBot (v (T x))

variable [Finite X] [Finite Y]

lemma entry_le_logSup (T : X → K) (x : X) : logBot (v (T x)) ≤ logSup v T :=
  Finite.le_ciSup (fun x => logBot (v (T x))) x

omit [Finite X] in
lemma logSup_le {T : X → K} {a : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ a) : logSup v T ≤ a :=
  ciSup_le' h

omit [Finite X] in
lemma logSup_nonpos {T : X → K} (h : ∀ x, v (T x) ≤ 1) : logSup v T ≤ 0 :=
  logSup_le v fun x => (logBot_mono (v.nonneg _) (h x)).trans_eq logBot_one

lemma logSup_eq_bot (T : X → K) : logSup v T = ⊥ ↔ T = 0 := by
  constructor
  · intro h
    funext x
    have := entry_le_logSup v T x
    rwa [h, le_bot_iff, logBot_eq_bot, v.eq_zero] at this
  · rintro rfl
    exact le_bot_iff.mp <| logSup_le v (by simp)

lemma add_logSup_le {a b : WithBot ℝ} {T : X → K}
    (h : ∀ x, a + logBot (v (T x)) ≤ b) : a + logSup v T ≤ b := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [(logSup_eq_bot v T).mpr (Subsingleton.elim ..)]
  obtain ⟨x, hx⟩ := Finite.exists_max (fun x => logBot (v (T x)))
  exact (add_le_add le_rfl (logSup_le v hx)).trans (h x)

lemma logSup_tmul (T : X → K) (U : Y → K) : logSup v (tmul T U) = logSup v T + logSup v U := by
  apply le_antisymm
  · refine logSup_le v fun i => ?_
    rw [tmul_apply, map_mul, logBot_mul]
    exact add_le_add (entry_le_logSup ..) (entry_le_logSup ..)
  · refine add_logSup_le v fun y => ?_
    rw [add_comm]
    refine add_logSup_le v fun x => ?_
    rw [add_comm, ← logBot_mul, ← map_mul]
    exact entry_le_logSup v (tmul T U) (x, y)

lemma logSup_smul (c : K) (T : X → K) : logSup v (c • T) = logBot (v c) + logSup v T := by
  apply le_antisymm
  · refine logSup_le v fun x => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul, logBot_mul]
    exact add_le_add le_rfl (entry_le_logSup ..)
  · refine add_logSup_le v fun x => ?_
    rw [← logBot_mul, ← map_mul]
    exact entry_le_logSup v (c • T) x

variable {v} (hv : IsNonarchimedean v)
include hv

lemma logBot_sum_le {I : Type*} [Fintype I] {t : I → K} {a : WithBot ℝ}
    (h : ∀ i, logBot (v (t i)) ≤ a) : logBot (v (∑ i, t i)) ≤ a := by
  rcases isEmpty_or_nonempty I with he | hn
  · simp
  obtain ⟨i, -, hi⟩ := hv.finset_image_add_of_nonempty t Finset.univ_nonempty
  exact (logBot_mono (v.nonneg _) hi).trans (h i)

lemma logSup_sum_le {I : Type*} [Fintype I] {T : I → X → K} {a : WithBot ℝ}
    (h : ∀ i, logSup v (T i) ≤ a) : logSup v (∑ i, T i) ≤ a := by
  refine logSup_le v fun x => ?_
  rw [Finset.sum_apply]
  exact logBot_sum_le hv fun i => (entry_le_logSup ..).trans (h i)

/-- The raw cost. -/
def cost (H : FlexPrice S (trivAV K)) : FlexPrice S v where
  ultra := hv
  val L T := H.val L T + logSup v T
  val_eq_bot := by simp [H.val_eq_bot, logSup_eq_bot]
  val_tmul L M T U := by rw [H.val_tmul, logSup_tmul, add_add_add_comm]
  val_smul L c T := by
    rw [H.val_smul, logSup_smul]
    by_cases hc : c = 0
    · simp [hc]
    · rw [trivAV_eq_one hc, logBot_one, zero_add, add_left_comm]
  mono_kernel hk hi h := by
    refine add_le_add (H.mono_kernel hk (fun _ => trivAV_le_one _) h) ?_
    refine logSup_le v fun y => ?_
    rw [h]
    refine logBot_sum_le hv fun x => ?_
    rw [map_mul]
    exact (logBot_mono (mul_nonneg (v.nonneg _) (v.nonneg _))
      (mul_le_of_le_one_right (v.nonneg _) (hi _))).trans (entry_le_logSup ..)

end

/-!
# Admissible flexible prices

For given cold price H and nonarchimedean absolute value v, we are
looking for prices dominated by the cost. Before establishing shared
label and direct-sum laws, we work with flexible prices satisfying
the sharp sum inequality. We show these admissible flexible prices
form a compact set and use multiplicative envelope extraction
to construct points in it.

Key result: we can choose such a point p and approximate a given
nonzero tensor T in the following way, for large n:
a cheaper tensor (than T^n, by δ per factor in H-price)
plus error at most exp(n*(p(T)-H(T)+2δ)).
-/

section

open OAI.NumberTheory.Transcendence.Tensor Flat Filter

variable {K : Type} [Field K] (H : ColdPrice K) {v : AbsoluteValue K ℝ}

/-- Below the raw cost associated to H, on every tensor. -/
def BelowCost (p : FlexPrice Plane v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → K),
    p.val L T ≤ H.val L T + logSup v T

/-- Below cost and satisfying the sharp sum inequality at every nonempty finite site set. -/
def Admissible (p : FlexPrice Plane v) : Prop :=
  BelowCost H p ∧ ∀ s : Finset Plane, s.Nonempty → p.Fold s (width s)

/-- Space of admissible flexible prices. -/
abbrev Points (v : AbsoluteValue K ℝ) := {p : FlexPrice Plane v // Admissible H p}

instance : CompactSpace (Points H v) := by
  refine isCompact_iff_compactSpace.mp <| FlexPrice.isCompact_of_bddAbove ?_
    (fun L T => ⟨_, fun p hp => hp.1 L T⟩)
  change IsClosed {p : FlexPrice Plane v | Admissible H p}
  simp only [Admissible, BelowCost, FlexPrice.Fold, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (isClosed_iInter fun s => isClosed_iInter fun hs => ?_)
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..) continuous_const
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..)
      ((continuous_soft (H.width_nonneg s hs)).comp (continuous_pi fun _ =>
        FlexPrice.continuous_val ..))

variable {p : FlexPrice Plane v} {s : Finset Plane} {w : ℝ}
  {X : Type} [Finite X]

/-- Being below cost implies domination by H on locally integral tensors. -/
lemma upper {H : ColdPrice K} (hp : BelowCost H p)
    (L : Layout Plane X) {T : X → K} (h : ∀ x, v (T x) ≤ 1) : p.val L T ≤ H.val L T :=
  (hp L T).trans (add_le_of_nonpos_right (logSup_nonpos v h))

/-- Shared-label pricing formula for H. -/
lemma cold_shared (hs : s.Nonempty) (I : Type) [Fintype I] [Nonempty I] :
    H.val (Layout.shared (Subtype.val : s → Plane) I) (shared s I K) =
      ↑(width s * Real.log (Fintype.card I)) := by
  have := hs.to_subtype
  simp_all [H.val_shared, Nat.card_eq_fintype_card]

/-- Being below cost and some (arbitrarily crude) local sum bound
suffice for admissibility. -/
lemma admissible_of_crude {H : ColdPrice K} (hp : BelowCost H p)
    (hc : ∀ s : Finset Plane, s.Nonempty → p.Crude s) : Admissible H p := by
  refine ⟨hp, fun s hs => (hc s hs).fold_of_shared hs (H.width_nonneg _ hs) (fun I _ _ => ?_)⟩
  rw [← cold_shared H hs I]
  exact upper hp _ (fun _ => by unfold shared; split <;> simp)

private lemma cold_fold (hs : s.Nonempty) (hw : width s ≤ w) : H.Fold s w := by
  have h : H.Fold s (width s) := fun hL T => H.val_sum_le_soft hs hL T
  have hn := H.width_nonneg s hs
  apply (h.crude hn).fold_of_shared hs (hn.trans hw)
  intro I _ _
  rw [cold_shared H hs I]
  exact WithBot.coe_le_coe.mpr <| mul_le_mul_of_nonneg_right hw
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))

/-- Split an inexpensive decomposition into cheap tensor plus small error. -/
lemma split (hv : IsNonarchimedean v) (hs : s.Nonempty)
    {L : Layout Plane X} (hL : L.supp ⊆ s) (hw : width s ≤ w)
    {I : Type} [Fintype I] (U : I → X → K) {a b : ℝ}
    (h : soft w (fun i => H.val L (U i) + logSup v (U i)) ≤ ↑(a + b)) :
    ∃ Z, H.val L Z ≤ ↑a ∧ logSup v ((∑ i, U i) - Z) ≤ ↑b := by
  -- Keep large-norm terms. Their costs cover H plus b, so their sum has H ≤ a.
  -- Discarding everything else is a small error, because of ultrametricity.
  let C : I → X → K := fun i => if ↑b ≤ logSup v (U i) then U i else 0
  refine ⟨∑ i, C i, ?_, ?_⟩
  · rw [WithBot.coe_add] at h
    apply WithBot.le_of_add_le_add_right (WithBot.coe_ne_bot (a := b))
    refine le_trans (add_le_add (cold_fold H hs hw hL C) le_rfl) ?_
    rw [← soft_add_const]
    refine le_trans (soft_mono ((H.width_nonneg _ hs).trans hw) (fun i => ?_)) h
    dsimp only [C]
    split
    · exact add_le_add le_rfl ‹_›
    · simp
  · rw [← Finset.sum_sub_distrib]
    refine logSup_sum_le hv fun i => ?_
    dsimp only [C]
    split
    · rw [sub_self, (logSup_eq_bot ..).mpr rfl]; exact bot_le
    · rw [sub_zero]; exact le_of_not_ge ‹_›

/-- There exists an admissible flexible price witnessing a cheap
plus small decomposition along powers of the target tensor. -/
theorem exists_approx (hv : IsNonarchimedean v) (L : Layout Plane X) {T : X → K} (hT : T ≠ 0) :
    ∃ p : Points H v, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∃ Z, H.val (L.pow n) Z ≤ ↑(n * (H.real L T - δ)) ∧
        logSup v (tpow T n - Z) ≤ ↑(n * (p.val.real L T - H.real L T + 2 * δ)) := by
  -- Pick w large enough that H can recombine on the support.
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := fun _ hx =>
    Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hx)
  obtain ⟨w, hw⟩ := exists_gt (width s)
  have hpos := (H.width_nonneg _ hs).trans_lt hw
  obtain ⟨p, hp, hf, hg⟩ := exists_minorant (cost hv H.toFlexPrice) hpos L T
  have hadm : Admissible H p := by
    refine admissible_of_crude hp fun s' _ => ?_
    have hfold : p.Fold s' w := fun _ U => hf _ U
    exact hfold.crude hpos.le
  refine ⟨⟨p, hadm⟩, fun δ hδ => ?_⟩
  have hb : p.val L T < ↑(p.real L T + δ) := by
    rw [p.val_eq_real L hT, WithBot.coe_lt_coe]
    exact lt_add_of_pos_right _ hδ
  filter_upwards [hg _ hb] with n hn
  obtain ⟨I, _, U, he, hU⟩ := hn
  rw [← he]
  apply split H hv hs ((L.supp_pow n).trans hL) hw.le
  refine hU.le.trans_eq ?_
  rw [← WithBot.coe_nsmul, nsmul_eq_mul]
  congr 1
  grobner

end

/-!
# Product formula inequality for admissible flexible prices

Fix the setting for the product formula inequality: a cold price
with the height property, a finite set of finite places, and a
positive thermal parameter.

Our point space consists of a choice of admissible flexible price
for each selected place. Assertions provided by the height property,
applied to the decompositions coming from `exists_approx`, imply
that each nonzero integral test tensor gives a score (on our point
space), the desired product formula expression, that wins — i.e.
is nonnegative — somewhere.

This would be enough if our points were actual collections of
`Price`s. As it stands we don't have the direct sum **lower**
bound; in subsequent files we upgrade to that.

Some code for the rescaled absolute value adapted from
`OAI.NumberTheory.Transcendence.Arith.Place.Defs`.
-/

open OAI.NumberTheory.Transcendence Tensor Arith Filter Topology

/-- Parameters setting the stage for the product formula inequality at a number field:
a cold price with the height property, a finite set of finite places,
and a positive thermal parameter. -/
structure Setting (K : Type) [Field K] [NumberField K] where
  H : ColdPrice K
  height : H.height
  s : Finset (FinPlace K)
  t : ℝ
  pos : 0 < t

variable {K : Type} [Field K] [NumberField K]

namespace Setting

variable (C : Setting K)

section
variable (v : C.s)

lemma ultra_aux : IsNonarchimedean (fun x => v.val.abv x ^ C.t) := by
  intro x y
  rcases le_max_iff.mp (v.val.isNonarchimedean x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)

/-- The absolute value at a selected place, raised to the thermal parameter. -/
def av : AbsoluteValue K ℝ where
  toFun x := v.val.abv x ^ C.t
  map_mul' x y := by rw [map_mul, Real.mul_rpow (v.val.abv.nonneg _) (v.val.abv.nonneg _)]
  nonneg' x := Real.rpow_nonneg (v.val.abv.nonneg _) _
  eq_zero' x := by simp [Real.rpow_eq_zero_iff_of_nonneg (v.val.abv.nonneg _), C.pos.ne']
  add_le' _ _ := (C.ultra_aux v).add_le (fun _ => Real.rpow_nonneg (v.val.abv.nonneg _) _)

lemma av_apply (x : K) : C.av v x = v.val.abv x ^ C.t := rfl

lemma ultra : IsNonarchimedean (C.av v) := C.ultra_aux v

private lemma av_bound {x : K} {b : ℝ} (h : logBot (C.av v x) ≤ ↑b) :
    v.val.abv x ≤ Real.exp (b / C.t) := by
  rw [← Real.rpow_le_rpow_iff (v.val.abv.nonneg _) (Real.exp_pos _).le C.pos,
    ← Real.exp_mul, div_mul_cancel₀ _ C.pos.ne', ← C.av_apply]
  rwa [← logBot_le_logBot ((C.av v).nonneg _) (Real.exp_pos _).le, logBot_exp]

end

/-- Our compact point space. -/
abbrev Space := (v : C.s) → Points C.H (C.av v)

variable {X Y : Type} [Finite X] [Finite Y]

/-- The gap between a local price and H on a test tensor.
Nonpositive for integral tests; we will use this on wires. -/
def gap (L : Layout Plane X) (T : X → K) (v : C.s) (p : C.Space) :=
  (p v).val.real L T - C.H.real L T

/-- Weighted sum of local price gaps at our finite places. -/
def balance (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  ∑ v : C.s, v.val.place.weight * C.gap L T v p

/-- The balance plus arch contribution (the product formula quantity). -/
def score (L : Layout Plane X) (T : X → K) (p : C.Space) := C.balance L T p + C.t * Price.arch T

@[fun_prop]
lemma continuous_balance (L : Layout Plane X) (T) : Continuous (C.balance L T) := by
  unfold balance gap
  fun_prop

@[fun_prop]
lemma continuous_score (L : Layout Plane X) (T) : Continuous (C.score L T) :=
  (C.continuous_balance ..).add continuous_const

lemma score_tmul (L : Layout Plane X) (M : Layout Plane Y)
    {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    C.score (L.prod M) (tmul T U) = C.score L T + C.score M U := by
  funext p
  have add (v) : C.gap (L.prod M) (tmul T U) v p = C.gap L T v p + C.gap M U v p := by
    unfold gap
    rw [(p v).val.real_tmul L M hT hU, C.H.real_tmul L M hT hU, add_sub_add_comm]
  simp only [Pi.add_apply, score, balance, add, Price.arch_tmul hT hU,
    mul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

/-- Scores for nonzero integral test tensors, an additive monoid. -/
def scores : AddSubmonoid (C.Space → ℝ) where
  carrier := {f | ∃ (X : Type) (_ : Finite X) (L : Layout Plane X) (T : X → K),
    T ≠ 0 ∧ (∀ x, IsIntegral ℤ (T x)) ∧ C.score L T = f}
  add_mem' := by
    rintro _ _ ⟨X, _, L, T, hT, ht, rfl⟩ ⟨Y, _, M, U, hU, hu, rfl⟩
    exact ⟨_, inferInstance, L.prod M, tmul T U, tmul_ne_zero hT hU,
      fun _ => (ht _).mul (hu _), C.score_tmul L M hT hU⟩
  zero_mem' := by
    refine ⟨Unit, inferInstance, .subsingle _ _, 1, one_ne_zero, fun _ => isIntegral_one, ?_⟩
    funext p
    rw [score, Price.arch_unit, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [gap, FlexPrice.real, FlexPrice.real, show (1 : Unit → K) = fun _ => 1 from rfl,
      (p v).val.val_one, C.H.val_one, sub_self, mul_zero]

lemma score_mem (L : Layout Plane X) {T : X → K} (hT : T ≠ 0) (ht : ∀ x, IsIntegral ℤ (T x)) :
    C.score L T ∈ C.scores := ⟨_, inferInstance, L, T, hT, ht, rfl⟩

/-- Each score is nonnegative somewhere. This is the one application of height. -/
theorem win {f : C.Space → ℝ} (hf : f ∈ C.scores) : ∃ p, 0 ≤ f p := by
  obtain ⟨X, _, L, T, hT, ht, rfl⟩ := hf
  choose p hp using fun v => exists_approx C.H (C.ultra v) L hT
  refine ⟨p, ?_⟩
  let g := C.gap L T
  let a (δ : ℝ) (v : C.s) := (g v p + 2 * δ) / C.t
  let b (δ : ℝ) := (∑ v : C.s, v.val.place.weight * a δ v) + Price.arch T
  have eq : C.score L T p = C.t * b 0 := by
    unfold score balance b
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [a, g]
    rw [mul_zero, add_zero, mul_left_comm, mul_div_cancel₀ _ C.pos.ne']
  rw [eq]
  have cb : Continuous b := by unfold b a; fun_prop
  refine mul_nonneg C.pos.le (ge_of_tendsto (cb.continuousWithinAt (s := Set.Ioi 0)) ?_)
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  -- Height applies simultaneously at all selected places.
  apply C.height L hT ht C.s (a δ) hδ
  refine Eventually.frequently (eventually_all.mpr fun v => ?_)
  filter_upwards [hp v δ hδ] with n hn
  obtain ⟨Z, hZ, he⟩ := hn
  refine ⟨Z, hZ, fun x => ?_⟩
  dsimp only [a]
  rw [← mul_div_assoc]
  exact C.av_bound v ((entry_le_logSup ..).trans he)

end Setting

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
