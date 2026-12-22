module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch

import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.BlockRestrictions
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Transcendence.Tensor.Flat.Profile
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : FlexPrice S v)

/-- A crude sum bound (on tensors placed on sites in `s`):
there exists `c` such that a sum costs at most the maximum price plus
`c` times log of the number of terms. -/
@[expose] public def Crude (s : Finset S) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout S X},
      L.supp ⊆ s →
      ∀ (T : I → X → K) {b : WithBot ℝ}, (∀ i, p.val L (T i) ≤ b) →
        p.val L (∑ i, T i) ≤ b + ↑(c * Real.log (Fintype.card I))

/-- Soft sum inequality, on a finite set of sites, at a given width. -/
@[expose] public def Fold (s : Finset S) (w : ℝ) : Prop :=
  ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout S X},
    L.supp ⊆ s →
    ∀ T : I → X → K, p.val L (∑ i, T i) ≤ soft w (fun i => p.val L (T i))

public lemma Fold.crude {p : FlexPrice S v} {s : Finset S} {w : ℝ}
    (h : p.Fold s w) (hw : 0 ≤ w) : p.Crude s :=
  ⟨w, hw, fun hL T _ hub => (h hL T).trans (soft_le_add_log_card hw hub)⟩

variable {s : Finset S} {w : ℝ} {X I : Type} [Finite X] [Fintype I]
  {n : ℕ}

open Filter Topology

open scoped Classical in
private lemma le_of_log_types (I : Type) [Fintype I] {x y : WithBot ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, n • x ≤ n • y + ↑(c * Real.log (Fintype.card (I → Fin (n + 1))))) : x ≤ y := by
  cases x with
  | bot => exact bot_le
  | coe x =>
    cases y with
    | bot => simpa using h 1
    | coe y =>
      have lim : Tendsto (fun ε : ℝ => y + c * (ε * Real.log 2)) (𝓝[>] 0) (𝓝 y) := by
        have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa using ((hε.mul_const (Real.log 2)).const_mul c).const_add y
      apply WithBot.coe_le_coe.mpr
      apply ge_of_tendsto lim
      filter_upwards [self_mem_nhdsWithin] with ε hε
      obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and
        (eventually_bits_types I (show 0 < ε from hε))).exists
      specialize h n
      rw [← WithBot.coe_nsmul, ← WithBot.coe_nsmul, ← WithBot.coe_add, WithBot.coe_le_coe,
        nsmul_eq_mul, nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Flat.bits_log] at h
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn)
      refine h.trans ?_
      rw [mul_add, mul_left_comm (n : ℝ) c, ← mul_assoc (n : ℝ), mul_comm (n : ℝ) ε]
      gcongr

private abbrev word (T : I → X → K) (f : Fin n → I) := tpi (fun j => T (f j))

omit [Finite X] in
private lemma pow_expand (T : I → X → K) (n : ℕ) : tpow (∑ i, T i) n = ∑ f, word T f := by
  funext x
  simp [word, Fintype.prod_sum]

omit [Finite X] [Fintype I] in
private lemma word_pull (L : Layout S X) (T : I → X → K)
    {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ u, (L.pow n).Local (L.pow n) u ∧ ∀ x, word T g x = word T f (u x) := by
  obtain ⟨e, he⟩ := perm_of_wordType_eq h
  exact ⟨fun x j => x (e j), fun _ _ _ h j => h _, fun x =>
    (Fintype.prod_equiv e _ _ (fun j => by simp only [he])).symm⟩

private abbrev Fiber (a : I → Fin (n + 1)) := {f // wordType f = a}

-- Total soft budget for words of type a.
private def pot (w : ℝ) (L : Layout S X) (T : I → X → K) (a : I → Fin (n + 1)) :=
  soft w fun f : Fiber a => p.val (L.pow n) (word T f.val)

open scoped Classical in
private lemma soft_expand (w : ℝ) (L : Layout S X) (T : I → X → K) (n : ℕ) :
    n • soft w (fun i => p.val L (T i)) =
      soft w (fun a : I → Fin (n + 1) => pot p w L T a) := by
  simpa only [nsmul_soft, pot, word, Layout.pow, p.val_tpi] using soft_fiberwise w wordType _

private lemma pot_eq (w : ℝ) (L : Layout S X) (T : I → X → K) {a : I → Fin (n + 1)} (f : Fiber a) :
    pot p w L T a = p.val (L.pow n) (word T f.val) +
      ↑(w * Real.log (Fintype.card (Fiber a))) := by
  have : Nonempty (Fiber a) := ⟨f⟩
  rw [pot, ← soft_const]
  refine congrArg _ (funext fun g => ?_)
  obtain ⟨e, he⟩ := perm_of_wordType_eq (g.property.trans f.property.symm)
  simp only [word, Layout.pow, p.val_tpi]
  exact Fintype.sum_equiv e _ _ fun j => by simp only [he]

/-- Sharp sum inequality at width `w` from crude inequality and
shared-label upper bound. -/
public lemma Crude.fold_of_shared {p : FlexPrice S v} (h : p.Crude s) (hs : s.Nonempty) (hw : 0 ≤ w)
    (hsh : ∀ (J : Type) [Fintype J] [Nonempty J],
      p.val (Layout.shared (Subtype.val : s → S) J) (shared s J K) ≤
        ↑(w * Real.log (Fintype.card J))) :
    p.Fold s w := by
  classical
  obtain ⟨c, hc, h⟩ := h
  intro X I _ _ L hL T
  refine le_of_log_types I hc fun n => ?_
  rw [← p.val_tpow, pow_expand, ← Fintype.sum_fiberwise wordType, soft_expand]
  have hLn := (L.supp_pow n).trans hL
  -- By crude inequality it suffices to bound each type. A single
  -- representative plus corresponding shared label can produce its sum.
  refine h hLn _ fun a => le_trans ?_ (le_soft hw _ a)
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · simp
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  refine le_trans ?_ (add_le_add le_rfl (hsh (Fiber a)))
  rw [← p.val_tmul]
  exact p.sum_pull hs hLn fun g => word_pull L T (f.property.trans g.property.symm)

omit [Finite X] [Fintype I] in
private lemma word_block {L : Layout S X} {T : I → X → K}
    (hb : IsBlock s L T) (n : ℕ) : IsBlock s (L.pow n) (word T) := by
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => hb a ha _ _ _ _ (r k) (hx k) (hy k))

/-- Lower bound on direct sums, from the corresponding lower bound on
shared labels. -/
public lemma le_block_of_shared (hs : s.Nonempty) (hw : 0 ≤ w)
    (hsh : ∀ (J : Type) [Fintype J] [Nonempty J],
      ↑(w * Real.log (Fintype.card J)) ≤
        p.val (Layout.shared (Subtype.val : s → S) J) (shared s J K))
    {L : Layout S X} (hL : L.supp ⊆ s) {T : I → X → K} (hb : IsBlock s L T) :
    soft w (fun i => p.val L (T i)) ≤ p.val L (∑ i, T i) := by
  classical
  refine le_of_log_types I hw fun n => ?_
  rw [soft_expand, ← p.val_tpow, pow_expand]
  -- Conversely in the direct-sum case the power can produce any word
  -- plus corresponding shared label, so covers each type budget.
  refine soft_le_add_log_card hw fun a => ?_
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · simp [pot, soft_empty]
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  refine le_trans (add_le_add le_rfl (hsh (Fiber a))) ?_
  rw [← p.val_tmul]
  have hLn := (L.supp_pow n).trans hL
  exact p.extract_pull hs hLn (word_block hb n) Subtype.val Subtype.val_injective
    fun g => word_pull L T (g.property.trans f.property.symm)

end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
