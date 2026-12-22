module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Local
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic

import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-!
# Local expansions and bounds on the span of tensors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice Arith NumberField
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [NumberField K] [Places K] [Fintype X] [Fintype Y]

/-- Payout eligibility (on a tensor and an integer weight). -/
abbrev WeightTest (K S : Type) [Field K] := Obj K S → ℤ → Prop

/-- Local decompositions with mass at most `a` and at most `2^b` terms. -/
def LocalExpansion (L : Layout S X) (v : X → K) (a b : ℝ) (W : WeightTest K S) : Prop :=
  IntegralEntries v ∧ ∃ u : LocalIndex K → ℝ, tax u ≤ a ∧
  ∀ t, ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ (2:ℝ) ^ b ∧
    ∃ (w : I → X → K) (j : I → ℤ),
      (∀ x, v x = ∑ i, w i x) ∧
      ∀ i, LocalBound t (w i) (u t + j i) ∧
        ((Raw.of L (w i)).obj ≠ 0 → W (Raw.of L (w i)).obj (j i))

/-- The tensor is spanned by at most `2^b` tensors with local expansions.
The allowed mass increases by the logarithm of the dimension. -/
def SpanBound (L : Layout S X) (v : X → K) (a b : ℝ) (W : WeightTest K S) : Prop :=
  ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ (2:ℝ) ^ b ∧
    ∃ (c : I → K) (y : I → X → K),
      (∀ x, v x = ∑ i, c i * y i x) ∧
      ∀ i, LocalExpansion L (y i) (a + bits X) b W

/-- The span bound holds for every representative. -/
def HasSpanBound (r : Obj K S) (a b : ℝ) (W : WeightTest K S) : Prop :=
  ∀ ⦃X⦄ [Fintype X] (L : Layout S X) (v : X → K),
    (Raw.of L v).obj = r → SpanBound L v a b W

variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {a b a' b' : ℝ} {W W' W'' : WeightTest K S}

namespace LocalExpansion

/-- Choose the local decompositions simultaneously. The index type and the
number of summands are allowed to depend on the place. -/
private lemma use_family {P : Prop} (h : LocalExpansion L v a b W)
    (k : IntegralEntries v → ∀ u : LocalIndex K → ℝ, tax u ≤ a →
      ∀ (I : LocalIndex K → Type) [∀ t, Fintype (I t)],
      (∀ t, Fintype.card (I t) ≤ (2:ℝ)^b) →
      ∀ (w : ∀ t, I t → X → K) (j : ∀ t, I t → ℤ),
      (∀ t x, v x = ∑ i, w t i x) →
      (∀ t i, LocalBound t (w t i) (u t + j t i) ∧
        ((Raw.of L (w t i)).obj ≠ 0 → W (Raw.of L (w t i)).obj (j t i))) → P) : P := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose I tI hi w j e g using h
  exact k hv u hu I hi w j e g

theorem mono (h : LocalExpansion L v a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : LocalExpansion L v a' b' W' := by
  refine h.use_family ?_
  intro hv u hu I tI hi w j e g
  refine ⟨hv, u, hu.trans ea, fun t => ?_⟩
  exact ⟨I t, tI t, (hi t).trans (two_mono eb), w t, j t, e t, fun i =>
    ⟨(g t i).1, fun h => ew _ _ ((g t i).2 h)⟩⟩

theorem trivial (hv : IntegralEntries v) (h : ∀ t, LocalBound t v a)
    (hw : W (Raw.of L v).obj 0) : LocalExpansion L v a 0 W := by
  exact ⟨hv, (fun _ => a), (tax_const a).le, fun t =>
    ⟨Unit, inferInstance, by simp, fun _ => v, fun _ => 0, by simp,
      fun _ => ⟨by simpa using h t, fun _ => hw⟩⟩⟩

theorem prod (hv : LocalExpansion L v a b W) (hz : LocalExpansion M z a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    LocalExpansion (L.prod M) (tmul v z) (a+a') (b+b') W'' := by
  refine hv.use_family ?_
  intro hv u hu I tI hi w i e g
  refine hz.use_family ?_
  intro hz u' hu' J tJ hj w' j e' g'
  refine ⟨hv.prod hz, _, (tax_add u u').le.trans (add_le_add hu hu'), fun t => ?_⟩
  refine ⟨I t × J t, inferInstance, ?_,
    (fun p => tmul (w t p.1) (w' t p.2)), (fun p => i t p.1 + j t p.2), fun x => ?_,
    fun p => ⟨?_, ?_⟩⟩
  · rw [Fintype.card_prod, Nat.cast_mul, two_add]
    exact mul_le_mul (hi t) (hj t) (by positivity) (by positivity)
  · rw [tmul_apply, e t, e' t, Finset.sum_mul, Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  · dsimp only
    simpa [Int.cast_add, add_add_add_comm] using (g t _).1.prod (g' t _).1
  · intro hn
    change (Raw.of L (w t p.1)).obj * (Raw.of M (w' t p.2)).obj ≠ 0 at hn
    exact hw _ _ _ _ ((g t _).2 (left_ne_zero_of_mul hn))
      ((g' t _).2 (right_ne_zero_of_mul hn)) hn

theorem comap (h : LocalExpansion L v a b W) (e : Y ≃ X) (he : M.Local L e) :
    LocalExpansion M (v ∘ e) a b W := by
  refine h.use_family ?_
  intro hv u hu I tI hi w i f g
  refine ⟨fun y => hv _, u, hu, fun t => ?_⟩
  refine ⟨I t, tI t, hi t, (fun k => w t k ∘ e), i t, fun y => f t _,
    fun k => ⟨(g t k).1.comap e, ?_⟩⟩
  have eq : (Raw.of M (w t k ∘ e)).obj = (Raw.of L (w t k)).obj :=
    Raw.obj_eq.mpr (.inl ⟨e, he, fun _ => rfl⟩)
  simpa only [eq] using (g t k).2

end LocalExpansion

namespace SpanBound

/-- Work with the bounded linear combination witnessing the span bound. -/
private lemma use_sum {P : Prop} (h : SpanBound L v a b W)
    (k : ∀ (I : Type) [Fintype I], Fintype.card I ≤ (2:ℝ)^b →
      ∀ (c : I → K) (y : I → X → K), (∀ x, v x = ∑ i, c i * y i x) →
        (∀ i, LocalExpansion L (y i) (a + bits X) b W) → P) : P := by
  obtain ⟨I, tI, hi, c, y, e, g⟩ := h
  exact k I hi c y e g

theorem zero : SpanBound L (0 : X → K) a b W :=
  ⟨Empty, inferInstance, by simp; positivity, Empty.elim, Empty.elim,
    by simp, fun i => i.elim⟩

theorem mono (h : SpanBound L v a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : SpanBound L v a' b' W' := by
  refine h.use_sum ?_
  intro I tI hi c y e g
  exact ⟨I, tI, hi.trans (two_mono eb), c, y, e, fun i => (g i).mono (by gcongr) eb ew⟩

theorem prod [Nonempty X] [Nonempty Y] (hv : SpanBound L v a b W) (hz : SpanBound M z a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    SpanBound (L.prod M) (tmul v z) (a+a') (b+b') W'' := by
  refine hv.use_sum ?_
  intro I tI hi c w e g
  refine hz.use_sum ?_
  intro J tJ hj c' w' e' g'
  refine ⟨I × J, inferInstance, ?_, (fun p => c p.1 * c' p.2),
    (fun p => tmul (w p.1) (w' p.2)), fun x => ?_, fun p => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, two_add]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  · rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
    simp [tmul_apply, Finset.mul_sum, mul_mul_mul_comm]
  · simpa [bits_prod, add_add_add_comm] using (g _).prod (g' _) hw

theorem comap (h : SpanBound L v a b W) (e : Y ≃ X) (he : M.Local L e) :
    SpanBound M (v ∘ e) a b W := by
  refine h.use_sum ?_
  intro I tI hi c y f g
  refine ⟨I, tI, hi, c, (fun i => y i ∘ e), fun _ => f _, fun i => ?_⟩
  rw [bits_congr e]
  exact (g i).comap e he

theorem liquid (h : SpanBound L v a b W) : HasSpanBound (Raw.of L v).obj a b W := by
  intro Y _ M z eq
  rcases Raw.obj_eq.mp eq with ⟨e, he, hz⟩|⟨hz, _⟩
  · exact (show z = v ∘ e from funext hz).symm ▸ h.comap e he
  · exact (show z = 0 from hz).symm ▸ zero

end SpanBound

namespace HasSpanBound

variable {x y : Obj K S}

theorem mono (h : HasSpanBound x a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : HasSpanBound x a' b' W' :=
  fun ⦃_⦄ _ L v e => (h L v e).mono ea eb ew

theorem zero : HasSpanBound (0 : Obj K S) a b W := by
  exact fun X _ L v e => (show v = 0 from Raw.obj_zero.mp e).symm ▸ SpanBound.zero

theorem one (hw : W 1 0) : HasSpanBound (1 : Obj K S) 0 0 W := by
  apply SpanBound.liquid (L:=(Raw.one K S).lay) (v:=(Raw.one K S).val)
  refine ⟨Unit, inferInstance, by simp, (fun _ => 1), (fun _ => (Raw.one K S).val),
    by simp, fun _ => ?_⟩
  rw [bits_subsingleton, add_zero]
  exact LocalExpansion.trivial (fun _ => isIntegral_one) (fun _ => LocalBound.unit _) hw

theorem mul (hx : HasSpanBound x a b W) (hy : HasSpanBound y a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    HasSpanBound (x*y) (a+a') (b+b') W'' := by
  by_cases e : x*y = 0
  · rw [e]; exact zero
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  have : Nonempty r.X := ⟨(Raw.exists_ne (left_ne_zero_of_mul e)).choose⟩
  have : Nonempty s.X := ⟨(Raw.exists_ne (right_ne_zero_of_mul e)).choose⟩
  exact ((hx r.lay r.val rfl).prod (hy s.lay s.val rfl) hw).liquid

end HasSpanBound

section LocalFinite

open Filter

variable {I : Type*} {V : I → WeightTest K S} {l : Filter I}

/-- Payout eligibility is only needed for finitely many payouts. -/
theorem LocalExpansion.finite_mono (h : LocalExpansion L v a b W)
    (ew : ∀ r j, r ≠ 0 → W r j → ∀ᶠ i in l, V i r j) : ∀ᶠ i in l, LocalExpansion L v a b (V i) := by
  refine h.use_family ?_
  intro hv u hu J tJ hi w j e g
  have eg : ∀ᶠ i in l, ∀ t k, (Raw.of L (w t k)).obj ≠ 0 → V i (Raw.of L (w t k)).obj (j t k) := by
    simpa only [eventually_all] using fun t k hx => ew _ _ hx ((g t k).2 hx)
  filter_upwards [eg] with i gi
  exact ⟨hv, u, hu, fun t => ⟨J t, tJ t, hi t, w t, j t, e t, fun k => ⟨(g t k).1, gi t k⟩⟩⟩

theorem HasSpanBound.finite_mono {x : Obj K S} (h : HasSpanBound x a b W)
    (ew : ∀ r j, r ≠ 0 → W r j → ∀ᶠ i in l, V i r j) : ∀ᶠ i in l, HasSpanBound x a b (V i) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  refine SpanBound.use_sum (h r.lay r.val rfl) ?_
  intro J tJ hi c y e g
  filter_upwards [eventually_all.mpr fun j => (g j).finite_mono ew] with i gi
  exact SpanBound.liquid (L:=r.lay) (v:=r.val) ⟨J, tJ, hi, c, y, e, gi⟩

end LocalFinite

section DiskExit

variable {c : ℝ} {A : Set (Obj K S)}

private lemma count_union {I Z : Type} [Fintype I] [DecidableEq Z] (R : I → Finset Z)
    (hi : Fintype.card I ≤ (2:ℝ)^a) (small : ∀ i, (R i).card ≤ (2:ℝ)^b) :
    (Finset.univ.biUnion R).card ≤ (2:ℝ)^(a+b) := by
  rw [two_add]
  have h : ((Finset.univ.biUnion R).card : ℝ) ≤ ∑ i, ((R i).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast Finset.card_biUnion_le
  refine (h.trans (Finset.sum_le_sum fun i _ => small i)).trans ?_
  simpa using mul_le_mul_of_nonneg_right hi (show 0 ≤ (2:ℝ)^b by positivity)

/-- From a sufficiently negative-mass vault we can exit with a ticket. -/
theorem LocalExpansion.exit (h : LocalExpansion L v a b W) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hneg : a + (b + c + bits X) < 0) (hw : ∀ r j, W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (bits (LocalIndex K) + b) L v := by
  refine h.use_family ?_
  intro hv u hu I tI hi w j e g
  let U (t) := Finset.univ.filter fun i =>
    0 ≤ j t i ∧ (Raw.of L (w t i)).obj ≠ 0
  let R (t) := (U t).image (w t)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · refine count_union R (card_le_rpow_bits _) fun t => le_trans ?_ (hi t)
    exact_mod_cast (Finset.card_image_le.trans (U t).card_le_univ)
  · intro z hz
    obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_, pos, live⟩ := Finset.mem_filter.mp hi
    exact hw _ _ ((g t i).2 live) live pos
  · intro f hf hz
    have hf' : IntegralEntries f := fun x => (hf x inferInstance).1
    have eq (t) : ∑ x, f x * v x = ∑ i, ∑ x, f x * w t i x := by
      simpa only [e t, Finset.mul_sum] using Finset.sum_comm
    have hterm (t i) : (∑ x, f x * w t i x = 0) ∨ LocalBound t (w t i) (u t) := by
      rcases lt_or_ge (j t i) 0 with h|h
      · right
        exact (g t i).1.mono (add_le_of_nonpos_right (by exact_mod_cast h.le))
      left
      by_cases hne : (Raw.of L (w t i)).obj = 0
      · simp [show w t i = 0 from Raw.obj_zero.mp hne]
      exact hz _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h, hne⟩)⟩)
    apply exit_zero (fun t => u t + (b+c+bits X)) _ (solid_dot hf' hv)
    · rw [tax_add, tax_const]
      exact (add_le_add_left hu _).trans_lt hneg
    rintro (w'|σ)
    · rw [eq (.inl w')]
      refine finite_sum _ fun i => ?_
      rcases hterm (.inl w') i with h|h
      · rw [h, map_zero]; positivity
      refine (finite_sum w'.val (r:=u (.inl w')) (fun x => ?_)).trans
        (two_mono (le_add_of_nonneg_right (by have := bits_nonneg X; positivity)))
      rw [map_mul]
      exact (mul_le_of_le_one_left (w'.val.abv.nonneg _) (w'.val.abv_le_one
        ⟨f x, hf' x⟩)).trans (h x)
    · let t : LocalIndex K := .inr σ
      change σ (∑ x, f x * v x) ≤ _
      rw [← InfinitePlace.norm_embedding_eq σ, eq t, map_sum]
      calc
        _ ≤ ∑ _i : I t, (2:ℝ)^(bits X) * (2^c * 2^(u t)) := by
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
          rcases hterm t i with h|h
          · rw [h, map_zero, norm_zero]
            positivity
          rw [map_sum]
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_le_rpow_bits X)
            (by positivity : 0 ≤ (2:ℝ)^c * 2^(u t)))
          rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [map_mul, norm_mul]
          exact mul_le_mul ((hf x inferInstance).2 σ.embedding) (h.entry x) (by positivity)
            (by positivity)
        _ ≤ (2:ℝ)^b * (2^(bits X) * (2^c * 2^(u t))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hi _) (by positivity)
        _ = _ := by
          rw [two_add, two_add, two_add]
          dsimp only [t]
          simp only [mul_assoc, mul_comm, mul_left_comm]

theorem SpanBound.exit (h : SpanBound L v a b W) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hneg : a + b + c + 2 * bits X < 0) (hw : ∀ r j, W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (b + (bits (LocalIndex K) + b)) L v := by
  refine h.use_sum ?_
  intro I tI hi d y e g
  -- The first copy of bits X pays for the span and the second for the local test.
  have room : a + bits X + (b + c + bits X) < 0 := by
    rw [add_add_add_comm, ← two_mul, ← add_assoc]
    exact hneg
  choose R small inA test using (fun i => (g i).exit hb hc room hw)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · exact count_union R hi small
  · intro z hz
    obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp hz
    exact inA i _ h
  · intro f hf hz
    simp_rw [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [mul_left_comm _ (d i), ← Finset.mul_sum]
    rw [test i f hf _, mul_zero]
    exact fun z h => hz z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)

end DiskExit

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
