module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing

import OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask

/-!
# A bounded integer test obstruction for arithmetic tensor prices

Assume every price is a tree metric. Then short probes cannot separate
the crossing from a small set of words made of the two side pairings.
The mask normal form makes each word a square contraction with entries
in {0,1}, contradicting NoCrossing. The separating probes and contraction
tables are integral, so the argument works in any characteristic-zero field.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor Tensor.WireGeometry Tensor.Diagonal Tensor.Diagonal.Crossing
open scoped Classical Pointwise
open Filter Topology
namespace Square

abbrev S := Fin 4

variable (K : Type) [Field K]

abbrev bridge (a b : S) := (Raw.edge K a b (Fin 2)).obj
abbrev Side₁ := bridge K 0 1 * bridge K 2 3
abbrev Side₂ := bridge K 0 3 * bridge K 2 1
abbrev diagonal := (Raw.edge K (0 : S) 2 (Fin 2)).prod (Raw.edge K (1 : S) 3 (Fin 2))
abbrev cross := (diagonal K).obj
def stock : Set (Obj K S) := {Side₁ K, Side₂ K}

lemma live : Live (stock K) :=
  ⟨Side₁ K, .inl rfl, mul_ne_zero (Raw.edge_ne K _ _ (Fin 2)) (Raw.edge_ne K _ _ (Fin 2))⟩

private lemma mask_iso {a b r s : Raw K S} (h : Mask a b)
    (hs : s.obj = b.obj) (hr : r.obj = a.obj) (hn : r.obj ≠ 0) : Mask r s := by
  by_cases hz : s.obj = 0
  · refine ⟨fun _ => 0, Layout.pure_const _ _, fun _ => .inl rfl, fun i => ?_⟩
    simp [Raw.obj_zero.mp hz]
  let := Fintype.ofFinite a.X
  let := Fintype.ofFinite r.X
  obtain ⟨e, he, ve⟩ := Raw.iso_of hr hn
  obtain ⟨f, hf, vf⟩ := Raw.iso_of hs hz
  obtain ⟨k, hk, h01, val⟩ := h
  refine ⟨fun x => k (e x.1, f x.2), hk.pull (fun i _ _ h => ⟨he i h.1, hf i h.2⟩),
    fun x => h01 _, fun x => ?_⟩
  rw [vf,val, finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  simpa only [ve] using (e.sum_comp (fun i => a.val i * (k (i, f x) : K))).symm

abbrev pair (a b c d : S) (n : ℕ) := (Raw.edge K a b (Label n)).prod (Raw.edge K c d (Label n))
abbrev target (n) := pair K 0 2 1 3 n
abbrev bdry (u v) := (pair K 0 1 2 3 u).prod (pair K 0 3 2 1 v)

lemma pair_power {a b c d : S} (n : ℕ) :
    (bridge K a b * bridge K c d) ^ n = (pair K a b c d n).obj := by
  let e : (Fin n → Fin 2) ≃ Label n := Fintype.equivOfCardEq (by simp [Label])
  simp only [pair, bridge, Raw.prod_obj, mul_pow, Raw.edge_pow, Raw.edge_equiv K _ _ e]

private lemma stock_split {x : Obj K S} {n : ℕ} (h : x ∈ stock K ^ n) :
    ∃ u v, u + v = n ∧ x = Side₁ K ^ u * Side₂ K ^ v := by
  -- Group the factors by pairing and count each side separately.
  rw [stock, ← Set.singleton_union] at h
  simpa only [Set.singleton_pow, Set.singleton_mul_singleton, Set.mem_singleton_iff]
    using mem_union_pow h

abbrev X (n : ℕ) := (Label n × Label n) × Label n × Label n

lemma direct {n : ℕ} {f : X n → K}
    (h : (n, (Raw.of (target K n).lay f).obj) ∈ MaskedPackets (stock K)) :
    ∃ u v, u+v = n ∧ Mask (bdry K u v) (Raw.of (target K n).lay f) := by
  obtain ⟨a,b,ha,hb,m⟩ := h
  obtain ⟨u,v,e,r⟩ := stock_split K ha
  refine ⟨u,v,e,mask_iso K m hb.symm ?_ ?_⟩
  · simp [r, pair_power]
  · simp [bdry,pair]

variable {u v n : ℕ}

abbrev diag (i j : Label u) (a b : Label v) : (bdry K u v).X := (((i,i),(j,j)),((b,b),(a,a)))

abbrev same (t : Label n) : X n := ((t,t),(t,t))

private lemma diag_sum (f : (bdry K u v).X → K) :
    ∑ y : (bdry K u v).X, (bdry K u v).val y * f y =
      ∑ i, ∑ j, ∑ a, ∑ b, f (diag K i j b a) := by
  change ∑ y, (wire _ K y.1.1 * wire _ K y.1.2 * (wire _ K y.2.1 * wire _ K y.2.2)) * f y = _
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
  simp [wire, diag]

/-- A pure zero-one mask factors into local zero-one masks by taking supports. -/
private lemma factor_mask {J : Type} {L : Layout S J} {k : J → ℤ}
    (h : L.Pure k) (h01 : ∀ x, k x = 0 ∨ k x = 1) :
    ∃ g : S → J → ℤ, (∀ i, L.At i (g i)) ∧ (∀ i x, |g i x| ≤ 1) ∧
      ∀ x, k x = ∏ i, g i x := by
  obtain ⟨f,hf,eq⟩ := h.factor_all
  refine ⟨fun i x => if f i x = 0 then 0 else 1,
    fun i x y h => by simp [hf i x y h], fun i x => by simp; split <;> simp, ?_⟩
  intro x
  rcases h01 x with z|z
  · obtain ⟨i,hi,hu⟩ := Finset.prod_eq_zero_iff.mp ((eq x).symm.trans z)
    rw [z]
    exact (Finset.prod_eq_zero (f := fun j => if f j x = 0 then (0:ℤ) else 1) hi
      (ite_eq_left hu)).symm
  · refine z.trans (Finset.prod_eq_one (fun i hi => ite_eq_right fun hn => ?_)).symm
    exact one_ne_zero
      (z.symm.trans ((eq x).trans (Finset.prod_eq_zero (f := fun j => f j x) hi hn)))

def rel (t : Term n) (x : X n) := t.contract x.1.1 x.2.1 x.1.2 x.2.2

/-- Contracting the mask with a stock word leaves four tables and two
pairs of summed labels. Each vertex can see only its incident labels. -/
lemma represent {f : X n → K} (h : (n, (Raw.of (target K n).lay f).obj) ∈ MaskedPackets (stock K)) :
    ∃ t : Term n, ∀ x, f x = (rel t x:K) := by
  obtain ⟨u,v,e,k,hk,h01,hval⟩ := direct K h
  obtain ⟨g, hg, small, hprod⟩ := factor_mask hk h01
  let G (s : S) : Table n u v := fun x i a => g s (diag K i i a a,same x)
  refine ⟨⟨u,v,e.le,G 0,G 1,G 2,G 3,fun _ _ _ => small 0 _,fun _ _ _ => small 1 _,
    fun _ _ _ => small 2 _,fun _ _ _ => small 3 _⟩, fun x => ?_⟩
  have r : f x = ∑ᶠ y, (bdry K u v).val y * (k (y,x) : K) := hval x
  rw [r, finsum_eq_sum_of_fintype, diag_sum K (fun y => (k (y,x) : K))]
  simp only [rel,Term.contract,Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hprod, Fin.prod_univ_four]
  congr 1
  simp only [G]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
  -- A wire at this vertex has the same label in both configurations.
  -- The other wires impose no condition here.
  all_goals
    apply hg
    repeat' apply And.intro
    all_goals
      intro h
      first | rfl | exact absurd h (by decide)

lemma bridge_ne {a b : S} : bridge K a b ≠ 0 := Raw.edge_ne _ _ _ _
lemma buy (h : ∀ p : Price K S, ¬ NonTree p.d) : AsymptoticSpan (cross K) (stock K) := by
  refine AsymptoticOrder.buy
    (AsymptoticOrder.of_prices {cross K} (stock K) (Set.finite_singleton _) ?_
    ((Set.finite_singleton _).insert _) (live K) ?_) rfl
  · exact ⟨cross K, rfl, mul_ne_zero (bridge_ne K) (bridge_ne K)⟩
  rintro p _ (rfl : _ = cross K)
  have pair (a b c d : S) : p (bridge K a b * bridge K c d) = p.d a b + p.d c d :=
    p.mul (bridge_ne K) (bridge_ne K)
  have g : p (cross K) ≤ max (p (Side₁ K)) (p (Side₂ K)) := by
    unfold cross diagonal Side₁ Side₂
    simpa only [Raw.prod_obj, pair, pair, pair] using le_of_not_gt fun e => h p ⟨0,2,1,3,e⟩
  rcases le_max_iff.mp g with g|g
  · exact ⟨Side₁ K, .inl rfl, g⟩
  · exact ⟨Side₂ K, .inr rfl, g⟩

private def Y {n : ℕ} (x : X n) : ℤ := if x.1.1 = x.1.2 ∧ x.2.1 = x.2.2 then 1 else 0

private lemma target_val {n : ℕ} (x : X n) : (target K n).val x = (Y x:K) := by
  change wire _ K x.1 * wire _ K x.2 = _
  by_cases h : x.1.1 = x.1.2 <;> by_cases g : x.2.1 = x.2.2 <;> simp [Y,wire,h,g]

private lemma small_card {n D N : ℕ} (hD : 0 < D) (hn : 2*D ≤ n)
    (h : (N:ℝ) ≤ 2^((1/(2*(D:ℝ)))*n)) : N ≤ 2^(n/D) := by
  suffices he : 1 / (2*(D:ℝ)) * n ≤ ↑(n/D) by
    have := h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
    rw [Real.rpow_natCast] at this
    exact_mod_cast this
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  -- As soon as a whole block fits, the remainder is bounded by the complete blocks.
  have pos := Nat.div_pos ((Nat.le_mul_of_pos_left D (by decide : 0 < 2)).trans hn) hD
  have rem := (Nat.mod_lt n hD).le.trans (Nat.le_mul_of_pos_right D pos)
  have bound : n ≤ 2 * (D * (n / D)) :=
    (Nat.mod_add_div n D).symm.trans_le
      ((Nat.add_le_add_right rem _).trans_eq (two_mul _).symm)
  rw [← mul_assoc, mul_comm _ (2:ℝ), mul_assoc, mul_comm _ (D:ℝ)]
  exact_mod_cast bound

variable [CharZero K]

private lemma to_rule (h : AsymptoticSpan (cross K) (stock K)) : CrossingRule := by
  intro A D hD
  obtain ⟨B,_,sub,bought⟩ := h.mask (live K) ((A:ℝ)+1) (by positivity) (1/(2*(D:ℝ))) (by positivity)
  filter_upwards [bought, eventually_ge_atTop (2*D)] with n tk hn
  rw [one_mul, zero_add] at tk
  have he : (target K n).obj = cross K ^ n := (pair_power K (a:=0) (b:=2) (c:=1) (d:=3) n).symm
  obtain ⟨W,card,mem,test⟩ := tk (X n) (target K n).lay (target K n).val he
  choose t eq using fun i : W => represent K (n:=n) (f:=i.val)
    (masked_word (words_mono sub (mem _ i.property)))
  let e := (Fintype.equivFin (↥W)).symm
  refine ⟨_, fun j => t (e j), ?_, ?_⟩
  · simpa [Fintype.card_coe] using small_card hD hn card
  intro U inst a b c d f hf hz
  let φ (u : U) : X n := ((a u,c u),(b u,d u))
  let g (x : X n) := ∑ u, if φ u = x then f u else 0
  have pairSum (v : X n → ℤ) : ∑ x, g x * v x = ∑ u, f u * v (φ u) := by
    simp [g, Finset.sum_mul, ite_mul, zero_mul, Finset.sum_comm]
  have hsize (x) : ShortEntry (((A:ℝ)+1)*n) (g x:K) := by
    have hbound : |g x| ≤ 2^(A*n) :=
      (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i _ => by
        split <;> simp)).trans hf)
    refine ShortEntry.int _ (le_trans (show |(g x:ℝ)| ≤ 2^(A*n) by exact_mod_cast hbound) ?_)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)
  have annih (i : W) : ∑ x, g x * rel (t i) x = 0 := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [pairSum]
    exact hz j
  have htarget := test (fun x => g x) hsize (fun w hw => by
    rw [show w = (fun x => (rel (t ⟨w,hw⟩) x:K)) from funext (eq ⟨w,hw⟩)]
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_zero] using
      congrArg (Int.cast : ℤ → K) (annih ⟨w,hw⟩))
  change ∑ x, (g x:K) * (target K n).val x = 0 at htarget
  change ∑ u, f u * Y (φ u) = 0
  rw [← pairSum]
  apply Int.cast_injective (α := K)
  push_cast
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) htarget
  exact congrArg ((g x:K) * ·) (target_val K x).symm

lemma nonTree [NoCrossing] : ∃ p : Price K S, NonTree p.d := by
  by_contra! h
  exact NoCrossing.impossible (to_rule K (buy K h))

end Square

/-- Planar prices exist despite dual tests only asking about small functionals. -/
public lemma plane [NoCrossing] (K : Type) [Field K] [CharZero K] :
    ∃ q : Price K Plane, q.d = dist := by
  obtain ⟨p,h⟩ := Square.nonTree K
  exact Cube.Geodesic.plane p h

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
