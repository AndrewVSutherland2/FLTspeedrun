module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Schanuel.Cube.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Defect
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu

import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Boundary
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Comparison

/-!
# No tile discount

The square estimates, the boundary coupons, and transaction
finance give a short-selling contradiction if there's a discount.
This proves the height obstruction on all finite sets of sites.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice Cube Arith
open scoped Classical

set_option maxHeartbeats 50000

variable {K S B : Type} [Field K]

private lemma bond_sparse [NumberField K] [Places K] (r : Raw K S)
    (ind : ∀ x, r.val x = 0 ∨ r.val x = 1) {n : ℕ} (sp : (Function.support r.val).ncard ≤ 2 ^ n)
    {I : Type*} (P : WeightedPrices K S I) : PowerBound P r.obj n (fun i => P.price i r.obj) := by
  let := Fintype.ofFinite r.X
  have solid : IntegralEntries r.val := by
    intro x
    rcases ind x with h | h
    · rw [h]; exact isIntegral_zero
    · rw [h]; exact isIntegral_one
  refine PowerBound.of_fits (L:=r.lay) solid fun t => ?_
  cases t with
  | inl w =>
    exact fun x => (w.val.abv_le_one ⟨r.val x,solid x⟩).trans
      (Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _))
  | inr σ =>
    rw [LocalBound.arch_iff]
    rw [Set.ncard_eq_toFinset_card] at sp
    let s := (Function.support r.val).toFinite.toFinset
    calc
      ∑ x, ‖σ.embedding (r.val x)‖ ^ 2
        = ∑ x ∈ s, ‖σ.embedding (r.val x)‖ ^ 2 := by
          refine (Finset.sum_subset (Finset.subset_univ s) (fun x _ hx => ?_)).symm
          simp [s] at hx
          simp [hx]
      _ ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun x _ => by
        rcases ind x with h|h <;> simp [h])
      _ ≤ (2:ℝ) ^ (n:ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Real.rpow_natCast]
        exact_mod_cast sp
      _ ≤ _ := by
        rw [sq]
        exact le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _))

private def grid (d : Device K S B) (z : Obj K S) : Obj K (B ⊕ d.X) :=
  d.scaffold.obj * ∏ i, d.place i z

private lemma placed {d : Device K S B} {z : Obj K S} (hz : z ≠ 0) (i) :
    d.place i z ≠ 0 := by simpa [Device.place] using hz

private lemma grid_live (d : Device K S B) {z : Obj K S} (hz : z ≠ 0) : grid d z ≠ 0 :=
  mul_ne_zero d.live (Finset.prod_ne_zero_iff.mpr fun i _ => placed hz i)

private lemma grid_price (d : Device K S B) {z : Obj K S} (hz : z ≠ 0) (q : Price K (B ⊕ d.X)) :
    q (grid d z) = q d.scaffold.obj + ∑ i, q (d.place i z) := by
  have live := grid_live d hz
  unfold grid at *
  rw [q.mul d.live (right_ne_zero_of_mul live), q.prod _ _ (fun i _ => placed hz i)]

section Square
variable {H : Price K Plane} {w : Outline H} {s : S → Plane}
  {z : Obj K S} {L : Finset (Obj K S)} {d : Device K S w.B} {D C Y : Menu K w.B}

private lemma lower (h : Good w s z L d) (hz : z ≠ 0) (q : Price K (w.B ⊕ d.X))
    (off : BoundaryBound w.U (w.β + H.pull s z) w.C D C Y (q.pull Sum.inl)) :
    d.J * ((q.pull Sum.inl).pay D - (q.pull Sum.inl).pay C) ≤
      q (grid d z) := by
  rcases off with ⟨t, ht, mem, low, _⟩ | ⟨low, _⟩
  · have g := h.lower (q.scale t ht.le) mem
    rw [← grid_price d hz, q.scale_apply] at g
    -- Compare the two estimates at the scale chosen by the coupons.
    apply (mul_le_mul_iff_right₀ ht).mp
    rw [mul_left_comm, mul_sub]
    exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr low)
      (Nat.cast_nonneg _)).trans g
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr low)).trans (q.nonneg _)

private lemma rates {I : Type} [Fintype I] {N J : ℕ} (card : Fintype.card I = N*J) (npos : 0 < N)
    {t : ℝ} (ht : 0 < t) {e : I → ℝ} (he : (∑ i, e i) ≤ (N:ℝ)*J) (x : ℝ) :
    t * ∑ i, (t⁻¹ * (N:ℝ)⁻¹ * (x - 20) + 2 * (t⁻¹ * (N:ℝ)⁻¹ * e i)) ≤
      J * (x - 18) := by
  have np : (0:ℝ) < N := by positivity
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card,
    nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ t * ((N:ℝ) * J * (t⁻¹ * (N:ℝ)⁻¹ * (x - 20)) +
        2 * (t⁻¹ * (N:ℝ)⁻¹ * (N*J))) := by gcongr
    _ = _ := by grind

/-- Upper estimate / budget of an extending price.
Its pullback is tested on scaffold and placements.
The scale and error here are already in the units needed
for the tile discount lemma. -/
private lemma upper (h : Good w s z L d)
    [Finite B] (f : w.B → B) (p : Price K B)
    (off : BoundaryBound w.U (w.β + H.pull s z) w.C D C Y (p.pull f)) :
    ∃ (q' : Price K (B ⊕ d.X)) (scale : ℝ) (err : d.Tile → ℝ),
      q'.pull Sum.inl = p ∧ 0 ≤ scale ∧
      let q := q'.pull (Sum.map f id)
      (∀ i, ∀ x ∈ L, q (d.place i x) ≤ scale * H.pull s x + err i) ∧
      q d.scaffold.obj +
        ∑ i, (scale * (H.pull s z - 20) + 2 * err i) ≤
          d.J * ((p.pull f).pay Y - (p.pull f).pay C) := by
  have jp : (0:ℝ) ≤ d.J := Nat.cast_nonneg _
  rcases off with ⟨t, ht, mem, _, yield⟩ | ⟨_, yield⟩
  · obtain ⟨q', extension⟩ := h.upper f (p.scale t ht.le) mem
    obtain ⟨e, bounds⟩ := extension.2.2
    let q := q'.pull (Sum.map f id)
    refine ⟨q'.scale t⁻¹ (by positivity), t⁻¹ * (d.N:ℝ)⁻¹,
      (fun i => t⁻¹ * (d.N:ℝ)⁻¹ * e i), ?_, by positivity, ?_⟩
    · change (q'.pull Sum.inl).scale t⁻¹ (by positivity) = p
      rw [extension.1]
      ext
      rw [Price.scale_apply, Price.scale_apply, inv_mul_cancel_left₀ ht.ne']
    dsimp only
    constructor
    · intro i x hx
      change t⁻¹ * q (d.place i x) ≤ _
      rw [← mul_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((le_inv_mul_iff₀ (by exact_mod_cast d.Npos)).mpr (bounds.2.2 i x hx))
        (by positivity)
    · change t⁻¹ * q d.scaffold.obj + _ ≤ _
      apply (mul_le_mul_iff_right₀ ht).mp
      rw [mul_add, mul_inv_cancel_left₀ ht.ne']
      refine (add_le_add extension.2.1 (rates d.card d.Npos ht bounds.2.1 _)).trans ?_
      rw [← mul_add, mul_left_comm t]
      -- Each placement saves 18 units and the scaffold costs one extra.
      refine mul_le_mul_of_nonneg_left ?_ jp
      rw [mul_sub]
      refine le_trans ?_ (le_sub_iff_add_le'.mpr yield)
      rw [← add_sub_assoc, add_right_comm, add_sub_assoc, sub_eq_add_neg]
      exact add_le_add_right (by norm_num) _
  · obtain ⟨q', extension⟩ := h.rough f p
    refine ⟨q', 0, (fun _ => 0), extension.1, le_rfl, ?_⟩
    dsimp only
    refine ⟨fun i x _ => by rw [extension.2.2, zero_mul, add_zero], ?_⟩
    simp only [zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
    rw [Price.width_pull, Function.comp_id] at yield
    refine extension.2.1.trans ?_
    rw [mul_comm _ (d.J:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr yield) jp

end Square

variable [NumberField K] [Places K]
variable {H : Price K Plane} {w : Outline H} {s : S → Plane}
  {D C Y : Menu K w.B}

private lemma grid_finance (sale : PriceDefect (H.pull s))
    (supply : ∀ t : ℕ, ∃ d, t ≤ d.N ∧ Good w s sale.tile sale.tests d)
    (off : ∀ p, BoundaryBound w.U (w.β + H.pull s sale.tile) w.C D C Y p) [Finite B] (f : w.B → B) :
    Finance (Menu.map f D) (Menu.map f Y) := by
  refine Finance.credit (Menu.map f C) fun a => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((w.C:ℝ) - a)
  obtain ⟨d, nd, h⟩ := supply n
  have ha : (w.C:ℝ) - d.N ≤ a := sub_le_comm.mp (hn.le.trans (Nat.cast_le.mpr nd))
  let F := Sum.map f (id : d.X → d.X)
  -- Keep the extension and its tile estimates together at each price.
  choose q scale err terms using fun p => upper h f p (off (p.pull f))
  have nn p : 0 ≤ scale p := (terms p).2.1
  let P : WeightedPrices K (B ⊕ d.X) (Price K B) :=
    ⟨q, (fun p => scale p * sale.slope),
      fun p => mul_nonneg (nn p) sale.nonneg⟩
  have live : Obj.map F (grid d sale.tile) ≠ 0 := by simpa using grid_live d sale.live
  refine ⟨d.J, d.Jpos, _, inferInstance, Sum.inl, Sum.inl_injective, P,
    fun p => (terms p).1,
    Menu.single _ live, UniformBound.singleton ?_, fun q' => ?_⟩
  · -- Each tile contributes mass −1. With N·J tiles and scaffold mass C·J,
    -- the total is J·(C−N), at most J·a by our choice of the device.
    have tiles (i : d.Tile) :
        PowerBound P (Obj.map F (d.place i sale.tile)) (-1)
          (fun p => scale p * (H.pull s sale.tile - 20) + 2 * err p i) := by
      rw [Device.place, Obj.map_map]
      apply sale.bond _ P scale (fun p => err p i) nn (fun _ => rfl)
      intro p x hx
      rw [← Obj.map_map]
      exact (terms p).2.2.1 i x hx
    have scaf : PowerBound P (Obj.map F d.scaffold.obj) ↑(w.C * d.J : ℕ)
        (fun p => (P.price p) (Obj.map F d.scaffold.obj)) :=
      bond_sparse (d.scaffold.map F) d.indicator h.sparse P
    rw [grid, map_mul, map_prod]
    refine (scaf.mul (PowerBound.prod _ _ _ _ (fun i _ => tiles i))).mono ?_ (fun p => ?_)
    · rw [Finset.sum_const, Finset.card_univ, d.card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul]
      rw [mul_neg_one, ← sub_eq_add_neg, ← sub_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
    · dsimp only
      rw [← p.pay_pull, ← p.pay_pull]
      exact (terms p).2.2.2
  · dsimp only
    rw [q'.pay_single, ← Price.pay_pull, ← Price.pay_pull]
    have eq : (q'.pull Sum.inl).pull f = (q'.pull F).pull Sum.inl := by
      rw [← q'.pull_comp, ← q'.pull_comp]
      rfl
    simpa [eq] using lower h sale.live (q'.pull F) (off _)

/-- The fence on all finite arrangements from a square price. -/
theorem fence_square (H : Price K Plane) (metric : H.d = dist)
    (sq : Square H) [Finite S] [Nonempty S] (s : S → Plane) : FiniteObstruction K S (H.pull s) := by
  refine fence_of_no_discount fun sale => ?_
  obtain ⟨w, supply⟩ := sq s sale.tile sale.tests
  obtain ⟨a, b, unit⟩ := w.unit
  have one : (H.pull w.b).d a b = 1 := by rw [H.d_pull, metric, unit]
  obtain ⟨D, C, Y, gap, off⟩ := coupons _ one w.nhds
    (add_nonneg w.nonneg ((H.pull s).nonneg sale.tile)) w.C
  apply gap.not_ge
  apply Price.pay_tx
  apply Finance.tx
  intro T _ _ f
  exact grid_finance sale supply off f

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
