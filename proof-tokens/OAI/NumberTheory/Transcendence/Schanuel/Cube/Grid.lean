-- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
open Finset
open scoped Classical BigOperators
abbrev Vec := EuclideanSpace ℝ <| Fin 2

/-- Half-open grid. -/
def grid (ι : Type) [Fintype ι] (n : ℕ) : Finset <| ι → ℕ := Fintype.piFinset fun _ => range n

/-- Closed grid. -/
def box ι [Fintype ι] (n : ℕ)  := grid ι <| n+1

/-- Unit direction, with arbitrary step length. -/
def step {ι : Type} (i : ι) (k : ℕ) : ι → ℕ := fun j => if j = i then k else 0

variable {ι : Type}
@[simp] lemma step_self (i : ι) k : step i k i = k := ite_eq_left rfl
lemma step_of_ne {j i : ι} (h : j ≠ i) k : step i k j = 0 := ite_eq_right h
lemma step_le i k (j : ι) : step i k j ≤ k := by
  grind [step]

lemma step_add (i : ι) k l : step i (k+l) = step i k + step i l := by
  ext j
  by_cases h : j = i <;> simp [step, h]

variable [Fintype ι] {m n : ℕ} {x y : ι → ℕ}
lemma mem_grid : x ∈ grid ι n ↔ ∀ i, x i < n := by simp [grid]
lemma mem_box : x ∈ box ι n ↔ ∀ i, x i ≤ n := by simp [box, mem_grid]
lemma zero_grid (hn : 0 < n) : 0 ∈ grid ι n := mem_grid.mpr fun _ => hn
lemma grid_nonempty (hn : 0 < n) : (grid ι n).Nonempty := ⟨0, zero_grid hn⟩
lemma zero_box n : 0 ∈ box ι n := zero_grid n.succ_pos
lemma card_grid ι [Fintype ι] n : #(grid ι n) = n ^ Fintype.card ι := by simp [grid]
lemma grid_box (hx : x ∈ grid ι n) : x ∈ box ι n := mem_box.mpr fun i => (mem_grid.mp hx i).le
lemma grid_unit_step (hx : x ∈ grid ι n) i : x + step i 1 ∈ box ι n :=
  mem_box.mpr fun j => (Nat.add_le_add_left (step_le ..) _).trans <| mem_grid.mp hx j
lemma box_add (hx : x ∈ box ι m) (hy : y ∈ box ι n) : x+y ∈ box ι (m+n) :=
  mem_box.mpr fun i => Nat.add_le_add (mem_box.mp hx i) <| mem_box.mp hy i

section Telescoping
open Function
lemma expect_reset (hn : 0 < n) (f : (ι → ℕ) → ℝ) i :
    𝔼 x ∈ grid ι n, f x = 𝔼 x ∈ grid ι n, 𝔼 k ∈ range n, f (update x i k) := by
  symm
  let σ : (ι → ℕ) × ℕ → _ := fun ⟨x,k⟩ => (update x i k, x i)
  let t := grid ι n ×ˢ range n
  have inv : ∀ a ∈ t, σ (σ a) = a
  simp_all [σ]
  have mem : ∀ a ∈ t, σ a ∈ t
  simp only [σ, t, Prod.forall, mem_product, mem_grid, mem_range]
  grind
  rw [← expect_product']
  apply (expect_nbij' (g := fun p => f p.1) σ σ mem mem inv inv <| by grind).trans
  simp [t, expect_product, expect_const <| nonempty_range_iff.mpr hn.ne']

lemma expect_derivative_bound (hm : 0 < m) (hn : n ≤ 2*m) i
    {f : (ι → ℕ) → ℝ} {C } (hf : ∀ x ∈ box ι m, |f x| ≤ C) :
    |𝔼 x ∈ grid ι m, n * (f x - f (x + step i 1))| ≤ 4*C := by
  rw [expect_reset hm _ i]
  refine (abs_expect_le ..).trans <| expect_le (grid_nonempty hm) fun x hx => ?_
  have e k : update x i k + step i 1 = update x i (k+1)
  ext j
  by_cases  j = i
  simp_all
  simp_all [update_of_ne, step_of_ne]
  rw [← mul_expect, expect_eq_sum_div_card, card_range]
  simp_rw [e]
  rw [sum_range_sub' _]
  have hx' k (hk : k ≤ m) : update x i k ∈ box ι m
  apply mem_box.mpr
  intro j
  by_cases h : j = i
  grind
  simpa [update_of_ne h] using (mem_grid.mp hx _).le
  rw [← mul_div_assoc, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast, div_le_iff₀ <| by positivity]
  calc
    _ ≤ 2*m * (C+C) :=
      mul_le_mul (by norm_cast)
        (by grind)
        (by positivity) <| by positivity
    _ = _ := by ring
end Telescoping

section Positions
variable (v : ι → Vec)
/-- Position for a grid with `n` steps per axis. -/
def pos (n : ℕ) (x : ι → ℕ)  := ∑ i, ((x i : ℝ) / n) • v i
def extent  := ∑ i, ‖v i‖
lemma extent_nonneg : 0 ≤ extent v := by
  apply sum_nonneg
  simp
lemma pos_add n x y : pos v n (x+y) = pos v n x + pos v n y := by
  simp [pos, add_div, add_smul, sum_add_distrib]

lemma pos_step n i k : pos v n (step i k) = ((k:ℝ)/n) • v i := by
  rw [pos, sum_eq_single i]
  simp
  simp_all [step_of_ne]
  simp

lemma dist_pos_step n x i k :
    dist (pos v n x) (pos v n <| x + step i k) = k/n * ‖v i‖ := by
  rw [dist_comm, pos_add, dist_eq_norm, add_sub_cancel_left, pos_step,
    norm_smul, Real.norm_of_nonneg <| by positivity]

lemma norm_pos (hx : x ∈ box ι m) n : ‖pos v n x‖ ≤ m/n * extent v := by
  apply (norm_sum_le ..).trans
  rw [extent, mul_sum]
  apply sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_of_nonneg <| by positivity]
  gcongr
  exact mem_box.mp hx i

lemma norm_pos_self (hn : 0 < n) (hx : x ∈ box ι n) : ‖pos v n x‖ ≤ extent v := by
  simpa [show n ≠ 0 by positivity] using norm_pos v hx n

lemma dist_pos_add x (hy : y ∈ box ι m) n :
    dist (pos v n x) (pos v n <| x+y) ≤ m/n * extent v := by
  simp_all [dist_comm, pos_add, dist_eq_norm, add_sub_cancel_left, norm_pos]
end Positions

section Cells
variable {b : ℕ}
/-- Cell index with bin length `b`. -/
def cell (b : ℕ) (x : ι → ℕ) : ι → ℕ := fun i => x i / b
lemma cell_box (hb : 0 < b) (hx : x ∈ box ι (n*b)) : cell b x ∈ box ι n :=
  mem_box.mpr fun i => by
  apply (Nat.div_le_div_right <| mem_box.mp hx i).trans
  simp_all

omit [Fintype ι] in
lemma cell_step (hb : 0 < b) x (i : ι) l :
    cell b (x + step i (l*b)) = cell b x + step i l := by
  ext j
  by_cases  j = i
  simp_all [cell, Nat.add_mul_div_right]
  simp_all [cell, step_of_ne]

lemma cell_add (hb : 0 < b) x (hy : y ∈ box ι b) :
    ∃ z ∈ box ι 1, cell b (x+y) = cell b x + z := by
  have h i : cell .. ≤ cell b (x+y) i := Nat.div_le_div_right <| Nat.le_add_right ..
  refine ⟨cell b (x+y) - cell b x, mem_box.mpr fun i => ?_, ?_⟩
  have : cell b (x+y) i ≤ cell b x i + 1
  calc
    _ ≤ (x i + b)/b := Nat.div_le_div_right <| Nat.add_le_add_left (mem_box.mp hy i) _
    _ = _ := Nat.add_div_right _ hb
  grind [Pi.sub_apply]
  ext ; simp_all

lemma cell_dist (hb : 0 < b) v n (x : ι → ℕ) :
    dist (pos v n <| cell b x) (pos v (n*b) x) ≤ (n:ℝ)⁻¹ * extent v := by
  let y  := fun i => cell b x i * b
  let z  := fun i => x i % b
  have e : y+z = x
  ext i
  change x i / b * b + _ = _
  grind [Nat.mul_comm, Nat.div_add_mod]
  rw [(by
    simp [pos, y, mul_div_mul_right _ _ <| show (b:ℝ) ≠ 0 by positivity] : pos .. = pos v (n*b) y)]
  have := dist_pos_add v y (mem_box.mpr fun _ => (Nat.mod_lt _ hb).le : z ∈ box ..) <| n*b
  rw [e, Nat.cast_mul, div_mul_eq_div_div_swap, div_self <| by positivity, one_div] at this
  assumption
end Cells

/-! ### Parameters for the two meshes -/

/-- A dyadic length. -/
structure Batch where
  n : ℕ
  pow : ∃ k , n = 2^k
  two_le : 2 ≤ n

variable (r b : Batch)
/-- Reciprocal length. -/
def Batch.h  := (r.n:ℝ)⁻¹

/-- Side in cells for the anchor grid (we allow an extra cell). -/
def Batch.side  := r.n*r.n

/-- Side in steps for the tile grid. A cell has `b.n` steps per side. -/
def N  := r.side * b.n

/-- Smoothing length (for the lower bound). -/
def L  := r.n * b.n

/-- Trimmed side, after removing a strip to allow smoothing. -/
def core  := N r b - L r b
lemma Batch.pos : 0 < r.n := by have := r.two_le; omega
lemma Batch.pos_real : 0 < (r.n:ℝ) := Nat.cast_pos.mpr r.pos
lemma Batch.one_le : 1 ≤ (r.n:ℝ) := by exact_mod_cast r.pos
lemma Batch.hpos : 0 < r.h := inv_pos.mpr r.pos_real
lemma Batch.h_le : r.h ≤ 1 := inv_le_one_of_one_le₀ r.one_le
lemma Batch.side_pos : 0 < r.side := Nat.mul_pos r.pos r.pos
lemma Batch.inv_side : (r.side:ℝ)⁻¹ = r.h^2 := by simp [Batch.side, Batch.h, sq]
lemma Batch.n_mul_h : r.n * r.h = 1 := mul_inv_cancel₀ r.pos_real.ne'
lemma N_pos : 0 < N r b := Nat.mul_pos r.side_pos b.pos
lemma L_pow : ∃ k , L r b = 2^k := by
  obtain ⟨i, hi⟩ := r.pow
  obtain ⟨j, hj⟩ := b.pow
  use i+j
  simp_all [L, pow_add]

lemma L_pos : 0 < L r b := Nat.mul_pos r.pos b.pos
lemma n_le_N : b.n ≤ N r b := Nat.le_mul_of_pos_left _ r.side_pos
lemma twice_L_le : 2 * L r b ≤ N r b := by
  rw [N, Batch.side, mul_assoc]
  exact Nat.mul_le_mul_right _ r.two_le

lemma core_le : core r b ≤ N r b := Nat.sub_le ..
lemma core_twice : N r b ≤ 2*core r b := by grind [twice_L_le, core]
lemma core_L : core r b + L r b = N r b := by grind [twice_L_le, core]
lemma L_div_N : L r b/ N r b = r.h := by
  have hn : N .. = r.n * L r b := mul_assoc ..
  rw [hn, Nat.cast_mul, div_mul_eq_div_div_swap,
    div_self <| by exact_mod_cast (L_pos ..).ne', one_div]
  rfl

lemma cell_div_N : b.n/ N r b = r.h^2 := by
  rw [N, Nat.cast_mul, div_mul_eq_div_div_swap, div_self b.pos_real.ne', one_div, r.inv_side]

lemma core_div_N : core r b/ N r b = 1-r.h := by
  apply eq_sub_of_add_eq
  rw [← L_div_N .., ← add_div, ← Nat.cast_add, core_L,
    div_self <| by exact_mod_cast (N_pos ..).ne']

def Batch.of (k : ℕ) : Batch := ⟨2^(k+1),
    by simp,
    by grind⟩

lemma Batch.exists_ge k : ∃ b : Batch, k ≤ b.n :=
  ⟨of k, le_trans (Nat.le_succ _) Nat.lt_two_pow_self.le⟩

open Filter Topology
lemma Batch.tendsto_h : Tendsto (fun k => (of k).h) atTop <| 𝓝 0 := by
  apply Tendsto.inv_tendsto_atTop
  exact tendsto_natCast_atTop_atTop.comp <| tendsto_atTop_mono 
    (fun k => le_trans (Nat.le_succ _) Nat.lt_two_pow_self.le) tendsto_id

/-! ### Sites

The boundary (anchors plus remote test points) depends only on `r` and
will be fixed before `b` gets large. -/

abbrev BP ι [Fintype ι] n := ↥(box ι n)
def boxZero : BP ι n := ⟨0, zero_box _⟩
instance boxPointNonempty : Nonempty ↥(box ι n) := .intro boxZero
def clip n (x : ι → ℕ)  :=
  if h : x ∈ box ι n then .mk x h else boxZero
lemma val_clip (hx : x ∈ box ι n) : (clip n x).val = x := by simp_all [clip]
@[simp] lemma clip_val (x : BP ι n) : clip n x.val = x := Subtype.ext <| val_clip x.property

variable (ι)
abbrev Cell  := BP ι r.side
abbrev Corner := BP ι 1
abbrev Boundary  := BP ι (r.side+1) ⊕ Option ι
abbrev Hidden  := BP ι <| N r b
abbrev Tile  := ↥(grid ι <| N r b)
abbrev Sites  := Boundary ι r ⊕ Hidden ι r b
variable {ι}
def anchor (x : ι → ℕ) : Boundary ι r := .inl <| clip _ x
def far (i : ι) : Boundary ι r := .inr <| some i

/-- Reference placement. -/
def refPos (v : ι → Vec) : Boundary ι r → Vec
  | .inl x => pos v r.side x.val
  | .inr <| some i => (r.n:ℝ) • v i
  | .inr none => EuclideanSpace.single 0 1

variable {r b}
lemma ref_anchor v (hx : x ∈ box ι (r.side+1)) :
    refPos r v (anchor r x) = pos v r.side x := by simp_all [anchor, refPos, val_clip]
lemma ref_unit r (v : ι → Vec) : dist (refPos r v <| anchor r 0) (refPos r v <| .inr none) = 1 := by
  rw [ref_anchor _ <| zero_box ..]
  simp [pos, refPos]

/-- Legs of the corner label. -/
def pins (c : Cell ι r) (z : Corner ι)  := anchor r <| c.val + z.val
lemma pins_zero (c : Cell ι r) : pins c boxZero = anchor r c.val := rfl
lemma pins_mem (c : Cell ι r) (z : Corner ι) :
    c.val + z.val ∈ box ι (r.side+1) := box_add c.property z.property
lemma cell_plus (c : Cell ι r) : c.val ∈ box ι (r.side+1) :=
  mem_box.mpr fun i => Nat.le_succ_of_le <| mem_box.mp c.property i
lemma ref_pins v c (z : Corner ι) :
    dist (refPos r v <| anchor r c.val) (refPos r v <| pins c z) ≤ r.h^2 * extent v := by
  rw [ref_anchor _ <| cell_plus c, pins, ref_anchor _ <| pins_mem .., ← r.inv_side]
  simpa   using dist_pos_add v c.val z.property r.side

abbrev Posts b (c : Cell ι r) := Corner ι ⊕ {x : Hidden ι r b // cell b.n x.val = c.val}

/-- Legs of a full scaffold label. -/
def span b (c : Cell ι r) : Posts b c → Sites ι r b
  | .inl z => .inl <| pins c z
  | .inr x => .inr x.val

/-- The grid stencil. -/
def place (x : Tile ι r b) (i : ι) : Hidden ι r b := ⟨_, grid_unit_step x.property i⟩
end OAI.NumberTheory.Transcendence.Schanuel.Cube
