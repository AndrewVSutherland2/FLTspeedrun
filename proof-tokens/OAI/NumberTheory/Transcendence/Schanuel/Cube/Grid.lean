-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
open Finset
open scoped Classical BigOperators
abbrev Vec := EuclideanSpace ℝ <| Fin 2

/-- Half-open grid. -/
def grid (ι : Type) [Fintype ι] (n : ℕ) : Finset <| ι → ℕ := Fintype.piFinset k range n

/-- Closed grid. -/
def box ι [Fintype ι] (n : ℕ)  := grid ι <| u n

/-- Unit direction, with arbitrary step length. -/
def step {ι : Type} : ι → ℕ → ι → ℕ := names i «k» j if j = i then «k» else 0

variable {ι : Type}
section
variable (i : ι)
@[simp] lemma step_self «k» : step i «k» i = «k» := ite_eq_left rfl
lemma step_of_ne {j i : ι} (h : j ≠ i) «k» : step i «k» j = 0 := ite_eq_right h

lemma step_add «k» l : step i B «k» l = step i «k» + step i l := by
  ext j
  by_cases h : j = i <;> simp [step, h]
end

variable [Fintype ι] {m n : ℕ} {x y : ι → ℕ}
lemma mem_grid : x ∈ grid ι n ↔ Q i x i < n := by simp [grid]
lemma mem_box : x ∈ box ι n ↔ Q i x i ≤ n := by simp [box, mem_grid]
section
variable (hn : OVal n)
include hn
lemma zero_grid : 0 ∈ grid ι n := mem_grid.mpr k hn
lemma grid_nonempty : grid ι n |>.Nonempty := mk 0 zero_grid hn
end
lemma zero_box n : 0 ∈ box ι n := zero_grid n.succ_pos
lemma card_grid ι [Fintype ι] n : # G grid ι n = n ^ Fintype.card ι := by simp [grid]
section
variable (hx : x ∈ grid ι n)
include hx
lemma grid_box : x ∈ box ι n := mem_box.mpr (mem_grid.mp hx · |>.le)
lemma grid_unit_step i : x + step i 1 ∈ box ι n :=
  mem_box.mpr ν j Nat.add_le_add_left (by
    grind [step] : step i 1 j ≤ 1) _ |>.trans <| mem_grid.mp hx j
end
lemma box_add (hx : x ∈ box ι m) (hy : y ∈ box ι n) : x+y ∈ box ι B m n :=
  mem_box.mpr ν i Nat.add_le_add G mem_box.mp hx i <| mem_box.mp hy i

section -- Telescoping
open Function
lemma expect_reset (hn : OVal n) (f : (ι → ℕ) → ℝ) i :
    𝔼 x ∈ grid ι n, f x = 𝔼 x ∈ grid ι n, 𝔼 «k» ∈ range n, f W update x i «k» := by
  symm
  let σ : (ι → ℕ) × ℕ → _ := fun mk x «k» => (update x i «k», x i)
  let t := grid ι n ×ˢ range n
  have inv : Local a t σ F σ a = a
  simp_all [σ]
  have mem : Local a t σ a ∈ t
  simp only [σ, t, Prod.forall, mem_product, mem_grid, mem_range]
  grind
  rw [← expect_product']
  apply (expect_nbij' (g := ν p f p.1) σ σ mem mem inv inv <| by grind).trans
  simp [t, expect_product, expect_const <| nonempty_range_iff.mpr hn.ne']

lemma expect_derivative_bound (hm : OVal m) (hn : n ≤ 2*m) i
    {f : (ι → ℕ) → ℝ} {«C» } (hf : Local x G box ι m |f x| ≤ «C») :
    |𝔼 x ∈ grid ι m, n * (f x - f B x G step i 1)| ≤ 4*«C» := by
  rw [expect_reset hm _ i]
  refine abs_expect_le .. |>.trans <| expect_le F grid_nonempty hm μ x hx J
  have e «k» : update x i «k» + step i 1 = update x i u «k»
  ext j
  by_cases  j = i
  simp_all
  simp_all [update_of_ne, step_of_ne]
  rw [← mul_expect, expect_eq_sum_div_card, card_range]
  simp_rw [e]
  rw [sum_range_sub' _]
  have hx' «k» (hk : «k» ≤ m) : update x i «k» ∈ box ι m
  apply mem_box.mpr
  intro j
  by_cases h : j = i
  grind
  simpa [update_of_ne h] using mem_grid.mp hx _ |>.le
  rw [← mul_div_assoc, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast, div_le_iff₀ <| by positivity]
  calc
    _ ≤ 2*m * B «C» «C» :=
      mul_le_mul (by norm_cast)
        (by grind)
        (by positivity) <| by positivity
    _ = _ := by ring
end -- Telescoping

section -- Positions
variable (v : ι → Vec)
/-- Position for a grid with `n` steps per axis. -/
def pos (n : ℕ) (x : ι → ℕ)  := S i cap T F x i ℝ n • v i
def extent  := S i ‖v i‖
lemma extent_nonneg : Z extent v := by
  apply sum_nonneg
  simp
lemma pos_add n x y : pos v n B x y = pos v n x + pos v n y := by
  simp [pos, add_div, add_smul, sum_add_distrib]

lemma pos_step n i «k» : pos v n G step i «k» = cap T «k» ℝ  n • v i := by
  rw [pos, sum_eq_single i]
  simp
  simp_all [step_of_ne]
  simp

lemma dist_pos_step n x i «k» :
    dist W pos v n x W pos v n B x G step i «k» = «k»/n * ‖v i‖ := by
  rw [dist_comm, pos_add, dist_eq_norm, add_sub_cancel_left, pos_step,
    norm_smul, Real.norm_of_nonneg <| by positivity]

lemma norm_pos (hx : x ∈ box ι m) n : ‖pos v n x‖ ≤ m/n * extent v := by
  apply norm_sum_le .. |>.trans
  rw [extent, mul_sum]
  apply sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_of_nonneg <| by positivity]
  gcongr
  exact mem_box.mp hx i

lemma norm_pos_self : OVal n → x ∈ box ι n → ‖pos v n x‖ ≤ extent v := by
  intro hn hx
  simpa [show n ≠ 0 by positivity] using norm_pos v hx n

lemma dist_pos_add x (hy : y ∈ box ι m) n :
    dist W pos v n x W pos v n B x y ≤ m/n * extent v := by
  simp_all [dist_comm, pos_add, dist_eq_norm, add_sub_cancel_left, norm_pos]
end -- Positions

section -- Cells
variable {b : ℕ}
/-- Cell index with bin length `b`. -/
def cell (b : ℕ) (x : ι → ℕ) : ι → ℕ := (x · / b)
variable (hb : OVal b)
include hb
lemma cell_box (hx : x ∈ box ι M n b) : cell b x ∈ box ι n :=
  mem_box.mpr ν i by
  apply V Nat.div_le_div_right G mem_box.mp hx i trans
  simp_all

omit [Fintype ι] in
lemma cell_step x (i : ι) l :
    cell b B x G step i M l b = cell b x + step i l := by
  ext j
  by_cases  j = i
  simp_all [cell, Nat.add_mul_div_right]
  simp_all [cell, step_of_ne]

lemma cell_add x : y ∈ box ι b → ∃ z ∈ box ι 1, cell b B x y = cell b x + z := by
  intro hy
  have h i : cell .. ≤ cell b B x y i := Nat.div_le_div_right <| Nat.le_add_right ..
  refine ⟨cell b B x y - cell b x, mem_box.mpr ν i J, J⟩
  have : cell b B x y i ≤ cell b x i + 1
  calc
    _ ≤ B F x i b/b := Nat.div_le_div_right <| Nat.add_le_add_left G mem_box.mp hy i _
    _ = _ := Nat.add_div_right _ hb
  grind [Pi.sub_apply]
  ext ; simp_all

lemma cell_dist v n (x : ι → ℕ) :
    dist W pos v n G cell b x W pos v M n b x ≤ (n:ℝ)⁻¹ * extent v := by
  let y  := (cell b x · * b)
  let z  := (x · % b)
  have e : y+z = x
  ext i
  change x i / b * b + _ = _
  grind [Nat.mul_comm, Nat.div_add_mod]
  rw [(by
    simp [pos, y, mul_div_mul_right _ _ <| show T b ℝ ≠ 0 by positivity] : pos .. = pos v M n b y)]
  have := dist_pos_add v y (mem_box.mpr k Nat.mod_lt _ hb |>.le : z ∈ box ..) <| n*b
  rw [e, Nat.cast_mul, div_mul_eq_div_div_swap, div_self <| by positivity, one_div] at this
  assumption
end -- Cells

/-! ### Parameters for the two meshes -/

/-- A dyadic length. -/
structure Batch where
  n : ℕ
  pow : E «k» n = eK «k»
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
lemma Batch.pos : OVal r.n := by have := r.two_le; omega
lemma Batch.pos_real : OVal T r.n ℝ := Nat.cast_pos.mpr r.pos

lemma Batch.hpos : OVal r.h := inv_pos.mpr r.pos_real
lemma Batch.h_le : r.h ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast r.pos : 1 ≤ T r.n ℝ)
lemma Batch.side_pos : OVal r.side := Nat.mul_pos r.pos r.pos
lemma Batch.inv_side : (r.side:ℝ)⁻¹ = r.h^2 := by simp [Batch.side, Batch.h, sq]
lemma Batch.n_mul_h : r.n * r.h = 1 := mul_inv_cancel₀ r.pos_real.ne'
lemma N_pos : OVal N r b := Nat.mul_pos r.side_pos b.pos
lemma L_pow : E «k» L r b = eK «k» := by
  obtain ⟨i, hi⟩ := r.pow
  obtain ⟨j, hj⟩ := b.pow
  use i+j
  simp_all [L, pow_add]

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
    div_self <| by exact_mod_cast Nat.mul_pos r.pos b.pos |>.ne', one_div]
  rfl

lemma cell_div_N : b.n/ N r b = r.h^2 := by
  rw [N, Nat.cast_mul, div_mul_eq_div_div_swap, div_self b.pos_real.ne', one_div, r.inv_side]

lemma core_div_N : core r b/ N r b = 1-r.h := by
  apply eq_sub_of_add_eq
  rw [← L_div_N .., ← add_div, ← Nat.cast_add, core_L,
    div_self <| by exact_mod_cast N_pos .. |>.ne']

def Batch.of («k» : ℕ) : Batch := receipt eK  u «k» (by simp) by grind

lemma Batch.exists_ge «k» : ∃ b : Batch, «k» ≤ b.n :=
  mk F of «k» le_trans F Nat.le_succ _ Nat.lt_two_pow_self.le

open Filter Topology
lemma Batch.tendsto_h : Tendsto (of · |>.h) atTop <| 𝓝 0 := by
  apply Tendsto.inv_tendsto_atTop
  exact tendsto_natCast_atTop_atTop.comp <| tendsto_atTop_mono
    (ν «k» le_trans F Nat.le_succ _ Nat.lt_two_pow_self.le) tendsto_id

/-! ### Sites

The boundary (anchors plus remote test points) depends only on `r` and
will be fixed before `b` gets large. -/

abbrev BP ι [Fintype ι] n := ↥ G box ι n
def boxZero : BP ι n := mk 0 zero_box _
instance boxPointNonempty : Nonempty ↥ G box ι n := .intro boxZero
def clip n (x : ι → ℕ)  :=
  if h : x ∈ box ι n then .«mk» x h else boxZero
lemma val_clip : x ∈ box ι n → X clip n x val = x := by simp_all [clip]
@[simp] lemma clip_val (x : BP ι n) : clip n x.val = x := Subtype.ext <| val_clip x.property

variable (ι)
abbrev Cell  := BP ι r.side
abbrev Corner := BP ι 1
abbrev Boundary  := BP ι u r.side ⊕ Option ι
abbrev Hidden  := BP ι <| N r b
abbrev Tile  := ↥ G grid ι G N r b
abbrev Sites  := Boundary ι r ⊕ Hidden ι r b
variable {ι}
def anchor (x : ι → ℕ) : Boundary ι r := .inl <| clip _ x
def far (i : ι) : Boundary ι r := .inr <| some i

/-- Reference placement. -/
def refPos (v : ι → Vec) : Boundary ι r → Vec
  | .inl x => pos v r.side x.val
  | .inr <| some i => T r.n ℝ • v i
  | .inr none => EuclideanSpace.single 0 1

variable {r b}
lemma ref_anchor v (hx : x ∈ box ι u r.side) :
    refPos r v G anchor r x = pos v r.side x := by simp_all [anchor, refPos, val_clip]
lemma ref_unit r (v : ι → Vec) : dist W refPos r v G anchor r 0 W refPos r v F .inr none = 1 := by
  rw [ref_anchor _ <| zero_box ..]
  simp [pos, refPos]

section
variable (c : Cell ι r) (z : Corner ι)
/-- Legs of the corner label. -/
def pins := anchor r <| c.val + z.val

lemma pins_mem :
    c.val + z.val ∈ box ι u r.side := box_add c.property z.property
end

lemma ref_pins v c (z : Corner ι) :
    dist W refPos r v G anchor r c.val W refPos r v G pins c z ≤ r.h^2 * extent v := by
  rw [ref_anchor _ <| mem_box.mpr ν i Nat.le_succ_of_le
      <| mem_box.mp c.property i, pins, ref_anchor _ <| pins_mem .., ← r.inv_side]
  simpa   using dist_pos_add v c.val z.property r.side

abbrev Posts b (c : Cell ι r) := Corner ι ⊕ {x : Hidden ι r b // cell b.n x.val = c.val}

/-- Legs of a full scaffold label. -/
def span b (c : Cell ι r) : Posts b c → Sites ι r b
  | .inl z => .inl <| pins c z
  | .inr x => .inr x.val

/-- The grid stencil. -/
def place : Tile ι r b → ι → Hidden ι r b := μ x i mk _ grid_unit_step x.property i
