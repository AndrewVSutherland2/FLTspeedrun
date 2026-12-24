import FLT.Terms
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Geometry interface for finite wire metrics

Following the spectral geometry argument (shifted crossing and its
consequences) in *Euclidean geometry in the asymptotic spectrum of
tensors*. We use classes of finite distance matrices instead of spaces and
ultralimits. Here we need the plane arising from a non-tree wire metric.

See §2 of *Robust Euclidean tensor costs...* for context about the
ordinary and modular spectra.
-/

/-- We work with closed sets of distance matrices and therefore state
conditions as predicates on arbitrary matrices of reals. -/
abbrev _root_.WireGeometry.Distance (I : Type) := I → FnR I

/-- Pull a distance matrix back to an arbitrary list of sites. -/
def _root_.WireGeometry.Distance.pull {I «J»} : WireGeometry.Distance «J» → (I → «J») →
    WireGeometry.Distance I := fun d f x y => d F f x <| f y

variable {I} (d : WireGeometry.Distance I)
/-- The pseudometric condition, as a predicate on distance matrices. -/
structure _root_.WireGeometry.Distance.IsPseudo where
  self : Q x d x x = 0
  comm : Q x Q y d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

section
variable {d}
abbrev _root_.WireGeometry.Distance.IsPseudo.space (h : d.IsPseudo) :
    PseudoMetricSpace I where
  dist := d
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle

end
/-- Strict violation of the four-point condition. -/
def _root_.Function.NonTree :=
  ∃ a b c e, Max.max (d a c + d b e) (d a e + d b c) < d a b + d c e

/-- A point a fraction of the way from a to b. -/
def _root_.Function.wireGeometryBetween a b z t   := d a z = t * d a b ∧ d z b = C 1 t * d a b

/-- Metric conditions obtained from wire prices. -/
structure _root_.Function.WireLaws extends d.IsPseudo where
  /-- Joint convexity of distance (Busemann convexity). -/
  convex : ∀ a b z a' b' z', J Local t G Set.Icc 0 1 d.wireGeometryBetween a b z t →
      d.wireGeometryBetween a' b' z' t →
    d z z' ≤ C 1 t * d a a' + t * d b b'
  /-- The numerical inequality from the shifted crossing. A replacement
must pay the cost of two wires in at least one of its two layouts. -/
  crossing : ∀ x y z «w», ∀ t «u» δ ,
    OVal t → OVal «u» → -(t^2+«u»^2) < δ → δ < t^2+«u»^2 → ∀ «p» p' m m',
    t * d x y + «u» * d z «w» ≤
    Max.max
      (t * (d x «p» + d y p') + «u» * (d z «p» + d «w» p') + Real.sqrt (t^2+«u»^2+δ) * d «p» p')
      (t * (d x m + d y m') + «u» * (d «w» m + d z m') + Real.sqrt (t^2+«u»^2-δ) * d m m')

/-- Abstract family of finite pseudometrics, with insertion of intermediate
points and the laws from wire prices. -/
structure _root_.WireGeometry.Family where
  good : ∀ {I } [Fintype I] [Nonempty I], WireGeometry.Distance I → Prop
  closed : ∀ I [Fintype I] [Nonempty I], IsClosed {d : WireGeometry.Distance I | good d}
  pull : ∀ {I «J» } [Fintype I] [Nonempty I] [Fintype «J»] [Nonempty «J»]
    {d }, good d → ∀ f : I → «J», good <| d.pull f
  smul : ∀ {I } [Fintype I] [Nonempty I] {d : WireGeometry.Distance I}, good d →
    ∀ s : ℝ, OVal s → good (s • d)
  insert : ∀ {I } [Fintype I] [Nonempty I] {d }, good d →
    Q a Q b J Local t G Set.Icc 0 1 ∃ d' : WireGeometry.Distance <| Option I, good d' ∧ d'.pull
        Option.some = d ∧
      d'.wireGeometryBetween F Option.some a F Option.some b Option.none t
  laws : ∀ {I } [Fintype I] [Nonempty I] {d : WireGeometry.Distance I}, good d → d.WireLaws
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Nonpositive curvature on the price hull

The wire laws already give joint convexity, and the hull construction gives
the endpoint distances. We combine these data with squared-distance comparison
to bound the polarization of two chords. No completeness or properness is used.
-/

open unitInterval
/-- The hull carries the original wire laws together with CAT(0) comparison. -/
class _root_.CAT.Space «X» [MetricSpace «X»]  where
  wires : Function.WireLaws T Dist.dist F WireGeometry.Distance «X»
  segment a b (t : I) : E c Dist.dist.wireGeometryBetween a b c t ∧ ∀ z : «X»,
    Dist.dist z c ^ 2 ≤ C 1 t * Dist.dist z a ^ 2 + t * Dist.dist z b ^ 2 -
      C 1 t * t * Dist.dist a b ^ 2

variable {«X»} [MetricSpace «X»] [CAT.Space «X»]
variable (a b : «X»)
/-- Constant speed geodesic parametrization. -/
def _root_.Set.Elem.cATChord t   := CAT.Space.segment a b t |>.choose
theorem _root_.Set.Elem.between t : Dist.dist.wireGeometryBetween a b W Set.Elem.cATChord a b t t :=
  CAT.Space.segment ..|>.choose_spec.1

@[simp] theorem _root_.CAT.chord_same  t : Set.Elem.cATChord a a t = a := by
  simpa using t.between a a |>.2

theorem _root_.Set.Elem.dist_chord_le (a b c d : «X») t :
    Dist.dist G t.cATChord a b W Set.Elem.cATChord c d t ≤ C 1 t * Dist.dist a c + t * Dist.dist b
        d :=
  CAT.Space.wires («X» := «X»).convex _ _ _ _ _ _ _ t.2 Res Set.Elem.between <| Set.Elem.between ..

theorem _root_.CAT.dist_chord_tip (a b c : «X») t : Dist.dist G t.cATChord a b W Set.Elem.cATChord
    a c t ≤ t * Dist.dist
    b c := by
  simpa using Set.Elem.dist_chord_le a b a ..

def _root_.CAT.halfTime : I := by
  use 1 / 2
  grind
@[simp] theorem _root_.CAT.coe_halfTime : T CAT.halfTime ℝ = 1 / 2 := rfl
theorem _root_.CAT.chord_halfTime_symm  : CAT.halfTime.cATChord a b = CAT.halfTime.cATChord b a :=
    by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq (CAT.Space.segment ..|>.choose_spec.2 _ |>.trans J) le_rfl
  rw [Set.Elem.between .. |>.2, dist_comm _ a, Set.Elem.between .. |>.1, dist_comm ..,
    CAT.coe_halfTime]
  grind

variable (a b c d : «X»)
/-- Polarization on two directed chords. -/
def _root_.CAT.cross := (Dist.dist a d ^ 2 + Dist.dist b c ^ 2 - Dist.dist a c ^ 2 - Dist.dist b d
    ^ 2) / 2

theorem _root_.CAT.cross_le : CAT.cross a b c d ≤ Dist.dist a b * Dist.dist c d := by
  have  : CAT.cross a b d c = -CAT.cross a b c d
  grind [CAT.cross]
  by_cases hab : a = b
  simp_all [CAT.cross]
  by_cases hcd : c = d
  simp_all [CAT.cross]
  have ha := dist_pos.mpr hab
  have hb := dist_pos.mpr hcd
  let t : I := mk J C G Dist.dist a b B G Dist.dist a b G Dist.dist c d unitInterval.div_mem ha.le
      (by positivity)
      <| by linarith
  have : Z C 1 t.val ^ 2 * Dist.dist a b ^ 2 + t.val ^ 2 * Dist.dist c d ^ 2 + 2 * C 1 t.val *
      t.val * -CAT.cross a b c d
  rw [dist_comm c d, ← this]
  apply le_trans <| sq_nonneg _ R CAT.Space.segment b c t |>.choose_spec |>.2 (CAT.Space.segment a
      d t).choose
  rw [dist_comm _ b, dist_comm _ c]
  have := (CAT.Space.segment a d t).choose_spec.2 b
  have := (CAT.Space.segment a d t).choose_spec.2 c
  simp only [CAT.cross, dist_comm b a, dist_comm c a, dist_comm c d] at *
  nlinarith [unitInterval.nonneg t, unitInterval.one_minus_nonneg t]
  dsimp [t] at this
  field_simp at this
  apply le_of_mul_le_mul_left _ <| show OVal 2*Dist.dist a b*Dist.dist c d by positivity
  grind
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

open Finset Classical
abbrev _root_.Schanuel.Cube.Vec := EuclideanSpace ℝ <| Fin 2

/-- Half-open grid. -/
def _root_.Nat.cubeGrid (ι : Type) [Fintype ι] (n : ℕ) : Finset <| FnN ι := Fintype.piFinset n.range

/-- Closed grid. -/
def _root_.Nat.cubeBox ι [Fintype ι] n   := Nat.cubeGrid ι u n

/-- Unit direction, with arbitrary step length. -/
def _root_.Nat.cubeStep {ι : Type} : ι → ℕ → FnN ι := names i «k» j if j = i then «k» else 0

variable {ι : Type}
variable (i : ι)
@[simp] lemma _root_.Schanuel.Cube.step_self «k» : Nat.cubeStep i «k» i = «k» := ite_eq_left rfl

variable [Fintype ι] {m n : ℕ} {x y }
lemma _root_.Schanuel.Cube.mem_grid : x ∈ n.cubeGrid ι ↔ Q i x i < n := by simp [Nat.cubeGrid]
lemma _root_.Schanuel.Cube.mem_box : x ∈ n.cubeBox ι ↔ Q i x i ≤ n := by
    simp [Nat.cubeBox, Schanuel.Cube.mem_grid]
section
variable (hn : OVal n)
include hn
lemma _root_.LT.lt.grid_nonempty : V n.cubeGrid ι Nonempty := mk 0 Schanuel.Cube.mem_grid.mpr hn
end
lemma _root_.Schanuel.Cube.zero_box n : 0 ∈ Nat.cubeBox ι n := Schanuel.Cube.mem_grid.mpr n.succ_pos
section
variable (hx : x ∈ n.cubeGrid ι)
include hx
lemma _root_.Membership.mem.grid_unit_step i : x + Nat.cubeStep i 1 ∈ n.cubeBox ι :=
  Schanuel.Cube.mem_box.mpr ν j Nat.add_le_add_left (by
    grind [Nat.cubeStep] : Nat.cubeStep .. ≤ 1) _ R Schanuel.Cube.mem_grid.mp hx j
end

variable (v : ι → Schanuel.Cube.Vec)
/-- Position for a grid with `n` steps per axis. -/
def _root_.Function.cubePos (n : ℕ) (x : FnN ι)  := S i J C T F x i ℝ n • v i
def _root_.Function.extent  := S i ‖v i‖
lemma _root_.Schanuel.Cube.pos_add n x y : v.cubePos n B x y = v.cubePos n x + v.cubePos n y := by
  simp [Function.cubePos, add_div, add_smul, sum_add_distrib]

-- 36
lemma _root_.Schanuel.Cube.pos_step n i «k» : v.cubePos n G Nat.cubeStep i «k» = J C T «k» ℝ  n • v
    i := by
  rw [Function.cubePos, sum_eq_single i]
  simp
  simp_all [Nat.cubeStep]
  simp

lemma _root_.Membership.mem.norm_pos (hx : x ∈ m.cubeBox ι) n : ‖v.cubePos n x‖ ≤ m/n * v.extent :=
    by
  apply norm_sum_le .. |>.trans
  rw [Function.extent, mul_sum]
  refine sum_le_sum Local i J
  simp [norm_smul]
  gcongr
  exact Schanuel.Cube.mem_box.mp hx i

section Cells
variable {b }
/-- Cell index with bin length `b`. -/
def _root_.Nat.cubeCell : ℕ → FnN ι → FnN ι := μ b x (x · / b)
variable (hb : OVal b)
include hb
lemma _root_.LT.lt.cell_box : x ∈ Nat.cubeBox ι M n b → b.cubeCell x ∈ n.cubeBox ι := ν hx
    Schanuel.Cube.mem_box.mpr ν i by
  apply V Nat.div_le_div_right G Schanuel.Cube.mem_box.mp hx i trans
  simp_all

end Cells

/-! ### Parameters for the two meshes -/

/-- A dyadic length. -/
structure _root_.Schanuel.Cube.Batch where
  n : ℕ
  pow : E «k» n = J B «k»
  two_le : 2 ≤ n

variable (r b : Schanuel.Cube.Batch)
/-- Reciprocal length. -/
def _root_.Schanuel.Cube.Batch.h  := (r.n:ℝ)⁻¹

/-- Side in cells for the anchor grid (we allow an extra cell). -/
def _root_.Schanuel.Cube.Batch.side  := r.n*r.n

/-- Side in steps for the tile grid. A cell has `b.n` steps per side. -/
def _root_.Schanuel.Cube.Batch.cubeN  := r.side * b.n

/-- Smoothing length (for the lower bound). -/
def _root_.Schanuel.Cube.Batch.cubeL  := r.n * b.n

/-- Trimmed side, after removing a strip to allow smoothing. -/
def _root_.Schanuel.Cube.Batch.cubeCore  := r.cubeN b - r.cubeL b
lemma _root_.Schanuel.Cube.Batch.pos : OVal r.n := by have := r.two_le; omega
lemma _root_.Schanuel.Cube.Batch.pos_real : OVal T r.n ℝ := Nat.cast_pos.mpr r.pos

lemma _root_.Schanuel.Cube.Batch.hpos : OVal r.h := inv_pos.mpr r.pos_real
lemma _root_.Schanuel.Cube.Batch.h_le : r.h ≤ 1 :=
  inv_le_one_of_one_le₀ <| by exact_mod_cast r.pos
def _root_.Schanuel.Cube.Batch.side_pos := Nat.mul_pos r.pos r.pos
lemma _root_.Schanuel.Cube.Batch.inv_side : (r.side:ℝ)⁻¹ = r.h^2 := by
    simp [Schanuel.Cube.Batch.side, Schanuel.Cube.Batch.h, sq]
lemma _root_.Schanuel.Cube.Batch.n_mul_h : r.n * r.h = 1 := r.pos_real.ne'.mul_inv_cancel₀
lemma _root_.Schanuel.Cube.Batch.N_pos : OVal r.cubeN b := Nat.mul_pos r.side_pos b.pos
lemma _root_.Schanuel.Cube.L_pow : E «k» r.cubeL b = J B «k» := by
  let mk i hi := r.pow
  let mk j hj := b.pow
  use i+j
  simp_all [Schanuel.Cube.Batch.cubeL, pow_add]

lemma _root_.Schanuel.Cube.Batch.n_le_N : b.n ≤ r.cubeN b := r.side_pos.le_mul_of_pos_left _
lemma _root_.Schanuel.Cube.twice_L_le : 2 * r.cubeL b ≤ r.cubeN b := by
  rw [Schanuel.Cube.Batch.cubeN, Schanuel.Cube.Batch.side, mul_assoc]
  exact r.two_le.mul_le_mul_right _

lemma _root_.Schanuel.Cube.core_le : r.cubeCore b ≤ r.cubeN b := Nat.sub_le ..
lemma _root_.Schanuel.Cube.core_twice : r.cubeN b ≤ 2 * r.cubeCore b := by
    grind [Schanuel.Cube.twice_L_le, Schanuel.Cube.Batch.cubeCore]
lemma _root_.Schanuel.Cube.core_L : r.cubeCore b + r.cubeL b = r.cubeN b := by
    grind [Schanuel.Cube.twice_L_le, Schanuel.Cube.Batch.cubeCore]
lemma _root_.Schanuel.Cube.L_div_N : r.cubeL b/ r.cubeN b = r.h := by
  have : Schanuel.Cube.Batch.cubeN .. = r.n * r.cubeL b := mul_assoc ..
  rw [this, Nat.cast_mul, div_mul_eq_div_div_swap,
    div_self <| by exact_mod_cast Nat.mul_pos r.pos b.pos |>.ne', one_div]
  rfl

lemma _root_.Schanuel.Cube.cell_div_N : b.n/ r.cubeN b = r.h^2 := by
  rw [Schanuel.Cube.Batch.cubeN, Nat.cast_mul, div_mul_eq_div_div_swap, b.pos_real.ne'.div_self,
      one_div,
      r.inv_side]

def _root_.Nat.batchOf : ℕ → Schanuel.Cube.Batch := ν «k» receipt J B  u «k» (by simp) by grind

/-! ### Sites

The boundary (anchors plus remote test points) depends only on `r` and
will be fixed before `b` gets large. -/

abbrev _root_.Nat.BP ι [Fintype ι] n := ↥ G Nat.cubeBox ι n
def _root_.Schanuel.Cube.boxZero : n.BP ι := mk 0 Schanuel.Cube.zero_box _
instance _root_.Schanuel.Cube.boxPointNonempty : Nonempty ↥ G Nat.cubeBox ι n := .intro
    Schanuel.Cube.boxZero
def _root_.Function.cubeClip n x   :=
  if h : x ∈ Nat.cubeBox ι n then .«mk» x h else Schanuel.Cube.boxZero

variable (ι)
abbrev _root_.Schanuel.Cube.Batch.Cell  := r.side.BP ι
abbrev _root_.Schanuel.Cube.Corner := Nat.BP ι 1
abbrev _root_.Schanuel.Cube.Batch.cubeBoundary  := Nat.BP ι u r.side ⊕ Option ι
abbrev _root_.Schanuel.Cube.Batch.Hidden  := Nat.BP ι F r.cubeN b
abbrev _root_.Schanuel.Cube.Batch.cubeTile  := ↥ G Nat.cubeGrid ι F
    r.cubeN b
abbrev _root_.Schanuel.Cube.Batch.Sites  := r.cubeBoundary ι ⊕
    r.Hidden ι b
variable {ι}
def _root_.Schanuel.Cube.Batch.cubeAnchor : FnN ι → r.cubeBoundary ι := ν x .inl eK x.cubeClip
def _root_.Schanuel.Cube.Batch.cubeFar : ι → r.cubeBoundary ι := ν i .inr <| Option.some i

/-- Reference placement. -/
def _root_.Schanuel.Cube.Batch.refPos (v : ι → Schanuel.Cube.Vec) : r.cubeBoundary
    ι → Schanuel.Cube.Vec
  | .inl x => v.cubePos r.side x.val
  | .inr <| Option.some i => T r.n ℝ • v i
  | .inr Option.none => EuclideanSpace.single 0 1

variable {r b}
lemma _root_.Schanuel.Cube.ref_anchor v : x ∈ Nat.cubeBox ι u r.side → r.refPos v F r.cubeAnchor x
    = v.cubePos r.side x
    := by simp_all [Schanuel.Cube.Batch.cubeAnchor,
        Schanuel.Cube.Batch.refPos, Function.cubeClip]
variable (c : r.Cell ι) (z : Schanuel.Cube.Corner ι)
/-- Legs of the corner label. -/
def _root_.Schanuel.Cube.Batch.Cell.pins := r.cubeAnchor <| c.val +
    z.val

-- 103
lemma _root_.Schanuel.Cube.pins_mem :
    c.val + z.val ∈ Nat.cubeBox ι u r.side := Schanuel.Cube.mem_box.mpr ν i Nat.add_le_add G
        Schanuel.Cube.mem_box.mp
        c.property i <| Schanuel.Cube.mem_box.mp z.property i

abbrev _root_.Schanuel.Cube.Batch.Cell.cubePosts b (c : r.Cell ι) :=
    Schanuel.Cube.Corner ι ⊕ {x : r.Hidden ι b // b.n.cubeCell x.val = c.val}

/-- Legs of a full scaffold label. -/
def _root_.Schanuel.Cube.Batch.Cell.cubeSpan b (c : r.Cell ι) :
    c.cubePosts b → r.Sites ι b
  | .inl z => .inl F c.pins z
  | .inr x => .inr x.val

/-- The grid stencil. -/
def _root_.Schanuel.Cube.place : r.cubeTile ι b → ι → r.Hidden ι b := μ x i mk _
    x.property.grid_unit_step i
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

open Finset Classical BigOperators RealInnerProductSpace unitInterval
variable {ι} [Fintype ι]
structure _root_.Function.Frame (v : ι → Schanuel.Cube.Vec) r b t («X» : Type) [MetricSpace «X»]
    where
  m : ℕ
  m_le : m ≤ Schanuel.Cube.Batch.cubeN r b
  twice : r.cubeN b ≤ 2*m
  g : (ι → ℕ) → «X»
  «F» : ι → «X»
  tol : r.h ≤ t
  axis : J Local x F m.cubeGrid ι Q i r.cubeN b * Dist.dist F g x F g B x G Nat.cubeStep i 1 ≤ ‖v i‖
      + t
  geo : J Local x F m.cubeBox ι Q i |Dist.dist F g x F «F» i - Dist.dist G v.cubePos F r.cubeN b x
      (T
      r.n ℝ • v
      i)| ≤ t
  span : Q i Q j r.h * Dist.dist F «F» i F «F» j ≤ Dist.dist F v i F v j + t

section
variable {v : ι → Schanuel.Cube.Vec} {r b t «X»} [MetricSpace «X»]
  (D : v.Frame r b t «X») {x} (i j)
lemma _root_.Function.Frame.m_pos : OVal D.m := by grind [D.twice, Schanuel.Cube.Batch.N_pos]
section
variable (v ) (i : ι) (t : ℝ)
def _root_.Function.frameReach := ‖v i‖ + t * v.extent + t*t
def _root_.Function.frameErr := t * (v.frameReach i t + v.frameReach i t) + t * v.extent^2
end
def _root_.Function.Frame.pot i x   := r.h * Dist.dist F D.g x F D.F i ^ 2

-- Include a constant to absorb the large offset.
def _root_.Function.trend (v : ι → Schanuel.Cube.Vec) r b i x   :=
  r.h * ‖ T r.n ℝ • v i‖^2 - 2*⟪v.cubePos G Schanuel.Cube.Batch.cubeN r b x, v i⟫

/-- Scaled progress towards `F j` in step `i`. -/
def _root_.Function.Frame.progress i j x   := r.cubeN b * (D.pot j x - D.pot j B x G Nat.cubeStep i
    1)

def _root_.Schanuel.Cube.Batch.time (r b : Schanuel.Cube.Batch) : I :=
  by
  use r.h / r.cubeN b
  use r.hpos.le.div_nonneg <| by positivity, div_le_one_of_le₀ (r.h_le.trans <| by
    exact_mod_cast Schanuel.Cube.Batch.N_pos ..) <| by positivity

lemma _root_.Function.Frame.n_mul_time r b : r.cubeN b * T G Schanuel.Cube.Batch.time r b ℝ = r.h :=
  by
  apply mul_div_cancel₀
  exact_mod_cast Schanuel.Cube.Batch.N_pos .. |>.ne'

variable [CAT.Space «X»]
section
variable (x : ι → ℕ)
/-- Replacement sites: points on reference chords. -/
def _root_.Function.Frame.y i   := Set.Elem.cATChord F D.g x F D.F i F r.time b

/-- Loss from replacement (scaled displacement). -/
def _root_.Function.Frame.loss i   := r.cubeN b * Dist.dist F D.g B x G Nat.cubeStep i 1 G D.y x i

/-- Pairwise distances, scaled back up. -/
def _root_.Function.Frame.pair i j   := r.cubeN b * Dist.dist G D.y x i G D.y x j
end

def _root_.Function.lossBound (v : ι → Schanuel.Cube.Vec) i t   :=
  Real.sqrt <| (‖v i‖ + t)^2 + v.frameReach i t^2 - 2*‖v i‖^2 + 4*v.frameErr i t

def _root_.Function.Frame.skew i j x   :=
  D.progress i i x + D.progress j j x - D.progress i j x - D.progress j i x

def _root_.Function.pairBound (v : ι → Schanuel.Cube.Vec) i j t   :=
  let := Dist.dist F v i <| v j
  B this t^2 - this^2 + 2*t*B this t + 2*B this t*(v.lossBound i t + v.lossBound j t) +
    8*(v.frameErr i t + v.frameErr j t)

/-- Geometric error budget for the stencil at x. -/
def _root_.Function.Frame.bill x   := S i D.loss x i + S i S j (D.pair x i j - Dist.dist F v i F v
    j)^2
lemma _root_.Function.Frame.loss_le_bill x: S i D.loss x i ≤ D.bill x:= le_add_of_nonneg_right
    <| by positivity

def _root_.Function.Frame.bill_nonneg x :=
  sum_nonneg (cap by unfold Function.Frame.loss; positivity) R D.loss_le_bill x

def _root_.Function.billBound (v : ι → Schanuel.Cube.Vec) t   := S i v.lossBound i t + S i S j
    v.pairBound i j t
lemma _root_.Function.Frame.bill_avg : 𝔼 x ∈ D.m.cubeGrid ι, D.bill x ≤ v.billBound t := by
  have hr := r.hpos
  have ht := hr.trans_le D.tol
  have reach i {x} : x ∈ D.m.cubeBox ι → r.h * Dist.dist F D.g x F D.F i ≤ v.frameReach i t ∧
    |D.pot i x - v.trend r b i x| ≤ v.frameErr i t
  intro hx
  let «u» := v.cubePos F r.cubeN b x
  let a := Dist.dist «u» <| T r.n ℝ • v i
  let d := Dist.dist F D.g x <| D.F i
  have diff  := D.geo _ hx i
  have : ‖«u»‖ ≤ v.extent
  simpa [V r.N_pos b ne', «u»] using (Schanuel.Cube.mem_box.mpr ν j Schanuel.Cube.mem_box.mp hx j R
      D.m_le).norm_pos v F
      r.cubeN b
  have ha := dist_le_norm_add_norm «u» <| T r.n ℝ • v i
  simp [norm_smul] at ha
  have he := congrArg (· * ‖v i‖) r.n_mul_h
  have h := abs_le.mp diff
  have tol := D.tol
  have hu := norm_nonneg «u»
  have hd' : r.h * d ≤ v.frameReach i t
  unfold Function.frameReach
  nlinarith
  use hd'
  refine abs_sub_le _ (r.h * a^2) _ R add_le_add J J
  unfold Function.Frame.pot
  rw [show r.h * d^2 - r.h * a^2 = C d a*(r.h*d+r.h*a) by ring,abs_mul]
  apply diff.mul_le_mul _ (by positivity) ht.le
  rw [abs_of_nonneg <| by positivity]
  unfold Function.frameReach at *
  nlinarith
  apply le_trans _ W D.tol.mul_le_mul W pow_le_pow_left₀ (by positivity) this 2 (by positivity)
      ht.le
  unfold a Function.trend
  rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right, ← abs_of_nonneg <| show Z (r.h*‖«u»‖^2)
      by positivity]
  have := r.n_mul_h
  grind
  have nn := D.m_pos.grid_nonempty (ι:=ι)
  have m i j : |𝔼 x ∈ D.m.cubeGrid ι, D.progress i j x - 2*⟪v i, v j⟫| ≤ 4*v.frameErr j t
  rw [← nn.expect_const <| 2*_, ← expect_sub_distrib]
  let f x := D.pot j x - v.trend r b j x
  refine Eq.trans_le (b := |𝔼 x ∈ D.m.cubeGrid ι, r.cubeN b * (f x - f B x G Nat.cubeStep i 1)|) J J
  congr 2 with x
  unfold f Function.Frame.progress Function.trend
  rw [Schanuel.Cube.pos_add, Schanuel.Cube.pos_step, inner_add_left, real_inner_smul_left]
  have := r.N_pos b
  field_simp
  ring

  have reset (f : _ → ℝ) :
    𝔼 x ∈ D.m.cubeGrid ι, f x = 𝔼 x ∈ D.m.cubeGrid ι, 𝔼 «k» ∈ D.m.range, f W Function.update x i «k»
  symm
  let perm : (ι → ℕ) × ℕ → _ := ν a (Function.update a.1 i a.2, a.1 i)
  let t := D.m.cubeGrid ι ×ˢ D.m.range
  have inv : J Local a t perm F perm a = a
  simp [perm]
  have : J Local a t perm a ∈ t
  grind [Schanuel.Cube.mem_grid]
  rw [← expect_product']
  apply (expect_nbij' (g := ν «p» f «p».1) perm perm this this inv inv <| by grind).trans
  simp [t, expect_product, expect_const <| nonempty_range_iff.mpr D.m_pos.ne']
  rw [reset]
  refine abs_expect_le .. R nn.expect_le μ x hx J
  have e «k» : Function.update x i «k» + Nat.cubeStep i 1 = Function.update x i u «k»
  ext j
  by_cases j = i <;> simp_all [Nat.cubeStep]
  rw [← mul_expect, expect_eq_sum_div_card, card_range]
  simp_rw [e]
  rw [sum_range_sub' _]
  have hx' «k» (hk : «k» ≤ D.m) := (reach j (x := Function.update x i «k») <| by
      grind [Schanuel.Cube.mem_box, Schanuel.Cube.mem_grid]).2

  simp [← mul_div_assoc, abs_div, abs_mul, div_le_iff₀ (Nat.cast_pos.mpr D.m_pos : OVal T D.m ℝ)]
  calc
    _ ≤ 2*D.m * B G v.frameErr j t G v.frameErr j t := by
      gcongr
      norm_cast
      exact D.twice
      unfold f
      grind
    _ = _ := by ring
  have avg i : 𝔼 x ∈ D.m.cubeGrid ι, D.loss x i ≤ v.lossBound i t

  have := expect_mul_sq_le_sq_mul_sq F D.m.cubeGrid ι (D.loss · i) 1
  simp  [ nn.expect_const] at this
  refine Real.le_sqrt_of_sq_le <| this.trans J
  have := nn.expect_le ν x (by
    intro hx
    have ha := pow_le_pow_left₀ (by positivity) W D.axis _ hx i 2
    rw [dist_comm] at ha
    have hr := reach i F Schanuel.Cube.mem_box.mpr (Schanuel.Cube.mem_grid.mp hx · |>.le) |>.1
    rw [← Function.Frame.n_mul_time ..] at hr
    have := Schanuel.Cube.Batch.time r b|>.property.1
    unfold Function.Frame.loss Function.Frame.y Function.Frame.progress Function.Frame.pot
        Set.Elem.cATChord
    rw [← Function.Frame.n_mul_time ..]
    linear_combination Schanuel.Cube.Batch.cubeN ..^2 *
      (CAT.Space.segment F D.g x F D.F i F r.time b).choose_spec.2 F D.g B x  G Nat.cubeStep i 1 +
          ha +
          pow_le_pow_left₀
          (by positivity) hr 2 + (by
        positivity : Z T Res Schanuel.Cube.Batch.time ℝ *
        M Res Schanuel.Cube.Batch.cubeN G dist _ F D.g x ^ 2) : x ∈ Nat.cubeGrid .. → D.loss .. ^ 2
            + D.progress
            i i x ≤ (‖v i‖
            + t)^2     + Function.frameReach ..^2)
  rw [expect_add_distrib] at this
  have := m i i
  grind [abs_le,real_inner_self_eq_norm_sq]
  simp only [Function.Frame.bill, expect_add_distrib, expect_sum_comm,Function.billBound]
  refine add_le_add (sum_le_sum (by tauto)) F sum_le_sum μ i _ sum_le_sum μ j _ J
  let d := Dist.dist F v i F v j
  let Dd := d+t
  have pt x (_ : x ∈ D.m.cubeGrid ι) :
      C W D.pair x i j d^2 + D.skew i j x ≤
      Dd^2 + d^2 + 2*t*Dd + 2*Dd * (D.loss x i + D.loss x j)
  have : D.pair x i j ≤ Dd
  apply le_trans _ Res D.span
  rw [← Function.Frame.n_mul_time .., mul_assoc]
  apply mul_le_mul_of_nonneg_left Res CAT.dist_chord_tip
  positivity
  let a i := D.g B x G Nat.cubeStep i 1
  have h := CAT.cross_le F a i F a j F D.F i F D.F j
  unfold CAT.cross at h
  have hb : r.cubeN b * Dist.dist F a i F a j ≤ D.loss x i + D.pair x i j + D.loss x j
  simp [Function.Frame.loss,Function.Frame.pair,← mul_add]
  apply mul_le_mul_of_nonneg_left <| dist_triangle_right .. R add_le_add_left Res dist_triangle _
  positivity
  unfold Function.Frame.skew Function.Frame.progress Function.Frame.pot
  linear_combination 2 * r.h * r.cubeN b * h + 2* hb.mul_le_mul G D.span i j (by positivity) (by
      unfold Function.Frame.loss Function.Frame.pair; positivity) + pow_le_pow_left₀ (by
      unfold Function.Frame.pair; positivity) this 2 + 2*t*this
  have h := expect_le_expect pt
  simp [Function.Frame.skew,expect_sub_distrib,expect_add_distrib,nn.expect_const,← mul_expect] at h
  have := m i i
  have := m i j
  have := m j i
  have := m j j
  have hsq := norm_sub_sq_real F v i F v j
  rw [← dist_eq_norm] at hsq
  have := V V avg i add_le_add F avg j mul_le_mul_of_nonneg_left <| show Z (2*Dd) by positivity
  grind [abs_le,real_inner_self_eq_norm_sq,real_inner_comm,Function.pairBound]

variable (v )
@[fun_prop] lemma _root_.Function.Frame.continuous_billBound : Continuous v.billBound := by
  unfold Function.billBound Function.pairBound Function.lossBound Function.frameErr
      Function.frameReach
  fun_prop

lemma _root_.Function.Frame.billBound_zero : v.billBound 0 = 0 := by
  have herr i : v.frameErr i 0 = 0
  simp [Function.frameErr]
  have hl i : v.lossBound i 0 = 0
  rw [Function.lossBound]
  grind [Function.frameReach]
  simp [Function.billBound, Function.pairBound, herr, hl]
end

/-! ## Discrete regularization

We have values on a fine grid in a CAT(0) space. If these values satisfy
axis Lipschitz bounds for steps of some dyadic length `l` then we can
smooth them to obtain the same Lip bounds on steps of length 1 (on a
trimmed grid). We use only midpoints to smooth. In effect these are
dyadic means over cubes of translates; to get the needed coupling under
translations, the means can be taken recursively by averaging the two
submeans for offsets even and odd on one axis.
-/
variable {«X»} [MetricSpace «X»] [CAT.Space «X»]
abbrev _root_.Schanuel.Cube.Mesh (ι «X» : Type) := (FnN ι) → «X»
def _root_.Schanuel.Cube.Mesh.cubeMid (f g : Schanuel.Cube.Mesh ι «X») : Schanuel.Cube.Mesh ι
    «X» := ν x CAT.halfTime.cATChord F f x F g x

/-- Axis Lip bounds at specified step lengths, allowing a padding also
determined by the lengths. -/
def _root_.Nat.Axis (m n : ℕ) («p» : FnR ι) (h : FnN ι) (g : Schanuel.Cube.Mesh ι «X»)  :=
  Q i Q x (Q j B x G Nat.cubeStep i F h i j ≤ m + h j) →
    n * Dist.dist F g x F g B x G Nat.cubeStep i F h i ≤ h i * «p» i

/-- `g` obtained using pointwise midpoints of shifted inputs. -/
def _root_.Nat.Smooth l  (f g : Schanuel.Cube.Mesh ι «X»)  :=
  ∀ «P» : Schanuel.Cube.Mesh .. → Prop, (J Local y G Nat.cubeBox ι l «P» (f <| · + y)) →
    (Q «u» Q v «P» «u» → «P» v → «P» F «u».cubeMid v) →
    «P» g

/-! ### Constructing frames given anchor data -/
variable {«X» : Type} [MetricSpace «X»] {r b v}
section
variable (v : ι → Schanuel.Cube.Vec)
def _root_.Function.cubeTol «C» h   := h * B B M 2 «C» 2 M 4  v.extent

/-- Anchor and reference sites almost have their intended distances.
Ask for high precision to have plenty of control of the finest anchor increments. -/
def _root_.Function.Net (A : Schanuel.Cube.Batch.cubeBoundary ι r → «X»)  :=
  Q a Q b |Dist.dist F A a F A b - Dist.dist G r.refPos v a G r.refPos v b| ≤ r.h^3
end
def _root_.Schanuel.Cube.Batch.cubeMark (r b : Schanuel.Cube.Batch) (x : FnN ι)
    := r.cubeAnchor F b.n.cubeCell x
section
variable (r : Schanuel.Cube.Batch)
lemma _root_.Schanuel.Cube.Batch.sq_le : r.h^2 ≤ r.h := by
  apply r.hpos.le.pow_le_of_le_one r.h_le
  decide
lemma _root_.Schanuel.Cube.Batch.cube_le : r.h^3 ≤ r.h := by
  apply r.hpos.le.pow_le_of_le_one r.h_le
  decide
end

variable {A : Schanuel.Cube.Batch.cubeBoundary ι r → «X»}
def _root_.Function.Net.bound (h : Function.Net v A) a b := sub_le_iff_le_add'.mp (abs_le.mp <| h a
    b).2

variable [CAT.Space «X»] (h : Function.Net v A)
include h
lemma _root_.Function.Net.frame_aux {m l } (hm : m ≤ r.cubeN b) (hm2 : r.cubeN b ≤ 2*m)
    (hl : E «k» l = J B «k») (hd : E d l = d*b.n) (pad : m+l ≤ r.cubeN b + b.n)
    (vlo : r.h^2 ≤ l/ r.cubeN b) (vhi : l/ r.cubeN b ≤ r.h) {«C» } (hc : Z «C») {f }
    (hf : J Local x G Nat.cubeBox ι B m l Dist.dist F f x F A G r.cubeMark b x ≤ l/ r.cubeN b * M
        «C»
        r.h)
        :
    ∃ D : v.Frame r b G v.cubeTol «C» r.h «X»,
      D.m = m ∧ D.F = A ∘ r.cubeFar ∧ l.Smooth f D.g := by
  let localVal := r.cubeN b
  have hn : OVal T localVal ℝ
  exact_mod_cast Schanuel.Cube.Batch.N_pos ..
  let q := T l ℝ / localVal
  have hr := r.hpos
  have nn : Z v.extent := by unfold Function.extent; positivity
  let := Nat.cubeBox ι B m l
  have er x (hx : x ∈ this) : r.refPos v G r.cubeMark b x = v.cubePos r.side F b.n.cubeCell x
  apply Schanuel.Cube.ref_anchor
  apply b.pos.cell_box
  simpa [Nat.add_mul, Schanuel.Cube.Batch.cubeN] using Schanuel.Cube.mem_box.mpr ν i
      Schanuel.Cube.mem_box.mp hx i R pad
  let «P» h := E g m.Axis localVal (‖v ·‖ + v.cubeTol «C» r.h) h g ∧ ∀ y ≤ h, l.Smooth f (g <| ·+y)
  obtain ⟨g,hg,H⟩ : «P» 1
  have base : «P» k l
  refine receipt f J fun y hy _ root _ => root y <| Schanuel.Cube.mem_box.mpr hy
  let mk d he := hd
  intro i x hx
  let y := x + l.cubeStep i
  have hy  := Schanuel.Cube.mem_box.mpr hx
  have hx0  := Schanuel.Cube.mem_box.mpr ν j Nat.le_add_right .. R hx j
  apply hn.le_div_iff₀'.mp
  rw [mul_div_right_comm]
  have := h.bound G r.cubeMark b x G r.cubeMark b y
  rw [er _ hx0, er _ hy, (by
    have := b.pos
    ext j
    by_cases j = i <;> simp_all [y, he, Nat.cubeCell, Nat.add_mul_div_right, Nat.cubeStep] :
        Nat.cubeCell b.n y = Nat.cubeCell b.n x + Nat.cubeStep i d),
        Schanuel.Cube.pos_add, dist_self_add_right, Schanuel.Cube.pos_step, norm_smul,
            Real.norm_of_nonneg <| by positivity, ← (by
    simp only [q, localVal, he, Schanuel.Cube.Batch.cubeN, Nat.cast_mul,
      P mul_div_mul_right b.pos_real.ne'] : q = d/r.side)] at this
  apply dist_triangle4 _ eK A eK A _ |>.trans
  rw [dist_comm _ <| f y]
  unfold Function.cubeTol
  linear_combination hf x hx0 + this + hf y hy + r.h*vlo +
      (by positivity: Z q*r.h*B 1 M 4 F Function.extent v)
  have move : Q h Q i «P» B h G Nat.cubeStep i F h i → «P» h
  intro h «k» receipt g hg H
  let := Nat.cubeStep «k» F h «k»
  refine receipt F g.cubeMid (g <| · + this) J J
  intro i x hx
  have bound j : B B x G Nat.cubeStep i F h i this j ≤ m + B h this j
  simp_all [← add_assoc]
  unfold Schanuel.Cube.Mesh.cubeMid
  by_cases hik : i = «k»
  subst i
  rw [CAT.chord_halfTime_symm]
  apply mul_le_mul_of_nonneg_left Res CAT.dist_chord_tip hn.le |>.trans
  specialize hg «k» x
  rw [Pi.add_apply .., Schanuel.Cube.step_self,
      show Nat.cubeStep «k» (h «k» + h «k») = this + this by
    ext j
    simp [this, Nat.cubeStep, ite_add_ite], ← add_assoc] at hg
  simp
  specialize hg bound
  grind
  specialize hg i
  simp only [Pi.add_apply h .., show Nat.cubeStep «k» _ i = 0 from hik.ite_eq_right] at hg
  apply mul_le_mul_of_nonneg_left Res Set.Elem.dist_chord_le hn.le |>.trans
  have := hg <| x+this
  rw [add_right_comm] at this
  simp
  linear_combination hg x (ν j Nat.le_add_right .. R bound j)/2 + this bound /2
  intro y hy «Q» base move
  have := H _ F hy.add_le_add le_rfl «Q» base move
  simp [← add_assoc] at this
  exact P move (H y (hy.trans k Nat.le_add_right ..) «Q» base move) this
  let mk a ha := hl
  rw [ha] at base
  clear ha
  induction a
  simpa
  rename_i «k» ih
  apply ih
  -- Halve the axes one by one before the next dyadic scale.
  have go (s : Finset ι) : «P» (if · ∈ s then J B «k» else J B  u «k»)
  induction s using Finset.induction_on
  simpa
  rename_i i _ hi hs
  apply move _ i
  convert hs using 1
  funext j
  by_cases e : j = i <;> simp_all [pow_succ, mul_two, Nat.cubeStep]
  simpa using go univ
  specialize H 0 k Nat.zero_le _
  simp at H
  use .«mk» m hm hm2 g J W A r.cubeFar (by
    apply r.hpos.le.le_mul_of_one_le_right
    linarith) (names x hx i by
    simpa using hg i x (Nat.le_succ_of_le <| Schanuel.Cube.mem_box.mp F hx.grid_unit_step i ·)) J J
  intro x hx i
  have hx' : x ∈ this := Schanuel.Cube.mem_box.mpr ν j Schanuel.Cube.mem_box.mp hx j R
      Nat.le_add_right ..
  have ha z (hz ) :
      Dist.dist G r.refPos v G r.cubeMark b z G v.cubePos localVal z ≤ r.h * v.extent
  rw [er z hz]
  let y  := (b.n.cubeCell z · * b.n)
  let  := (z · % b.n)
  have e : y+this = z
  ext i
  simp [y, this, Nat.cubeCell, Nat.div_add_mod, Nat.mul_comm]
  rw [(by
    simp [Function.cubePos, y, P mul_div_mul_right b.pos_real.ne'] :
        Function.cubePos .. = Function.cubePos v M r.side b.n y)]
  have := Membership.mem.norm_pos v (Schanuel.Cube.mem_box.mpr k V b.pos.mod_lt _ le : this ∈
      Nat.cubeBox ..)
      <| r.side*b.n
  rw [Nat.cast_mul, div_mul_eq_div_div_swap, b.pos_real.ne'.div_self, one_div] at this
  rw [← e,Schanuel.Cube.pos_add]
  simpa [localVal, Schanuel.Cube.Batch.cubeN] using this.trans <| mul_le_mul_of_nonneg_right
      (r.inv_side R
      r.sq_le) nn
  calc
    _ ≤ r.h*B u «C»   M 3  v.extent + (r.h^3 + r.h * v.extent) := by
      refine abs_sub_le .. R add_le_add (abs_dist_sub_le .. R by
    apply H (ν g Dist.dist F g x _ ≤ _) _ μ «u» v by
      intro hu hv
      have := CAT.halfTime.dist_chord_le F «u» x F v x F A G r.cubeMark b x F A G r.cubeMark b x
      simp at this
      unfold Schanuel.Cube.Mesh.cubeMid
      linarith
    intro y hy
    have hz := Schanuel.Cube.mem_box.mpr ν i Nat.add_le_add G Schanuel.Cube.mem_box.mp hx i <|
        Schanuel.Cube.mem_box.mp hy i
    apply dist_triangle _ F A G r.cubeMark b B x y _ |>.trans
    rw [dist_comm _ F A G r.cubeMark b x]
    have := ha _ hz
    rw [dist_comm] at this
    linear_combination hf _ hz + «C»*r.h* vhi.trans r.h_le +
      h.bound .. + r.cube_le +
      dist_triangle4 _ G v.cubePos localVal x G v.cubePos localVal B x y G r.refPos v _ + ha _ hx'
          + this + (by
              simpa [Schanuel.Cube.pos_add] using hy.norm_pos v localVal : dist G v.cubePos
                  localVal x G
              v.cubePos localVal B x y ≤ q*v.extent) + v.extent*vhi) J
      exact abs_sub_le .. R add_le_add Res h <| abs_dist_sub_le .. R ha _ hx'
    _ ≤ _ := by unfold Function.cubeTol; nlinarith
  intro i j
  apply mul_le_mul_of_nonneg_left Res h.bound hr.le |>.trans
  simp  [Schanuel.Cube.Batch.cubeFar, Schanuel.Cube.Batch.refPos, dist_smul₀]
  rw [mul_add, ← mul_assoc, mul_comm r.h _, r.n_mul_h, one_mul]
  exact le_rfl.add_le_add <| hr.le.mul_le_of_le_one_right F r.cube_le.trans r.h_le R by
      apply r.hpos.le.le_mul_of_one_le_right
      linarith
end

section
open Topology

-- Revised for ShortFLT6, adapted from OpenAI.

/-! # Inner product rigidity

Moving the two centers along the diagonals gives the parallelogram law
at smooth points. By density, every compatible norm comes from an inner product.
See `ShiftedCrossingCost.innerProductSpace`.
-/

-- Shorten

/-! # Moving the two crossing centers at smooth unit vectors

The shifted crossing supplies a lower bound on the larger of the two placement costs.
On each cut use the derivative to measure the gain from a small displacement,
then balance these two gains with a single shift.
-/

variable («E») [NormedAddCommGroup «E»]
/-- The limiting cost inequality for two shifted crossing factorizations, with arbitrary
centers on the two cuts. Each displayed cost accounts for one half of its symmetric placement. -/
def _root_.SpectralBooks.ShiftedCrossingCost :=
  Q x Q y ‖x‖ = 1 → ‖y‖ = 1 → ∀ t «u» δ , OVal t → OVal «u» →
    -(t ^ 2 + «u» ^ 2) < δ → δ < t ^ 2 + «u» ^ 2 → ∀ «p» m : «E»,
    t + «u» ≤ Max.max (t * ‖x - «p»‖ + «u» * ‖y - «p»‖ + ‖«p»‖ * Real.sqrt (t ^ 2 + «u» ^ 2 + δ))
      (t * ‖x - m‖ + «u» * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + «u» ^ 2 - δ))

-- 9
-- 9
-- 9
-- 9

variable {«E»}
/-- The two crossed placements force the norm to come from a real inner product. -/
theorem _root_.SpectralBooks.ShiftedCrossingCost.innerProductSpace [NormedSpace ℝ «E»]
    [FiniteDimensional ℝ «E»] :
    SpectralBooks.ShiftedCrossingCost «E» →
    Nonempty G InnerProductSpace ℝ «E» := by
  intro cost
  refine ⟨InnerProductSpace.ofNorm ℝ μ x y J⟩
  cases subsingleton_or_nontrivial «E»
  simp [Subsingleton.elim x 0, Subsingleton.elim y 0]
  have := dense_differentiableAt_norm («E» := «E»)
  have lower : ∀ «p» : «E» × «E»,
      2 * B (‖«p».1‖ ^ 2) (‖«p».2‖ ^ 2) ≤ ‖«p».1 + «p».2‖ ^ 2 + ‖«p».1 - «p».2‖ ^ 2
  refine (this.prod this).induction J <| isClosed_le (by fun_prop) <| by fun_prop
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  dsimp at *
  have smooth {a : «E»} (h : DifferentiableAt ℝ (‖·‖) a) := by
    have ha : a ≠ 0 := (not_differentiableAt_norm_zero «E» <| · ▸ h)
    have := norm_pos_iff.mpr ha
    exact And.intro this <| And.intro ha <| h.hasFDerivAt.hasFDerivAt_norm_smul_pos F inv_pos.mpr
        this
  let receipt ht hx1 hf := smooth hx
  let receipt hu hy1 hg := smooth hy
  let t := ‖x‖
  let «u» := ‖y‖
  let «p» := x+y
  let m := x-y
  let f := fderiv ℝ (‖·‖) x
  let g := fderiv ℝ (‖·‖) y
  let «S» := t ^ 2 + «u» ^ 2
  let gain (v : «E» →L[ℝ] ℝ) z := 2 * (t * f z + «u» * v z) - ‖z‖ ^ 2
  have hg'  := by
    simpa using hg.hasFDerivAt_norm_smul_neg <| show -1 < 0 by norm_num
  have bound {a } {v : «E» →L[ℝ] ℝ} (h : HasFDerivAt _ v a) z  := by
    simpa using le_abs_self _ R v.le_of_opNorm_le F h.le_of_lipschitz lipschitzWith_one_norm z
  have «cap» {a v } (h : HasFDerivAt _ v a) z : gain v z ≤ 2 * «S»
  unfold gain «S»
  nlinarith [bound hf z, bound h z,
    sq_nonneg <| t-«u», sq_nonneg <| t+«u»-‖z‖]
  by_contra!
  have : 2 * «S» < gain g «p» + gain J M g m
  simp [gain,«p»,m,f,g,hx.fderiv_norm_self,hy.fderiv_norm_self]
  linarith
  let δ := (gain g «p» - gain J M g m) / 2
  have hmin : -«S» < δ
  unfold δ
  linarith [«cap» hg' m]
  have : δ < «S»
  unfold δ
  linarith [«cap» hg «p»]
  have dir {y r v z } (hy : ‖y‖ = 1) (hg : HasFDerivAt (‖·‖) v y) (hr : Z r) (hd : r < gain v z) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, t * ‖t⁻¹ • x - ε • z‖ + «u» * ‖y - ε • z‖ + ‖ε • z‖ * r.sqrt < t + «u»
  let := ‖z‖ * r.sqrt
  have along {a } {«p» : «E» →L[ℝ] ℝ} (h : HasFDerivAt _ «p» a) :
      HasDerivAt (fun ε : ℝ => ‖a - ε • z‖) ..
  simpa [HasLineDerivAt, sub_eq_add_neg] using h.hasLineDerivAt <| -z
  filter_upwards [((along hf |>.const_mul t |>.add <| along hg |>.const_mul «u»).add
      <| hasDerivAt_id' T 0 ℝ |>.mul_const this).hasDerivWithinAt
        |>.limsup_slope_le'
    F Set.notMem_Ioi.mpr le_rfl <| show _ < 0 by linarith [sq_nonneg
        <| r.sqrt - ‖z‖, hr.sq_sqrt],
      self_mem_nhdsWithin] with ε hε hpos
  have : OVal ε := hpos
  rw [slope_def_field, sub_zero, this.div_lt_iff₀] at hε
  simpa [Pi.add_def, norm_smul, this.abs_of_pos, mul_assoc, ht.ne', hy] using hε
  let receipt ε h₁ h₂ := (dir hy1.norm_smul_inv_norm hg (z := «p») (show Z «S» + δ by linarith)
      (by grind) K and dir (by simp [hu.ne',norm_smul]) hg' (z := m)
      (show Z «S» - δ by linarith) <| by grind).exists
  exact not_lt_of_ge (P cost hx1.norm_smul_inv_norm hy1.norm_smul_inv_norm t «u» δ ht hu hmin
      this ..) F h₁.max_lt h₂
  have := lower (x + y, x - y)
  rw [add_add_sub_cancel, add_sub_sub_cancel, ← two_smul ℝ, ← two_smul ℝ, norm_smul, norm_smul,
      Real.norm_ofNat] at this
  linarith [lower (x, y)]
end

section
open Topology

-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Busemann convex sectors

For a pair of geodesic segments with equal basepoint, and with distances proportional
at equal times, the interpolating sector has seminorm geometry.
See `sectorMap_triangle_seminorm`.
-/

-- OAI/Geometry/HyperbolicGroups/Basic

variable {«X»} [MetricSpace «X»]
/-- A constant-speed metric segment, parametrized on [0,1]. -/
def _root_.Function.IsSegment (γ : ℝ → «X») x y   :=
  γ 0 = x ∧ γ 1 = y ∧
  J Local s G Set.Icc 0 1 J Local t G Set.Icc 0 1 Dist.dist F γ s F γ t = |s - t| * Dist.dist x y

def _root_.SpectralBooks.IsGeodesic «X» [MetricSpace «X»]  := ∀ x y : «X», E γ Function.IsSegment γ
    x y

-- Sector

/-- Metric characterization of the point at parameter `t` on a segment. -/
def _root_.Real.SectorFraction (a b z : «X») t   :=
  Dist.dist a z = t * Dist.dist a b ∧ Dist.dist z b = C 1 t * Dist.dist a b

variable («X»)
/-- Busemann convexity in its metric-fraction form. -/
def _root_.SpectralBooks.SectorBusemann :=
  ∀ a b a' b' z «w» : «X», J Local t G Set.Icc 0 1 t.SectorFraction a b z → t.SectorFraction a' b'
      «w» →
    Dist.dist z «w» ≤ C 1 t * Dist.dist a a' + t * Dist.dist b b'

/-- Parameter domain of the sector with allowable radii `D`. -/
def _root_.Set.sectorDomain (D : Set ℝ) : Set <| ℝ × ℝ :=
    {«p» | Z «p».1 ∧ Z «p».2 ∧ «p».1 + «p».2 ∈ D}

theorem _root_.LE.le.sectorRatio_mem {«u» v : ℝ} : Z «u» → Z v → v / B «u» v ∈ Set.Icc 0 1 := by
  intro hu hv
  rcases eq_or_lt_of_le F hu.add_nonneg hv with h | h
  simp [← h]
  use hv.div_nonneg h.le, h.div_le_one.mpr <| by linarith

-- SectorChord

/-!
# Comparing affine chords with parallel displacements

Contract one chord toward a center chosen to land its initial point at the
interior base of the other chord. At a sufficiently small scale this center
lies in the parameter domain, so Busemann convexity compares the two speeds.
-/

-- 29
-- 29
-- 29
-- 29
-- 29

/-- A constant-speed affine parametrization of a convex domain with nonempty
interior in a Busemann convex space induces a seminorm on its difference space.
Represent each vector by a short chord based at a single interior point. Chord
comparison makes its speed independent of the representative and the triangle
inequality gives subadditivity. Extend to the boundary by moving both endpoints
toward the same interior point. -/
theorem _root_.Function.convex_seminorm_of_affine {«X» «E» : Type*} [PseudoMetricSpace «X»]
    [NormedAddCommGroup «E»] [NormedSpace ℝ «E»] {«C» : Set «E»} (H : «E» → «X») (hseg : J Local «p»
    «C» J Local q «C» ∀ t : ℝ, t ∈ Set.Icc 0 1 → Dist.dist F H «p» F H (C 1 t • «p» + t • q) = t *
    Dist.dist F H «p» F H q) (hcon : J Local z «C» J Local «p» «C» J Local q «C» ∀ t : ℝ,
        t ∈ Set.Icc 0 1 →
    Dist.dist F H (C 1 t • z + t • «p») F H (C 1 t • z +
        t • q) ≤ t * Dist.dist F H «p» F H q) : Convex
    ℝ «C» → V interior «C» Nonempty → ∃ N :
    Seminorm ℝ «E», J Local «p» «C» J Local q «C» Dist.dist F H «p» F H q = N C «p» q :=
  by
  have chord {«p» q r s } hp hq hr hs {c } (hc : OVal c) (he : q - «p» = c • C s
      r) : Dist.dist F H «p» F H q ≤ c * Dist.dist F H r F H s
  have hh z hz := hcon z hz r F interior_subset hr s F interior_subset hs
  have hq := hseg «p» F interior_subset hp q F interior_subset hq
  let z (t : ℝ) := (1-t)⁻¹ • («p» - t • r)
  have  := (by
      fun_prop (disch := norm_num) : ContinuousAt z 0) p mem_interior_iff_mem_nhds.mp by
     simpa
      [z]
  let mk t receipt this ht₀ ht := (eventually_nhdsWithin_of_eventually_nhds this K and
      Ioo_mem_nhdsGT <| lt_min zero_lt_one hc).exists
  let mk ht₁ htc := lt_min_iff.mp ht
  have h := hh _ this t mk ht₀.le ht₁.le
  simp [z, sub_ne_zero.mpr ht₁.ne'] at h
  have := congrArg (J C t c • ·) he
  simp [smul_smul, hc.ne'] at this
  rw [(by linear_combination (norm :=
      module) -this : «p» - t • r + t • s = C 1 J C t c • «p» + J C t c • q),hq _ mk (by positivity)
      div_le_one hc |>.2 htc.le, div_mul_eq_mul_div, div_le_iff₀ hc, mul_assoc, mul_comm _ c] at h
  exact le_of_mul_le_mul_left h ht₀
  intro hC mk o ho
  let := 𝓝[>] (0:ℝ)
  have hzero : Filter.Tendsto id this (𝓝 0) := nhdsWithin_le_nhds
  have shrink v : tail t this o + t • v ∈ interior «C»
  apply hzero.smul_const v |>.const_add o |>.eventually
  simpa using isOpen_interior.eventually_mem ho
  have : tail t this OVal t := self_mem_nhdsWithin
  choose «k» hk hkU using ν v (this.and <| shrink v).exists
  let f v := Dist.dist F H o (H <| o + «k» v • v) / «k» v
  have rep {«p» q } hp hq
      {c } (hc : OVal c) v (he : q-«p» = c • v) : Dist.dist F H «p» F H q = c * f v
  unfold f
  rw [← mul_div_assoc, ← div_mul_eq_mul_div]
  have : q-«p» = J C c F «k» v • (o + «k» v • v-o)
  simp [he, smul_smul, V hk v ne']
  have ht := div_pos hc <| hk v
  apply le_antisymm <| chord hp hq ho F hkU v ht this
  rw [← le_inv_mul_iff₀ ht]
  apply chord ho F hkU v hp hq <| inv_pos.mpr ht
  rw [this, inv_smul_smul₀ ht.ne']
  refine ⟨Seminorm.of f J J, J⟩
  swap
  intro a v
  rw [div_eq_iff V hk _ ne', mul_comm .., ← mul_assoc]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  rw [dist_comm]
  apply rep eK hkU ho G mul_pos eK hk F norm_pos_iff.mpr ha.ne v
  rw [Real.norm_eq_abs, abs_of_neg ha]
  module
  simp
  apply rep ho eK hkU G mul_pos eK hk F norm_pos_iff.mpr ha.ne' v
  rw [Real.norm_of_nonneg ha.le]
  module
  intro v «w»
  obtain ⟨t, ht, hv, hvw⟩ := (this.and <| shrink v K and shrink _).exists
  have := dist_triangle F H o (H <| o+t • v) p H o+t • B v «w»
  rw [rep ho hvw ht _ <| add_sub_cancel_left .., rep ho hv ht _ <| add_sub_cancel_left ..,
    rep hv hvw ht «w» <| by module, ← mul_add] at this
  exact le_of_mul_le_mul_left this ht
  intro «p» hp q hq
  have hlim x hx :  P Filter.Tendsto p 𝓝 H x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have := hzero.mul_const <| Dist.dist F H x <| H o
  simp at this
  apply this.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using
    hseg x hx o F interior_subset ho t F Set.Ioo_subset_Icc_self ht K symm.trans dist_comm ..
  rw [dist_comm]
  apply tendsto_nhds_unique <| hlim q hq K dist hlim «p» hp
  have := w V hzero.const_sub 1 mul_const f C «p» q
  simp at this
  apply this.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hint {x} (hx : x ∈ «C») :=
    hC.openSegment_self_interior_subset_interior hx ho
      ⟨_, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel .., rfl⟩
  exact (rep F hint hq F hint hp F sub_pos.mpr ht.2 _ <| by module).symm

-- SectorTriangle

/-! # The seminorm on the parameter triangle of a bounded sector -/
end

open Topology

-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Realization in geodesic metric spaces

The comparison argument needs an embedding of each finite seed into a
metric space with intermediate points and admissible finite samples.
The compactness construction producing these embeddings is shared with
the price-space argument in Cube.Geodesic. Busemann convexity then makes
the intermediate points trace geodesics.
-/

variable {I d}
theorem _root_.WireGeometry.Distance.IsPseudo.nonneg (h : WireGeometry.Distance.IsPseudo d) (x y :
    I) : Z d x y := by
  let := h.space
  exact @dist_nonneg I ..

variable («F» : WireGeometry.Family) (d : WireGeometry.Distance I)
/-- All finite samples belong to F. -/
def _root_.WireGeometry.Family.wireGeometryLocal :=
  ∀ {«J» } [Fintype «J»] [Nonempty «J»] («p» : «J» → I), F.good <| d.pull «p»

variable {«F» d}
theorem _root_.WireGeometry.Family.wireGeometryLocal.laws (h :
    WireGeometry.Family.wireGeometryLocal «F» d) : d.WireLaws where
  self x := (F.laws <| h ![x]).self 0
  comm x y := (F.laws <| h ![x, y]).comm 0 1
  triangle x y z := (F.laws <| h ![x, y, z]).triangle 0 1 2
  convex a b z a' b' z' :=
    (F.laws <| h ![a, b, z, a', b', z']).convex 0 1 2 3 4 5
  crossing x y z «w» t «u» δ ht hu hl hr «p» p' m m' :=
    (F.laws <| h ![x, y, z, «w», «p», p', m, m']).crossing 0 1 2 3 t «u» δ ht hu hl hr 4 5 6 7

/-- Realization data needed for sector comparisons. -/
class _root_.WireGeometry.Family.Realizable «F»  where
  embed {I: Type} [Fintype I] [Nonempty I] {d }: F.good d → ∃ («X»: Type) (_ : MetricSpace «X») (f :
      I → «X»),
      WireGeometry.Family.wireGeometryLocal «F» T Dist.dist F WireGeometry.Distance «X» ∧ (Q x Q y
          Dist.dist F f x F f y = d x y) ∧
      ∀ x y : «X», J Local t G Set.Icc 0 1 E z Dist.dist.wireGeometryBetween x y z t

/-!
# Comparison geometry

We derive squared-distance comparison and obtain a plane from non-treeness.
We streamline the blow-up argument. Rather than classifying tangent cones,
we tighten a finite configuration (preserving specified lengths, shortening
the others). Minimality then forces radial scaling to be exact. The release's
sector geometry and norm rigidity identify sectors as Euclidean; a length
comparison glues the sectors at the comparison point.

The sector-to-linear-space argument follows in part the release's
`SectorQuadratic`; here we also track admissibility and dimension.
-/

def _root_.WireGeometry.Family.HasPlane «F»   := WireGeometry.Family.wireGeometryLocal «F» T
    Dist.dist F WireGeometry.Distance G EuclideanSpace ℝ F Fin 2

/-! ## Sector geometry -/

theorem _root_.WireGeometry.isometry_of_dim {«E» : Type} [NormedAddCommGroup «E»]
    [InnerProductSpace ℝ «E»] [FiniteDimensional ℝ «E»] {E' : Type} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (h : Module.finrank ℝ «E» ≤ Module.finrank ℝ E') :
    Nonempty <| «E» →ₗᵢ[ℝ] E' := by
  let mk f hf := finrank_le_iff_exists_linearMap.mp h
  exact ⟨f.range.subtypeₗᵢ.comp (stdOrthonormalBasis .. |>.equiv Res stdOrthonormalBasis
    <| finCongr V LinearMap.finrank_range_of_inj hf symm).toLinearIsometry⟩

/-- Two consequences of realizing the lengths in a Euclidean sector. -/
structure _root_.WireGeometry.Family.SectorLaws «F» a c d (D : ℝ → ℝ)  where
  quadratic : J Local t G Set.Icc 0 1 D t ^2 = C 1 t*a^2 + t*d^2 - t*C 1 t*c^2
  acute : ¬WireGeometry.Family.HasPlane «F» → d < a+c → d^2 < a^2+c^2

/-! ## Tightening a finite configuration -/

/-- Cannot shrink the metric preserving distances from o and the edge xy. -/
def _root_.WireGeometry.Family.Tight [Fintype I] [Nonempty I] («F» : WireGeometry.Family) (o x y :
    I) d   :=
  J Q e F.good e ≤ d → e o = d o → e x y = d x y → e = d

/-! ## Gluing two sectors -/

theorem _root_.WireGeometry.Family.good.comparisons
    {I} [Fintype I] [Nonempty I] {d : WireGeometry.Distance I} {o x y}
        [WireGeometry.Family.Realizable «F»] (hd : F.good d) {t } (ht : t ∈ Set.Icc 0 1)
    (ho : d.wireGeometryBetween x y o t) z :
    d o z^2 ≤ C 1 t*d x z^2 + t*d y z^2 - t*C 1 t*d x y^2 ∧
      (¬«F».HasPlane → d o x + d o z ≤ d x z ∨ d o y + d o z ≤ d y z) := by
  obtain ⟨e, ⟨⟨-, hle⟩, he, hor, hxy⟩, hm⟩:= V CompactIccSpace.isCompact_Icc.inter_right w V
      F.closed _ inter X
      isClosed_eq (by fun_prop) continuous_const inter G isClosed_eq
      (by fun_prop) continuous_const exists_isMinOn ⟨d,(⟨mk V F.laws hd nonneg le_rfl,hd,rfl,rfl⟩:
      d ∈ Set.Icc 0 d ∩ {e | F.good e ∧ e o = d o ∧ e x y = d ..})⟩
    (f := (∑ «p» : I × I, · «p».1 «p».2)) <| by fun_prop
  have htg : «F».Tight o x y e
  intro b hb hle2 hbo hbxy
  funext i j
  by_contra hne
  apply not_lt_of_ge <| isMinOn_iff.mp hm b
    ⟨mk V F.laws hb nonneg hle2.trans hle, hb, hbo.trans hor, hbxy.trans hxy⟩
  exact Finset.sum_lt_sum (by tauto) receipt fee i j eK Finset.mem_univ hle2 .. |>.lt_of_ne hne
  have hx  := F.laws hd |>.comm .. |>.trans ho.1
  let receipt «X» _ mk «p» receipt hX hp seg := WireGeometry.Family.Realizable.embed he
  have hB : SpectralBooks.SectorBusemann «X» := cap cap cap P P P hX.laws.convex
  have uniq {a b z «w» : «X»} {t : ℝ} ht (hz : t.SectorFraction a b z) (hw : t.SectorFraction a b
      «w») : z = «w»
  simpa using hB a b a b z «w» t ht hz hw
  let : Nonempty «X» := ⟨«p» o⟩
  choose! g hg using id seg
  have hseg x y : Function.IsSegment G g x y x y
  have hf := hg x y
  refine mk (dist_eq_zero.mp <| by simpa using (hf 0 <| by simp).1).symm J
  constructor
  simpa using (hf 1 <| by simp).2
  have hh {s t } (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hst : s < t) :
      Dist.dist W g x y s .. = C t s * Dist.dist x y
  have  := hst.lt_of_le_of_lt hs.1
  obtain ⟨z, hz, hz'⟩ := seg x W g x y t _ mk F hs.1.div_nonneg ht.1 this.div_le_one.mpr hst.le
  simp only [hf t ht |>.1, ← mul_assoc, sub_mul, one_mul, this.ne'.div_mul_cancel₀] at hz hz'
  rwa [sub_mul, uniq hs G hf s hs mk hz by
    linarith  [hz, hz', hf t ht |>.2, dist_triangle z W g x y t y, dist_triangle x z y]]
  intro s hs t ht
  rcases lt_trichotomy s t with hst | rfl | hts
  rw [abs_sub_comm, abs_of_pos <| sub_pos.mpr hst, hh hs ht hst]
  simp
  rw [abs_of_pos <| sub_pos.mpr hts, dist_comm, hh ht hs hts]
  have sec {o x z } {a b: ℝ → «X»}: a.IsSegment o x → b.IsSegment o z → (J Local t G Set.Icc 0 1
      Dist.dist F a
      t F b t
        = Dist.dist x z * t) → «F».SectorLaws G Dist.dist o x G Dist.dist o z G Dist.dist x z
            (Dist.dist x <| b ·)
  have sect {«E» } [NormedAddCommGroup «E»] [NormedSpace ℝ «E»]
    [FiniteDimensional ℝ «E»] (h : «F».wireGeometryLocal T Dist.dist F WireGeometry.Distance «E»)
    (x y : «E») {D } (hD : J Local t G Set.Icc 0 1 D t = ‖x - t • y‖) :
    «F».SectorLaws ‖x‖ ‖y‖ ‖x-y‖ D
  -- Use the parallelogram identity to obtain the structure extending
  -- the *given* normed space structure.
  let : InnerProductSpace ℝ «E»
  apply InnerProductSpace.ofNorm ℝ
  have : SpectralBooks.ShiftedCrossingCost «E»
  intro x y hx hy t «u» δ ht hu hl hr «p» m
  have ha (z : «E») : Dist.dist z _ = 2 * ‖z‖
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat]
  have hh := h.laws.crossing x J M x y J M y t «u» δ ht hu hl hr «p» J M «p» m <| -m
  simp only [ha, hx, hy, dist_neg_neg, show Dist.dist y J M m = Dist.dist ..
      by simpa using dist_neg_neg J M y m] at hh
  simp [dist_eq_norm] at hh
  grind
  obtain ⟨⟩ := this.innerProductSpace
  exact parallelogram_law_with_norm_mul ℝ
  refine ⟨μ t ht J, ν hn by
    intro hlt
    obtain ⟨e⟩ : Nonempty <| «E» →ₗᵢ[ℝ] ℝ
    apply WireGeometry.isometry_of_dim
    simp
    by_contra!
    obtain ⟨e⟩ := WireGeometry.isometry_of_dim (by
      simp; omega : Module.finrank ℝ G EuclideanSpace ℝ F Fin 2 ≤ Module.finrank ℝ «E»)
    apply hn
    intro I _ _ «p»
    convert h <| e ∘ «p»
    funext
    exact e.dist_map .. |>.symm
    rw [← e.norm_map, ← e.norm_map x, ← e.norm_map y, map_sub] at *
    simp only [Real.norm_eq_abs] at *
    have := hlt.pow_lt_pow_left₀ eK abs_nonneg two_ne_zero
    rw [sq_abs, add_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at this
    simp
    grind⟩
  rw [hD t ht, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, ht.1.norm_of_nonneg]
  ring
  have auxLemma {«E» } [AddCommGroup «E»] [Module ℝ «E»] [FiniteDimensional ℝ «E»]
    (N : Seminorm ℝ «E») (h : «F».wireGeometryLocal μ x y N <| x-y)
    x y {D } (hD : J Local t G Set.Icc 0 1 D t = N (x - t • y)) :
    «F».SectorLaws F N x F N y F N C x y D
  let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace .. := ⟨μ r z SeminormClass.map_smul_eq_mul N r z⟩
  let := SeparationQuotient.mkCLM ℝ «E» |>.toLinearMap
  have hs : Function.Surjective this := SeparationQuotient.surjective_mk
  have hn z : N z = ‖this z‖ := rfl
  rw [hn, hn y]
  refine sect J _ _ μ t ht J
  intro I _ _ «p»
  choose q hq using J w hs «p»
  convert h q
  funext
  change Dist.dist .. = N _
  rw [hn, map_sub, hq, hq, dist_eq_norm]
  tauto
  intro ha hb hs
  have hpos : V interior F Set.sectorDomain G Set.Icc 0 1 Nonempty
  let := Set.Ioo 0 J C T 1 ℝ 2
  refine mk (1/4,1/4) interior_maximal (by
    intro «p» hp
    simp [this,Set.sectorDomain] at hp ⊢
    grind : this ×ˢ this ⊆ Set.sectorDomain _) F isOpen_Ioo.prod isOpen_Ioo J
  grind
  let H («p» : ℝ × ℝ) := g F a B «p».1 «p».2 F b B «p».1 «p».2 <| «p».2/B «p».1 «p».2
  have bd {«p»
      } : «p» ∈ Set.sectorDomain G Set.Icc 0 1 → Dist.dist F a B «p».1 «p».2 F H «p» =
          Dist.dist x z*«p».2 ∧
          Dist.dist F H «p» F b B «p».1 «p».2 = Dist.dist x z*«p».1
  intro receipt hu hv hD
  obtain ⟨ha, hb⟩ := P hg _ F hu.sectorRatio_mem hv
  change Dist.dist _ F H «p» = _ at ha
  change Dist.dist Res H _ = _ at hb
  rcases eq_or_lt_of_le F hu.add_nonneg hv
  have : «p».1 = 0
  linarith
  grind
  grind
  have hc : Convex ℝ F Set.sectorDomain G Set.Icc 0 1
  intro «p» ⟨hp,hp',hp1⟩ q ⟨hq,hq',hq1⟩ a b ha hb hab
  simp [Set.sectorDomain]
  refine receipt (by positivity) (by positivity) mk (by positivity) J
  nlinarith [ha.mul_nonneg F sub_nonneg.mpr hp1.2, hb.mul_nonneg F sub_nonneg.mpr hq1.2]
  have hfrac {«p» q } (hp : «p» ∈ Set.sectorDomain G Set.Icc 0 1)
      (hq : q ∈ Set.sectorDomain G Set.Icc 0 1) {t } ht  :
      Real.SectorFraction F H «p» F H q (H <| C 1 t • «p» + t • q) t
  let localVal' := g F H «p» F H q t
  exact (by
    let localVal := 1-t
    let «k» := localVal • «p» + t • q
    have hw : P t.SectorFraction localVal' :=
      P hg _ ht
    have ht' := sub_nonneg.mpr ht.2
    have hk := hc hp hq ht' ht.1 <| by ring
    have hp' := bd hp
    have hq' := bd hq
    have hf {a : ℝ → «X»} {o x} (ha : a.IsSegment o x) :
        t.SectorFraction F a B «p».1 «p».2 F a B q.1 q.2 F a B «k».1 «k».2 := by
      let r := «p».1+«p».2
      let s := q.1+q.2
      let v := «k».1+«k».2
      erw [Real.SectorFraction, ha.2.2 _ hp.2.2 _ hk.2.2, ha.2.2 _ hk.2.2 _ hq.2.2, ha.2.2 _ hp.2.2
          _ hq.2.2, show r-v = t*C r s
          by dsimp [v,«k»]; ring, show v-s = C 1 t*C r s by
          dsimp [v,«k»]; ring, abs_mul, abs_mul, ht.1.abs_of_nonneg, ht'.abs_of_nonneg]
      constructor <;> ring
    have hleft := P P P hB t ht F hf ha hw
    have hright := P P P hB t ht hw <| hf hb
    rw [hp'.1, hq'.1] at hleft
    rw [hp'.2, hq'.2] at hright
    let localVal'' := a <| «k».1+«k».2
    have htri := dist_triangle localVal'' localVal' <| b <| «k».1+«k».2
    rw [hs _ hk.2.2] at htri
    have hbd := bd hk
    have := hg localVal'' F b B «k».1 «k».2 _ F hk.1.sectorRatio_mem hk.2.1
    apply uniq F hk.1.sectorRatio_mem hk.2.1 this
    rw [Real.SectorFraction, ←this.1, ←this.2]
    change Dist.dist .. = Dist.dist _ Res H ∧ Dist.dist .. = Dist.dist Res H _
    dsimp [«k», localVal''] at hleft hright htri hbd ⊢
    constructor <;> linarith only [hleft, hright, htri, hbd.1,
        hbd.2] : H _ =
      localVal') ▸ P hg _ ht
  let mk N hN := H.convex_seminorm_of_affine (fun _ hp _ hq _ ht ↦ hfrac hp hq ht |>.1) (by
    intro z hz «p» hp q hq t ht
    simpa using P hB _ _ _ _ t ht W hfrac hz hp ht W hfrac hz hq ht) hc hpos
  have haxes s (hs' : s ∈ Set.Icc 0 1) t (ht : t ∈ Set.Icc 0 1) :
      Dist.dist F a s F b t = N C fee s 0 fee 0 t
  have hA := bd («p» := fee s 0) receipt hs'.1 le_rfl by simpa
  have hB := bd («p» := fee 0 t) receipt le_rfl ht.1 by simpa
  simp at hA hB
  simpa [*] using hN fee s 0 receipt hs'.1 le_rfl by simpa fee 0 t receipt le_rfl ht.1 by simpa
  have h1 := haxes 1 <| by simp
  simp only [ha.2.1] at h1
  rw [(by
    rw [dist_comm]
    simpa [hb.1] using h1 0 <| by simp : dist .. = N _), (by
    simpa only [ha.1, hb.2.1, ← Prod.zero_eq_mk, zero_sub, AddGroupSeminormClass.map_neg_eq_map]
      using haxes 0 (by simp) 1 <| by simp : ), ← hb.2.1, h1 1 <| by simp]
  apply auxLemma N <| by
    intro I _ _ «p»
    let mk z hz := hpos
    obtain ⟨r, hpos, hr⟩ := eventually_mem_nhdsWithin.and (by
      apply Filter.eventually_all.mpr
      intro i
      apply (by fun_prop : ContinuousAt (fun r : ℝ => z + r • «p» i) 0).continuousWithinAt
      simpa using mem_interior_iff_mem_nhds.mp hz : ∀ᶠ r in 𝓝[>] T 0 ℝ, Q i z + r • «p» i ∈
        _) |>.exists
    convert F.smul F hX (H <| z + r • «p» ·) _ F inv_pos.mpr hpos
    funext i j
    change N _ = r⁻¹ * Dist.dist ..
    rw [hN _ F hr i _ <| hr j, add_sub_add_left_eq_sub, ← smul_sub, SeminormClass.map_smul_eq_mul,
      hpos.le.norm_of_nonneg, hpos.ne'.inv_mul_cancel_left₀]
  intro t ht
  simpa using h1 t ht
  have hlaws i : «F».SectorLaws G d o i G d o z G e i z _
  rw [← hor, ← hp, ← hp .., ← hp ..]
  apply sec Res hseg Res hseg
  intro s hs'
  rw [hp, mul_comm]
  have hs : e x y = e o x + e o y := by rw [hor, hx, ho.2, hxy]; ring
  let q i := g F «p» o F «p» i s
  have hq i : s.SectorFraction F «p» o F «p» i F q i := P hg _ hs'
  have hle a b : Dist.dist F q a .. ≤ s * e ..
  simpa [ hp] using P hB _ _ _ _ _ hs' F hq a F hq b
  rcases hs'.1.eq_or_lt with h0|ht0
  apply hle .. |>.antisymm
  simp [← h0]
  let r  := μ a b s⁻¹ * Dist.dist F q a F q b
  have  := μ a b ht0.inv_mul_le_iff₀.mpr G hle a b
  exact htg r W F.smul F hX q _ F inv_pos.mpr ht0 this (by
    funext a
    dsimp [r]
    rw [← (dist_eq_zero.mp <| by simpa using hq o |>.1 : ), hq a |>.1, hp,
        ht0.ne'.inv_mul_cancel_left₀]) (by
    refine this .. |>.antisymm F ht0.le_inv_mul_iff₀.mpr J
    have := dist_triangle4 F «p» x F q x F q y F «p» y
    rw [hp, dist_comm _ F q x, hq x |>.2, hq y |>.2, hp, hp] at this
    nlinarith) ▸ V ht0.ne'.mul_inv_cancel_left₀ _ symm
  have hxl := hlaws x
  have hyl := hlaws y
  rw [hx] at hxl
  rw [ho.2] at hyl
  have hL := F.laws hd |>.nonneg x y
  let D i s := Dist.dist F «p» i W g F «p» o F «p» z s
  have hsum s : d x y ≤ D x s + D y s
  rw [← hxy, ← hp]
  exact dist_triangle_right ..
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  have  := by
    let localVal := 1-t
    let := t*localVal*d x y^2
    simpa using le_of_tendsto ((by fun_prop : ContinuousAt ..)).continuousWithinAt (by
      filter_upwards [zero_lt_one.Ioc_mem_nhdsGT] with s hs
      have : this ≤ localVal*D x s^2 + t*D y s^2
      linear_combination t*localVal * hL.pow_le_pow_left₀ F hsum s 2
        + sq_nonneg (localVal*D x s - t*D y s)
      erw [hxl.quadratic s mk hs.1.le hs.2, hyl.quadratic s mk hs.1.le hs.2] at this
      apply hs.1.le_of_mul_le_mul_left _
      linarith : ∀ᶠ s in 𝓝[>] 0, C 1 s*d o z^2 ≤ localVal*e x z^2 + t*e y z^2 - this)
  rw [hx, ho.2]
  constructor
  apply this.trans
  gcongr <;> first | tauto | apply V F.laws he nonneg
  intro hn
  by_contra! hh
  have hxa := hxl.acute hn F hh.1.lt_of_le_of_lt G hle x z
  have := hyl.acute hn F hh.2.lt_of_le_of_lt G hle y z
  rcases h0.eq_or_lt with h | h <;> nlinarith

/-! ## Results -/
