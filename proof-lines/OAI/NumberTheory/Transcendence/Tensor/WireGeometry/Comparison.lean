-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import FLT.Terms
noncomputable section
variable (I₁ : Type) {E' : Type}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
/-!# Geometry interface for finite wire metrics

Following the spectral geometry argument (shifted crossing and its
consequences) in *Euclidean geometry in the asymptotic spectrum of
tensors*. We use classes of finite distance matrices instead of spaces and
ultralimits. Here we need the plane arising from a non-tree wire metric.

See §2 of *Robust Euclidean tensor costs...* for context about the
ordinary and modular spectra.
-/
abbrev _root_.WireGeometry.Distance :=
  I₁ → FnR I₁
variable (d₁ : WireGeometry.Distance I₁) {I₁}
def _root_.WireGeometry.Distance.pull {J} :
    WireGeometry.Distance J → (I₁ → J) → WireGeometry.Distance I₁ := fun d f x y =>
  d (f x) <| f y
structure _root_.WireGeometry.Distance.IsPseudo where
  self : ∀ x, d₁ x x = 0
  comm : ∀ x y, d₁ x y = d₁ y x
  triangle : ∀ x y z, d₁ x z ≤ d₁ x y + d₁ y z
variable {d₁}
abbrev _root_.WireGeometry.Distance.IsPseudo.space (h : d₁.IsPseudo) : PseudoMetricSpace I₁
    where
  dist := d₁
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle
variable (d₁)
def _root_.Function.NonTree :=
  ∃ a b c e, Max.max (d₁ a c + d₁ b e) (d₁ a e + d₁ b c) < d₁ a b + d₁ c e
def _root_.Function.wireGeometryBetween a b z t :=
  d₁ a z = t * d₁ a b ∧ d₁ z b = (1 - t) * d₁ a b
structure _root_.Function.WireLaws extends d₁.IsPseudo where
  convex :
    ∀ a b z a' b' z',
      ∀ t ∈ Set.Icc 0 1,
        d₁.wireGeometryBetween a b z t →
          d₁.wireGeometryBetween a' b' z' t → d₁ z z' ≤ (1 - t) * d₁ a a' + t * d₁ b b'
  crossing :
    ∀ x y z w t u δ,
      0 < t →
        0 < u →
          -(t ^ 2 + u ^ 2) < δ →
            δ < t ^ 2 + u ^ 2 →
              ∀ p p' m m',
                t * d₁ x y + u * d₁ z w ≤
                  Max.max
                    (t * (d₁ x p + d₁ y p') + u * (d₁ z p + d₁ w p') +
                      Real.sqrt ((t ^ 2 + u ^ 2) + δ) * d₁ p p')
                    (t * (d₁ x m + d₁ y m') + u * (d₁ w m + d₁ z m') +
                      Real.sqrt ((t ^ 2 + u ^ 2) - δ) * d₁ m m')
structure _root_.WireGeometry.Family where
  good : ∀ {I} [Fintype I] [Nonempty I], WireGeometry.Distance I → Prop
  closed : ∀ I [Fintype I] [Nonempty I], IsClosed {d : WireGeometry.Distance I | good d}
  pull :
    ∀ {I J} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d},
      good d → ∀ f : I → J, good <| d.pull f
  smul :
    ∀ {I} [Fintype I] [Nonempty I] {d : WireGeometry.Distance I},
      good d → ∀ s : ℝ, 0 < s → good (s • d)
  insert :
    ∀ {I} [Fintype I] [Nonempty I] {d},
      good d →
        ∀ a b,
            ∀ t ∈ Set.Icc 0 1,
              ∃ d' : WireGeometry.Distance <| Option I,
                good d' ∧
                  d'.pull Option.some = d ∧
                    d'.wireGeometryBetween (Option.some a) (Option.some b) Option.none t
  laws : ∀ {I} [Fintype I] [Nonempty I] {d : WireGeometry.Distance I}, good d → d.WireLaws
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open unitInterval
class _root_.CAT.Space X [MetricSpace X] where
  wires : Function.WireLaws (Dist.dist : WireGeometry.Distance X)
  segment a b (t : I) :
    ∃ c,
      Dist.dist.wireGeometryBetween a b c t ∧
        ∀ z : X,
          Dist.dist z c ^ 2 ≤
            (1 - t) * Dist.dist z a ^ 2 + t * Dist.dist z b ^ 2 - (1 - t) * t * Dist.dist a b ^ 2
variable [MetricSpace E'] [CAT.Space E'] (a b : E')
def _root_.Set.Elem.cATChord t :=
  CAT.Space.segment a b t |>.choose
theorem _root_.Set.Elem.between t :
    Dist.dist.wireGeometryBetween a b (Set.Elem.cATChord a b t) t :=
  CAT.Space.segment .. |>.choose_spec.1
@[simp]
theorem _root_.CAT.chord_same t : Set.Elem.cATChord a a t = a := by simpa using t.between a a |>.2
theorem _root_.Set.Elem.dist_chord_le c d t :
    Dist.dist (t.cATChord a b) (Set.Elem.cATChord c d t) ≤
      (1 - t) * Dist.dist a c + t * Dist.dist b d :=
  ((CAT.Space.wires.convex _ _) _ _) _ _ _ t.2 Set.Elem.between.infer3 Set.Elem.between.infer3
theorem _root_.CAT.dist_chord_tip c t :
    Dist.dist (t.cATChord a b) (Set.Elem.cATChord a c t) ≤ t * Dist.dist b c := by
  simpa using Set.Elem.dist_chord_le a b a ..
def _root_.CAT.halfTime : I := ⟨1 / 2, by grind⟩
@[simp]
theorem _root_.CAT.coe_halfTime : (CAT.halfTime : ℝ) = 1 / 2 :=
  rfl
theorem _root_.CAT.chord_halfTime_symm : CAT.halfTime.cATChord a b = CAT.halfTime.cATChord b a := by
  refine dist_le_zero.mp <| le_of_sq_le_sq
      (CAT.Space.segment.infer3 |>.choose_spec.2 _ |>.trans ?_) le_rfl
  simp [Set.Elem.between.infer3.2, Set.Elem.between.infer3.1, dist_comm]
  grind
variable (c d : E')
def _root_.CAT.cross :=
  ((Dist.dist a d ^ 2 + Dist.dist b c ^ 2 - Dist.dist a c ^ 2) - Dist.dist b d ^ 2) / 2
theorem _root_.CAT.cross_le : CAT.cross a b c d ≤ Dist.dist a b * Dist.dist c d := by
  by_cases hab : a = b
  simp [hab, CAT.cross]
  by_cases hcd : c = d
  simp [hcd, CAT.cross]
  have ha := dist_pos.mpr hab
  have := dist_pos.mpr hcd
  let t : I :=
    ⟨Dist.dist a b / (Dist.dist a b + Dist.dist c d),
      unitInterval.div_mem ha.le (add_nonneg ha.le this.le) (le_add_of_nonneg_right this.le)⟩
  have :
    0 ≤
      (1 - t.val) ^ 2 * Dist.dist a b ^ 2 + t.val ^ 2 * Dist.dist c d ^ 2 -
        2 * (1 - t.val) * t.val * CAT.cross a b c d
  obtain ⟨x, _, hx⟩ := CAT.Space.segment a d t
  apply le_trans <| Trans.trans sq_nonneg.infer1 (CAT.Space.segment b c t |>.choose_spec.2 x)
  rw [dist_comm.infer1 b, dist_comm.infer1 c, CAT.cross, dist_comm a b, dist_comm a c]
  linarith only [mul_le_mul_of_nonneg_left (hx b) (unitInterval.one_minus_nonneg t),
    mul_le_mul_of_nonneg_left (hx c) (unitInterval.nonneg t)]
  dsimp [t] at this
  field_simp at this
  apply le_of_mul_le_mul_left.infer1 <| show 0 < Dist.dist a b * Dist.dist c d by positivity
  grind
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open Finset Classical
abbrev _root_.Schanuel.Cube.Vec :=
  EuclideanSpace ℝ <| Fin 2
def _root_.Nat.cubeGrid [Fintype I₁] (n : ℕ) : Finset <| FnN I₁ :=
  Fintype.piFinset n.range
def _root_.Nat.cubeBox ι [Fintype ι] n :=
  Nat.cubeGrid ι (n + 1)
variable (i : E') {I₁} (v : E' → Schanuel.Cube.Vec)
def _root_.Nat.cubeStep : I₁ → ℕ → FnN I₁ := fun i k j => if j = i then k else 0
@[simp]
lemma _root_.Schanuel.Cube.step_self k : Nat.cubeStep i k i = k :=
  ite_eq_left rfl
variable [Fintype E'] {m : ℕ} {x} (v : E' → Schanuel.Cube.Vec)
lemma _root_.Schanuel.Cube.mem_grid : x ∈ m.cubeGrid E' ↔ ∀ i, x i < m := by simp [Nat.cubeGrid]
lemma _root_.Schanuel.Cube.mem_box : x ∈ m.cubeBox E' ↔ ∀ i, x i ≤ m := by
  simp [Nat.cubeBox, Schanuel.Cube.mem_grid]
lemma _root_.LT.lt.grid_nonempty (hn : 0 < m) : (m.cubeGrid E').Nonempty :=
  .intro 0 <| Schanuel.Cube.mem_grid.mpr hn
lemma _root_.Schanuel.Cube.zero_box n : 0 ∈ Nat.cubeBox E' n :=
  Schanuel.Cube.mem_grid.mpr n.succ_pos
lemma _root_.Membership.mem.grid_unit_step (hx : x ∈ m.cubeGrid E') i :
    x + Nat.cubeStep i 1 ∈ m.cubeBox E' :=
  Schanuel.Cube.mem_box.mpr fun j =>
    Trans.trans (Nat.add_le_add_left (by grind [Nat.cubeStep] : _ ≤ 1) _)
      (Schanuel.Cube.mem_grid.mp hx j)
def _root_.Function.cubePos (n : ℕ) (x : FnN E') :=
  ∑ i, ((x i : ℝ) / n) • v i
def _root_.Function.extent :=
  ∑ i, ‖v i‖
lemma _root_.Schanuel.Cube.pos_add n x y : v.cubePos n (x + y) = v.cubePos n x + v.cubePos n y :=
  by simp [Function.cubePos, add_div, add_smul, sum_add_distrib]
lemma _root_.Schanuel.Cube.pos_step n i k :
    v.cubePos n (Nat.cubeStep i k) = ((k : ℝ) / n) • v i := by
  simp_all [Function.cubePos, sum_eq_single i, Nat.cubeStep]
lemma _root_.Membership.mem.norm_pos (hx : x ∈ m.cubeBox E') n :
    ‖v.cubePos n x‖ ≤ m / n * v.extent := by
  apply norm_sum_le.infer2.trans
  rw [Function.extent, mul_sum]
  exact sum_le_sum fun i _ => by
      simp [norm_smul]
      gcongr
      exact Schanuel.Cube.mem_box.mp hx i
section
variable {b} (hb : 0 < b)
def _root_.Nat.cubeCell : ℕ → FnN E' → FnN E' := fun b x => (x · / b)
include hb
lemma _root_.LT.lt.cell_box : x ∈ Nat.cubeBox E' (m * b) → b.cubeCell x ∈ m.cubeBox E' :=
  fun hx =>
  Schanuel.Cube.mem_box.mpr fun i =>
    (Nat.div_le_div_right (Schanuel.Cube.mem_box.mp hx i)).trans <| by simp_all
end
structure _root_.Schanuel.Cube.Batch where
  n : ℕ
  pow : ∃ k, n = 2 ^ k
  two_le : 2 ≤ n
variable (r b : Schanuel.Cube.Batch)
def _root_.Schanuel.Cube.Batch.h :=
  (r.n : ℝ)⁻¹
def _root_.Schanuel.Cube.Batch.side :=
  r.n * r.n
def _root_.Schanuel.Cube.Batch.cubeN :=
  r.side * b.n
def _root_.Schanuel.Cube.Batch.cubeL :=
  r.n * b.n
def _root_.Schanuel.Cube.Batch.cubeCore :=
  r.cubeN b - r.cubeL b
lemma _root_.Schanuel.Cube.Batch.pos : 0 < r.n := by
  have := r.two_le
  omega
lemma _root_.Schanuel.Cube.Batch.pos_real : 0 < (r.n : ℝ) :=
  Nat.cast_pos.mpr r.pos
lemma _root_.Schanuel.Cube.Batch.hpos : 0 < r.h :=
  inv_pos.mpr r.pos_real
lemma _root_.Schanuel.Cube.Batch.h_le : r.h ≤ 1 :=
  inv_le_one_of_one_le₀ <| mod_cast r.pos
def _root_.Schanuel.Cube.Batch.side_pos :=
  Nat.mul_pos r.pos r.pos
lemma _root_.Schanuel.Cube.Batch.inv_side : (r.side : ℝ)⁻¹ = r.h ^ 2 := by
  simp [Schanuel.Cube.Batch.side, Schanuel.Cube.Batch.h, sq]
lemma _root_.Schanuel.Cube.Batch.n_mul_h : r.n * r.h = 1 :=
  r.pos_real.ne'.mul_inv_cancel₀
lemma _root_.Schanuel.Cube.Batch.N_pos : 0 < r.cubeN b :=
  Nat.mul_pos r.side_pos b.pos
lemma _root_.Schanuel.Cube.L_pow : ∃ k, r.cubeL b = 2 ^ k := by
  let ⟨i, hi⟩ := r.pow
  let ⟨j, hj⟩ := b.pow
  use i + j
  grind [Schanuel.Cube.Batch.cubeL]
lemma _root_.Schanuel.Cube.Batch.n_le_N : b.n ≤ r.cubeN b :=
  r.side_pos.le_mul_of_pos_left.infer1
lemma _root_.Schanuel.Cube.twice_L_le : 2 * r.cubeL b ≤ r.cubeN b := by
  rw [Schanuel.Cube.Batch.cubeN, Schanuel.Cube.Batch.side, mul_assoc]
  exact r.two_le.mul_le_mul_right.infer1
lemma _root_.Schanuel.Cube.core_le : r.cubeCore b ≤ r.cubeN b :=
  Nat.sub_le.infer2
lemma _root_.Schanuel.Cube.core_twice : r.cubeN b ≤ 2 * r.cubeCore b := by
  grind [Schanuel.Cube.twice_L_le, Schanuel.Cube.Batch.cubeCore]
lemma _root_.Schanuel.Cube.core_L : r.cubeCore b + r.cubeL b = r.cubeN b := by
  grind [Schanuel.Cube.twice_L_le, Schanuel.Cube.Batch.cubeCore]
lemma _root_.Schanuel.Cube.L_div_N : r.cubeL b / r.cubeN b = r.h := by
  have : Schanuel.Cube.Batch.cubeN .. = r.n * r.cubeL b := mul_assoc.infer3
  rw [this, Nat.cast_mul, div_mul_eq_div_div_swap,
    div_self <| mod_cast Nat.mul_pos r.pos b.pos |>.ne', one_div]
  rfl
lemma _root_.Schanuel.Cube.cell_div_N : b.n / r.cubeN b = r.h ^ 2 := by
  simp [Schanuel.Cube.Batch.cubeN, div_mul_eq_div_div_swap, b.pos_real.ne'.div_self, r.inv_side]
def _root_.Nat.batchOf : ℕ → Schanuel.Cube.Batch := fun k =>
  ⟨2 ^ (k + 1), ⟨k + 1, rfl⟩, by grind⟩
abbrev _root_.Nat.BP E' [Fintype E'] m :=
  ↥(Nat.cubeBox E' m)
def _root_.Schanuel.Cube.boxZero : m.BP E' :=
  .mk 0 Schanuel.Cube.zero_box.infer1
instance _root_.Schanuel.Cube.boxPointNonempty : Nonempty (Nat.cubeBox E' m) :=
  .intro Schanuel.Cube.boxZero
def _root_.Function.cubeClip n x :=
  if h : x ∈ Nat.cubeBox E' n then .mk x h else Schanuel.Cube.boxZero
variable (E')
abbrev _root_.Schanuel.Cube.Batch.Cell :=
  r.side.BP E'
abbrev _root_.Schanuel.Cube.Corner :=
  Nat.BP E' 1
abbrev _root_.Schanuel.Cube.Batch.cubeBoundary :=
  Nat.BP E' (r.side + 1) ⊕ Option E'
abbrev _root_.Schanuel.Cube.Batch.Hidden :=
  Nat.BP E' (r.cubeN b)
abbrev _root_.Schanuel.Cube.Batch.cubeTile :=
  ↥(Nat.cubeGrid E' (r.cubeN b))
abbrev _root_.Schanuel.Cube.Batch.Sites :=
  r.cubeBoundary E' ⊕ r.Hidden E' b
variable {E'}
def _root_.Schanuel.Cube.Batch.cubeAnchor : FnN E' → r.cubeBoundary E' := fun x =>
  .inl (x.cubeClip _)
def _root_.Schanuel.Cube.Batch.cubeFar : E' → r.cubeBoundary E' := fun i => .inr i
def _root_.Schanuel.Cube.Batch.refPos (v : E' → Schanuel.Cube.Vec) :
    r.cubeBoundary E' → Schanuel.Cube.Vec
  | .inl x => v.cubePos r.side x.val
  | .inr <| Option.some i => (r.n : ℝ) • v i
  | .inr Option.none => EuclideanSpace.single 0 1
variable (c : r.Cell E') (z : Schanuel.Cube.Corner E') {r b}
lemma _root_.Schanuel.Cube.ref_anchor v :
    x ∈ Nat.cubeBox E' (r.side + 1) → r.refPos v (r.cubeAnchor x) = v.cubePos r.side x := by
  simp_all [Schanuel.Cube.Batch.cubeAnchor, Schanuel.Cube.Batch.refPos, Function.cubeClip]
def _root_.Schanuel.Cube.Batch.Cell.pins :=
  r.cubeAnchor (c.val + z.val)
lemma _root_.Schanuel.Cube.pins_mem : c.val + z.val ∈ Nat.cubeBox E' (r.side + 1) :=
  Schanuel.Cube.mem_box.mpr fun i =>
    Nat.add_le_add (Schanuel.Cube.mem_box.mp c.property i) <|
      Schanuel.Cube.mem_box.mp z.property i
abbrev _root_.Schanuel.Cube.Batch.Cell.cubePosts b (c : r.Cell E') :=
  Schanuel.Cube.Corner E' ⊕ { x : r.Hidden E' b // b.n.cubeCell x.val = c.val }
def _root_.Schanuel.Cube.Batch.Cell.cubeSpan b (c : r.Cell E') : c.cubePosts b → r.Sites E' b
  | .inl z => .inl (c.pins z)
  | .inr x => .inr x.val
def _root_.Schanuel.Cube.place : r.cubeTile E' b → E' → r.Hidden E' b := fun x i =>
  .mk _ <| x.property.grid_unit_step i
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open Finset Classical BigOperators RealInnerProductSpace unitInterval
variable {ι} [Fintype ι]
structure _root_.Function.Frame (v : ι → Schanuel.Cube.Vec) r b t (X : Type)
    [MetricSpace X] where
  m : ℕ
  m_le : m ≤ Schanuel.Cube.Batch.cubeN r b
  twice : r.cubeN b ≤ 2 * m
  g : FnN ι → X
  F : ι → X
  tol : r.h ≤ t
  axis :
    ∀ x ∈ m.cubeGrid ι, ∀ i, r.cubeN b * Dist.dist (g x) (g (x + Nat.cubeStep i 1)) ≤ ‖v i‖ + t
  geo :
    ∀ x ∈ m.cubeBox ι,
      ∀ i, |Dist.dist (g x) (F i) - Dist.dist (v.cubePos (r.cubeN b) x) ((r.n : ℝ) • v i)| ≤ t
  span : ∀ i j, r.h * Dist.dist (F i) (F j) ≤ Dist.dist (v i) (v j) + t
section
variable {v : ι → Schanuel.Cube.Vec} {r b t X} [MetricSpace X] (D : v.Frame r b t X) (i : ι)
  (x₁)
lemma _root_.Function.Frame.m_pos : 0 < D.m := by grind [D.twice, Schanuel.Cube.Batch.N_pos]
variable (v)
def _root_.Function.frameReach :=
  ‖v i‖ + x₁ * v.extent + x₁ * x₁
def _root_.Function.frameErr :=
  x₁ * (v.frameReach i x₁ + v.frameReach i x₁) + x₁ * v.extent ^ 2
variable {v}
def _root_.Function.Frame.pot :=
  r.h * Dist.dist (D.g x₁) (D.F i) ^ 2
def _root_.Function.trend (v : ι → Schanuel.Cube.Vec) r b i x :=
  r.h * ‖(r.n : ℝ) • v i‖ ^ 2 - 2 * ⟪v.cubePos (Schanuel.Cube.Batch.cubeN r b) x, v i⟫
def _root_.Function.Frame.progress x :=
  r.cubeN b * (D.pot x₁ x - D.pot x₁ (x + Nat.cubeStep i 1))
def _root_.Schanuel.Cube.Batch.time (r b : Schanuel.Cube.Batch) : I :=
    ⟨r.h / r.cubeN b, ⟨r.hpos.le.div_nonneg (by positivity),
  div_le_one_of_le₀ (r.h_le.trans <| mod_cast Schanuel.Cube.Batch.N_pos ..)
    (by positivity)⟩⟩
lemma _root_.Function.Frame.n_mul_time b :
    x₁.cubeN b * (Schanuel.Cube.Batch.time x₁ b : ℝ) = x₁.h := mul_div_cancel₀.infer1
        <| mod_cast Schanuel.Cube.Batch.N_pos .. |>.ne'
variable [CAT.Space X] (x)
def _root_.Function.Frame.y i :=
  Set.Elem.cATChord (D.g x) (D.F i) (r.time b)
def _root_.Function.Frame.loss i :=
  r.cubeN b * Dist.dist (D.g (x + Nat.cubeStep i 1)) (D.y x i)
def _root_.Function.Frame.pair i j :=
  r.cubeN b * Dist.dist (D.y x i) (D.y x j)
def _root_.Function.lossBound (v : ι → Schanuel.Cube.Vec) i t :=
  Real.sqrt <| (‖v i‖ + t) ^ 2 + v.frameReach i t ^ 2 - 2 * ‖v i‖ ^ 2 + 4 * v.frameErr i t
def _root_.Function.Frame.skew :=
  D.progress i i x + D.progress x₁ x₁ x - D.progress i x₁ x - D.progress x₁ i x
def _root_.Function.pairBound (v : ι → Schanuel.Cube.Vec) i j t :=
  let := Dist.dist (v i) <| v j
  (this + t) ^ 2 - this ^ 2 + 2 * t * (this + t) +
      2 * (this + t) * (v.lossBound i t + v.lossBound j t) +
    8 * (v.frameErr i t + v.frameErr j t)
def _root_.Function.Frame.bill :=
  ∑ i, D.loss x₁ i + ∑ i, ∑ j, (D.pair x₁ i j - (Dist.dist (v i)) (v j)) ^ 2
lemma _root_.Function.Frame.loss_le_bill : ∑ i, D.loss x₁ i ≤ D.bill x₁ :=
  le_add_of_nonneg_right (by positivity)
def _root_.Function.Frame.bill_nonneg :=
  Trans.trans
    (sum_nonneg
      fun _ _ => by
        unfold Function.Frame.loss
        positivity)
    (D.loss_le_bill x)
def _root_.Function.billBound (v : ι → Schanuel.Cube.Vec) t :=
  ∑ i, v.lossBound i t + ∑ i, ∑ j, v.pairBound i j t
lemma _root_.Function.Frame.bill_avg : 𝔼 x ∈ D.m.cubeGrid ι, D.bill x ≤ v.billBound t := by
  have hr := r.hpos
  have ht := hr.trans_le D.tol
  have reach i {x} :
    x ∈ D.m.cubeBox ι →
      r.h * Dist.dist (D.g x) (D.F i) ≤ v.frameReach i t ∧
        |D.pot i x - v.trend r b i x| ≤ v.frameErr i t
  intro hx
  let u := v.cubePos (r.cubeN b) <| x
  let a := Dist.dist u <| (r.n : ℝ) • v i
  let d := Dist.dist (D.g x) <| D.F i
  have diff := D.geo _ hx i
  have : ‖u‖ ≤ v.extent
  simpa [(r.N_pos b).ne'] using
    (Schanuel.Cube.mem_box.mpr fun j =>
          Trans.trans (Schanuel.Cube.mem_box.mp hx j) D.m_le).norm_pos
      v (r.cubeN b)
  have ha := dist_le_norm_add_norm u <| (r.n : ℝ) • v i
  simp [norm_smul] at ha
  have he := congrArg (· * ‖v i‖) r.n_mul_h
  have h := abs_le.mp diff
  have tol := D.tol
  have hu := norm_nonneg u
  have hd' : r.h * d ≤ v.frameReach i t
  unfold Function.frameReach
  nlinarith
  refine .intro hd' <| Trans.trans ((abs_sub_le.infer1 (r.h * a ^ 2)) _) (add_le_add ?_ ?_)
  unfold Function.Frame.pot
  rw [show r.h * d ^ 2 - r.h * a ^ 2 = (d - a) * (r.h * d + r.h * a) by ring, abs_mul]
  apply diff.mul_le_mul _ (by positivity) ht.le
  rw [abs_of_nonneg (by positivity)]
  unfold Function.frameReach at *
  nlinarith
  apply
    le_trans _ (D.tol.mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) this 2) (sq_nonneg _) ht.le)
  unfold a Function.trend
  rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right, ←
    abs_of_nonneg <| show 0 ≤ r.h * ‖u‖ ^ 2 by positivity]
  grind [r.n_mul_h]
  have nn := D.m_pos.grid_nonempty (E' := ι)
  have m i j : |𝔼 x ∈ D.m.cubeGrid ι, D.progress i j x - 2 * ⟪v i, v j⟫| ≤ 4 * v.frameErr j t
  let f x := D.pot j x - v.trend r b j x
  let δ x := r.cubeN b * (f x - f (x + Nat.cubeStep i 1))
  let perm : (ι → ℕ) × ℕ → _ := fun a => (Function.update a.1 i a.2, a.1 i)
  let s := D.m.cubeGrid ι ×ˢ D.m.range
  have inv : ∀ a ∈ s, perm (perm a) = a := by simp [perm]
  have : ∀ a ∈ s, perm a ∈ s := by grind [Schanuel.Cube.mem_grid]
  have reset :=
    expect_nbij' (f := fun a => δ (perm a).1) (g := fun a => D.progress i j a.1 - 2 * ⟪v i, v j⟫)
      perm perm this this inv inv
      fun a _ => by
        unfold δ f Function.Frame.progress Function.trend
        rw [Schanuel.Cube.pos_add, Schanuel.Cube.pos_step, inner_add_left, real_inner_smul_left]
        have := r.N_pos b
        field_simp
        ring
  simp [s, expect_product, expect_const <| nonempty_range_iff.mpr D.m_pos.ne', expect_sub_distrib,
    nn.expect_const, perm] at reset
  rw [reset.symm]
  unfold δ
  refine Trans.trans abs_expect_le.infer2 (nn.expect_le fun x hx => ?_)
  have e k : Function.update x i k + Nat.cubeStep i 1 = Function.update x i (k + 1)
  exact funext fun j => by by_cases h : j = i <;> simp [h, Nat.cubeStep]
  rw [mul_expect.infer3.symm, expect_eq_sum_div_card, card_range]
  simp_rw [e]
  rw [sum_range_sub'.infer1]
  have hx' k (hk : k ≤ D.m) :=
    (reach j (x := Function.update x i k) <| by
        grind [Schanuel.Cube.mem_box, Schanuel.Cube.mem_grid]).2
  simp [mul_div_assoc.infer3.symm, abs_div, div_le_iff₀ (Nat.cast_pos.mpr D.m_pos : 0 < (D.m : ℝ))]
  calc
    _ ≤ 2 * D.m * (v.frameErr j t + v.frameErr j t) := by
      gcongr
      norm_cast
      exact D.twice
      unfold f
      grind
    _ = _ := by ring
  have avg i : 𝔼 x ∈ D.m.cubeGrid ι, D.loss x i ≤ v.lossBound i t
  have := expect_mul_sq_le_sq_mul_sq (D.m.cubeGrid ι) (D.loss · i) 1
  simp [nn.expect_const] at this
  refine Real.le_sqrt_of_sq_le (this.trans ?_)
  have :=
    nn.expect_le fun x =>
      (@fun hx => by
        have ha := pow_le_pow_left₀ (by positivity) (D.axis _ hx i) 2
        rw [dist_comm] at ha
        have hr := reach i (Schanuel.Cube.mem_box.mpr (Schanuel.Cube.mem_grid.mp hx · |>.le)) |>.1
        rw [Function.Frame.n_mul_time.infer2.symm] at hr
        have := Schanuel.Cube.Batch.time r b |>.property.1
        unfold Function.Frame.loss Function.Frame.y Function.Frame.progress Function.Frame.pot
          Set.Elem.cATChord
        rw [Function.Frame.n_mul_time.infer2.symm]
        linear_combination
          Schanuel.Cube.Batch.cubeN .. ^ 2 *
                  (CAT.Space.segment (D.g x) (D.F i) (r.time b)).choose_spec.2
                    (D.g (x + Nat.cubeStep i 1)) +
                ha +
              pow_le_pow_left₀ (by positivity) hr 2 +
            this.mul_nonneg (sq_nonneg (r.cubeN b * dist _ (D.g x))) :
        x ∈ Nat.cubeGrid.infer3 →
          D.loss .. ^ 2 + D.progress i i x ≤ (‖v i‖ + t) ^ 2 + Function.frameReach .. ^ 2)
  rw [expect_add_distrib] at this
  grind [abs_le, real_inner_self_eq_norm_sq, m i i]
  simp [Function.Frame.bill, expect_add_distrib, expect_sum_comm, Function.billBound]
  refine add_le_add (sum_le_sum fun i _ => avg i) (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
  let d := Dist.dist (v i) (v j)
  let Dd := d + t
  have pt x (_ : x ∈ D.m.cubeGrid ι) :
    (D.pair x i j - d) ^ 2 + D.skew i j x ≤
      Dd ^ 2 + d ^ 2 + 2 * t * Dd + 2 * Dd * (D.loss x i + D.loss x j)
  have : D.pair x i j ≤ Dd
  apply le_trans _ D.span.infer2
  rw [Function.Frame.n_mul_time.infer2.symm, mul_assoc]
  apply mul_le_mul_of_nonneg_left (CAT.dist_chord_tip ..)
  positivity
  let a i := D.g (x + Nat.cubeStep i 1)
  have h := CAT.cross_le (a i) (a j) (D.F i) (D.F j)
  unfold CAT.cross at h
  have hb := dist_triangle4_right (a i) (a j) (D.y x i) (D.y x j)
  unfold Function.Frame.skew Function.Frame.progress Function.Frame.pot Function.Frame.loss
    Function.Frame.pair at *
  linear_combination
    2 * r.h * r.cubeN b * h +
          2 * r.cubeN b * (D.span i j).mul_le_mul hb (by positivity) (by positivity) +
        pow_le_pow_left₀ (by positivity) this 2 +
      2 * t * this
  have h := expect_le_expect pt
  simp [Function.Frame.skew, expect_sub_distrib, expect_add_distrib, nn.expect_const,
    ← mul_expect] at h
  have := m i i
  have := m i j
  have := m j i
  have := m j j
  have hsq := norm_sub_sq_real (v i) (v j)
  rw [dist_eq_norm.infer2.symm] at hsq
  have :=
    ((avg i).add_le_add (avg j)).mul_le_mul_of_nonneg_left <| show 0 ≤ 2 * Dd by positivity
  grind [abs_le, real_inner_self_eq_norm_sq, real_inner_comm, Function.pairBound]
variable (v)
@[fun_prop]
lemma _root_.Function.Frame.continuous_billBound : Continuous v.billBound := by
  unfold Function.billBound Function.pairBound Function.lossBound Function.frameErr
    Function.frameReach
  fun_prop
lemma _root_.Function.Frame.billBound_zero : v.billBound 0 = 0 := by
  have herr i : v.frameErr i 0 = 0 := by simp [Function.frameErr]
  have hl i : v.lossBound i 0 = 0 := by grind [Function.lossBound, Function.frameReach]
  simp [Function.billBound, Function.pairBound, herr, hl]
end
variable {X} [MetricSpace X] [CAT.Space X] (E')
abbrev _root_.Schanuel.Cube.Mesh :=
  FnN I₁ → E'
def _root_.Schanuel.Cube.Mesh.cubeMid (f g : Schanuel.Cube.Mesh ι X) :
    Schanuel.Cube.Mesh ι X := fun x => CAT.halfTime.cATChord (f x) (g x)
def _root_.Nat.Smooth l (f : Schanuel.Cube.Mesh ι X) g :=
  ∀ P : Schanuel.Cube.Mesh ι X → Prop,
    (∀ y ∈ Nat.cubeBox ι l, P fun x => f (x + y)) →
      (∀ u v, P u → P v → P (u.cubeMid v)) → P g
variable [MetricSpace I₁] {r b I₁} (v : ι → Schanuel.Cube.Vec) (r₁ : Schanuel.Cube.Batch)
def _root_.Function.cubeTol C h :=
  h * (2 * C + 2 + 4 * v.extent)
def _root_.Function.Net (A : Schanuel.Cube.Batch.cubeBoundary ι r → I₁) :=
  ∀ a b, |Dist.dist (A a) (A b) - Dist.dist (r.refPos v a) (r.refPos v b)| ≤ r.h ^ 3
def _root_.Schanuel.Cube.Batch.cubeMark (r b : Schanuel.Cube.Batch) (x : FnN ι) :=
  r.cubeAnchor (b.n.cubeCell x)
lemma _root_.Schanuel.Cube.Batch.sq_le : r₁.h ^ 2 ≤ r₁.h := r₁.hpos.le.pow_le_of_le_one r₁.h_le
    <| by decide
lemma _root_.Schanuel.Cube.Batch.cube_le : r₁.h ^ 3 ≤ r₁.h :=
    r₁.hpos.le.pow_le_of_le_one r₁.h_le <| by decide
variable {A : Schanuel.Cube.Batch.cubeBoundary ι r → I₁} {v}
def _root_.Function.Net.bound (h : Function.Net v A) a b :=
  sub_le_iff_le_add'.mp (abs_le.mp (h a b)).2
variable [CAT.Space I₁] (h : Function.Net v A)
include h
lemma _root_.Function.Net.frame_aux {m l} (hm : m ≤ r.cubeN b) (hm2 : r.cubeN b ≤ 2 * m)
    (hl : ∃ k, l = 2 ^ k) (hd : ∃ d, l = d * b.n) (pad : m + l ≤ r.cubeN b + b.n)
    (vlo : r.h ^ 2 ≤ l / r.cubeN b) (vhi : l / r.cubeN b ≤ r.h) {C} (hc : 0 ≤ C) {f}
    (hf :
      ∀ x ∈ Nat.cubeBox ι (m + l),
        Dist.dist (f x) (A (r.cubeMark b x)) ≤ l / r.cubeN b * (C * r.h)) :
    ∃ D : v.Frame r b (v.cubeTol C r.h) I₁, D.m = m ∧ D.F = A ∘ r.cubeFar ∧ l.Smooth f D.g := by
  let localVal := r.cubeN b
  have hn : 0 < (localVal : ℝ) := mod_cast Schanuel.Cube.Batch.N_pos.infer2
  have hr := r.hpos
  have nn : 0 ≤ v.extent
  unfold Function.extent
  positivity
  let := Nat.cubeBox ι (m + l)
  let cell (x : FnN ι) := (b.n.cubeCell x · * b.n)
  have er x (hx : x ∈ this) : r.refPos v (r.cubeMark b x) = v.cubePos localVal (cell x)
  simp [Function.cubePos, cell, localVal, Schanuel.Cube.Batch.cubeN,
    mul_div_mul_right _ _ b.pos_real.ne']
  refine Schanuel.Cube.ref_anchor.infer1 <| b.pos.cell_box ?_
  simpa [Nat.add_mul, Schanuel.Cube.Batch.cubeN] using
    Schanuel.Cube.mem_box.mpr fun i => Trans.trans (Schanuel.Cube.mem_box.mp hx i) pad
  let P (h : FnN ι) :=
    ∃ g : Schanuel.Cube.Mesh ι I₁,
      (∀ i x,
            (∀ j, (x + Nat.cubeStep i (h i)) j ≤ m + h j) →
              localVal * Dist.dist (g x) (g (x + Nat.cubeStep i (h i))) ≤
                h i * (‖v i‖ + v.cubeTol C r.h)) ∧
        ∀ y ≤ h, l.Smooth f fun x => g (x + y)
  obtain ⟨g, hg, H⟩ : P 1
  have base : P fun _ => l
  refine ⟨f, ?_, fun y hy _ root _ => root y <| Schanuel.Cube.mem_box.mpr hy⟩
  let ⟨d, he⟩ := hd
  intro i x hx
  let y := x + l.cubeStep i
  have hy := Schanuel.Cube.mem_box.mpr hx
  have hx0 := Schanuel.Cube.mem_box.mpr fun j => Trans.trans Nat.le_add_right.infer2 (hx j)
  apply hn.le_div_iff₀'.mp
  rw [mul_div_right_comm]
  have := h.bound (r.cubeMark b x) (r.cubeMark b y)
  rw [er _ hx0, er _ hy,
    (funext fun j => by
      by_cases e : j = i <;>
      simp [cell, y, he, Nat.cubeCell, Nat.add_mul_div_right, b.pos, Nat.cubeStep, e, add_mul] :
      cell y = cell x + Nat.cubeStep i l),
    Schanuel.Cube.pos_add, dist_self_add_right, Schanuel.Cube.pos_step, norm_smul,
    Real.norm_of_nonneg (by positivity)] at this
  apply dist_triangle4_right.infer2 (A _) (A _) |>.trans
  unfold Function.cubeTol
  linear_combination
    hf x hx0 + this + hf y hy + r.h * vlo +
      ((by positivity) : 0 ≤ ((l : ℝ) / localVal) * r.h * (1 + 4 * Function.extent v))
  have move : ∀ h i, P (h + Nat.cubeStep i (h i)) → P h
  intro h k ⟨g, hg, H⟩
  let := Nat.cubeStep k (h k)
  refine ⟨g.cubeMid fun x => g (x + this), ?_, ?_⟩
  intro i x hx
  have bound j : (x + Nat.cubeStep i (h i) + this) j ≤ m + (h + this) j
  exact Trans.trans (Nat.add_le_add_right (hx j) _) Nat.add_assoc.infer3.le
  unfold Schanuel.Cube.Mesh.cubeMid
  by_cases hik : i = k
  subst i
  rw [CAT.chord_halfTime_symm]
  apply mul_le_mul_of_nonneg_left (CAT.dist_chord_tip ..) hn.le |>.trans
  specialize hg k x
  rw [Pi.add_apply.infer3, Schanuel.Cube.step_self,
    show Nat.cubeStep k (h k + h k) = this + this
      by
      exact funext fun j => by simp [this, Nat.cubeStep, ite_add_ite],
    add_assoc.infer3.symm] at hg
  simp
  specialize hg bound
  grind
  specialize hg i
  simp only [Pi.add_apply h .., show Nat.cubeStep k _ i = 0 from hik.ite_eq_right] at hg
  apply mul_le_mul_of_nonneg_left (Set.Elem.dist_chord_le ..) hn.le |>.trans
  have := hg (x + this)
  rw [add_right_comm] at this
  simp
  linear_combination
    hg x (fun j => Trans.trans Nat.le_add_right.infer2 (bound j)) / 2 + this bound / 2
  intro y hy Q base move
  have := H _ (hy.add_le_add le_rfl) Q base move
  simp [add_assoc.infer3.symm] at this
  exact move _ _ (H y (hy.trans fun _ => Nat.le_add_right.infer2) Q base move) this
  let ⟨a, ha⟩ := hl
  rw [ha] at base
  clear ha
  induction a
  simpa
  rename_i k ih
  apply ih
  have go (s : Finset ι) : P (if · ∈ s then 2 ^ k else 2 ^ (k + 1))
  induction s using Finset.induction_on
  simpa
  rename_i i _ hi hs
  apply move _ i
  convert hs using 1
  exact funext fun j => by by_cases e : j = i <;> simp [e, hi, pow_succ, mul_two, Nat.cubeStep]
  simpa using go univ
  specialize H 0 fun _ => Nat.zero_le.infer1
  simp at H
  have ht : r.h ≤ v.cubeTol C r.h
  apply hr.le.le_mul_of_one_le_right
  linarith
  use
    .mk m hm hm2 g (A ∘ r.cubeFar) ht
      fun x hx i => by
        simpa using
          hg i x (Nat.le_succ_of_le <| Schanuel.Cube.mem_box.mp (hx.grid_unit_step i) ·)
      ?_ ?_
  intro x hx i
  have hx' : x ∈ this :=
    Schanuel.Cube.mem_box.mpr fun j =>
      Trans.trans (Schanuel.Cube.mem_box.mp hx j) Nat.le_add_right.infer2
  have ha z (hz) :
    (Dist.dist (r.refPos v (r.cubeMark b z)) (v.cubePos localVal z) ≤ r.h * v.extent)
  rw [er z hz]
  let := (z · % b.n)
  have e : cell z + this = z := funext fun i => by simp
      [cell, this, Nat.cubeCell, Nat.div_add_mod, Nat.mul_comm]
  rw [← congrArg (v.cubePos localVal) e, Schanuel.Cube.pos_add, dist_self_add_right]
  refine
    Trans.trans
      (Membership.mem.norm_pos v
        (Schanuel.Cube.mem_box.mpr fun _ => b.pos.mod_lt.infer1 |>.le)
        localVal)
      (mul_le_mul_of_nonneg_right ?_ nn)
  exact Trans.trans (Schanuel.Cube.cell_div_N r b) r.sq_le
  refine
    Trans.trans abs_sub_le.infer3
      (Trans.trans
        (add_le_add abs_dist_sub_le.infer3
          (Trans.trans abs_sub_le.infer3
            (add_le_add h.infer2 <| Trans.trans abs_dist_sub_le.infer3 (ha _ hx'))))
        (le_sub_iff_add_le.mp ?_))
  apply
    H (fun g => Dist.dist (g x) _ ≤ _) _ fun u v =>
      by
      intros
      have :=
        ((CAT.halfTime.dist_chord_le (u x)) (v x)) (A (r.cubeMark b x)) (A (r.cubeMark b x))
      simp at this
      unfold Schanuel.Cube.Mesh.cubeMid
      linarith
  intro y hy
  have hz :=
    Schanuel.Cube.mem_box.mpr fun i =>
      Nat.add_le_add (Schanuel.Cube.mem_box.mp hx i) <| Schanuel.Cube.mem_box.mp hy i
  apply dist_triangle_right.infer2 (A (r.cubeMark b (x + y))) |>.trans
  have := hy.norm_pos v localVal
  rw [← dist_self_add_right _ (v.cubePos localVal x), ← Schanuel.Cube.pos_add] at this
  unfold Function.cubeTol
  linear_combination
    hf _ hz + C * r.h * vhi.trans r.h_le + C * hr.le + h.bound.infer2 + 2 * r.cube_le +
        Trans.trans (dist_triangle4_right ..)
          (add_le_add (add_le_add (ha _ hx') (ha _ hz)) this) +
      v.extent * vhi
  intros
  apply mul_le_mul_of_nonneg_left h.bound.infer2 hr.le |>.trans
  simp [Schanuel.Cube.Batch.cubeFar, Schanuel.Cube.Batch.refPos, dist_smul₀]
  rw [mul_add, mul_assoc.infer3.symm, mul_comm r.h _, r.n_mul_h, one_mul]
  exact
    le_rfl.add_le_add <| Trans.trans (hr.le.mul_le_of_le_one_right (r.cube_le.trans r.h_le)) ht
end
section
open Topology
  -- Revised for ShortFLT6, adapted from OpenAI.
variable (E) [NormedAddCommGroup E]
def _root_.SpectralBooks.ShiftedCrossingCost :=
  ∀ x y,
      ‖x‖ = 1 →
        ‖y‖ = 1 →
          ∀ t u δ,
            0 < t →
              0 < u →
                -(t ^ 2 + u ^ 2) < δ →
                  δ < t ^ 2 + u ^ 2 →
                    ∀ p m : E,
                      t + u ≤
                        Max.max
                          (t * ‖x - p‖ + u * ‖y - p‖ +
                            ‖p‖ * Real.sqrt (t ^ 2 + u ^ 2 + δ))
                          (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + u ^ 2 - δ))
variable {E}
theorem _root_.SpectralBooks.ShiftedCrossingCost.innerProductSpace [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    SpectralBooks.ShiftedCrossingCost E → Nonempty (InnerProductSpace ℝ E) := by
  refine fun cost => ⟨InnerProductSpace.ofNorm ℝ fun x y => ?_⟩
  cases subsingleton_or_nontrivial E
  simp [Subsingleton.elim x 0, Subsingleton.elim y 0]
  have := dense_differentiableAt_norm (E := E)
  have lower :
    ∀ p : E × E,
      2 * ((‖p.1‖ ^ 2) + ‖p.2‖ ^ 2) ≤ ‖p.1 + p.2‖ ^ 2 + ‖p.1 - p.2‖ ^ 2
  refine (this.prod this).induction ?_ <| isClosed_le (by fun_prop) (by fun_prop)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  dsimp at *
  have smooth {a : E} (h : DifferentiableAt ℝ (‖·‖) a) := by
    have ha : a ≠ 0 := (not_differentiableAt_norm_zero E <| · ▸ h)
    have := norm_pos_iff.mpr ha
    exact
      And.intro this (And.intro ha (h.hasFDerivAt.hasFDerivAt_norm_smul_pos (inv_pos.mpr this)))
  let ⟨ht, hx1, hf⟩ := smooth hx
  let ⟨hu, hy1, hg⟩ := smooth hy
  let t := ‖x‖
  let u := ‖y‖
  let p := x + y
  let m := x - y
  let f := fderiv ℝ (‖·‖) x
  let g := fderiv ℝ (‖·‖) y
  let S := t ^ 2 + u ^ 2
  let gain (v : E →L[ℝ] ℝ) z := 2 * (t * f z + u * v z) - ‖z‖ ^ 2
  have hg' := by simpa using hg.hasFDerivAt_norm_smul_neg neg_one_lt_zero
  have bound {a} {v : E →L[ℝ] ℝ} (h : HasFDerivAt.infer1 v a) z := by
    simpa using
      Trans.trans le_abs_self.infer1
        (v.le_of_opNorm_le (h.le_of_lipschitz lipschitzWith_one_norm) z)
  have «cap» {a v} (h : HasFDerivAt.infer1 v a) z : gain v z ≤ 2 * S
  unfold gain S
  nlinarith [bound hf z, bound h z, sq_nonneg (t - u), sq_nonneg (t + u - ‖z‖)]
  by_contra!
  have : S - gain (-g) m < gain g p - S
  simp [gain, p, m, f, g, hx.fderiv_norm_self, hy.fderiv_norm_self]
  linarith
  let ⟨δ, hm, hp⟩ := exists_between this
  have hmin : -S < δ := by linarith [«cap» hg' m]
  have : δ < S := by linarith [«cap» hg p]
  have dir {y r v z} (hy : ‖y‖ = 1) (hg : HasFDerivAt (‖·‖) v y) (hd : r < gain v z)
    (hr : 0 ≤ r) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, t * ‖t⁻¹ • x - ε • z‖ + u * ‖y - ε • z‖ + ‖ε • z‖ * r.sqrt < t + u
  have along {a} {p : E →L[ℝ] ℝ} (h : HasFDerivAt (‖·‖) p a) :
    HasDerivAt (fun ε : ℝ => ‖a - ε • z‖) (- p z) 0
  simpa [HasLineDerivAt, sub_eq_add_neg] using h.hasLineDerivAt <| -z
  filter_upwards [((along hf).const_mul t).add
          ((along hg).const_mul u) |>.tendsto_slope_zero_right.eventually_lt_const <|
      show _ < -(‖z‖ * r.sqrt) by grind [sq_nonneg (r.sqrt - ‖z‖)],
    self_mem_nhdsWithin] with ε hε hpos
  have : 0 < ε := hpos
  rw [smul_eq_mul, inv_mul_lt_iff₀ this, mul_neg, sub_lt_iff_lt_add', sub_eq_add_neg.infer2.symm,
    lt_sub_iff_add_lt] at hε
  simpa [norm_smul, this.abs_of_pos, mul_assoc, ht.ne', hy] using hε
  let ⟨ε, h₁, h₂⟩ :=
    ((dir hy1.norm_smul_inv_norm hg (lt_sub_iff_add_lt'.mp hp) (by linarith)).and
        (dir (by simp [hu.ne', norm_smul]) hg' (sub_lt_comm.mp hm) (by linarith))).exists
  exact
    not_lt_of_ge
      (cost _ _ hx1.norm_smul_inv_norm hy1.norm_smul_inv_norm t u δ ht hu hmin this ..)
      (h₁.max_lt h₂)
  have := lower (x + y, x - y)
  rw [add_add_sub_cancel, add_sub_sub_cancel, ← two_smul ℝ, ← two_smul ℝ, norm_smul, norm_smul,
    Real.norm_ofNat] at this
  linarith [lower (x, y)]
end
section
open Topology
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- OAI/Geometry/HyperbolicGroups/Basic
variable {X} [MetricSpace X]
def _root_.Real.SectorFraction (a : X) b z t :=
  Dist.dist a z = t * Dist.dist a b ∧ Dist.dist z b = (1 - t) * Dist.dist a b
variable (X)
def _root_.Set.sectorDomain : Set <| ℝ × ℝ :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ∈ Set.Icc 0 1}
theorem _root_.LE.le.sectorRatio_mem {u v : ℝ} :
    0 ≤ u → 0 ≤ v → v / (u + v) ∈ Set.Icc 0 1 := fun hu hv =>
  ⟨hv.div_nonneg (by positivity), div_le_one_of_le₀ hu.le_add_of_nonneg_left (by positivity)⟩
theorem _root_.Function.convex_seminorm_of_affine {X E} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C} (H : E → X)
    (hseg :
      ∀ p ∈ C,
        ∀ q ∈ C,
          ∀ t,
            t ∈ Set.Icc 0 1 →
              Dist.dist (H p) (H ((1 - t) • p + t • q)) = t * Dist.dist (H p) (H q))
    (hcon :
      ∀ z ∈ C,
        ∀ p ∈ C,
          ∀ q ∈ C,
            ∀ t,
              t ∈ Set.Icc 0 1 →
                Dist.dist (H ((1 - t) • z + t • p)) (H ((1 - t) • z + t • q)) ≤
                  t * Dist.dist (H p) (H q)) :
    Convex ℝ C →
      (interior C).Nonempty →
        ∃ N : Seminorm ℝ E, ∀ p ∈ C, ∀ q ∈ C, Dist.dist (H p) (H q) = N (p - q) :=
            fun hC ⟨o, ho⟩ => by
          let := 𝓝[>] (0 : ℝ)
          have hzero : Filter.Tendsto id this _ := nhdsWithin_le_nhds
          have hi : ∀ᶠ t in this, t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
          have chord {p q r s} hp hq hr hs {c} (hc : 0 < c) (he : q - p = c • (s - r)) :
            Dist.dist (H p) (H q) ≤ c * Dist.dist (H r) (H s)
          have hh z hz := hcon z hz r (interior_subset hr) s (interior_subset hs)
          have hq := hseg p (interior_subset hp) q (interior_subset hq)
          let z (t : ℝ) := (1 - t)⁻¹ • (p - (t • r))
          have :=
            (by fun_prop (disch := norm_num) : ContinuousAt z 0)
              (mem_interior_iff_mem_nhds.mp (by simpa [z]))
          let ⟨t, ht, h₁, h₂⟩ :=
            (hi.and <|
                eventually_nhdsGT_zero_mul_left hc
                  (hi.and (eventually_nhdsWithin_of_eventually_nhds this))).exists
          have := hh.infer1 h₂ _ (Set.Ioo_subset_Icc_self h₁)
          simp [z, sub_ne_zero.mpr h₁.2.ne'] at this
          have he' : p - (c * t) • r + (c * t) • s = (1 - t) • p + t • q := by
            linear_combination (norm := module) -t • he
          rw [he', hq _ (Set.Ioo_subset_Icc_self ht), mul_comm c, mul_assoc] at this
          exact le_of_mul_le_mul_left this ht.1
          have shrink v : ∀ᶠ t in this, o + t • v ∈ interior C
          apply hzero.smul_const v |>.const_add o |>.eventually
          simpa using isOpen_interior.eventually_mem ho
          have : ∀ᶠ t in this, 0 < t := self_mem_nhdsWithin
          choose k hk hkU using fun v => this.and (shrink v) |>.exists
          let f v := Dist.dist (H o) (H <| o + k v • v) / k v
          have rep {p q} hp hq {c} (hc : 0 < c) v (he : q - p = c • v) :
            Dist.dist (H p) (H q) = c * f v
          unfold f
          rw [mul_div_assoc.infer3.symm, div_mul_eq_mul_div.infer3.symm]
          have : q - p = (c / k v) • (o + k v • v - o)
          simp [he, smul_smul, (hk v).ne']
          have ht := div_pos hc <| hk v
          apply le_antisymm <| chord hp hq ho (hkU v) ht this
          rw [← le_inv_mul_iff₀ ht]
          apply chord ho (hkU v) hp hq <| inv_pos.mpr ht
          rw [this, inv_smul_smul₀ ht.ne']
          use Seminorm.of f ?_ ?_, ?_
          swap
          intro a v
          rw [div_eq_iff hk.infer1.ne', mul_comm.infer2, mul_assoc.infer3.symm]
          rcases lt_trichotomy a 0 with ha | rfl | ha
          rw [dist_comm, Real.norm_eq_abs, abs_of_neg ha]
          apply rep hkU.infer1 ho (mul_pos hk.infer1 (neg_pos.mpr ha)) v
          module
          simp
          rw [Real.norm_of_nonneg ha.le]
          apply rep ho hkU.infer1 (mul_pos hk.infer1 ha) v
          module
          intro v w
          obtain ⟨t, ht, hv, hvw⟩ := (this.and <| (shrink v).and (shrink _)).exists
          have := dist_triangle (H o) (H <| o + t • v) (H (o + t • (v + w)))
          rw [rep ho hvw ht _ add_sub_cancel_left.infer2, rep ho hv ht _ add_sub_cancel_left.infer2,
            rep hv hvw ht w <| by module, mul_add.infer3.symm] at this
          exact le_of_mul_le_mul_left this ht
          intro p hp q hq
          have hlim x hx : (Filter.Tendsto _ _) (𝓝 (H x))
          apply tendsto_iff_dist_tendsto_zero.mpr
          apply hzero.zero_smul_const.infer1.congr'
          filter_upwards [hi] with t ht using
            (hseg x hx o (interior_subset ho) t (Set.Ioo_subset_Icc_self ht)).symm.trans
                (dist_comm ..)
          rw [dist_comm]
          apply tendsto_nhds_unique <| (hlim q hq).dist (hlim p hp)
          have := (hzero.const_sub 1).mul_const (f (p - q))
          simp at this
          exact this.congr' <| hi.mono fun t ht => by
            have := sub_pos.mpr ht.2
            have hint {x} (hx : x ∈ C) :=
              hC.combo_self_interior_mem_interior hx ho this.le ht.1 sub_add_cancel.infer2
            exact (rep (hint hq) (hint hp) this _ <| by module).symm
end
open Topology
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {o I₁} (F₁ : WireGeometry.Family) (d₁ : WireGeometry.Distance I₁)
theorem _root_.WireGeometry.Distance.IsPseudo.nonneg (h : WireGeometry.Distance.IsPseudo o)
    (x : I₁) y : 0 ≤ o x y := by
  let := h.space
  exact @dist_nonneg I₁ ..
def _root_.WireGeometry.Family.wireGeometryLocal :=
  ∀ {J} [Fintype J] [Nonempty J] (p : J → I₁), F₁.good <| d₁.pull p
variable {F₁ d₁}
theorem _root_.WireGeometry.Family.wireGeometryLocal.laws
    (h : WireGeometry.Family.wireGeometryLocal F₁ d₁) : d₁.WireLaws
    where
  self x := (F₁.laws (h ![x])).self 0
  comm x y := (F₁.laws (h ![x, y])).comm 0 1
  triangle x y z := (F₁.laws (h ![x, y, z])).triangle 0 1 2
  convex a b z a' b' z' := (F₁.laws (h ![a, b, z, a', b', z'])).convex 0 1 2 3 4 5
  crossing x y z w t u δ ht hu hl hr p p' m
    m' :=
    (F₁.laws (h ![x, y, z, w, p, p', m, m'])).crossing 0 1 2 3 t u δ ht hu hl hr 4 5 6 7
class _root_.WireGeometry.Family.Realizable F where
  embed {I : Type} [Fintype I] [Nonempty I] {d} :
    F.good d →
      ∃ (X : Type) (_ : MetricSpace X) (f : I → X),
        WireGeometry.Family.wireGeometryLocal F (Dist.dist : WireGeometry.Distance X) ∧
          (∀ x y, Dist.dist (f x) (f y) = d x y) ∧
            ∀ x y : X, ∀ t ∈ Set.Icc 0 1, ∃ z, Dist.dist.wireGeometryBetween x y z t
def _root_.WireGeometry.Family.HasPlane F :=
  WireGeometry.Family.wireGeometryLocal F
    (Dist.dist : WireGeometry.Distance (EuclideanSpace ℝ (Fin 2)))
theorem _root_.WireGeometry.isometry_of_dim [NormedAddCommGroup I₁] [InnerProductSpace ℝ I₁]
    [FiniteDimensional ℝ I₁] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] : Module.finrank ℝ I₁ ≤ Module.finrank ℝ E' → Nonempty
        (I₁ →ₗᵢ[ℝ] E') :=
  fun h => by
    let ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp h
    exact
      ⟨f.range.subtypeₗᵢ.comp
          (stdOrthonormalBasis.infer3 |>.equiv stdOrthonormalBasis.infer3 <|
              finCongr (LinearMap.finrank_range_of_inj hf).symm).toLinearIsometry⟩
structure _root_.WireGeometry.Family.SectorLaws F a c d (D : ℝ → ℝ) where
  quadratic : ∀ t ∈ Set.Icc 0 1, D t ^ 2 = (1 - t) * a ^ 2 + t * d ^ 2 - t * (1 - t) * c ^ 2
  acute : ¬WireGeometry.Family.HasPlane F → d < a + c → d ^ 2 < a ^ 2 + c ^ 2
variable [Fintype I₁]
theorem _root_.WireGeometry.Family.good.comparisons [Nonempty I₁] {x y}
    [WireGeometry.Family.Realizable F₁] (hd : F₁.good d₁) {t} (ht : t ∈ Set.Icc 0 1)
    (ho : d₁.wireGeometryBetween x y o t) z :
    d₁ o z ^ 2 ≤ (1 - t) * d₁ x z ^ 2 + t * d₁ y z ^ 2 - t * (1 - t) * d₁ x y ^ 2 ∧
      (¬F₁.HasPlane → d₁ o x + d₁ o z ≤ d₁ x z ∨ d₁ o y + d₁ o z ≤ d₁ y z) := by
  obtain ⟨e, ⟨⟨-, hle⟩, he, hor, hxy⟩, hm⟩ :=
    (CompactIccSpace.isCompact_Icc.inter_right
          (F₁.closed.infer1.inter
            ((isClosed_eq (by fun_prop) continuous_const).inter
              (isClosed_eq (by fun_prop) continuous_const)))).exists_isMinOn
      (.intro d₁
        (⟨.intro (F₁.laws hd).nonneg le_rfl, hd, rfl, rfl⟩ :
          d₁ ∈ Set.Icc 0 d₁ ∩ {e | F₁.good e ∧ e o = d₁ o ∧ e x y = d₁ ..}))
      (f := (∑ p : I₁ × I₁, · p.1 p.2)) (by fun_prop)
  have htg : ∀ b, F₁.good b → b ≤ e → b o = e o → b x y = e x y → b = e
  refine fun b hb hle2 hbo hbxy => funext fun i => funext fun j => by_contra fun hne => ?_
  apply
    not_lt_of_ge <|
      isMinOn_iff.mp hm b
        ⟨.intro (F₁.laws hb).nonneg <| hle2.trans hle, hb, hbo.trans hor, hbxy.trans hxy⟩
  exact Finset.sum_lt_sum (fun p _ => hle2 p.1 p.2) ⟨(i, j), by simp, (hle2 i j).lt_of_ne hne⟩
  have hx := F₁.laws hd |>.comm .. |>.trans ho.1
  let ⟨X, _, ⟨p, ⟨hX, hp, seg⟩⟩⟩ := WireGeometry.Family.Realizable.embed he
  have hB :
    ∀ a b a' b' z w : X,
      ∀ t ∈ Set.Icc 0 1,
        t.SectorFraction a b z →
          t.SectorFraction a' b' w →
            Dist.dist z w ≤ (1 - t) * Dist.dist a a' + t * Dist.dist b b' :=
    fun _ _ _ _ _ _ => hX.laws.convex.infer2 _ _ _ _
  have uniq {a b z w : X} {t : ℝ} ht (hz : t.SectorFraction a b z)
    (hw : t.SectorFraction a b w) : z = w
  simpa using hB a b a b z w t ht hz hw
  let : Nonempty X := ⟨p o⟩
  choose! g hg using id seg
  have sec {o x z} {a b : ℝ → X} :
    (∀ s ∈ Set.Icc 0 1, Real.SectorFraction o x (a s) s) →
      (∀ s ∈ Set.Icc 0 1, Real.SectorFraction o z (b s) s) →
        (∀ t ∈ Set.Icc 0 1, Dist.dist (a t) (b t) = Dist.dist x z * t) →
          F₁.SectorLaws (Dist.dist o x) (Dist.dist o z) (Dist.dist x z) (Dist.dist x <| b ·)
  have sect {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : F₁.wireGeometryLocal (Dist.dist : WireGeometry.Distance E)) (x y : E) {D}
    (hD : ∀ t ∈ Set.Icc 0 1, D t = ‖x - t • y‖) : F₁.SectorLaws ‖x‖ ‖y‖ ‖x - y‖ D
  let : InnerProductSpace ℝ E
  apply InnerProductSpace.ofNorm ℝ
  have : SpectralBooks.ShiftedCrossingCost E := fun x y hx hy t u δ ht hu hl hr p m => by
    have ha (z : E) : Dist.dist z _ = 2 * ‖z‖
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat]
    have hh := h.laws.crossing x (-x) y (-y) t u δ ht hu hl hr p (-p) m <| -m
    simp only [ha, hx, hy, dist_neg_neg,
      show Dist.dist y (-m) = Dist.dist .. by simpa using dist_neg_neg (-y) m] at hh
    simp [dist_eq_norm] at hh
    grind
  obtain ⟨⟩ := this.innerProductSpace
  exact parallelogram_law_with_norm_mul ℝ
  refine
    .mk (fun t ht => ?_) fun hn hlt => by
      obtain ⟨e⟩ : Nonempty <| E →ₗᵢ[ℝ] ℝ
      apply WireGeometry.isometry_of_dim
      simp
      by_contra!
      obtain ⟨e⟩ :=
        WireGeometry.isometry_of_dim
          (by
            simp
            omega : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≤ Module.finrank ℝ E)
      apply hn
      intro I₁ _ _ p
      convert h <| e ∘ p
      funext
      exact e.dist_map.infer2 |>.symm
      rw [e.norm_map.infer1.symm, ← e.norm_map x, ← e.norm_map y, map_sub] at *
      simp only [Real.norm_eq_abs] at *
      have := hlt.pow_lt_pow_left₀ abs_nonneg.infer1 two_ne_zero
      rw [sq_abs, add_sq, sq_abs, sq_abs, mul_assoc, abs_mul.infer2.symm] at this
      simp
      grind
  rw [hD t ht, norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    ht.1.norm_of_nonneg]
  ring
  have auxLemma {E} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (N : Seminorm ℝ E) (h : F₁.wireGeometryLocal fun x y => N (x - y)) x y {D}
    (hD : ∀ t ∈ Set.Icc 0 1, D t = N (x - t • y)) : F₁.SectorLaws (N x) (N y) (N (x - y)) D
  let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace .. := ⟨fun r z => SeminormClass.map_smul_eq_mul N r z⟩
  let := SeparationQuotient.mkCLM ℝ E |>.toLinearMap
  have hs : Function.Surjective this := SeparationQuotient.surjective_mk
  have hn z : N z = ‖this z‖ := rfl
  rw [hn, hn y]
  refine sect ?_ _ _ fun t ht => ?_
  intro I₁ _ _ p
  choose q hq using fun xc => hs (p xc)
  convert h q
  funext
  change Dist.dist .. = N _
  rw [hn, map_sub, hq, hq, dist_eq_norm]
  tauto
  intro ha hb hs
  have hpos : interior Set.sectorDomain |>.Nonempty
  let := Set.Ioo 0 ((1 : ℝ) / 2)
  refine
    .intro (1 / 4, 1 / 4)
      <| interior_maximal
        (fun p hp => by
          simp [this, Set.sectorDomain] at hp ⊢
          grind : this ×ˢ this ⊆ Set.sectorDomain)
        (isOpen_Ioo.prod isOpen_Ioo) ?_
  grind
  let H (p : ℝ × ℝ) := g (a (p.1 + p.2)) (b (p.1 + p.2)) (p.2 / (p.1 + p.2))
  have bd {p} :
    p ∈ Set.sectorDomain →
      Dist.dist (a (p.1 + p.2)) (H p) = Dist.dist x z * p.2 ∧
        Dist.dist (H p) (b (p.1 + p.2)) = Dist.dist x z * p.1
  intro ⟨hu, hv, hD⟩
  obtain ⟨ha, hb⟩ := (hg _ _) _ (hu.sectorRatio_mem hv)
  unfold H
  rw [ha, hb, hs _ hD, sub_mul, one_mul, mul_left_comm, div_mul_cancel_of_imp]
  simp [mul_add]
  exact fun h => by linarith
  have hc : Convex ℝ Set.sectorDomain
  intro p ⟨hp, hp', hp1⟩ q ⟨hq, hq', hq1⟩ a b ha hb hab
  simp [Set.sectorDomain]
  refine ⟨by positivity, by positivity, ⟨by positivity, ?_⟩⟩
  nlinarith [ha.mul_nonneg (sub_nonneg.mpr hp1.2), hb.mul_nonneg (sub_nonneg.mpr hq1.2)]
  have hfrac {p q} (hp : p ∈ Set.sectorDomain) (hq : q ∈ Set.sectorDomain) {t}
    (ht : t ∈ Set.Icc 0 1) : Real.SectorFraction (H p) (H q) (H ((1 - t) • p + t • q)) t := by
    have interp {a b c d i j m n v : X} {r : ℝ} (hr : r ∈ Set.Icc 0 1)
      (hv : r.SectorFraction m n v) (hm : t.SectorFraction a b m) (hn : t.SectorFraction c d n)
      (hl : (1 - t) * dist a i + t * dist b j = dist m v)
      (hr' : (1 - t) * dist i c + t * dist j d = dist v n) : t.SectorFraction i j v := by
      have hw := hg i j t ht
      have hleft := (hB.infer2 _ _) _ _ t ht hm hw
      have hright := (hB.infer2 _ _) _ _ t ht hw hn
      rw [hl, hv.1] at hleft
      rw [hr', hv.2] at hright
      have htri := dist_triangle m (g i j t) n
      have he : v = g i j t
      apply uniq hr hv
      constructor <;> linarith only [hleft, hright, htri]
      exact he ▸ hw
    let k := (1 - t) • p + t • q
    have hk : k ∈ Set.sectorDomain := hc hp hq (sub_nonneg.mpr ht.2) ht.1 sub_add_cancel.infer2
    have hf {a : ℝ → X} {x} (ha : ∀ s ∈ Set.Icc 0 1, Real.SectorFraction o x (a s) s) :
      t.SectorFraction (a (p.1 + p.2)) (a (q.1 + q.2)) (a (k.1 + k.2)) := by
      have hc (z : X) : t.SectorFraction z z z := by simp [Real.SectorFraction]
      apply interp hk.2.2 (ha _ hk.2.2) (hc o) (hc x)
      all_goals
        unfold Real.SectorFraction at ha
        simp only [ha _ hp.2.2, ha _ hq.2.2, ha _ hk.2.2]
        dsimp [k]
        ring
    have hr := hk.1.sectorRatio_mem hk.2.1
    apply interp (v := H k) hr (hg _ _ _ hr) (hf ha) (hf hb)
    all_goals
      simp only [bd hp, bd hq, bd hk]
      dsimp [k]
      ring
  let ⟨N, hN⟩ :=
    H.convex_seminorm_of_affine (fun _ hp _ hq _ ht ↦ hfrac hp hq ht |>.1)
      (@fun z hz p hp q hq t ht => by
        simpa using (hB.infer2 _ _) _ _ t ht (hfrac hz hp ht) <| hfrac hz hq ht)
      hc hpos
  have haxes s (hs' : s ∈ Set.Icc 0 1) t (ht : t ∈ Set.Icc 0 1) :
    Dist.dist (a s) (b t) = N ((s, 0) - (0, t))
  have hu : (s, 0) ∈ Set.sectorDomain := ⟨hs'.1, le_rfl, by simpa⟩
  have hv : (0, t) ∈ Set.sectorDomain := ⟨le_rfl, ht.1, by simpa⟩
  have hA := bd hu
  have hB := bd hv
  simp at hA hB
  simpa [*] using hN _ hu _ hv
  have ends {a : ℝ → X} {x} (ha : ∀ s ∈ Set.Icc 0 1, Real.SectorFraction o x (a s) s) :
    a 0 = o ∧ a 1 = x := by
      simpa [eq_comm] using
        And.intro (ha 0 ⟨le_rfl, zero_le_one⟩).1 (ha 1 ⟨zero_le_one, le_rfl⟩).2
  refine (ends ha).elim fun ha0 ha1 => (ends hb).elim fun hb0 hb1 => ?_
  have h1 := haxes 1 (by simp)
  rw [ha1] at h1
  rw [(by
      rw [dist_comm]
      simpa [hb0] using h1 0 (by simp) : dist .. = N _),
    (by
      simpa only [ha0, hb1, Prod.zero_eq_mk.symm, zero_sub,
        AddGroupSeminormClass.map_neg_eq_map] using
          haxes 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ :),
    hb1.symm, h1 1 (by simp)]
  apply
    auxLemma N <| @fun I₁ _ _ p => by
      let ⟨z, hz⟩ := hpos
      obtain ⟨r, hpos, hr⟩ :=
        eventually_mem_nhdsWithin.and
            (by
              apply Filter.eventually_all.mpr
              intro i
              apply
                (by fun_prop : ContinuousAt (fun r : ℝ => z + (r • p i)) 0).continuousWithinAt
              simpa using mem_interior_iff_mem_nhds.mp hz :
              ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, z + r • p i ∈ _) |>.exists
      convert F₁.smul (hX (H <| z + r • p ·)) _ (inv_pos.mpr hpos)
      funext i j
      change N _ = r⁻¹ * Dist.dist ..
      rw [hN _ (hr i) _ <| hr j, add_sub_add_left_eq_sub, smul_sub.infer3.symm,
        SeminormClass.map_smul_eq_mul, hpos.le.norm_of_nonneg, hpos.ne'.inv_mul_cancel_left₀]
  exact fun t ht => by simpa using h1 t ht
  have hlaws i : F₁.SectorLaws (d₁ o i) (d₁ o z) (e i z) _
  rw [← hor, ← hp, ← hp .., ← hp ..]
  apply sec (hg _ _) (hg _ _)
  intro s hs'
  rw [hp, mul_comm]
  have hs : e x y = e o x + e o y
  rw [hor, hx, ho.2, hxy]
  ring
  let q i := g (p o) (p i) s
  have hq i : s.SectorFraction (p o) (p i) (q i) := hg _ _ _ hs'
  have hle a b : Dist.dist (q a) .. ≤ s * e ..
  simpa [hp] using (((hB _ _) _ _) _ _) _ hs' (hq a) (hq b)
  rcases hs'.1.eq_or_lt with h0 | ht0
  apply hle.infer2 |>.antisymm
  simp [← h0]
  let r := fun a b => s⁻¹ * Dist.dist (q a) (q b)
  have := fun a b => ht0.inv_mul_le_iff₀.mpr (hle a b)
  exact
    htg r (F₁.smul (hX q) _ (inv_pos.mpr ht0)) this
        (funext fun a => by
          dsimp [r]
          rw [← (dist_eq_zero.mp <| by simpa using hq o |>.1 :), hq a |>.1, hp,
            ht0.ne'.inv_mul_cancel_left₀])
        (by
          refine this.infer2 |>.antisymm (ht0.le_inv_mul_iff₀.mpr ?_)
          have := dist_triangle4 (p x) (q x) (q y) (p y)
          rw [hp, dist_comm.infer1 (q x), hq x |>.2, hq y |>.2, hp, hp] at this
          nlinarith) ▸
      ht0.ne'.mul_inv_cancel_left₀.infer1.symm
  have hxl := hlaws x
  have hyl := hlaws y
  rw [hx] at hxl
  rw [ho.2] at hyl
  have hL := F₁.laws hd |>.nonneg x y
  let D i s := Dist.dist (p i) (g (p o) (p z) s)
  have hsum s : d₁ x y ≤ D x s + D y s
  rw [hxy.symm, hp.infer2.symm]
  exact dist_triangle_right.infer3
  have h0 := ht.1
  have := sub_nonneg.mpr ht.2
  have := by
    let localVal := 1 - t
    let := t * localVal * d₁ x y ^ 2
    simpa using
      le_of_tendsto ((by fun_prop : ContinuousAt ..)).continuousWithinAt
        (by
          filter_upwards [zero_lt_one.Ioc_mem_nhdsGT] with s hs
          have : this ≤ localVal * D x s ^ 2 + t * D y s ^ 2
          linear_combination
            t * localVal * hL.pow_le_pow_left₀ (hsum s) 2 +
              sq_nonneg (localVal * D x s - t * D y s)
          erw [hxl.quadratic s <| .intro hs.1.le hs.2, hyl.quadratic s ⟨hs.1.le, hs.2⟩] at this
          apply hs.1.le_of_mul_le_mul_left _
          linarith :
          ∀ᶠ s in 𝓝[>] 0, (1 - s) * d₁ o z ^ 2 ≤ localVal * e x z ^ 2 + t * e y z ^ 2 - this)
  rw [hx, ho.2]
  constructor
  apply this.trans
  gcongr <;> first | exact hle.infer2 | apply (F₁.laws he).nonneg
  intro hn
  by_contra! hh
  have := hxl.acute hn (hh.1.lt_of_le_of_lt (hle x z))
  have := hyl.acute hn (hh.2.lt_of_le_of_lt (hle y z))
  rcases h0.eq_or_lt with h | h <;> nlinarith
