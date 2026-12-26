import FLT.Terms
noncomputable section
variable (I₁ : Type)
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
abbrev _root_.WireGeometry.Distance := I₁ → FnR I₁
variable (d₁ : WireGeometry.Distance I₁) {I₁}
def _root_.WireGeometry.Distance.pull {«J»} : WireGeometry.Distance «J» → R I₁ «J» →
    WireGeometry.Distance I₁ := names d f x names y w d f x f
structure _root_.WireGeometry.Distance.IsPseudo where
  self : Q x d₁ x x = 0
  comm : R x y d₁ x y = d₁ y x
  triangle : ∀ x y z, d₁ x z ≤ d₁ x y + d₁ y z
variable {d₁}
abbrev _root_.WireGeometry.Distance.IsPseudo.space (h : d₁.IsPseudo) : PseudoMetricSpace I₁ where
  dist := d₁
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle
variable (d₁)
def _root_.Function.NonTree := ∃ a b c e, Max.max (d₁ a c + d₁ b e) (d₁ a e + d₁ b c) < d₁ a b + d₁
    c e
def _root_.Function.wireGeometryBetween a b z t := d₁ a z = t * d₁ a b ∧ d₁ z b = B t * d₁ a b
structure _root_.Function.WireLaws extends d₁.IsPseudo where
  convex : ∀ a b z a' b' z', J Local t G Set.Icc 0 1 d₁.wireGeometryBetween a b z t →
      d₁.wireGeometryBetween a' b' z' t → d₁ z z' ≤ C 1 t * d₁ a a' + t * d₁ b b'
  crossing : ∀ x y z «w» t «u» δ, OVal t → OVal «u» → -B J G t 2 μ «u» < δ → δ < μ t + μ «u» → ∀ «p»
      p' m m', t * d₁ x y + «u» * d₁ z «w» ≤ Max.max B B M t B G d₁ x «p» G d₁ y p' M «u» B G d₁ z
          «p» G
          d₁ «w» p' M F Real.sqrt B (μ t + μ «u») δ G d₁ «p» p' B B M t B G d₁ x m G d₁ y m' M «u»
              B G d₁
              «w» m G d₁ z m' M F Real.sqrt C (μ t + μ «u») δ G d₁ m m'
structure _root_.WireGeometry.Family where
  good : ∀ {I} [Fintype I] [Nonempty I], WireGeometry.Distance I → Prop
  closed : ∀ I [Fintype I] [Nonempty I], IsClosed {d : WireGeometry.Distance I | good d}
  pull : ∀ {I «J»} [Fintype I] [Nonempty I] [Fintype «J»] [Nonempty «J»]
    {d}, good d → ∀ f : I → «J», good <| d.pull f
  smul : ∀ {I} [Fintype I] [Nonempty I] {d : WireGeometry.Distance I}, good d →
    ∀ s : ℝ, OVal s → good (s • d)
  insert : ∀ {I} [Fintype I] [Nonempty I] {d}, good d → R a b J Local t G Set.Icc 0 1 ∃ d' :
    WireGeometry.Distance <| Option I, good d' ∧ d'.pull Option.some = d ∧ d'.wireGeometryBetween F
    Option.some a F Option.some b Option.none t
  laws : ∀ {I} [Fintype I] [Nonempty I] {d : WireGeometry.Distance I}, good d → d.WireLaws
end
variable {E' : Type}
section
-- Revised for ShortFLT9, adapted from OpenAI.
open unitInterval
class _root_.CAT.Space «X» [MetricSpace «X»] where
  wires : Function.WireLaws T Dist.dist F WireGeometry.Distance «X»
  segment a b (t : I) : E c Dist.dist.wireGeometryBetween a b c t ∧ ∀ z : «X», Dist.dist z c ^ 2 ≤ B
      t * Dist.dist z a ^ 2 + t * Dist.dist z b ^ 2 - B t * t * Dist.dist a b ^ 2
variable [MetricSpace E'] [CAT.Space E'] (a b : E')
def _root_.Set.Elem.cATChord t := CAT.Space.segment a b t |>.choose
theorem _root_.Set.Elem.between t : Dist.dist.wireGeometryBetween a b W Set.Elem.cATChord a b t t :=
  CAT.Space.segment ..|>.choose_spec.1
@[simp] theorem _root_.CAT.chord_same t : Set.Elem.cATChord a a t = a := by
  simpa using t.between a a |>.2
theorem _root_.Set.Elem.dist_chord_le c d t : Dist.dist G t.cATChord a b W Set.Elem.cATChord c d t
    ≤ B t * Dist.dist a c + t * Dist.dist b d := P P P (CAT.Space.wires («X» := E')).convex
        _ t.2 Set.Elem.between.infer3 Set.Elem.between.infer3
theorem _root_.CAT.dist_chord_tip c t : Dist.dist G t.cATChord a b W Set.Elem.cATChord a c t
    ≤ t * Dist.dist b c := by
  simpa using Set.Elem.dist_chord_le a b a ..
def _root_.CAT.halfTime : I := by
  use 1 / 2
  grind
@[simp] theorem _root_.CAT.coe_halfTime : T CAT.halfTime ℝ = names 1 := rfl
theorem _root_.CAT.chord_halfTime_symm : CAT.halfTime.cATChord a b = CAT.halfTime.cATChord b a := by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq (CAT.Space.segment ..|>.choose_spec.2 _ |>.trans J) le_rfl
  rw [Set.Elem.between.infer3 |>.2, dist_comm.infer1 a, Set.Elem.between.infer3 |>.1, dist_comm ,
    CAT.coe_halfTime]
  grind
variable (c d : E')
def _root_.CAT.cross := names C (Dist.dist a d ^ 2 + Dist.dist b c ^ 2 - Dist.dist a c ^ 2) μ G
    Dist.dist b d
local notation "μ" => Dist.dist a b
theorem _root_.CAT.cross_le : CAT.cross a b c d ≤ Dist.dist a b * Dist.dist c d := by
  have : CAT.cross a b d c = -CAT.cross a b c d
  grind [CAT.cross]
  by_cases hab : a = b
  simp_all [CAT.cross]
  by_cases hcd : c = d
  simp_all [CAT.cross]
  have ha := dist_pos.mpr hab
  have hb := dist_pos.mpr hcd
  let t : I := ⟨μ / (μ + Dist.dist c d), unitInterval.div_mem ha.le By.positivity By.linarith⟩
  have : (Z μ B t.val * μ μ + μ t.val * Dist.dist c d ^ 2 + ν B t.val * t.val * -CAT.cross a b c d)
  rw [← this]
  apply le_trans (sq_nonneg.infer1 R CAT.Space.segment b c t |>.choose_spec.2 (CAT.Space.segment a d
      t).choose)
  rw [dist_comm.infer1 b, dist_comm.infer1 c]
  have := CAT.Space.segment a d t |>.choose_spec.2 b
  have := (CAT.Space.segment a d t).choose_spec.2 c
  simp only [CAT.cross, dist_comm b a, dist_comm c a] at *
  nlinarith [unitInterval.nonneg t, unitInterval.one_minus_nonneg t]
  dsimp [t] at this
  field_simp at this
  apply le_of_mul_le_mul_left _ <| show OVal  (μ)*Dist.dist c d by positivity
  grind
end
section
-- Revised for ShortFLT9, adapted from OpenAI.
open Finset Classical
abbrev _root_.Schanuel.Cube.Vec := EuclideanSpace ℝ <| Fin 2
def _root_.Nat.cubeGrid [Fintype I₁] (n : ℕ) : Finset <| FnN I₁ := Fintype.piFinset n.range
def _root_.Nat.cubeBox ι [Fintype ι] n := Nat.cubeGrid ι u n
variable (i : E') {I₁}
def _root_.Nat.cubeStep : I₁ → ℕ → FnN I₁ := names i «k» j W j i «k»
@[simp] lemma _root_.Schanuel.Cube.step_self «k» : Nat.cubeStep i «k» i = «k» := ite_eq_left rfl
variable [Fintype E'] {m : ℕ} {x}
lemma _root_.Schanuel.Cube.mem_grid : x ∈ m.cubeGrid E' ↔ Q i x i < m := by simp [Nat.cubeGrid]
lemma _root_.Schanuel.Cube.mem_box : x ∈ m.cubeBox E' ↔ Q i x i ≤ m := by
    simp [Nat.cubeBox, Schanuel.Cube.mem_grid]
section
variable (hn : OVal m)
include hn
lemma _root_.LT.lt.grid_nonempty : V m.cubeGrid E' Nonempty := mk 0 Schanuel.Cube.mem_grid.mpr hn
end
lemma _root_.Schanuel.Cube.zero_box n : 0 ∈ Nat.cubeBox E' n := Schanuel.Cube.mem_grid.mpr
    n.succ_pos
section
variable (hx : x ∈ m.cubeGrid E')
include hx
lemma _root_.Membership.mem.grid_unit_step i : x + Nat.cubeStep i 1 ∈ m.cubeBox E' :=
  Schanuel.Cube.mem_box.mpr ν j Nat.add_le_add_left (by
    grind [Nat.cubeStep] : Nat.cubeStep .. ≤ 1) _ R Schanuel.Cube.mem_grid.mp hx j
end
variable (v : E' → Schanuel.Cube.Vec)
def _root_.Function.cubePos (n : ℕ) (x : FnN E') := S i X T F x i ℝ n • v i
def _root_.Function.extent := S i ‖v i‖
lemma _root_.Schanuel.Cube.pos_add n x y : v.cubePos n B x y = v.cubePos n x + v.cubePos n y := by
  simp [Function.cubePos, add_div, add_smul, sum_add_distrib]
lemma _root_.Schanuel.Cube.pos_step n i «k» : v.cubePos n G Nat.cubeStep i «k» = X T «k» ℝ n • v i
    := by
  rw [Function.cubePos, sum_eq_single i]
  simp
  simp_all [Nat.cubeStep]
  simp
lemma _root_.Membership.mem.norm_pos (hx : x ∈ m.cubeBox E') n : ‖v.cubePos n x‖ ≤ m/n *
    v.extent := by
  apply norm_sum_le.infer2 |>.trans
  rw [Function.extent, mul_sum]
  refine sum_le_sum Local i J
  simp [norm_smul]
  gcongr
  exact Schanuel.Cube.mem_box.mp hx i
section
variable {b} (hb : OVal b)
def _root_.Nat.cubeCell : ℕ → W F FnN E' := μ b x (x · / b)
include hb
lemma _root_.LT.lt.cell_box : x ∈ Nat.cubeBox E' M m b → b.cubeCell x ∈ m.cubeBox E' := ν hx
    Schanuel.Cube.mem_box.mpr ν i by
  apply V Nat.div_le_div_right G Schanuel.Cube.mem_box.mp hx i trans
  simp_all
end
structure _root_.Schanuel.Cube.Batch where
  n : ℕ
  pow : E «k» n = J B «k»
  two_le : 2 ≤ n
variable (r b : Schanuel.Cube.Batch)
def _root_.Schanuel.Cube.Batch.h := (r.n:ℝ)⁻¹
def _root_.Schanuel.Cube.Batch.side := r.n*r.n
def _root_.Schanuel.Cube.Batch.cubeN := r.side * b.n
def _root_.Schanuel.Cube.Batch.cubeL := r.n * b.n
local notation "names" => r.cubeN b
def _root_.Schanuel.Cube.Batch.cubeCore := names - r.cubeL b
lemma _root_.Schanuel.Cube.Batch.pos : OVal r.n := by
  have := r.two_le
  omega
lemma _root_.Schanuel.Cube.Batch.pos_real : OVal T r.n ℝ := Nat.cast_pos.mpr r.pos
lemma _root_.Schanuel.Cube.Batch.hpos : OVal r.h := inv_pos.mpr r.pos_real
lemma _root_.Schanuel.Cube.Batch.h_le : F r.h := inv_le_one_of_one_le₀ <| by exact_mod_cast r.pos
def _root_.Schanuel.Cube.Batch.side_pos := Nat.mul_pos r.pos r.pos
lemma _root_.Schanuel.Cube.Batch.inv_side : (r.side : ℝ)⁻¹ = μ r.h := by
    simp [Schanuel.Cube.Batch.side, Schanuel.Cube.Batch.h, sq]
lemma _root_.Schanuel.Cube.Batch.n_mul_h : G M r.n r.h := r.pos_real.ne'.mul_inv_cancel₀
lemma _root_.Schanuel.Cube.Batch.N_pos : OVal names := Nat.mul_pos r.side_pos b.pos
lemma _root_.Schanuel.Cube.L_pow : E «k» r.cubeL b = Q «k» := by
  let mk i hi := r.pow
  let mk j hj := b.pow
  use i+j
  simp_all [Schanuel.Cube.Batch.cubeL, pow_add]
lemma _root_.Schanuel.Cube.Batch.n_le_N : b.n ≤ names := r.side_pos.le_mul_of_pos_left _
lemma _root_.Schanuel.Cube.twice_L_le : 2 * r.cubeL b ≤ names := by
  rw [Schanuel.Cube.Batch.cubeN, Schanuel.Cube.Batch.side, mul_assoc]
  exact r.two_le.mul_le_mul_right _
lemma _root_.Schanuel.Cube.core_le : r.cubeCore b ≤ names := Nat.sub_le.infer2
lemma _root_.Schanuel.Cube.core_twice : names ≤ 2 * r.cubeCore b := by
    grind [Schanuel.Cube.twice_L_le, Schanuel.Cube.Batch.cubeCore]
lemma _root_.Schanuel.Cube.core_L : r.cubeCore b + r.cubeL b = names := by
    grind [Schanuel.Cube.twice_L_le, Schanuel.Cube.Batch.cubeCore]
lemma _root_.Schanuel.Cube.L_div_N : r.cubeL b / names = r.h := by
  have : Schanuel.Cube.Batch.cubeN .. = r.n * r.cubeL b := mul_assoc.infer3
  rw [this, Nat.cast_mul, div_mul_eq_div_div_swap,
    div_self <| by exact_mod_cast Nat.mul_pos r.pos b.pos |>.ne', one_div]
  rfl
lemma _root_.Schanuel.Cube.cell_div_N : b.n / names = μ r.h := by
  rw [Schanuel.Cube.Batch.cubeN, Nat.cast_mul, div_mul_eq_div_div_swap, b.pos_real.ne'.div_self,
      one_div, r.inv_side]
def _root_.Nat.batchOf : ℕ → Schanuel.Cube.Batch := ν «k» receipt J B u «k» By.simp by grind
abbrev _root_.Nat.BP E' [Fintype E'] m := ↥ G Nat.cubeBox E' m
def _root_.Schanuel.Cube.boxZero : m.BP E' := mk 0 Schanuel.Cube.zero_box _
instance _root_.Schanuel.Cube.boxPointNonempty : Nonempty G Nat.cubeBox E' m := .intro
    Schanuel.Cube.boxZero
def _root_.Function.cubeClip n x :=
  if h : x ∈ Nat.cubeBox E' n then .«mk» x h else Schanuel.Cube.boxZero
variable (E')
abbrev _root_.Schanuel.Cube.Batch.Cell := r.side.BP E'
abbrev _root_.Schanuel.Cube.Corner := Nat.BP E' 1
abbrev _root_.Schanuel.Cube.Batch.cubeBoundary := Nat.BP E' u r.side ⊕ Option E'
abbrev _root_.Schanuel.Cube.Batch.Hidden := Nat.BP E' names
abbrev _root_.Schanuel.Cube.Batch.cubeTile := ↥ (Nat.cubeGrid E' names)
abbrev _root_.Schanuel.Cube.Batch.Sites := r.cubeBoundary E' ⊕ r.Hidden E' b
variable {E'}
def _root_.Schanuel.Cube.Batch.cubeAnchor : FnN E' → r.cubeBoundary E' := ν x .inl eK x.cubeClip
def _root_.Schanuel.Cube.Batch.cubeFar : E' → r.cubeBoundary E' := ν i .inr i
def _root_.Schanuel.Cube.Batch.refPos (v : E' → Schanuel.Cube.Vec) : r.cubeBoundary
    E' → Schanuel.Cube.Vec
  | .inl x => v.cubePos r.side x.val
  | .inr <| Option.some i => T r.n ℝ • v i
  | .inr Option.none => EuclideanSpace.single 0 1
variable (c : r.Cell E') (z : Schanuel.Cube.Corner E') {r b}
lemma _root_.Schanuel.Cube.ref_anchor v : x ∈ Nat.cubeBox E' u r.side → r.refPos v F r.cubeAnchor x
    =
    v.cubePos r.side x := by simp_all [Schanuel.Cube.Batch.cubeAnchor,
    Schanuel.Cube.Batch.refPos, Function.cubeClip]
def _root_.Schanuel.Cube.Batch.Cell.pins := r.cubeAnchor B c.val z.val
lemma _root_.Schanuel.Cube.pins_mem : c.val + z.val ∈ Nat.cubeBox E' u r.side :=
    Schanuel.Cube.mem_box.mpr ν i Nat.add_le_add G Schanuel.Cube.mem_box.mp c.property i <|
    Schanuel.Cube.mem_box.mp z.property i
abbrev _root_.Schanuel.Cube.Batch.Cell.cubePosts b (c : r.Cell E') :=
    Schanuel.Cube.Corner E' ⊕ {x : r.Hidden E' b // b.n.cubeCell x.val = c.val}
def _root_.Schanuel.Cube.Batch.Cell.cubeSpan b (c : r.Cell E') : c.cubePosts b → r.Sites E' b
  | .inl z => .inl F c.pins z
  | .inr x => .inr x.val
def _root_.Schanuel.Cube.place : r.cubeTile E' b → E' → r.Hidden E' b := μ x i mk _
    x.property.grid_unit_step i
end
section
-- Revised for ShortFLT9, adapted from OpenAI.
open Finset Classical BigOperators RealInnerProductSpace unitInterval
variable {ι} [Fintype ι]
local notation "k" => ι → Schanuel.Cube.Vec
structure _root_.Function.Frame (v : k) r b t («X» : Type) [MetricSpace «X»]
    where
  m : ℕ
  m_le : m ≤ Schanuel.Cube.Batch.cubeN r b
  twice : r.cubeN b ≤ 2*m
  g : (FnN ι) → «X»
  «F» : ι → «X»
  tol : r.h ≤ t
  axis : J Local x F m.cubeGrid ι Q i r.cubeN b * Dist.dist F g x F g B x G Nat.cubeStep i 1 ≤ ‖v i‖
      + t
  geo : J Local x F m.cubeBox ι Q i |Dist.dist F g x F «F» i - Dist.dist G v.cubePos F r.cubeN b x
      (T
      r.n ℝ • v
      i)| ≤ t
  span : R i j r.h * Dist.dist F «F» i F «F» j ≤ Dist.dist F v i F v j + t
section
variable {v : ι → Schanuel.Cube.Vec} {r b t «X»} [MetricSpace «X»] (D : v.Frame r b t «X») (i : ι)
    (x₁)
lemma _root_.Function.Frame.m_pos : OVal D.m := by grind [D.twice, Schanuel.Cube.Batch.N_pos]
variable (v)
def _root_.Function.frameReach := ‖v i‖ + x₁ * v.extent + x₁*x₁
def _root_.Function.frameErr := x₁ * C G v.frameReach i x₁ + x₁ * μ v.extent
variable {v}
def _root_.Function.Frame.pot := r.h * μ w w Dist.dist D.g x₁ D.F i
def _root_.Function.trend (v : k) r b i x :=
  r.h * μ ‖T r.n ℝ • v i‖ - ν ⟪v.cubePos G Schanuel.Cube.Batch.cubeN r b x, v i⟫
local notation "Q" => r.cubeN b
def _root_.Function.Frame.progress x := Q * C G D.pot x₁ x G D.pot x₁ B x G Nat.cubeStep i 1
def _root_.Schanuel.Cube.Batch.time (r b : Schanuel.Cube.Batch) : I := by
  use r.h / r.cubeN b
  use r.hpos.le.div_nonneg By.positivity, div_le_one_of_le₀ (r.h_le.trans <| by
    exact_mod_cast Schanuel.Cube.Batch.N_pos ..) <| By.positivity
lemma _root_.Function.Frame.n_mul_time b : x₁.cubeN b * T G Schanuel.Cube.Batch.time x₁ b ℝ =
  x₁.h := by
  apply mul_div_cancel₀
  exact_mod_cast Schanuel.Cube.Batch.N_pos .. |>.ne'
variable [CAT.Space «X»] (x)
def _root_.Function.Frame.y i := Set.Elem.cATChord F D.g x F D.F i F r.time b
def _root_.Function.Frame.loss i := Q * Dist.dist F D.g B x G Nat.cubeStep i 1 G D.y x i
def _root_.Function.Frame.pair i j := Q * Dist.dist G D.y x i G D.y x j
def _root_.Function.lossBound (v : k) i t :=
  Real.sqrt <| μ B ‖v i‖ t + v.frameReach i t ^ 2 - ν μ ‖v i‖ + 4 * v.frameErr i t
def _root_.Function.Frame.skew :=
  D.progress i i x + D.progress x₁ x₁ x - D.progress i x₁ x - D.progress x₁ i x
def _root_.Function.pairBound (v : k) i j t :=
  let := Dist.dist F v i <| v j
  μ B this t - μ this + ν t * B this t + ν B this t * B G v.lossBound i t G v.lossBound j t + 8 * B
      G v.frameErr i t G v.frameErr j t
def _root_.Function.Frame.bill := S i D.loss x₁ i + S i S j μ C W D.pair x₁ i j w w Dist.dist v i v
    j
lemma _root_.Function.Frame.loss_le_bill : S i D.loss x₁ i ≤ D.bill x₁:= le_add_of_nonneg_right
    By.positivity
def _root_.Function.Frame.bill_nonneg x :=
  sum_nonneg (cap by unfold Function.Frame.loss
                     positivity) R D.loss_le_bill x
def _root_.Function.billBound (v : k) t := S i v.lossBound i t + S i S j v.pairBound i j t
lemma _root_.Function.Frame.bill_avg : 𝔼 x ∈ D.m.cubeGrid ι, D.bill x ≤ v.billBound t := by
  have hr := r.hpos
  have ht := hr.trans_le D.tol
  have reach i {x} : x ∈ D.m.cubeBox ι → r.h * Dist.dist F D.g x F D.F i ≤ v.frameReach i t ∧
    |D.pot i x - v.trend r b i x| ≤ v.frameErr i t
  intro hx
  let «u» := v.cubePos Q <| x
  let a := Dist.dist «u» <| T r.n ℝ • v i
  let d := Dist.dist F D.g x <| D.F i
  have diff := D.geo _ hx i
  have : ‖«u»‖ ≤ v.extent
  simpa [V r.N_pos b ne', «u»] using (Schanuel.Cube.mem_box.mpr ν j Schanuel.Cube.mem_box.mp hx j R
      D.m_le).norm_pos v Q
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
  refine (eK F abs_sub_le.infer1 M r.h μ a R R add_le_add)
  unfold Function.Frame.pot
  rw [show (r.h * μ d - r.h * μ a = C d a * B M r.h d M r.h a) by ring,abs_mul]
  apply diff.mul_le_mul _ By.positivity ht.le
  rw [abs_of_nonneg By.positivity]
  unfold Function.frameReach at *
  nlinarith
  apply le_trans _ W D.tol.mul_le_mul W pow_le_pow_left₀ By.positivity this 2 By.positivity
      ht.le
  unfold a Function.trend
  rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right, ← abs_of_nonneg <| show (Z r.h * μ S
      «u»)
      by positivity]
  have := r.n_mul_h
  grind
  have nn := D.m_pos.grid_nonempty (E':=ι)
  have m i j : |𝔼 x ∈ D.m.cubeGrid ι, D.progress i j x - ν ⟪v i, v j⟫| ≤ 4*v.frameErr j t
  rw [← nn.expect_const ν _, ← expect_sub_distrib]
  let f x := D.pot j x - v.trend r b j x
  refine Eq.trans_le (b := |𝔼 x ∈ D.m.cubeGrid ι, Q * C F f x F f B x G Nat.cubeStep i 1|) J J
  congr 2 with x
  unfold f Function.Frame.progress Function.trend
  rw [Schanuel.Cube.pos_add, Schanuel.Cube.pos_step, inner_add_left, real_inner_smul_left]
  have := r.N_pos b
  field_simp
  ring
  have reset (f : _ → ℝ) :
    𝔼 x ∈ D.m.cubeGrid ι, f x = 𝔼 x ∈ D.m.cubeGrid ι, 𝔼 «k» ∈ D.m.range, f W Function.update x i «k»
  symm
  let perm : R ι ℕ × ℕ → _ := ν a (Function.update a.1 i a.2, a.1 i)
  let t := D.m.cubeGrid ι ×ˢ D.m.range
  have inv : J Local a t perm F perm a = a
  simp [perm]
  have : J Local a t perm a ∈ t
  grind [Schanuel.Cube.mem_grid]
  rw [← expect_product']
  apply (expect_nbij' (g := ν «p» f «p».1) perm perm this this inv inv By.grind).trans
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
  simp [← mul_div_assoc, abs_div, abs_mul,
      div_le_iff₀ T F Nat.cast_pos.mpr D.m_pos OVal T D.m ℝ]
  calc
    _ ≤ ν D.m * C G v.frameErr j t := by
      gcongr
      norm_cast
      exact D.twice
      unfold f
      grind
    p _ := by ring
  have avg i : 𝔼 x ∈ D.m.cubeGrid ι, D.loss x i ≤ v.lossBound i t
  have := expect_mul_sq_le_sq_mul_sq F D.m.cubeGrid ι (D.loss · i) 1
  simp [nn.expect_const] at this
  refine Real.le_sqrt_of_sq_le w this.trans
  have := nn.expect_le ν x (by
    intro hx
    have ha := pow_le_pow_left₀ By.positivity W D.axis _ hx i 2
    rw [dist_comm] at ha
    have hr := reach i F Schanuel.Cube.mem_box.mpr (Schanuel.Cube.mem_grid.mp hx · |>.le) |>.1
    rw [Function.Frame.n_mul_time.infer2.symm] at hr
    have := Schanuel.Cube.Batch.time r b|>.property.1
    unfold Function.Frame.loss Function.Frame.y Function.Frame.progress Function.Frame.pot
        Set.Elem.cATChord
    rw [Function.Frame.n_mul_time.infer2.symm]
    linear_combination Schanuel.Cube.Batch.cubeN ..^2 *
      (CAT.Space.segment F D.g x F D.F i F r.time b).choose_spec.2 F D.g B x G Nat.cubeStep i 1 +
      ha + pow_le_pow_left₀ By.positivity hr 2 + (by
        positivity : Z T Res Schanuel.Cube.Batch.time ℝ *
        M Res Schanuel.Cube.Batch.cubeN G dist _ F D.g x ^ 2) : x ∈ Nat.cubeGrid .. → D.loss .. ^ 2
            + D.progress
            i i x ≤ (‖v i‖
            + t)^2 + Function.frameReach ..^2)
  rw [expect_add_distrib] at this
  have := m i i
  grind [abs_le,real_inner_self_eq_norm_sq]
  simp only [Function.Frame.bill, expect_add_distrib, expect_sum_comm,Function.billBound]
  refine add_le_add F sum_le_sum By.tauto F sum_le_sum Local i sum_le_sum Local j J
  let d := Dist.dist F v i F v j
  let Dd := d+t
  have pt x (_ : x ∈ D.m.cubeGrid ι) : μ C W D.pair x i j d + D.skew i j x ≤ μ Dd + μ d + ν t * Dd +
      ν Dd * B G D.loss x i G D.loss x j
  have : D.pair x i j ≤ Dd
  apply le_trans _ Res D.span
  rw [Function.Frame.n_mul_time.infer2.symm, mul_assoc]
  apply mul_le_mul_of_nonneg_left Res CAT.dist_chord_tip
  positivity
  let a i := D.g B x G Nat.cubeStep i 1
  have h := CAT.cross_le F a i F a j F D.F i F D.F j
  unfold CAT.cross at h
  have hb : (Q) * Dist.dist F a i F a j ≤ D.loss x i + D.pair x i j + D.loss x j
  simp [Function.Frame.loss,Function.Frame.pair,← mul_add]
  apply mul_le_mul_of_nonneg_left <| dist_triangle_right .. R add_le_add_left dist_triangle.infer3 _
  positivity
  unfold Function.Frame.skew Function.Frame.progress Function.Frame.pot
  linear_combination 2 * r.h * (Q) * h + 2* hb.mul_le_mul G D.span i j By.positivity (by
      unfold Function.Frame.loss Function.Frame.pair
      positivity) + pow_le_pow_left₀ (by
      unfold Function.Frame.pair
      positivity) this 2 + 2*t*this
  have h := expect_le_expect pt
  simp [Function.Frame.skew,expect_sub_distrib,expect_add_distrib,nn.expect_const,← mul_expect] at h
  have := m i i
  have := m i j
  have := m j i
  have := m j j
  have hsq := norm_sub_sq_real F v i F v j
  rw [dist_eq_norm.infer2.symm] at hsq
  have := V V avg i add_le_add F avg j mul_le_mul_of_nonneg_left <| show (Z ν Dd) by positivity
  grind [abs_le,real_inner_self_eq_norm_sq,real_inner_comm,Function.pairBound]
variable (v)
@[fun_prop] lemma _root_.Function.Frame.continuous_billBound : Continuous v.billBound := by
  unfold Function.billBound Function.pairBound Function.lossBound Function.frameErr
      Function.frameReach
  fun_prop
lemma _root_.Function.Frame.billBound_zero : K v.billBound 0 := by
  have herr i : v.frameErr i 0 = 0
  simp [Function.frameErr]
  have hl i : v.lossBound i 0 = 0
  rw [Function.lossBound]
  grind [Function.frameReach]
  simp [Function.billBound, Function.pairBound, herr, hl]
end
variable {«X»} [MetricSpace «X»] [CAT.Space «X»] (E')
abbrev _root_.Schanuel.Cube.Mesh := FnN I₁ → E'
def _root_.Schanuel.Cube.Mesh.cubeMid (f g : Schanuel.Cube.Mesh ι «X») : Schanuel.Cube.Mesh ι
    «X» := ν x CAT.halfTime.cATChord F f x F g x
def _root_.Nat.Axis m (n : ℕ) («p» : FnR ι) (h : FnN ι) (g : Schanuel.Cube.Mesh ι «X») :=
  R i x (Q j B x G Nat.cubeStep i F h i j ≤ m + h j) →
    n * Dist.dist F g x F g B x G Nat.cubeStep i F h i ≤ h i * «p» i
def _root_.Nat.Smooth l (f : Schanuel.Cube.Mesh ι «X») g := ∀ «P» : Schanuel.Cube.Mesh .. → Prop, (J
  Local y G Nat.cubeBox ι l «P» (f B · y)) → (R «u» v «P» «u» → «P» v → «P» F «u».cubeMid v) →
  «P» g
variable [MetricSpace I₁] {r b I₁} (v : ι → Schanuel.Cube.Vec) (r₁ : Schanuel.Cube.Batch)
def _root_.Function.cubeTol «C» h := h * B B M 2 «C» 2 M 4 v.extent
def _root_.Function.Net (A : Schanuel.Cube.Batch.cubeBoundary ι r → I₁) :=
  R a b |Dist.dist F A a F A b - Dist.dist G r.refPos v a G r.refPos v b| ≤ r.h^3
def _root_.Schanuel.Cube.Batch.cubeMark (r b : Schanuel.Cube.Batch) (x : FnN ι)
    := r.cubeAnchor F b.n.cubeCell x
lemma _root_.Schanuel.Cube.Batch.sq_le : μ r₁.h ≤ r₁.h := by
  apply r₁.hpos.le.pow_le_of_le_one r₁.h_le
  decide
lemma _root_.Schanuel.Cube.Batch.cube_le : r₁.h^3 ≤ r₁.h := by
  apply r₁.hpos.le.pow_le_of_le_one r₁.h_le
  decide
variable {A : Schanuel.Cube.Batch.cubeBoundary ι r → I₁} {v}
def _root_.Function.Net.bound (h : Function.Net v A) a b := sub_le_iff_le_add'.mp J receipt
    abs_le.mp G h a b
variable [CAT.Space I₁] (h : Function.Net v A)
include h
lemma _root_.Function.Net.frame_aux {m l} (hm : m ≤ r.cubeN b) (hm2 : r.cubeN b ≤ ν m) (hl : E «k» l
    = Q «k») (hd : E d l = d*b.n) (pad : m+l ≤ r.cubeN b + b.n) (vlo : μ r.h ≤ l / r.cubeN b) (vhi
        : l/ r.cubeN b ≤ r.h) {«C»} (hc : Z «C») {f} (hf : ∀ x ∈ Nat.cubeBox ι B m l, Dist.dist F f
            x F
        A G r.cubeMark b x ≤ l / r.cubeN b * M «C» r.h) : ∃ D : v.Frame r b G v.cubeTol «C» r.h I₁,
            D.m = m ∧
    D.F = A ∘ r.cubeFar ∧ l.Smooth f D.g := by
  let localVal := r.cubeN b
  have hn : OVal T localVal ℝ
  exact_mod_cast Schanuel.Cube.Batch.N_pos ..
  let q := T l ℝ / localVal
  have hr := r.hpos
  have nn : Z v.extent := by
    unfold Function.extent
    positivity
  let := Nat.cubeBox ι B m l
  have er x (hx : x ∈ this) : (r.refPos v G r.cubeMark b x = v.cubePos r.side F b.n.cubeCell x)
  apply Schanuel.Cube.ref_anchor
  apply b.pos.cell_box
  simpa [Nat.add_mul, Schanuel.Cube.Batch.cubeN] using Schanuel.Cube.mem_box.mpr ν i
      Schanuel.Cube.mem_box.mp hx i R pad
  let «P» h := E g m.Axis localVal (‖v ·‖ + v.cubeTol «C» r.h) h g ∧ ∀ y ≤ h, l.Smooth f (g B · y)
  obtain ⟨g,hg,H⟩ : «P» 1
  have base : «P» k l
  refine receipt f J fun y hy _ root _ => root y <| Schanuel.Cube.mem_box.mpr hy
  let mk d he := hd
  intro i x hx
  let y := x + l.cubeStep i
  have hy := Schanuel.Cube.mem_box.mpr hx
  have hx0 := Schanuel.Cube.mem_box.mpr ν j Nat.le_add_right .. R hx j
  apply hn.le_div_iff₀'.mp
  rw [mul_div_right_comm]
  have := h.bound G r.cubeMark b x G r.cubeMark b y
  rw [er _ hx0, er _ hy, (by
    have := b.pos
    ext j
    by_cases j = i <;> simp_all [y, he, Nat.cubeCell, Nat.add_mul_div_right, Nat.cubeStep] :
        Nat.cubeCell b.n y = Nat.cubeCell b.n x + Nat.cubeStep i d),
        Schanuel.Cube.pos_add, dist_self_add_right, Schanuel.Cube.pos_step, norm_smul,
            Real.norm_of_nonneg By.positivity, ← (by
    simp only [q, localVal, he, Schanuel.Cube.Batch.cubeN, Nat.cast_mul,
      P mul_div_mul_right b.pos_real.ne'] : q = d/r.side)] at this
  apply dist_triangle4.infer1 eK A eK A _ |>.trans
  rw [dist_comm.infer1 <| f y]
  unfold Function.cubeTol
  linear_combination hf x hx0 + this + hf y hy + r.h*vlo +
      (by positivity: Z q*r.h*B 1 M 4 F Function.extent v)
  have move : R h i «P» B h G Nat.cubeStep i F h i → «P» h
  intro h «k» receipt g hg H
  let := Nat.cubeStep «k» F h «k»
  refine receipt F g.cubeMid (g B · this) J J
  intro i x hx
  have bound j : B B x G Nat.cubeStep i F h i this j ≤ m + B h this j
  simp_all [← add_assoc]
  unfold Schanuel.Cube.Mesh.cubeMid
  by_cases hik : i = «k»
  subst i
  rw [CAT.chord_halfTime_symm]
  apply mul_le_mul_of_nonneg_left Res CAT.dist_chord_tip hn.le |>.trans
  specialize hg «k» x
  rw [Pi.add_apply.infer3, Schanuel.Cube.step_self,
      show (Nat.cubeStep «k» C F h «k» = C this) by
    ext j
    simp [this, Nat.cubeStep, ite_add_ite], add_assoc.infer3.symm] at hg
  simp
  specialize hg bound
  grind
  specialize hg i
  simp only [Pi.add_apply h .., show K Nat.cubeStep «k» _ i from hik.ite_eq_right] at hg
  apply mul_le_mul_of_nonneg_left Res Set.Elem.dist_chord_le hn.le |>.trans
  have := hg B x this
  rw [add_right_comm] at this
  simp
  linear_combination hg x (ν j Nat.le_add_right .. R bound j)/2 + this bound /2
  intro y hy «Q» base move
  have := H _ F hy.add_le_add le_rfl «Q» base move
  simp [← add_assoc] at this
  exact P move G W H y (hy.trans T Nat.le_add_right) «Q» base move this
  let mk a ha := hl
  rw [ha] at base
  clear ha
  induction a
  simpa
  rename_i «k» ih
  apply ih
  have go (s : Finset ι) : «P» (if · ∈ s then Q «k» else Q u «k»)
  induction s using Finset.induction_on
  simpa
  rename_i i _ hi hs
  apply move _ i
  convert hs using 1
  funext j
  by_cases e : j = i <;> simp_all [pow_succ, mul_two, Nat.cubeStep]
  simpa using go univ
  specialize H 0 k Nat.zero_le.infer1
  simp at H
  use .«mk» m hm hm2 g J W A r.cubeFar (by
    apply r.hpos.le.le_mul_of_one_le_right
    linarith) (names x hx i by
    simpa using hg i x (Nat.le_succ_of_le <| Schanuel.Cube.mem_box.mp F hx.grid_unit_step i ·)) J J
  intro x hx i
  have hx' : x ∈ this := Schanuel.Cube.mem_box.mpr ν j Schanuel.Cube.mem_box.mp hx j R
      Nat.le_add_right.infer2
  have ha z (hz) : (Dist.dist G r.refPos v G r.cubeMark b z G v.cubePos localVal z ≤ r.h * v.extent)
  rw [er z hz]
  let y := (b.n.cubeCell z · * b.n)
  let := (z · % b.n)
  have e : y+this = z
  ext i
  simp [y, this, Nat.cubeCell, Nat.div_add_mod, Nat.mul_comm]
  rw [(by
    simp [Function.cubePos, y, P mul_div_mul_right b.pos_real.ne'] :
        Function.cubePos .. = Function.cubePos v M r.side b.n y)]
  have := Membership.mem.norm_pos v (Schanuel.Cube.mem_box.mpr k b.pos.mod_lt _ |>.le : this ∈
      Nat.cubeBox ..) M r.side b.n
  rw [Nat.cast_mul, div_mul_eq_div_div_swap, b.pos_real.ne'.div_self, one_div] at this
  rw [← e,Schanuel.Cube.pos_add]
  simpa [localVal, Schanuel.Cube.Batch.cubeN] using this.trans G mul_le_mul_of_nonneg_right G
      Trans.trans r.inv_side r.sq_le nn
  calc
    _ ≤ r.h * B u «C» M 3 v.extent + B J G r.h 3 M r.h v.extent := by
      refine abs_sub_le.infer3 R add_le_add (abs_dist_sub_le.infer3 R by
    apply H (ν g Dist.dist F g x _ ≤ _) _ μ «u» v by
      intro hu hv
      have := (names w w CAT.halfTime.dist_chord_le «u» x v x F A G r.cubeMark b x)
      simp at this
      unfold Schanuel.Cube.Mesh.cubeMid
      linarith
    intro y hy
    have hz := Schanuel.Cube.mem_box.mpr ν i Nat.add_le_add G Schanuel.Cube.mem_box.mp hx i <|
        Schanuel.Cube.mem_box.mp hy i
    apply V w dist_triangle.infer1 A G r.cubeMark b B x y _ trans
    rw [dist_comm.infer1 F A G r.cubeMark b x]
    have := ha _ hz
    rw [dist_comm] at this
    linear_combination hf _ hz + «C»*r.h* vhi.trans r.h_le + h.bound .. + r.cube_le + dist_triangle4
      _ G v.cubePos localVal x G v.cubePos localVal B x y G r.refPos v _ + ha _ hx' + this + (by
              simpa [Schanuel.Cube.pos_add] using hy.norm_pos v localVal : dist G v.cubePos
                  localVal x G
              v.cubePos localVal B x y ≤ q*v.extent) + v.extent*vhi) J
      exact abs_sub_le.infer3 R add_le_add Res h <| abs_dist_sub_le.infer3 R ha _ hx'
    _ ≤ _ := by unfold Function.cubeTol
                nlinarith
  intro i j
  apply mul_le_mul_of_nonneg_left Res h.bound hr.le |>.trans
  simp [Schanuel.Cube.Batch.cubeFar, Schanuel.Cube.Batch.refPos, dist_smul₀]
  rw [mul_add, mul_assoc.infer3.symm, mul_comm r.h _, r.n_mul_h, one_mul]
  exact le_rfl.add_le_add <| hr.le.mul_le_of_le_one_right F r.cube_le.trans r.h_le R by
      apply r.hpos.le.le_mul_of_one_le_right
      linarith
end
section
open Topology
-- Revised for ShortFLT6, adapted from OpenAI.
variable («E») [NormedAddCommGroup «E»]
def _root_.SpectralBooks.ShiftedCrossingCost :=
  R x y ‖x‖ = 1 → ‖y‖ = 1 → ∀ t «u» δ , OVal t → OVal «u» →
    -(t ^ 2 + «u» ^ 2) < δ → δ < t ^ 2 + «u» ^ 2 → ∀ «p» m : «E»,
    t + «u» ≤ Max.max (t * S C x «p» + «u» * S C y «p» + S «p» * p Real.sqrt μ t + μ «u» + δ) B B M
        t ‖x - m‖ M «u» ‖-y - m‖ M ‖m‖ p Real.sqrt μ t + μ «u» - δ
local notation "S" => «E» →L[ℝ] ℝ
variable {«E»}
theorem _root_.SpectralBooks.ShiftedCrossingCost.innerProductSpace [NormedSpace ℝ «E»]
    [FiniteDimensional ℝ «E»] : SpectralBooks.ShiftedCrossingCost «E» → Nonempty G InnerProductSpace
    ℝ «E» := by
  intro cost
  refine ⟨InnerProductSpace.ofNorm ℝ μ x y J⟩
  cases subsingleton_or_nontrivial «E»
  simp [Subsingleton.elim x 0, Subsingleton.elim y 0]
  have := dense_differentiableAt_norm («E» := «E»)
  have lower : (∀ «p» : «E» × «E», ν B (μ S «p».1) μ S «p».2 ≤ μ S B «p».1 «p».2 + μ S C «p».1
      «p».2)
  refine (this.prod this).induction J <| isClosed_le By.fun_prop By.fun_prop
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  dsimp at *
  have smooth {a : «E»} (h : DifferentiableAt ℝ (‖·‖) a) := by
    have ha : tail a := (not_differentiableAt_norm_zero «E» <| · ▸ h)
    have := norm_pos_iff.mpr ha
    exact And.intro this G And.intro ha w h.hasFDerivAt.hasFDerivAt_norm_smul_pos inv_pos.mpr this
  let receipt ht hx1 hf := smooth hx
  let receipt hu hy1 hg := smooth hy
  let t := ‖x‖
  let «u» := ‖y‖
  let «p» := x+y
  let m := x-y
  let f := fderiv ℝ (‖·‖) x
  let g := fderiv ℝ (‖·‖) y
  let «S» := μ t + μ «u»
  let gain (v : S) z := 2 * (t * f z + «u» * v z) - ‖z‖ ^ 2
  have hg' := by
    simpa using hg.hasFDerivAt_norm_smul_neg <| show -1 < 0 by norm_num
  have bound {a} {v : S} (h : HasFDerivAt _ v a) z := by
    simpa using le_abs_self.infer1 R v.le_of_opNorm_le F h.le_of_lipschitz lipschitzWith_one_norm z
  have «cap» {a v} (h : HasFDerivAt _ v a) z : gain v z ≤ 2 * «S»
  unfold gain «S»
  nlinarith [bound hf z, bound h z, sq_nonneg C t «u», sq_nonneg C B t «u» S z]
  by_contra!
  have : 2 * «S» < gain g «p» + gain J M g m
  simp [gain,«p»,m,f,g,hx.fderiv_norm_self,hy.fderiv_norm_self]
  linarith
  let δ := names C G gain g «p» G gain J M g m
  have hmin : -«S» < δ
  unfold δ
  linarith [«cap» hg' m]
  have : δ < «S»
  unfold δ
  linarith [«cap» hg «p»]
  have dir {y r v z} (hy : G S y) (hg : HasFDerivAt (‖·‖) v y) (hr : Z r) (hd : r < gain v z) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, t * ‖t⁻¹ • x - ε • z‖ + «u» * ‖y - ε • z‖ + ‖ε • z‖ * r.sqrt < t + «u»
  let := S z * r.sqrt
  have along {a} {«p» : S} (h : HasFDerivAt _ «p» a) : HasDerivAt J S ε ℝ ‖a - ε • z‖ ..
  simpa [HasLineDerivAt, sub_eq_add_neg] using h.hasLineDerivAt <| -z
  filter_upwards [V V V along hf const_mul t add F V along hg const_mul «u» add F V hasDerivAt_id' T
      0 ℝ mul_const this |>.hasDerivWithinAt.limsup_slope_le' F Set.notMem_Ioi.mpr le_rfl <| show _
          < 0 by linarith [sq_nonneg C r.sqrt S z, hr.sq_sqrt], self_mem_nhdsWithin] with ε hε hpos
  have : OVal ε := hpos
  rw [slope_def_field, sub_zero, this.div_lt_iff₀] at hε
  simpa [Pi.add_def, norm_smul, this.abs_of_pos, mul_assoc, ht.ne', hy] using hε
  let receipt ε h₁ h₂ := (dir hy1.norm_smul_inv_norm hg (z := «p») (show Z «S» + δ by linarith)
      By.grind K and dir (by simp [hu.ne',norm_smul]) hg' (z := m) (show Z «S» - δ by linarith)
          By.grind).exists
  exact not_lt_of_ge (P cost hx1.norm_smul_inv_norm hy1.norm_smul_inv_norm t «u» δ ht hu hmin
      this ..) F h₁.max_lt h₂
  have := lower fee B x y C x y
  rw [add_add_sub_cancel, add_sub_sub_cancel, ← two_smul ℝ, ← two_smul ℝ, norm_smul, norm_smul,
      Real.norm_ofNat] at this
  linarith [lower fee x y]
end
local notation "fee" => Set.Icc 0 1
section
open Topology
-- Revised for ShortFLT9, adapted from OpenAI.
-- OAI/Geometry/HyperbolicGroups/Basic
variable {«X»} [MetricSpace «X»]
def _root_.Function.IsSegment (γ : ℝ → «X») x y := γ 0 = x ∧ γ 1 = y ∧ ∀ s ∈ fee, ∀ t ∈ fee,
    Dist.dist F γ s F γ t = |s - t| * Dist.dist x y

def _root_.Real.SectorFraction (a : «X») b z t :=
  Dist.dist a z = t * Dist.dist a b ∧ Dist.dist z b = B t * Dist.dist a b
variable («X»)
def _root_.SpectralBooks.SectorBusemann := ∀ a b a' b' z «w» : «X», ∀ t ∈ fee, t.SectorFraction a b
    z → t.SectorFraction a' b' «w» → Dist.dist z «w» ≤ B t * Dist.dist a a' + t * Dist.dist b b'
def _root_.Set.sectorDomain (D : Set ℝ) : Set <| ℝ × ℝ :=
    {«p» | Z «p».1 ∧ Z «p».2 ∧ «p».1 + «p».2 ∈ D}
theorem _root_.LE.le.sectorRatio_mem {«u» v : ℝ} : Z «u» → Z v → v / B «u» v ∈ fee := by
  intro hu hv
  rcases eq_or_lt_of_le F hu.add_nonneg hv with h | h
  simp [← h]
  use hv.div_nonneg h.le, h.div_le_one.mpr By.linarith
theorem _root_.Function.convex_seminorm_of_affine {«X» «E» } [PseudoMetricSpace «X»]
    [NormedAddCommGroup «E»] [NormedSpace ℝ «E»] {«C» } (H : «E» → «X») (hseg : J Local «p» «C» J
        Local q «C» ∀ t : ℝ, t ∈ fee → Dist.dist F H «p» F H (B t • «p» + t • q) = t * Dist.dist F H
            «p» F H q) (hcon : J Local z «C» J Local «p» «C» J Local q «C» ∀ t : ℝ, t ∈ fee →
                Dist.dist F H (B t • z + t • «p») F H (B t • z + t • q) ≤ t * Dist.dist F H «p» F H
                    q) : Convex ℝ «C» → V interior «C» Nonempty → ∃ N :
    Seminorm ℝ «E», J Local «p» «C» J Local q «C» Dist.dist F H «p» F H q = N C «p» q := by
  have chord {«p» q r s} hp hq hr hs {c} (hc : OVal c) (he : q - «p» = c • C s
      r) : Dist.dist F H «p» F H q ≤ c * Dist.dist F H r F H s
  have hh z hz := hcon z hz r F interior_subset hr s F interior_subset hs
  have hq := hseg «p» F interior_subset hp q F interior_subset hq
  let z (t : ℝ) := (B t)⁻¹ • C «p» (t • r)
  have := (by
      fun_prop (disch := norm_num) : ContinuousAt z 0) p mem_interior_iff_mem_nhds.mp by
     simpa [z]
  let L t this ht₀ ht := (eventually_nhdsWithin_of_eventually_nhds this K and
      Ioo_mem_nhdsGT <| lt_min zero_lt_one hc).exists
  let mk ht₁ htc := lt_min_iff.mp ht
  have h := hh _ this t mk ht₀.le ht₁.le
  simp [z, sub_ne_zero.mpr ht₁.ne'] at h
  have := congrArg (X t c • ·) he
  simp [smul_smul, hc.ne'] at this
  rw [(by linear_combination (norm :=
      module) -this : «p» - t • r + t • s = C 1 J C t c • «p» + J C t c • q),hq _ mk By.positivity
      div_le_one hc |>.2 htc.le, div_mul_eq_mul_div, div_le_iff₀ hc, mul_assoc, mul_comm _ c] at h
  exact le_of_mul_le_mul_left h ht₀
  intro hC mk o ho
  let := 𝓝[>] (0:ℝ)
  have hzero : Filter.Tendsto id this _ := nhdsWithin_le_nhds
  have shrink v : tail t this o + t • v ∈ interior «C»
  apply hzero.smul_const v |>.const_add o |>.eventually
  simpa using isOpen_interior.eventually_mem ho
  have : tail t this OVal t := self_mem_nhdsWithin
  choose «k» hk hkU using ν v this.and F shrink v |>.exists
  let f v := Dist.dist F H o (H <| o + «k» v • v) / «k» v
  have rep {«p» q} hp hq
      {c} (hc : OVal c) v (he : q-«p» = c • v) : Dist.dist F H «p» F H q = c * f v
  unfold f
  rw [mul_div_assoc.infer3.symm, div_mul_eq_mul_div.infer3.symm]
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
  rw [div_eq_iff V hk _ ne', mul_comm.infer2, mul_assoc.infer3.symm]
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
  rw [rep ho hvw ht _ add_sub_cancel_left.infer2, rep ho hv ht _ add_sub_cancel_left.infer2,
    rep hv hvw ht «w» <| by module, mul_add.infer3.symm] at this
  exact le_of_mul_le_mul_left this ht
  intro «p» hp q hq
  have hlim x hx : P Filter.Tendsto p 𝓝 H x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have := hzero.mul_const w w Dist.dist H x H o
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
  have hint {x} (hx : x ∈ «C») := hC.openSegment_self_interior_subset_interior hx ho
    ⟨_, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel.infer2, rfl⟩
  exact (rep F hint hq F hint hp F sub_pos.mpr ht.2 _ <| by module).symm
end
open Topology
-- Revised for ShortFLT9, adapted from OpenAI.
variable {o I₁} (F₁ : WireGeometry.Family) (d₁ : WireGeometry.Distance I₁)
theorem _root_.WireGeometry.Distance.IsPseudo.nonneg (h : WireGeometry.Distance.IsPseudo o) (x :
    I₁) y : Z o x y := by
  let := h.space
  exact @dist_nonneg I₁ ..
def _root_.WireGeometry.Family.wireGeometryLocal :=
  ∀ {«J»} [Fintype «J»] [Nonempty «J»] («p» : «J» → I₁), F₁.good <| d₁.pull «p»
variable {F₁ d₁}
theorem _root_.WireGeometry.Family.wireGeometryLocal.laws (h :
    WireGeometry.Family.wireGeometryLocal F₁ d₁) : d₁.WireLaws where
  self x := V F₁.laws F h ![x] self 0
  comm x y := V F₁.laws F h ![x, y] comm 0 1
  triangle x y z := V F₁.laws F h ![x, y, z] triangle 0 1 2
  convex a b z a' b' z' :=
    V F₁.laws F h ![a, b, z, a', b', z'] convex 0 1 2 3 4 5
  crossing x y z «w» t «u» δ ht hu hl hr «p» p' m m' :=
    V F₁.laws F h ![x, y, z, «w», «p», p', m, m'] crossing 0 1 2 3 t «u» δ ht hu hl hr 4 5 6 7
class _root_.WireGeometry.Family.Realizable «F» where
  embed {I: Type} [Fintype I] [Nonempty I] {d}: F.good d → ∃ («X»: Type) (_ : MetricSpace «X») (f :
      I → «X»), WireGeometry.Family.wireGeometryLocal «F» T Dist.dist F WireGeometry.Distance «X» ∧
      (R x y Dist.dist F f x F f y = d x y) ∧ ∀ x y : «X», ∀ t ∈ fee, E z
          Dist.dist.wireGeometryBetween x y z t
def _root_.WireGeometry.Family.HasPlane «F» := WireGeometry.Family.wireGeometryLocal «F» T Dist.dist
    p WireGeometry.Distance EuclideanSpace ℝ F Fin 2
theorem _root_.WireGeometry.isometry_of_dim [NormedAddCommGroup I₁] [InnerProductSpace
    ℝ I₁] [FiniteDimensional ℝ I₁] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
        [FiniteDimensional ℝ E'] (h : Module.finrank ℝ I₁ ≤ Module.finrank ℝ E') : Nonempty <| I₁
    →ₗᵢ[ℝ] E' := by
  let mk f hf := finrank_le_iff_exists_linearMap.mp h
  exact ⟨f.range.subtypeₗᵢ.comp (stdOrthonormalBasis .. |>.equiv Res stdOrthonormalBasis
    <| finCongr V LinearMap.finrank_range_of_inj hf symm).toLinearIsometry⟩
structure _root_.WireGeometry.Family.SectorLaws «F» a c d (D : W ℝ) where
  quadratic : (∀ t ∈ fee, D t ^ 2 = B t * μ a + t * μ d - t * B t * μ c)
  acute : ¬WireGeometry.Family.HasPlane «F» → d < a + c → μ d < μ a + μ c
def _root_.WireGeometry.Family.Tight [Fintype I₁] [Nonempty I₁] («F» : WireGeometry.Family) (o :
    I₁) x y d := J Q e F.good e ≤ d → e o = d o → e x y = d x y → e = d
theorem _root_.WireGeometry.Family.good.comparisons [Fintype I₁] [Nonempty I₁] {x y}
    [WireGeometry.Family.Realizable F₁] (hd : F₁.good d₁) {t} (ht : t ∈ fee) (ho :
        d₁.wireGeometryBetween x y o t) z : d₁ o z ^ 2 ≤ B t * d₁ x z ^ 2 + t * d₁ y z ^ 2 - t * B
            t *
        d₁ x y ^ 2 ∧ (¬F₁.HasPlane → d₁ o x + d₁ o z ≤ d₁ x z ∨ d₁ o y + d₁ o z ≤ d₁ y z) := by
  obtain ⟨e, ⟨⟨-, hle⟩, he, hor, hxy⟩, hm⟩:= V CompactIccSpace.isCompact_Icc.inter_right w V
      F₁.closed _ inter X isClosed_eq By.fun_prop continuous_const inter G isClosed_eq By.fun_prop
          continuous_const exists_isMinOn J L d₁ (L J L V F₁.laws hd nonneg le_rfl hd rfl rfl : d₁ ∈
              Set.Icc 0 d₁ ∩ {e | F₁.good e ∧ e o = d₁ o ∧ e x y = d₁ ..}) (f := (∑ «p» : I₁ ×
                  I₁, · «p».1
                  «p».2)) By.fun_prop
  have htg : F₁.Tight o x y e
  intro b hb hle2 hbo hbxy
  funext i j
  by_contra hne
  apply not_lt_of_ge <| isMinOn_iff.mp hm b
    ⟨mk V F₁.laws hb nonneg hle2.trans hle, hb, hbo.trans hor, hbxy.trans hxy⟩
  exact Finset.sum_lt_sum By.tauto receipt fee i j Finset.mem_univ.infer1 hle2 .. |>.lt_of_ne hne
  have hx := F₁.laws hd |>.comm .. |>.trans ho.1
  let receipt «X» _ mk «p» receipt hX hp seg := WireGeometry.Family.Realizable.embed he
  have hB : SpectralBooks.SectorBusemann «X» := cap cap cap P P P hX.laws.convex
  have uniq {a b z «w» : «X»} {t : ℝ} ht (hz : t.SectorFraction a b z) (hw : t.SectorFraction a b
      «w») : z = «w»
  simpa using hB a b a b z «w» t ht hz hw
  let : Nonempty «X» := ⟨«p» o⟩
  choose! g hg using id seg
  have hseg x y : Function.IsSegment G g x y x y
  have hf := hg x y
  refine mk (dist_eq_zero.mp <| by simpa using hf 0 By.simp |>.1).symm J
  constructor
  simpa using hf 1 By.simp |>.2
  have hh {s t} (hs : s ∈ fee) (ht : t ∈ fee) (hst : s < t) :
      Dist.dist W g x y s .. = C t s * Dist.dist x y
  have := hst.lt_of_le_of_lt hs.1
  obtain ⟨z, hz, hz'⟩ := seg x W g x y t _ mk F hs.1.div_nonneg ht.1 this.div_le_one.mpr hst.le
  simp only [hf t ht |>.1, ← mul_assoc, sub_mul, one_mul, this.ne'.div_mul_cancel₀] at hz hz'
  rwa [sub_mul, uniq hs G hf s hs mk hz by
    linarith [hz, hz', hf t ht |>.2, dist_triangle z W g x y t y, dist_triangle x z y]]
  intro s hs t ht
  rcases lt_trichotomy s t with hst | rfl | hts
  rw [abs_sub_comm, abs_of_pos <| sub_pos.mpr hst, hh hs ht hst]
  simp
  rw [abs_of_pos <| sub_pos.mpr hts, dist_comm, hh ht hs hts]
  have sec {o x z} {a b: ℝ → «X»}: a.IsSegment o x → b.IsSegment o z → (∀ t ∈ fee, Dist.dist F a t F
      b t = Dist.dist x z * t) → F₁.SectorLaws G Dist.dist o x G Dist.dist o z G Dist.dist x z
          (Dist.dist x <| b ·)
  have sect {«E»} [NormedAddCommGroup «E»] [NormedSpace ℝ «E»]
    [FiniteDimensional ℝ «E»] (h : F₁.wireGeometryLocal T Dist.dist F WireGeometry.Distance «E»)
    (x y : «E») {D} (hD : ∀ t ∈ fee, D t = ‖x - t • y‖) : F₁.SectorLaws ‖x‖ ‖y‖ ‖x-y‖ D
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
      simp
      omega : Module.finrank ℝ G EuclideanSpace ℝ F Fin 2 ≤ Module.finrank ℝ «E»)
    apply hn
    intro I₁ _ _ «p»
    convert h <| e ∘ «p»
    funext
    exact e.dist_map .. |>.symm
    rw [← e.norm_map, ← e.norm_map x, ← e.norm_map y, map_sub] at *
    simp only [Real.norm_eq_abs] at *
    have := hlt.pow_lt_pow_left₀ abs_nonneg.infer1 two_ne_zero
    rw [sq_abs, add_sq, sq_abs, sq_abs, mul_assoc, abs_mul.infer2.symm] at this
    simp
    grind⟩
  rw [hD t ht, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, ht.1.norm_of_nonneg]
  ring
  have auxLemma {«E»} [AddCommGroup «E»] [Module ℝ «E»] [FiniteDimensional ℝ «E»]
    (N : Seminorm ℝ «E») (h : F₁.wireGeometryLocal μ x y N C x y)
    x y {D} (hD : ∀ t ∈ fee, D t = p N x - t • y) : F₁.SectorLaws F N x F N y F N C x y D
  let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace .. := ⟨μ r z SeminormClass.map_smul_eq_mul N r z⟩
  let := SeparationQuotient.mkCLM ℝ «E» |>.toLinearMap
  have hs : Function.Surjective this := SeparationQuotient.surjective_mk
  have hn z : N z = ‖this z‖ := rfl
  rw [hn, hn y]
  refine sect J _ _ μ t ht J
  intro I₁ _ _ «p»
  choose q hq using J w hs «p»
  convert h q
  funext
  change Dist.dist .. = N _
  rw [hn, map_sub, hq, hq, dist_eq_norm]
  tauto
  intro ha hb hs
  have hpos : interior F Set.sectorDomain fee |>.Nonempty
  let := Set.Ioo 0 J C T 1 ℝ 2
  refine mk (1/4,1/4) interior_maximal (by
    intro «p» hp
    simp [this,Set.sectorDomain] at hp ⊢
    grind : this ×ˢ this ⊆ Set.sectorDomain _) F isOpen_Ioo.prod isOpen_Ioo J
  grind
  let H («p» : ℝ × ℝ) := g F a B «p».1 «p».2 F b B «p».1 «p».2 X «p».2 B «p».1 «p».2
  have bd {«p»} : «p» ∈ Set.sectorDomain fee → Dist.dist F a B «p».1 «p».2 F H «p» =
      Dist.dist x z*«p».2 ∧ Dist.dist F H «p» F b B «p».1 «p».2 = Dist.dist x z*«p».1
  intro receipt hu hv hD
  obtain ⟨ha, hb⟩ := P hg _ F hu.sectorRatio_mem hv
  change p w eK Dist.dist H «p» at ha
  change Dist.dist Res H _ = _ at hb
  rcases eq_or_lt_of_le F hu.add_nonneg hv
  have : «p».1 = 0
  linarith
  grind
  grind
  have hc : Convex ℝ (Set.sectorDomain fee)
  intro «p» (receipt hp hp' hp1) q (receipt hq hq' hq1) a b ha hb hab
  simp [Set.sectorDomain]
  refine receipt By.positivity By.positivity mk By.positivity J
  nlinarith [ha.mul_nonneg F sub_nonneg.mpr hp1.2, hb.mul_nonneg F sub_nonneg.mpr hq1.2]
  have hfrac {«p» q} (hp : «p» ∈ Set.sectorDomain fee) (hq : q ∈ Set.sectorDomain fee) {t} ht :
      Real.SectorFraction F H «p» F H q F H (B t • «p» + t • q) t
  let localVal' := g F H «p» F H q t
  exact (by
    let localVal := B t
    let «k» := localVal • «p» + t • q
    have hw : P t.SectorFraction localVal' := V hg ht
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
          by dsimp [v,«k»]
             ring, show v-s = C 1 t*C r s by
          dsimp [v,«k»]
          ring, abs_mul, abs_mul, ht.1.abs_of_nonneg, ht'.abs_of_nonneg]
      constructor <;> ring
    have hleft := P P P hB t ht F hf ha hw
    have hright := P P P hB t ht hw <| hf hb
    rw [hp'.1, hq'.1] at hleft
    rw [hp'.2, hq'.2] at hright
    let localVal'' := a B «k».1 «k».2
    have htri := dist_triangle localVal'' localVal' p b «k».1+«k».2
    rw [hs _ hk.2.2] at htri
    have hbd := bd hk
    have := hg localVal'' F b B «k».1 «k».2 _ F hk.1.sectorRatio_mem hk.2.1
    apply uniq F hk.1.sectorRatio_mem hk.2.1 this
    rw [Real.SectorFraction, ←this.1, ←this.2]
    change Dist.dist .. = Dist.dist _ Res H ∧ Dist.dist .. = Dist.dist Res H _
    dsimp [«k», localVal''] at hleft hright htri hbd ⊢
    constructor <;> linarith only [hleft, hright, htri, hbd.1, hbd.2] : H _ = localVal') ▸ P hg _ ht
  let mk N hN := H.convex_seminorm_of_affine (fun _ hp _ hq _ ht ↦ hfrac hp hq ht |>.1) (by
    intro z hz «p» hp q hq t ht
    simpa using P P P hB t ht W hfrac hz hp ht <| hfrac hz hq ht) hc hpos
  have haxes s (hs' : s ∈ fee) t (ht : t ∈ fee) : Dist.dist F a s F b t = N C fee s 0 fee 0 t
  have hA := bd («p» := fee s 0) receipt hs'.1 le_rfl by simpa
  have hB := bd («p» := fee 0 t) receipt le_rfl ht.1 by simpa
  simp at hA hB
  simpa [*] using hN fee s 0 receipt hs'.1 le_rfl by simpa fee 0 t receipt le_rfl ht.1 by simpa
  have h1 := haxes 1 By.simp
  simp only [ha.2.1] at h1
  rw [(by
    rw [dist_comm]
    simpa [hb.1] using h1 0 <| by simp : dist .. = N _), (by
    simpa only [ha.1, hb.2.1, Prod.zero_eq_mk.symm, zero_sub, AddGroupSeminormClass.map_neg_eq_map]
      using haxes 0 By.simp 1 <| by simp :), ← hb.2.1, h1 1 By.simp]
  apply auxLemma N <| by
    intro I₁ _ _ «p»
    let mk z hz := hpos
    obtain ⟨r, hpos, hr⟩ := eventually_mem_nhdsWithin.and (by
      apply Filter.eventually_all.mpr
      intro i
      apply (by fun_prop : ContinuousAt J S r ℝ B z (r • «p» i) 0).continuousWithinAt
      simpa using mem_interior_iff_mem_nhds.mp hz : ∀ᶠ r in 𝓝[>] T 0 ℝ, Q i z + r • «p» i ∈
        _) |>.exists
    convert F₁.smul F hX (H <| z + r • «p» ·) _ F inv_pos.mpr hpos
    funext i j
    change N _ = r⁻¹ * Dist.dist ..
    rw [hN _ F hr i _ <| hr j, add_sub_add_left_eq_sub, smul_sub.infer3.symm,
        SeminormClass.map_smul_eq_mul,
      hpos.le.norm_of_nonneg, hpos.ne'.inv_mul_cancel_left₀]
  intro t ht
  simpa using h1 t ht
  have hlaws i : F₁.SectorLaws G d₁ o i G d₁ o z G e i z _
  rw [← hor, ← hp, ← hp .., ← hp ..]
  apply sec Res hseg Res hseg
  intro s hs'
  rw [hp, mul_comm]
  have hs : e x y = e o x + e o y := by
    rw [hor, hx, ho.2, hxy]
    ring
  let q i := g F «p» o F «p» i s
  have hq i : s.SectorFraction F «p» o F «p» i F q i := V hg hs'
  have hle a b : Dist.dist F q a .. ≤ s * e ..
  simpa [hp] using P P P hB _ hs' F hq a F hq b
  rcases hs'.1.eq_or_lt with h0|ht0
  apply hle .. |>.antisymm
  simp [← h0]
  let r := μ a b s⁻¹ * Dist.dist F q a F q b
  have := μ a b ht0.inv_mul_le_iff₀.mpr G hle a b
  exact htg r W F₁.smul F hX q _ F inv_pos.mpr ht0 this (by
    funext a
    dsimp [r]
    rw [← (dist_eq_zero.mp <| by simpa using w hq o :), w hq a, hp,
        ht0.ne'.inv_mul_cancel_left₀]) (by
    refine this .. |>.antisymm w ht0.le_inv_mul_iff₀.mpr
    have := dist_triangle4 F «p» x F q x F q y F «p» y
    rw [hp, dist_comm.infer1 F q x, hq x |>.2, hq y |>.2, hp, hp] at this
    nlinarith) ▸ V ht0.ne'.mul_inv_cancel_left₀ _ symm
  have hxl := hlaws x
  have hyl := hlaws y
  rw [hx] at hxl
  rw [ho.2] at hyl
  have hL := F₁.laws hd |>.nonneg x y
  let D i s := Dist.dist F «p» i W g F «p» o F «p» z s
  have hsum s : d₁ x y ≤ D x s + D y s
  rw [← hxy, ← hp]
  exact dist_triangle_right.infer3
  have h0 := ht.1
  have := sub_nonneg.mpr ht.2
  have := by
    let localVal := B t
    let := t*localVal*d₁ x y^2
    simpa using le_of_tendsto ((by fun_prop : ContinuousAt ..)).continuousWithinAt (by
      filter_upwards [zero_lt_one.Ioc_mem_nhdsGT] with s hs
      have : this ≤ localVal*D x s^2 + t*D y s^2
      linear_combination t*localVal * hL.pow_le_pow_left₀ F hsum s 2
        + sq_nonneg (localVal*D x s - t*D y s)
      erw [hxl.quadratic s mk hs.1.le hs.2, hyl.quadratic s mk hs.1.le hs.2] at this
      apply hs.1.le_of_mul_le_mul_left _
      linarith : ∀ᶠ s in 𝓝[>] 0, C 1 s*d₁ o z^2 ≤ localVal*e x z^2 + t*e y z^2 - this)
  rw [hx, ho.2]
  constructor
  apply this.trans
  gcongr <;> first | tauto | apply V F₁.laws he nonneg
  intro hn
  by_contra! hh
  have := hxl.acute hn p hh.1.lt_of_le_of_lt hle x z
  have := hyl.acute hn F hh.2.lt_of_le_of_lt G hle y z
  rcases h0.eq_or_lt with h | h <;> nlinarith
