-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Basic
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Displacement
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
section
open Tensor TensorPrice Set Filter Topology
open scoped Classical
variable {K «S»} [Field K]
/-- Planar and minimal among such. -/
structure Base (H : Price K Plane)  where
  dist : H.d = dist
  minimal p : p.d = Dist.dist → (Q x p x ≤ H x) → p = H

lemma minimal {D : Set <| Price K «S»} : IsCompact D → D.Nonempty → ∃ p ∈ D, Local q D (Q x q x
    ≤ p x) → q = p :=
  by
  intro h hne
  let : PartialOrder <| Price K «S» :=
    PartialOrder.lift (OrderDual.toDual ·.1) Subtype.val_injective
  obtain ⟨p₀, hp₀⟩ := hne
  refine zorn_le_nonempty₀ D J p₀ hp₀ |>.elim fun p mk _ m =>
    receipt p m.prop names _ g «k» m.eq_of_le g «k» |>.symm
  intro c hc hc' y hy
  have : Nonempty c := .intro mk y hy
  have := hc'.directedOn.isDirectedOrder
  obtain ⟨p, hp, hp'⟩ := h.exists_mapClusterPt (f := atTop)
    <| le_principal_iff.mpr <| mem_map.mpr <| Eventually.of_forall fun x : c => hc x.2
  use p, hp
  intro z hz x
  exact X isClosed_le F Price.continuous_eval x continuous_const mem_of_mapClusterPt
    hp'
    <| eventually_ge_atTop T G .«mk» z hz c |>.mono μ _ g g x

lemma base (ex : ∃ H : Price K Plane, H.d = dist) : ∃ H : Price K Plane, Base H :=
  let receipt H h m := minimal F Geodesic.proper.isCompact_preimage isCompact_singleton ex
  receipt H h m

section
variable {p : Price K Plane}
lemma Homog.place (h : Homog p) {t } (ht : Z t)
    (v : «S» → Plane) x : p.pull (t • v ·) x = t * p.pull v x := by
  rw [show (t • v ·) = (t • ·) ∘ v from rfl, Price.pull_comp]
  exact h _ ht _

def zoom (p : Price K Plane) {t : ℝ} (ht : OVal t) :=
  by
  apply (p.pull (t • ·)).scale t⁻¹
  positivity
lemma zoom_d (h : p.d = dist) {t } (ht : OVal t) :
    X zoom p ht d = dist := by
  funext
  rw [zoom, Price.d_scale, Price.d_pull, h, dist_smul₀, Real.norm_of_nonneg ht.le,
    inv_mul_cancel_left₀ ht.ne']
end

section
variable {p : Price K Plane}
lemma convex (h : p.d = dist) (f g : «S» → Plane) {t } (ht : t ∈ Icc 0 1) x :
    p.pull (ν i C 1 t • f i + t • g i) x ≤
      C 1 t * p.pull f x + t * p.pull g x := by
  apply Geodesic.joint p f g _ ht ..
  intro
  rw [h, ← AffineMap.lineMap_apply_module]
  constructor
  rw [dist_left_lineMap, Real.norm_of_nonneg ht.1]
  rw [dist_lineMap_right, Real.norm_of_nonneg <| sub_nonneg.mpr ht.2]

lemma Base.homog (h : Base p) : Homog p :=
  (by
    have small t (ht : OVal t) (hle : t ≤ 1) x : p.pull (t • ·) x = t * p x
    rw [← inv_mul_eq_iff_eq_mul₀ ht.ne']
    exact congrArg (· x) <| (μ ht hle h.minimal _ G zoom_d h.dist ht
        <| by
          intro x
          rw [zoom, Price.scale_apply, inv_mul_le_iff₀ ht]
          have g := convex h.dist (k 0) id ⟨ht.le, hle⟩ x
          rw [Geodesic.pull_id, show p.pull _ x = 0 from Price.colocate ..] at g
          simpa   using g) ht hle
    intro t ht x
    rcases ht.eq_or_lt with rfl|ht
    simp; exact Price.colocate ..
    rcases le_total t 1 with le|le
    exact small t ht le x
    have g := small _ (by positivity) F inv_le_one_of_one_le₀ le <| Obj.map (t • ·) x
    rw [Price.pull_apply, Obj.map_map, show (t⁻¹ • ·) ∘ (t • ·) = id from
      funext k inv_smul_smul₀ ht.ne' _, Obj.map_id] at g
    exact inv_mul_eq_iff_eq_mul₀ ht.ne' |>.mp g.symm : Homog p)
end

/-! ### Finite test for minimality -/

/-- Placement already large enough to certify the needed lower bound,
using a finite test list. -/
def Certified (H : Price K Plane) (v : «S» → Plane) («T» : Obj K «S»)
    (L : Finset <| Obj K «S») (η : ℝ)  :=
  ∀ q : Price ..,
    (R i j |q.d i j - dist F v i F v j| ≤ η) →
    (Local x L q x ≤ H.pull v x + η) →
    H.pull v «T» - 1/8 ≤ q «T»

lemma compactness {H } (h : Base H) tgt :
    ∃ (A : Finset Plane) («B» : Finset _) (η : ℝ), OVal η ∧ η ≤ 1/4 ∧
      ∀ p : Price K Plane,
        (Local a A Local b A |p.d a b - dist a b| ≤ η) →
        (Local x «B» p x ≤ H x + η) → H tgt - 1/8 ≤ p tgt := by
  by_contra! bad
  -- Take a sufficiently fine net of counterexamples.
  let «J» := Finset Plane × Finset G Obj K Plane × ℕ
  let «F» : Ultrafilter «J» := Ultrafilter.of <| atTop ×ˢ atTop ×ˢ atTop
  have f : T «F» F Filter «J» ≤ atTop ×ˢ atTop ×ˢ atTop := Ultrafilter.of_le _
  have ta  := tendsto_fst.mono_left f
  let η (i : «J»)  := min cap 1  T u i.2.2 ℝ <| 1/4
  choose p hd hb hlo using ν i bad i.1 i.2.1 F η i (by positivity) <| min_le_right ..
  have lim  := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp <| tendsto_snd.comp
      tendsto_snd |>.mono_left f).min
      <| tendsto_const_nhds (x := T 1 ℝ /4)
    rwa [min_eq_left <| by norm_num] at this
  -- Compactness via distance projection being proper.
  obtain ⟨q, hq, lq⟩ := Geodesic.proper.ultrafilter_le_nhds_of_tendsto (by
    refine tendsto_map'_iff.mpr <| tendsto_pi_nhds.mpr ν a tendsto_pi_nhds.mpr ν b
        tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero'
        (Eventually.of_forall k dist_nonneg) J lim
    filter_upwards [ta.eventually <| eventually_finset_mem_atTop a,
      ta.eventually <| eventually_finset_mem_atTop b] with i ha hb'
    exact hd i a ha b hb' : Tendsto Price.d (F.map p : Filter <| Price K Plane) <| 𝓝 dist)
  have l x := Price.continuous_eval x |>.tendsto q |>.comp <| lq
  have eq  := by
    apply h.minimal q hq
    intro x
    rw [← add_zero <| H x]
    apply le_of_tendsto_of_tendsto F l x <| tendsto_const_nhds.add lim
    filter_upwards [tendsto_fst.comp tendsto_snd |>.mono_left f |>.eventually <|
      eventually_finset_mem_atTop x] with i hi
    exact hb i x hi
  have low := le_of_tendsto' F l tgt (hlo · |>.le)
  grind

/-! ### Reduction to certified placement -/

variable {ι «B»}
section
variable (d : Device K ι «B») («k» : «S» → ι)
abbrev Device.reindex :=
  { d with tile := (d.tile · ∘ «k») }
lemma Device.place_map i «T» :
    d.place i G Obj.map «k» «T» = V d.reindex «k» place i «T» := Obj.map_map ..
end
lemma Good.reindex {H } {«w» : Outline H}
    {v «k» «T» } {L : Finset <| Obj K «S»}
    {L' } {d : Device K ι w.B} (g : Good «w» v G Obj.map «k» «T» L' d)
    (h : Local x L Obj.map «k» x ∈ L') :
    Good «w» (v ∘ «k») «T» L <| d.reindex «k» where
  sparse := g.sparse
  lower q hq := by
    have := g.lower q hq
    simp_rw [Device.place_map] at this
    rwa [Price.pull_comp]
  upper f p hp := by
    obtain ⟨q, eq, bound, e, nn, le, tile⟩ := g.upper f p hp
    use q, eq, bound, e, nn, le
    intro i x hx
    specialize tile i _ <| h x hx
    rw [Device.place_map] at tile
    rwa [Price.pull_comp]
  rough f p := by
    obtain ⟨q, eq, bound, tile⟩ := g.rough ..
    use q, eq, bound
    intro i x
    rw [← Device.place_map]
    exact tile ..

/-- Data after enlarging placement. -/
structure Challenge K ι [Field K] where
  H : Price K Plane
  base : Base H
  v : ι → Plane
  «T» : Obj K ι
  L : Finset _
  target : «T» ∈ L
  η : ℝ
  pos : OVal η
  le : η ≤ 1/4
  cert : Certified H v «T» L η

def Challenge.Won (c : Challenge K ι)  :=
  ∃ «w» : Outline c.H, Q t E d t ≤ d.N ∧ Good «w» c.v c.T c.L d
lemma reduction (win : ∀ {ι } [Fintype ι] [Nonempty ι] (c : Challenge K ι), c.Won)
    {H : Price K Plane} : Base H → Square H := by
  intro h «S» _ _ s «T» L
  obtain ⟨ι,_,_, v, «k», rfl, «B», η, pos, le, cert⟩ : ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (v : ι → Plane) («k» : «S» → ι),
    v ∘ «k» = s ∧ ∃ L η, OVal η ∧ η ≤ 1/4 ∧ Certified H v G Obj.map «k» «T» L η
  obtain ⟨A, «B», η, hη, le, g⟩ := compactness h _
  let D := insert 0 <| range s ∪ A ∪ ⋃ x ∈ «B», x.supp
  let v : D → Plane := Subtype.val
  let f := Function.invFun v
  have e {a} ha : v _ = a := Function.invFun_eq mk G .«mk» _ ha rfl
  have vk : v ∘ f ∘ s = s := funext (e <| .inr <| .inl <| .inl <| mem_range_self ·)
  use D, (finite_range s |>.union A.finite_toSet |>.union <| B.finite_toSet.biUnion
      μ x _ x.finite_supp).insert _ |>.fintype, .intro mk 0 mem_insert .., v, f ∘ s, vk,
          B.image
        <| Obj.map f, η, hη, le
  intro q dq test
  rw [Price.pull_apply, Obj.map_map, vk, ← Obj.map_map]
  apply g <| q.pull f
  intro a ha b hb
  specialize dq F f a <| f b
  rw [w e .inr w .inl .inr ha, w e .inr w .inl .inr hb] at dq
  rwa [Price.d_pull]
  intro x hx
  specialize test _ <| Finset.mem_image_of_mem _ hx
  have eq : EqOn (v ∘ f) id x.supp := μ _ hi e <| .inr <| .inr <| mem_iUnion₂_of_mem hx hi
  simpa  [Obj.map_map, Obj.map_congr eq, Obj.map_id] using test
  obtain ⟨«w», p⟩ := win ⟨H, h, v, _, _, Finset.mem_insert_self .., η, pos, le,
      names q g e cert q g μ x hx e x
        <| Finset.mem_insert_of_mem <| Finset.mem_union_left _ hx⟩
  use «w»
  intro t
  obtain ⟨d, large, good⟩ := p t
  use d.reindex «k»
  constructor
  assumption
  exact good.reindex μ x hx Finset.mem_insert_of_mem
          <| Finset.mem_union_right _ <| Finset.mem_image_of_mem _ hx
end

/-!
## Scaffold

Labels per bin, covering boundary pins as well as hidden sites,
repeated. On top of the expense of pin-only labels (β, or close),
an extension can spend some excess; but if the excess is moderate then
every hidden site is close to its bin's pin. This is the role of the
repetition.

Also here: preparation of the neighborhood and device.
-/

open Tensor TensorPrice Finset Filter Topology
open scoped Classical
variable {K ι} [Field K] [Fintype ι] (r b : Batch)
/-- Surface scale. -/
def «J» (ι : Type) [Fintype ι] r b := N r b ^ C F Fintype.card ι 1

/-- Total label count divided by J. -/
def budget ι [Fintype ι] r := Fintype.card G Cell ι r * r.side
lemma J_pos ι [Fintype ι] r b : OVal «J» ι r b := pow_pos Res N_pos _
lemma tiles [Nonempty ι] : Fintype.card W Tile ι r b = N r b * «J» ι r b := by
  rw [Fintype.card_coe, card_grid, «J», ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]

abbrev Slots ι [Fintype ι] r b := Cell ι r × Fin M r.side W «J» ι r b

variable (K ι)
abbrev scaffold  :=
  Raw.pi fun s : Slots ι r b => Raw.label K G span b s.1 <| Fin 2
lemma support x : (scaffold ..).val x ≠ 0 → (scaffold K ..).val x = 1 ∧
      ∃ f : Slots ι r b → Fin 2, x = μ s _ f s := by
  intro h
  have «k» s  := by
    by_contra e
    exact prod_ne_zero_iff.mp h s F mem_univ _ <| ite_eq_right e
  constructor
  exact prod_eq_one μ s _ ite_eq_left <| «k» s
  use (x · <| .inl boxZero), funext ν s funext k «k» ..

lemma sparse : V Function.support (scaffold K ι r b).val ncard ≤ eK (budget ι r * «J» ι r b) := by
  refine (Set.ncard_le_ncard <| by
    intro x hx
    obtain ⟨f, rfl⟩ := support K ι r b x hx |>.2
    use f
    constructor
    exact trivial
    rfl).trans <| Set.ncard_image_le Set.finite_univ |>.trans J
  simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Slots, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, budget, mul_assoc, le_refl]

abbrev device [Nonempty ι] : Device K ι <| Boundary ι r := ⟨_,
    _,
    N_pos ..,
    J_pos ..,
    _,
    tiles ..,
    _,
    place,
    scaffold K ι r b,
    by
        simpa only [Raw.pi_obj] using prod_ne_zero_iff.mpr μ _ _ Raw.label_ne _ _ _,
    ν x or_iff_not_imp_left.mpr (support _ _ _ _ x · |>.1)⟩

variable {K ι r b}
/-- Baseline expense from corners (divided by J). -/
def baseline (p : Price K <| Boundary ι r)  := r.side * S c p.width F pins c

lemma continuous_baseline : Continuous (baseline : Price K G Boundary ι r → _) :=
  continuous_const.mul <| continuous_finsetSum _ μ _ _ Price.continuous_eval _
lemma expense (q : Price ..) :
    q (scaffold K ι r b).obj =
      «J» ι r b * (r.side * S c q.width G span b c) := by
  rw [Raw.pi_obj, q.prod, Fintype.sum_prod_type]
  change S c S _ q.width G span b c = _
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← mul_sum]
  ring
  exact μ _ _ Raw.label_ne _ _ _

lemma expense_le (q : Price ..)
    (h : Q c q.width G span b c ≤ V q.pull Sum.inl width F pins c) :
    q (scaffold K ι r b).obj ≤ «J» ι r b * baseline F q.pull Sum.inl := by
  rw [expense, baseline]
  gcongr
  exact h c

lemma pins_le (q : Price K <| Sites ι r b) c :
    V q.pull Sum.inl width F pins c ≤ q.width G span b c := by
  simp
  apply Price.width_mono
  rintro _ ⟨z, rfl⟩
  use .inl z
  rfl

lemma expense_ge (q : Price K <| Sites ..) :
    «J» ι r b * baseline F q.pull Sum.inl ≤ q (scaffold K ι r b).obj := by
  rw [expense, baseline]
  gcongr
  exact pins_le ..

lemma rough [Nonempty ι] {B' } f p :
    ∃ q' : Price K <| B' ⊕ Hidden .., q'.pull Sum.inl = p ∧
      let q := q'.pull <| Sum.map f id
      q (scaffold ..).obj ≤ budget ι r * «J» ι r b * p.width f ∧
        R i «W» q (device K ι r b |>.place i «W») = 0 := by
  let a := anchor (ι := ι) r 0
  let «k» : B' ⊕ Hidden ι r b → B' := Sum.elim id k f a
  use p.pull «k»
  constructor
  rw [← Price.pull_comp]; exact Geodesic.pull_id p
  rw [← Price.pull_comp]
  have hw c : (p.pull <| «k» ∘ Sum.map f id).width G span b c ≤ p.width f
  rw [Price.width_pull]
  apply Price.width_mono
  rintro _ ⟨z|x, rfl⟩
  use pins c z
  rfl
  use a
  rfl
  constructor
  rw [expense]
  calc
    _ ≤ «J» .. * (r.side * S _ p.width f) := by
      gcongr ; exact hw c
    _ = _ := by rw [sum_const, card_univ, budget, Nat.cast_mul]; ring
  intro i «W»
  rw [Price.pull_apply, Device.place, Obj.map_map]
  exact Price.colocate ..

namespace Challenge
variable (c : Challenge K ι)
def price  := c.H.pull c.v
def ref r := c.H.pull <| refPos r c.v

/-- Boundary price close to reference tests. -/
structure Near (p : Price K _)  where
  pairs i j : |p.d i j - dist W refPos r c.v i W refPos r c.v j| ≤ r.h ^ 3
  estimate : |baseline p - baseline F c.ref r| ≤ 1/8
  remote «W» : «W» ∈ c.L → r.h * p.pull F far r «W» ≤ c.price «W» + c.η

lemma eventually_abs {A } [TopologicalSpace A] x {f : A → ℝ}
    (hf : Continuous f) {ε } (hε : OVal ε) : tail y F 𝓝 x |f y - f x| ≤ ε :=
  hf.tendsto x |>.eventually <| Metric.closedBall_mem_nhds _ hε

abbrev outline (r : Batch) : Outline c.H := ⟨_,
    _,
    receipt _ _ ref_unit ..,
    {p | c.Near p},
    (by
      have auxLemma r «W» : r.h * V c.ref r pull F far r «W» = c.price «W»
      rw [ref, ← Price.pull_comp]
      have e : refPos r c.v ∘ far r = (T r.n ℝ • c.v ·) := rfl
      rw [e, c.base.homog.place r.pos_real.le, ← mul_assoc, mul_comm r.h, r.n_mul_h, one_mul, price]
      filter_upwards [(by
        refine eventually_all.mpr ν i eventually_all.mpr ν j J
        rw [← c.base.dist, ← Price.d_pull]
        exact eventually_abs _ Res Price.continuous_d
            <| pow_pos r.hpos _: tail p F 𝓝 _ R i j |p.d i j - dist W refPos r c.v i W refPos r
            c.v j| ≤ r.h ^ 3),eventually_abs _
            continuous_baseline (ε := 1/8) <| by norm_num, (by
        apply eventually_all_finset _ |>.mpr
        intro «W» _
        have cont : Continuous fun p : Price .. => r.h * p.pull F far r «W» :=
          continuous_const.mul <| Price.continuous_eval _
        exact cont.tendsto _ |>.eventually
          <| ge_mem_nhds <| by rw [auxLemma]; exact lt_add_of_pos_right _ c.pos: tail p F 𝓝 _
              Local «W» c.L r.h * p.pull F far r «W» ≤ c.price «W» + c.η)]
        with p hp' hb h'
      use hp' : tail p w 𝓝 c.ref r c.Near p),
    baseline <| c.ref r,
    mul_nonneg (by positivity) <| sum_nonneg μ _ _ c.ref r |>.width_nonneg _,
    budget ι r⟩

/-- Coefficient of allowed distance to designated anchor, in bin units. -/
def allowance  := Fintype.card F Corner ι * u F extent c.v + c.price c.T
lemma allowance_nonneg : Z c.allowance := by
  have := extent_nonneg c.v
  have := c.price.nonneg c.T
  unfold allowance; positivity

variable {c}

lemma Near.close {q : Price K <| Sites ..} (h : c.Near <| q.pull Sum.inl)
    (low : q (scaffold ..).obj ≤
      «J» ι r b * B w baseline q.pull Sum.inl F c.price c.T) (x : Hidden ι r b) :
    q.d F .inr x F .inl W mark r b x.val ≤ r.h^2 * c.allowance := by
  let i : Cell .. := mk _ cell_box b.pos x.2
  apply (Price.d_width q G span b i (.inr mk x rfl) <| .inl boxZero).trans
  rw [allowance, mul_add]
  exact (sub_le_iff_le_add'.mp <| by
    rw [expense, w mul_le_mul_iff_right₀ Nat.cast_pos.mpr Res J_pos, ← sub_le_iff_le_add',
      baseline, ← mul_sub, ← sum_sub_distrib] at low
    rw [← r.inv_side, le_inv_mul_iff₀ <| Nat.cast_pos.mpr r.side_pos]
    refine le_trans (mul_le_mul_of_nonneg_left J <| by positivity) low
    exact single_le_sum (μ i _ sub_nonneg.mpr <| pins_le q i) <| mem_univ i).trans
        <| add_le_add (by
          apply (Price.width_star _ _ <| anchor ..).trans
          calc
            _ ≤ S _ (r.h^2 * extent c.v + r.h^2) := by
              apply sum_le_sum
              intro z _
              apply sub_le_iff_le_add'.mp (abs_le.mp <| h.pairs ..).2 |>.trans
              exact add_le_add Res ref_pins
                <| pow_le_pow_of_le_one r.hpos.le r.h_le <| by decide
            _ = _ := by simp; ring) le_rfl

lemma Near.net {«X» } [MetricSpace «X»] {p : Price ..} (e : p.d = dist)
    {A : Boundary ι r → «X»} (h : c.Near <| p.pull A) : Net c.v A := by
  intro a b
  rw [← e, ← Price.d_pull]
  exact h.pairs ..
end Challenge

/-! ### Smoothing controls prices -/

def stencil {ι «X» } : Mesh ι «X» → (ι → ℕ) → ι → «X» := names g x i g <| x + step i 1

variable {«X»}
/-- Fill in hidden positions. -/
def fill b (A : Boundary ι r → «X») (g : Mesh ι «X») : Sites ι r b → «X» :=
  Sum.elim A ν x g x.val
lemma tile_fill [Nonempty ι] (p : Price ..)
    A (g : Mesh ι «X») (x : Tile ..) «T» :
    p.pull W fill b A g (device K ι r b |>.place x «T») =
      p.pull G stencil g x.val «T» := by
  rw [Device.place, Price.pull_apply, Obj.map_map]
  rfl

open CAT
variable [MetricSpace «X»] [Space «X»] {p : Price K «X»}
lemma Smooth.sum (e : p.d = dist) {l m n f g }
    (h : Smooth l f g) (hm : m+l ≤ n) «T» :
    ∑ x ∈ grid ι m, p.pull G stencil g x «T» ≤
      ∑ x ∈ grid ι n, p.pull G stencil f x «T» := by
  apply h _
  intro y hy
  calc
    _ = ∑ z ∈ (grid ..).image _, p.pull G stencil f z «T» := by
      rw [sum_image fun _ _ _ _ => add_right_cancel]
      apply sum_congr rfl
      intro x _
      rw [show stencil (ν t f _) x = stencil f _ from
        funext ν i congrArg f <| add_right_comm ..]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ names _ _ _ Price.nonneg ..
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_grid.mpr ν i X add_lt_add_of_lt_of_le G mem_grid.mp hx i G mem_box.mp hy i
          trans_le hm
  intro «u» v hu hv
  apply (sum_le_sum μ x _ Geodesic.chord p e G stencil «u» x G stencil v x ..).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, coe_halfTime]
  linarith

omit [MetricSpace «X»] [Space «X»] in
lemma boundary_fill b (A : Boundary ι r → «X») g :
    V p.pull W fill b A g pull Sum.inl = p.pull A := Price.pull_comp .. |>.symm
lemma Smooth.expense (e : p.d = dist) {A g} : Smooth b.n (A ∘ mark r b) g → p.pull W fill b A g
    (scaffold K ι ..).obj ≤
      «J» ι r b * baseline F p.pull A := by
  intro h
  apply h _
  intro y hy
  rw [← boundary_fill ..]
  apply expense_le
  intro c
  simp
  apply Price.width_mono
  rintro _ ⟨z|x, rfl⟩
  use z
  rfl
  obtain ⟨z, hz, eq⟩ := cell_add b.pos x.val.val hy
  use .«mk» z hz
  change A Res anchor = A Res anchor
  rw [eq, x.property]
  intro «u» v hu hv
  rw [(by
    ext i
    cases i with
    | inl i => exact chord_same .. |>.symm
    | inr => rfl : fill b A _ = ν i chord (fill b A «u» i) (fill b A v i) halfTime)]
  apply Geodesic.chord p e .. |>.trans
  rw [coe_halfTime]
  linarith
