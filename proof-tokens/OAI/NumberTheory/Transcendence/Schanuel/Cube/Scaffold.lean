-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Basic
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Displacement
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
section
open Tensor TensorPrice Set Filter Topology
open scoped Classical
variable {K S : Type} [Field K]
/-- Planar and minimal among such. -/
structure Base (H : Price K Plane)  where
  dist : H.d = dist
  minimal p : p.d = Dist.dist → (∀ x, p x ≤ H x) → p = H

lemma minimal {D : Set <| Price K S} (h : IsCompact D) (hne : D.Nonempty) :
    ∃ p ∈ D, ∀ q ∈ D, (∀ x, q x ≤ p x) → q = p := by
  let : PartialOrder <| Price K S :=
    PartialOrder.lift (fun p => OrderDual.toDual p.1) Subtype.val_injective
  obtain ⟨p₀, hp₀⟩ := hne
  refine (zorn_le_nonempty₀ D ?_ p₀ hp₀).elim fun p ⟨_, m⟩ =>
    ⟨p, m.prop, fun _ g k => (m.eq_of_le g k).symm⟩
  intro c hc hc' y hy
  have : Nonempty c := .intro ⟨y, hy⟩
  have := hc'.directedOn.isDirectedOrder
  obtain ⟨p, hp, hp'⟩ := h.exists_mapClusterPt (f := atTop) 
    <| le_principal_iff.mpr <| mem_map.mpr <| Eventually.of_forall fun x : c => hc x.2
  use p, hp
  intro z hz x
  exact (isClosed_le (Price.continuous_eval x) <| continuous_const ).mem_of_mapClusterPt
    hp'
    <| (eventually_ge_atTop (.mk z hz : c)).mono fun _ g => g x

lemma compact_plane : IsCompact {p : Price K Plane | p.d = dist} :=
  Geodesic.proper.isCompact_preimage <| isCompact_singleton 
lemma base (ex : ∃ H : Price K Plane, H.d = dist) : ∃ H : Price K Plane, Base H :=
  let ⟨H, h, m⟩ := minimal compact_plane ex
  ⟨H, h, m⟩

lemma Homog.place {p : Price K Plane} (h : Homog p) {t } (ht : 0 ≤ t)
    (v : S → Plane) x : p.pull (fun i => t • v i) x = t * p.pull v x := by
  rw [show (fun i => t • v i) = (t • ·) ∘ v from rfl, Price.pull_comp]
  exact h _ ht _

def zoom (p : Price K Plane) {t : ℝ} (ht : 0 < t) :=
  by
  apply (p.pull (t • ·)).scale t⁻¹
  positivity
lemma zoom_d {p : Price K Plane} (h : p.d = dist) {t } (ht : 0 < t) :
    (zoom p ht).d = dist := by
  funext 
  rw [zoom, Price.d_scale, Price.d_pull, h, dist_smul₀, Real.norm_of_nonneg ht.le,
    inv_mul_cancel_left₀ ht.ne']

section
variable {p : Price K Plane}
lemma convex (h : p.d = dist) (f g : S → Plane) {t } (ht : t ∈ Icc 0 1) x :
    p.pull (fun i => (1-t) • f i + t • g i) x ≤
      (1-t) * p.pull f x + t * p.pull g x := by
  apply Geodesic.joint p f g _ ht ..
  intro 
  rw [h, ← AffineMap.lineMap_apply_module]
  constructor
  rw [dist_left_lineMap, Real.norm_of_nonneg ht.1]
  rw [dist_lineMap_right, Real.norm_of_nonneg <| sub_nonneg.mpr ht.2]

lemma zoom_le (h : p.d = dist) {t } (ht : 0 < t) (hle : t ≤ 1)
    x : zoom p ht x ≤ p x := by
  rw [zoom, Price.scale_apply, inv_mul_le_iff₀ ht]
  have g := convex h (fun _ => 0) id ⟨ht.le, hle⟩ x
  rw [Geodesic.pull_id, show p.pull _ x = 0 from Price.colocate ..] at g
  simpa   using g

lemma homogeneous (h : ∀ {t } (ht : 0 < t), t ≤ 1 → zoom p ht = p) : Homog p := by
  have small t (ht : 0 < t) (hle : t ≤ 1) x : p.pull (t • ·) x = t * p x
  rw [← inv_mul_eq_iff_eq_mul₀ ht.ne']
  exact congrArg (fun q  => q x) <| h ht hle
  intro t ht x
  rcases ht.eq_or_lt with rfl|ht
  simp; exact Price.colocate ..
  rcases le_total t 1 with le|le
  exact small t ht le x
  have g := small _ (by positivity) (inv_le_one_of_one_le₀ le) <| Obj.map (t • ·) x
  rw [Price.pull_apply, Obj.map_map, show (t⁻¹ • ·) ∘ (t • ·) = id from
    funext fun _ => inv_smul_smul₀ ht.ne' _, Obj.map_id] at g
  exact (inv_mul_eq_iff_eq_mul₀ ht.ne').mp g.symm

lemma Base.homog (h : Base p) : Homog p :=
  homogeneous fun ht hle => h.minimal _ (zoom_d h.dist ht) <| zoom_le h.dist ht hle
end

/-! ### Finite test for minimality -/

/-- Placement already large enough to certify the needed lower bound,
using a finite test list. -/
def Certified (H : Price K Plane) (v : S → Plane) (T : Obj K S)
    (L : Finset <| Obj K S) (η : ℝ)  :=
  ∀ q : Price ..,
    (∀ i j, |q.d i j - dist (v i) (v j)| ≤ η) →
    (∀ x ∈ L, q x ≤ H.pull v x + η) →
    H.pull v T - 1/8 ≤ q T

lemma compactness {H } (h : Base H) tgt :
    ∃ (A : Finset Plane) (B : Finset _) (η : ℝ), 0 < η ∧ η ≤ 1/4 ∧
      ∀ p : Price K Plane,
        (∀ a ∈ A, ∀ b ∈ A, |p.d a b - dist a b| ≤ η) →
        (∀ x ∈ B, p x ≤ H x + η) → H tgt - 1/8 ≤ p tgt := by
  by_contra! bad
  -- Take a sufficiently fine net of counterexamples.
  let J := Finset Plane × Finset (Obj K Plane) × ℕ
  let F : Ultrafilter J := Ultrafilter.of <| atTop ×ˢ atTop ×ˢ atTop
  have f : (F : Filter J) ≤ atTop ×ˢ atTop ×ˢ atTop := Ultrafilter.of_le _
  have ta  := tendsto_fst.mono_left f
  let η (i : J)  := min (1/(i.2.2+1 : ℝ)) <| 1/4
  choose p hd hb hlo using fun i  =>
    bad i.1 i.2.1 (η i) (by positivity) <| min_le_right ..
  have lim  := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp <| (tendsto_snd.comp
      tendsto_snd).mono_left f).min
      <| tendsto_const_nhds (x := (1:ℝ)/4)
    rwa [min_eq_left <| by norm_num] at this
  -- Compactness via distance projection being proper.
  obtain ⟨q, hq, lq⟩ := Geodesic.proper.ultrafilter_le_nhds_of_tendsto (by
    refine tendsto_map'_iff.mpr <| tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b =>
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero' (Eventually.of_forall fun _ =>
        dist_nonneg) ?_ lim
    filter_upwards [ta.eventually <| eventually_finset_mem_atTop a,
      ta.eventually <| eventually_finset_mem_atTop b] with i ha hb'
    exact hd i a ha b hb' : Tendsto Price.d (F.map p : Filter <| Price K Plane) <| 𝓝 dist)
  have l x := ((Price.continuous_eval x).tendsto q).comp <| lq
  have eq  := by
    apply h.minimal q hq
    intro x
    rw [← add_zero <| H x]
    apply le_of_tendsto_of_tendsto (l x) <| tendsto_const_nhds.add lim
    filter_upwards [((tendsto_fst.comp tendsto_snd).mono_left f).eventually <|
      eventually_finset_mem_atTop x] with i hi
    exact hb i x hi
  have low := le_of_tendsto' (l tgt) fun i => (hlo i).le
  grind

lemma Base.certified {H } (h : Base H) [Finite S] s (T : Obj K S) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (v : ι → Plane) (k : S → ι),
      v ∘ k = s ∧ ∃ L η, 0 < η ∧ η ≤ 1/4 ∧ Certified H v (Obj.map k T) L η := by
  obtain ⟨A, B, η, hη, le, g⟩ := compactness h _
  let D := insert 0 <| range s ∪ A ∪ ⋃ x ∈ B, x.supp
  let v : D → Plane := Subtype.val
  let f := Function.invFun v
  have e {a} ha : v _ = a := Function.invFun_eq ⟨.mk _ ha, rfl⟩
  have vk : v ∘ f ∘ s = s := funext fun i => e <| .inr <| .inl <| .inl <| mem_range_self i
  use D, ((((finite_range s).union A.finite_toSet).union <| B.finite_toSet.biUnion
      fun x _ => x.finite_supp).insert _).fintype, .intro ⟨0, mem_insert ..⟩, v, f ∘ s, vk, B.image
        <| Obj.map f, η, hη, le
  intro q dq test
  rw [Price.pull_apply, Obj.map_map, vk, ← Obj.map_map]
  apply g <| q.pull f
  intro a ha b hb
  specialize dq (f a) <| f b
  rw [e <| .inr <| .inl <| .inr ha, e <| .inr <| .inl <| .inr hb] at dq
  rwa [Price.d_pull]
  intro x hx
  specialize test _ <| Finset.mem_image_of_mem _ hx
  have eq : EqOn (v ∘ f) id x.supp := fun _ hi => e <| .inr <| .inr <| mem_iUnion₂_of_mem hx hi
  simpa  [Obj.map_map, Obj.map_congr eq, Obj.map_id] using test

/-! ### Reduction to certified placement -/

variable {ι B : Type}
abbrev Device.reindex (d : Device K ι B) (k : S → ι)  :=
  { d with tile := fun i => d.tile i ∘ k }
lemma Device.place_map (d : Device K ι B) (k : S → ι) i T :
    d.place i (Obj.map k T) = (d.reindex k).place i T := Obj.map_map ..
lemma Good.reindex {H } {w : Outline H}
    {v } {k } {T } {L : Finset <| Obj K S}
    {L' } {d : Device K ι w.B} (g : Good w v (Obj.map k T) L' d)
    (h : ∀ x ∈ L, Obj.map k x ∈ L') :
    Good w (v ∘ k) T L <| d.reindex k where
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
  T : Obj K ι
  L : Finset _
  target : T ∈ L
  η : ℝ
  pos : 0 < η
  le : η ≤ 1/4
  cert : Certified H v T L η

def Challenge.Won (c : Challenge K ι)  :=
  ∃ w : Outline c.H, ∀ t , ∃ d , t ≤ d.N ∧ Good w c.v c.T c.L d
lemma reduction (win : ∀ {ι } [Fintype ι] [Nonempty ι] (c : Challenge K ι), c.Won)
    {H : Price K Plane} (h : Base H) : Square H := by
  intro S _ _ s T L
  obtain ⟨ι, _, _, v, k, rfl, B, η, pos, le, cert⟩ := h.certified s T
  obtain ⟨w, p⟩ := win ⟨H, h, v, _, _, Finset.mem_insert_self .., η, pos, le,
      fun q g e => cert q g fun x hx => e x
        <| Finset.mem_insert_of_mem <| Finset.mem_union_left _ hx⟩
  use w
  intro t
  obtain ⟨d, large, good⟩ := p t
  use d.reindex k
  constructor
  assumption
  exact good.reindex fun x hx => Finset.mem_insert_of_mem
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
variable {K ι : Type} [Field K] [Fintype ι] (r b : Batch)
/-- Surface scale. -/
def J (ι : Type) [Fintype ι] r b := N r b ^ (Fintype.card ι - 1)

/-- Total label count divided by J. -/
def budget ι [Fintype ι] r := Fintype.card (Cell ι r) * r.side
lemma J_pos ι [Fintype ι] r b : 0 < J ι r b := pow_pos (N_pos ..) _
lemma tiles [Nonempty ι] : Fintype.card (Tile ι r b) = N r b * J ι r b := by
  rw [Fintype.card_coe, card_grid, J, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]

abbrev Slots ι [Fintype ι] r b := Cell ι r × Fin (r.side * J ι r b)

variable (K ι)
abbrev scaffold  :=
  Raw.pi fun s : Slots ι r b => Raw.label K (span b s.1) <| Fin 2
lemma support x (h : (scaffold ..).val x ≠ 0) :
    (scaffold K ..).val x = 1 ∧
      ∃ f : Slots ι r b → Fin 2, x = fun s _ => f s := by
  have k s  := by
    by_contra e
    exact prod_ne_zero_iff.mp h s (mem_univ _) <| ite_eq_right e
  constructor
  exact prod_eq_one fun s _ => ite_eq_left <| k s
  use fun s => x s <| .inl boxZero, funext fun s => funext fun _ => k ..

lemma sparse : (Function.support (scaffold K ι r b).val).ncard ≤ 2 ^ (budget ι r * J ι r b) := by
  refine (Set.ncard_le_ncard <| by
    intro x hx
    obtain ⟨f, rfl⟩ := (support K ι r b x hx).2
    use f
    constructor
    exact trivial
    rfl).trans <| (Set.ncard_image_le Set.finite_univ).trans ?_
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
        simpa only [Raw.pi_obj] using prod_ne_zero_iff.mpr fun _ _ => Raw.label_ne _ _ _,
    fun x => or_iff_not_imp_left.mpr fun h => (support _ _ _ _ x h).1⟩

variable {K ι r b}
/-- Baseline expense from corners (divided by J). -/
def baseline (p : Price K <| Boundary ι r)  := r.side * ∑ c, p.width (pins c)
lemma baseline_nonneg (p : Price K <| Boundary ι r) : 0 ≤ baseline p :=
  mul_nonneg (by positivity) <| sum_nonneg fun _ _ => p.width_nonneg _
lemma continuous_baseline : Continuous (baseline : Price K (Boundary ι r) → _) :=
  continuous_const.mul <| continuous_finsetSum _ fun _ _ => Price.continuous_eval _
lemma expense (q : Price ..) :
    q (scaffold K ι r b).obj =
      J ι r b * (r.side * ∑ c, q.width (span b c)) := by
  rw [Raw.pi_obj, q.prod, Fintype.sum_prod_type]
  change ∑ c, ∑ _ , q.width (span b c) = _
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← mul_sum]
  ring
  exact fun _ _ => Raw.label_ne _ _ _

lemma expense_le (q : Price ..)
    (h : ∀ c, q.width (span b c) ≤ (q.pull Sum.inl).width (pins c)) :
    q (scaffold K ι r b).obj ≤ J ι r b * baseline (q.pull Sum.inl) := by
  rw [expense, baseline]
  gcongr 
  exact h c

lemma pins_le (q : Price K <| Sites ι r b) c :
    (q.pull Sum.inl).width (pins c) ≤ q.width (span b c) := by
  simp
  apply Price.width_mono
  rintro _ ⟨z, rfl⟩
  use .inl z
  rfl

lemma expense_ge (q : Price K <| Sites ..) :
    J ι r b * baseline (q.pull Sum.inl) ≤ q (scaffold K ι r b).obj := by
  rw [expense, baseline]
  gcongr 
  exact pins_le ..

lemma width_gap (q : Price ..) {g }
    (h : q (scaffold K ι r b).obj ≤ J ι r b * (baseline (q.pull Sum.inl) + g)) c :
    q.width (span b c) - (q.pull Sum.inl).width (pins c) ≤ r.h ^ 2 * g := by
  rw [expense, mul_le_mul_iff_right₀ <| Nat.cast_pos.mpr <| J_pos .., ← sub_le_iff_le_add',
    baseline, ← mul_sub, ← sum_sub_distrib] at h
  rw [← r.inv_side, le_inv_mul_iff₀ <| Nat.cast_pos.mpr r.side_pos]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ <| by positivity) h
  exact single_le_sum (fun i _ => sub_nonneg.mpr <| pins_le q i) <| mem_univ c

lemma rough [Nonempty ι] {B' } f p :
    ∃ q' : Price K <| B' ⊕ Hidden .., q'.pull Sum.inl = p ∧
      let q := q'.pull <| Sum.map f id
      q (scaffold ..).obj ≤ budget ι r * J ι r b * p.width f ∧
        ∀ i W, q ((device K ι r b).place i W) = 0 := by
  let a := anchor (ι := ι) r 0
  let k : B' ⊕ Hidden ι r b → B' := Sum.elim id fun _ => f a
  use p.pull k
  constructor
  rw [← Price.pull_comp]; exact Geodesic.pull_id p
  rw [← Price.pull_comp]
  have hw c : (p.pull <| k ∘ Sum.map f id).width (span b c) ≤ p.width f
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
    _ ≤ J .. * (r.side * ∑ _ , p.width f) := by
      gcongr ; exact hw c
    _ = _ := by rw [sum_const, card_univ, budget, Nat.cast_mul]; ring
  intro i W
  rw [Price.pull_apply, Device.place, Obj.map_map]
  exact Price.colocate ..

namespace Challenge
variable (c : Challenge K ι)
def price  := c.H.pull c.v
def ref r := c.H.pull <| refPos r c.v

/-- Boundary price close to reference tests. -/
structure Near (p : Price K _)  where
  pairs i j : |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3
  estimate : |baseline p - baseline (c.ref r)| ≤ 1/8
  remote W : W ∈ c.L → r.h * p.pull (far r) W ≤ c.price W + c.η

lemma ref_remote r W : r.h * (c.ref r).pull (far r) W = c.price W := by
  rw [ref, ← Price.pull_comp]
  have e : refPos r c.v ∘ far r = fun i => (r.n:ℝ) • c.v i := rfl
  rw [e, c.base.homog.place r.pos_real.le, ← mul_assoc, mul_comm r.h, r.n_mul_h, one_mul, price]

lemma eventually_abs {A } [TopologicalSpace A] x {f : A → ℝ}
    (hf : Continuous f) {ε } (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, |f y - f x| ≤ ε :=
  (hf.tendsto x).eventually <| Metric.closedBall_mem_nhds _ hε

lemma nhds r : ∀ᶠ p in 𝓝 <| c.ref r, c.Near p := by
  filter_upwards [(by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rw [← c.base.dist, ← Price.d_pull]
    exact eventually_abs _ (Price.continuous_d ..) <| pow_pos r.hpos _ : ∀ᶠ p in 𝓝 _, ∀ i j,
      |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3), eventually_abs _
        continuous_baseline (ε := 1/8) <| by norm_num, (by
    apply (eventually_all_finset _).mpr
    intro W _
    have cont : Continuous fun p : Price .. => r.h * p.pull (far r) W :=
      continuous_const.mul <| Price.continuous_eval _
    exact (cont.tendsto _).eventually
      <| ge_mem_nhds <| by rw [c.ref_remote]; exact lt_add_of_pos_right _ c.pos : ∀ᶠ p in 𝓝 _, ∀ W ∈
        c.L, r.h * p.pull (far r) W ≤ c.price W + c.η)]
    with p hp' hb h'
  use hp'

abbrev outline (r : Batch) : Outline c.H := ⟨_,
    _,
    ⟨_, _, ref_unit ..⟩,
    {p | c.Near p},
    c.nhds r,
    baseline <| c.ref r,
    baseline_nonneg _,
    budget ι r⟩

/-- Coefficient of allowed distance to designated anchor, in bin units. -/
def allowance  := Fintype.card (Corner ι) * (extent c.v + 1) + c.price c.T
lemma allowance_nonneg : 0 ≤ c.allowance := by
  have := extent_nonneg c.v
  have := c.price.nonneg c.T
  unfold allowance; positivity

variable {c}
lemma Near.pins_bound {p : Price K <| Boundary ι r} (h : c.Near p) i :
    p.width (pins i) ≤ r.h^2 * (Fintype.card (Corner ι) * (extent c.v + 1)) := by
  apply (Price.width_star p _ <| anchor ..).trans
  calc
    _ ≤ ∑ _ , (r.h^2 * extent c.v + r.h^2) := by
      apply sum_le_sum
      intro z _
      apply (sub_le_iff_le_add'.mp (abs_le.mp <| h.pairs ..).2).trans
      exact add_le_add (ref_pins ..)
        <| pow_le_pow_of_le_one r.hpos.le r.h_le <| by decide
    _ = _ := by simp; ring

lemma Near.close {q : Price K <| Sites ..} (h : c.Near <| q.pull Sum.inl)
    (low : q (scaffold ..).obj ≤
      J ι r b * (baseline (q.pull Sum.inl) + c.price c.T)) (x : Hidden ι r b) :
    q.d (.inr x) (.inl <| mark r b x.val) ≤ r.h^2 * c.allowance := by
  let i : Cell .. := ⟨_, cell_box b.pos x.2⟩
  apply (Price.d_width q (span b i) (.inr ⟨x, rfl⟩) <| .inl boxZero).trans
  rw [allowance, mul_add]
  exact (sub_le_iff_le_add'.mp <| width_gap q low i).trans <| add_le_add (h.pins_bound _) le_rfl

lemma Near.net {X } [MetricSpace X] {p : Price ..} (e : p.d = dist)
    {A : Boundary ι r → X} (h : c.Near <| p.pull A) : Net c.v A := by
  intro a b
  rw [← e, ← Price.d_pull]
  exact h.pairs ..
end Challenge

/-! ### Smoothing controls prices -/

def stencil {ι X } (g : Mesh ι X) (x : ι → ℕ) : ι → X := fun i => g <| x + step i 1

variable {X : Type}
/-- Fill in hidden positions. -/
def fill b (A : Boundary ι r → X) (g : Mesh ι X) : Sites ι r b → X :=
  Sum.elim A fun x => g x.val
lemma tile_fill [Nonempty ι] (p : Price ..)
    A (g : Mesh ι X) (x : Tile ..) T :
    p.pull (fill b A g) ((device K ι r b).place x T) =
      p.pull (stencil g x.val) T := by
  rw [Device.place, Price.pull_apply, Obj.map_map]
  rfl

open CAT
variable [MetricSpace X] [Space X] {p : Price K X}
lemma Smooth.sum (e : p.d = dist) {l m n } {f g }
    (h : Smooth l f g) (hm : m+l ≤ n) T :
    ∑ x ∈ grid ι m, p.pull (stencil g x) T ≤
      ∑ x ∈ grid ι n, p.pull (stencil f x) T := by
  apply h _
  intro y hy
  calc
    _ = ∑ z ∈ (grid ..).image _, p.pull (stencil f z) T := by
      rw [sum_image fun _ _ _ _ => add_right_cancel]
      apply sum_congr rfl
      intro x _
      rw [show stencil (fun t => f _) x = stencil f _ from
        funext fun i => congrArg f <| add_right_comm ..]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ fun _ _ _ => Price.nonneg ..
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_grid.mpr fun i =>
        (add_lt_add_of_lt_of_le (mem_grid.mp hx i) <| mem_box.mp hy i).trans_le hm
  intro u v hu hv
  apply (sum_le_sum fun x _ =>
    Geodesic.chord p e (stencil u x) (stencil v x) ..).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, coe_halfTime]
  linarith  

omit [MetricSpace X] [Space X] in
lemma boundary_fill b (A : Boundary ι r → X) g :
    (p.pull <| fill b A g).pull Sum.inl = p.pull A := (Price.pull_comp ..).symm
lemma Smooth.expense (e : p.d = dist) {A } {g} (h : Smooth b.n (A ∘ mark r b) g) :
    p.pull (fill b A g) (scaffold K ι ..).obj ≤
      J ι r b * baseline (p.pull A) := by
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
  use .mk z hz
  change A (anchor ..) = A (anchor ..)
  rw [eq, x.property]
  intro u v hu hv
  rw [(by
    ext i
    cases i with
    | inl i => exact (chord_same ..).symm
    | inr => rfl : fill b A _ = fun i => chord (fill b A u i) (fill b A v i) halfTime)]
  apply (Geodesic.chord p e ..).trans
  rw [coe_halfTime]
  linarith  
end OAI.NumberTheory.Transcendence.Schanuel.Cube
