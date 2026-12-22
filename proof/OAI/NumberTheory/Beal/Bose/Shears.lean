module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Degree.PowerBody
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadBridge
public import OAI.NumberTheory.Beal.Profile.Shape

import OAI.NumberTheory.Beal.Degree.LegSum
import OAI.NumberTheory.Beal.ProbeCalculus.ProbeShift

public noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel

open Cone ProbeCalculus Profile

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)

/-- Inner laboratory series. -/
abbrev series : Series (U B) := ⟨fun _ => L.lab⟩

/-- Leg of weighted power queries, for a state in arena coordinates. -/
@[expose] def powerLeg (S : Shape) {X : Type} [Finite X] (u : B) (x : S.D → X → B) : Leg L.lab X :=
  letI := Fintype.ofFinite S.D
  ∑ d, Leg.power L.lab (fun z => u ^ S.w d * x d z)

/-- Chosen power leg for the query device. -/
@[expose] def queryLeg (S : Shape) (s : ℝ) (i : ι B) : Leg L.lab (S.X (L.R i)) :=
  L.powerLeg S (L.lab.scl s) (fun d x => L.lift i (S.coord x d))

/-- The device also includes the tap at floor `a`. -/
@[expose] def queryBody (S : Shape) (a c : Plane) (s : ℝ) (i : ι B) : Body L.lab (S.X (L.R i)) :=
  Body.tap L.lab a id + (L.queryLeg S s i).atSite c

/-- Query from `a` to `c`. Use with `0 ≤ s`. -/
def query (I : Sector) (S : Shape) (a c : Plane) (s : ℝ) :
    Probe L.series I (fun i => S.X (L.R i)) := Probe.ofBody L.series I (L.queryBody S a c s)

theorem query_def (I : Sector) (S : Shape) (a c : Plane) (s : ℝ) :
    L.query I S a c s = Probe.ofBody L.series I (L.queryBody S a c s) := by rw [query]

/-- Scalar query. -/
abbrev ask (I : Sector) (a c : Plane) (s : ℝ) : Probe L.series I L.R := L.query I .id a c s

/-- Scalar capacity along a vertical line (for positive score). -/
@[expose] def pot (I : Sector) (h s : ℝ) : ℝ := Asymptotic.st ((L.ask I 0 (up h) s).cap 0)

end OAI.NumberTheory.Beal.LocalModel

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

section

variable {L : LocalModel B p} {i : ι B} {u v : B}
variable {E F : Type} [Finite E]
variable (S T V : Shape)

/-- Chosen lift coordinatewise. -/
def select (x : S.X (L.R i)) : S.X (L.S i) :=
  S.coord.symm (fun d => ⟨L.lift i (S.coord x d), L.lift_mem _⟩)

theorem coord_select (x : S.X (L.R i)) (d : S.D) :
    (S.coord (select S x) d).val = L.lift i (S.coord x d) := by simp [select]

@[simp] theorem π_select (x : S.X (L.R i)) : S.map (L.π i) (select S x) = x := by
  refine S.ext fun d => ?_
  rw [S.coord_map, ← red_coe, coord_select, red_lift]

/-- Scaled observation, one coordinate. -/
@[expose] def obs (u : B) (x : S.X (L.S i)) (d : S.D) : B := u ^ S.w d * (S.coord x d).val

theorem int_obs (hu : L.av u ≤ 1) (x : S.X (L.S i)) (d : S.D) : L.av (obs S u x d) ≤ 1 :=
  L.int.mul_mem (L.int.pow_mem hu _) (L.av_le_one_of_mem (S.coord x d).property)

/-- Power leg of chosen lifts. -/
def weighted (u : B) (x : E → S.X (L.S i)) : Leg L.lab E :=
  L.powerLeg S u (fun d e => (S.coord (x e) d).val)

theorem weighted_eq [Fintype S.D] (u : B) (x : E → S.X (L.S i)) :
    weighted S u x = ∑ d, Leg.power L.lab (fun e => obs S u (x e) d) := by
  cases Subsingleton.elim (inferInstance : Fintype S.D) (Fintype.ofFinite S.D)
  rfl

theorem queryLeg_eq (L : LocalModel B p) (s : ℝ) (i : ι B) :
    L.queryLeg S s i = weighted S (L.lab.scl s) (select S) := by
  unfold weighted queryLeg
  simp_rw [coord_select]

theorem weighted_id (u : B) (x : E → L.S i) :
    weighted Shape.id u x = Leg.power L.lab (fun e => u * (x e).val) := by
  rw [weighted_eq, Fintype.sum_unique]
  simp [Shape.id, obs]

local instance (S : Shape) : Fintype S.D := Fintype.ofFinite S.D

theorem closed_weighted (u : B) (x : E → S.X (L.S i)) : (weighted S u x).Closed := by
  simp_all [weighted_eq, Leg.Closed.sum]

theorem le_tap (u : B) (x : E → S.X (L.S i)) : weighted S u x ≤ Leg.tap L.lab id := by
  exact (Leg.closed_tap _).sum_le (fun _ _ => Leg.power_le_tap (by simp))

theorem comap_weighted [Finite F] (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) (f : F → E) :
    (weighted S u x).comap f = weighted S u (x ∘ f) := by
  rw [weighted_eq, weighted_eq]
  refine (map_sum (AddMonoidHom.mk ⟨(Leg.comap · f), Leg.comap_zero f⟩
    (fun _ _ => Leg.comap_add ..)) _ _).trans ?_
  exact Finset.sum_congr rfl (fun _ _ => Leg.comap_power (fun _ => int_obs S hu _ _) f)

theorem weighted_mono (hv : L.av v ≤ 1) (huv : L.av u ≤ L.av v) (x : E → S.X (L.S i)) :
    weighted S u x ≤ weighted S v x := by
  rw [weighted_eq, weighted_eq]
  refine Finset.sum_le_sum (fun d _ => ?_)
  refine Leg.power_smul_le (L := L.lab) (a := u ^ S.w d) (b := v ^ S.w d)
      (f := fun e => (S.coord (x e) d).val) ?_ (fun e => int_obs S hv (x e) d)
  simp_all [map_pow, pow_le_pow_left₀]

theorem weighted_congr (hu : L.av u ≤ 1) (huv : L.av u = L.av v)
    (x : E → S.X (L.S i)) : weighted S u x = weighted S v x :=
  le_antisymm (weighted_mono S (huv ▸ hu) huv.le x) (weighted_mono S hu huv.ge x)

theorem weighted_scale (u : B) (v : L.S i) (x : E → S.X (L.S i)) :
    weighted S u (fun e => S.scale v (x e)) = weighted S (u * (v : B)) x := by
  simp [weighted_eq, obs, mul_pow, mul_assoc]

theorem component_le (u : B) (x : E → S.X (L.S i)) (d : S.D) :
    Leg.power L.lab (fun e => obs S u (x e) d) ≤ weighted S u x := by
  rw [weighted_eq]
  exact Finset.single_le_sum (f := fun d => Leg.power L.lab (fun e => obs S u (x e) d))
    (fun _ _ => Leg.nonneg _) (Finset.mem_univ d)

section witness
variable {M : Leg L.lab E} (hM : M.Closed)

private def eval (e : E) : hM.subring →+* B :=
  (Pi.evalRingHom (fun _ => B) e).comp hM.subring.subtype

private def Presents (u : B) (x : E → S.X (L.S i)) (x' : S.X hM.subring) : Prop :=
  ∀ e, S.map (eval hM e) x' = S.scale u (S.map (L.S i).subtype (x e))

private theorem le_of_presents {x : E → S.X (L.S i)}
    (x' : S.X hM.subring) (hx : Presents S hM u x x') : weighted S u x ≤ M := by
  rw [weighted_eq]
  refine hM.sum_le (fun d _ => hM.power_le ?_)
  have heq : (fun e => obs S u (x e) d) = (S.coord x' d).val := by
    funext e
    simpa [obs,eval] using (congrArg (fun y => S.coord y d) (hx e)).symm
  rw [heq]
  exact (S.coord x' d).property

private theorem presents_of_le (hu : L.av u ≤ 1) {x : E → S.X (L.S i)} (h : weighted S u x ≤ M) :
    ∃ x', Presents S hM u x x' := by
  let f (d : S.D) : hM.subring :=
    ⟨(fun e => obs S u (x e) d), h (component_le S u x d
      (Leg.mem_power (fun e => int_obs S hu (x e) d)))⟩
  exact ⟨S.coord.symm f, fun e => S.ext fun d => by
    simp [f, eval, obs]⟩

end witness

theorem weighted_sub_le (hu : L.av u ≤ 1) (x y : E → S.X (L.S i)) :
    weighted S u (fun e => x e - y e) ≤ weighted S u x + weighted S u y := by
  have h := (closed_weighted S u x).add (closed_weighted S u y)
  obtain ⟨x', hx⟩ := presents_of_le S h hu (Leg.le_add_left ..)
  obtain ⟨y', hy⟩ := presents_of_le S h hu (Leg.le_add_right ..)
  refine le_of_presents S h (x' - y') (fun e => ?_)
  rw [map_sub, hx e, hy e, map_sub, map_sub]

variable {S T V}
variable {m n : ℕ}

theorem weighted_unary_le (g : Shape.Unary m n S T) (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) :
    weighted T (u ^ n) (fun e => g.f (x e)) ≤ weighted S (u ^ m) x := by
  have h := closed_weighted S (u ^ m) x
  obtain ⟨x', hx⟩ := presents_of_le S h (L.int.pow_mem hu m) le_rfl
  refine le_of_presents T h (g.f x') (fun e => ?_)
  rw [g.map_f, hx e, g.f_scale, g.map_f]

theorem weighted_bilin_le (g : Shape.Bilin S T V)
    (hu : L.av u ≤ 1) (hv : L.av v ≤ 1) (x : E → S.X (L.S i)) (y : E → T.X (L.S i)) :
    weighted V (u*v) (fun e => g.f (x e) (y e)) ≤ weighted S u x + weighted T v y := by
  have h := (closed_weighted S u x).add (closed_weighted T v y)
  obtain ⟨x', hx⟩ := presents_of_le S h hu (Leg.le_add_left ..)
  obtain ⟨y', hy⟩ := presents_of_le T h hv (Leg.le_add_right ..)
  refine le_of_presents V h (g.f x' y') (fun e => ?_)
  rw [g.map_f, hx e, hy e, g.scale_l, g.scale_r, g.map_f, V.scale_mul_apply]

theorem le_weighted_unary {g : Shape.Unary m n S T}
    (hg : g.Reflects) (u : B) (x : E → S.X (L.S i)) :
    weighted S (u ^ m) x ≤ weighted T (u ^ n) (fun e => g.f (x e)) := by
  rw [weighted_eq]
  refine (closed_weighted T _ _).sum_le (fun d _ => ?_)
  obtain ⟨j, hw, hj⟩ := hg d
  simpa only [obs, ← pow_mul, hj, hw] using component_le T (u ^ n) (fun e => g.f (x e)) j

end

variable {L : LocalModel B p} {i : ι B} {u : B} {s : ℝ}
variable {a c : Plane} {S : Shape} {I : Sector}

theorem int_scl (L : LocalModel B p) (hs : 0 ≤ s) : L.av (L.lab.scl s) ≤ 1 :=
  L.lab.scl_mem_int.mpr hs

theorem av_scl (L : LocalModel B p) (s : ℝ) : L.av (L.lab.scl s) = Real.exp (-s) := L.lab.av_scl s

section

open Real Filter Topology
variable {E F : Type} [Finite E]

private def fee (L : LocalModel B p) (S : Shape) (a c : Plane) (i : ι B) : ℝ :=
  Nat.card S.D * boseCost (dist a c) (-log (L.threshold i))

private theorem tends_fee (L : LocalModel B p) (S : Shape) (a c : Plane) :
    Tendsto (fee L S a c) (U B) (𝓝 0) := by
  have h : Tendsto L.threshold (U B) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨L.tendsto_threshold, .of_forall L.threshold_pos⟩
  unfold fee
  simpa only [mul_zero, Function.comp_apply] using ((boseCost_tendsto_atTop (dist a c)).comp
    (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h))).const_mul (Nat.card S.D : ℝ)

private theorem change_lift [Costs] (hu : L.av u ≤ 1)
    {x y : E → S.X (L.S i)} (h : ∀ e, S.map (L.π i) (x e) = S.map (L.π i) (y e))
    {v : E → F} (hx : ∀ e e', v e = v e' → x e = x e')
    (hy : ∀ e e', v e = v e' → y e = y e') (a c : Plane) :
    (Body.tap L.lab a v + (weighted S u x).atSite c).FrameLE
      (Body.tap L.lab a v + (weighted S u y).atSite c) (fee L S a c i) := by
  let := Fintype.ofFinite S.D
  have hp : (Body.tap L.lab a v + (weighted S u (fun e => y e - x e)).atSite c).FrameLE
      (Body.tap L.lab a v) (fee L S a c i) := by
    have hs := neg_pos.mpr (log_neg (L.threshold_pos i) (L.threshold_lt i))
    rw [weighted_eq, Leg.place_sum, fee, Nat.card_eq_fintype_card,
      ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Body.frameLE_pay_sum _ _ (fun d _ =>
      Body.wire_power (fun e e' he => by rw [hx e e' he, hy e e' he]) hs (fun e => ?_) _ _)
    rw [neg_neg, exp_log (L.threshold_pos i), obs, map_mul]
    refine (mul_le_of_le_one_left (L.av.nonneg _) (L.int.pow_mem hu _)).trans ?_
    exact (L.π_eq_zero _).mp (by rw [← S.coord_map, map_sub, h e, sub_self, S.coord_zero])
  refine (hp.add_right _).sandwich ?_ le_rfl
  rw [add_assoc, ← Leg.atSite_add]
  refine add_le_add le_rfl (Leg.atSite_mono ?_ _)
  rw [add_comm]
  simpa only [sub_sub_cancel] using weighted_sub_le S hu y (fun e => y e - x e)

theorem comap_queryBody (hs : 0 ≤ s) (f : E → S.X (L.R i)) :
    (L.queryBody S a c s i).comap f =
      Body.tap L.lab a f + (weighted S (L.lab.scl s) (select S ∘ f)).atSite c := by
  rw [queryBody, queryLeg_eq, Body.comap_add, Body.comap_tap, Leg.comap_atSite,
    comap_weighted S (int_scl L hs), Function.id_comp]

theorem queryBody_le_taps : L.queryBody S a c s i ≤ Body.tap L.lab a id + Body.tap L.lab c id := by
  rw [queryBody, queryLeg_eq, ← Leg.tap_atSite c]
  exact add_le_add le_rfl (Leg.atSite_mono (le_tap ..) _)

private theorem good [Costs] (hs : 0 ≤ s) {ε : ℝ} (he : fee L S a c i ≤ ε) :
    Good (L.queryBody S a c s i) ε where
  sep := (Body.sep_tap a).add_right _
  taps := by
    classical
    refine ⟨{a} ∪ {c}, ?_⟩
    rw [Body.taps_union, Body.taps_singleton, Body.taps_singleton]
    exact queryBody_le_taps
  shear := by
    rw [comap_queryBody hs, comap_queryBody hs, comap_queryBody hs]
    have h : ∀ e : S.X (L.R i) × S.X (L.R i),
        S.map (L.π i) (select S (e.1 - e.2)) =
          S.map (L.π i) (select S e.1 - select S e.2) := by simp
    let old : Leg L.lab (S.X (L.R i) × S.X (L.R i)) :=
      weighted S (L.lab.scl s) (select S ∘ Prod.fst)
    refine (((change_lift (int_scl L hs) h (v := id)
      (fun x y (e : x = y) => by rw [e]) (fun x y (e : x = y) => by rw [e]) a c).mono he).add_left
        (old.atSite c)).sandwich ?_ ?_
    · rw [add_add_add_comm, ← Body.tap_pair, add_left_comm (old.atSite c)]
      exact add_le_add (Body.tap_mono _ _ (fun x y (h : x = y) => by rw [h])) le_rfl
    · rw [add_add_add_comm (Body.tap L.lab a Prod.fst), ← Body.tap_pair,
        add_left_comm (old.atSite c), ← Leg.atSite_add, ← Leg.atSite_add]
      refine add_le_add le_rfl (Leg.atSite_mono ?_ _)
      exact ((closed_weighted ..).add (closed_weighted ..)).add_le
        (Leg.le_add_left ..) (weighted_sub_le S (int_scl L hs) _ _)

end

variable [Costs]

theorem valid_query (hs : 0 ≤ s) : Valid L.series (L.queryBody S a c s) := by
  intro ε he
  filter_upwards [(tends_fee L S a c).eventually (gt_mem_nhds he)] with i hi using good hs hi.le

theorem shift_query (hs : 0 ≤ s) (d : Plane) :
    (L.query I S a c s).shift d = L.query I S (a+d) (c+d) s := by
  rw [query_def, Probe.shift, Probe.shiftSeq_ofBody _ (valid_query hs), query_def]
  congr 1
  funext i
  rw [queryBody, queryBody, Body.add_shift, Body.shift_tap, Leg.shift_atSite]

theorem res_query {J : Sector} (hs : 0 ≤ s) (h : J ≤ I) :
    (L.query I S a c s).res J = L.query J S a c s := Probe.res_ofBody (valid_query hs) h

variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)} {f : ∀ i, X i → S.X (L.R i)}

theorem realizes_query_body (hs : 0 ≤ s) (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.query I S a c s).read f : Read L.series A).Realizes
      (fun i => (L.queryBody S a c s i).comap (f i)) := by
  exact Probe.realizes_read_ofBody (valid_query hs) hf

variable {x : ∀ i, X i → S.X (L.S i)}

theorem realizes_tap_query (hs : 0 ≤ s) (hu : L.av u = Real.exp (-s))
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) (hx : ∀ᶠ i in U B, ∀ z, S.map (L.π i) (x i z) = f i z)
    {Y : ι B → Type} {v : ∀ i, X i → Y i} (hv : ∀ᶠ i in U B, ∀ z w, v i z = v i w → x i z = x i w) :
    (Read.tap a v ⊔ (L.query I S a c s).read f : Read L.series A).Realizes
      (fun i => Body.tap L.lab a (v i) + (weighted S u (x i)).atSite c) := by
  refine ((Read.realizes_tap ..).sup (realizes_query_body hs hf)).of_frame fun ε he => ?_
  filter_upwards [hx, hv, (tends_fee L S a c).eventually (gt_mem_nhds he)]
    with i hi hvi hfee
  have hvf (z w) (h : v i z = v i w) : f i z = f i w := by rw [← hi, ← hi, hvi _ _ h]
  have ha : Body.tap L.lab a (v i) + Body.tap L.lab a (f i) = Body.tap L.lab a (v i) :=
    le_antisymm ((add_le_add le_rfl (Body.tap_mono _ _ hvf)).trans_eq (Body.tap_add_self ..))
      (le_add_of_nonneg_right (Body.nonneg _))
  rw [comap_queryBody hs, ← add_assoc, ha,
    ← weighted_congr S (int_scl L hs) ((av_scl L s).trans hu.symm)]
  have hs' (z w) (h : v i z = v i w) :
      (select S ∘ f i) z = (select S ∘ f i) w := congrArg (select S) (hvf _ _ h)
  have heq (z) : S.map (L.π i) ((select S ∘ f i) z) = S.map (L.π i) (x i z) :=
    (π_select ..).trans (hi _).symm
  exact ⟨(change_lift (int_scl L hs) heq hs' hvi a c).mono hfee.le,
    (change_lift (int_scl L hs) (fun z => (heq z).symm) hvi hs' a c).mono hfee.le⟩

/-- Realize a reading (floor 0) using weights on any stage lifts. -/
theorem realizes_weighted (hs : 0 ≤ s) (hu : L.av u = Real.exp (-s))
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) (hx : ∀ᶠ i in U B, ∀ z, S.map (L.π i) (x i z) = f i z) :
    ((L.query I S 0 c s).read f : Read L.series A).Realizes
      (fun i => (weighted S u (x i)).atSite c) := by
  rw [← Read.realizes_add_tap_zero_iff x, ← bot_sup_eq ((L.query I S 0 c s).read f),
    ← Read.tap_zero x]
  exact realizes_tap_query hs hu hf hx (.of_forall fun _ _ _ => id)

/-- Pick a stage element matching `x` if available. -/
noncomputable def approxStage (L : LocalModel B p) (i : ι B) (x : B) : L.S i := by
  classical
  exact if h : x ∈ L.S i then ⟨x, h⟩ else 0

omit [Costs] in
theorem approxStage_val {y : B} (hy : y ∈ L.S i) : (approxStage L i y).val = y := by
  simp [approxStage, hy]

omit [Costs] in
theorem π_approxStage {y : B} (hy : y ∈ L.S i) : L.π i (approxStage L i y) = L.red i y := by
  rw [← red_coe, approxStage_val hy]

theorem realizes_tap_sup_read_ask {x : ∀ i, X i → B}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
    (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    (Read.tap a x ⊔ (L.ask I a c s).read (fun i z => L.red i (x i z)) :
      Read L.series A).Realizes
        (fun i => Body.tap L.lab a (x i) + (Leg.power L.lab (fun z => u * x i z)).atSite c) := by
  refine (realizes_tap_query (S := Shape.id) hs hu ?_
    (x := fun i z => approxStage L i (x i z)) ?_ ?_).congr ?_
  · exact hx.mono fun i hi => hi.1.post (L.red i)
  · exact hx.mono fun _ hi z => π_approxStage (hi.2 z)
  · exact .of_forall fun _ _ _ => congrArg _
  · filter_upwards [hx] with i hi
    rw [weighted_id]
    simp_rw [approxStage_val (hi.2 _)]

theorem realizes_read_ask {x : ∀ i, X i → B}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
    (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    ((L.ask I 0 c s).read (fun i z => L.red i (x i z)) : Read L.series A).Realizes
      (fun i => (Leg.power L.lab (fun z => u * x i z)).atSite c) := by
  rw [← Read.realizes_add_tap_zero_iff x, ← bot_sup_eq ((L.ask I 0 c s).read _), ← Read.tap_zero x]
  exact realizes_tap_sup_read_ask hx hu hs

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
