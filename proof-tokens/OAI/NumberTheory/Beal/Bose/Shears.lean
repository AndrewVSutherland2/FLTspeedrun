-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.LocalModel
import OAI.NumberTheory.Beal.Profile.Shape
import OAI.NumberTheory.Beal.Degree.PowerBody
import OAI.NumberTheory.Beal.Degree.LegSum
import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open Cone ProbeCalculus Profile
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)
/-- Inner laboratory series. -/
abbrev series : Series <| U B := ⟨fun _ => L.lab⟩

/-- Leg of weighted power queries, for a state in arena coordinates. -/
def powerLeg (S : Shape) {X } [Finite X] (u : B) (x : S.D → X → B)  :=
  letI := Fintype.ofFinite S.D
  ∑ d, Leg.power L.lab fun z => u ^ S.w d * x d z

/-- Chosen power leg for the query device. -/
def queryLeg (S : Shape) (s : ℝ) i  :=
  L.powerLeg S (L.lab.scl s) fun d x => L.lift i <| S.coord x d

/-- The device also includes the tap at floor `a`. -/
def queryBody (S : Shape) (a c : Plane) (s : ℝ) i  :=
  Body.tap L.lab a id + (L.queryLeg S s i).atSite c

/-- Query from `a` to `c`. Use with `0 ≤ s`. -/
def query I (S : Shape) (a c : Plane) (s : ℝ)  := Probe.ofBody L.series I <| L.queryBody S a c s
theorem query_def I S a c s :
    L.query I S a c s = Probe.ofBody L.series I (L.queryBody S a c s) := by rw [query]

/-- Scalar query. -/
abbrev ask I (a c : Plane) (s : ℝ) : Probe L.series I L.R := L.query I .id a c s

/-- Scalar capacity along a vertical line (for positive score). -/
def pot (I : Sector) (h s : ℝ)  := Asymptotic.st <| (L.ask I 0 (up h) s).cap 0
end OAI.NumberTheory.Beal.LocalModel

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
open Cone ProbeCalculus Profile Filter
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
section
variable {L : LocalModel B p} {i : ι B} {u v : B}
variable {E F : Type} [Finite E]
variable (S T V : Shape)
/-- Chosen lift coordinatewise. -/
def select (x : S.X <| L.R i) : S.X <| L.S i :=
  S.coord.symm fun d => ⟨L.lift i <| S.coord x d, L.lift_mem _⟩
theorem coord_select x d :
    (S.coord (select S x) d).val = L.lift i (S.coord x d) := by simp [select]
@[simp] theorem π_select x : S.map (L.π i) (select S x) = x := by
  apply S.ext
  intro 
  rw [S.coord_map, ← red_coe, coord_select, red_lift]

/-- Scaled observation, one coordinate. -/
def obs (u : B) (x : S.X <| L.S i) (d : S.D)  := u ^ S.w d * (S.coord x d).val
theorem int_obs (hu : L.av u ≤ 1) (x : S.X <| L.S i) d : L.av (obs S u x d) ≤ 1 :=
  L.int.mul_mem (L.int.pow_mem hu _) <| L.av_le_one_of_mem (S.coord x d).property

/-- Power leg of chosen lifts. -/
def weighted (u : B) (x : E → S.X (L.S i))  :=
  L.powerLeg S u fun d e => (S.coord (x e) d).val
theorem weighted_eq [Fintype S.D] u (x : E → S.X (L.S i)) :
    weighted S u x = ∑ d, Leg.power L.lab fun e => obs S u (x e) d := by
  cases Subsingleton.elim (inferInstance : Fintype S.D) <| Fintype.ofFinite S.D
  rfl

theorem queryLeg_eq (L : LocalModel B p) s i :
    L.queryLeg S s i = weighted S (L.lab.scl s) (select S) := by
  unfold weighted queryLeg
  simp_rw [coord_select]

theorem weighted_id u (x : E → L.S i) :
    weighted Shape.id u x = Leg.power L.lab fun e => u * (x e).val := by
  rw [weighted_eq]
  simp [Shape.id, obs]

local instance (S : Shape) : Fintype S.D := Fintype.ofFinite S.D
theorem closed_weighted u (x : E → S.X (L.S i)) : (weighted S u x).Closed := by
  simp_all [weighted_eq, Leg.Closed.sum]

theorem le_tap u (x : E → S.X (L.S i)) : weighted S u x ≤ Leg.tap L.lab id := (Leg.closed_tap
  _).sum_le fun _ _ => by
  apply Leg.power_le_tap
  simp

theorem comap_weighted [Finite F] (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) (f : F → E) :
    (weighted S u x).comap f = weighted S u (x ∘ f) := by
  apply (map_sum (AddMonoidHom.mk ⟨(Leg.comap · f), Leg.comap_zero f⟩
    fun _ _ => Leg.comap_add ..) ..).trans
  exact Finset.sum_congr rfl fun _ _ => Leg.comap_power (fun _ => int_obs S hu ..) f

theorem weighted_mono (hv : L.av v ≤ 1) (huv : L.av u ≤ L.av v) (x : E → S.X (L.S i)) :
    weighted S u x ≤ weighted S v x := by
  apply Finset.sum_le_sum
  intro d _
  apply Leg.power_smul_le (L := L.lab)    _ fun e => int_obs S hv ..
  simp_all [map_pow, pow_le_pow_left₀]

theorem weighted_congr (hu : L.av u ≤ 1) (huv : L.av u = L.av v)
    (x : E → S.X (L.S i)) : weighted S u x = weighted S v x :=
  le_antisymm (weighted_mono S (huv ▸ hu) huv.le x) <| weighted_mono S hu huv.ge x

theorem weighted_scale u v (x : E → S.X (L.S i)) :
    weighted S u (fun e => S.scale v <| x e) = weighted S (u * v) x := by
  simp [weighted_eq, obs, mul_pow, mul_assoc]

theorem component_le (u : B) (x : E → S.X (L.S i)) d :
    Leg.power L.lab (fun e => obs S u (x e) d) ≤ weighted S u x := Finset.single_le_sum (f := fun d
      => Leg.power L.lab fun e => obs S u (x e) d)
    (fun _ _ => Leg.nonneg _) <| Finset.mem_univ d

section witness
variable {M : Leg L.lab E} (hM : M.Closed)
def eval (e : E)  :=
  (Pi.evalRingHom (fun _ => B) e).comp hM.subring.subtype
def Presents (u : B) (x : E → S.X (L.S i)) (x' : S.X hM.subring)  :=
  ∀ e, S.map (eval hM e) x' = S.scale u (S.map (L.S i).subtype <| x e)
theorem le_of_presents {x : E → S.X (L.S i)}
    x' (hx : Presents S hM u x x') : weighted S u x ≤ M := by
  refine hM.sum_le fun d _ => hM.power_le ?_
  exact (by
    funext e
    simpa [obs,eval] using congrArg (fun y => S.coord y d) (hx e).symm) ▸ (S.coord x' d).property

theorem presents_of_le (hu : L.av u ≤ 1) {x : E → S.X (L.S i)} (h : weighted S u x ≤ M) :
    ∃ x', Presents S hM u x x' := by
  let f d : hM.subring :=
    ⟨_, h <| component_le S u x d
      <| Leg.mem_power fun e => int_obs S hu ..⟩
  use S.coord.symm f, fun e => S.ext fun d => by
    simp [f, eval, obs]
end witness

theorem weighted_sub_le (hu : L.av u ≤ 1) (x y : E → S.X (L.S i)) :
    weighted S u (fun e => x e - y e) ≤ weighted S u x + weighted S u y := by
  have h := (closed_weighted S u x).add <| closed_weighted S u y
  obtain ⟨x', hx⟩ := presents_of_le S h hu <| Leg.le_add_left ..
  obtain ⟨y', hy⟩ := presents_of_le S h hu <| Leg.le_add_right ..
  apply le_of_presents S h <| x' - y'
  intro e
  rw [map_sub, hx e, hy e, map_sub, map_sub]

variable {S T V}
variable {m n : ℕ}
theorem weighted_unary_le (g : Shape.Unary m n ..) (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) :
    weighted T (u ^ n) (fun e => g.f <| x e) ≤ weighted S (u ^ m) x := by
  have h := closed_weighted S (u ^ m) x
  obtain ⟨x', hx⟩ := presents_of_le S h (L.int.pow_mem hu m) le_rfl
  apply le_of_presents T h _
  intro e
  rw [g.map_f, hx e, g.f_scale, g.map_f]

theorem weighted_bilin_le (g : Shape.Bilin ..)
    (hu : L.av u ≤ 1) (hv : L.av v ≤ 1) x (y : E → T.X (L.S i)) :
    weighted V (u*v) (fun e => g.f (x e) <| y e) ≤ weighted S u x + weighted T v y := by
  have h := (closed_weighted S u x).add <| closed_weighted T v y
  obtain ⟨x', hx⟩ := presents_of_le S h hu <| Leg.le_add_left ..
  obtain ⟨y', hy⟩ := presents_of_le T h hv <| Leg.le_add_right ..
  apply le_of_presents V h _
  intro e
  rw [g.map_f, hx e, hy e, g.scale_l, g.scale_r, g.map_f, V.scale_mul_apply]

theorem le_weighted_unary {g : Shape.Unary m n ..}
    (hg : g.Reflects) u (x : E → S.X (L.S i)) :
    weighted S (u ^ m) x ≤ weighted T (u ^ n) fun e => g.f <| x e := by
  apply (closed_weighted ..).sum_le
  intro d _
  obtain ⟨j, hw, hj⟩ := hg d
  simpa  [obs, ← pow_mul, hj, hw] using component_le T (u ^ n) (fun e => g.f _) j
end

variable {L : LocalModel B p} {i : ι B} {u : B} {s : ℝ}
variable {a c : Plane} {S : Shape} {I : Sector}
theorem int_scl (L : LocalModel B p) (hs : 0 ≤ s) : L.av (L.lab.scl s) ≤ 1 :=
  L.lab.scl_mem_int.mpr hs
theorem av_scl (L : LocalModel B p) s : L.av (L.lab.scl s) = Real.exp (-s) := L.lab.av_scl s

section
open Real Filter Topology
variable {E F : Type} [Finite E]
def fee (L : LocalModel B p) (S : Shape) (a c : Plane) (i : ι B)  :=
  Nat.card S.D * boseCost (dist a c) (-log (L.threshold i))
theorem tends_fee (L : LocalModel B p) S a c :
    Tendsto (fee L S a c) (U B) <| 𝓝 0 := by
  unfold fee
  simpa only [mul_zero, Function.comp_apply] using ((boseCost_tendsto_atTop _).comp
    <| tendsto_neg_atBot_atTop.comp <| tendsto_log_nhdsGT_zero.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨L.tendsto_threshold, .of_forall L.threshold_pos⟩).const_mul _

theorem change_lift [Costs] (hu : L.av u ≤ 1)
    {x y } (h : ∀ e, S.map (L.π i) (x e) = S.map (L.π i) (y e))
    {v : E → F} (hx : ∀ e e', v e = v e' → x e = x e')
    (hy : ∀ e e', v e = v e' → y e = y e') a c :
    (Body.tap L.lab a v + (weighted S u x).atSite c).FrameLE
      (Body.tap L.lab a v + (weighted S u y).atSite c) <| fee L S a c i := by
  let := Fintype.ofFinite S.D
  apply ((by
    rw [weighted_eq, Leg.place_sum, fee, Nat.card_eq_fintype_card,
      ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Body.frameLE_pay_sum _ _ fun d _ =>
      Body.wire_power fun e e' he => by rw [hx e e' he, hy e e' he] (neg_pos.mpr <| log_neg
        (L.threshold_pos i) <| L.threshold_lt i) (fun e => ?_) ..
    rw [neg_neg, exp_log <| L.threshold_pos i, obs, map_mul]
    apply (mul_le_of_le_one_left (L.av.nonneg _) <| L.int.pow_mem hu _).trans
    apply (L.π_eq_zero _).mp
    rw [← S.coord_map, map_sub, h e, sub_self, S.coord_zero] : (Body.tap .. + (weighted S u fun e =>
      y e - x e).atSite c).FrameLE
      _ <| fee L S a ..).add_right _).sandwich _ le_rfl
  rw [add_assoc, ← Leg.atSite_add]
  refine add_le_add le_rfl <| Leg.atSite_mono ?_ _
  rw [add_comm]
  simpa   using weighted_sub_le S hu y fun e => y e - x e

theorem comap_queryBody (hs : 0 ≤ s) (f : E → S.X _) :
    (L.queryBody S a c s i).comap f =
      Body.tap L.lab a f + (weighted S (L.lab.scl s) <| select S ∘ f).atSite c := by
  rw [queryBody, queryLeg_eq, Body.comap_add, Body.comap_tap, Leg.comap_atSite,
    comap_weighted S <| int_scl L hs, Function.id_comp]

theorem queryBody_le_taps : L.queryBody S a c s i ≤ Body.tap L.lab a id + Body.tap L.lab c id := by
  rw [queryBody, queryLeg_eq, ← Leg.tap_atSite c]
  exact add_le_add le_rfl <| Leg.atSite_mono (le_tap ..) _

theorem good [Costs] (hs : 0 ≤ s) {ε } (he : fee L S a c i ≤ ε) :
    Good (L.queryBody S a c s i) ε where
  sep := (Body.sep_tap a).add_right _
  taps := by
    classical
    use {a} ∪ {c}
    grind [Body.taps_union, Body.taps_singleton, queryBody_le_taps]
  shear := by
    rw [comap_queryBody hs, comap_queryBody hs, comap_queryBody hs]
    have h : ∀ e : S.X _ × S.X _,
        S.map (L.π i) (select S <| e.1 - e.2) =
          S.map (L.π i) (select S e.1 - select S e.2)
    simp
    apply (((change_lift (int_scl L hs) h 
      fun x y e => by rw [e] fun x y (e : x = y) => by rw [e] ..).mono he).add_left
        _).sandwich
    rw [add_add_add_comm, ← Body.tap_pair, add_left_comm <| (weighted S _ <| select S ∘
      Prod.fst).atSite c]
    exact add_le_add (Body.tap_mono _ _ fun x y h => by rw [h]) le_rfl
    rw [add_add_add_comm _,  Body.tap_pair,
      add_left_comm _, ← Leg.atSite_add, ← Leg.atSite_add]
    refine add_le_add le_rfl <| Leg.atSite_mono ?_ _
    exact ((closed_weighted ..).add <| closed_weighted ..).add_le
      (Leg.le_add_left ..) <| weighted_sub_le S (int_scl L hs) ..
end

variable [Costs]
theorem valid_query (hs : 0 ≤ s) : Valid L.series <| L.queryBody S a c s := by
  intro ε he
  filter_upwards [(tends_fee ..).eventually <| gt_mem_nhds he] with i hi using good hs hi.le

theorem shift_query (hs : 0 ≤ s) d :
    (L.query I S a c s).shift d = L.query I S (a+d) (c+d) s := by
  rw [query_def, Probe.shift, Probe.shiftSeq_ofBody _ <| valid_query hs]
  congr 
  funext 
  rw [queryBody, queryBody, Body.add_shift, Body.shift_tap, Leg.shift_atSite]

theorem res_query {J } (hs : 0 ≤ s) (h : J ≤ I) :
    (L.query I S a c s).res J = L.query J S a c s := Probe.res_ofBody (valid_query hs) h

variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)} {f : ∀ i, X i → S.X (L.R i)}
theorem realizes_query_body (hs : 0 ≤ s) (hf : ∀ᶠ i in U B, (A i).Typed I <| f i) :
    ((L.query I S a c s).read f : Read L.series A).Realizes
      fun i => (L.queryBody S a c s i).comap <| f i := Probe.realizes_read_ofBody (valid_query hs)
        hf

variable {x : ∀ i, X i → S.X (L.S i)}
theorem realizes_tap_query (hs : 0 ≤ s) (hu : L.av u = Real.exp (-s))
    (hf : ∀ᶠ i in U B, (A i).Typed I <| f i) (hx : ∀ᶠ i in U B, ∀ z, S.map (L.π i) (x i z) = f i z)
    {Y : ι B → Type} {v : ∀ i, X i → Y i} (hv : ∀ᶠ i in U B, ∀ z w, v i z = v i w → x i z = x i w) :
    (Read.tap a v ⊔ (L.query I S a c s).read f : Read L.series A).Realizes
      fun i => Body.tap L.lab a (v i) + (weighted S u <| x i).atSite c := by
  apply ((Read.realizes_tap ..).sup <| realizes_query_body hs hf).of_frame
  intro ε he
  filter_upwards [hx, hv, (tends_fee ..).eventually <| gt_mem_nhds he]
    with i hi hvi hfee
  have hvf z w (h : v i z = v i w) : f i z = f i w
  rw [← hi, ← hi, hvi _ _ h]
  rw [comap_queryBody hs, ← add_assoc, le_antisymm ((add_le_add le_rfl <| Body.tap_mono _ _
    hvf).trans_eq <| Body.tap_add_self ..)
      <| le_add_of_nonneg_right <| Body.nonneg _,
    ← weighted_congr S (int_scl L hs) <| (av_scl ..).trans hu.symm]
  have hs' z w h :
      (select S ∘ f i) z = (select S ∘ f i) w := congrArg (select S) <| hvf _ _ h
  have heq z : S.map _ _ = S.map _ (x i z) :=
    (π_select ..).trans (hi _).symm
  use (change_lift (int_scl L hs) heq hs' hvi ..).mono hfee.le, (change_lift (int_scl L hs) (fun z
    => (heq z).symm) hvi hs' ..).mono hfee.le

/-- Realize a reading (floor 0) using weights on any stage lifts. -/
theorem realizes_weighted (hs : 0 ≤ s) (hu : L.av u = Real.exp (-s))
    (hf : ∀ᶠ i in U B, (A i).Typed I <| f i) (hx : ∀ᶠ i in U B, ∀ z, S.map (L.π i) (x i z) = f i z)
      :
    ((L.query I S 0 c s).read f : Read L.series A).Realizes
      fun i => (weighted S u <| x i).atSite c := by
  rw [← Read.realizes_add_tap_zero_iff x, ← bot_sup_eq <| (L.query ..).read f,
    ← Read.tap_zero x]
  exact realizes_tap_query hs hu hf hx <| .of_forall fun _ _ _ => id

/-- Pick a stage element matching `x` if available. -/
noncomputable def approxStage (L : LocalModel B p) i (x : B) : L.S i := by
  classical
  exact if h : x ∈ L.S i then .mk x h else 0

omit [Costs] in
theorem approxStage_val {y } (hy : y ∈ L.S i) : (approxStage L i y).val = y := by
  simp [approxStage, hy]

omit [Costs] in
theorem π_approxStage {y } (hy : y ∈ L.S i) : L.π i (approxStage L i y) = L.red i y := by
  rw [← red_coe, approxStage_val hy]

theorem realizes_tap_sup_read_ask {x }
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
    (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    (Read.tap a x ⊔ (L.ask I a c s).read fun i z => L.red i <| x i z :
      Read L.series A).Realizes
        fun i => Body.tap L.lab a (x i) + (Leg.power L.lab fun z => u * x i z).atSite c := by
  refine (realizes_tap_query  hs hu ?_
    (x := fun i z => approxStage L i <| x i z) ?_ ?_).congr ?_
  exact hx.mono fun i hi => hi.1.post <| L.red i
  exact hx.mono fun _ hi z => π_approxStage <| hi.2 z
  exact .of_forall fun _ _ _ => congrArg _
  filter_upwards [hx] with i hi
  rw [weighted_id]
  simp_rw [approxStage_val <| hi.2 _]

theorem realizes_read_ask {x : ∀ i, X i → B}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
    (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    ((L.ask I 0 c s).read fun i z => L.red i <| x i z : Read L.series A).Realizes
      fun i => (Leg.power L.lab fun z => u * x i z).atSite c := by
  rw [← Read.realizes_add_tap_zero_iff x, ← bot_sup_eq <| (L.ask ..).read _, ← Read.tap_zero x]
  exact realizes_tap_sup_read_ask hx hu hs
end OAI.NumberTheory.Beal.LocalModel.BoseImpl
