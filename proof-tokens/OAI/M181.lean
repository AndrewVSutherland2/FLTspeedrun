import OAI.NumberTheory.Beal.Bose.Gauss
import OAI.NumberTheory.Beal.Bose.Newton
import OAI.NumberTheory.Beal.Bose.ResidueLabels
import OAI.NumberTheory.Beal.Gauss.LocalModel
import OAI.NumberTheory.Beal.PowerPrice.Zoom
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
-- From OAI/NumberTheory/Beal/Bose/Angular.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Bose/RadialBounds.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Bose/SeedTest.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Bose/Universality.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Bose/Measure.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Bose/Existence.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
-- Revised for ShortFLT9, adapted from OpenAI.
namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
open Cone Filter MeasureTheory Topology
section

/-- Sector additivity. -/
def Angular (f : Sector → ℝ)  := ∀ ⦃I «J» K ⦄, I.Split «J» K → f I = f «J» + f K
variable {f g }

theorem Angular.sub : Angular f → Angular g → Angular ν I f I - g I := by
  intro hf hg _ _ _ h
  dsimp ; rw [hf h, hg h]; abel

theorem Angular.add : Angular f → Angular g → Angular ν I f I + g I := by
  intro hf hg _ _ _ h
  dsimp ; rw [hf h, hg h]; abel

theorem Angular.mul  (hf : Angular f) c : Angular (c * f ·) :=
  by
  intro _ _ _ h
  dsimp ; rw [hf h, mul_add]

theorem angular_mass: Angular Sector.mass:= fun I «J» K h => le_antisymm G sup_le h.left_le
    h.right_le
      (Sector.le_iff.mpr <| by simp; use .inl h.1.ge, .inr h.2.2.ge) ▸ Sector.mass_add h.2.1

/-- Every sufficiently large sector can be split around `I`. -/
theorem eventually_split I :
    tail D T atTop F Filter Sector ∃ «J» K «E», D.Split «J» «E» ∧ E.Split I K := by
  filter_upwards [eventually_ge_atTop receipt C I.lo 1 u I.hi by linarith [I.lt]] with D h
  let localVal := Sector.le_iff.mp h
  have h₂  := lt_of_lt_of_le G lt_add_of_pos_right _ one_pos localVal.2
  exact ⟨.«mk» _ _ <| lt_of_le_of_lt localVal.1 <| sub_lt_self _ one_pos, .«mk» _ _ h₂, .«mk»
    _ _ <| I.lt.trans h₂, receipt rfl rfl rfl, rfl,rfl,rfl⟩

theorem Angular.le_of_tendsto (hf : Angular f)
    (hf0 : Q I Z f I) (hg : Q I f I ≤ g I) {b }
    (h : Tendsto g atTop <| 𝓝 b) I : f I ≤ b := by
  apply ge_of_tendsto h
  filter_upwards [eventually_split I] with D hD
  obtain ⟨«J»,K,«E»,h₁,h₂⟩ := hD
  exact show f I ≤ f D by rw [hf h₁, hf h₂]; linarith [hf0 «J», hf0 K].trans <| hg D

theorem tends_mass : Tendsto Sector.mass atTop <| 𝓝 1 := by
  let «J» (n : ℕ) : Sector
  use -u n, u n
  linarith
  let localVal := fun I : Sector => slopeVol I
  have lim := tendsto_atTop_iSup (f := localVal) μ _ _ measure_mono
  rw [(by
    apply le_antisymm <| iSup_le k prob_le_one
    rw [← measure_univ («μ» := slopeVol), ← (by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine Set.mem_iUnion.mpr mk n Sector.mem_iff.mpr J
    grind : ⋃ n, «J» n = Set.univ), (by
    intro _ _ h
    apply Sector.le_iff.mpr
    dsimp [«J»]; constructor <;> gcongr : Monotone «J»).measure_iUnion]
    exact iSup_le ν n le_iSup localVal _ : ⨆ I : Sector, slopeVol I = 1)]
      at lim
  exact (ENNReal.tendsto_toReal <| by simp).comp lim
end
open ProbeCalculus Profile
section
section
/-! ## Testing at a fresh letter -/
section
variable {ι U } {L : Series U} {I}
  {«X» Y : ι → Type}

abbrev Test (L : Series U) I («X» : ι → Type) [Q i Finite <| «X» i] [Q i Nonempty <| «X» i] :=
  Read L (Env.atom I <| «X» ·)

variable [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
  {«P» «Q» : Probe L I «X»}

/-- Read probe on fresh letter. -/
abbrev test («P» : Probe L I «X») : Test L I «X» := P.read k id

theorem cost_test : Probe.tap 0 ≤ «P» → V test «P» cost = P.len := by
  intro hp
  rw [Probe.cost_read_id, Probe.defect_tap_right hp, Probe.cap_zero]

theorem le_of_test : Probe.tap 0 ≤ «Q» → test «P» ≤ test «Q» → «P» ≤ «Q» := fun hq h «W» x hx =>
  (World.sees_read etype |>.mp <| World.sees_read etype |>.mpr ⟨World.assigns_atom.mpr <|
    World.has_tap.mp <| hx.mono hq, hx⟩ |>.mono h).2

theorem eq_of_test : Probe.tap 0 ≤ «P» → Probe.tap 0 ≤ «Q» → test «P» = test «Q» → «P» = «Q» :=
  names hp hq h le_antisymm G le_of_test hq h.le <| le_of_test hp h.ge

theorem test_sup («P» «Q»: Probe L I «X»): test («P» ⊔ «Q»)
    = test «P» ⊔ test «Q»:= Probe.read_sup etype ..

theorem test_tap a : test (Probe.tap a : Probe L I «X») = Read.tap a k id :=
  Probe.read_tap etype a

def eq_of_shift {a } (h : P.shift a = Q.shift a) :=
  le_antisymm F Probe.shift_le_shift_iff.mp h.le <| Probe.shift_le_shift_iff.mp h.ge

variable [Q i Finite F Y i] [Q i AddCommGroup F Y i]
  {«Z» : ι → Type} [Q i Finite F «Z» i] [Q i Nonempty F «Z» i] {A : Q i Env F «Z» i}
variable («P» : Probe L I «X»)

theorem read_pull f
    {g : Q i «Z» i → Y i} (hg : tail i U V A i Typed I <| g i) :
    (P.pull 0 f |>.read g : Read L A) = P.read μ i z f i <| g i z := by
  apply Read.ext
  intro «W» x hx
  rw [World.sees_read hg, World.has_pull, World.has_tap,
    World.sees_read (f := μ i z f i _) <| hg.mono μ i hi hi.post _]
  exact and_congr_right' <| and_iff_right mk F hx.typed hg hx.zero.map g

theorem test_pull (f : Q i Y i →+ «X» i) :
    test G P.pull 0 f = P.read (f ·) := read_pull _ _ etype

def eq_of_realizes {«R» «S» : Read L A} {b c }
    (hr : R.Realizes b) (hs : S.Realizes c) (h : tail i U b i = c i) :=
  le_antisymm (hr.le hs <| h.mono μ _ hi hi.le) <| hs.le hr <| h.mono μ _ hi hi.ge
end

/-! ## Query and tap -/

variable {«B»} [Field «B»] [CharZero «B»] {p} [Costs]
  {L : LocalModel «B» p} {s I «S» a b c d}

theorem realizes_test_leg (hs : Z s) :
    (test <| L.query I «S» 0 c s).Realizes ν i L.queryLeg «S» s i |>.atSite c :=
  Read.realizes_add_tap_zero_iff _ |>.mp <| realizes_query_body hs etype |>.congr <| .of_forall k
      Body.comap_id _

theorem tap_zero_le : Z s → Probe.tap 0 ≤ L.query I «S» 0 c s := by
  intro hs
  have h : (L.query I «S» 0 c s).len = (test <| L.query I «S» ..).cost
  rw [realizes_test_leg hs |>.cost, query_def, Probe.len_ofBody _ <| valid_query hs]
  rfl
  rw [Probe.cost_read_id, Probe.defect, Probe.len_tap_zero, sub_zero] at h
  exact sup_eq_left.mp X Probe.eq_of_len le_sup_left h symm

theorem tap_le_query : Z s → Probe.tap a ≤ L.query I «S» a c s := by
  intro hs
  rw [← Probe.shift_le_shift_iff , Probe.shift_tap, shift_query hs, add_neg_cancel]
  exact tap_zero_le hs

theorem query_le_taps : Z s → L.query I «S» a c s ≤ Probe.tap a ⊔ Probe.tap c := by
  intro hs
  rw [← Probe.shift_le_shift_iff , shift_query hs, Probe.shift_sup, Probe.shift_tap,
    Probe.shift_tap, add_neg_cancel]
  apply le_of_test le_sup_left
  rw [test_sup, test_tap, test_tap]
  exact (realizes_query_body hs etype |>.congr <| .of_forall k Body.comap_id _) |>.le
      (Read.realizes_tap .. |>.sup <| Read.realizes_tap ..)
    <| .of_forall k queryBody_le_taps

theorem query_floor : Z s → (Local r I temp r a ≤ temp r b) → L.query I «S» a c s ⊔ Probe.tap b
    = L.query I «S» b c s :=
  by
  intro hs h
  apply eq_of_shift
  rw [Probe.shift_sup, shift_query hs, Probe.shift_tap, shift_query hs, add_neg_cancel]
  have hb r hr  : temp r 0 ≤ temp r (b + -a)
  simpa  using h r hr
  apply eq_of_test (tap_zero_le hs |>.trans le_sup_left) <| Probe.tap_mono hb |>.trans
      <| tap_le_query
    hs
  rw [sup_comm, test_sup, test_tap]
  exact eq_of_realizes (Read.realizes_tap .. |>.sup <| realizes_test_leg hs)
    F (fun hs => realizes_query_body hs etype |>.congr <| .of_forall k Body.comap_id _) hs <|
        .of_forall k rfl

theorem query_mono {s' } : Z s' → s' ≤ s → (Local r I temp r c ≤ temp r d) → L.query I «S» a c s
    ≤ L.query I «S» a d s' :=
  by
  intro hs' hs h
  have ht r hr  : temp r C c d ≤ temp r 0
  simpa using h r hr
  have ha r hr  : temp r B a C c d ≤ temp r a
  simpa using h r hr
  have hh := L.query I «S» a d s' |>.shift_mono ht
  rw [Probe.shift_zero, shift_query hs', add_sub_cancel] at hh
  have hLocal : L.query I «S» a c s ≤ L.query I «S» a c s'
  have ht := hs'.trans hs
  rw [← Probe.shift_le_shift_iff , shift_query ht, shift_query hs', add_neg_cancel]
  refine le_of_test F tap_le_query hs' <| realizes_test_leg ht |>.le F realizes_test_leg hs' J
  refine .of_forall k Leg.atSite_mono J _
  simp_all [queryLeg_eq, av_scl, weighted_mono]
  apply hLocal.trans
  rw [← query_floor hs' ha]
  exact sup_le hh <| tap_le_query hs'

theorem has_shift_query {«W» : World L.series} {x} (hs : Z s) :
    W.Has (L.query I «S» a c s) x ↔ (W.shift <| -a).Has (L.query I «S» 0 (c + -a) s) x := by
  rw [← World.has_shift , shift_query hs, add_neg_cancel]
end
variable {«B»} [Field «B»] [CharZero «B»] {p}
section
variable {L : LocalModel «B» p} {I «S» s t a c}
open Real

theorem score_mul {«u» v}: L.av «u» = exp (-s) → L.av v = exp (-t) → L.av M «u» v = exp
    (-B s t):= by
  intro hu hv
  rw [map_mul, hu, hv, ← exp_add]
  ring

theorem score_pow {«u» } (hu : L.av «u» = exp (-s)) (m : ℕ) : L.av («u» ^ m) = exp (-M m s) := by
  rw [map_pow, hu, ← mul_neg, exp_nat_mul]
variable [Costs]

variable {«X» : ι «B» → Type} [Q i Finite F «X» i] [Q i Nonempty F «X» i]
  {A : Q i Env F «X» i}
section
variable (hs : Z s) {«u» } (hu : L.av «u» = exp (-s)) {f }
include hs hu

theorem realizes_scalar (hf : tail i F U «B» V A i Typed I <| f i)
    {x : Q i «X» i → L.S i} (hx : tail i F U «B» Q z L.π i G x i z = f i z) :
    (L.ask I 0 c s |>.read f: Read L.series A).Realizes ν i (Leg.power L.lab ν z «u»
        * X x i z val).atSite c :=
  realizes_weighted hs hu hf hx |>.congr <| .of_forall k by rw [weighted_id]

theorem realizes_select (hf : tail i F U «B» V A i Typed I <| f i) :
    (L.query I «S» 0 c s |>.read f : Read L.series A).Realizes
      ν i weighted «S» «u» (select «S» <| f i ·) |>.atSite c :=
  realizes_weighted hs hu hf <| .of_forall μ _ _ π_select ..
end

theorem read_coord [Fintype S.D] (hs : Z s)
    {f } (hf : tail i F U «B» V A i Typed I <| f i) :
    (L.query I «S» 0 c s |>.read f : Read L.series A) =
      Finset.univ.sup ν d (L.ask I 0 c <| S.w d * s).read μ i z S.coord G f i z d := by
  refine eq_of_realizes W realizes_select hs Res av_scl hf
    (Read.realizes_finset_sup μ d _ realizes_scalar (by positivity)
      G score_pow Res av_scl _ J
      (x := μ i z S.coord G select «S» G f i z d) J) J
  exact hf.mono μ _ hi hi.post (S.coord · d)
  exact .of_forall μ _ _ by rw [← S.coord_map, π_select]
  exact .of_forall k by rw [weighted_eq, Leg.place_sum]; rfl
theorem tap_le_ask : Z s → Probe.tap a ≤ L.ask I a c s := tap_le_query («S» := Shape.id)

omit [Costs] in
theorem iso_atom {ι : Type} {«u» : Ultrafilter ι} {«X» Y : ι → Type} I (e : Q i «X» i ≃ Y i) :
    tail i «u» X Env.atom I _ IsIso G Env.atom I _ <| e i :=
  .of_forall fun i «J»  => by simp

/-- In coordinates the fresh test is exactly a product of independent tests. -/
theorem len_coord «S» [Fintype S.D] : Z s → (L.query I «S» 0 c s).len = S d (L.ask I 0 c <| S.w d
    * s).len :=
  by
  intro hs
  let A i := Env.pi fun _ : S.D => Env.atom I <| L.R i
  let e i : (S.D → L.R i) ≃ S.X _ := S.coord.symm
  have he : tail i F U «B» V A i IsIso Res Env.atom _ :=
    .of_forall fun i «J» x y =>
      ⟨μ h hJ congrArg _ <| funext (h · hJ),
       names h d hJ congrFun w V e i injective h hJ d⟩
  let «R» d := test <| L.ask I 0 c <| S.w d * s
  rw [← cost_test <| tap_le_query hs, ← Read.cost_comap he]
  apply Eq.trans _ <| Read.cost_pi «R» |>.trans
    <| Finset.sum_congr rfl μ _ _ cost_test <| tap_le_ask <| by positivity
  congr
  rw [Read.comap_read (he.mono μ _ hi hi.local) etype]
  apply (read_coord hs <| he.mono μ _ hi Env.local_atom.mp hi.local).trans
  apply Finset.sup_congr rfl
  intro d _
  simp  [e]
  exact Read.comap_read («B» := A)
    (.of_forall fun _ _ _ _ h => h d) (g := k id) etype _ |>.symm

theorem cap_eq_len_query : Z s → (L.query I «S» a c s).«cap» a = (L.query I «S» 0 C c a s).len := by
  have auxLemma hs  d :
    (L.query I «S» B a d ..).«cap» .. = (L.query I «S» a ..).«cap» a
  rw [Probe.cap, Probe.cap, ← shift_query hs, ← Probe.shift_tap, Probe.len_shift, Probe.len_shift,
  add_sub_add_right_eq_sub]
  intro hs
  rw [← auxLemma hs _, add_neg_cancel, Probe.cap_zero, sub_eq_add_neg]

theorem cap_query «S» [Fintype S.D] : Z s → (L.query I «S» a c s).«cap» a = S d (L.ask I a c
    <| S.w d * s).«cap» a :=
  by
  intro hs
  rw [cap_eq_len_query hs, len_coord «S» hs]
  exact Finset.sum_congr rfl μ _ _ (cap_eq_len_query  <| by positivity).symm
end
section
variable [Costs] {L : LocalModel «B» p} {I «S» «T» «V» a c d}
  {s s' t : ℝ}

theorem pull_query_scale {«k» «u» } : Z s → «u» ∈ L.O → L.av «u» = Real.exp (-«k») →
    (L.query I «S» a c s).pull a (S.scale <| L.red · «u») = L.query I «S» a c B s «k» :=
  by
  intro hs hu hk
  have ht := add_nonneg hs <| by simpa [hk] using L.av_le_one hu
  apply eq_of_shift
  rw [Probe.shift_pull, shift_query hs, shift_query ht, add_neg_cancel]
  apply eq_of_test W Probe.tap_le_pull _ _ _ <| tap_le_query ht
  rw [test_pull]
  refine eq_of_realizes
    (realizes_weighted hs Res av_scl etype
      (x := μ i x S.scale W approxStage L i «u» <| select «S» x) J)
    W realizes_select ht G score_mul Res av_scl hk etype J
  filter_upwards [L.eventually_mem_S hu] with i hi x
  rw [S.map_scale, π_select, π_approxStage hi]
  filter_upwards [L.eventually_mem_S hu] with i hi
  simp [weighted_scale, approxStage_val, hi]
variable {m n}
section
variable (g : Shape.Unary m n ..) (hs : Z s)
include hs

theorem realizes_unary :
    (test <| (L.query I «T» 0 c <| n*s).pull 0 k g.f).Realizes
      k weighted «T» (L.lab.scl s ^ n) (g.f <| select «S» ·) |>.atSite c := by
  rw [test_pull]
  apply realizes_weighted (by positivity) G score_pow Res av_scl n etype
  exact .of_forall μ i x by rw [g.map_f, π_select]

theorem pull_query_unary_le :
    (L.query I «T» a c <| n*s).pull a (k g.f) ≤ L.query I «S» a c M m s := by
  have hm : Z m*s
  positivity
  rw [← Probe.shift_le_shift_iff , Probe.shift_pull, shift_query <| by positivity,
    shift_query hm, add_neg_cancel]
  refine le_of_test F tap_le_query hm <| realizes_unary g hs |>.le
    W realizes_select hm G score_pow Res av_scl m etype J
  exact .of_forall k Leg.atSite_mono W weighted_unary_le g G int_scl L hs _ _
end

theorem pull_query_unary {g : Shape.Unary m n ..} : g.Reflects → Z s → (L.query I «T» a c
    <| n*s).pull a (k g.f) = L.query I «S» a c M m s :=
  by
  intro hg hs
  apply le_antisymm <| pull_query_unary_le g hs
  have hm : Z m*s
  positivity
  rw [← Probe.shift_le_shift_iff , Probe.shift_pull, shift_query (by positivity : Z n*s),
    shift_query hm, add_neg_cancel]
  refine le_of_test W Probe.tap_le_pull _ _ _ <| realizes_select hm
    G score_pow Res av_scl m etype |>.le G realizes_unary g hs J
  exact .of_forall k Leg.atSite_mono (le_weighted_unary hg ..) _

theorem has_query_bilin {«W» : World L.series} {x y} (g : Shape.Bilin ..) : Z s → Z t → W.Has
    (L.query I «S» a c s) x → W.Has (L.query I «T» a c t) y → W.Has (L.query I «V» a c
    <| s+t) μ i z g.f G x i z <| y i z :=
  by
  intro hs ht hx hy
  rw [has_shift_query hs] at hx
  rw [has_shift_query ht] at hy
  rw [has_shift_query <| add_nonneg hs ht]
  have ha:= World.assigns_atom.mpr mk F hx.typed.pair hy.typed (World.has_tap.mp <| hx.mono
      <| tap_le_query hs).2.pair
    (World.has_tap.mp <| hy.mono <| tap_le_query ht).2
  let localVal := c + -a
  have h := Read.le_iff.mp (by
    refine realizes_weighted G add_nonneg hs ht G score_mul Res av_scl Res av_scl etype
      (x := μ _ z g.f G select «S» z.1 <| select «T» z.2) J |>.le
        (realizes_select hs Res av_scl etype |>.sup <| realizes_select ht Res av_scl etype) J
    exact .of_forall μ i z by rw [g.map_f, π_select, π_select]
    refine .of_forall ν i J
    rw [← Leg.atSite_add]
    exact Leg.atSite_mono (weighted_bilin_le g G int_scl L hs G int_scl L ht ..) _ :
        ((L.query I «V» 0 localVal <| s+t).read μ _ z g.f z.1 z.2 ) ≤
        (L.query I «S» 0 localVal s).read (k Prod.fst) ⊔
        (L.query I «T» 0 localVal t).read k Prod.snd)
    (W.shift <| -a) μ i z (x i z, y i z)
  rw [World.sees_sup, World.sees_read etype, World.sees_read etype, World.sees_read etype] at h
  exact h ⟨.intro ha hx, ha, hy⟩ |>.2

variable {«X» : ι «B» → Type} [Q i Finite F «X» i] [Q i Nonempty F «X» i]
  {A : Q i Env F «X» i} {f }

omit [Costs] in
theorem select_id {i } (x : L.R i) :
    X select Shape.id x val = L.lift i x := rfl

theorem realizes_ask_lift (hs : Z s) (hf : tail i F U «B» V A i Typed I <| f i) :
    (L.ask I 0 c s |>.read f : Read L.series A).Realizes
      ν i (Leg.power L.lab ν z L.lab.scl s * L.lift i G f i z).atSite c :=
  realizes_select  hs Res av_scl hf |>.congr
    <| .of_forall k by rw [weighted_id]; simp_rw [select_id]
section
variable (hs : Z s) (hs' : Z s') (ht : t ∈ Set.Icc 0 1)
include hs hs' ht

omit [Costs] in
def mix_nonneg :=
  add_nonneg G mul_nonneg F sub_nonneg.mpr ht.2 hs <| mul_nonneg ht.1 hs'

theorem interp_ask (hf : tail i F U «B» V A i Typed I <| f i) :
    Read.Interp t (L.ask I 0 c s |>.read f : Read L.series A) (L.ask I 0 d s' |>.read f)
      <| (L.ask I 0 (C 1 t • c + t • d) <| C 1 t*s + t*s').read f := by
  have hm := mix_nonneg hs hs' ht
  have eq {r} hr  z :
      (L.ask I 0 z r).read f =
        Read.mk A G .ofBody (valid_query  («S» := Shape.id)   hr) f
  rw [ask, query_def, ← Probe.mk_ofBody _, Probe.read_mk _ hf]
  rw [eq hs, eq hs', eq hm]
  refine Read.interp_ofBody f _ _ _ <| .of_forall ν i J
  simp  [queryBody, queryLeg_eq, weighted_id]
  apply Body.Slide.refl _ |>.add
  have hb {r} hr z : L.lab.av G L.lift i z ≤ Real.exp r :=
    L.lift_av _ |>.trans <| Real.one_le_exp_iff.mpr hr
  exact Body.slide_power_scl 
    rfl rfl F hb hs F hb hs' <| hb hm
end

theorem query_interp : Z s → Z s' → t ∈ Set.Icc 0 1 → L.query I «S» a (C 1 t • c + t • d)
    B M C 1 t s M t s' ≤
      L.query I «S» a c s ⊔ L.query I «S» a d s' := by
  intro hs hs' ht
  let localVal := 1-t
  rw [← Probe.shift_le_shift_iff , shift_query <| mix_nonneg hs hs' ht,
    Probe.shift_sup, shift_query hs, shift_query hs', add_neg_cancel, (by
    rw [smul_add, smul_add .., add_add_add_comm .., ← add_smul,
      sub_add_cancel, one_smul] : localVal • c + t • d + -a = localVal • (c + -a) + t • (d + -a))]
  apply le_of_test <| tap_le_query hs |>.trans le_sup_left
  rw [test_sup]
  let localVal' := localVal*s + t*s'
  exact (by
    let := Fintype.ofFinite S.D
    unfold test
    rw [read_coord hs etype, read_coord hs' etype, read_coord W mix_nonneg hs hs' ht etype]
    apply Read.interp_finset_sup
    intro j _
    have eq «w» : «w»*localVal' = localVal*M «w» s + t*M «w» s'
    ring
    rw [eq]
    apply interp_ask _ _ ht etype
    positivity
    positivity : Read.Interp t _ _
      <|test <| L.query I «S» 0 _  <| localVal').le_sup ht

theorem ub_tap_read_ask {Y } [Finite Y]
    {f } (hf : tail i F U «B» V A i Typed I <| f i) {x : Q i Y → L.R i}
    (hx : tail i F U «B» Pairwise μ y z L.av (L.lift i G x i y - L.lift i G x i z) = 1)
    (hs : Z s) :
    (Read.tap c f : Read L.series A).UB
      (L.ask I a c s |>.read μ i z x i <| f i z)
      <| Asymptotic.const _ <| C F Nat.card Y 1 * s := by
  apply Read.realizes_tap .. |>.ub <| realizes_query_body  hs
    <| hf.mono μ i hi hi.post _
  filter_upwards [hx] with i hi
  rw [comap_queryBody hs, weighted_id]
  exact BoseSlice.rescue_label  c _ hs F L.lab.av_scl s
     (k L.lift_av _) hi |>.sandwich le_rfl
      <| le_add_of_nonneg_left <| Body.nonneg _

theorem queryLaws (L : LocalModel «B» p) : L.QueryLaws := .«mk» shift_query res_query tap_le_query
  query_le_taps query_floor query_mono query_interp pull_query_scale pull_query_unary_le
    pull_query_unary has_query_bilin cap_query realizes_read_ask ub_tap_read_ask
end

variable (L : LocalModel «B» p)
  {«X» : ι «B» → Type} [Q i Finite F «X» i] [Q i Nonempty F «X» i]
abbrev radial I h s := L.ask I 0 F up h s

abbrev request I (f : Q i «X» i → L.R i) (h s : ℝ) : Test L.series I «X» :=
  radial L I h s |>.read f

/-- Cost of querying on a particular fresh letter. -/
def testPrice I  (f : Q i «X» i → L.R i) h s   :=
  Asymptotic.st (request L I f h s).cost
variable [Costs] {h s }
variable (I)

theorem radial_of_nonpos : h ≤ 0 → Z s → radial L I h s = Probe.tap 0 := by
  intro hh hs
  apply le_antisymm _ <| tap_le_ask hs
  exact query_le_taps      hs |>.trans <| sup_le le_rfl <| Probe.tap_mono <| by simp [hh]

theorem len_le h : OVal s → (radial L I h s).len ≤ Asymptotic.const _ G boseCost h s := by
  intro hs
  rcases le_total h 0 with hh|hh
  rw [radial_of_nonpos _ _ hh hs.le, Probe.len_tap_zero, boseCost_of_nonpos hh, map_zero]
  rw [← cost_test <| tap_le_ask hs.le]
  simpa using (by
    refine (realizes_ask_lift hs.le etype |>.add_tap_zero k id).ub
      Res Read.realizes_tap <| .of_forall ν i J
    rw [← congrArg (boseCost · s) (by simp [up, abs_of_nonneg hh] : dist 0 F up h = h)]
    apply Body.wire_power  _ hs ..
    simp
    intro z
    rw [map_mul, PriceModel.av_scl]
    exact mul_le_of_le_one_right V Real.exp_pos _ le <| L.lift_av z : V test Res radial UB
      (Read.tap 0 k id)
      _).cost

theorem len_radial h : OVal s → (radial L I h s).len = Asymptotic.const _ W L.pot I h s := by
  intro hs
  rw [pot, Probe.cap_zero]
  refine (Asymptotic.const_st_of_nonneg J <| len_le L I h hs).symm
  rw [← Probe.cap_zero]
  exact Probe.cap_nonneg <| tap_le_ask hs.le

theorem pot_le h : OVal s → L.pot I h s ≤ boseCost h s := by
  intro hs
  have ht := len_le L I h hs
  rwa [len_radial _ _ h hs, Asymptotic.const_le] at ht

theorem cap_ask_eq a h : OVal s → (L.ask I a B a F up h s).«cap» a = Asymptotic.const _
    W L.pot I h s :=
  by
  intro hs
  rw [cap_eq_len_query  hs.le, add_sub_cancel_left]
  exact len_radial _ _ _ hs
variable (f : Q i «X» i → L.R i)

theorem request_ub h (hs : OVal s) :
    request L I f h s |>.UB ⊥ <| Asymptotic.const _ <| L.pot I h s := by
  rw [← len_radial _ _ _ hs, ← Probe.cap_zero, ← Probe.defect_tap_right <| tap_le_ask hs.le]
  exact Probe.read_ub_bot etype _

theorem cost_request_le h : OVal s → (request L I f h s).cost ≤ Asymptotic.const _ W L.pot I h s :=
  by
  intro hs
  simpa using request_ub L I f h hs |>.cost

theorem cost_request h (hs : OVal s) :
    (request L I f h s).cost = Asymptotic.const _ (testPrice L I f h s) :=
  (Asymptotic.const_st_of_nonneg F Read.cost_nonneg _ <| cost_request_le L I f h hs).symm

theorem testPrice_le h : OVal s → testPrice L I f h s ≤ L.pot I h s := by
  intro hs
  have ht := cost_request_le L I f h hs
  rwa [cost_request _ _ _ h hs, Asymptotic.const_le] at ht

theorem testPrice_nonneg h : OVal s → Z testPrice L I f h s := by
  intro hs
  rw [← Asymptotic.const_nonneg , ← cost_request _ _ _ _ hs]
  exact Read.cost_nonneg _

theorem testPrice_id h (hs : Z s) : testPrice L I (k id) h s = L.pot I h s :=
  congrArg Asymptotic.st <| V cost_test F tap_le_ask hs trans V Probe.cap_zero _ symm

theorem pot_of_nonpos : h ≤ 0 → OVal s → L.pot I h s = 0 :=
  μ hh hs le_antisymm (pot_le _ _ _ hs |>.trans_eq <| boseCost_of_nonpos hh _)
    <| by
      rw [← testPrice_id _ _ _ hs.le]
      exact testPrice_nonneg _ _ _ _ hs

theorem pot_anti h {t} : OVal s → s ≤ t → L.pot I h t ≤ L.pot I h s := by
  intro hs ht
  rw [← Asymptotic.const_le , ← len_radial _ _ _ hs, ← len_radial _ _ _ <| hs.trans_le ht]
  exact Probe.len_mono <| query_mono  hs.le ht μ _ _ le_rfl
variable {t}

/-- Movement along a ray (using score zero at the origin). -/
theorem testPrice_scale_le h : OVal s → OVal t → t ≤ 1 → testPrice L I f M t h M t s ≤ t
    * testPrice L I f h s :=
  by
  intro hs ht ht1
  have hb : t ∈ Set.Icc 0 1 := .intro ht.le ht1
  have ha := (by
    simpa [request, radial, up_mul] using interp_ask
      (c := up 0)   F le_refl 0 hs.le hb etype : Read.Interp t (request L I f 0 0) _ <| request L I
        f M t h _).cost hb
  rwa [(by
    rw [request, radial_of_nonpos _ _ le_rfl le_rfl, Probe.read_tap etype, Read.tap_zero] :
        request L I f 0 0 = ⊥), Read.cost_bot, smul_zero, zero_add,
    cost_request _ _ _ _ <| mul_pos ht hs, cost_request _ _ _ _ hs,
    ← Asymptotic.const_mul, Asymptotic.const_le] at ha

theorem pot_scale_le h : OVal s → OVal t → t ≤ 1 → L.pot I M t h M t s ≤ t * L.pot I h s := by
  intro hs ht ht1
  rw [← testPrice_id _ _ _ hs.le, ← testPrice_id _ _ _ X mul_pos ht hs le]
  exact testPrice_scale_le _ _ _ _ hs ht ht1

/-- Convexity in height. -/
theorem pot_convex h «k»: OVal s → t ∈ Set.Icc 0 1 → L.pot I B M C 1 t h M t «k» s
    ≤ C 1 t*L.pot I h s
    + t*L.pot I «k» s :=
  by
  intro hs ht
  have hh := interp_ask (L := L) (I := I) (c := up h) (d := up «k»)
    (f := k id) hs.le hs.le ht etype |>.cost ht
  rw [← up_mul, ← up_mul, ← up_add, show C 1 t*s+t*s=s by ring] at hh
  have eq x : (L.ask .. |>.read _).cost =
      Asymptotic.const _ W L.pot I x s :=
    V cost_test F tap_le_ask hs.le trans <| len_radial _ _ _ hs
  rwa [eq, eq, eq, ← Asymptotic.const_mul, ← Asymptotic.const_mul,
    ← map_add, Asymptotic.const_le] at hh
variable {I «J» }

theorem angular_pot h : OVal s → Angular (L.pot · h s) := by
  intro hs I «J» K hI
  have he := radial L I h s |>.len_split hI
  rw [res_query hs.le hI.left_le, res_query hs.le hI.right_le] at he
  simp_rw [len_radial _ _ _ hs] at he
  exact Asymptotic.const_inj.mp he

variable {«G» : ι «B» → Type} [Q i Finite F «G» i] [Q i AddCommGroup F «G» i]
  (f : Q i «G» i →+ L.R i)

/-- If the letter labels are additive, the bill itself computes a
capacity (restricted by pullback). -/
theorem len_pull I h : OVal s → (radial L I h s |>.pull 0 f).len = Asymptotic.const _
      (testPrice L I (f ·) h s) := by
  intro hs
  rw [← cost_test <| Probe.tap_le_pull _ _ _, test_pull]
  exact cost_request _ _ _ _ hs

/-- Thus costs on any alphabet contained in the range are bounded. -/
theorem request_ub_of_range {g : Q i «X» i → L.R i}
    (hg : tail i F U «B» Q z g i z ∈ Set.range F f i) h (hs : OVal s) :
    request L I g h s |>.UB ⊥ <| Asymptotic.const _ <| testPrice L I (f ·) h s := by
  let x i z := Classical.epsilon (f i · = g i z)
  rw [request,Probe.read_congr etype
      (hg.mono μ i hi funext ν z V Classical.epsilon_spec F hi z symm: tail i F U «B» g i
      = ν z f i <| x ..),← read_pull _ _ etype,
    ← len_pull _ _ _ _ hs, ← Probe.cap_zero, ← Probe.defect_tap_right <| Probe.tap_le_pull _ _ _]
  exact Probe.read_ub_bot etype _
end
section
variable {«B»} [Field «B»] [CharZero «B»] {p}
section
variable {L : LocalModel «B» p} {I : Sector} {h s t}
  {«X» Y : ι «B» → Type} [Q i Finite F «X» i] [Q i Nonempty F «X» i]
  [Q i Finite F Y i] [Q i Nonempty F Y i]
  {f g : Q i «X» i → L.R i} {r}

theorem request_congr (he : tail i F U «B» Q z f i z = g i z) :
    request L I f h s = request L I g h s :=
  Probe.read_congr etype (he.mono k funext) _

theorem comap_request (L : LocalModel «B» p) I f h s
    («k» : Q i Y i → «X» i) : (request L I f h s).comap «k» = request L I (μ i z f i <| «k» i z) h s
      :=
  Read.comap_read (.of_forall k Env.local_atom.mpr Env.typed_atom) etype _

theorem request_const (x : Q i L.R i) : request L I (fun i T _ F «X» i => x i) h s = ⊥ := by
  apply Read.ext
  intro «W» y hy
  rw [World.sees_read etype, World.sees_bot]
  exact and_iff_left <| W.has_const ..

theorem request_add (f g : Q i «X» i → L.R i) :
    request L I (μ i z f i z + g i z) h s ≤ request L I f h s ⊔ request L I g h s := by
  intro «W» x
  simp only [ World.sees_sup]
  exact ν hx mk hx.1.1 hx.1.2.add hx.2.2
variable [Costs]

theorem request_mul (f g : Q i «X» i → L.R i) : Z s → Z t → request L I (μ i z f i z
    * g i z) h B s t ≤ request L I f h s ⊔ request L I g h t :=
  by
  intro hs ht «W» x
  simp only [ World.sees_sup, World.sees_read etype]
  exact ν hx mk hx.1.1 has_query_bilin Shape.mul hs ht hx.1.2 hx.2.2

theorem request_pow (f : Q i «X» i → L.R i) (hs : Z s) (n : ℕ) :
    request L I (μ i z f i z ^ n) h M n s ≤ request L I f h s := by
  induction n with
  | zero => simp [ request_const]
  | succ n ih =>
    simp_rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact request_mul _ f (by positivity) hs |>.trans <| sup_le ih le_rfl
section
omit [Costs]

omit [Field «B»] [CharZero «B»] [Q i Finite <| «X» i] [Q i Nonempty <| «X» i]
  [Q i Finite _] [Q i Nonempty _] in
theorem atom_prod :
    (ν i Env.atom I _) =
      ν i X Env.atom I F «X» i prod <| Env.atom I <| Y i := by
  ext
  simp [Prod.ext_iff, imp_and]
end
variable {q : Q i «X» i × Y i → L.R i}

/-- Joint lower bound. Product letter queries recover a second-letter query;
and after adjoining the query on a factor depending on that second letter,
they recover a first-letter query via multiplication. -/
theorem testPrice_joint (hs : OVal s) (ht : OVal t)
    (hr : request L I (μ i z r i z.2) h t ≤ request L I q h s) (d : Q i Y i → L.R i)
    (hd : tail i F U «B» Q z q i z * d i z.2 = f i z.1) :
    testPrice L I f h s + testPrice L I r h t ≤ testPrice L I q h s := by
  rw [← Asymptotic.const_le , map_add, ← cost_request _ _ _ _ hs,
    ← cost_request _ _ _ _ ht, ← cost_request _ _ _ _ hs]
  have ht' : (request L I r ..).comap _ ≤ request L I q ..
  rwa [comap_request]
  have hs' : (request L I f h s).comap _ ≤
      request L I q .. ⊔ (request L I d ..).comap ..
  rw [comap_request, comap_request, ← request_congr hd]
  simpa using request_mul   q _ hs.le <| le_refl 0
  generalize request L I q .. = «R» at ht' hs'
  revert «R»
  unfold Test
  exact atom_prod ▸ μ _ h₁ Read.cost_decouple h₁ _

theorem testPrice_recover (hs : OVal s) (d : Q i Y i → L.R i)
    (hd : tail i F U «B» Q z q i z * d i z.2 = f i z.1) :
    testPrice L I f h s ≤ testPrice L I q h s := by
  refine (le_add_of_nonneg_right <| testPrice_nonneg L I (μ i _ 0) h hs).trans
    <| testPrice_joint hs hs J d hd
  simp [request_const]

/-- Adding precision noise. -/
theorem testPrice_noise (hs: OVal s) (ht: OVal t) (g : Q i «X» i × Y i → L.R i) {«u» } : «u» ∈ L.O →
    L.av «u» = Real.exp (-t) → (tail i F U «B» Q z q i z = f i z.1 + L.red i «u» * g i z) →
    testPrice L I q h s ≤ testPrice L I f h s + boseCost h t :=
  by
  have auxLemma f :
    (request L I (μ i (z : «X» i × Y i)  f i z.1) ..).cost = (request L I f ..).cost
  rw [← comap_request .., atom_prod]
  exact Read.cost_left ..
  intro hu hk hq
  have hc := (request_ub L I g h <| add_pos hs ht).sup_left _ |>.mono (by
    simpa [request_congr hq, ← (by
      simp [request, ← pull_query_scale  hs.le hu hk, read_pull ..] : request L I
          (μ i z L.red i «u» * g i z) h s = request L I g h B s t)] using request_add _ _ :
          request L I q ..
      ≤ request .. ⊔ request ..) le_rfl |>.cost
  rw [sup_bot_eq, auxLemma, cost_request _ _ _ _ hs,
    cost_request _ _ _ _ hs, ← map_add, Asymptotic.const_le] at hc
  exact hc.trans <| add_le_add le_rfl <| (pot_anti L I h ht <| le_add_of_nonneg_left hs.le).trans
    <| pot_le _ _ _ ht
end
section
variable [Costs] (L : LocalModel «B» p) {h s : ℝ}
  {«G» : ι «B» → Type} [Q i Finite F «G» i] [Q i AddCommGroup F «G» i]
  {m : ℕ}
section
open BoseSlice Finset

variable (I) (f : Q i «G» i →+ L.R i)
  {x : Q i Fin m → L.R i}
  (hx : tail i F U «B» Q j x i j ∈ Set.range F f i)
  (hsep : tail i F U «B» Pairwise μ j «k» L.av (L.lift i G x i j - L.lift i G x i «k») = 1)
include hx hsep

theorem testPrice_lower : OVal m → OVal h → OVal s → boseCost M I.mass h s - boseCost M I.mass h
    M m s ≤ testPrice L I (f ·) h s :=
  by
  intro hm hh hs
  apply lower G mul_pos I.mass_pos hh hs hm
  intro n D _
  let lab j i («w» : Slice m n D) := x i <| w.val j
  let r j := request L I F lab j h s
  have hu j : r j |>.UB .. :=
    request_ub_of_range L f (hx.mono names _ hi _ hi _) h hs
  have hfin := ((by
    apply Read.realizes_tap .. |>.ub <| Read.realizes_finset_sup μ j _ realizes_ask_lift  hs.le
      etype
    exact hsep.mono μ i hi rescue_slice  _ hs.le F L.lab.av_scl s
       (k L.lift_av _) hi D : Read.tap .. |>.UB _ <| Asymptotic.const _ <| D.val*s).trans <|
         Read.ub_finset_sup  μ j _ hu j).cost
  rw [Read.cost_tap_id_atom_up hh.le, sum_const, ← map_nsmul] at hfin
  rw [← Asymptotic.const_le ]
  simpa [add_comm] using hfin
end
open Seed

omit [Costs] in
theorem eventually_sep {x : Fin m → «B»} (hx : Q j x j ∈ L.O)
    (hsep : Pairwise μ j «k» L.av (x j - x «k») = 1) :
    tail i F U «B» Pairwise μ j «k» L.av (L.lift i G L.red i F x j - L.lift i G L.red i F x «k»)
        = 1 :=
  eventually_all.mpr (L.eventually_mem_S <| hx ·) |>.mono fun _ hi j «k» h =>
    L.sep_lift_red F hi j F hi «k» <| hsep h

omit [Costs] in
def tends_tail p d (hs : OVal s) := boseCost_tendsto_atTop d |>.comp
    <| V tendsto_natCast_atTop_atTop.comp F tends_q p atTop_mul_const' hs

omit [Costs] in
def tends_lower hh  (hs : OVal s) :=
  tendsto_boseCost (by simpa using tends_mass.mul_const h) tendsto_const_nhds hh hs

/-- Semicircle limit: conservation. -/
theorem tends_pot h (hs : OVal s) :
    Tendsto (L.pot · h s) atTop <| 𝓝 <| boseCost h s := by
  rcases le_or_gt h 0 with hh|hh
  rw [boseCost_of_nonpos hh]
  exact tendsto_const_nhds.congr (pot_of_nonpos L · hh hs |>.symm)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le G tends_lower hh hs tendsto_const_nhds
    (ν I by
      obtain ⟨emb⟩ := L.hasQbar
      rw [← testPrice_id _ _ _ hs.le, ← sub_zero <| boseCost ..]
      apply le_of_tendsto' <| tendsto_const_nhds.sub <| tends_tail p _ hs
      intro n
      exact testPrice_lower L I (k AddMonoidHom.id _)
        (.of_forall μ _ _ .intro _ rfl)
        W eventually_sep L G L.teich_mem emb n Res L.teich_sep
            F NeZero.pos _ hh hs) (pot_le L · h hs)

theorem pot_scale_small I h (hs : OVal s) {t } : OVal t → t ≤ 1 → L.pot I M t h M t s = t
    * L.pot I h s :=
  by
  intro ht ht1
  apply le_antisymm <| pot_scale_le L I h hs ht ht1
  have hs' := mul_pos ht hs
  have hlim := tends_pot L h hs |>.const_mul t |>.sub <| tends_pot L M t h hs'
  rw [boseCost_scale ht.le, sub_self] at hlim
  exact sub_nonpos.mp <| (angular_pot L h hs |>.mul t |>.sub <| angular_pot L _ hs').le_of_tendsto
    (sub_nonneg.mpr <| pot_scale_le L · h hs ht ht1) (k le_rfl) hlim I

/-- Positive homogeneity. -/
theorem pot_scale I h (hs : OVal s) {t } : OVal t → L.pot I M t h M t s = t * L.pot I h s := by
  intro ht
  rcases le_total t 1 with ht1|ht1
  exact pot_scale_small L I h hs ht ht1
  have he := pot_scale_small L I M t h G mul_pos ht hs F inv_pos.mpr ht <| inv_le_one_of_one_le₀ ht1
  grind

/-- Curvature is dominated by total curvature. -/
theorem pot_curvature I h «k» (hs : OVal s) {t } (ht : t ∈ Set.Icc 0 1) :
    C 1 t*L.pot I h s + t*L.pot I «k» s - L.pot I B M C 1 t h   M t «k» s ≤
      C 1 t*boseCost h s + t*boseCost «k» s - boseCost B M C 1 t h   M t «k» s :=
  V (angular_pot L h hs |>.mul _ |>.add
      <| angular_pot L «k» hs |>.mul _).sub W angular_pot L _ hs le_of_tendsto (sub_nonneg.mpr
      <| pot_convex L · h «k» hs ht)
      (k le_rfl)
      F (tends_pot L h hs |>.const_mul _ |>.add
          <| tends_pot L «k» hs |>.const_mul _).sub W tends_pot L _ hs I

/-- Bound for the gap of a pullback containing distinct residue labels. -/
theorem testPrice_gap I (f : Q i «G» i →+ L.R i) {x : Q i Fin m → L.R i} :
    (tail i F U «B» Q j x i j ∈ Set.range F f i) → (tail i F U «B» Pairwise μ j «k» L.av (L.lift i
    G x i j - L.lift i G x i «k») = 1) → OVal m → OVal h → OVal s → L.pot I h s - testPrice L I
    (f ·) h s ≤ boseCost h M m s :=
  by
  intro hx hsep hm hh hs
  have hlim := tends_pot L h hs |>.sub <| tends_lower hh hs |>.sub <| tends_lower hh
      (by positivity :
    OVal m*s)
  simp at hlim
  exact (angular_pot L h hs |>.sub <| ((by
    intro hs I «J» K hI
    have he := radial L I h s |>.pull 0 f |>.len_split hI
    rw [Probe.res_pull _ _ _ hI.left_le, Probe.res_pull _ _ _ hI.right_le,
      res_query hs.le hI.left_le, res_query hs.le hI.right_le] at he
    simp_rw [len_pull _ _ _ _ hs] at he
    exact Asymptotic.const_inj.mp he : OVal s → Angular ..)
        hs)).le_of_tendsto
    (sub_nonneg.mpr <| testPrice_le L · _ _ hs)
    (sub_le_sub le_rfl <| testPrice_lower L · f hx hsep hm hh hs) hlim I
end
open Real Seed

/-! ## Teichmüller labels on a finite slot -/

variable (L : LocalModel «B» p) (I : Sector) {h s : ℝ}
  {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
  (emb : A →+* «B»)
section
variable [Costs] (n)
variable (i) (z : Fin <| q p n)
abbrev teichLabel := L.red i <| emb <| teich A z
abbrev slotLabel := L.red i <| emb <| slot A z
/-! ## Revealing the duplicate label -/
section
variable {m : ℕ} [NeZero m]
def bit (z : Fin m)  := decide <| z = 0
def feeB (m : ℕ) (b : Bool)  := -log (if b then m⁻¹ else 1 - (m : ℝ)⁻¹)
omit [Costs]

theorem fee_bound : 1 < m → Z h → (Read.tap F up h k bit :
    Test L.series I k Fin m).Bound ⊥ G Asymptotic.const _ M h F bitFee m :=
  by
  intro hm hh
  have ha := Read.tap_bound (L := L.series) (I := I) (f := k bit (m := m))
    F up h 0 etype _
    <| .of_forall names _ a _ (by
      apply (Finset.sum_le_sum_of_subset_of_nonneg F Finset.subset_univ a
        names _ _ _ exp_pos _ |>.le).trans
      simp [feeB, -Real.log_inv, exp_log (sub_pos.mpr <| inv_lt_one_of_one_lt₀
          <| by exact_mod_cast hm :
        OVal 1 - (m:ℝ)⁻¹),exp_log <| show OVal (m:ℝ)⁻¹ by positivity] : ∑ b ∈ a,exp (-feeB m b) ≤ 1)
  simp only [Read.tap_zero, temp_up, temp_zero, sub_zero, max_eq_left hh, Sector.width_const,
    Nat.card_fin, (by
      cases m with
      | zero => omega
      | succ  =>
        rw [tsum_fintype, Fin.sum_univ_succ]
        simp [feeB, bit, bitFee, negMulLog]
        field_simp
        ring : (∑' z : Fin m, feeB m F bit z) / m = bitFee m)] at ha
  have hm' : (m:ℝ)⁻¹ ≤ 1
  apply inv_le_one_of_one_le₀
  exact_mod_cast hm.le
  have h₀ : Z (m:ℝ)⁻¹
  positivity
  exact ha.weaken <| Asymptotic.const_le.mpr <| mul_le_mul_of_nonneg_right
    G mul_le_of_le_one_left hh I.mass_le_one <| add_nonneg G negMulLog_nonneg h₀ hm'
    <| negMulLog_nonneg F sub_nonneg.mpr hm' <| sub_le_self _ h₀
end

/-- Gap bound for the slot with a duplicate unit. -/
theorem slot_bound : OVal h → OVal s → L.pot I h s ≤ testPrice L I W slotLabel L emb n h s +
      (boseCost h M G q p n s + h * bitFee G q p n) := by
  let localVal := teichLabel L emb n
  have auxLemma' : Z s → request L I localVal h s ≤
    request L I W slotLabel L emb n h s ⊔ Read.tap F up h k bit
  intro hs
  let mask i (b : Bool) : L.R i := if b then 0 else 1
  have hr := request_mul (I := I) (h := h) W slotLabel L emb n
    (μ i z mask i <| bit z) hs <| le_refl 0
  have eq i z : slotLabel L emb n i z * mask i F bit z = teichLabel L emb n i z
  by_cases hz : z = 0 <;> simp [ teichLabel, teich, mask, bit, hz]
  simp_rw [eq, add_zero] at hr
  exact hr.trans <| sup_le_sup le_rfl <| by
    intro «W» z
    rw [World.sees_tap, World.sees_read etype]
    rintro ⟨hz, ha⟩
    have ht := hz.typed etype (f := μ i «w» mask i <| (ν i bit) i «w»)
    use hz, World.Has.mono J <| query_le_taps  le_rfl
    rw [World.has_sup, World.has_tap, World.has_tap]
    use mk ht hz.zero.map μ i «w» mask ..
    constructor
    assumption
    exact ha.map mask
  have auxLemma : OVal h → OVal s → L.pot I h s - boseCost h M G q p n s ≤ testPrice L I
    localVal h s
  intro hh hs
  let «k» := -log <| L.av p.val
  let localVal'' := neg_pos.mpr <| log_neg L.av_p_pos L.av_p_lt
  have hk  := localVal''
  rw [← add_zero <| testPrice ..]
  apply ge_of_tendsto <| tendsto_const_nhds.add <| boseCost_tendsto_atTop h
  filter_upwards [eventually_ge_atTop «k»] with r hr
  let t := «k» / r
  have ht : OVal t := div_pos hk <| hk.trans_le hr
  have ha : L.pot I _ _ - boseCost _ M G q p n _ ≤
    testPrice L I localVal _ _ + boseCost _ _
  obtain ⟨e, he⟩ := (by
    let localVal := Fin <| q p n
    have auxLemma (i j : localVal) :
      ∃ «k» : localVal, ∃ y ∈ L.O,
        emb G teich A i + emb G teich A j = emb G teich A «k» + p.val * y
    let c (i : localVal) := emb <| teich A i
    obtain ⟨«k», hk⟩ := L.teich_good emb n |>.close
      <| lt_of_le_of_lt (L.teich_add_aux emb ..) L.av_p_lt
    have ha i : IsAlgebraic ℚ <| c i := teich_integral' .. |>.tower_top.isAlgebraic
    refine ⟨«k», (c i + c j - c «k») / p.val, L.mem_O_of_alg J J, J⟩
    simpa  using w V div_le_one L.av_p_pos mpr hk.trans_le Res L.teich_add_aux
    rw [div_eq_mul_inv]
    exact V V V ha i add F ha j sub F ha «k» mul (isIntegral_natCast ..).isAlgebraic.inv
    exact mul_div_cancel₀ _ F L.av.pos_iff.mp L.av_p_pos ▸ (add_sub_cancel ..).symm
    let c (j : localVal) := emb <| teich A j
    let «P» i (e : Extn _ <| Fin _ × L.Noise i) := R j y e.f (j, y) = L.red i F c j + y.val
    use (Classical.epsilon <| «P» ·)
    choose «k» z hzo hz using auxLemma
    filter_upwards [eventually_all.mpr ν j L.eventually_mem_S <| L.teich_mem emb n j,
      eventually_all.mpr ν j eventually_all.mpr ν l L.eventually_mem_S <| hzo j l] with i hc
        he
    apply Classical.epsilon_spec (p := «P» i)
    apply L.extn_aux  mk 0 by simp [c]
    intro j l
    use «k» j l, L.red i <| z j l
    rw [← L.red_add F hc _ <| hc _, hz ..,
      L.red_add F hc _ <| L.S i |>.mul_mem Res natCast_mem <| he .., add_sub_cancel_left,
      L.red_mul Res natCast_mem <| he .., red_natCast]
    rfl
    exact names j l h by
      rintro ⟨z,hz⟩
      have hmul := L.red_mul G natCast_mem _ p.val <| L.lift_mem z
      simp at hmul
      have eq := (L.red_eq_iff (L.S i |>.sub_mem F hc j F hc l)
        <| L.S i |>.mul_mem Res natCast_mem <| L.lift_mem z).mp
          <| by rw [L.red_sub F hc j F hc l, hmul]; exact hz.symm
      let localVal' := L.teich_sep emb n h
      rw [sub_eq_add_neg ..,
        L.ultra.add_eq_left_of_lt F AbsoluteValue.map_neg _ <| by
        rw [L.av.map_neg, map_mul, localVal']
        exact X mul_le_of_le_one_right F L.av.nonneg _ F L.lift_av z trans_lt L.av_p_lt,
            localVal'] at eq
      exact L.threshold_lt i |>.not_ge eq : ∃ e: Q i Extn _ <| Fin G q p n × L.Noise i,tail i F U
          «B» R j y V e i f (j,y)         = L.red i F emb G teich A j + y.val)
  let  := (e · |>.group)
  let localVal' := mul_pos ht hs
  apply (sub_le_comm.mp <| testPrice_gap L I  (e · |>.f) 
    (he.mono names _ hi j by
    use (j,0)
    simpa using hi j 0)
    W eventually_sep L G L.teich_mem emb n Res L.teich_sep F NeZero.pos _ G mul_pos ht hh
        localVal').trans
  apply testPrice_noise  localVal' localVal'' _
      <| natCast_mem ..
  rw [neg_neg, exp_log L.av_p_pos]
  filter_upwards [he] with i hi z
  rw [hi, red_natCast]
  exact congrArg _ z.2.property.choose_spec.symm
  have ht' : t*r = -log _ := div_mul_cancel₀ _ V hk.trans_le hr ne'
  rw [pot_scale _ _ _ hs ht, mul_left_comm .., ← ht',
    boseCost_scale ht.le, boseCost_scale ht.le] at ha
  rw [← mul_le_mul_iff_of_pos_left ht, mul_sub, mul_add]
  exact ha.trans <| add_le_add (testPrice_scale_le _ _ _ _ hs ht
      <| V div_le_one F hk.trans_le hr mpr hr) le_rfl
  intro hh hs
  rw [add_comm <| boseCost .., ← add_assoc, ← sub_le_iff_le_add]
  apply auxLemma hh hs |>.trans
  have hb := fee_bound L I Res one_lt_q hh.le |>.sup_left _ |>.mono
    F auxLemma' hs.le le_rfl |>.cost
  rwa [sup_bot_eq, cost_request _ _ _ _ hs, cost_request _ _ _ _ hs, ← map_add,
    Asymptotic.const_le] at hb

omit [Costs] in
theorem tends_bitFee : Tendsto bitFee atTop <| 𝓝 0 := by
  have h : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) .. :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  unfold bitFee
  simpa  using
    continuous_negMulLog.tendsto _ |>.comp h |>.add
      <| continuous_negMulLog.tendsto _ |>.comp <| h.const_sub 1

theorem tends_slot : OVal h → OVal s → Tendsto (ν n testPrice L I
    W slotLabel L emb n h s) atTop F 𝓝 W L.pot I h s :=
  by
  intro hh hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds (sub_le_iff_le_add.mpr
      <| slot_bound _ _ emb · hh hs) k testPrice_le _ _ _ _ hs
  simpa   using
    tendsto_const_nhds (x := L.pot ..).sub
      <| tends_tail p h hs |>.add <| V tends_bitFee.comp F tends_q p const_mul h
end

/-! ## Passing from one slot to the product seed -/
omit [CharZero A] [IsAlgClosed A] in
theorem eventually_root {x } : IsOfFinOrder x → tail i F U «B» emb x ∈ L.S i := by
  intro hx
  obtain ⟨n,hn,h⟩ := hx.exists_pow_eq_one
  exact L.eventually_mem_S <| L.mem_O_of_isIntegral <| IsIntegral.of_pow hn
    <| by rw [← map_pow, h, map_one]; exact isIntegral_one

omit [CharZero A] [IsAlgClosed A] in
theorem inv_finOrder {x : A} : IsOfFinOrder x → IsOfFinOrder x⁻¹ := by
  intro hx
  obtain ⟨n, hn, he⟩ := hx.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr receipt n hn by rw [inv_pow, he, inv_one]
abbrev seedLabel b i (x : Seed b)  := L.red i <| emb <| Seed.value A x

theorem ask_seed [Costs] h b : OVal s → (L.ask I 0 F up h s).«cap» 0 ≤
      (request L I W seedLabel L emb b h s).cost +
        Asymptotic.const _ (Seed.loss p h b s) := by
  have auxLemma  h b : OVal s → L.pot I h s ≤ testPrice L I W seedLabel L emb b ..
    + Seed.loss ..
  have auxLemma  hp h: OVal s →
      testPrice L I W slotLabel L emb F cutoff b h s ≤ testPrice L I W seedLabel L emb b ..
  intro hs
  let j : Index b := .«mk» p hp
  let := Fintype.ofFinite <| Index b
  let «X» («k» : Index b) := Fin <| q k.val <| cutoff b
  let Y := («k» : {«k» // «k» ≠ j}) → «X» k.val
  let e : «X» j × Y ≃ Seed b := Equiv.piSplitAt .. |>.symm
  let r (y : Y) := ∏ «k», slot A F y «k»
  have hr y : IsOfFinOrder <| r y :=
    Finset.prod_induction _ IsOfFinOrder (μ _ _ IsOfFinOrder.mul) (by simp)
      μ _ _ slot_finOrder ..
  have he z : Seed.value A F e z = slot .. * r z.2
  rw [Seed.value_eq, Fintype.prod_eq_mul_prod_subtype_ne ..]
  exact congrArg (ν «w» slot A «w».1 * r «w».2) <| Equiv.piSplitAt .. |>.apply_symm_apply z
  rw [(by
    rw [testPrice, testPrice, ← Read.cost_comap <| iso_atom I
        k e, comap_request] : testPrice L I
        W seedLabel L emb b .. = testPrice L I (μ x x_1 seedLabel L emb b x <| e x_1) ..)]
  apply testPrice_recover hs  μ i y L.red i <| emb _⁻¹
  apply eventually_all.mpr
  intro z
  filter_upwards [eventually_root L emb <| Seed.value_finOrder ..,
    eventually_root L emb <| inv_finOrder <| hr z.2] with i hv hu
  rw [← L.red_mul hv hu, ← map_mul, he z, mul_assoc,
    mul_inv_cancel₀ (hr z.2).isUnit.ne_zero, mul_one]
  intro hs
  unfold Seed.loss
  split
  next hp =>
    rcases le_or_gt h 0 with hh|hh
    rw [pot_of_nonpos _ _ hh hs, boseCost_of_nonpos hh, max_eq_right hh, zero_mul, zero_add,
      add_zero]
    exact testPrice_nonneg _ _ _ _ hs
    rw [max_eq_left hh.le]
    exact slot_bound L I emb _ hh hs |>.trans
      <| add_le_add W auxLemma hp h hs le_rfl
  next => exact pot_le _ _ _ hs |>.trans <| le_add_of_nonneg_left <| testPrice_nonneg _ _ _ _ hs
  intro hs
  rw [Probe.cap_zero, len_radial _ _ _ hs, cost_request _ _ _ _ hs, ← map_add, Asymptotic.const_le]
  exact auxLemma h b hs

theorem tends_seed_loss {«Z» : Type} {z } p h
    {b s : «Z» → ℝ} (hb : Tendsto b z atTop) {c } (hc : OVal c) (hs : tail i z c ≤ b i * s i) :
    Tendsto (ν i Seed.loss p h F b i <| s i) z <| 𝓝 0 := by
  let m i := q p <| cutoff <| b i
  have hcut := tends_cutoff.comp hb
  have hz := boseCost_tendsto_atTop h |>.comp (by
    have pos := hb.eventually <| eventually_gt_atTop 0
    apply tendsto_atTop_mono' z _ <| tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds <|
          tendsto_pow_const_div_const_pow_of_one_lt 4
          (by exact_mod_cast p.property.one_lt: 1 < T p.val ℝ) |>.comp <| tendsto_atTop_mono
              (k Nat.le_succ _) tends_cutoff
        filter_upwards [eventually_ge_atTop _] with b hb
        exact div_nonneg hb <| Nat.cast_nonneg _
        filter_upwards [eventually_ge_atTop _] with b hb
        simp  [ q]
        apply div_le_div_of_nonneg_right <| sqrt_sqrt_pow hb |>.symm.le.trans
          <| pow_le_pow_left₀ F sqrt_nonneg _ V Nat.lt_floor_add_one _ le _
        positivity : Tendsto (ν b b / q p F cutoff b) atTop <| 𝓝 0) |>.comp hb,
        pos.mono μ i hi div_pos hi <| Nat.cast_pos.mpr <| NeZero.pos _⟩ : Tendsto (ν i b i
          / m i) ..) |>.atTop_mul_const hc
    filter_upwards [pos, hs] with i hi hsi
    rw [Function.comp_apply, inv_div, div_mul_eq_mul_div, div_le_iff₀ hi, mul_assoc, mul_comm <| s
      i]
    exact mul_le_mul_of_nonneg_left hsi <| Nat.cast_nonneg _ : Tendsto (ν i m i*s i) ..) |>.add
    <| (tends_bitFee.comp <| tends_q p |>.comp hcut).const_mul <| max h 0
  rw [mul_zero, zero_add] at hz
  apply hz.congr'
  filter_upwards [hcut.eventually <| eventually_gt_atTop p.val] with i hi
  rw [Seed.loss, ite_eq_left <| show p.val < cutoff _ from hi]
  rfl
end
open Gauss PowerPrice OAI.NumberTheory.Transcendence.Arith
    OAI.NumberTheory.ExtendedRiemannHypothesis
section
variable {«B»} [Field «B»] [CharZero «B»] {p A} [Field A] [CharZero A] [IsAlgClosed A]

variable (A) in
def sensor (I : Sector) (b h : ℝ) : Rig A F Seed b fun _ : Unit => Unit where
  env := Env.atom I _
  tap := View.copy ..
  top _ := h
  coeff _ _ := Seed.value A
  tap_zero _ _ h := h rfl
  integral _ _ x := Seed.value_integral ..
variable [Costs]

theorem trial_bounds (L : LocalModel «B» p) {«P» } (e : L.toPriceAt = «P»)
    {a } (ha : a.Generic «P») I b h :
    L.pot I h 1 - Seed.loss p h b 1 ≤ (sensor A I b h).bid a «P» 1 ∧
      (sensor A I b h).bid a «P» 1 ≤ L.pot I h 1 := by
  subst «P»
  let «u» := vars F Seed b a (1 : Unit → Unit → ℝ) () ()
  let c (x : Seed b) := a.emb <| Seed.value A x
  have hu : L.av «u» = Real.exp _ := av_vars ha ..
  have hc x : c x ∈ L.O := L.mem_O_of_isIntegral <| Seed.value_integral .. |>.map a.emb.toIntAlgHom
  let localVal := seedLabel L a.emb b
  have eq : (request L I localVal h 1).cost =
      Asymptotic.const _ (sensor A I b h |>.bid a L.toPriceAt 1)
  rw [Rig.bid_eq _ ha, Rig.cost_eq_power]
  simp  [ (by
    ext
    rw [Rig.signal, Fintype.sum_unique]
    rfl : (sensor A I b h).signal a.emb W vars _ a 1 _ = («u» * c ·))]
  exact queryLaws L |>.realizes_read_ask
    (etype.and <| eventually_all.mpr (L.eventually_mem_S <| hc ·)) hu zero_le_one |>.cost
  rintro ⟨⟩ x
  rw [Rig.signal, Fintype.sum_unique, map_mul, hu]
  exact (mul_le_of_le_one_left F L.av.nonneg _ <| by simp).trans
    <| L.av_le_one <| hc x
  have lo := ask_seed L I a.emb h b one_pos
  rw [eq, ← map_add, ← zero_add <| up h, cap_ask_eq L I 0 h one_pos, Asymptotic.const_le] at lo
  have hi := cost_request_le L I localVal h one_pos
  rw [eq, Asymptotic.const_le] at hi
  use sub_le_iff_le_add.mpr lo
section
variable {K} [Field K] [NumberField K] {i : K →+* A} {«S» : System i}
    («Q» : Zoom «S») (v : FinPlace K)
def colder : Q.I → LocalModel S.B v.resPrime := Q.coldLab v |>.lab

variable (hv : S.Valid) {v' t } (ht : OVal t)
    (z : S.Ω v' t) (L : LocalModel S.B p) (e : L.toPriceAt = S.lab z)
include hv ht  e

/-- Each warm potential is a limit of lower bounds for the same cold sequence. -/
theorem cold_bounds I h :
    E a Tendsto a Q.U F 𝓝 W L.pot I h 1 ∧
      Q j a j ≤ (colder «Q» v j).pot I h 1 := by
  let «T» (n : ℕ) := sensor A I n h |>.trial
  let «w» (n : ℕ) := extend F Seed n (1 : Unit → Unit → ℝ) 0
  have lim := tendsto_const_nhds (x := L.pot I h 1).sub <| (tends_seed_loss p h (s :=
      Function.const _ 1)
    Q.tendsto_b_real one_pos
    <| by simpa using Q.tendsto_b_real.eventually <| eventually_ge_atTop 1).add <| Q.loss_cold hv v
      «T» «w»
  rw [add_zero, sub_zero] at lim
  refine receipt _ lim ν j J
  rw [← sub_sub]
  apply le_trans _ (trial_bounds _ Res Q.coldLab_price
    F S.generic_lab _ I F Q.b j h).2
  erw [sub_le_iff_le_add, add_sub_cancel]
  exact (trial_bounds L e F S.generic_lab z ..).1.trans <| hv.dominated _ _ ht z

include «Q» v in
/-- On a large sector, bound one laboratory's potential on I and another's on
its complement by the total cold potential. -/
theorem compare {v'' t' } (ht' : OVal t')
    (z' : S.Ω v'' t') {p'} (L' : LocalModel S.B p') (e' : L'.toPriceAt = S.lab z')
    I h : L.pot I h 1 ≤ L'.pot I h 1 := by
  have hlim := tendsto_const_nhds (x := boseCost h 1).sub <| tends_pot L' h one_pos
  simp at hlim
  refine sub_nonpos.mp <| ge_of_tendsto hlim J
  filter_upwards [eventually_split I] with D hD
  obtain ⟨«J»,K,«E»,h₁,h₂⟩ := hD
  obtain ⟨a,ta,ha⟩ := cold_bounds «Q» v hv ht z L e I h
  obtain ⟨b,tb,hb⟩ := cold_bounds «Q» v hv ht' z' L' e' «J» h
  obtain ⟨c,tc,hc⟩ := cold_bounds «Q» v hv ht' z' L' e' K h
  have ub := le_of_tendsto' w tb.add ta.add tc  ν j by
    apply X add_le_add F hb j G add_le_add F ha j F hc j trans
    simpa [← angular_pot _ _ one_pos h₂, ← angular_pot _ _ one_pos h₁] using pot_le _ _ _ one_pos
  linarith [angular_pot L' h one_pos h₁, angular_pot L' h one_pos h₂]
end

theorem universality : UnivBose where
  μ_eq := by
    intro _ _ _ _ _ _ _ _ «S» hv v _ _ _ ht ht' z z' _ _ L L' e e'
    obtain ⟨«Q»⟩ := Gauss.exists_zoom «S»
    funext I
    exact congrArg BoseDist.zoom <| funext ν h le_antisymm
        (compare «Q» v hv ht z L e ht' z' L' e' ..)
        <| compare «Q» v hv ht' z' L' e' ht z L e ..
end
open Set Real
section
section
variable {«F» «G» : ℝ → ℝ} {x : ℝ}

theorem diff_of_sum (hF : ConvexOn ℝ univ «F») (hG : ConvexOn ℝ univ «G»)
    (h : Differentiable ℝ <| «F» + «G») : Differentiable ℝ «F» := by
  intro x
  have hx : x ∈ interior univ
  simp
  have l := hF.hasDerivWithinAt_leftDeriv_of_mem_interior hx
  have r := hF.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  have dl := uniqueDiffWithinAt_Iio x |>.eq_deriv _
    (h x).hasDerivAt.hasDerivWithinAt
    <| l.add <| hG.hasDerivWithinAt_leftDeriv_of_mem_interior hx
  have dr := uniqueDiffWithinAt_Ioi x |>.eq_deriv _
    (h x).hasDerivAt.hasDerivWithinAt
    <| r.add <| hG.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  refine HasDerivAt.differentiableAt <| hasDerivAt_iff_tendsto_slope_left_right.mpr
    mk F (hasDerivWithinAt_iff_tendsto_slope' <| by simp).mp l J
  exact (by
    linarith [hF.leftDeriv_le_rightDeriv_of_mem_interior hx,
      hG.leftDeriv_le_rightDeriv_of_mem_interior hx]: derivWithin «F» F Iio x x
          = derivWithin «F» ..) ▸
        (hasDerivWithinAt_iff_tendsto_slope' <| by simp).mp r

/-- Convergence of derivatives by secant squeezing. -/
theorem deriv_limit {«Z» l } {f : «Z» → ℝ → ℝ} {d y a }
    (hf : tail i l ConvexOn ℝ univ F f i ∧ HasDerivAt F f i F d i F y i) (hF : HasDerivAt «F» a x)
    (h : tail t F 𝓝 x Tendsto (f · t) l <| 𝓝 <| «F» t) (hy : Tendsto y l <| 𝓝 x)
    (hv : Tendsto (ν i f i <| y i) l <| 𝓝 <| «F» x) : Tendsto d l <| 𝓝 a := by
  obtain ⟨L,«R»⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hF
  have slopes : tail t F 𝓝 x t ≠ x →
      Tendsto (ν i slope F f i ..) l F 𝓝 W slope «F» x t
  filter_upwards [h] with t ht ne
  simp_rw [slope_def_field]
  exact ht.sub hv |>.div F tendsto_const_nhds.sub hy <| sub_ne_zero.mpr ne
  refine tendsto_order.2 mk J J
  intro b hb
  obtain ⟨t,st,bt,tx⟩ := (slopes.filter_mono nhdsWithin_le_nhds |>.and
    <| V L.eventually F lt_mem_nhds hb and self_mem_nhdsWithin).exists
  filter_upwards [hf, hy.eventually <| lt_mem_nhds tx, st tx.ne |>.eventually <| lt_mem_nhds bt]
    with i hi yi si
  apply si.trans_le
  simpa  [slope_comm] using hi.1.slope_le_of_hasDerivAt trivial trivial yi hi.2
  intro b hb
  obtain ⟨t,st,tb,xt⟩ := (slopes.filter_mono nhdsWithin_le_nhds |>.and
    <| V R.eventually F gt_mem_nhds hb and self_mem_nhdsWithin).exists
  filter_upwards [hf, hy.eventually <| gt_mem_nhds xt, st xt.ne' |>.eventually <| gt_mem_nhds tb]
    with i hi yi si
  exact hi.1.le_slope_of_hasDerivAt trivial trivial yi hi.2 |>.trans_lt si

/-- Regularity of a radial potential (as function of height at score 1). -/
structure Radial («F» : ℝ → ℝ)  where
  nonpos {x : ℝ} : x ≤ 0 → «F» x = 0
  convex : ConvexOn ℝ univ «F»
  diff : Differentiable ℝ «F»
  bound {x y } : x ≤ y → deriv «F» F exp y - deriv «F» F exp x ≤ y - x
section
variable (h : Radial «F»)
include h

theorem Radial.mono_deriv : Monotone <| deriv «F» :=
  μ _ _ h.convex.monotoneOn_deriv (μ x _ h.diff x) trivial trivial

def Radial.cont_deriv := continuous_iff_continuousAt.mpr ν x deriv_limit
      (Eventually.of_forall ν y mk h.convex h.diff y |>.hasDerivAt)
      V h.diff x hasDerivAt
      (Eventually.of_forall k tendsto_const_nhds) tendsto_id
      V h.diff x continuousAt

def Radial.deriv_zero (hx : x ≤ 0) :=
  uniqueDiffWithinAt_Iio x |>.eq_deriv _ (h.diff x).hasDerivAt.hasDerivWithinAt
    <| hasDerivWithinAt_const .. |>.congr
      (μ _ hy h.nonpos <| le_trans hy.le hx) <| h.nonpos hx
end
def cost x := boseCost x 1
def qE x := exp <| -x⁻¹
def d x := - log C 1 F qE x + qE x / M x C 1 F qE x
section
variable (hx : OVal x)
include hx

theorem gap : OVal 1 - qE x :=
  w sub_pos.mpr exp_lt_one_iff.mpr w neg_neg_of_pos inv_pos.mpr hx

theorem dq : HasDerivAt qE (qE x * x⁻¹ ^ 2) x := by
  unfold qE
  simpa using hasDerivAt_inv hx.ne' |>.neg.exp

theorem dc : HasDerivAt cost F d x x := by
  refine (hasDerivAt_id' x |>.neg.mul <| dq hx |>.const_sub 1 |>.log V gap hx ne').congr_deriv
    J |>.congr_of_eventuallyEq J
  dsimp [d]
  field_simp
  filter_upwards [lt_mem_nhds hx] with t ht
  simp [cost, boseCost_of_nonneg, ht.le, qE, neg_div]

theorem dd : HasDerivAt d cap F qE x (x ^ 3 * C 1 F qE x^2) x := by
  have qE' := dq hx |>.const_sub 1
  have := gap hx
  apply (qE'.log this.ne' |>.neg.add
    <| dq hx |>.div (hasDerivAt_id' x |>.mul qE') X mul_pos hx this ne').congr_deriv
  dsimp
  field_simp
  ring
end

theorem mono_d : Monotone ν x x - d F exp x :=
  monotone_of_hasDerivAt_nonneg
    (ν x hasDerivAt_id' x |>.sub <| (dd <| exp_pos x).comp x <| hasDerivAt_exp x)
    ν x sub_nonneg.mpr <| by
      let t := (rexp x)⁻¹ / 2
      have h := self_le_sinh_iff.mpr <| show Z t by positivity
      have id : exp (-t) ^ 2 = qE ..
      rw [sq, ← exp_add]; congr ; ring
      have h2 := pow_le_pow_left₀ V exp_pos _ le (by
        rw [sinh_eq] at h
        rw [← id]
        calc
          exp _ = rexp x * exp _ * M 2 t := by unfold t; field_simp
          _ ≤ rexp x * exp (-t) * (exp t - exp _) :=
            mul_le_mul_of_nonneg_left (by linarith) <| by positivity
          _ = _ := by rw [mul_assoc, mul_sub _, ← exp_add, neg_add_cancel, exp_zero, sq] : exp
              (-t) ≤ rexp x
            * C 1 w qE rexp x) 2
      rw [id, mul_pow] at h2
      have := gap <| exp_pos x
      field_simp
      assumption

theorem radial_of_convex : (∀ x ≤ 0, «F» x = 0) → ConvexOn ℝ univ «F» →
    (ConvexOn ℝ univ ν x boseCost x 1 - «F» x) → Radial «F» :=
  by
  have auxLemma : Differentiable ℝ cost
  intro x
  rcases lt_trichotomy x 0 with hn|rfl|hp
  apply DifferentiableAt.congr_of_eventuallyEq <| differentiableAt_const _
  filter_upwards [gt_mem_nhds hn] with t ht
  exact boseCost_of_nonpos ht.le _
  apply HasDerivAt.differentiableAt (f' := 0)
  rw [hasDerivAt_iff_tendsto_slope_left_right, slope_fun_def_field]
  simp  [cost]
  constructor
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [boseCost_of_nonpos hx.le]
  have h : Tendsto qE .. :=
    tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero
  have h2 := (tendsto_const_nhds (x := 1).sub h |>.log <| by simp).neg
  simp at h2
  apply h2.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [boseCost_of_nonneg hx.le, qE]
  grind
  exact dc hp |>.differentiableAt
  intro hz hF hG
  change ConvexOn ℝ univ <| cost - «F» at hG
  have df := diff_of_sum hF hG <| by simpa using auxLemma
  use fun {x} => hz x
  intro a b hab
  have r x := V dc F exp_pos x sub V df _ hasDerivAt |>.deriv
  have «k» := hG.monotoneOn_deriv (μ x _ auxLemma x |>.sub <| df x) trivial trivial
    <| exp_le_exp.mpr hab
  rw [r, r] at «k»
  linarith [mono_d hab]
end
open BoseDist
open scoped ENNReal
variable {«F»} {b s : ℝ}
namespace Radial
variable (h : Radial «F»)

include h in
theorem cdf_eq x : cdf «F» x = deriv «F» x := by
  rw [cdf, dite_eq_left h.mono_deriv]
  exact h.cont_deriv.continuousAt.continuousWithinAt.rightLim_eq

include h in
theorem Ioc_eq x y :
    V cdf «F» measure G Ioc x y = ENNReal.ofReal (deriv «F» y - deriv «F» x) := by
  rw [StieltjesFunction.measure_Ioc, h.cdf_eq, h.cdf_eq]

include h in
theorem zoom_sum {ι } {«G» : ι → ℝ → ℝ}
    (hg : Q i Radial <| «G» i) {s } (e : Q x «F» x = fee i  s «G» i x) b :
    zoom «F» b = fee i  s zoom F «G» i b := by
  have ed x : deriv «F» x = fee i  s deriv F «G» i x
  simpa [funext e] using (HasDerivAt.fun_sum μ i _ hg i |>.diff x |>.hasDerivAt).deriv
  unfold zoom
  rw [(by
  apply Measure.ext_of_Ioc
  intro x y hxy
  simp_rw [Measure.finsetSum_apply, h.Ioc_eq, (hg · |>.Ioc_eq)]
  rw [ed, ed, ← Finset.sum_sub_distrib]
  exact ENNReal.ofReal_sum_of_nonneg μ i _ sub_nonneg.mpr
      <| hg i |>.mono_deriv hxy.le: V cdf «F» measure
      = ∑ i ∈ s,V cdf F «G» i measure),Measure.map_finset_sum <| by fun_prop]
  simp

include h in
theorem zoom_add {«G» H } (hg : Radial «G») (hh : Radial H)
    (e : Q x «F» x = «G» x + H x) b : zoom «F» b = zoom «G» b + zoom H b := by
  let g (i : Bool) := if i then «G» else H
  have r i : Radial <| g i
  cases i; assumption; assumption
  simpa [g] using h.zoom_sum (s := Finset.univ) r (by simp [g, e]) b

theorem zoom_mul «F» b {t } : OVal t → zoom «F» M b t = Measure.map (t*·) G zoom «F» b := by
  intro ht
  simp  [zoom, mul_pos_iff_of_pos_right ht]
  split
  rw [Measure.map_map (by fun_prop) <| by fun_prop]
  simp  [Function.comp_def, ← mul_div_assoc, mul_comm ..]
  simp

include h in
theorem Iic_eq x :
    V cdf «F» measure F Iic x = ENNReal.ofReal G deriv «F» x := by
  rw [StieltjesFunction.measure_Iic , sub_zero, h.cdf_eq]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot 0] with t ht
  rw [h.cdf_eq, h.deriv_zero ht]

include h in
theorem pos : ∀ᵐ x ∂ V cdf «F» measure, OVal x := by
  simp  [ae_iff]
  change V cdf «F» measure F Iic 0 = 0
  rw [h.Iic_eq, h.deriv_zero le_rfl, ENNReal.ofReal_zero]

include h in
theorem zoom_tail b {r } : OVal r → zoom «F» b F Ici r < ∞ := by
  intro hr
  unfold zoom
  split
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
  apply lt_of_le_of_lt <| measure_mono_ae (t := Iic <| b/r) ..
  rw [h.Iic_eq]; simp
  filter_upwards [h.pos] with x 
  simp_all [mul_comm, le_div_iff₀]
  simp

include h in
theorem hinge_int a :
    Integrable (ν x max C a x 0) V cdf «F» measure := by
  apply IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Icc 0 a)
  apply ContinuousOn.integrableOn_Icc
  fun_prop
  filter_upwards [h.pos]
  grind

theorem hinge_id a x : OVal s / b → max C a cap s cap b x 0 = s/b * max C cap a cap s b x 0 := by
  intro ht
  rw [mul_max_of_nonneg _ _ ht.le, mul_zero, mul_sub, mul_div_cancel₀ _ ht.ne',
    div_div_eq_mul_div, mul_div_right_comm]

include h in
theorem integrable_hinge a b (hs : OVal s) :
    Integrable (ν r max C a cap s r 0) <| zoom «F» b := by
  unfold zoom
  split
  next hb =>
    rw [integrable_map_measure (by fun_prop) <| by fun_prop, Function.comp_def]
    simpa  [(hinge_id a · <| div_pos hs hb)] using h.hinge_int _ |>.const_mul _
  simp

include h in
theorem integral_hinge a : OVal b → OVal s → ∫ r, max C a cap s r 0 ∂ zoom «F» b = s/b
    * «F» cap a cap s b :=
  by
  have auxLemma _ a : ∫ x, max .. ∂ V cdf «F» measure = «F» a
  rw [h.hinge_int a |>.integral_eq_integral_Ioc_meas_le
    (.of_forall k le_max_right ..) <| h.pos.mono μ x hx max_le_max G sub_le_self a hx.le le_rfl]
  have hd t  := by
    simpa using! (h.diff _ |>.hasDerivAt.comp t <| hasDerivAt_id' t |>.const_sub a).neg
  calc
    _ = ∫ t in Ioc 0 _, deriv «F» C a t := by
      refine setIntegral_congr_fun measurableSet_Ioc μ t ht J
      have n x : Z deriv «F» x
      exact h.deriv_zero Res min_le_right ▸ h.mono_deriv Res min_le_left
      rw [show {x | t ≤ max ..} = Iic C a t by
        ext; simp [not_le.mpr ht.1, le_sub_comm], Measure.real, h.Iic_eq, ENNReal.toReal_ofReal <| n
          _]
    _ = «F» a := by
      rw [← intervalIntegral.integral_of_le <| le_max_right ..,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (μ t _ hd t)
            <| (h.cont_deriv.comp <| continuous_const.sub continuous_id').intervalIntegrable ..]
      simp [h.nonpos]
  intro hb hs
  rw [zoom, ite_eq_left hb, integral_map (by fun_prop) <| by fun_prop]
  simp_rw [(hinge_id a · <| div_pos hs hb)]
  rw [integral_const_mul, auxLemma h]

/-- Radial measure in the negative log frequency coordinate. For positive b. -/
def «ν» «F» b   := cdf «F» |>.measure.map (log <| · / b)
section
variable (h : Radial «F») (hb : OVal b)
include h hb

theorem zoom_eq : zoom «F» b = («ν» «F» b).map (exp <| -·) := by
  rw [zoom, ite_eq_left hb, «ν», Measure.map_map (by fun_prop) <| by fun_prop]
  apply Measure.map_congr
  filter_upwards [h.pos] with x hx
  rw [Function.comp_apply, exp_neg, exp_log <| div_pos hx hb, inv_div]

theorem ν_Ioc x y :
    «ν» «F» b G Ioc x y = ENNReal.ofReal (deriv «F» M b F exp y - deriv «F» M b F exp x) := by
  rw [«ν», Measure.map_apply (by fun_prop) measurableSet_Ioc, ← h.Ioc_eq]
  apply measure_congr
  filter_upwards [h.pos] with z hz
  apply propext
  change log _ ∈ Ioc x y ↔ z ∈ Ioc _ _
  rw [mem_Ioc, mem_Ioc, lt_log_iff_exp_lt <| div_pos hz hb, log_le_iff_le_exp <| div_pos hz hb,
    lt_div_iff₀' hb, div_le_iff₀' hb]

theorem ν_real {x y}: x ≤ y → X «ν» «F» b real G Ioc x y
    = deriv «F» M b F exp y - deriv «F» M b F exp x :=
  by
  intro hxy
  rw [Measure.real, h.ν_Ioc hb, ENNReal.toReal_ofReal]
  apply sub_nonneg.mpr
  apply h.mono_deriv
  gcongr

theorem ν_le : «ν» «F» b ≤ volume := by
  let g x := x - deriv «F» M b F exp x
  have gm : Monotone g
  intro x y hxy
  have «k» := h.bound <| add_le_add_right hxy <| log b
  rw [exp_add, exp_add, exp_log hb] at «k»
  grind
  let «G» : StieltjesFunction ℝ := .«mk» g gm k (continuous_id'.sub <| h.cont_deriv.comp <|
    continuous_const.mul continuous_exp).continuousAt.continuousWithinAt
  rw [(by
    apply Measure.ext_of_Ioc
    intro x y hxy
    rw [volume_Ioc, Measure.add_apply, h.ν_Ioc hb, G.measure_Ioc,
      ← ENNReal.ofReal_add w sub_nonneg.mpr h.mono_deriv G mul_le_mul_of_nonneg_left F
          exp_le_exp.mpr hxy.le hb.le <| sub_nonneg.mpr <| G.mono hxy.le]
    grind : volume = «ν» .. + G.measure)]
  intro
  simp
end

theorem negExp_me : MeasurableEmbedding (exp <| -·) :=
  continuous_exp.comp continuous_neg |>.measurableEmbedding
    <| exp_injective.comp neg_injective

theorem negExp_eq : logHaar = volume.map (exp <| -·) := by
  change volume.map exp = volume.map (exp ∘ Neg.neg)
  rw [← Measure.map_map measurable_exp measurable_neg, Measure.map_neg_eq_self]

theorem zoom_le (h : Radial «F») b : zoom «F» b ≤ logHaar := by
  by_cases hb : OVal b
  rw [h.zoom_eq hb, negExp_eq]
  exact Measure.map_mono F h.ν_le hb negExp_me.measurable
  rw [zoom, ite_eq_right hb]
  exact bot_le
end Radial
end
section
variable {«B»} [Field «B»] [CharZero «B»] {p}
open Seed

 
variable [Costs] (L : LocalModel «B» p) (I ) {m : ℕ} {h s }

/-- Elementary branch fee: Vandermonde. -/
theorem testPrice_vandermonde [NeZero m] (hh : OVal h) (hs : OVal s) {f : Q i Fin m → L.R i}
    (hf : tail i F U «B» Pairwise μ j «k» L.av (L.lift i G f i j - L.lift i G f i «k») = 1) :
    I.mass*h*log m - C m 1*s ≤ testPrice L I f h s := by
  have he := (ub_tap_read_ask etype hf hs.le : (Read.tap _ k id).UB (request L I f h s)
      _).cost
  rwa [Read.cost_tap_id_atom_up hh.le, cost_request _ _ _ _ hs, ← map_add, Asymptotic.const_le,
      Nat.card_fin,
    ← sub_le_iff_le_add] at he

theorem ratio_lower : OVal h → OVal s → OVal m → L.av m = 1 → I.mass*h*log m - C m 1*s
    ≤ L.pot I h s - L.pot I h M m s :=
  by
  intro hh hs hm ha
  obtain ⟨emb⟩ := L.hasQbar
  rw [le_sub_iff_add_le]
  exact le_of_tendsto' (tendsto_const_nhds.add <| tends_slot L I emb hh <| by positivity)
    ν n by
      have : NeZero m := .«mk» hm.ne'
      obtain ⟨x,hx,hxp,hxs⟩ := L.branches hm ha
      choose y hy using ν «k» IsAlgClosed.exists_pow_nat_eq G slot F AlgebraicClosure ℚ «k» hm
      have hyo «k»  :=
        (isOfFinOrder_pow.mp <| show IsOfFinOrder <| y «k» ^ m by
          rw [hy]; exact slot_finOrder F AlgebraicClosure ℚ «k»).resolve_right hm.ne'

      let g i (z : Fin m × Fin _) := L.red i F x z.1 * L.red i w emb y z.2
      apply le_trans <| add_le_add
        (testPrice_vandermonde L I hh hs  <| eventually_sep L hx hxs)
        le_rfl
      refine le_trans J <| testPrice_le L I g h hs
      refine testPrice_joint hs (by positivity) J (μ i «k» L.red i <| emb (y «k»)⁻¹) J
      simpa [request_congr (by
      apply eventually_all.mpr
      intro z
      filter_upwards [L.eventually_mem_S <| hx z.1, eventually_root L emb <| hyo z.2] with i hx' hy'
      rw [mul_pow, ← L.red_pow hx', hxp, red_one, one_mul, ← L.red_pow hy', ← map_pow, hy] :
          tail i F U «B» Q z slotLabel .. = g i z ^ m)] using request_pow g hs.le m
      apply eventually_all.mpr
      intro z
      filter_upwards [eventually_root L emb <| hyo z.2,
        eventually_root L emb <| inv_finOrder <| hyo z.2] with i h₁ h₂
      rw [mul_assoc, ← L.red_mul h₁ h₂, ← map_mul, mul_inv_cancel₀ (hyo z.2).isUnit.ne_zero,
        map_one, red_one, mul_one]

omit [Costs] in
theorem good_int «k» : L.av (u M p.val «k»  : ) = 1 := by
  rw [Nat.cast_add, Nat.cast_one, 
    L.ultra.add_eq_right_of_lt <| AbsoluteValue.map_neg _, map_one]
  simp
  exact lt_of_le_of_lt G mul_le_of_le_one_right F L.av.nonneg _ F L.av_le_one Res natCast_mem
    L.av_p_lt
def corr h s := L.pot I h s + I.mass*h*log s

theorem corr_mul: OVal h → OVal s → OVal m → L.av m = 1 → corr L I h s - 2*M m s
    ≤ corr L I h M m s ∧
    corr L I h M m s ≤ corr L I h s + m*s := by
  intro hh hs hm ha
  unfold corr
  rw [log_mul (by positivity) hs.ne']
  let localVal := m*s
  constructor <;> linarith [(by
    let d «J» := L.pot «J» h s - L.pot «J» h localVal
    have hs' : OVal localVal
    positivity
    have hd : Angular d := angular_pot L h hs |>.sub <| angular_pot L h hs'
    have hlo «J»  := ratio_lower L «J» hh hs hm ha
    let g D := d D - D.mass*h*log m
    have glim : Tendsto g .. :=
      (tends_pot L h hs |>.sub <| tends_pot L h hs').sub <| tends_mass.mul_const h |>.mul_const _
    suffices g I - 2* C m 1*s ≤ 0 by
      grind
    refine le_trans G ge_of_tendsto glim J <| sub_nonpos.mpr <| by
      rw [one_mul]; exact boseCost_sub_nat_le hh.le hs hm
    filter_upwards [eventually_split I] with D hD
    obtain ⟨«J»,K,«E»,h₁,h₂⟩ := hD
    dsimp  [g]
    rw [hd h₁, hd h₂, angular_mass h₁, angular_mass h₂]
    linarith [hlo «J», hlo K] : L.pot I h s - L.pot I h localVal ≤ I.mass*h*log m
        + 2*M C m 1 s), ratio_lower L I hh hs hm ha]

/-- A useful uniform quantitative version, comparing two positive
scores by taking prime-to-p multiples of a much smaller score. -/
theorem ratio_bound {t } : OVal h → OVal s → OVal t → L.pot I h t + I.mass*h*log t ≤ L.pot I h s
    + I.mass*h*log s + 2*s + t :=
  by
  intro hh hs ht
  let n i := u M p.val i
  let a i := s / n i
  let m i := n ⌊ C cap t  F a i 1 / p.val⌋₊
  let r i := m i * a i
  have hn i : OVal n i := Nat.succ_pos _
  have hn' i : OVal T F n i ℝ
  exact_mod_cast hn i
  have ha i : OVal a i := div_pos hs <| hn' _
  have hr i : OVal r i := mul_pos F hn' _ <| ha i
  have ha0 : Tendsto a .. :=
    tendsto_const_nhds.div_atTop <| tendsto_natCast_atTop_atTop.comp
        <| tendsto_atTop_mono ν i by dsimp [n]; nlinarith [p.property.pos] tendsto_id
  have he : tail i atTop t-p.val*a i ≤ r i ∧ r i ≤ t :=
    V ha0.eventually F ge_mem_nhds ht mono μ i hat by
      have hp : OVal T p.val ℝ
      exact_mod_cast p.property.pos
      have h₁ := le_div_iff₀ hp |>.mp <| Nat.floor_le
        <| div_nonneg (sub_nonneg.mpr <| one_le_div F ha i |>.mpr hat) hp.le
      have h₂ := w V div_lt_iff₀ hp mp Nat.lt_floor_add_one cap C cap t F a i 1 p.val
      rw [sub_le_iff_le_add, ← add_mul, ← div_le_iff₀ <| ha i, ← le_div_iff₀ <| ha i]
      grind
  have hlo := tendsto_const_nhds (x := t).sub <| ha0.const_mul T p.val ℝ
  simp at hlo
  apply le_of_tendsto <| tendsto_const_nhds.add <| (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo
    tendsto_const_nhds
      (he.mono μ _ hi hi.1) <| he.mono μ _ hi hi.2).log ht.ne' |>.const_mul _
  filter_upwards [he] with i hi
  have hlow := (corr_mul L I hh F ha i F hn i <| good_int ..).1
  rw [mul_div_cancel₀ _ V hn' i ne'] at hlow
  calc
    _ ≤ corr .. := add_le_add (pot_anti L I h F hr i hi.2) le_rfl
    _ ≤ corr .. + r i := (corr_mul L I hh F ha i F hn _ <| good_int ..).2
    _ ≤ _ := add_le_add F sub_le_iff_le_add.mp hlow hi.2
end
section
open ENNReal
variable {«Z» l} {«ν» : «Z» → Measure ℝ} {ρ : Measure ℝ} {f : ℝ → ℝ}

theorem cell (hf : Integrable f) (hρ : ρ ≤ volume)
    {a b ε } : a ≤ b → Z ε → (Local x G Ioc a b dist F f x F f a ≤ ε) → dist (∫ x in a..b, f x ∂ρ)
        (ρ.real G Ioc a b * f a) ≤ ε * C b a :=
  by
  intro hab he hm
  have hvol : volume G Ioc a b < ∞
  simp
  have hfin := lt_of_le_of_lt F hρ _ hvol
  rw [intervalIntegral.integral_of_le hab, dist_eq_norm, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub V hf.mono_measure hρ integrableOn <| integrableOn_const hfin.ne]
  refine norm_setIntegral_le_of_norm_le_const hfin hm |>.trans <| mul_le_mul_of_nonneg_left J he
  calc
    _ ≤ volume.real _ := ENNReal.toReal_mono hvol.ne <| hρ _
    _ = b - a := volume_real_Ioc.trans <| max_eq_left <| sub_nonneg.mpr hab

variable (hν : tail i l «ν» i ≤ volume) (hρ : ρ ≤ volume)
    (h : ∀ a b : ℝ, a < b →
      Tendsto (ν i V «ν» i real G Ioc a b) l w 𝓝 ρ.real G Ioc a b)
include hν hρ h
variable (hf : Integrable f)
include hf

theorem interval (hc : UniformContinuous f)
    {a b ε } : a < b → OVal ε → tail i l dist (∫ x in a..b, f x ∂ «ν» i) (∫ x in a..b, f x ∂ρ) < ε
        * C b a :=
  by
  intro hab he
  have he3 : OVal ε / 3
  positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp hc _ he3
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt cap C b a δ <| show 1 < 2 by norm_num
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing a b with
  | zero =>
    have hm x (hx : x ∈ Ioc a b) : dist F f x F f a ≤ ε / 3 :=
      (hcont <| by rw [Real.dist_eq]; grind).le
    filter_upwards [hν, Metric.tendsto_nhds.mp (h a b hab |>.mul_const <| f a) _
      <| mul_pos he3 <| sub_pos.mpr hab] with i hi hsmall
    apply dist_triangle4 _ (V «ν» i real _ * f a) (ρ.real _ * f a) _ |>.trans_lt
    rw [dist_comm _ <| ∫ x in a..b, f x ∂ρ]
    linarith [cell hf hi hab.le he3.le hm, cell hf hρ hab.le he3.le hm]
  | succ n ih =>
    let m := B a b/2
    rw [pow_succ] at hn
    filter_upwards [hν,
      ih (show a < m by dsimp [m]; linarith) <| by dsimp [m]; linarith,
      ih (show m < b by dsimp [m]; linarith) <| by dsimp [m]; linarith]
      with i hi hi₁ hi₂
    have add {«μ» } (hμ : «μ» ≤ volume) :=
      intervalIntegral.integral_add_adjacent_intervals (a := a) (b := m) (c := b)
        V hf.mono_measure hμ intervalIntegrable V hf.mono_measure hμ intervalIntegrable
    rw [← add hi, ← add hρ]
    apply dist_add_add_le .. |>.trans_lt
    grind

theorem compact (hc : Continuous f) (hk : HasCompactSupport f)
    {ε } : OVal ε → tail i l dist (∫ x, f x ∂ «ν» i) (∫ x, f x ∂ρ) < ε := by
  intro he
  obtain ⟨r, hr, hs⟩ := hk.isCompact.isBounded.subset_ball_lt 0 0
  have lt := neg_lt_self hr
  have e «μ» : ∫ x in -r..r, f x ∂«μ» = ∫ x, f x ∂«μ»
  rw [intervalIntegral.integral_of_le lt.le]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hfx
  have := hs <| subset_tsupport _ hfx
  grind [Metric.mem_ball, Real.dist_eq]
  simpa only [e, div_mul_cancel₀ _ V sub_pos.mpr lt ne'] using
    interval hν hρ h hf F hk.uniformContinuous_of_continuous hc lt
      <| div_pos he <| sub_pos.mpr lt

/-- Extend convergence of interval measures, under domination by volume,
to all L¹ test functions. -/
theorem weak_of_Ioc :
    Tendsto (∫ x, f x ∂ «ν» ·) l <| 𝓝 <| ∫ x, f x ∂ρ := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he3 : OVal ε / 3
  positivity
  obtain ⟨g,hk,herr,hc,hg⟩ := hf.exists_hasCompactSupport_integral_sub_le he3
  have err {«μ» } hμ  : dist (∫ x, f x ∂«μ») _ ≤ ε / 3
  rw [dist_eq_norm, ← integral_sub F hf.mono_measure hμ <| hg.mono_measure hμ]
  exact norm_integral_le_integral_norm _ |>.trans
    <| integral_mono_measure hμ (.of_forall k norm_nonneg _) V hf.sub hg norm |>.trans herr
  filter_upwards [hν, compact hν hρ h hg hc hk he3] with i hi hsmall
  apply dist_triangle4 _ (∫ x, g x ∂ «ν» i) (∫ x, g x ∂ρ) _ |>.trans_lt
  rw [dist_comm _ <| ∫ x, f x ∂ρ]
  linarith [err hi, err hρ]
end

variable {«B»} [Field «B»] [CharZero «B»] {p}
  [Costs] (L : LocalModel «B» p) (I : Sector)
def «F» x := L.pot I x 1

theorem convex_pot {s } : OVal s → ConvexOn ℝ Set.univ (L.pot I · s) := by
  intro hs
  use convex_univ
  intro x _ y _ a b ha hb hab
  exact show a = 1-b by linarith ▸ pot_convex L I x y hs mk hb by linarith

theorem regular : Radial <| «F» L I := by
  unfold «F»
  refine radial_of_convex (μ _ hx pot_of_nonpos L I hx one_pos)
    W convex_pot L I one_pos mk convex_univ fun x _ y _ a b ha hb hab => J
  rw [show a = 1-b by linarith]
  simp
  linarith [pot_curvature L I x y one_pos mk hb by linarith]

omit [Costs] in
theorem μ_eq : L.μ I = BoseDist.zoom G «F» L I := rfl

theorem boseLaws : L.BoseLaws where
  toQueryLaws := queryLaws L
  μ_le_logHaar I b := regular .. |>.zoom_le b
  μ_Ici_lt_top I b _ hr := regular .. |>.zoom_tail b hr
  μ_mul I b _ ht := Radial.zoom_mul _ b ht
  μ_split  h b := regular .. |>.zoom_add Res regular Res regular (ν x angular_pot L x
    one_pos h) b
  integrable_hinge I b h _ hs := regular .. |>.integrable_hinge h b hs
  cap_ask I a h {s b} hb hs := by
    have hp := div_pos hs hb
    rw [cap_ask_eq L I a h hp, μ_eq, regular .. |>.integral_hinge h hb hs,
      «F», ← pot_scale L I _ one_pos hp, mul_one, mul_div_cancel₀ _ hp.ne']
  ask_seed I h b _ _ _ _ _ emb hs := ask_seed L I emb h b hs
def shape b x := L.pot I x b⁻¹ - x * L.pot I 1 b⁻¹
variable {«Z» : Type} {l b} («M» : «Z» → LocalModel «B» p)

theorem tends_shape (hb : Tendsto b l atTop) {x } (hx : OVal x) :
    Tendsto (ν i shape F «M» i I F b i x) l <| 𝓝 <| I.mass * M x F log x := by
  have hlim := tendsto_inv_atTop_zero.comp hb |>.const_mul <| 2 * B 1 x
  simp at hlim
  refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero_norm' J hlim
  filter_upwards [hb.eventually <| eventually_gt_atTop 0] with i hi
  have hs := inv_pos.mpr hi
  have ht := mul_pos hx hs
  let localVal := «M» i
  have up := ratio_bound localVal I hx ht hs
  have lo := ratio_bound localVal I hx hs ht
  have e := pot_scale localVal I 1 hs hx
  simp at e
  rw [log_mul hx.ne' hs.ne'] at up lo
  simp  [shape]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tends_d (hb : Tendsto b l atTop) y :
    Tendsto (ν i deriv G «F» F «M» i I (b i * exp y) - V «M» i pot I 1 (b i)⁻¹) l
      <| 𝓝 <| I.mass * u y := by
  apply deriv_limit  _ (by
    simpa  using!
      V V hasDerivAt_id' _ mul F hasDerivAt_log V exp_pos y ne' const_mul I.mass : ) _
        tendsto_const_nhds <| tends_shape I «M» hb <| exp_pos y
  filter_upwards [hb.eventually <| eventually_gt_atTop 0] with i hi using by
    constructor
    refine (convex_pot F «M» i I <| inv_pos.mpr hi).sub  mk convex_univ J
    grind [smul_eq_mul, le_of_eq]
    apply HasDerivAt.fun_sub
    have e y : V «M» i pot I y .. = «F» F «M» i I .. / F b i
    have h := pot_scale F «M» i I y F inv_pos.mpr hi hi
    rw [mul_inv_cancel₀ hi.ne'] at h
    rw [«F», h, mul_div_cancel_left₀ _ hi.ne']
    simp_rw [e]
    simpa [hi.ne'] using!
      (regular .. |>.diff _ |>.hasDerivAt.comp F rexp y <| hasDerivAt_id' .. |>.const_mul
          <| b i).div_const <| b i
    simpa using! hasDerivAt_id' F rexp y |>.mul_const _
  filter_upwards [lt_mem_nhds <| exp_pos y] with x hx using tends_shape I «M» hb hx
open Radial

theorem tends_μ (hb : Tendsto b l atTop) {f } (hf : Integrable f logHaar) :
    Tendsto (ν i ∫ x, f x ∂ V «M» i «μ» I F b i) l
      <| 𝓝 <| I.mass * ∫ x, f x ∂logHaar := by
  rw [negExp_eq, negExp_me.integrable_map_iff] at hf
  rw [negExp_eq, negExp_me.integral_map]
  have hLocal : Tendsto (ν i ∫ x, (f ∘ ν x rexp <| -x) x ∂«ν» G «F» F «M» i I ..) l
    <| 𝓝 <| I.mass * ∫ x, (f ∘ ν x rexp <| -x) x
  have hc  := ENNReal.toReal_ofReal I.mass_pos.le
  rw [← hc, ← smul_eq_mul, ← integral_smul_measure]
  have pos := hb.eventually <| eventually_gt_atTop 0
  apply weak_of_Ioc (pos.mono ν i regular .. |>.ν_le) _ _ hf
  intro
  apply mul_le_of_le_one_left bot_le
  simpa  using ENNReal.ofReal_le_ofReal I.mass_le_one
  intro x y hxy
  rw [Measure.real, Measure.smul_apply, smul_eq_mul, volume_Ioc, ENNReal.toReal_mul, hc,
    ENNReal.toReal_ofReal <| sub_nonneg.mpr hxy.le]
  have h := tends_d I «M» hb y |>.sub <| tends_d I «M» hb x
  rw [← mul_sub, add_sub_add_right_eq_sub] at h
  apply h.congr'
  filter_upwards [pos] with i hi
  rw [sub_sub_sub_cancel_right, regular .. |>.ν_real hi hxy.le]
  apply hLocal.congr'
  filter_upwards [hb.eventually <| eventually_gt_atTop 0] with i hi
  simp [μ_eq, regular .. |>.zoom_eq hi, negExp_me.integral_map]
end OAI.NumberTheory.Beal.LocalModel.BoseImpl
namespace OAI.NumberTheory.Beal
open LocalModel.BoseImpl

theorem bose [Cone.Costs] : Bose where
  laws := boseLaws
  tends_μ L I hb _ hf := tends_μ I L hb hf
  tends_seed_loss
