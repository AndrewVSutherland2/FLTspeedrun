import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Bose
import OAI.NumberTheory.Beal.Bose.Newton
import OAI.NumberTheory.Beal.Bose.Angular

noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
open Cone ProbeCalculus Profile Filter
section
/-! ## Testing at a fresh letter -/

section
variable {ι : Type} {U : Ultrafilter ι} {L : Series U} {I}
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
section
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
end
def eq_of_realizes {«R» «S» : Read L A} {b c }
    (hr : R.Realizes b) (hs : S.Realizes c) (h : tail i U b i = c i) :=
  le_antisymm (hr.le hs <| h.mono μ _ hi hi.le) <| hs.le hr <| h.mono μ _ hi hi.ge
end

/-! ## Query and tap -/

variable {«B»} [Field «B»] [CharZero «B»] {p} [Costs]
  {L : LocalModel «B» p} {s I «S» a b c d}
theorem realizes_test (hs: Z s) : (test <| L.query I «S» a c s).Realizes <| L.queryBody «S» a c s :=
  realizes_query_body hs etype |>.congr <| .of_forall k Body.comap_id _
theorem realizes_test_leg (hs : Z s) :
    (test <| L.query I «S» 0 c s).Realizes ν i L.queryLeg «S» s i |>.atSite c :=
  Read.realizes_add_tap_zero_iff _ |>.mp <| realizes_test hs

theorem tap_zero_le : Z s → Probe.tap 0 ≤ L.query I «S» 0 c s := by
  intro hs
  have h : (L.query I «S» 0 c s).len = (test <| L.query I «S» 0 c s).cost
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
  exact realizes_test hs |>.le (Read.realizes_tap .. |>.sup <| Read.realizes_tap ..)
    <| .of_forall k queryBody_le_taps

theorem query_floor : Z s → (Local r I temp r a ≤ temp r b) → L.query I «S» a c s ⊔ Probe.tap b
    = L.query I «S» b c s :=
  by
  intro hs h
  apply eq_of_shift
  rw [Probe.shift_sup, shift_query hs, Probe.shift_tap, shift_query hs, add_neg_cancel]
  have hb r (hr : r ∈ I) : temp r 0 ≤ temp r (b + -a)
  simpa  using h r hr
  apply eq_of_test (tap_zero_le hs |>.trans le_sup_left) <| Probe.tap_mono hb |>.trans
      <| tap_le_query
    hs
  rw [sup_comm, test_sup, test_tap]
  exact eq_of_realizes (Read.realizes_tap .. |>.sup <| realizes_test_leg hs)
    F realizes_test hs <| .of_forall k rfl

theorem query_mono {s' } : Z s' → s' ≤ s → (Local r I temp r c ≤ temp r d) → L.query I «S» a c s
    ≤ L.query I «S» a d s' :=
  by
  intro hs' hs h
  have ht r (hr : r ∈ I) : temp r C c d ≤ temp r 0
  simpa using h r hr
  have ha r (hr : r ∈ I) : temp r B a C c d ≤ temp r a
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
section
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
end

theorem tap_le_ask : Z s → Probe.tap a ≤ L.ask I a c s := tap_le_query («S» := Shape.id)

omit [Costs] in
theorem iso_atom {ι : Type} {«u» : Ultrafilter ι} {«X» Y : ι → Type} I (e : Q i «X» i ≃ Y i) :
    tail i «u» X Env.atom I _ IsIso G Env.atom I _ <| e i :=
  .of_forall fun i «J» x y => by simp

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
  simp  [e, Equiv.apply_symm_apply]
  exact Read.comap_read («B» := A)
    (.of_forall fun _ _ _ _ h => h d) (g := k id) etype _ |>.symm

theorem cap_eq_len_query : Z s → (L.query I «S» a c s).«cap» a = (L.query I «S» 0 C c a s).len := by
  have auxLemma (hs : Z s) d :
    (L.query I «S» B a d B c d s).«cap» B a d = (L.query I «S» a c s).«cap» a
  rw [Probe.cap, Probe.cap, ← shift_query hs, ← Probe.shift_tap, Probe.len_shift, Probe.len_shift,
  add_sub_add_right_eq_sub]
  intro hs
  rw [← auxLemma hs _, add_neg_cancel, Probe.cap_zero, sub_eq_add_neg]

theorem cap_query «S» [Fintype S.D] : Z s → (L.query I «S» a c s).«cap» a = S d (L.ask I a c
    <| S.w d * s).«cap» a :=
  by
  intro hs
  rw [cap_eq_len_query hs, len_coord «S» hs]
  exact Finset.sum_congr rfl μ _ _ (cap_eq_len_query («S» := Shape.id) <| by positivity).symm
end

section
variable [Costs] {L : LocalModel «B» p} {I «S» «T» «V» a c d}
  {s s' t : ℝ}
section Pull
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
end Pull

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
        ((L.query I «V» 0 localVal <| s+t).read μ _ z g.f z.1 z.2 :
      Test L.series I ν i S.X _ × T.X _) ≤
        (L.query I «S» 0 localVal s).read (k Prod.fst) ⊔
        (L.query I «T» 0 localVal t).read k Prod.snd)
    (W.shift <| -a) μ i z (x i z, y i z)
  rw [World.sees_sup, World.sees_read etype, World.sees_read etype, World.sees_read etype] at h
  exact h ⟨.intro ha hx, ha, hy⟩ |>.2

variable {«X» : ι «B» → Type} [Q i Finite F «X» i] [Q i Nonempty F «X» i]
  {A : Q i Env F «X» i} {f : Q i «X» i → L.R i}
omit [Costs] in
theorem select_id {i } (x : L.R i) :
    X select Shape.id x val = L.lift i x := coord_select Shape.id x ()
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
  have eq {r} (hr : Z r) z :
      (L.ask I 0 z r).read f =
        Read.mk A G .ofBody (valid_query  («S» := Shape.id) (a := 0) (c := z) hr) f
  rw [ask, query_def, ← Probe.mk_ofBody _, Probe.read_mk _ hf]
  rw [eq hs, eq hs', eq hm]
  refine Read.interp_ofBody f _ _ _ <| .of_forall ν i J
  simp  [queryBody, queryLeg_eq, weighted_id, select_id]
  apply Body.Slide.refl _ |>.add
  have hb {r} hr z : L.lab.av G L.lift i z ≤ Real.exp r :=
    L.lift_av _ |>.trans <| Real.one_le_exp_iff.mpr hr
  exact Body.slide_power_scl (L := L.lab)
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
    positivity : Read.Interp t (test <| L.query I «S» 0 _ s) (test <| L.query I «S» 0 _ s')
      <| test <| L.query I «S» 0 (localVal • _ + t • _) <| localVal').le_sup ht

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
def testPrice (I : Sector) (f : Q i «X» i → L.R i) (h s : ℝ)  :=
  Asymptotic.st (request L I f h s).cost

variable [Costs] {h s : ℝ}
section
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
  rw [cap_eq_len_query («S» := Shape.id) hs.le, add_sub_cancel_left]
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
end

variable {I «J» : Sector}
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

theorem angular_testPrice h : OVal s → Angular ν I testPrice L I (f ·) h s := by
  intro hs I «J» K hI
  have he := radial L I h s |>.pull 0 f |>.len_split hI
  rw [Probe.res_pull _ _ _ hI.left_le, Probe.res_pull _ _ _ hI.right_le,
    res_query hs.le hI.left_le, res_query hs.le hI.right_le] at he
  simp_rw [len_pull _ _ _ _ hs] at he
  exact Asymptotic.const_inj.mp he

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
