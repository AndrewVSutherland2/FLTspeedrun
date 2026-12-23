-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.JetBounds.Cover
noncomputable section
namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
variable {ι : Type} {«u» : Ultrafilter ι} {L : Series «u»}
variable {p} {K : Type} [Field K]
variable {I t}
namespace ProbeCalculus.BProbe
variable {«X» Y : ι → Type} [Q i AddCommGroup F «X» i] [Q i Finite F «X» i]
variable [Q i AddCommGroup F Y i] [Q i Finite F Y i]
theorem exists_descend {«P» } (hp : P.Ceil t)
    f (hf : Q i Function.Surjective <| f i)
    (d : Q i «X» i →+ «X» i) : P.pull d = ⊥ → (R i x f i x = 0 → E z d i z = x) → ∃ «Q» :
        BProbe L I Y, Q.pull f = «P» ∧ Q.Ceil t :=
  by
  intro kill hk
  have hF := Probe.tap_le_push hf P.floor
  have he := Probe.pull_push_of_kernel f hf P.floor <| by
    intro «W» x hx hz
    let g := (Function.invFun <| d ·)
    exact (has_pull.mp (by simpa [kill] using tap_map hx g : W.Has _ μ i «w» g ..)).2.congr <|
      Eventually.of_forall ν i funext ν «w» Function.invFun_eq <| hk i _ <| hz ..
  have eq := Probe.cap_pull_of_surjective f _ hF <| Eventually.of_forall hf
  rw [Probe.cap_zero, Probe.cap_zero, he] at eq
  obtain ⟨r, hr⟩ := P.bd
  use ⟨_, hF, r, eq.symm.trans_le hr⟩, raw_injective he, Probe.le_iff.mpr names «W» y hy J
  exact World.has_push hf |>.mpr ⟨_, hy.post_tapSeq (Function.surjInv <| hf ·) |>.mono hp,
    funext k funext k Function.surjInv_eq ..⟩
end ProbeCalculus.BProbe

namespace Jets
/-- Multiplication by a global integer on residue alphabets. -/
def mulBy (a : 𝓞 K) {n } (_ : ι) : ModO K n →+ ModO K n := .mulLeft <| modO n a
theorem down_ker {m n } (h : m ∣ n) (i : ι) x : down h i x = 0 → E z mulBy T m F 𝓞 K i z = x := by
  intro hx
  obtain ⟨x, rfl⟩ := modO_surjective x
  rw [down_modO, modO_eq_zero] at hx
  obtain ⟨y, rfl⟩ := hx
  use modO n y
  exact map_mul .. |>.symm

variable [NumberField K]
namespace Frame
variable {b} {«P» : Prism p K} {«T» : Frame L «P» b} {A}
theorem lit_mulBy (A : BProbe L I T.X) a :
    V A.pull T.lit pull F mulBy a = X T.C.star F P.of a A pull T.lit := T.lit_star .. |>.symm
end Frame

theorem down_mulBy {m n } [NeZero m] [NeZero n] (hd : m ∣ n)
    («Q» : BProbe L I _) (a : 𝓞 K) :
    V Q.pull F down hd pull F mulBy a = V Q.pull F mulBy a pull F down hd := by
  rw [pull_pull, pull_pull]
  refine pull_congr _ <| Eventually.of_forall μ i x J
  change reduce hd M G modO n a x = modO m a * reduce hd x
  rw [map_mul, reduce_modO]
end Jets

namespace ProbeCalculus.BProbe
variable {«X» Y : ι → Type} [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
variable [Q i Finite F Y i] [Q i Nonempty F Y i]
variable (g : Q i Y i → «X» i)
theorem read_finset_sup {α } («S» : Finset α) (p : α → BProbe L I «X») :
    V S.sup p read g = S.sup ν i p i |>.read g :=
  through_sup (read · g) (μ _ _ Probe.read_sup etype ..) F read_bot g ..

/-- Paying above a tap floor is equivalent to paying for the cooled probe. -/
theorem raise_cool («P» : BProbe L I «X») : Z t → (P.cool t |>.read g).raise t =
      Read.tap F up t (k id) ⊔ P.read g := by
  intro ht
  apply Read.ext
  intro «W» y hy
  have yt := World.assigns_atom.mp hy |>.1
  rw [World.sees_sup, World.sees_tap, sees_read, and_iff_right hy, and_iff_right hy,
    World.sees_raise ht, sees_read, World.assigns_atom, World.shift_typed,
    and_iff_right yt, World.shift_at, zero_sub, raw_cool «P» ht, World.has_sup,
    World.has_shift, World.has_tap, World.shift_at, zero_sub, neg_neg]
  use ν h mk h.1 h.2.1, ν h ⟨h.1, h.2, yt.map g, h.1.map g⟩
end ProbeCalculus.BProbe
end OAI.NumberTheory.Beal

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
section
section
variable {p}
/-! ## Rectangles -/

variable {κ D «B» t «u» H}
variable {b : Budget p} {g : Strip b}
theorem Strip.Flat.cool (hf : g.Flat D t) {d } (hd : Z d) :
    g.cool d |>.Flat D <| max C t d 0 := by
  use le_max_right ..
  intro r _
  rw [g.cool_apply hd]
  by_cases hr : r ∈ D
  rw [hf.of_mem hr, D.up_of_mem _ _ hr, max_eq_right <| le_max_right .., max_comm]
  rw [hf.onBand hr, D.up_of_notMem _ _ hr, max_eq_left <| sub_nonpos.mpr hd]

/-- Energy requirement for height H on an absolute band. -/
def need κ («B» : Band) H := κ⁻¹ * B.hi * H

/-- Chart for taking rectangles in a simple absolute band. -/
structure Chart (b : Budget p) (κ : ℝ) («B» : Band) (H : ℝ)  where
  pos : OVal κ
  short : B.hi ≤ p.val * B.lo
  height : Z H
  room : need κ «B» H ≤ b.energy

namespace Chart
variable («C» : Chart b κ «B» H)
section
variable («C» : Chart b κ «B» H)
def rel (D : Band)  := D.scale _ <| inv_pos.mpr C.pos
theorem mem {r } : r ∈ C.rel D ↔ κ*r ∈ D := by rw [rel, Band.mem_scale, div_inv_eq_mul, mul_comm]
theorem rel_mono : Monotone C.rel := fun _ _ h _ hr => C.mem.mpr <| h <| C.mem.mp hr

@[simp] theorem len : V C.rel D len = D.len := Band.len_scale ..
def rect (D : Band) (t : ℝ)  := Strip.rect b F C.rel D t
end
variable (hd : D ≤ «B») (ht : Z t) (ht' : t ≤ H)
include hd ht ht' in
theorem flat : C.rect D t |>.Flat F C.rel D t :=
  Strip.rect_flat ht <| mul_le_mul (Band.le_iff.mp <| C.rel_mono hd).2 ht' ht
    (C.rel «B»).hi_pos.le |>.trans C.room

theorem full : C.rect «B» H |>.Simple := by
  apply C.flat le_rfl C.height le_rfl |>.onBand |>.simple
  rw [rel, Band.lo_scale, mul_left_comm _]
  exact mul_le_mul_of_nonneg_left C.short V inv_pos.mpr C.pos le
theorem mono {D' } (h : D ≤ D') (ht : Z t) (hle : t ≤ «u») : C.rect D t ≤ C.rect D' «u» :=
  let .intro ho hc := Strip.le_rect ht |>.mp <| le_refl _
  V Strip.le_rect F ht.trans hle mpr mk w ho.mono C.rel_mono h hc.mono hle

theorem wants (ht : Z t) : C.rect D t |>.Wants κ D t :=
  let .intro ho hc := Strip.le_rect ht |>.mp <| le_refl _
  mk hc names _ _ hn ho <| mt C.mem.mp hn

include hd ht ht' in
theorem area_cool {d } : Z d →
    (C.rect D t |>.cool d).area = D.len * max C t d 0 :=
  by
  intro hd'
  rw [C.flat hd ht ht' |>.cool hd' |>.area, C.len]
end Chart
end

/-! ## Sweep pack -/

open OAI.NumberTheory.Transcendence.Arith
namespace Sweep
variable {K} [Field K] [NumberField K]
variable {v : FinPlace K} {κ} {L : ScaledModel v κ} {«W»}
variable {«P» : Prism v.resPrime K} {b}
variable («T» : Frame L.series «P» b) {y}
variable {«B» H} («C» : Chart b κ «B» H) (c : Cut)
variable {i t d}
def jet (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ)  :=
  T.jet c.J (0,emb v i.σ) 2 <| C.rect i.band t

/-- On literals. -/
def probe i t := jet «T» «C» c i t |>.pull T.lit
theorem «cap» (hi : i.band ≤ «B») (ht : Z t) (ht' : t ≤ H) :
    (probe «T» «C» c i t).«cap» = 2 * M i.band.len t := by
  rw [probe, T.cap_lit C.full, jet, T.cap_two _  <| Nat.zero_le _,
    C.flat hi ht ht' |>.area, C.len]
  exact T.jet_le _ _ _ _ |>.trans <| T.F_mono _ <| C.mono hi ht ht'

variable {s : Finset F OAI.NumberTheory.Beal.Slot K}
def cooled (s : Finset <| OAI.NumberTheory.Beal.Slot K) (d : ℝ)  :=
  s.sup ν i jet «T» «C» c i H |>.cool d

section
variable (hu : v.abv F discr K = 1)
variable (inB : Local i s i.band ≤ «B»)
variable (apart : (s : Set F OAI.NumberTheory.Beal.Slot K).Pairwise μ i j i.σ = j.σ →
  Disjoint T i.band F Set ℝ T j.band F Set ℝ)
variable (hd : Z d) (hd' : d ≤ H)
include hu inB apart hd hd'

theorem joint (y : ScaledModel.sweepTile v → 𝓞 K) (hy : Q z modO _ F y z = z) :
    let tap  :=
      Read.tap F up d k id
    (tap ⊔ s.sup ν i probe «T» «C» c i H |>.read μ _ z modO _ <| y z).cost =
      tap.cost + Asymptotic.const L.U M M M c.J.mass 2 (∑ i ∈ s, i.band.len) C H d := by
  dsimp
  rw [← read_finset_sup, ← raise_cool _ _ hd, Read.cost_raise _ hd, (by
    simp only [probe, cooled, cool_finset_sup, cool_pull, pull_finset_sup] : (s.sup ν i probe
      ..).cool d = (cooled «T» «C» c s d).pull T.lit),
    T.cost_tile F Nat.zero_le _ b.big y hy C.full,
    (by
      rw [cooled, T.additive_slots (discr_norm v |>.trans hu) F Nat.zero_le _
        (by decide) le_rfl _ _, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [jet, T.jet_cool _ _ _ _ hd, T.cap_two _  <| Nat.zero_le _,
        C.area_cool G inB i hi C.height le_rfl hd, max_eq_left <| sub_nonneg.mpr hd']
      exact μ _ _ cool_le _ _
      intro i hi j hj h eq
      exact C.flat G inB i hi C.height le_rfl |>.onBand.disjoint
        (C.flat G inB j hj C.height le_rfl).onBand
        <| Set.disjoint_left.mpr names _ h₁ h₂ Set.disjoint_left.mp (apart hi hj h <| emb_inj v eq)
            F C.mem.mp h₁ <| C.mem.mp h₂: (cooled «T» «C» c s d).«cap» = 2 * M
                (∑ i ∈ s,i.band.len) C H d),add_comm,scale_apply]
  simp only [mul_assoc]
  exact Finset.sup_le μ i hi cool_le _ _ |>.trans <|
    T.jet_le_block _ _ _ _ |>.trans <| T.block_mono _ _ _ <| C.mono G inB i hi C.height le_rfl
end

def pack [Profiles] («C» : Chart b κ «B» H) c (h : Ready «T»)
    (hu : v.abv F discr K = 1) : L.SweepPack c «B» H where
  N := v.resPrime.val ^ b.n
  jet i t := probe .. |>.raw
  floor _ _ _ _ _ := floor _
  ceil _ _ _ ht _ := T.ceil_jet _ _ _ (C.wants ht).1 |>.pull ht _
  stable i _ a _ _ _ := T.stable_jet _ _ _ _ |>.pull T.literal _
  supply _ _ _ hx _ ht _ :=
    Frame.supply_lit  hx.basal.1 hx.basal.2
      <| h.feeds F Nat.zero_le _ hx <| by rw [freq_zero]; exact C.wants ht
  defect i _ _ hi hd ht ht' := by
    rw [defect_raw,defect_of_ge,«cap» «T» «C» c hi F hd.trans ht ht',«cap» «T» «C» c hi hd
        <| ht.trans ht']
    ring_nf
    exact pull_mono _ <| T.jet_mono _ _ _ <| C.mono le_rfl hd ht
  joint y hy inB apart hd hd' := joint «T» «C» c hu inB apart hd hd' y hy
end Sweep

variable {K} [Field K] [NumberField K]
variable {v : FinPlace K} {κ}
theorem sweep [Profiles] (lower : Lower K) (L : ScaledModel v κ) (hk : OVal κ)
    (hu : v.abv F discr K = 1) c («B» : Band) (simple : B.hi ≤ v.resPrime.val * B.lo)
    H (pos : OVal H) : Nonempty <| L.SweepPack c «B» H := by
  obtain ⟨«P», av⟩ := lower v
  obtain ⟨b, «T», h, room, _, _⟩ := available av L hk _ 0 0
  exact ⟨Sweep.pack «T» ⟨hk, simple, pos.le, room⟩ c h hu⟩
end

open OAI.NumberTheory.Transcendence.Arith Profile
-- Kept abstract to help kernel replay performance.
theorem Coeff.star_merge {ι «u» L «R» } [CommRing «R»] {«X» : ι → Type} [Q i CommRing <| «X» i]
    [Q i Finite <| «X» i]
    {I } («C» : Coeff «u» ..) {m x y z : BProbe L I «X»} {a : «R»} : m = x ⊔ y → C.star a x = ⊥ →
        C.star a y = z → C.star a m ≤ z :=
  by
  intro hm hx hy
  rw [hm, C.star_sup, hx, hy, bot_sup_eq]

variable {K} [Field K] [NumberField K]
variable {v : FinPlace K} {κ} {L : ScaledModel v κ} {«W»}
variable {«P» : Prism v.resPrime K} {b}
variable {«T» : Frame L.series «P» b} {x y}
structure Taper («T» : Frame L.series «P» b) (a : Angle) D H N  where
  ready : Ready «T»
  «C» : Chart b κ D H
  low : b.energy ≤ Real.log v.resPrime.val
  dvd : v.resPrime.val ^ b.n ∣ N
  good : v.abv F discr K = 1

namespace Taper
variable {a D H N}
variable («S» : Taper «T» a D H N)
variable (τ) {t «u»}
abbrev Fits (H t «u» : ℝ) := Z «u» ∧ «u» ≤ t ∧ t ≤ H
def layer j t := T.jet a.mid (0,emb v τ) j <| S.C.rect D t

/-- Request height t in the first jet, u in both. -/
def mixed (t «u» : ℝ)  := S.layer τ 1 t ⊔ S.layer τ 2 «u»
theorem stable t «u» : S.mixed τ t «u» |>.Stable :=
  T.stable_jet _ _ _ _ |>.sup <| T.stable_jet _ _ _ _
theorem mixed_le (fit : Fits H t «u») : S.mixed τ t «u» ≤ S.layer τ 2 H :=
  sup_le
    (T.one_le_two _ _ _ |>.trans <| T.jet_mono _ _ _
      <| S.C.mono le_rfl F fit.1.trans fit.2.1 fit.2.2)
    <| T.jet_mono _ _ _ <| S.C.mono le_rfl fit.1 <| fit.2.1.trans fit.2.2

theorem unit (c : 𝓞 K) (hc : v.abv (τ⁻¹ c) = 1) t «u» :
    T.C.star F P.of c W S.mixed τ t «u» = S.mixed τ t «u» := by
  have he : ‖P.ev (0,emb v τ) <| P.of c‖ = 1
  simpa only [P.ev_of] using emb_norm .. |>.trans hc
  rw [mixed, layer, layer, Coeff.star_sup, T.jet_unit _ _ _ he, T.jet_unit _ _ _ he]
  all_goals first | exact Nat.zero_le _ | decide

/-! ## Literal probes -/

variable [NeZero N]
def probe t «u» := S.mixed τ t «u» |>.pull T.lit |>.pull <| down S.dvd

/-! ## Gate supply -/

set_option maxHeartbeats 800000 in
theorem supply [Profiles] {l r } c
    (hx : L.RealizesProfile «W» F .full a.left (a.leaf D |>.up 0 l) <| τ⁻¹ • x)
    (hy : L.RealizesProfile «W» F .full a.right (a.leaf D |>.up 0 r) <| τ⁻¹ • y)
    (fit : Fits H t «u») (hl : Z l) (hr : Z r)
    (gate : t ≤ C 1 a.η/2 * B l r ∧ «u» ≤ C 1 a.η/2 * min l r ∨
      T v.resPrime.val F 𝓞 K ∣ c ∧ «u» ≤ C 1 a.η/2 * B l r) :
    W.SuppliesAtCut a.cut W S.probe τ t «u» μ i «w» modO N <| (c • M x y) i «w» := by
  have ht := V V hx.untwist.1.mono a.left_le mul F hy.untwist.1.mono a.right_le map μ _ z c*z
  have hf := hx.untwist.2.mul hy.untwist.2 |>.map μ _ z c*z
  refine World.supplies_pull.mpr
    mk w World.supplies_bot.mpr World.has_tap.mpr ⟨ht.map _, hf.map _⟩ J
  simp
  refine Frame.supply_lit  ht hf J
  have hw s (hs : Z s) :
      S.C.rect D s |>.Wants W freq v κ 0 D s
  rw [freq_zero]; exact S.C.wants hs
  rcases gate with gate | gate
  apply Frame.supply_smul  (c := a.cut)   W S.stable τ t «u» ..
  exact World.supplies_sup.mpr
    ⟨S.ready.mul_one F Nat.zero_le _ hx hy hl hr G hw t F fit.1.trans fit.2.1 gate.1,
     S.ready.mul_two F Nat.zero_le _ hx hy hl hr G hw «u» fit.1 gate.2⟩
  refine Frame.supply_star
    <| S.ready.mul_one F Nat.zero_le _ hx hy hl hr
    G hw «u» fit.1 gate.2 |>.mono J
  exact (T.C.star_anti W S.stable τ t «u» <| by
    simpa using map_dvd P.of gate.1).trans <| by
      rw [T.star_p _ (by
        rw [threshold_zero]
        exact μ _ hr S.C.rect .. |>.low hr |>.trans S.low) <| S.mixed_le τ fit |>.trans
            <| T.jet_le _
          _ _ _]
      apply X T.C.star_anti W S.stable τ _ _ F P.eta_dvd_xi (0,emb ..) trans
      exact T.C.star_merge rfl W T.kill_one _ F Nat.zero_le _ _ <| T.cancel ..

/-! ## Joint capacities -/

def pack [Profiles] («S» : Taper «T» a D H N) : L.TaperPack a D H N where
  jet τ t «u» := S.probe .. |>.raw
  floor _ _ _ _ _ _ := floor _
  ceil τ _ _ hu h _ :=
    (T.ceil_jet _ _ _ (S.C.wants <| hu.trans h).1 |>.sup
      <| T.ceil_jet _ _ _ <| (S.C.wants hu).1.mono h).pull F hu.trans h _ |>.pull F hu.trans h _
  stable τ t «u» c _ _ _ :=
    S.stable τ t «u» |>.pull T.literal |>.pull _ _
  unit τ t «u» c hc _ _ _ := by
    refine congrArg raw <| show (S.probe ..).pull F mulBy c = S.probe .. from J
    rw [probe, down_mulBy, Frame.lit_mulBy, S.unit τ c hc]
  supply τ _ _ _ _ c _ _ hx hy hu h ht hl hr gate := S.supply τ c hx hy ⟨hu, h, ht⟩ hl hr gate
  joint hne t «u» _ fit hd := by
    rw [← raw_finset_sup hne, defect_up _ hd, scale_apply, Angle.mass_mid, mul_assoc]
    congr
    unfold probe
    rw [← pull_finset_sup, ← pull_finset_sup, cool_pull, cap_pull _ _ <| surj_down S.dvd,
      cool_pull, cool_finset_sup, T.cap_lit S.C.full,
      T.additive_slots (discr_norm v |>.trans S.good) F Nat.zero_le _ (by decide)
        le_rfl _ _,
      Finset.mul_sum]
    exact Finset.sum_congr rfl μ τ h by
      let localVal := fit τ h
      rw [mixed, cool_sup, layer, layer, T.jet_cool _ _ _ _ hd, T.jet_cool _ _ _ _ hd,
        T.cap_mixed _  <| Nat.zero_le _,
        S.C.area_cool le_rfl F localVal.1.trans localVal.2.1 localVal.2.2 hd,
        S.C.area_cool le_rfl localVal.1 F localVal.2.1.trans localVal.2.2 hd, mul_add]
      intro r
      exact max_le_max le_rfl <| sub_le_sub_right (S.C.mono le_rfl localVal.1 localVal.2.1 r) _
    exact μ τ h cool_le _ _ |>.trans <| S.mixed_le τ <| fit τ h
    exact fun _ _ _ _ h eq => False.elim <| h <| emb_inj v eq
    exact Finset.sup_le μ τ h cool_le _ _ |>.trans
      <| X S.mixed_le τ G fit τ h trans <| T.jet_le _ _ _ _
end Taper

theorem taper [Profiles] (lower : Lower K) (L : ScaledModel v κ) (hk : OVal κ)
    (hu : v.abv F discr K = 1) a (D : Band) (simple : D.hi ≤ v.resPrime.val * D.lo)
    H (pos : OVal H) (low : H * D.hi ≤ κ * Real.log v.resPrime.val)
    N [NeZero N] (dvd : v.resPrime.val ^ 2 ∣ N) : Nonempty <| L.TaperPack a D H N := by
  obtain ⟨«P», av⟩ := lower v
  -- A single low-energy layer needs no binomial divisibility. Use precision p² directly.
  obtain ⟨«T»,h⟩ := av L hk ⟨Real.log v.resPrime.val,prime_log_pos _, 0, 2, le_rfl, 1, by decide, by
    simp, by simp⟩
  exact ⟨Taper.pack ⟨.«mk» hk h,.«mk» hk simple pos.le <| by rwa [need,mul_assoc,inv_mul_le_iff₀ hk,
    mul_comm D.hi], le_rfl, dvd, hu⟩⟩
