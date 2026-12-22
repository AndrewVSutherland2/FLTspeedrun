module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.JetBounds.Cover
public import OAI.NumberTheory.Beal.JetBounds.MarkerReadings

import OAI.NumberTheory.Beal.JetBounds.Separation
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal

open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]
variable {I : Sector} {t : ℝ}

namespace ProbeCalculus.BProbe

variable {X Y : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

theorem exists_descend {P : BProbe L I X} (hp : P.Ceil t)
    (f : ∀ i, X i →+ Y i) (hf : ∀ i, Function.Surjective (f i))
    (d : ∀ i, X i →+ X i) (kill : P.pull d = ⊥) (hk : ∀ i x, f i x = 0 → ∃ z, d i z = x) :
    ∃ Q : BProbe L I Y, Q.pull f = P ∧ Q.Ceil t := by
  have hF := Probe.tap_le_push hf P.floor
  have he := Probe.pull_push_of_kernel f hf P.floor (by
    intro W x hx hz
    let g := fun i => Function.invFun (d i)
    have hy : W.Has (P.pull d).raw (fun i w => g i (x i w)) := by simpa [kill] using tap_map hx g
    exact (has_pull.mp hy).2.congr (Eventually.of_forall fun i => funext fun w =>
      Function.invFun_eq (hk i _ (hz i w))))
  have eq := Probe.cap_pull_of_surjective f _ hF (Eventually.of_forall hf)
  rw [Probe.cap_zero, Probe.cap_zero, he] at eq
  obtain ⟨r, hr⟩ := P.bd
  refine ⟨⟨_, hF, r, eq.symm.trans_le hr⟩, raw_injective he, Probe.le_iff.mpr fun W y hy => ?_⟩
  exact (World.has_push hf).mpr ⟨_, (hy.post_tap (fun i => Function.surjInv (hf i))).mono hp,
    funext fun _ => funext fun _ => Function.surjInv_eq ..⟩

end ProbeCalculus.BProbe

namespace Jets

/-- Multiplication by a global integer on residue alphabets. -/
def mulBy (a : 𝓞 K) {n : ℕ} (_ : ι) : ModO K n →+ ModO K n := .mulLeft (modO n a)

theorem down_ker {m n : ℕ} (h : m ∣ n) (i : ι) (x : ModO K n) (hx : down h i x = 0) :
    ∃ z, mulBy (m : 𝓞 K) i z = x := by
  obtain ⟨x, rfl⟩ := modO_surjective x
  rw [down_modO, modO_eq_zero] at hx
  obtain ⟨y, rfl⟩ := hx
  exact ⟨modO n y, (map_mul (modO n) _ y).symm⟩

variable [NumberField K]

namespace Frame

variable {b : Budget p} {P : Prism p K} {T : Frame L P b} {A : BProbe L I T.X}

theorem lit_mulBy (A : BProbe L I T.X) (a : 𝓞 K) :
    (A.pull T.lit).pull (mulBy a) = (T.C.star (P.of a) A).pull T.lit := (T.lit_star a A).symm

end Frame

theorem down_mulBy {m n : ℕ} [NeZero m] [NeZero n] (hd : m ∣ n)
    (Q : BProbe L I (fun _ => ModO K m)) (a : 𝓞 K) :
    (Q.pull (down hd)).pull (mulBy a) = (Q.pull (mulBy a)).pull (down hd) := by
  rw [pull_pull, pull_pull]
  refine pull_congr _ (Eventually.of_forall fun i x => ?_)
  change reduce hd (modO n a * x) = modO m a * reduce hd x
  rw [map_mul, reduce_modO]

end Jets

namespace ProbeCalculus.BProbe

variable {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable (g : ∀ i, Y i → X i)

theorem read_finset_sup {α : Type*} (S : Finset α) (p : α → BProbe L I X) :
    (S.sup p).read g = S.sup (fun i => (p i).read g) :=
  through_sup (fun p => read p g) (fun _ _ => Probe.read_sup atom_typed ..) (read_bot g) ..

/-- Paying above a tap floor is equivalent to paying for the cooled probe. -/
theorem raise_cool (P : BProbe L I X) (ht : 0 ≤ t) :
    ((P.cool t).read g).raise t =
      (Read.tap (up t) (fun _ => id)) ⊔ P.read g := by
  refine Read.ext fun W y hy => ?_
  have yt := (World.assigns_atom.mp hy).1
  rw [World.sees_sup, World.sees_tap, sees_read, and_iff_right hy, and_iff_right hy,
    World.sees_raise ht, sees_read, World.assigns_atom, World.shift_typed,
    and_iff_right yt, World.shift_at, zero_sub, neg_neg, raw_cool P ht, World.has_sup,
    World.has_shift, World.has_tap, World.shift_typed, World.shift_at, zero_sub, neg_neg]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, yt.map g, h.1.map g⟩⟩

end ProbeCalculus.BProbe

end OAI.NumberTheory.Beal

namespace OAI.NumberTheory.Beal.Jets

open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe

section

section

variable {p : Nat.Primes}

/-! ## Rectangles -/

variable {κ : ℝ} {D B : Band} {t u H : ℝ}
variable {b : Budget p} {g : Strip b}

theorem Strip.Flat.cool (hf : g.Flat D t) {d : ℝ} (hd : 0 ≤ d) :
    (g.cool d).Flat D (max (t-d) 0) := by
  refine ⟨le_max_right .., fun r _ => ?_⟩
  rw [g.cool_apply hd]
  by_cases hr : r ∈ D
  · rw [hf.of_mem hr, D.up_of_mem _ _ hr, max_eq_right (le_max_right ..), max_comm]
  · rw [hf.onBand hr, D.up_of_notMem _ _ hr, max_eq_left (sub_nonpos.mpr hd)]

/-- Energy requirement for height H on an absolute band. -/
def need (κ : ℝ) (B : Band) (H : ℝ) := κ⁻¹ * B.hi * H

/-- Chart for taking rectangles in a simple absolute band. -/
structure Chart (b : Budget p) (κ : ℝ) (B : Band) (H : ℝ) : Prop where
  pos : 0 < κ
  short : B.hi ≤ p.val * B.lo
  height : 0 ≤ H
  room : need κ B H ≤ b.energy

namespace Chart
variable (C : Chart b κ B H)

def rel (C : Chart b κ B H) (D : Band) : Band := D.scale _ (inv_pos.mpr C.pos)

theorem mem {r : ℝ} : r ∈ C.rel D ↔ κ*r ∈ D := by rw [rel, Band.mem_scale, div_inv_eq_mul, mul_comm]

theorem rel_mono : Monotone C.rel := fun _ _ h _ hr => C.mem.mpr (h (C.mem.mp hr))

theorem simple (h : g.On (C.rel B)) : g.Simple :=
  h.simple (by
    rw [rel, Band.hi_scale, Band.lo_scale, mul_left_comm (p.val:ℝ)]
    exact mul_le_mul_of_nonneg_left C.short (inv_pos.mpr C.pos).le)

@[simp] theorem len : (C.rel D).len = D.len := Band.len_scale ..

def rect (C : Chart b κ B H) (D : Band) (t : ℝ) : Strip b := Strip.rect b (C.rel D) t

theorem flat (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) : (C.rect D t).Flat (C.rel D) t :=
  Strip.rect_flat ht ((mul_le_mul (Band.le_iff.mp (C.rel_mono hd)).2 ht' ht
    (C.rel B).hi_pos.le).trans C.room)

theorem full : (C.rect B H).Simple := C.simple (C.flat le_rfl C.height le_rfl).onBand

theorem mono {D' : Band} (h : D ≤ D') (ht : 0 ≤ t) (hle : t ≤ u) : C.rect D t ≤ C.rect D' u :=
  let ⟨ho, hc⟩ := (Strip.le_rect ht).mp (le_refl (C.rect D t))
  (Strip.le_rect (ht.trans hle)).mpr ⟨ho.mono (C.rel_mono h), hc.mono hle⟩

theorem wants (ht : 0 ≤ t) : (C.rect D t).Wants κ D t :=
  let ⟨ho, hc⟩ := (Strip.le_rect ht).mp (le_refl (C.rect D t))
  ⟨hc, fun _ _ hn => ho (mt C.mem.mp hn)⟩

theorem area_cool (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) {d : ℝ} (hd' : 0 ≤ d) :
    ((C.rect D t).cool d).area = D.len * max (t-d) 0 := by
  rw [((C.flat hd ht ht').cool hd').area, C.len]

end Chart

end

/-! ## Sweep pack -/

open OAI.NumberTheory.Transcendence.Arith

namespace Sweep

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable (T : Frame L.series P b) {x y : W.Val (fun _ => 𝓞 K)}

variable {B : Band} {H : ℝ} (C : Chart b κ B H) (c : Cut)
variable {i : OAI.NumberTheory.Beal.Slot K} {t d : ℝ}

def jet (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) : BProbe L.series c.J T.X :=
  T.jet c.J (0,emb v i.σ) 2 (C.rect i.band t)

/-- On literals. -/
def probe (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) := (jet T C c i t).pull T.lit

theorem cap (hi : i.band ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (probe T C c i t).cap = 2 * (i.band.len * t) := by
  rw [probe, T.cap_lit C.full, jet, T.cap_two _ (s := (0,_)) (Nat.zero_le _),
    (C.flat hi ht ht').area, C.len]
  exact (T.jet_le _ _ _ _).trans (T.F_mono _ (C.mono hi ht ht'))

variable {s : Finset (OAI.NumberTheory.Beal.Slot K)}

def cooled (s : Finset (OAI.NumberTheory.Beal.Slot K)) (d : ℝ) : BProbe L.series c.J T.X :=
  s.sup fun i => (jet T C c i H).cool d

section
variable (hu : v.abv (discr K) = 1)
variable (inB : ∀ i ∈ s, i.band ≤ B)
variable (apart : (s : Set (OAI.NumberTheory.Beal.Slot K)).Pairwise fun i j => i.σ = j.σ →
  Disjoint (i.band : Set ℝ) (j.band : Set ℝ))
variable (hd : 0 ≤ d) (hd' : d ≤ H)
include hu inB apart hd hd'

theorem cap_cooled : (cooled T C c s d).cap = 2 * ((∑ i ∈ s, i.band.len) * (H-d)) := by
  rw [cooled, T.additive_slots ((discr_norm v).trans hu) (Nat.zero_le _)
    (by decide : 1 ≤ 2) le_rfl (fun i => emb v i.σ) (fun i => C.rect i.band H)]
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [jet, T.jet_cool _ _ _ _ hd, T.cap_two _ (s := (0,_)) (Nat.zero_le _),
      C.area_cool (inB i hi) C.height le_rfl hd, max_eq_left (sub_nonneg.mpr hd')]
  · exact fun _ _ => cool_le _ _
  · intro i hi j hj h eq
    exact (C.flat (inB i hi) C.height le_rfl).onBand.disjoint
      (C.flat (inB j hj) C.height le_rfl).onBand
      (Set.disjoint_left.mpr fun _ h₁ h₂ =>
        Set.disjoint_left.mp (apart hi hj h (emb_inj v eq))
          (C.mem.mp h₁) (C.mem.mp h₂))

theorem joint (y : ScaledModel.sweepTile v → 𝓞 K) (hy : ∀ z, modO _ (y z) = z) :
    let tap : Read L.series (fun _ => Env.atom c.J (ScaledModel.sweepTile v)) :=
      Read.tap (up d) (fun _ => id)
    (tap ⊔ s.sup (fun i => (probe T C c i H).read (fun _ z => modO _ (y z)))).cost =
      tap.cost + Asymptotic.const L.U (c.J.mass * 2 * (∑ i ∈ s, i.band.len) * (H-d)) := by
  have he : ((s.sup (fun i => probe T C c i H)).cool d) = (cooled T C c s d).pull T.lit := by
    simp only [probe, cooled, cool_finset_sup, cool_pull, pull_finset_sup]
  dsimp only
  rw [← read_finset_sup, ← raise_cool _ _ hd, Read.cost_raise _ hd, he,
    T.cost_tile (Nat.zero_le _) b.big y hy C.full,
    cap_cooled T C c hu inB apart hd hd', add_comm, scale_apply]
  · simp only [mul_assoc]
  · exact Finset.sup_le fun i hi => (cool_le _ _).trans <|
      (T.jet_le_block _ _ _ _).trans (T.block_mono _ _ _ (C.mono (inB i hi) C.height le_rfl))

end

def pack [Profiles] (C : Chart b κ B H) (c : Cut) (h : Ready T)
    (hu : v.abv (discr K) = 1) : L.SweepPack c B H where
  N := v.resPrime.val ^ b.n
  jet i t := (probe T C c i t).raw
  floor _ _ _ _ _ := floor _
  ceil _ _ _ ht _ := (T.ceil_jet _ _ _ (C.wants ht).1).pull ht _
  stable i _ a _ _ _ := ((T.stable_jet _ _ _ _).pull T.literal) (fun _ => a)
  supply _ _ _ hx _ ht _ :=
    Frame.supply_lit (c := c) hx.basal.1 hx.basal.2
      (h.feeds (Nat.zero_le _) hx (by rw [freq_zero]; exact C.wants ht))
  defect i _ _ hi hd ht ht' := by
    rw [defect_raw, defect_of_ge, cap T C c hi (hd.trans ht) ht', cap T C c hi hd (ht.trans ht')]
    · simp only [← mul_sub, mul_assoc]
    · exact pull_mono _ (T.jet_mono _ _ _ (C.mono le_rfl hd ht))
  joint y hy inB apart hd hd' := joint T C c hu inB apart hd hd' y hy

end Sweep

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}

theorem sweep [Profiles] (lower : Lower K) (L : ScaledModel v κ) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) (c : Cut) (B : Band) (simple : B.hi ≤ v.resPrime.val * B.lo)
    (H : ℝ) (pos : 0 < H) : Nonempty (L.SweepPack c B H) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, h, room, _, _⟩ := available av L hk (need κ B H) 0 0
  exact ⟨Sweep.pack T ⟨hk, simple, pos.le, room⟩ c h hu⟩

end

open OAI.NumberTheory.Transcendence.Arith Profile

-- Kept abstract to help kernel replay performance.
private theorem Coeff.star_merge {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {R : Type} [CommRing R] {X : ι → Type} [∀ i, CommRing (X i)] [∀ i, Finite (X i)]
    {I : Sector} (C : Coeff u R X) {m x y z : BProbe L I X} {a : R}
    (hm : m = x ⊔ y) (hx : C.star a x = ⊥) (hy : C.star a y = z) :
    C.star a m ≤ z := by apply le_of_eq; rw [hm, C.star_sup, hx, hy, bot_sup_eq]

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

structure Taper (T : Frame L.series P b) (a : Angle) (D : Band) (H : ℝ) (N : ℕ) : Prop where
  ready : Ready T
  C : Chart b κ D H
  low : b.energy ≤ Real.log v.resPrime.val
  dvd : v.resPrime.val ^ b.n ∣ N
  good : v.abv (discr K) = 1

namespace Taper

variable {a : Angle} {D : Band} {H : ℝ} {N : ℕ}
variable (S : Taper T a D H N)
variable (τ : Gal(K/ℚ)) {t u : ℝ}

abbrev Fits (H t u : ℝ) := 0 ≤ u ∧ u ≤ t ∧ t ≤ H

def layer (j : ℕ) (t : ℝ) := T.jet a.mid (0,emb v τ) j (S.C.rect D t)

/-- Request height t in the first jet, u in both. -/
def mixed (t u : ℝ) : BProbe L.series a.mid T.X := S.layer τ 1 t ⊔ S.layer τ 2 u

theorem stable (t u : ℝ) : (S.mixed τ t u).Stable :=
  (T.stable_jet _ _ _ _).sup (T.stable_jet _ _ _ _)

theorem mixed_le (fit : Fits H t u) : S.mixed τ t u ≤ S.layer τ 2 H :=
  sup_le
    ((T.one_le_two _ _ _).trans (T.jet_mono _ _ _
      (S.C.mono le_rfl (fit.1.trans fit.2.1) fit.2.2)))
    (T.jet_mono _ _ _ (S.C.mono le_rfl fit.1 (fit.2.1.trans fit.2.2)))

theorem wrap (fit : Fits H t u) : T.C.star v.resPrime.val (S.mixed τ t u) ≤ S.layer τ 1 u := by
  have hl : (S.C.rect D H).Low (threshold v.resPrime 0) := by
    rw [threshold_zero]
    exact fun _ hr => ((S.C.rect D H).low hr).trans S.low
  rw [T.star_p _ hl ((S.mixed_le τ fit).trans (T.jet_le _ _ _ _))]
  refine (T.C.star_anti (S.stable τ _ _) (P.eta_dvd_xi (0,emb v τ))).trans ?_
  exact T.C.star_merge rfl (T.kill_one _ (s := (0,_)) (Nat.zero_le _) _) (T.cancel ..)

theorem unit (c : 𝓞 K) (hc : v.abv (τ⁻¹ (c:K)) = 1) (t u : ℝ) :
    T.C.star (P.of c) (S.mixed τ t u) = S.mixed τ t u := by
  have he : ‖P.ev (0,emb v τ) (P.of c)‖ = 1 := by
    simpa only [P.ev_of] using (emb_norm v τ (c : K)).trans hc
  rw [mixed, layer, layer, Coeff.star_sup, T.jet_unit _ _ _ he, T.jet_unit _ _ _ he]
  all_goals first | exact Nat.zero_le _ | decide

/-! ## Literal probes -/

variable [NeZero N]

def probe (t u : ℝ) := ((S.mixed τ t u).pull T.lit).pull (down S.dvd)

/-! ## Gate supply -/

set_option maxHeartbeats 800000 in
theorem supply [Profiles] {l r : ℝ} (c : 𝓞 K)
    (hx : L.RealizesProfile W (.full a.left) ((a.leaf D).up 0 l) (τ⁻¹ • x))
    (hy : L.RealizesProfile W (.full a.right) ((a.leaf D).up 0 r) (τ⁻¹ • y))
    (fit : Fits H t u) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (gate : (t ≤ (1-a.η)/2 * (l+r) ∧ u ≤ (1-a.η)/2 * min l r) ∨
      ((v.resPrime.val : 𝓞 K) ∣ c ∧ u ≤ (1-a.η)/2 * (l+r))) :
    W.SuppliesAtCut a.cut (S.probe τ t u) (fun i w => modO N ((c • (x*y)) i w)) := by
  have ht := ((hx.untwist.1.mono a.left_le).mul (hy.untwist.1.mono a.right_le)).map (fun _ z => c*z)
  have hf := (hx.untwist.2.mul hy.untwist.2).map (fun _ z => c*z)
  refine World.supplies_pull.mpr
    ⟨World.supplies_bot.mpr (World.has_tap.mpr ⟨ht.map _, hf.map _⟩), ?_⟩
  simp only [down_modO]
  refine Frame.supply_lit (x := c • (x*y)) ht hf ?_
  have hw (s : ℝ) (hs : 0 ≤ s) :
      (S.C.rect D s).Wants (freq v κ 0) D s := by rw [freq_zero]; exact S.C.wants hs
  rcases gate with gate | gate
  · refine Frame.supply_smul (T := T) (c := a.cut) (x := x*y) (W := W) (S.stable τ t u) ?_ c
    exact World.supplies_sup.mpr
      ⟨S.ready.mul_one (Nat.zero_le _) hx hy hl hr (hw t (fit.1.trans fit.2.1)) gate.1,
       S.ready.mul_two (Nat.zero_le _) hx hy hl hr (hw u fit.1) gate.2⟩
  · refine Frame.supply_star (T := T) (c := a.cut) (x := x*y) (W := W) (a := c)
      ((S.ready.mul_one (Nat.zero_le _) hx hy hl hr
      (hw u fit.1) gate.2).mono ?_)
    exact (T.C.star_anti (S.stable τ t u) (by
      simpa using map_dvd P.of gate.1)).trans (S.wrap τ fit)

/-! ## Joint capacities -/

variable {s : Finset Gal(K/ℚ)} {d : ℝ}

omit [NeZero N] in
theorem cap_cool (fit : Fits H t u) (hd : 0 ≤ d) :
    ((S.mixed τ t u).cool d).cap = D.len * (max (t-d) 0 + max (u-d) 0) := by
  rw [mixed, cool_sup, layer, layer, T.jet_cool _ _ _ _ hd, T.jet_cool _ _ _ _ hd,
    T.cap_mixed _ (s := (0,_)) (Nat.zero_le _),
    S.C.area_cool le_rfl (fit.1.trans fit.2.1) fit.2.2 hd,
    S.C.area_cool le_rfl fit.1 (fit.2.1.trans fit.2.2) hd, mul_add]
  intro r
  rw [Strip.cool_apply _ hd, Strip.cool_apply _ hd]
  exact max_le_max le_rfl (sub_le_sub_right (S.C.mono le_rfl fit.1 fit.2.1 r) _)

def pack [Profiles] (S : Taper T a D H N) : L.TaperPack a D H N where
  jet τ t u := (S.probe τ t u).raw
  floor _ _ _ _ _ _ := floor _
  ceil τ _ _ hu h _ :=
    (((T.ceil_jet _ _ _ (S.C.wants (hu.trans h)).1).sup
      (T.ceil_jet _ _ _ ((S.C.wants hu).1.mono h))).pull (hu.trans h) _).pull (hu.trans h) _
  stable τ t u c _ _ _ :=
    (((S.stable τ t u).pull T.literal).pull (fun _ => reduce S.dvd)) (fun _ => c)
  unit τ t u c hc _ _ _ := by
    refine congrArg raw (show (S.probe τ t u).pull (mulBy c) = S.probe τ t u from ?_)
    rw [probe, down_mulBy, Frame.lit_mulBy, S.unit τ c hc]
  supply τ _ _ _ _ c _ _ hx hy hu h ht hl hr gate := S.supply τ c hx hy ⟨hu, h, ht⟩ hl hr gate
  joint hne t u _ fit hd := by
    rw [← raw_finset_sup hne, defect_up _ hd, scale_apply, Angle.mass_mid, mul_assoc]
    congr 2
    unfold probe
    rw [← pull_finset_sup, ← pull_finset_sup, cool_pull, cap_pull _ _ (surj_down S.dvd),
      cool_pull, cool_finset_sup, T.cap_lit S.C.full,
      T.additive_slots ((discr_norm v).trans S.good) (Nat.zero_le _) (by decide : 1 ≤ 2)
        le_rfl (emb v) (fun _ => S.C.rect D H),
      Finset.mul_sum]
    · exact Finset.sum_congr rfl fun τ h => S.cap_cool τ (fit τ h) hd
    · exact fun τ h => (cool_le _ _).trans (S.mixed_le τ (fit τ h))
    · exact fun _ _ _ _ h eq => False.elim (h (emb_inj v eq))
    · exact Finset.sup_le fun τ h => (cool_le _ _).trans
        ((S.mixed_le τ (fit τ h)).trans (T.jet_le _ _ _ _))

end Taper

theorem taper [Profiles] (lower : Lower K) (L : ScaledModel v κ) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) (a : Angle) (D : Band) (simple : D.hi ≤ v.resPrime.val * D.lo)
    (H : ℝ) (pos : 0 < H) (low : H * D.hi ≤ κ * Real.log v.resPrime.val)
    (N : ℕ) [NeZero N] (dvd : v.resPrime.val ^ 2 ∣ N) : Nonempty (L.TaperPack a D H N) := by
  obtain ⟨P, av⟩ := lower v
  -- A single low-energy layer needs no binomial divisibility. Use precision p² directly.
  let b : Budget v.resPrime :=
    ⟨Real.log v.resPrime.val, log_prime_pos _, 0, 2, le_rfl, 1, by decide, by simp, by simp⟩
  obtain ⟨T, h⟩ := av L hk b
  have room : need κ D H ≤ b.energy := by rwa [need, mul_assoc, inv_mul_le_iff₀ hk, mul_comm D.hi]
  exact ⟨Taper.pack (T := T) ⟨⟨hk, h⟩, ⟨hk, simple, pos.le, room⟩, le_rfl, dvd, hu⟩⟩

end OAI.NumberTheory.Beal.Jets
