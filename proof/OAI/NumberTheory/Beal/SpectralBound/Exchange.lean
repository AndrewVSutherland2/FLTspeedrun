module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.SpectralBound.GlobalEstimate

import OAI.NumberTheory.Beal.JetBounds.MarkerReadings
import OAI.NumberTheory.Beal.Packet.Bounds
import OAI.NumberTheory.Beal.Packet.Laws
import OAI.NumberTheory.Beal.ProbeCalculus.ProbeShift
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies
import OAI.NumberTheory.Beal.ProbeCalculus.TapMatrix
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
import OAI.NumberTheory.Beal.Profile.Existence

@[expose] public noncomputable section

/-!
Real-valued cost increments, for ease of adding up deterministic bounds.
See `OAI.NumberTheory.Beal.WindowPrice.Standard`.
-/

namespace OAI.NumberTheory.Beal.SpectralBound

section

open ProbeCalculus WindowPrice Cone Filter Profile

section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}

def Afford (R B : Read L A) (d : ℝ) : Prop := R.UB B (Asymptotic.const u d)

namespace Afford

variable {R R' B B' : Read L A} {d d' : ℝ}

theorem mono (h : Afford R B d) (hr : R' ≤ R) (hb : B ≤ B') : Afford R' B' d := Read.UB.mono h hr hb

theorem weaken (h : Afford R B d) (hle : d ≤ d') : Afford R B d' :=
  Read.UB.weaken h (Asymptotic.const_le.mpr hle)

theorem trans (h : Afford R B d) (h' : Afford B B' d') : Afford R B' (d+d') := by
  simpa only [Afford, map_add] using Read.UB.trans h h'

theorem attach (h : Afford R B d) : Afford (R ⊔ B) B d :=
  (Read.UB.sup_right h B).mono le_rfl (sup_le le_rfl le_rfl)

variable {J : Type*} [Fintype J] {f : J → Read L A}

theorem sum {c : J → ℝ} (h : ∀ j, Afford (f j) B (c j)) :
    Afford (Finset.univ.sup f) B (∑ j, c j) := by
  rw [Afford, map_sum]
  exact (Read.ub_finset_sup (fun j _ => h j)).mono le_rfl (Finset.sup_le (fun _ _ => le_rfl))

theorem many (h : ∀ j, Afford (f j) B d) : Afford (Finset.univ.sup f) B (Fintype.card J * d) := by
  simpa using sum h

/-- A saving on one read among many. -/
theorem one {a : ℝ} (h : ∀ j, Afford (f j) B d) (h' : ∃ j, Afford (f j) B (d - a)) :
    Afford (Finset.univ.sup f) B (Fintype.card J * d - a) := by
  classical
  obtain ⟨j,hj⟩ := h'
  have hs := sum (B := B) (f := f) (c := fun i => d - if i = j then a else 0) (by
    intro i
    split
    · exact ‹i = j› ▸ hj
    · simpa using h i)
  simpa [Finset.sum_sub_distrib] using hs

variable {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {I : Sector} {g : ∀ i, X i → Y i}

/-- Paying probe defect over an already supplied probe. -/
theorem read (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P Q : Probe L I Y) (hle : P.defect Q ≤ Asymptotic.const u d)
    (hq : ∀ (W : World L) (x : W.Val X), W.Sees B x → W.Has Q (fun i w => g i (x i w))) :
    Afford (P.read g) B d :=
  ((Probe.read_ub hg P Q).mono le_rfl <| Read.le_iff.mpr fun W x hx =>
    (World.sees_read hg).mpr ⟨hx.assigns,hq W x hx⟩).weaken hle

theorem base (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P : Probe L I Y) (hp : Probe.tap 0 ≤ P) (hc : P.cap 0 = Asymptotic.const u d) :
    Afford (A := A) (P.read g) ⊥ d := by
  simpa only [Afford, ← hc, ← Probe.defect_tap_right hp] using Probe.read_ub_bot hg P

end Afford

end

open NumberField OAI.NumberTheory.Transcendence.Arith MeasureTheory

/-- Saving a profile's integral on a window. -/
theorem Afford.win {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {L : ScaledModel v κ} [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (w : Win K A) (D : Band) {h : ℝ} (hh : 0 ≤ h) {B : Read L.series (fun _ => A)}
    {g : ℝ → ℝ} (hg : Window 0 g) (hle : ∀ r, 0 < r → g r ≤ D.up 0 h r)
    (hs : ∀ (W : World L.series) x, W.Sees B x →
      L.RealizesProfile W w.cut g (fun i ω => w.x (x i ω))) :
    Afford (w.read L D h 0) B (w.cut.J.mass * (D.len * h - ∫ r, g r ∂logHaar)) := by
  rw [Win.read, Band.lid_zero]
  refine read w.glob_typed _ (L.view w.cut Shape.id 0 g) ?_ (fun W x hx => (hs W x hx).has)
  have hc := L.view_cap_up (c := w.cut) (a := 0) (t := h) D
  rw [up_zero, max_eq_right hh, sub_zero, Probe.cap_zero] at hc
  rw [Probe.defect_of_ge (L.view_mono hg.toRadial (D.window_up ..).toRadial hle),
    hc, ← Probe.cap_zero, L.view_cap_zero hg, Shape.card_id, Nat.cast_one, one_mul,
    ← map_sub, mul_assoc, ← mul_sub]

end

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

section

theorem Scene.flagH_mem (z : Scene s) (i : Coord) : flagH s z.U z.t v i ∈ Set.Icc 0 z.U :=
  Act.mix_h_mem s v (sub_nonneg.mpr (z.flag_lt v).le) (z.flag_add_lt v).le (.inl i)

open Matrix

variable {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

def Tapped (W : World L.series) (c : Cut) (d : ℝ) (m : ℕ) {J : Type}
    (x : W.Val (fun _ => J → 𝓞 K)) : Prop := ∀ i, W.HasTapMod c d m (fun n w => x n w i)

def Flagged (W : World L.series) (z : Scene s) (c : Cut) (d : ℝ)
    (x : W.Val (fun _ => Coord → 𝓞 K)) : Prop :=
  ∀ i, W.HasTapMod c (d + flagH s z.U z.t v i) 0
    (fun n w => (cipherFlag s v *ᵥ x n w) i)

variable {z : Scene s} {c : Cut} {d : ℝ} {m : ℕ}

section

variable {x y : W.Val (fun _ => Coord → 𝓞 K)}

theorem Tapped.left (h : Tapped W c d m (x+y)) (hy : Tapped W c d m y) : Tapped W c d m x := by
  rw [← add_sub_cancel_right x y]
  exact fun i => (h i).sub (hy i)

theorem Flagged.left (h : Flagged W z c d (x+y)) (hy : Flagged W z c d y) : Flagged W z c d x := by
  rw [← add_sub_cancel_right x y]
  intro i
  simp only [Pi.sub_apply, mulVec_sub]
  exact (h i).sub (hy i)

theorem Flagged.basal (h : Flagged W z c d x) : Tapped W c d 0 x :=
  (World.hasTapMod_mulVec_iff (cipherFlag_unit s v)).mp
    (fun i => (h i).mono (le_add_of_nonneg_right (z.flagH_mem i).1))

theorem flagged_iff :
    Flagged W z c d x ↔
      (∀ i, W.HasTapMod c (d + z.U) 0 (fun n w => cipherVal s (x n w) i)) ∧
        (∀ i, W.HasTapMod c (d + flagH s z.U z.t v (.inr i)) 0
          (fun n w => flagVal s v (x n w) i)) := by
  simp only [Flagged, cipherFlag_mulVec, Sum.forall]
  rfl

theorem flagged_of_at (ht : W.Typed c.I x) (hf : W.At 0 x)
    {H : ℝ} (ha : W.At (up H) x) (hle : d + z.U ≤ H) : Flagged W z c d x := by
  intro i
  let f := fun p => (cipherFlag s v *ᵥ p) i
  exact World.hasTapMod_of_at (ht.map (fun _ => f)) (hf.map (fun _ => f))
    (ha.map (fun _ => f)) (fun _ _ => by
      simpa using (add_le_add_right (z.flagH_mem (v := v) i).2 d).trans hle)

end

variable {J : Type}

/-- Coordinatewise reduction. -/
def residue (m : ℕ) : (J → 𝓞 K) →+ (J → ModO K m) where
  toFun x i := modO m (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem Tapped.dvd {x : W.Val (fun _ => J → 𝓞 K)} (h : Tapped W c d 0 x) :
    Tapped W c d m x := fun i => (h i).dvd (dvd_zero _)

variable [NeZero m]

theorem tapped_iff [Finite J] {x : W.Val (fun _ => J → 𝓞 K)} (ht : W.Typed c.I x) (hf : W.At 0 x) :
    Tapped W c d m x ↔ W.Has (Probe.mask (I := c.I) c.J 0 (up d))
      (fun n w => residue m (x n w)) := by
  rw [World.has_mask_pi c.le]
  exact forall_congr' fun i => World.hasTapMod_iff_mod
    (ht.map (fun _ a => a i)) (hf.map (fun _ a => a i))

section

variable {x y : W.Val (fun _ => Coord → 𝓞 K)} {hk : 0 < κ}

/-- Portal probe on y, from flagging x+y, feeding x, tapping y basally. -/
theorem Flagged.flagOverlap (P : L.FlagOverlap hk s c d z.t z.U (z.loss v) m)
    (h : Flagged W z c d (x + y)) (hy : Tapped W c d 0 y)
    (feed : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ hk⟩ (d+z.U)
      (fun n w => x n w (.inl (s.slot τ)))) :
    W.Has (P.probe.focus c.I 0) (fun n w => residue m (y n w)) := by
  suffices hp : W.Has (P.probe.focus c.I 0) (fun n w => residue m ((x + y) n w)) by
    rw [← add_sub_cancel_left x y]
    simp only [Pi.sub_apply, map_sub]
    exact hp.sub (P.by_marker (fun i n w => x n w i) (h.basal.left hy) feed)
  obtain ⟨hc,hf⟩ := flagged_iff.mp h
  refine P.by_taps (fun i n w => (x+y) n w i) h.basal ?_ ?_ ?_
  · exact fun i => (hc i).congr (.of_forall fun n => funext fun w => by
      simp only [cipherVal, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply])
  all_goals
    first | apply (hf 0).congr | apply (hf 1).congr
    exact .of_forall fun n => funext fun w => by
      simp only [flagVal, Finset.sum_apply, Pi.smul_apply]

end

end

namespace Eval

variable {L : ScaledModel v S.κ} {W : World L.series}
  {x y : W.Val (fun _ => S.P.Assign)} {z : Scene s} {m : ℕ} {H : ℝ}

def X (W : World L.series) (j : A × Fin q) (x : W.Val (fun _ => S.P.Assign)) :
    W.Val (fun _ => Coord → 𝓞 K) := fun n w => S.X j (x n w)

def Z (W : World L.series) (j : A × Fin q) (x : W.Val (fun _ => S.P.Assign)) :
    W.Val (fun _ => Coord → 𝓞 K) := fun n w => S.Z j (x n w)

open Calibration.State (archive flagTest mixTest)

theorem sees_archive :
    W.Sees (S.archive.read L) x ↔
      W.Sees (S.oldMarks.read L) x ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (X W j x)) ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (Z W j x)) := by
  rw [archive, Test.read_add, World.sees_sup, State.sees_taps]
  refine and_congr_right fun hx => ?_
  rw [and_iff_right hx.assigns, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [Sum.forall]
  simp only [State.resp_idle]
  simp only [Act.idle, add_zero]
  rfl

theorem sees_idle_reserve (hx : W.Assigns (fun _ => S.P.env) x) :
    W.Sees ((S.reserve .idle m H).read L) x ↔
      ∀ j, Tapped W S.P.angle.cut H m (X W j x) ∧ Tapped W S.P.angle.cut H m (Z W j x) := by
  rw [State.sees_reserve, and_iff_right hx]
  refine forall_congr' fun j => ?_
  rw [Sum.forall]
  simp only [State.resp_idle]
  rfl

theorem sees_mix :
    W.Sees ((S.mixTest z.U z.t v).read L) x ↔
      W.Sees (S.oldMarks.read L) x ∧ W.Sees (S.newMarks.read L) x ∧
      (∀ j, Flagged W z S.P.angle.cut (S.d j.1) (X W j x + Z W j x)) ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (Z W j x)) := by
  rw [mixTest, State.marks, add_assoc, Test.read_add, World.sees_sup]
  refine and_congr_right fun hx => ?_
  rw [Test.read_add, World.sees_sup, State.sees_taps, and_iff_right hx.assigns]
  refine and_congr_right fun _ => ?_
  rw [← forall_and]
  refine forall_congr' fun j => ?_
  rw [Sum.forall]
  simp only [State.resp_mix, ← cipherFlag_mulVec]
  simp only [Act.mix, Sum.elim_inl, Sum.elim_inr, add_zero]
  rfl

theorem sees_flag :
    W.Sees ((S.flagTest z.U z.t v).read L) x ↔
      W.Sees (S.oldMarks.read L) x ∧ W.Sees (S.newMarks.read L) x ∧
      (∀ j, Flagged W z S.P.angle.cut (S.d j.1) (X W j x)) ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (Z W j x)) := by
  rw [flagTest, State.neutralTest, add_assoc, State.lockTest, add_right_comm _ (∑ _, _) _,
    S.flagTaps_eq z.U, State.marks, add_assoc, Test.read_add, World.sees_sup]
  refine and_congr_right fun hx => ?_
  simp only [Test.read_add, World.sees_sup, Test.read_sum, World.sees_finset_sup,
    State.sees_ask, hx.assigns, true_and, Finset.mem_univ, forall_true_left,
    flagged_iff, forall_and]
  rfl

/-- Splicing recovers archive. -/
theorem archive_unswap (hx : W.Assigns (fun _ => S.P.env) x)
    (h₁ : W.Sees (S.archive.read L) (fun n w => S.splice (x n w) (y n w)))
    (h₂ : W.Sees (S.archive.read L) (fun n w => S.splice (y n w) (x n w))) :
    W.Sees (S.archive.read L) x := by
  rw [sees_archive, State.oldMarks, Packet.sees_markers] at h₁ h₂ ⊢
  refine ⟨⟨hx,?_⟩, h₁.2.1, h₂.2.2⟩
  rintro ⟨a,i|i⟩
  · exact h₁.1.2 (a,.inl i)
  · exact h₂.1.2 (a,.inr i)

theorem new_unswap (hx : W.Assigns (fun _ => S.P.env) x)
    (h : W.Sees (S.newMarks.read L) (fun n w => S.splice (x n w) (y n w))) :
    W.Sees (S.newMarks.read L) x := by
  simp only [State.newMarks_eq_sum, Test.read_sum, World.sees_finset_sup, Packet.sees_marker] at h ⊢
  exact ⟨hx, fun a ha => ⟨hx, fun τ ht => ⟨hx, ((h.2 a ha).2 τ ht).2⟩⟩⟩

/-- Current markers give feeds on primed X packets. Works also at any
changed depth (used in neutral substitution). -/
theorem feeds_scaled {r t : ℝ} (h : W.Sees ((S.newMarks.scale r).read L) x)
    (j : A × Fin q) (le : 4*t ≤ r*S.top) (τ : Gal(K/ℚ)) :
    L.Feeds W S.P.angle.cut ⟨τ,S.band⟩ t
      (fun n w => S.X j (x n w) (.inl (s.slot τ))) := by
  simp only [State.newMarks_eq_sum, map_sum, Packet.scale_marker, Test.read_sum,
    World.sees_finset_sup, Packet.sees_marker] at h
  unfold State.X State.primed
  refine ScaledModel.Feeds.pointwise_sum fun a _ => ?_
  exact (S.P.feeds_out x (a,.inl (.inl (s.slot τ))) le
    (((h.2 a (Finset.mem_univ _)).2 τ (Finset.mem_univ _)).2) _).smul _

theorem archive_of_mix (h : W.Sees ((S.mixTest z.U z.t v).read L) x) :
    W.Sees (S.archive.read L) x := by
  have mix := sees_mix.mp h
  have taps := mix.2.2
  exact sees_archive.mpr ⟨mix.1, fun j => (taps.1 j).basal.left (taps.2 j), taps.2⟩

set_option maxHeartbeats 800000 in
theorem flag_unswap (hr : Ready z S m H) (hx : W.Assigns (fun _ => S.P.env) x)
    (hy : W.Assigns (fun _ => S.P.env) y)
    (h₁ : W.Sees ((S.mixTest z.U z.t v).read L) (fun n w => S.splice (x n w) (y n w)))
    (h₂ : W.Sees (S.archive.read L) (fun n w => S.splice (y n w) (x n w))) (ha : W.At (up H) y) :
    W.Sees ((S.flagTest z.U z.t v).read L) x := by
  have archive := (sees_archive (S := S) (W := W) (x := x)).mp
    (archive_unswap (y := y) hx (archive_of_mix (z := z) (S := S) h₁) h₂)
  have mix := (sees_mix (S := S) (z := z) (W := W)).mp h₁
  refine (sees_flag (S := S) (z := z) (W := W)).mpr
    ⟨archive.1, new_unswap (y := y) hx mix.2.1, fun j => ?_, archive.2.2⟩
  have hj : Flagged W z S.P.angle.cut (S.d j.1) (Z W j y) :=
    flagged_of_at (W := W) (z := z) (c := S.P.angle.cut) (H := H) (x := Z W j y)
      (hy.typed (.of_forall fun _ => S.P.typed (S.Z j))) (hy.zero.map (fun _ => S.Z j))
      (ha.map (fun _ => S.Z j)) (hr.ceil _)
  exact (mix.2.2.1 j).left hj

end Eval

namespace Eval
open Real

variable {L : ScaledModel v S.κ} {W : World L.series}
  {x y : W.Val (fun _ => S.P.Assign)} {z : Scene s} {m : ℕ} [NeZero m] {H : ℝ}

/-- Probe on reduced coordinate tuples, on the middle sector. -/
abbrev Middle (L : ScaledModel v S.κ) (m : ℕ) [NeZero m] :=
  Probe L.series S.P.angle.mid (fun _ => Coord → ModO K m)

def peek (Q : Middle L m) (f : S.P.Assign → Coord → 𝓞 K) : Read L.series (fun _ => S.P.env) :=
  (Q.focus S.P.angle.all 0).read (fun _ x => residue m (f x))

theorem sees_peek (Q : Middle L m) (f : S.P.Assign → Coord → 𝓞 K) :
    W.Sees (peek Q f) x ↔
      W.Assigns (fun _ => S.P.env) x ∧
      W.Has (Q.focus S.P.angle.all 0) (fun n w => residue m (f (x n w))) :=
  World.sees_read (.of_forall fun _ => S.P.typed _)

theorem sees_peek_tap (hx : W.Assigns (fun _ => S.P.env) x) (f : S.P.Assign → Coord → 𝓞 K) :
    W.Sees (peek (Probe.tap (up H) : Middle L m) f) x ↔
      Tapped W S.P.angle.cut H m (fun n w => f (x n w)) := by
  rw [sees_peek, and_iff_right hx]
  exact (tapped_iff (c := S.P.angle.cut) (hx.typed (.of_forall fun _ => S.P.typed f))
    (hx.zero.map (fun _ => f))).symm

def allowance (S : State s q A) (m : ℕ) (d H : ℝ) :=
  ∑ _ : Coord,
    S.P.angle.ω * ((H - d) * (Module.finrank ℚ K * log m))

omit [Fintype A] in
/-- Coordinate-tuple version of the reserve cost computation
(cf. `OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound`). -/
private theorem cap_allowance (d H : ℝ) :
    (Probe.tap (up H) : Middle L m).cap (up d) = Asymptotic.const L.U (allowance S m d H) := by
  rw [Probe.cap, Probe.len_tap, Probe.len_tap, Asymptotic.mk_const, Asymptotic.mk_const,
    ← map_sub, Nat.card_fun, ModO.card, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow,
    Sector.dot_up, Sector.dot_up, Angle.mass_mid, Nat.card_eq_fintype_card,
    allowance, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  grind

private theorem peek_upgrade (Q : Middle L m) (hle : Q ≤ Probe.tap (up H)) {d gain : ℝ}
    (hc : Asymptotic.const L.U gain ≤ Q.cap (up d)) (f : S.P.Assign → Coord → 𝓞 K) :
    Afford (peek (Probe.tap (up H) : Middle L m) f) (peek Q f) (allowance S m d H - gain) := by
  unfold Afford peek
  refine (Probe.read_ub (.of_forall fun _ => S.P.typed _) _ _).weaken ?_
  rw [Probe.defect_focus _ _ _ S.P.angle.mid_le, Probe.defect_of_ge hle, map_sub, ← cap_allowance]
  unfold Probe.cap at *
  exact le_sub_comm.mp (by rwa [sub_sub_sub_cancel_left])

abbrev Doors (z : Scene s) (L : ScaledModel v S.κ) (m : ℕ) [NeZero m] :=
  ∀ j : A × Fin q, L.FlagOverlap S.κ_pos s S.P.angle.cut (S.d j.1) z.t z.U (z.loss v) m

variable (P : Doors z L m)

/-- Archive plus overlap probes on Z. -/
def reserveReading : Read L.series (fun _ => S.P.env) :=
  S.archive.read L ⊔ Finset.univ.sup fun j => peek (P j).probe (S.Z j)

private theorem archive_le_reserveReading : S.archive.read L ≤ reserveReading P := le_sup_left

private theorem up_X (hr : Ready z S m H) (j : A × Fin q) :
    Afford (peek (Probe.tap (up H) : Middle L m) (S.X j)) (reserveReading P)
      (allowance S m (S.d j.1) H) := by
  let d := S.d j.1
  have hle : d ≤ H := (le_add_of_nonneg_right z.U_pos.le).trans (hr.ceil _)
  rw [← sub_zero (allowance ..)]
  refine (peek_upgrade (Probe.tap (up d))
    (Probe.tap_mono (LocalModel.G.up_le hle)) (by simp [Probe.cap, d]) _).mono le_rfl ?_
  refine le_trans ?_ (archive_le_reserveReading P)
  exact Read.le_iff.mpr fun W x hx => (sees_peek_tap hx.assigns (S.X j)).mpr
    ((sees_archive.mp hx).2.1 j).dvd

private theorem up_Z (hr : Ready z S m H) (j : A × Fin q) :
    Afford (peek (Probe.tap (up H) : Middle L m) (S.Z j)) (reserveReading P)
      (allowance S m (S.d j.1) H - S.P.angle.ω * z.gain v) := by
  have hle := (P j).ceil.trans (Probe.tap_mono (b := up H) (fun _ _ => by simpa using hr.ceil j.1))
  refine (peek_upgrade (P j).probe hle ?_ (S.Z j)).mono le_rfl
    (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl))
  simpa only [Angle.cut_J, Angle.mass_mid] using! (P j).le_cap

private theorem afford_sup {R T B : Read L.series (fun _ => S.P.env)} {c d : ℝ}
    (h : Afford R B c) (k : Afford T B d) : Afford (R ⊔ T) B (c+d) := by
  unfold Afford at *
  simpa using h.sup k

theorem upgrade [Nonempty A] (hr : Ready z S m H) :
    Afford ((S.archivePlus m H).read L) (reserveReading P)
      (S.denom * (S.resCost .idle m H - z.gain v)) := by
  rw [mul_sub, ← S.sum_j_const (z.gain v), S.denom_mul_resCost, ← Finset.sum_sub_distrib]
  let both (j : A × Fin q) :=
    peek (Probe.tap (up H) : Middle L m) (S.X j) ⊔
    peek (Probe.tap (up H) : Middle L m) (S.Z j)
  have hrsv : (S.reserve .idle m H).read L ≤ Finset.univ.sup both := by
    refine Read.le_iff.mpr fun W x hx => (sees_idle_reserve hx.assigns).mpr fun j => ?_
    obtain ⟨a,b⟩ := World.sees_sup.mp ((World.sees_finset_sup.mp hx).2 j (Finset.mem_univ j))
    exact ⟨(sees_peek_tap hx.assigns _).mp a, (sees_peek_tap hx.assigns _).mp b⟩
  rw [State.archivePlus, add_comm, Test.read_add]
  refine (Afford.sum ?_).attach.mono (sup_le_sup hrsv (archive_le_reserveReading P)) le_rfl
  intro j
  rw [Fintype.sum_sum_type, add_sub_assoc]
  simp only [Act.idle, add_zero]
  exact afford_sup (up_X P hr j) (up_Z P hr j)

theorem reserveReading_unswap (hr : Ready z S m H) (hy : W.Assigns (fun _ => S.P.env) y)
    (h₁ : W.Sees ((S.mixTest z.U z.t v).read L) (fun n w => S.splice (x n w) (y n w)))
    (h₂ : W.Sees (S.archive.read L) (fun n w => S.splice (y n w) (x n w))) :
    W.Sees (reserveReading P) y := by
  refine World.sees_sup.mpr ⟨archive_unswap hy h₂ (archive_of_mix h₁),
    World.sees_finset_sup.mpr ⟨hy, fun j _ => (sees_peek _ _).mpr ⟨hy,?_⟩⟩⟩
  have mix := sees_mix.mp h₁
  have taps := mix.2.2
  refine (taps.1 j).flagOverlap (P j) (taps.2 j) ?_
  exact feeds_scaled (r := 1) (by simpa using mix.2.1) j (by rw [one_mul]; exact hr.top _)

end Eval

open Eval

variable (L : ScaledModel v S.κ) {z : Scene s} {m : ℕ} {H : ℝ}

private theorem decouple [NeZero m] (P : Doors z L m) (hr : Ready z S m H) :
    ((S.flagTest z.U z.t v).read L).cost + (reserveReading P).cost ≤
      ((S.mixTest z.U z.t v).read L).cost + (S.archive.read L).cost := by
  conv_rhs => rw [← Read.prod_cost, ← Read.cost_comap (.of_forall fun _ => S.swapZ_isIso)]
  refine Read.cost_decouple ?_ (Read.tap (up H) (fun _ => id)) ?_
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_comap (.of_forall fun _ => S.swapZ_isIso.local), World.sees_prod,
      World.sees_right]
    intro h
    exact ⟨h.1, reserveReading_unswap P (x := fun n w => (x n w).1)
      hr (World.assigns_prod.mp h.1).2 h.2.1 h.2.2⟩
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_comap (.of_forall fun _ => S.swapZ_isIso.local),
      World.sees_prod, World.sees_left, World.sees_right, World.sees_tap]
    intro h
    have assigned := World.assigns_prod.mp h.1.1
    have swapped := h.1.2
    exact ⟨h.1.1, flag_unswap hr assigned.1 assigned.2 swapped.1 swapped.2 h.2.2.2⟩

theorem exchange_lab [Nonempty A] [L.WindowLaws]
    (hz : Prepared z) (hv : v ∈ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (S.flagTest z.U z.t v) +
      S.cost L.testPrice (S.archivePlus m H) - S.resCost .idle m H + z.gain v ≤
    S.cost L.testPrice (S.mixTest z.U z.t v) + S.cost L.testPrice S.archive := by
  have : NeZero m := ⟨hr.m_pos.ne'⟩
  let P : Doors z L m := fun j =>
    (hz.flagOverlap v hv L S.κ_pos m hr.dvd S.P.angle.cut _ (hr.basal j.1)).some
  rw [show ∀ a b c : ℝ, a-b+c = a-(b-c) by intros; grobner, sub_le_iff_le_add]
  unfold State.cost
  rw [← add_div, ← add_div, div_le_iff₀' hr.denom_pos, mul_add, mul_div_cancel₀ _ hr.denom_pos.ne',
    ← Asymptotic.const_le (u := L.U)]
  simp only [map_add, L.const_testPrice]
  calc
    _ ≤ _ := add_le_add le_rfl (Read.UB.cost (upgrade P hr))
    _ ≤ _ := by rw [← add_assoc]; exact add_le_add (decouple L P hr) le_rfl

end OAI.NumberTheory.Beal.SpectralBound
