module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Jets.Place

import OAI.NumberTheory.Beal.Jets.WittScale
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies
import OAI.NumberTheory.Beal.Profile.Existence

public noncomputable section

namespace OAI.NumberTheory.Beal.Jets.Build

section

open Cone ProbeCalculus Profile Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {p : Nat.Primes} {b : Budget p}
variable {A X Y : ι → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

structure Tracks (P : Strip b → BProbe L I X) : Prop where
  ceil {t g} : g.Ceil t → (P g).Ceil t
  sup {f g h} : (∀ r, 0 < r → h r = max (f r) (g r)) → P h = P f ⊔ P g
  cool {f g t} : 0 ≤ t → (∀ r, 0 < r → g r = max 0 (f r - t)) → (P f).cool t = P g
  curved : Curved P

variable {P : Strip b → BProbe L I Y}

lemma Tracks.pull (hp : Tracks P) (f : ∀ i, X i →+ Y i) : Tracks (fun g => (P g).pull f) where
  ceil hc := (hp.ceil hc).pull hc.nonneg f
  sup hs := by rw [hp.sup hs, BProbe.pull_sup]
  cool ht hc := by rw [BProbe.cool_pull, hp.cool ht hc]
  curved := Curved.pull hp.curved f

lemma tracks_of_pull {f : ∀ i, X i →+ Y i} (hf : ∀ i, Function.Surjective (f i))
    (hp : Tracks (fun g => (P g).pull f)) : Tracks P where
  ceil {t g} hc := Probe.le_iff.mpr fun W _ hy => by
    simpa only [Function.surjInv_eq] using (BProbe.has_pull.mp
      ((BProbe.tap_map hy (fun i => Function.surjInv (hf i))).mono (hp.ceil hc))).2
  sup hs := (BProbe.pull_inj f (Eventually.of_forall hf)).mp (by
    rw [BProbe.pull_sup]
    exact hp.sup hs)
  cool ht hc := (BProbe.pull_inj f (Eventually.of_forall hf)).mp (by
    rw [← BProbe.cool_pull]
    exact hp.cool ht hc)
  curved := by
    intro t g h k hc A _ _ x
    let z := fun i (a : A i) => Function.surjInv (hf i) (x i a)
    have r : Read.Interp t (((P g).pull f).read z) (((P h).pull f).read z)
        (((P k).pull f).read z) := hp.curved hc z
    simpa only [BProbe.read_pull, z, Function.surjInv_eq] using! r

lemma tracks_finset_sup {D : Type*} (s : Finset D) {F : D → Strip b → BProbe L I X}
    (h : ∀ d, Tracks (F d)) : Tracks (fun g => s.sup (fun d => F d g)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨fun hc => BProbe.ceil_bot hc.nonneg, fun _ => (sup_idem _).symm,
      fun _ _ => BProbe.cool_bot _, by intro _ _ _ _ _ _ _ _ _; exact Read.interp_refl _ _⟩
  | @insert d s _ ih =>
    simp only [Finset.sup_insert]
    refine ⟨fun hc => ((h d).ceil hc).sup (ih.ceil hc), ?_, ?_, ?_⟩
    · intro _ _ _ hs
      rw [(h d).sup hs, ih.sup hs, sup_sup_sup_comm]
    · intro _ _ _ ht hc
      rw [BProbe.cool_sup, (h d).cool ht hc, ih.cool ht hc]
    · intro _ _ _ _ hc _ _ _ x
      simp only [BProbe.raw_sup, Probe.read_sup (Eventually.of_forall fun _ => Env.typed_atom)]
      exact ((h d).curved hc x).sup (ih.curved hc x)

end

section

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ a : ℝ} {Z : ScaledModel v κ} {b : Budget v.resPrime}

/-- Stage writable as quotient of a shape, supporting all strips. -/
structure Project (Z : ScaledModel v κ) (b : Budget v.resPrime) (a : ℝ) (S : Shape)
    {Y : Z.ι → Type} [∀ j, CommRing (Y j)] (q : ∀ j, S.X (Z.R j) →+ Y j) : Prop where
  pos : 0 < a
  surj (j) : Function.Surjective (q j)
  mul : ∃ β : Shape.Bilin S S S, ∀ j x y, q j (β.f x y) = q j x * q j y
  kills (I : Sector) (g : Strip b) (W : World Z.series) (x : W.Val (fun j => S.X (Z.R j))) :
    W.Has (Probe.tap 0 : Probe Z.series I _) x → (∀ j ω, q j (x j ω) = 0) →
    W.Has (Z.win I S 0 (fun r => g (r/a))) x

lemma radial_strip (ha : 0 < a) (g : Strip b) : Radial 0 (fun r => g (r/a)) := by
  simpa only [div_eq_inv_mul] using g.win.toRadial.dilate (inv_pos.mpr ha)

lemma energy_strip (ha : 0 < a) {g : Strip b} {E E' : ℝ}
    (hg : g.Low E) (h : a * E ≤ E') (r : ℝ) (hr : 0 < r) : r * (g (r/a) - 0) ≤ E' := by
  rw [sub_zero]
  refine le_trans ?_ h
  simpa only [← mul_assoc, mul_div_cancel₀ _ ha.ne'] using
    mul_le_mul_of_nonneg_left (hg _ (div_pos hr ha)) ha.le

open Classical in
/-- A raw probe with the bounds of `BProbe`, or zero if these fail. Keeping the
bounds out of the definition leaves no proofs in the height probes. -/
def bounded (P : Probe L I X) : BProbe L I X :=
  if h : Probe.tap 0 ≤ P ∧ ∃ r : ℝ, P.len ≤ Asymptotic.const u r then ⟨P, h.1, h.2⟩ else ⊥

lemma bounded_raw {P : Probe L I X} {r : ℝ} (h : Probe.tap 0 ≤ P)
    (hr : P.len ≤ Asymptotic.const u r) : (bounded P).raw = P :=
  congrArg BProbe.raw (dite_eq_left (c := _ ∧ ∃ r : ℝ, P.len ≤ Asymptotic.const u r) ⟨h, r, hr⟩)

/-- The descended height probe. -/
def heights (Z : ScaledModel v κ) (a : ℝ) (S : Shape) {Y : Z.ι → Type} [∀ j, CommRing (Y j)]
    [∀ j, Finite (Y j)] (q : ∀ j, S.X (Z.R j) →+ Y j) (I : Sector) (g : Strip b) :
    BProbe Z.series I Y := bounded ((Z.win I S 0 (fun r => g (r/a))).push q)

namespace Project

variable [Z.WindowLaws]
variable {I : Sector} {S : Shape}
variable {Y : Z.ι → Type} [∀ j, CommRing (Y j)] [∀ j, Finite (Y j)]
variable {q : ∀ j, S.X (Z.R j) →+ Y j} (P : Project Z b a S q)

private lemma tracks_win (ha : 0 < a) {F : Strip b → BProbe Z.series I (fun j => S.X (Z.R j))}
    (h : ∀ g, (F g).raw = Z.win I S 0 (fun r => g (r/a))) : Tracks F where
  ceil {t g} hc := by
    rw [BProbe.Ceil, h]
    exact Z.win_le_tap (radial_strip ha g) (fun _ hr => hc _ (div_pos hr ha))
  sup {f g k} hs := by
    apply BProbe.raw_injective
    rw [BProbe.raw_sup, h, h, h, Z.win_sup (radial_strip ha f) (radial_strip ha g),
      show k = f ⊔ g from Strip.ext_pos hs]
    rfl
  cool {f g t} ht hc := by
    apply BProbe.raw_injective
    have ht' : 0 + -t ≤ 0 := by simpa
    have hf := radial_strip ha f
    rw [BProbe.raw_cool _ ht, h, h, ← up_neg, Z.win_shift hf,
      ← up_zero, Z.win_raise (hf.shift _) ht']
    exact Z.win_congr ((hf.shift _).raise ht') (radial_strip ha g)
      (fun _ hr => (hc _ (div_pos hr ha)).symm)
  curved := by
    intro t f g k hc _ _ _ x
    rw [h, h, h]
    exact Z.interp_win (radial_strip ha f) (radial_strip ha g) (radial_strip ha k)
      hc.1 (fun _ hr => (hc.2 _ (div_pos hr ha)).le)
      (Eventually.of_forall fun _ => Env.typed_atom)

include P in
private lemma pull_push (I : Sector) (g : Strip b) :
    ((Z.win I S 0 (fun r => g (r/a))).push q).pull 0 q =
      Z.win I S 0 (fun r => g (r/a)) :=
  Probe.pull_push_of_kernel q P.surj
    (Z.tap_le_win_zero (radial_strip P.pos g)) (P.kills I g)

include P in
private lemma len_push (I : Sector) (g : Strip b) :
    ((Z.win I S 0 (fun r => g (r/a))).push q).len =
      BProbe.scale Z.U I (Nat.card S.D * g.area) := by
  have hf := Z.tap_le_win_zero (S := S) (I := I) (radial_strip P.pos g)
  rw [← Probe.cap_zero, ← Probe.cap_pull_of_surjective q _
    (Probe.tap_le_push P.surj hf) (Eventually.of_forall P.surj), P.pull_push]
  simp only [div_eq_inv_mul]
  have h := inv_pos.mpr P.pos
  rw [Z.win_cap_zero (g.win.dilate h), logHaar_integral_mul h,
    mul_comm _ I.mass, mul_assoc, BProbe.scale_apply, Strip.area]

local notation "H" => heights Z a S q

include P in
lemma raw_heights (I : Sector) (g : Strip b) :
    (H I g).raw = (Z.win I S 0 (fun r => g (r/a))).push q :=
  bounded_raw (Probe.tap_le_push P.surj (Z.tap_le_win_zero (radial_strip P.pos g)))
    (P.len_push I g).le

include P in
lemma cap (I : Sector) (g : Strip b) : (H I g).cap = Nat.card S.D * g.area := by
  apply BProbe.scale_inj Z.U I
  rw [BProbe.scale_cap, P.raw_heights]
  exact P.len_push I g

include P in
lemma pull (I : Sector) (g : Strip b) :
    ((H I g).pull q).raw = Z.win I S 0 (fun r => g (r/a)) := by
  rw [BProbe.raw_pull, P.raw_heights, P.pull_push]

include P in
lemma tracks (I : Sector) : Tracks (b := b) (H I) :=
  tracks_of_pull P.surj (tracks_win P.pos (P.pull I))

variable {W : World Z.series} {g : Strip b}

include P

lemma has {x : W.Val Y} :
    W.Has (H I g).raw x ↔
    ∃ x', W.Has (Z.win I S 0 (fun r => g (r/a))) x' ∧ (fun j ω => q j (x' j ω)) = x := by
  rw [P.raw_heights]
  exact World.has_push P.surj

/-- To prove a property of a reading, lift it once to the original window.
The continuation sees both the lift and its window bound. -/
private lemma use_lift {x : W.Val Y} (hx : W.Has (H I g).raw x)
    (R : W.Val Y → Prop)
    (step : ∀ y, W.Has (Z.win I S 0 (fun r => g (r/a))) y →
      R (fun j ω => q j (y j ω))) : R x := by
  obtain ⟨y,hy,rfl⟩ := P.has.mp hx
  exact step y hy

lemma has_focus (c : Cut) (g : Strip b) (x : W.Val (fun j => S.X (Z.R j))) :
    W.Has (Z.view c S 0 (fun r => g (r/a))) x ↔
      W.Has (Probe.tap 0 : Probe Z.series c.I _) x ∧
      W.Has ((H c.J g).raw.focus c.I 0) (fun j ω => q j (x j ω)) := by
  rw [ScaledModel.view, up_zero, ← P.pull, BProbe.raw_pull, ← Probe.pull_focus _ _ _ c.le,
    World.has_pull]

lemma has_mul (z : ∀ j, Y j) {x : W.Val Y} (hx : W.Has (H I g).raw x) :
    W.Has (H I g).raw (fun j ω => z j * x j ω) := by
  obtain ⟨β,hβ⟩ := P.mul
  choose t ht using fun j => P.surj j (z j)
  refine P.use_lift hx (fun x => W.Has (H I g).raw (fun j ω => z j * x j ω))
    fun x hx' => ?_
  have hy := (World.has_pull.mp
    (hx'.mono (Z.win_pull_bilin_le (radial_strip P.pos g) β t))).2
  exact P.has.mpr ⟨_,hy,funext fun j => funext fun _ => by rw [hβ, ht]⟩

lemma gate (d : Angle) {f g h : Strip b} (he : Strip.Gate d f g h)
    {x y : W.Val Y} (hx : W.Has (H d.left f).raw x)
    (hy : W.Has (H d.right g).raw y) :
    W.Has ((H d.mid h).raw.focus d.all 0) (x * y) := by
  have he' : EnergyLe d.left d.right d.mid f g h := by
    intro s hs t ht u hu _ _ _ _ _ hr ha hv
    obtain ⟨h₁,h₂⟩ := d.radii hs ht hu hr.le ha hv
    exact he hr ha h₁ h₂
  obtain ⟨β,hβ⟩ := P.mul
  let target := (H d.mid h).raw.focus d.all 0
  refine P.use_lift hx (fun x => W.Has target (x * y)) fun x' hx' => ?_
  refine P.use_lift hy (fun y => W.Has target ((fun j ω => q j (x' j ω)) * y))
    fun y' hy' => ?_
  have hz := Z.has_view_bilin (c := ⟨d.all,d.mid,d.mid_le⟩)
    (radial_strip P.pos f) (radial_strip P.pos g) (radial_strip P.pos h)
    d.left_le d.right_le
    (by simpa only [div_eq_inv_mul] using he'.dilate (inv_pos.mpr P.pos))
    β hx' hy'
  exact ((P.has_focus _ _ _).mp hz).2.congr (Eventually.of_forall fun _ => funext fun _ => hβ ..)

end Project

end

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter
open OAI.NumberTheory.ABC.Witt
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
variable {k s : ℕ}

section

local notation "p" => v.resPrime.val

private lemma enough (hs : s ≤ b.shifts) : (p:ℝ)^s * b.energy ≤ b.n * Real.log p := by
  obtain ⟨d,hd,h,_⟩ := b.enough
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (prime_gt _).le hs) b.pos.le).trans (h.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (log_prime_pos _).le))

/-- The heights at the ghost stage. -/
abbrev highs (s : ℕ) (I : Sector) (g : Strip b) : BProbe Z.series I (Q Z b) :=
  heights Z (κ * p^s) .id (fun _ => (Red.mk (p^b.n)).toAddMonoidHom) I g

/-- The heights of the main frame. -/
abbrev deeps (k : ℕ) (I : Sector) (g : Strip b) : BProbe Z.series I (T Z k) :=
  heights Z (κ / p^(2*b.n)) (W.shape p k) (fun _ => (W.map (Red.mk p)).toAddMonoidHom) I g

include hκ

/-- The ghost stage looks at higher frequencies than the main stage. -/
lemma high (hs : s ≤ b.shifts) :
    Project Z b (κ * p^s) .id (Y := Q Z b) (fun _ => (Red.mk (p^b.n)).toAddMonoidHom) := by
  have ha : 0 < κ * p^s := mul_pos hκ (pow_pos (one_pos.trans (prime_gt _)) _)
  refine ⟨ha, fun _ => Red.surj _, ⟨Shape.mul, fun _ _ _ => map_mul (Red.mk _) ..⟩, ?_⟩
  intro I g W x hx hk
  rw [← Z.view_full]
  exact Z.has_view_scalar_kernel (radial_strip ha g)
    (energy_strip ha (fun _ => g.low)
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (enough b hs) hκ.le))
    (by rwa [up_zero]) hk

private lemma low_enough (hk : k ≤ b.n) : κ / p^(2*b.n) * b.energy ≤ κ * (Real.log p / p^k) := by
  have he : b.energy ≤ b.n * Real.log p := by simpa using enough b (Nat.zero_le _)
  have hn : (b.n:ℝ) ≤ (p:ℝ)^b.n := by exact_mod_cast (Nat.lt_pow_self v.resPrime.prop.one_lt).le
  have hp := prime_gt v.resPrime
  have hp' := one_pos.trans hp
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hκ.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), two_mul, pow_add]
  calc
    _ ≤ ((p:ℝ)^b.n * Real.log p) * p^b.n := by
      have hp1 := hp.le
      have := log_prime_pos v.resPrime
      gcongr
      exact he.trans (by gcongr)
    _ = _ := by rw [mul_comm _ (Real.log _), mul_assoc]

/-- Before coefficient extension: main frame at an intermediate precision k. -/
lemma deep (hk : k ≤ b.n) :
    Project Z b (κ / p^(2*b.n)) (W.shape p k) (Y := T Z k)
      (fun _ => (W.map (Red.mk p)).toAddMonoidHom) := by
  have ha : 0 < κ / p^(2*b.n) := div_pos hκ (pow_pos (one_pos.trans (prime_gt _)) _)
  refine ⟨ha, fun _ => W.map_surj _ (Red.surj _),
    ⟨W.mul_op p k, fun _ _ _ => map_mul (W.map _) ..⟩, ?_⟩
  intro I g Ω x hx hz
  rw [← Z.view_full]
  exact Z.has_view_witt_kernel (radial_strip ha g)
    (energy_strip ha (fun _ => g.low) (low_enough hκ b hk))
    (by rwa [up_zero]) hz

/-- The base probe. -/
local notation "base" => deeps Z b b.n

variable {I : Sector} {Ω : World Z.series}

/-- A main reading supplies a ghost reading. Lift to raw Witt vectors with
enough slots, then apply the homogeneous ghost map. -/
lemma has_late (hs : s ≤ b.shifts) (g : Strip b) {x} (hx : Ω.Has (base I g).raw x) :
    Ω.Has (highs Z b s I g).raw (fun j ω => late Z b s j (x j ω)) := by
  refine (deep Z hκ b le_rfl).use_lift hx
    (fun x => Ω.Has (highs Z b s I g).raw
      (fun j ω => late Z b s j (x j ω))) fun y hy => ?_
  have hw : Window 0 (fun r => g (r / (κ / p^(2*b.n)))) := by
    simpa only [div_eq_inv_mul] using g.win.dilate (inv_pos.mpr (deep Z hκ b le_rfl).pos)
  rw [← Z.view_full] at hy
  obtain ⟨z,hz,rfl⟩ := Z.has_trunc_lift hw.toRadial hw.logIntegrable hy
    (show b.n ≤ 2*b.n+s+1 by
      rw [two_mul]
      exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  refine (high Z hκ b hs).has.mpr
    ⟨fun j ω => W.ghost (z j ω), ?_, funext fun _ => funext fun _ => (W.late_trunc ..).symm⟩
  rw [← Z.view_full]
  apply Z.has_view_ghost (radial_strip (high Z hκ b hs).pos g)
  have hp := one_pos.trans (prime_gt v.resPrime)
  have e (r : ℝ) : (p:ℝ)^(2*b.n+s) * r / (κ * p^s) = r / (κ / p^(2*b.n)) := by
    rw [pow_add, mul_right_comm, mul_div_mul_right _ _ (pow_ne_zero _ hp.ne'),
      mul_comm, div_div_eq_mul_div]
  simpa only [Nat.cast_pow, e]

lemma base_teich (I : Sector) {z : ℂ_[p]} (hz : ‖z‖ ≤ 1) (hne : z ≠ 0) {f g : Strip b}
    (hg : ∀ r, 0 < r → g r = max 0 (f r - p^(2*b.n) * (-Real.log ‖z‖) / r)) :
    (base I f).pull (fun j => .mulLeft (W.teich (Red.mk p (Z.sec b.n z j)))) =
      base I g := by
  let M := deep Z hκ b le_rfl
  apply (BProbe.pull_inj _ (Eventually.of_forall M.surj)).mp
  rw [BProbe.pull_pull]
  have e := BProbe.pull_pull (base I f)
    (fun _ => (W.map (Red.mk p)).toAddMonoidHom)
    (fun j => .mulLeft (W.teich (Z.sec b.n z j)))
  refine ((BProbe.pull_congr _ ?_).trans e.symm).trans ?_
  · exact Eventually.of_forall fun j x => by simp
  apply BProbe.raw_injective
  rw [BProbe.raw_pull, M.pull, M.pull, ← Z.view_full]
  have hf := radial_strip M.pos f
  rw [← up_zero]
  refine (ScaledModel.view_pull_scale hf (Z.val_sec b.n hz hne)).trans ?_
  rw [Z.view_full]
  apply Z.win_congr
    (hf.tilt (mul_nonneg hκ.le (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hz))))
    (radial_strip M.pos g)
  intro r hr
  rw [hg _ (div_pos hr M.pos)]
  congr 2
  have hp := one_pos.trans (prime_gt v.resPrime)
  rw [div_div_eq_mul_div, mul_right_comm _ _ (κ / _),
    mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]

end

section

local notation "p" => v.resPrime.val

variable {I : Sector} {Ω : World Z.series}
variable {D : Band} {t : ℝ}

omit [Z.WindowLaws] in
private lemma small_int (i : Z.I) (z : ℤ) : (Z.lab i).av z < 1 ↔ (z : ZMod p) = 0 := by
  rw [← map_intCast Z.emb, Z.av_emb, ← v.norm_embedding, map_intCast,
    ← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    ← Real.one_rpow (Z.t i), Real.rpow_lt_rpow_iff (norm_nonneg _) zero_le_one (Z.t_pos i),
    Padic.norm_intCast_lt_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Reading a period taps a literal digit. -/
private lemma digit (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t) {a : ℝ} (ha : 0 < a)
    (x : Ω.Val (fun _ => ZMod p))
    (hx : Ω.Has (Z.win I .id 0 (fun r => g (r/a))) (fun j ω => (x j ω).val)) : Ω.At (up t) x := by
  have hi := D.isBand.dilate (inv_pos.mpr ha)
  refine Z.at_of_win hi ⟨1, one_pos, (pow_one _).symm⟩
    ((D.covers (prime_gt _) hD.ge).dilate (inv_pos.mpr ha))
    (fun _ c => c.val) (Eventually.of_forall fun i => ⟨?_,?_,?_⟩) (I := I) ?_
  · exact fun _ => natCast_mem _ _
  · intro c
    simpa [ZMod.pow_card] using small_int Z i ((c.val:ℤ)^p - c.val)
  · intro c d hne
    refine le_antisymm ((Z.lab i).av_le_one
      (sub_mem (natCast_mem _ _) (natCast_mem _ _))) (not_lt.mp ?_)
    simpa [hne, sub_eq_zero] using small_int Z i ((c.val:ℤ) - d.val)
  · rw [← Z.win_congr (radial_strip ha g) (hi.window_rise 0 t).toRadial
      (fun r hr => by rw [hg.2 _ (div_pos hr ha), div_eq_inv_mul]; rfl)]
    simpa only [ScaledModel.red, LocalModel.red_natCast]

omit [Z.WindowLaws] in
private lemma final_eq (k : ℕ) (j : Z.ι) (x : ℕ) :
    W.map (Red.mk p) (W.final (x : Z.R j)) =
      (p : T Z (k+1) j)^k * (x : T Z (k+1) j) := by
  rw [W.map_final, map_natCast, W.p_pow_final Red.cast_self, mul_comm]
  simpa using map_nsmul (W.final («p» := p) (n := k)) x (1 : Red p (Z.R j))

include hκ

private lemma deep_trunc (hk : k+1 ≤ b.n) (g : Strip b) (x : Ω.Val (fun _ => ℕ))
    (hx : Ω.Has (deeps Z b (k+1) I g).raw (fun j ω => (x j ω : T Z (k+1) j))) :
    Ω.Has (deeps Z b k I g).raw
      (fun j ω => (x j ω : T Z k j)) := by
  refine ((deep Z hκ b hk).has.mp hx).elim fun y h => ?_
  have hy := h.1
  rw [← Z.view_full] at hy
  have hz := hy.mono
    (Z.view_pull_trunc_le («p» := p) (c := .full I) (radial_strip (deep Z hκ b hk).pos g) k.le_succ)
  have hz := (World.has_pull.mp hz).2
  rw [Z.view_full] at hz
  refine (deep Z hκ b (k.le_succ.trans hk)).has.mpr ⟨_,hz,funext fun j => funext fun ω => ?_⟩
  exact (congrArg (W.trunc k.le_succ) (congrFun (congrFun h.2 j) ω)).trans (map_natCast ..)

private lemma deep_at (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (x : Ω.Val (fun _ => ℕ)) (ht : Ω.Typed I x) (ha : Ω.At 0 x) (hk : k ≤ b.n)
    (hx : Ω.Has (deeps Z b k I g).raw (fun j ω => (x j ω : T Z k j))) :
    Ω.At (up t) (fun j ω => x j ω % p^k) := by
  induction k with
  | zero => simpa [Nat.mod_one] using Ω.at_const (up t) (fun _ => (0:ℕ))
  | succ k ih =>
    have hy := ih (k.le_succ.trans hk) (deep_trunc Z hκ b hk g x hx)
    let d (m : ℕ) : ZMod p := ((m / p^k : ℕ) : ZMod p)
    have he (m : ℕ) : m % p^(k+1) = m % p^k + p^k * (d m).val := by
      simp [pow_succ, Nat.mod_mul, d, ZMod.val_natCast]
    simp_rw [he]
    apply hy.map₂ _ (fun _ m z => m + p^k * (z : ZMod p).val)
    let M := deep Z hκ b hk
    let a : ℝ := κ / p^(2*b.n)
    have hp := one_pos.trans (prime_gt v.resPrime)
    refine digit Z b hD hg (a := p^k*a) (mul_pos (pow_pos hp _) M.pos)
      (I := I) (fun j ω => d (x j ω)) ?_
    have e := Z.view_pull_final («p» := p) (c := .full I) (n := k) (radial_strip M.pos g)
    simp only [← div_eq_inv_mul, div_div, Z.view_full, up_zero] at e
    rw [← e, ← M.pull]
    have hd : Ω.Has (Probe.tap 0 : Probe Z.series I _) (fun j ω => ((d (x j ω)).val : Z.R j)) :=
      World.has_tap.mpr
        ⟨ht.map (fun j m => ((d m).val : Z.R j)), ha.map (fun j m => ((d m).val : Z.R j))⟩
    refine World.has_pull.mpr ⟨hd, BProbe.has_pull.mpr ⟨BProbe.tap_map hd _, ?_⟩⟩
    refine (hx.sub ((World.has_tap.mpr
      ⟨(ht.map (fun _ m => m % p^k)).map _, hy.map (fun j m => (m:T Z (k+1) j))⟩).mono
      (((deep Z hκ b hk).tracks I).ceil hg.ceil))).congr ?_
    refine Eventually.of_forall fun j => funext fun ω => ?_
    have h : ((x j ω % p^(k+1) : ℕ) : T Z (k+1) j) = x j ω := by
      simpa only [Nat.cast_add, t_cast Z (k+1) j, Nat.cast_mul, zero_mul, add_zero] using
        congrArg (Nat.cast (R := T Z (k+1) j)) (Nat.mod_add_div (x j ω) (p^(k+1)))
    rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h
    exact (sub_eq_iff_eq_add'.mpr h.symm).trans (final_eq Z k j _).symm

lemma base_at (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (f : ∀ j, ZMod (p^b.n) →+* T Z b.n j) (x : Ω.Val (fun _ => ZMod (p^b.n)))
    (ht : Ω.Typed I x) (ha : Ω.At 0 x)
    (hx : Ω.Has (deeps Z b b.n I g).raw (fun j ω => f j (x j ω))) :
    Ω.At (up t) x := by
  have hm (j) (z : ZMod (p^b.n)) : f j z = z.val := by simpa using map_natCast (f j) z.val
  simp only [hm] at hx
  have h := deep_at Z hκ b hD hg _ (ht.map (fun _ => ZMod.val)) (ha.map _) le_rfl hx
  exact (h.map (fun _ m => (m : ZMod (p^b.n)))).congr (Eventually.of_forall fun _ =>
    funext fun _ => by rw [Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val])

/-- Ghost reading costs at least the normalized area, by comparison on
input of a literal digit. -/
lemma le_cap_high (hs : s ≤ b.shifts) (I : Sector)
    (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t) (f : ∀ j, X Z b j →+* Q Z b j) :
    g.area ≤ ((highs Z b s I g).pull (fun j => (f j).toAddMonoidHom)).cap := by
  have he : (BProbe.tap t : BProbe Z.series I (fun _ => ZMod p)).cap = g.area := by
    rw [BProbe.cap_tap hg.1, hg.area, hD.len, Nat.card_eq_fintype_card, ZMod.card, mul_comm]
  rw [← he, ← BProbe.scale_le Z.U I, ← BProbe.cost_read_id]
  refine (Read.cost_mono ?_).trans (BProbe.cost_read_le (fun j (z : ZMod p) => (z.val : X Z b j)) _)
  refine Read.le_iff.mpr fun W x => ?_
  rw [BProbe.sees_read, BProbe.sees_read]
  rintro ⟨hw, hx⟩
  obtain ⟨ht, ha⟩ := World.assigns_atom.mp hw
  refine ⟨hw, ?_⟩
  let H := high Z hκ b hs
  rw [BProbe.raw_tap hg.1, World.has_tap]
  refine ⟨ht, digit Z b hD hg H.pos (I := I) x ?_⟩
  rw [← H.pull, BProbe.has_pull]
  refine ⟨World.has_tap.mpr ⟨ht.map (fun j z => (z.val : Z.R j)),
    ha.map (fun j z => (z.val : Z.R j))⟩, ?_⟩
  exact (BProbe.has_pull.mp hx).2.congr (Eventually.of_forall fun j => funext fun ω =>
    (map_natCast (f j) _).trans (map_natCast (Red.mk _) _).symm)

end

local notation "p" => v.resPrime.val

open Over

/-- Main profile at the frame. -/
def mainProbe (I : Sector) (g : Strip b) : BProbe Z.series I (X Z b) :=
  Finset.univ.sup (fun i => (deeps Z b b.n I g).pull (fun _ => proj i))

variable {Z b} {I J : Sector} {Ω : World Z.series} {g : Strip b}
variable {x y : Ω.Val (X Z b)}

local notation "F" => mainProbe Z b
local notation "B" => deeps Z b b.n
local notation "M" => deep Z hκ b le_rfl

omit [Z.WindowLaws] in
lemma has_focus_main (h : J ≤ I) :
    Ω.Has ((F J g).raw.focus I 0) x ↔
      Ω.Has (Probe.tap 0 : Probe Z.series I _) x ∧
      ∀ i, Ω.Has ((B J g).raw.focus I 0) (fun j ω => proj i (x j ω)) := by
  let c : Cut := ⟨I, J, h⟩
  change Ω.SuppliesAtCut c (F J g) x ↔ _
  rw [← World.supplies_bot (c := c)]
  by_cases hx : Ω.SuppliesAtCut c ⊥ x
  · simp only [mainProbe, World.supplies_finset_sup hx, World.supplies_pull, hx,
      true_and, Finset.mem_univ, forall_const]
    rfl
  · exact iff_of_false (fun a => hx (a.mono bot_le)) (fun b => hx b.1)

omit [Z.WindowLaws] in
lemma has_main :
    Ω.Has (F I g).raw x ↔
      Ω.Has (Probe.tap 0 : Probe Z.series I _) x ∧
      ∀ i, Ω.Has (B I g).raw (fun j ω => proj i (x j ω)) := by
  simpa only [Probe.focus_self] using has_focus_main (J := I) (x := x) (g := g) le_rfl

include hκ

lemma tracks_main : Tracks (b := b) (F I) :=
  tracks_finset_sup _ (fun _ => ((M).tracks I).pull _)

lemma cap_main : (F I g).cap = b.n * (Module.finrank ℚ K * g.area) := by
  let Q := Finset.univ.sup fun i : Ix K =>
    (B I g).pull (fun j => Pi.evalAddMonoidHom (fun _ => T Z b.n j) i)
  have e : F I g = Q.pull (fun _ => equiv.toAddMonoidHom) := by
    unfold Q mainProbe
    rw [BProbe.pull_finset_sup]
    simp_rw [BProbe.pull_pull]
    rfl
  rw [e, BProbe.cap_pull _ _ (Eventually.of_forall (fun _ => equiv.surjective))]
  simp [Q, BProbe.cap_tuple, Finset.sum_const, (M).cap, Ix, mul_left_comm]

lemma has_main_mul (hx : Ω.Has (F I g).raw x) (y : ∀ j, X Z b j) :
    Ω.Has (F I g).raw (fun j ω => y j * x j ω) := by
  have h := has_main.mp hx
  refine has_main.mpr ⟨BProbe.tap_map h.1 _, fun i => ?_⟩
  refine (World.has_sum (d := Finset.univ) (fun k _ =>
    (M).has_mul (fun j => proj i (y j * r (basis K k))) (h.2 k))).congr
    (Eventually.of_forall (fun j => funext fun ω => ?_))
  rw [proj_mul_left, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

lemma stable_main (z : ∀ j, X Z b j) : (F I g).pull (fun j => .mulLeft (z j)) ≤ F I g :=
  BProbe.le_iff.mpr fun _ _ hx =>
    BProbe.has_pull.mpr ⟨hx.mono (F I g).floor, has_main_mul hκ hx z⟩

lemma gate_main (a : Angle) {f g h : Strip b} (he : Strip.Gate a f g h)
    (hx : Ω.Has (F a.left f).raw x) (hy : Ω.Has (F a.right g).raw y) :
    Ω.Has ((F a.mid h).raw.focus a.all 0) (x * y) := by
  refine (has_focus_main (x := x * y) (g := h) a.mid_le).mpr ⟨?_, fun i => ?_⟩
  · have u := World.has_tap.mp (has_main.mp hx).1
    have v := World.has_tap.mp (has_main.mp hy).1
    exact World.has_tap.mpr ⟨(u.1.mono a.left_le).mul (v.1.mono a.right_le), u.2.mul v.2⟩
  · refine (World.has_sum (d := Finset.univ) (fun k _ =>
      (M).gate a he ((has_main.mp (has_main_mul hκ hx (fun _ => r (basis K k)))).2 i)
        ((has_main.mp hy).2 k))).congr (Eventually.of_forall (fun j => funext fun ω => ?_))
    rw [Pi.mul_apply, Pi.mul_apply, proj_mul_left, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Pi.mul_apply, Pi.mul_apply, mul_comm, mul_comm _ (x j ω)]

lemma saturate_main {D : Band} {t : ℝ} (hD : Period v.resPrime D) (hg : g.Flat D t) :
    (F I g).pull (fun j => (lit Z b j).toAddMonoidHom) = BProbe.tap t := by
  refine le_antisymm ((BProbe.le_tap hg.1).mpr (((tracks_main hκ).ceil hg.ceil).pull hg.1 _))
    (BProbe.le_iff.mpr fun W z hz => ?_)
  obtain ⟨ht,hz'⟩ := BProbe.has_pull.mp hz
  obtain ⟨tz,az⟩ := World.has_tap.mp ht
  rw [BProbe.raw_tap hg.1, World.has_tap]
  let e := ModO.equiv (basis K) (p^b.n)
  have a : W.At (up t) (fun j ω => e (z j ω)) := by
    let c (j : Z.ι) := ZMod.castHom (ringChar.dvd (t_cast Z b.n j)) (T Z b.n j)
    refine World.at_pi.mpr fun i => base_at Z hκ b hD hg c _
      (tz.map (fun _ z => e z i)) (az.map (fun _ z => e z i))
      (((has_main.mp hz').2 i).congr
        (Eventually.of_forall fun j => funext fun ω => by
          obtain ⟨w, hw⟩ := modO_surjective (z j ω)
          change proj i (lit Z b j _) = _
          rw [← hw, lit_modO, ← literal_modO (t_cast Z b.n j)]
          exact literal_proj _ (c j) _ i))
  exact ⟨tz, (a.map (fun _ => e.symm)).congr
    (Eventually.of_forall fun _ => funext fun _ => e.symm_apply_apply _)⟩

lemma teich_main {P : Prism v.resPrime K} {C : Coeff Z.U P.R (X Z b)} (hC : Placed Z b C)
    (I : Sector) {c} (s : Slot v.resPrime K) {f g : Strip b} (hc : P.isTeich c) (hne : c ≠ 0)
    (hg : ∀ r, 0 < r → g r = max 0 (f r - P.w s c / r)) : (F I f).pull (C.act c) = F I g := by
  refine (hC.teich hc hne).elim fun z h => ?_
  have hz := h.1
  have hn := h.2.1
  have he := h.2.2.2
  rw [h.2.2.1 s] at hg
  rw [mainProbe, mainProbe, BProbe.pull_finset_sup]
  refine Finset.sup_congr rfl (fun i _ => ?_)
  rw [← base_teich Z hκ b I hz hn hg, BProbe.pull_pull, BProbe.pull_pull]
  refine BProbe.pull_congr _ (he.mono fun j hj x => ?_)
  change proj i (C.rep c j * x) = _
  simp [hj, proj_l_mul]

end OAI.NumberTheory.Beal.Jets.Build
