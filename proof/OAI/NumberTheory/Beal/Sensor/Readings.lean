module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
public import OAI.NumberTheory.Beal.Sensor.Bracket

import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.Sensor.Listening

/-!
# Readings for the sensor argument

We work in a concrete run of the sensor rig at zoom. The actual
transcript will consist of a *base* (the rig taps) and one reading
per sensor through the full profile (of that sensor's power leg).
Here we write this reading in sector pieces; it hears through the
focused profile on each piece. We also introduce readings on
individual inputs through other profiles, for comparison.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ} (R : S.Run T L)

/-! ## Conventions -/

/-- Assignments of all noise variables. -/
abbrev Random (k : L.ι) := P.Noise → Seed (R.b k.1)

/-- Assignments of all variables. -/
abbrev Data (k : L.ι) := (J → X) × R.Random k

abbrev onPage (_R : S.Run T L) (_ : L.ι) := A

abbrev atom (u : P.Noise) (k : L.ι) : Env (Seed (R.b k.1)) := Env.atom u.2.2.val _

abbrev pageEnv [Fintype J] (k : L.ι) : Env (J → X) := Env.pi fun _ => R.onPage k

abbrev seedEnv [Fintype D] (k : L.ι) : Env (R.Random k) := Env.pi fun u => R.atom u k

abbrev env [Fintype D] [Fintype J] (k : L.ι) : Env (R.Data k) := (R.pageEnv k).prod (R.seedEnv k)

/-- The focus for a piece. -/
abbrev focus (P : Mux K A J D N) (i : D) (a : P.Piece i) : Cut :=
  ⟨(P.win i).cut.I, a, (P.win i).cut.partition_parts.le a.property⟩

/-! ## The sum to be transmitted -/

/-- Factor divided out of each sensor polynomial. -/
def gauge (_R : S.Run T L) (i : D) (k : L.I) : L.B :=
  (L.lab k).lab.scl (P.floorScore S.h T i / L.b k)

def phase (i : D) (t : P.Term i) (k : L.I) : L.B := R.z k i t / R.gauge i k

def sigCoeff (i : D) (j : Fin N) (k : L.ι) : L.R k := L.red k (R.phase i (j.castSucc, none) k.1)

/-- Signal on one page. -/
def sig (i : D) (k : L.ι) (x : X) : L.R k :=
  if R.live then L.glob k ((P.win i).x x) else 0

def noiseCoeff (i : D) (j : Fin (N+1)) (a : P.Piece i) (k : L.ι) : L.R k :=
  L.red k (R.phase i (j, some a) k.1) * L.glob k (P.win i).d

/-- Noise from one letter. -/
def noise (k : L.ι) (x : Seed (R.b k.1)) : L.R k := L.red k (R.σ (Seed.value R.F x))

def sigMix (i : D) (k : L.ι) (x : J → X) : L.R k :=
  ∑ j, R.sigCoeff i j k * R.sig i k (x (P.page i j))

def noiseMix (i : D) (a : P.Piece i) (k : L.ι) (x : R.Random k) : L.R k :=
  ∑ j, R.noiseCoeff i j a k * R.noise k (x ⟨i,j,a⟩)

def mix (i : D) (k : L.ι) (x : R.Data k) : L.R k := R.sigMix i k x.1 + ∑ a, R.noiseMix i a k x.2

/-! ## Pages -/

section

variable [Finite X] [Nonempty X] [Fintype D] [Fintype J]

def bare (s : J) : Read L.series R.onPage := (if R.live then P.tap s else 0).read L.series A

/-- Collection on a page, before raising. -/
def pageRead (f : D → Fin N → ℝ → ℝ) (s : J) : Read L.series R.onPage :=
  R.bare s ⊔
    Finset.univ.sup (fun i => Finset.univ.sup (fun j =>
      if P.page i j = s then (L.view (P.win i).cut .id 0 (f i j)).read (R.sig i)
      else ⊥))

/-- Shifted bare readings. -/
def pageBase : Read L.series R.pageEnv := Read.pi fun s => (R.bare s).raise (S.raiseBy T s)

/-- Pages to bracket. -/
def pages (lower : Bool) : Read L.series R.pageEnv :=
  Read.pi fun s => (R.pageRead (S.depth T lower) s).raise (S.raiseBy T s)

/-! ## Noise readings -/

/-- Profile heard on a particular noise input when requesting a given output profile. -/
def ear (_R : S.Run T L) (u : P.Noise) (f : ℝ → ℝ) :=
  listen (P.level S.h T u) ((S.curve T u.1 u.2.2).slope u.2.1) f

def noiseRead (u : P.Noise) (f : ℝ → ℝ) : Read L.series (R.atom u) :=
  (L.win u.2.2.val .id 0 (R.ear u f)).read R.noise

def noiseBase : Read L.series R.seedEnv :=
  Read.pi fun u => (Read.raise ⊥ (P.level S.h T u) : Read L.series (R.atom u))

def noises (f : P.Noise → ℝ → ℝ) : Read L.series R.seedEnv :=
  Read.pi fun u => (R.noiseRead u (f u)).raise (P.level S.h T u)

def extraMode (_R : S.Run T L) (u : P.Noise) : ℝ → ℝ := (S.curve T u.1 u.2.2).comp u.2.1

def winMode (_R : S.Run T L) (u : P.Noise) : ℝ → ℝ := (S.curve T u.1 u.2.2).full

/-! ## Combined readings -/

def base : Read L.series R.env := R.pageBase.prod R.noiseBase

/-- One sensor, sending the given profiles. -/
def send (i : D) (f : P.Piece i → ℝ → ℝ) : Read L.series R.env :=
  Finset.univ.sup (fun a => (L.view (focus P i a) .id 0 (f a)).read (R.mix i))

def transcript (f : ∀ i, P.Piece i → ℝ → ℝ) : Read L.series R.env :=
  R.base ⊔ Finset.univ.sup fun i => R.send i (f i)

def full (_R : S.Run T L) (i : D) (a : P.Piece i) : ℝ → ℝ := (S.curve T i a).full

def cap (_R : S.Run T L) (i : D) (a : P.Piece i) : ℝ → ℝ := (S.curve T i a).cap

/-- Full transcript plus complementary readings (excluding the paying pieces). -/
def padded : Read L.series R.env := R.transcript R.full ⊔ (R.noises R.extraMode).right R.pageEnv

/-- Side information on pages: the full profile on the signal mix. -/
def side : Read L.series R.pageEnv :=
  Finset.univ.sup (fun i => Finset.univ.sup fun a =>
    (L.view (focus P i a) .id 0 (R.full i a)).read (R.sigMix i))

end

/-! ## Valuations, typing, level bounds. -/

section Phase

variable (i : D) (t : P.Term i) (k : L.I)

theorem gauge_ne : R.gauge i k ≠ 0 := (L.lab k).lab.scl_ne_zero _

theorem av_gauge : (L.lab k).av (R.gauge i k) = Real.exp (-(P.floorScore S.h T i / L.b k)) :=
  (L.lab k).lab.av_scl _

def gap (_R : S.Run T L) (i : D) (t : P.Term i) := P.score S.h T S.δ S.β i t - P.floorScore S.h T i

theorem av_phase : (L.lab k).av (R.phase i t k) = Real.exp (-(R.gap i t / L.b k)) := by
  rw [phase, map_div₀, R.av, R.av_gauge, ← Real.exp_sub, gap, sub_div, neg_sub']

theorem phase_O : R.phase i t k ∈ (L.lab k).O := by
  apply (L.lab k).mem_O_of_lt
  rw [av_phase, Real.exp_lt_one_iff, neg_neg_iff_pos]
  exact div_pos (sub_pos.mpr (R.ok.score_gt i t)) (L.b_pos k)

theorem val_phase : L.Val (fun j => L.red j (R.phase i t j.1)) (R.gap i t) := by
  refine ⟨R.phase i t, .of_forall fun k => ⟨R.phase_O i t k, ?_⟩, .of_forall fun _ => rfl, ?_⟩
  · exact ne_zero_of_map ((R.av_phase i t k).trans_ne (Real.exp_pos _).ne')
  · refine tendsto_const_nhds.congr (fun k => ?_)
    rw [av_phase, Real.log_exp, neg_neg, mul_div_cancel₀ _ (L.b_pos k).ne']

theorem val_sigCoeff (j : Fin N) : L.Val (R.sigCoeff i j) ((S.port T i).slope j) := by
  simpa only [port, η, gap, score, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    add_sub_cancel_left, add_sub_assoc] using! R.val_phase i (j.castSucc, none)

theorem val_noiseCoeff (j : Fin (N+1)) (a : P.Piece i) :
    L.Val (R.noiseCoeff i j a) ((S.curve T i a).slope j) := by
  have e : (S.curve T i a).slope j = R.gap i (j, some a) + (P.win i).slope v κ := by
    simp [curve, Mux.curve, γ, gap, score, add_assoc]
  rw [e]
  exact (R.val_phase ..).mul (L.val_glob (P.win i).ne)

theorem sig_typed : ∀ᶠ j in L.U, A.Typed (P.win i).cut.I (R.sig i j) := by
  refine .of_forall fun j x y h => ?_
  rw [sig, sig, (P.win i).typed h]

theorem noise_typed (u : P.Noise) : ∀ᶠ j in L.U, (R.atom u j).Typed u.2.2.val (R.noise j) :=
  .of_forall fun _ => Env.typed_atom

theorem sigMix_typed [Fintype J] :
    ∀ᶠ j in L.U, (R.pageEnv j).Typed (P.win i).cut.I (R.sigMix i j) := by
  filter_upwards [R.sig_typed i] with j h
  exact fun x y e => Finset.sum_congr rfl fun n _ => congrArg (_ * ·) (h (e _))

theorem mix_typed [Fintype J] [Fintype D] :
    ∀ᶠ j in L.U, (R.env j).Typed (P.win i).cut.I (R.mix i j) := by
  filter_upwards [R.sigMix_typed i] with j h
  intro x y e
  rw [mix, mix, h e.1]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold noiseMix
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [e.2 ⟨i,n,a⟩ (focus P i a).le]

include R

theorem raise_nonneg (s : J) : 0 ≤ S.raiseBy T s :=
  (mul_pos (P.off_pos _) (mul_pos S.pos R.ok.t_pos)).le

omit [NumberField K] R in
theorem at_slot (j : Fin N) : S.raiseBy T (P.page i j) = (S.port T i).level j := by
  rw [raiseBy, P.page_off]
  rfl

theorem level_nonneg (u : P.Noise) : 0 ≤ P.level S.h T u := (R.ok.curve u.1 u.2.2).level u.2.1

theorem radial_full (a : P.Piece i) : Radial 0 (R.full i a) := (R.ok.curve i a).radial_full

theorem radial_cap (a : P.Piece i) : Radial 0 (R.cap i a) := (R.ok.curve i a).radial_cap

theorem radial_extra (u : P.Noise) : Radial 0 (R.extraMode u) :=
  (R.ok.curve u.1 u.2.2).radial_comp u.2.1

theorem radial_win (u : P.Noise) : Radial 0 (R.winMode u) := R.radial_full u.1 u.2.2

theorem radial_ear (u : P.Noise) {f : ℝ → ℝ} (hf : Radial 0 f) : Radial 0 (R.ear u f) :=
  radial_listen (R.level_nonneg u) ((R.ok.curve u.1 u.2.2).slope _) hf

end Phase

open World

/-! ## Relating page readings to hearing the combined signal through the cap. -/

section

variable {W : World L.series} {I : Sector} {p : Probe L.series I L.R}
    {x y : W.Val L.R}

theorem has_add_left (hx : W.Has p x) : W.Has p (x+y) ↔ W.Has p y :=
  ⟨fun h => by simpa using h.sub hx, hx.add⟩

theorem has_add_right (hy : W.Has p y) : W.Has p (x+y) ↔ W.Has p x := by
  rw [add_comm, has_add_left hy]

/-- Isolate a term by subtraction. -/
theorem has_of_sum {ι : Type} [Fintype ι] (j : ι) {f : ι → W.Val L.R} (hs : W.Has p (∑ i, f i))
    (hf : ∀ i ≠ j, W.Has p (f i)) : W.Has p (f j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
  exact (has_add_right (has_sum fun i hi => hf i (Finset.mem_erase.mp hi).1)).mp hs

end

/-! ## Pages -/

section

variable (W : World L.series)

def sIn (x : W.Val (fun _ => J → X)) (i : D) (j : Fin N) : W.Val L.R :=
  fun k w => R.sig i k (x k w (P.page i j))

def sOut (x : W.Val (fun _ => J → X)) (i : D) (j : Fin N) : W.Val L.R :=
  fun k w => R.sigCoeff i j k * R.sIn W x i j k w

def sMix (x : W.Val (fun _ => J → X)) (i : D) : W.Val L.R := fun k w => R.sigMix i k (x k w)

variable {W} {x : W.Val (fun _ => J → X)}

theorem sMix_eq (i : D) : R.sMix W x i = ∑ j, R.sOut W x i j := by
  funext k w
  simp [sMix, sOut, sIn, sigMix]

variable [Finite X] [Nonempty X] [Fintype J]

theorem sees_pageBase :
    W.Sees R.pageBase x ↔
      ∀ s, (W.shift (-up (S.raiseBy T s))).Sees (R.bare s) (fun k w => x k w s) := by
  rw [pageBase, sees_pi]
  exact forall_congr' fun _ => sees_raise (R.raise_nonneg _)

theorem sIn_tap (hx : W.Sees R.pageBase x) (i : D) (j : Fin N) :
    W.Typed (P.win i).cut.I (R.sIn W x i j) ∧
    W.At (up ((S.port T i).level j)) (R.sIn W x i j) := by
  refine ⟨(assigns_pi.mp hx.assigns (P.page i j)).typed (R.sig_typed i), ?_⟩
  have h : (W.shift (-up (S.raiseBy T (P.page i j)))).At 0 _ :=
    (R.sees_pageBase.mp hx (P.page i j)).assigns.zero.map (R.sig i)
  rwa [shift_at, sub_neg_eq_add, zero_add, at_slot] at h

variable [Profiles]

def channel (_R : S.Run T L) (lower : Bool) (i : D) (j : Fin N) : ℝ → ℝ :=
  (S.port T i).channel (S.curve T i (P.core i)) lower j

theorem channel_iff (hx : W.Sees R.pageBase x) (lower : Bool) (i : D) (j : Fin N) :
    W.Has (L.view (P.win i).cut .id 0 (R.channel lower i j)) (R.sOut W x i j) ↔
      (W.shift (-up (S.raiseBy T (P.page i j)))).Has
        (L.view (P.win i).cut .id 0 (S.depth T lower i j)) (R.sIn W x i j) := by
  rw [at_slot]
  exact has_mul_iff ((S.port T i).radial_channel _ _ (R.ok.curve _ _))
    ((R.ok.port i).level j) (R.val_sigCoeff i j) (R.sIn_tap hx i j).1 (R.sIn_tap hx i j).2

variable [Fintype D]

theorem sees_pages (lower : Bool) :
    W.Sees (R.pages lower) x ↔ W.Sees R.pageBase x ∧
      ∀ i j, W.Has (L.view (P.win i).cut .id 0 (R.channel lower i j)) (R.sOut W x i j) := by
  constructor
  · intro h
    have hp s := sees_sup.mp ((sees_raise (R.raise_nonneg s)).mp (sees_pi.mp h s))
    have hb := R.sees_pageBase.mpr fun s => (hp s).1
    refine ⟨hb, fun i j => (R.channel_iff hb _ _ _).mpr ?_⟩
    have hi := (sees_finset_sup.mp (hp (P.page i j)).2).2 i (Finset.mem_univ _)
    have hj := (sees_finset_sup.mp hi).2 j (Finset.mem_univ _)
    rw [ite_eq_left rfl] at hj
    exact ((sees_read (R.sig_typed i)).mp hj).2
  · rintro ⟨hb, hh⟩
    refine sees_pi.mpr fun s => (sees_raise (R.raise_nonneg s)).mpr ?_
    have h := R.sees_pageBase.mp hb s
    refine sees_sup.mpr ⟨h, sees_finset_sup.mpr ⟨h.assigns, fun i _ => ?_⟩⟩
    refine sees_finset_sup.mpr ⟨h.assigns, fun j _ => ?_⟩
    split
    · subst s
      exact (sees_read (R.sig_typed i)).mpr ⟨h.assigns, (R.channel_iff hb lower i j).mp (hh i j)⟩
    · exact sees_bot.mpr h.assigns

end

/-! ## Noise readings and recovery. -/

section Noises

variable (W : World L.series)

def nIn (x : W.Val R.Random) (u : P.Noise) : W.Val L.R := fun k w => R.noise k (x k w u)

def nOut (x : W.Val R.Random) (i : D) (a : P.Piece i) (j : Fin (N+1)) : W.Val L.R :=
  fun k w => R.noiseCoeff i j a k * R.nIn W x ⟨i,j,a⟩ k w

def nBlock (x : W.Val R.Random) (i : D) (a : P.Piece i) : W.Val L.R := ∑ j, R.nOut W x i a j

def nMix (x : W.Val R.Random) (i : D) : W.Val L.R := ∑ a, R.nBlock W x i a

variable {W} {x : W.Val R.Random}

variable [Fintype D]

theorem sees_noiseBase :
    W.Sees R.noiseBase x ↔
      ∀ u, (W.shift (-up (P.level S.h T u))).Assigns (R.atom u) (fun k w => x k w u) := by
  rw [noiseBase, sees_pi]
  exact forall_congr' fun _ => (sees_raise (R.level_nonneg _)).trans sees_bot

theorem nIn_tap (hx : W.Sees R.noiseBase x) (u : P.Noise) :
    W.Typed u.2.2.val (R.nIn W x u) ∧ W.At (up (P.level S.h T u)) (R.nIn W x u) := by
  refine ⟨(assigns_pi.mp hx.assigns u).typed (R.noise_typed u), ?_⟩
  have h : (W.shift (-up (P.level S.h T u))).At 0 _ := (R.sees_noiseBase.mp hx u).zero.map R.noise
  rwa [shift_at, sub_neg_eq_add, zero_add] at h

/-- Other pieces are invisible. -/
theorem apart_block (hx : W.Sees R.noiseBase x) (i : D)
    (a b : P.Piece i) (hne : b ≠ a) (f : ℝ → ℝ) :
    W.Has (L.view (focus P i a) .id 0 f) (R.nBlock W x i b) := by
  have ha : a.val.Apart b.val :=
    (P.win i).cut.partition_parts.apart a.property b.property
      (fun h => hne (Subtype.ext h.symm))
  refine has_sum fun j _ => has_auto_apart ?_ ?_ (focus P i b).le ha
  · exact (R.nIn_tap hx ⟨i,j,b⟩).1.map (fun k z => R.noiseCoeff i j b k * z)
  · rw [up_zero]
    exact hx.assigns.zero.map (fun k y => R.noiseCoeff i j b k * R.noise k (y ⟨i,j,b⟩))

variable [Profiles]

/-- All noise terms through the cap are automatic. -/
theorem auto_cap (hx : W.Sees R.noiseBase x) (i : D) (a : P.Piece i) :
    W.Has (L.view (focus P i a) .id 0 (R.cap i a)) (R.nMix W x i) := by
  refine has_sum fun b _ => ?_
  by_cases h : b = a
  · subst b
    exact has_sum fun j _ =>
      has_mul_auto (R.radial_cap _ _) (R.level_nonneg ⟨i,j,a⟩) (R.val_noiseCoeff i j a)
        ((R.nIn_tap hx ⟨i,j,a⟩).1.mono (focus P i a).le)
        (R.nIn_tap hx ⟨i,j,a⟩).2 (fun r _ => (S.curve T i a).listen_cap r j)
  · exact R.apart_block hx _ _ _ h _

theorem ear_iff (hx : W.Sees R.noiseBase x) (i : D) (a : P.Piece i) (j : Fin (N+1))
    {f : ℝ → ℝ} (hf : Radial 0 f) :
    W.Has (L.view (focus P i a) .id 0 f) (R.nOut W x i a j) ↔
      (W.shift (-up (P.level S.h T ⟨i,j,a⟩))).Has
        (L.win a.val .id 0 (R.ear ⟨i,j,a⟩ f)) (R.nIn W x ⟨i,j,a⟩) :=
  (has_mul_iff (c := focus P i a) hf (R.level_nonneg ⟨i,j,a⟩) (R.val_noiseCoeff i j a)
    ((R.nIn_tap hx ⟨i,j,a⟩).1.mono (focus P i a).le) (R.nIn_tap hx ⟨i,j,a⟩).2).trans
      (has_piece_iff (shift_typed.mpr (R.nIn_tap hx ⟨i,j,a⟩).1))

theorem sees_noises {f : P.Noise → ℝ → ℝ} (hf : ∀ u, Radial 0 (f u)) :
    W.Sees (R.noises f) x ↔ W.Sees R.noiseBase x ∧
      ∀ i a j, W.Has (L.view (focus P i a) .id 0 (f ⟨i,j,a⟩)) (R.nOut W x i a j) := by
  constructor
  · intro h
    have ht u := (sees_raise (R.level_nonneg u)).mp (sees_pi.mp h u)
    have hs u := (sees_read (R.noise_typed u)).mp (ht u)
    have hb := R.sees_noiseBase.mpr fun u => (hs u).1
    exact ⟨hb, fun i a j => (R.ear_iff hb _ _ _ (hf _)).mpr (hs ⟨i,j,a⟩).2⟩
  · rintro ⟨hb, h⟩
    refine sees_pi.mpr fun u => (sees_raise (R.level_nonneg u)).mpr ?_
    refine (sees_read (R.noise_typed u)).mpr ⟨R.sees_noiseBase.mp hb u, ?_⟩
    exact (R.ear_iff hb u.1 u.2.2 u.2.1 (hf u)).mp (h _ _ _)

/-- Recover full individual noise readings by supplementing the mix with
the complementary readings. -/
theorem noise_recover (hx : W.Sees (R.noises R.extraMode) x)
    (hs : ∀ i a, W.Has (L.view (focus P i a) .id 0 (R.full i a)) (R.nMix W x i)) :
    W.Sees (R.noises R.winMode) x := by
  obtain ⟨hb, h⟩ := (R.sees_noises R.radial_extra).mp hx
  refine (R.sees_noises R.radial_win).mpr ⟨hb, fun i a j => ?_⟩
  have hc := R.ok.curve i a
  have hBlock := has_of_sum a (hs i a) (fun _ hne => R.apart_block hb _ _ _ hne _)
  let c := S.curve T i a
  -- Hear through full = pay ∪ comp.
  have e : R.winMode ⟨i,j,a⟩ = fun r => max (c.pay j r) (c.comp j r) :=
    funext fun _ => (c.max_pay_comp ..).symm
  rw [e, ← L.view_sup (hc.radial_pay j) (hc.radial_comp j), has_sup]
  refine ⟨?_, h i a j⟩
  -- Through pay, isolate this term of the sum, since the others are
  -- available from their complementary readings.
  refine has_of_sum j (hBlock.mono (L.view_mono (hc.radial_pay j) hc.radial_full
    (fun r _ => c.pay_le_full j r))) ?_
  exact fun k hne => (h i a k).mono
    (L.view_mono (hc.radial_pay j) (hc.radial_comp k) (fun r _ => c.pay_le_comp hne.symm r))

end Noises

/-! ## The combined transmission and its recovery bounds. -/

variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]

variable {W : World L.series} {z : W.Val R.Data}

theorem sees_transcript (f : ∀ i, P.Piece i → ℝ → ℝ) :
    W.Sees (R.transcript f) z ↔
      W.Sees R.pageBase (fun k w => (z k w).1) ∧
      W.Sees R.noiseBase (fun k w => (z k w).2) ∧
      ∀ i a, W.Has (L.view (focus P i a) .id 0 (f i a))
        (R.sMix W (fun k w => (z k w).1) i + R.nMix W (fun k w => (z k w).2) i) := by
  have he i :
      (fun k w => R.mix i k (z k w)) =
      (R.sMix W (fun k w => (z k w).1) i + R.nMix W (fun k w => (z k w).2) i) := by
    funext k w
    simp [mix, nMix, nBlock, sMix, nIn, nOut, noiseMix]
  rw [transcript, sees_sup, ← and_assoc, ← sees_prod]
  refine and_congr_right (a := W.Sees R.base z) fun h => ?_
  constructor
  · intro hf i a
    have hi := (sees_finset_sup.mp hf).2 i (Finset.mem_univ _)
    have ha := (sees_finset_sup.mp hi).2 a (Finset.mem_univ _)
    rw [← he]
    exact ((sees_read (R.mix_typed i)).mp ha).2
  · intro hf
    refine sees_finset_sup.mpr ⟨h.assigns, fun i _ => ?_⟩
    refine sees_finset_sup.mpr ⟨h.assigns, fun a _ => ?_⟩
    refine (sees_read (R.mix_typed i)).mpr ⟨h.assigns, ?_⟩
    rw [he]
    exact hf i a

variable [Profiles]

/-- Sending through the cap costs at most the upper pages plus noise base. -/
theorem cap_upper : R.transcript R.cap ≤ (R.pages false).prod R.noiseBase := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨hx, hy⟩ := sees_prod.mp hz
  -- The separate upper slot readings suffice to hear the signal through the cap.
  obtain ⟨hb, hs⟩ := (R.sees_pages false).mp hx
  refine (R.sees_transcript _).mpr ⟨hb, hy, fun i a => World.Has.add ?_ (R.auto_cap hy i a)⟩
  rw [sMix_eq]
  refine has_sum fun j _ => ?_
  by_cases ha : a = P.core i
  · subst a
    specialize hs i j
    rw [channel, Port.channel_upper] at hs
    exact hs
  · exact has_mul_auto (R.radial_cap _ _) ((R.ok.port i).level j)
      (R.val_sigCoeff i j) (R.sIn_tap hb i j).1 (R.sIn_tap hb i j).2
      (fun r hr => listen_eq_zero.mpr (R.ok.exterior i j ha r hr))

/-- The cap suffices to recover the lower slot readings on each page. -/
theorem pages_lower : (R.pages true).left R.seedEnv ≤ R.transcript R.full := by
  refine Read.le_iff.mpr fun W z hz => sees_left.mpr ⟨hz.assigns, ?_⟩
  obtain ⟨hb, hy, h⟩ := (R.sees_transcript _).mp hz
  refine (R.sees_pages true).mpr ⟨hb, fun i j => ?_⟩
  let a := P.core i
  have hc := R.ok.curve i a
  have hs := (has_add_right (R.auto_cap hy i a)).mp
    ((h i a).mono (L.view_mono hc.radial_cap hc.radial_full
      (fun r _ => (S.curve T i a).cap_le_full r)))
  rw [sMix_eq] at hs
  have hrad := (S.port T i).radial_channel true j hc
  -- At the lower channel profile all but one summand are automatic.
  refine has_of_sum j (hs.mono ?_) ?_
  · exact L.view_mono hrad hc.radial_cap (fun _ => (S.port T i).channel_le true j hc)
  · exact fun k hne => has_mul_auto hrad ((R.ok.port i).level k)
      (R.val_sigCoeff i k) (R.sIn_tap hb i k).1 (R.sIn_tap hb i k).2
      (fun _ => (R.ok.port i).listen_other j hne)

/-- Noise recovery. -/
theorem recover : (R.noises R.winMode).right R.pageEnv ≤ R.padded ⊔ R.side.left R.seedEnv := by
  refine Read.le_iff.mpr fun W z hz => sees_right.mpr ⟨hz.assigns, ?_⟩
  have h := sees_sup.mp hz
  have hp := sees_sup.mp h.1
  have mix := (R.sees_transcript _).mp hp.1
  have side := (sees_left.mp h.2).2
  refine R.noise_recover (sees_right.mp hp.2).2 fun i a => ?_
  have hi := (sees_finset_sup.mp side).2 i (Finset.mem_univ _)
  have ha := (sees_finset_sup.mp hi).2 a (Finset.mem_univ _)
  have signal := ((sees_read (R.sigMix_typed i)).mp ha).2
  exact (has_add_left signal).mp (mix.2.2 i a)

theorem padded_lower : (R.pages true).cost + (R.noises R.winMode).cost ≤ R.padded.cost :=
  Read.cost_decouple' (R.pages_lower.trans le_sup_left) R.side R.recover

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
