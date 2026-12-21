module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Calibration.Move
public import OAI.NumberTheory.Beal.Rate
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import OAI.NumberTheory.Beal.Packet.Laws
public import Mathlib.Data.Multiset.Fintype
public import OAI.NumberTheory.Beal.WindowPrice.Standard

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Calibration

open WindowPrice Spectral Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

/-- A calibration snapshot with past data and a current band. The index
`A` carries the other tensor factors (outside the current level). -/
structure State (s : Input K) (q : ℕ) (A : Type) where
  P : Packet K q (A × Letter)
  /-- Priming basis on the A-index. -/
  B : Matrix A A (𝓞 K)
  /-- Basal tap depths. -/
  d : A → ℝ
  /-- Priming marker slots, the same for all letters in the current factor. -/
  old : A → Multiset (Slot K)
  /-- Frequency scale for current level: markers generating jets on κ times
  the spectral band. This will be the thermal coefficient in synthesis. -/
  κ : ℝ
  κ_pos : 0 < κ
  /-- Marker depth. -/
  top : ℝ

variable {s : Input K}

/-- Current slots assign marker τ to the `slot τ` row in the first block
of packets ("X"). -/
def currentSlots (s : Input K) (D : Band) (i : Letter) : Multiset (Slot K) :=
  (Finset.univ.filter (fun τ => i = .inl (.inl (s.slot τ)))).val.map fun τ => ⟨τ, D⟩

namespace State

variable {q : ℕ} {A : Type} (S : State s q A)

/-- Current band (target, actual frequencies). -/
def band : Band := s.band.scale S.κ S.κ_pos

def oldSlots (j : A × Letter) : Multiset (Slot K) := S.old j.1

def newSlots (j : A × Letter) : Multiset (Slot K) := currentSlots s S.band j.2

variable [Fintype A]

/-- Normalize system costs by the output sector mass times batch size
times #A. Costs for different letters are summed, not averaged. -/
def denom : ℝ := S.P.angle.ω * q * Fintype.card A

def oldMarks : Test K S.P.env := S.P.markers S.oldSlots S.top

def newMarks : Test K S.P.env := S.P.markers S.newSlots S.top

def marks : Test K S.P.env := S.oldMarks + S.newMarks

/-- Exact taps after priming basis and current move. -/
def taps (a : Act K) : Test K S.P.env := S.P.taps (S.B ⊗ₖ a.mat) (fun j => S.d j.1 + a.h j.2)

/-- Reserve after priming basis and current move. -/
def reserve (a : Act K) (m : ℕ) (H : ℝ) : Test K S.P.env :=
  S.P.taps (S.B ⊗ₖ a.mat) (fun _ => H) m

/-- Capacity increment from the exact taps to the reserve, in system
normalization (assuming H above all depths). -/
def resCost (a : Act K) (m : ℕ) (H : ℝ) : ℝ :=
  𝔼 x : A, ∑ i, (H - (S.d x + a.h i)) * (Module.finrank ℚ K * log m)

/-- Mean number of old markers per packet per leaf. -/
def h : ℝ := 𝔼 x : A, (Multiset.card (S.old x) : ℝ)

/-- Average X packet width (we impose agreement across X letters). -/
def width : ℝ := 𝔼 x : A, (S.P.leaf (x, .inl (.inr 0))).width

/-- Budget for all markers, ignoring leaf band enlargement, normalized. -/
def budget : ℝ :=
  2 * s.band.len * S.top *
    (Fintype.card Letter * S.h + Module.finrank ℚ K)

/-- Effective coefficient per depth, after old-slot corrections. -/
def b : ℝ := 2 * Module.finrank ℚ K * S.width - 2 * s.band.len * S.h

/-- Scale conditions also useful in calibration itself. -/
structure Regular (g : Rate) (ε : ℝ) : Prop where
  d_bounds (x : A) : S.d x ∈ Set.Icc 0 (g.r 12000)
  top : S.top = g.r 200000
  q_lo : g.n 10000000 ≤ q
  q_hi : q ≤ g.n 100000000
  eta : S.P.angle.η = g.r (-1000000000)
  width_le (i) : (S.P.leaf i).width ≤ g.r 510000
  width_flat (x : A) (i j : Coord) :
    (S.P.leaf (x, .inl i)).width = (S.P.leaf (x, .inl j)).width
  shaped (i) : (S.P.leaf i).Shaped ε
  count (x : A) : Multiset.card (S.old x) ≤ g.n 12000
  len (x : A) (z : Slot K) : z ∈ S.old x → z.band.len = s.band.len
  freq (x : A) (z : Slot K) : z ∈ S.old x →
    z.band.lo / S.κ ∈ Set.Icc (exp (g.r 49000)) (exp (g.r 70000))

end State

end OAI.NumberTheory.Beal.Calibration
end

public noncomputable section

namespace OAI.NumberTheory.Beal.Calibration

open WindowPrice Spectral Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

theorem sum_currentSlots (s : Input K) (D : Band)
    {M : Type*} [AddCommMonoid M] (f : Letter → Slot K → M) :
    ∑ i, ((currentSlots s D i).map (f i)).sum =
      ∑ τ : Gal(K/ℚ), f (.inl (.inl (s.slot τ))) ⟨τ,D⟩ := by
  simp only [currentSlots, Multiset.map_map]
  change ∑ i, ∑ τ ∈ Finset.univ.filter (fun τ => i = Sum.inl (.inl (s.slot τ))), f i ⟨τ,D⟩ = _
  simp [Finset.sum_filter, Finset.sum_comm]

namespace State

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

theorem denom_pos [Nonempty A] (hq : 0 < q) : 0 < S.denom :=
  mul_pos (mul_pos S.P.angle.omega_pos (by positivity)) (by positivity)

theorem newMarks_eq_sum :
    S.newMarks = ∑ x : A, ∑ τ : Gal(K/ℚ),
      S.P.marker (x, .inl (.inl (s.slot τ))) ⟨τ,S.band⟩ S.top := by
  rw [newMarks, Packet.markers, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ =>
    sum_currentSlots s S.band (fun i z => S.P.marker (x,i) z S.top)

theorem oldMarks_eq_sum :
    S.oldMarks =
      ∑ x : A, ∑ z : S.old x, ∑ i : Letter, S.P.marker (x,i) z S.top := by
  rw [oldMarks, Packet.markers, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => congrArg Multiset.sum
    (Multiset.map_univ (S.old x) (fun z => S.P.marker (x,i) z S.top)).symm

theorem oldMarks_pure : S.oldMarks.Pure := S.P.markers_pure _ _
theorem newMarks_pure : S.newMarks.Pure := S.P.markers_pure _ _
theorem marks_pure : S.marks.Pure := (Test.all_add ..).mpr ⟨S.oldMarks_pure,S.newMarks_pure⟩

theorem taps_taps (a : Act K) : (S.taps a).Taps := S.P.taps_taps _ _ _
theorem reserve_taps (a : Act K) (m : ℕ) (H : ℝ) : (S.reserve a m H).Taps := S.P.taps_taps _ _ _

/-- Change normalization. -/
theorem sum_eq_denom (f : A → ℝ) : (∑ x, S.P.angle.ω * q * f x) = S.denom * 𝔼 x, f x := by
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect, ← mul_assoc]
  rfl

theorem h_nonneg : 0 ≤ S.h := Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _

namespace Regular

variable {S} {g : Rate} {ε : ℝ} (hr : S.Regular g ε)
include hr

omit [Fintype A] in
theorem q_pos : 0 < q := (g.n_pos _).trans_le hr.q_lo
omit [Fintype A] in
theorem top_pos : 0 < S.top := hr.top ▸ g.r_pos _
theorem denom_pos [Nonempty A] : 0 < S.denom := S.denom_pos hr.q_pos

theorem h_le [Nonempty A] : S.h ≤ g.r 12000 :=
  Finset.expect_le Finset.univ_nonempty fun x _ =>
    (Nat.cast_le.mpr (hr.count x)).trans_eq (g.cast_n _)

theorem avg_width_le [Nonempty A] : S.width ≤ g.r 510000 :=
  Finset.expect_le Finset.univ_nonempty fun _ _ => hr.width_le _

end Regular

end State
end OAI.NumberTheory.Beal.Calibration
end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Calibration

section

open WindowPrice Spectral NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K}

namespace State

variable {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

/-- System-normalized cost. -/
def cost (C : TestPrice K) (T : Test K S.P.env) : ℝ := C.cost T / S.denom

/-- Pure move on X only, with both sets of markers. -/
def pureTest (U t : ℝ) : Test K S.P.env := S.marks + S.taps (.pure s U t)

/-- Mixed move with both sets of markers. -/
def mixTest (U t : ℝ) (v : FinPlace K) : Test K S.P.env := S.marks + S.taps (.mix s U t v)

/--
Good snapshot for common cipher depth increment U and flag depth increment
t, with accuracy ε. Two comparisons use the pure move as an anchor,
the other two crudely show the markers are contributing close to their
nominal price (used for recession). Finally the basal state is supplied a
sharp reserve.
-/
structure Good (C : TestPrice K) (U t : ℝ) (small : Finset (FinPlace K))
    (g : Rate) (ε : ℝ) (m : ℕ) : Prop extends S.Regular g ε where
  pure :
    S.cost C (S.pureTest U (t - s.band.width)) ≤
      S.cost C (S.pureTest U t) -
        s.band.width * (2 * S.b - Module.finrank ℚ K * (s.j + 2 * s.band.len)) + ε
  mixed (v) : v ∈ small →
    S.cost C (S.mixTest U t v) ≤
      S.cost C (S.pureTest U t) +
        Module.finrank ℚ K * (2 * s.band.len * t + (s.flag v).w * s.S v) + ε
  pureBare :
    S.cost C (S.taps (.pure s U t)) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000
  mixedBare (v) : v ∈ small →
    S.cost C (S.taps (.mix s U t v)) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000
  sharp :
    S.cost C (S.oldMarks + S.taps .idle) +
        S.resCost .idle m (g.r 500000) ≤
      S.cost C (S.oldMarks + S.taps .idle + S.reserve .idle m (g.r 500000)) + ε

end State

/--
Entropy calibration at input s. This is all we'll need about the
packet construction in the last step of spectral synthesis.
-/
def Calibrated (s : Input K) (C : TestPrice K) : Prop :=
  ∀ (U t : ℝ), s.band.width < t → t < U →
  (∀ v, (s.flag v).w / 2 < t) →
  (∀ v, t + (s.flag v).w / 2 < U) →
  ∀ (small : Finset (FinPlace K)) (M : ℕ), 0 < M →
  ∀ᶠ r : Rate in atTop, ∀ᶠ g : Rate in atTop,
    ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (m : ℕ),
      0 < m ∧ M ∣ m ∧ S.Good C U t small g (r.r (-500)) m

end

open Matrix NumberField Real Spectral OAI.NumberTheory.Transcendence.Arith

section

variable {K : Type} [Field K] [NumberField K]

/-- The last two rows transmit a multiple of y plus a linear combination of the ciphers.
The other rows allow completion to a unimodular matrix. -/
structure Trans (s : Input K) where
  N : ℕ
  pos : 0 < N
  A : Matrix (Fin 2) XCoord (𝓞 K)
  mat : Matrix Coord Coord (𝓞 K)
  unit : IsUnit mat
  row : ∀ (i : Fin 2),
    mat (.inr i) = (N : 𝓞 K) • (cipher s) (.inr i)
      + ∑ j : XCoord, A i j • (cipher s) (.inl j)

def Act.neg (_s : Input K) (U t : ℝ) (T : Trans _s) : Act K := .xOnly T.mat (pureH (-U) (-t))

variable (s : Input K) (U t : ℝ) (v : FinPlace K) (T : Trans s)

lemma cipher_det : (cipher s).det = 1 := by
  rw [cipher, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]

lemma cipherFlag_det : (cipherFlag s v).det = 1 := by
  rw [cipherFlag, det_fromBlocks_zero₂₁, det_one, one_mul]
  change ((Int.castRingHom (𝓞 K)).mapMatrix (s.flag v).mat).det = 1
  rw [← RingHom.map_det, (s.flag v).det, _root_.map_one]

lemma cipher_unit : IsUnit (cipher s) := by rw [isUnit_iff_isUnit_det, cipher_det]; exact isUnit_one

lemma cipherFlag_unit : IsUnit (cipherFlag s v) := by simp [isUnit_iff_isUnit_det, cipherFlag_det]

namespace Act

omit [NumberField K] in
lemma idle_unit : IsUnit (idle : Act K).mat := isUnit_one

omit [NumberField K] in
lemma xOnly_unit {M : Matrix Coord Coord (𝓞 K)} (hM : IsUnit M) (h : Coord → ℝ) :
    IsUnit (xOnly M h).mat := by
  simpa [isUnit_iff_isUnit_det, xOnly, det_fromBlocks_zero₂₁] using hM

lemma pure_unit : IsUnit (Act.pure s U t).mat := xOnly_unit (cipher_unit s) _

lemma neg_unit : IsUnit (Act.neg s U t T).mat := xOnly_unit T.unit _

lemma mix_unit : IsUnit (Act.mix s U t v).mat := by
  simp [isUnit_iff_isUnit_det, mix, cipherFlag_det]

lemma pure_h_sum : ∑ i, (Act.pure s U t).h i = Fintype.card XCoord * U + 2 * t := by
  simp [Fintype.sum_sum_type, Act.pure, xOnly, pureH]

lemma mix_h_sum : ∑ i, (Act.mix s U t v).h i = Fintype.card XCoord * U + 2 * t := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [Act.mix, flagH]
  grobner

lemma neg_h (i : Letter) : (Act.neg s U t T).h i = -(Act.pure s U t).h i := by
  rcases i with ((i|i)|i) <;> simp [Act.neg, Act.pure, xOnly, pureH]

lemma pure_h_mem {t U : ℝ} (ht : 0 ≤ t) (htu : t ≤ U) (i : Letter) :
    (Act.pure s U t).h i ∈ Set.Icc 0 U := by
  rcases i with ((i|i)|i)
  · exact ⟨ht.trans htu, le_rfl⟩
  · exact ⟨ht, htu⟩
  · exact ⟨le_rfl, ht.trans htu⟩

lemma mix_h_mem {t U : ℝ} (ht : 0 ≤ t - (s.flag v).w/2) (htu : t + (s.flag v).w/2 ≤ U)
    (i : Letter) : (Act.mix s U t v).h i ∈ Set.Icc 0 U := by
  have hw := div_nonneg (s.flag v).w_nonneg zero_le_two
  have h := (sub_le_self t hw).trans (le_add_of_nonneg_right hw)
  have hU := (ht.trans h).trans htu
  rcases i with ((i|i)|i)
  · exact ⟨hU, le_rfl⟩
  · fin_cases i
    · exact ⟨ht.trans h, htu⟩
    · exact ⟨ht, h.trans htu⟩
  · exact ⟨le_rfl, hU⟩

def idleVol (w : ℝ) : (idle : Act K).Vol w where
  len _ := logScale w
  rank _ := 0
  lo _ := 1
  diag _ _ := Matrix.one_apply_eq _
  tri _ i j h := Or.inl (by simpa [Matrix.one_apply] using h)
  norm_sq σ i := by
    rw [idle]
    dsimp
    rw [one_mul, Matrix.map_one _ (by simp) (by simp)]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · exact fun j _ h => by simp [Ne.symm h]
  total _ := rfl

lemma idle_pred (w : ℝ) : (idleVol (K := K) w).pred = 0 := by simp [Vol.pred, idle]

end Act

end

variable {K : Type} [Field K] [NumberField K]
open WindowPrice

/-- Price of an unmarked move (retaining older marks) including a reserve,
minus capacity budget for that reserve. -/
def State.resNet {s : Input K} {q : ℕ} {A : Type} [Fintype A]
    (S : State s q A) (C : TestPrice K) (a : Act K) (m : ℕ) (H : ℝ) : ℝ :=
  S.cost C (S.oldMarks + S.taps a + S.reserve a m H) - S.resCost a m H

def Polar (s : Input K) (C : TestPrice K) : Prop :=
  ∀ {q : ℕ} [NeZero q] {A : Type} [Fintype A] [Nonempty A]
    (S : State s q A) (U t : ℝ) (T : Trans s) (m M : ℕ) (H : ℝ),
    0 ≤ t → t ≤ U → (∀ x, S.d x + U ≤ H) → M ≠ 0 → m * T.N ∣ M →
    2 * S.resNet C .idle M H + (U-t) * 2 * Module.finrank ℚ K * log T.N ≤
      S.resNet C (.pure s U t) m H + S.cost C (S.oldMarks + S.taps (.neg s U t T))

end OAI.NumberTheory.Beal.Calibration
