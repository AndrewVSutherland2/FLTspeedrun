-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.Move
import OAI.NumberTheory.Beal.Rate
import OAI.NumberTheory.Beal.Packet.Laws
import OAI.NumberTheory.Beal.WindowPrice.Standard
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice Spectral Real NumberField
open scoped Kronecker Classical BigOperators
variable {K : Type} [Field K] [NumberField K]
/-- A calibration snapshot with past data and a current band. The index
`A` carries the other tensor factors (outside the current level). -/
structure State (s : Input K) q A where
  P : Packet K q <| A × Letter s.m
  /-- Priming basis on the A-index. -/
  B : Matrix A A <| 𝓞 K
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
def currentSlots (s : Input K) (D : Band) (i : Letter s.m) : Multiset <| Slot K :=
  (Finset.univ.filter fun τ => i = .inl (.inl <| s.slot τ)).val.map fun τ => .mk τ D

namespace State
variable {q : ℕ} {A : Type} (S : State s q A)
/-- Current band (target, actual frequencies). -/
def band  := s.band.scale S.κ S.κ_pos
def oldSlots (j : A × Letter s.m)  := S.old j.1
def newSlots (j : A × Letter s.m)  := currentSlots s S.band j.2

variable [Fintype A]
/-- Normalize system costs by the output sector mass times batch size
times #A. Costs for different letters are summed, not averaged. -/
def denom  := S.P.angle.ω * q * Fintype.card A
def oldMarks : Test K S.P.env := S.P.markers S.oldSlots S.top
def newMarks : Test K S.P.env := S.P.markers S.newSlots S.top
def marks  := S.oldMarks + S.newMarks

/-- Exact taps after priming basis and current move. -/
def taps (a : Act K s.m) : Test K S.P.env := S.P.taps (S.B ⊗ₖ a.mat) fun j => S.d j.1 + a.h j.2

/-- Reserve after priming basis and current move. -/
def reserve (a : Act K s.m) (m : ℕ) (H : ℝ) : Test K S.P.env :=
  S.P.taps (S.B ⊗ₖ a.mat) (fun _ => H) m

/-- Capacity increment from the exact taps to the reserve, in system
normalization (assuming H above all depths). -/
def resCost (a : Act K s.m) (m : ℕ) (H : ℝ)  :=
  𝔼 x , ∑ i, (H - (S.d x + a.h i)) * (Module.finrank ℚ K * log m)

/-- Mean number of old markers per packet per leaf. -/
def h  := 𝔼 x , (Multiset.card <| S.old x : ℝ)

/-- Average X packet width (we impose agreement across X letters). -/
def width  := 𝔼 x , (S.P.leaf (x, .inl <| .inr 0)).width

/-- Budget for all markers, ignoring leaf band enlargement, normalized. -/
def budget  :=
  2 * s.band.len * S.top *
    (Fintype.card (Letter s.m) * S.h + Module.finrank ℚ K)

/-- Effective coefficient per depth, after old-slot corrections. -/
def b  := 2 * Module.finrank ℚ K * S.width - 2 * s.band.len * S.h

/-- Scale conditions also useful in calibration itself. -/
structure Regular (g : Rate) ε  where
  d_bounds x : S.d x ∈ Set.Icc 0 (g.r 12000)
  top : S.top = g.r 200000
  q_lo : g.n 10000000 ≤ q
  q_hi : q ≤ g.n 100000000
  eta : S.P.angle.η = g.r (-1000000000)
  width_le i : (S.P.leaf i).width ≤ g.r 510000
  width_flat x i j :
    (S.P.leaf (x, .inl i)).width = (S.P.leaf (x, .inl j)).width
  shaped i : (S.P.leaf i).Shaped ε
  count x : Multiset.card (S.old x) ≤ g.n 12000
  len x z : z ∈ S.old x → z.band.len = s.band.len
  freq x z : z ∈ S.old x →
    z.band.lo / S.κ ∈ Set.Icc (exp <| g.r 49000) (exp <| g.r 70000)
end State
end OAI.NumberTheory.Beal.Calibration
end

noncomputable section

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice Spectral Real NumberField
open scoped Kronecker Classical BigOperators
variable {K : Type} [Field K] [NumberField K]
theorem sum_currentSlots s D
    {M } [AddCommMonoid M] (f : Letter s.m → Slot K → M) :
    ∑ i, ((currentSlots s D i).map <| f i).sum =
      ∑ τ , f (.inl <| .inl <| s.slot τ) ⟨τ,D⟩ := by
  simp only [currentSlots, Multiset.map_map]
  change ∑ i, ∑ τ ∈ Finset.univ.filter _, f .. = _
  simp [Finset.sum_filter, Finset.sum_comm]

namespace State
variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] (S : State s q A)
theorem denom_pos [Nonempty A] (hq : 0 < q) : 0 < S.denom :=
  by
  apply mul_pos <| mul_pos S.P.angle.omega_pos <| by positivity
  positivity
theorem newMarks_eq_sum :
    S.newMarks = ∑ x , ∑ τ ,
      S.P.marker (x, .inl <| .inl <| s.slot τ) ⟨τ,S.band⟩ S.top := by
  rw [newMarks, Packet.markers, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ =>
    sum_currentSlots ..

theorem oldMarks_eq_sum :
    S.oldMarks =
      ∑ x , ∑ z : S.old x, ∑ i , S.P.marker (x,i) z S.top := by
  rw [oldMarks, Packet.markers, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => congrArg Multiset.sum
    (Multiset.map_univ ..).symm

theorem oldMarks_pure : S.oldMarks.Pure := S.P.markers_pure _ _
theorem newMarks_pure : S.newMarks.Pure := S.P.markers_pure _ _
theorem marks_pure : S.marks.Pure := (Test.all_add ..).mpr ⟨S.oldMarks_pure,S.newMarks_pure⟩
theorem taps_taps a : (S.taps a).Taps := S.P.taps_taps _ _ _
theorem reserve_taps a m H : (S.reserve a m H).Taps := S.P.taps_taps _ _ _

/-- Change normalization. -/
theorem sum_eq_denom (f : A → ℝ) : ∑ x, S.P.angle.ω * q * f x = S.denom * 𝔼 x, f x := by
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
    (Nat.cast_le.mpr <| hr.count x).trans_eq <| g.cast_n _

theorem avg_width_le [Nonempty A] : S.width ≤ g.r 510000 :=
  Finset.expect_le Finset.univ_nonempty fun _ _ => hr.width_le _
end Regular
end State
end OAI.NumberTheory.Beal.Calibration
end

noncomputable section
namespace OAI.NumberTheory.Beal.Calibration
section
open WindowPrice Spectral NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {s : Input K}
namespace State
variable {q : ℕ} {A : Type} [Fintype A] (S : State s q A)
/-- System-normalized cost. -/
def cost (C : TestPrice K) (T : Test K S.P.env)  := C.cost T / S.denom

/-- Pure move on X only, with both sets of markers. -/
def pureTest (U t : ℝ)  := S.marks + S.taps (.pure s U t)

/-- Mixed move with both sets of markers. -/
def mixTest (U t : ℝ) (v : FinPlace K)  := S.marks + S.taps (.mix s U t v)

/--
Good snapshot for common cipher depth increment U and flag depth increment
t, with accuracy ε. Two comparisons use the pure move as an anchor,
the other two crudely show the markers are contributing close to their
nominal price (used for recession). Finally the basal state is supplied a
sharp reserve.
-/
structure Good C U t (small : Finset _)
    g ε m  extends S.Regular g ε where
  pure :
    S.cost C (S.pureTest U <| t - s.band.width) ≤
      S.cost C (S.pureTest U t) -
        s.band.width * (2 * S.b - Module.finrank ℚ K * (s.j + 2 * s.band.len)) + ε
  mixed v : v ∈ small →
    S.cost C (S.mixTest U t v) ≤
      S.cost C (S.pureTest U t) +
        Module.finrank ℚ K * (2 * s.band.len * t + (s.flag v).w * s.S v) + ε
  pureBare :
    S.cost C (S.taps <| .pure s U t) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000
  mixedBare v : v ∈ small →
    S.cost C (S.taps <| .mix s U t v) ≤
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
def Calibrated (s : Input K) (C : TestPrice K)  :=
  ∀ U t, s.band.width < t → t < U →
  (∀ v, (s.flag v).w / 2 < t) →
  (∀ v, t + (s.flag v).w / 2 < U) →
  ∀ small M, 0 < M →
  ∀ᶠ r : Rate in atTop, ∀ᶠ g  in atTop,
    ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (m : ℕ),
      0 < m ∧ M ∣ m ∧ S.Good C U t small g (r.r <| -500) m
end

open Matrix NumberField Real Spectral OAI.NumberTheory.Transcendence.Arith
section
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
/-- The last two rows transmit a multiple of y plus a linear combination of the ciphers.
The other rows allow completion to a unimodular matrix. -/
structure Trans (s : Input K) where
  N : ℕ
  pos : 0 < N
  A : Matrix _ _ <| 𝓞 K
  mat : Matrix (Coord s.m) (Coord s.m) <| 𝓞 K
  unit : IsUnit mat
  row : ∀ i,
    mat (.inr i) = (N : 𝓞 K) • cipher s (.inr i)
      + ∑ j , A i j • cipher s (.inl j)

def Act.neg (s : Input K) (U t : ℝ) (T : Trans s) : Act K s.m := .xOnly T.mat <| pureH s (-U) <| -t

variable (s : Input K) (U t : ℝ) (v : FinPlace K) (T : Trans s)
lemma cipher_det : (cipher s).det = 1 := by
  rw [cipher, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]

lemma cipherFlag_det : (cipherFlag s v).det = 1 := by
  rw [cipherFlag, det_fromBlocks_zero₂₁, det_one, one_mul]
  change ((Int.castRingHom _).mapMatrix _).det = 1
  rw [← RingHom.map_det, (s.flag v).det, _root_.map_one]

lemma cipher_unit : IsUnit <| cipher s := by rw [isUnit_iff_isUnit_det, cipher_det]; exact
  isUnit_one
lemma cipherFlag_unit : IsUnit <| cipherFlag s v := by simp [isUnit_iff_isUnit_det, cipherFlag_det]

namespace Act
omit [NumberField K] in
lemma idle_unit : IsUnit (idle : Act K m).mat := isUnit_one

omit [NumberField K] in
lemma xOnly_unit {M : Matrix _ _ <| 𝓞 K} (hM : IsUnit M) (h : Coord m → ℝ) :
    IsUnit (xOnly M h).mat := by
  simpa [xOnly] 

lemma pure_unit : IsUnit (Act.pure s U t).mat := xOnly_unit (cipher_unit s) _
lemma neg_unit : IsUnit (Act.neg s U t T).mat := xOnly_unit T.unit _
lemma mix_unit : IsUnit (Act.mix s U t v).mat := by
  simp [isUnit_iff_isUnit_det, mix, cipherFlag_det]

lemma pure_h_sum : ∑ i, (Act.pure s U t).h i = Fintype.card (XCoord s.m) * U + 2 * t := by
  simp [Fintype.sum_sum_type, Act.pure, xOnly, pureH]

lemma mix_h_sum : ∑ i, (Act.mix s U t v).h i = Fintype.card (XCoord s.m) * U + 2 * t := by
  simp [Act.mix, flagH]
  ring

lemma neg_h i : (Act.neg s U t T).h i = -(Act.pure s U t).h i := by
  rcases i with ((i|i)|i) <;> simp [Act.neg, Act.pure, xOnly, pureH]

lemma pure_h_mem {t U } (ht : 0 ≤ t) (htu : t ≤ U) i :
    (Act.pure s U t).h i ∈ Set.Icc 0 U := by
  simp [Act.pure, xOnly, pureH] <;> grind

lemma mix_h_mem {t U } (ht : 0 ≤ t - (s.flag v).w/2) (htu : t + (s.flag v).w/2 ≤ U)
    i : (Act.mix s U t v).h i ∈ Set.Icc 0 U := by
  have := (s.flag v).w_nonneg
  rcases i with ((i|i)|i)
  simp [mix, flagH]; grind
  fin_cases i <;> simp [mix, flagH] <;> grind
  simp [mix]; grind

def idleVol w : (idle : Act K m).Vol w where
  len _ := logScale w
  rank _ := 0
  lo _ := 1
  diag _ _ := Matrix.one_apply_eq _
  tri _ i j h := Or.inl <| by simpa [Matrix.one_apply] using h
  norm_sq σ i := by
    rw [idle, Finset.sum_eq_single_of_mem i <| Finset.mem_univ _]
    simp
    intro j _ h
    simp [Ne.symm h]
  total _ := rfl

lemma idle_pred w : (idleVol (K := K) (m := m) w).pred = 0 := by simp [Vol.pred, idle]
end Act
end

variable {K : Type} [Field K] [NumberField K]
open WindowPrice
/-- Price of an unmarked move (retaining older marks) including a reserve,
minus capacity budget for that reserve. -/
def State.resNet {s : Input K} {q } {A } [Fintype A]
    (S : State s q A) (C : TestPrice K) (a : Act K s.m) (m : ℕ) (H : ℝ)  :=
  S.cost C (S.oldMarks + S.taps a + S.reserve a m H) - S.resCost a m H

def Polar (s : Input K) (C : TestPrice K)  :=
  ∀ {q } [NeZero q] {A } [Fintype A] [Nonempty A]
    (S : State s q A) U t T m M H,
    0 ≤ t → t ≤ U → (∀ x, S.d x + U ≤ H) → M ≠ 0 → m * T.N ∣ M →
    2 * S.resNet C .idle M H + (U-t) * 2 * Module.finrank ℚ K * log T.N ≤
      S.resNet C (.pure s U t) m H + S.cost C (S.oldMarks + S.taps (.neg s U t T))
end OAI.NumberTheory.Beal.Calibration
