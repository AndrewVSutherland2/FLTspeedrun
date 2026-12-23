import OAI.NumberTheory.Beal.Packet.Laws
import OAI.NumberTheory.Beal.WindowPrice.Standard
import OAI.NumberTheory.Beal.Rate
-- From OAI/NumberTheory/Beal/Calibration/Move.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/Polar.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration
open NumberField Real
section

/-- Positions for graph rows. The two extra rows of L are zero. -/
abbrev XCoord m := Fin m ⊕ Fin 2
abbrev Coord m := XCoord m ⊕ Fin 2
abbrev Letter m := Coord m ⊕ Coord m
variable {«K»} [Field «K»] [NumberField «K»] {m}

/-- An action on a single factor. -/
structure Act («K» : Type) [Field «K»] m where
  mat : Matrix F Letter m F Letter m <| 𝓞 «K»
  h : Letter m → ℝ

/-- Z letters are shorter than X letters (w = −2 log D). -/
def Act.logScale («w» : ℝ) : Letter m → ℝ := Sum.elim (k 0) k «w»

/-- Certificate for GS lengths of the rows after column scaling. -/
structure Act.Vol (a : Act «K» m) «w» where
  len : («K» →+* ℂ) → Letter m → ℝ
  lo : («K» →+* ℂ) → Matrix _ _ ℂ
  rank : Letter m → ℕ
  diag : R σ i lo σ i i = 1
  tri : ∀ σ i j, lo σ i j ≠ 0 → i = j ∨ rank j < rank i ∧ a.h i ≤ a.h j
  norm_sq : R σ i S j ‖(lo σ * a.mat.map (σ ·)) i j‖^2 * exp M 2 G logScale «w» j
      ≤ exp M 2 G len σ i
  total : Q σ S i len σ i = ∑ j : Letter m, logScale «w» j
def Act.Vol.pred {a : Act «K» m} {«w» } (v : a.Vol «w»)  := S i a.h i * S σ v.len σ i

def Act.idle : Act «K» m where
  mat := 1
  h _ := 0

def Act.xOnly («M»: Matrix F Coord m F Coord m <| 𝓞 «K») (h: Coord m → ℝ): Act «K» m :=
    ⟨.fromBlocks «M» 0 0
  1,
    Sum.elim h k 0⟩
open Spectral OAI.NumberTheory.Transcendence.Arith
variable (s : Input «K»)

/-- Cipher change of basis; last two rows are y. -/
def cipher : Matrix F Coord s.m F Coord s.m <| 𝓞 «K» := .fromBlocks 1 (-s.L) 0 1

/-- As cipher, incorporating the flag basis. -/
def cipherFlag (v : FinPlace «K») : Matrix F Coord s.m F Coord s.m <| 𝓞 «K» :=
  .fromBlocks 1 (-s.L) 0 <| s.flag v |>.mat.map (·)
variable (U t )

/-- Depth increments at a uniform flag depth. -/
def pureH : Coord s.m → ℝ := Sum.elim (k U) k t

/-- Depth increments with flag variation. -/
def flagH (v : FinPlace «K») : Coord s.m → ℝ :=
  Sum.elim (k U) ![t + V s.flag v «w» / 2, t - V s.flag v «w» / 2]
def Act.pure : Act «K» s.m := .xOnly F cipher s <| pureH s U t

def Act.mix (v : FinPlace «K») : Act «K» s.m := ⟨.fromBlocks G cipherFlag s v G cipherFlag s v
  0 1,
    Sum.elim (flagH s U t v) k 0⟩
end
open WindowPrice Spectral Kronecker BigOperators
section
variable {«K»} [Field «K»] [NumberField «K»]

/-- A calibration snapshot with past data and a current band. The index
`A` carries the other tensor factors (outside the current level). -/
structure State (s : Input «K») q A where
  «P» : Packet «K» q <| A × Letter s.m
  /-- Priming basis on the A-index. -/
  «B» : Matrix A A <| 𝓞 «K»
  /-- Basal tap depths. -/
  d : A → ℝ
  /-- Priming marker slots, the same for all letters in the current factor. -/
  old : A → Multiset F Slot «K»
  /-- Frequency scale for current level: markers generating jets on κ times
  the spectral band. This will be the thermal coefficient in synthesis. -/
  κ : ℝ
  κ_pos : OVal κ
  /-- Marker depth. -/
  top : ℝ
variable {s : Input «K»}

/-- Current slots assign marker τ to the `slot τ` row in the first block
of packets ("X"). -/
def currentSlots (s : Input «K») : Band → Letter s.m → Multiset F Slot «K» :=
  μ D i (Finset.univ.filter ν τ i = .inl w .inl s.slot τ).val.map (.«mk» · D)
namespace State
variable {q A} («S» : State s q A)

/-- Current band (target, actual frequencies). -/
def band  := s.band.scale S.κ S.κ_pos
variable (j : A × Letter s.m)
def oldSlots := S.old j.1
def newSlots := currentSlots s S.band j.2
variable [Fintype A]

/-- Normalize system costs by the output sector mass times batch size
times #A. Costs for different letters are summed, not averaged. -/
def denom  := S.P.angle.ω * q * Fintype.card A
def oldMarks : Test «K» S.P.env := S.P.markers S.oldSlots S.top
def newMarks : Test «K» S.P.env := S.P.markers S.newSlots S.top
def marks  := S.oldMarks + S.newMarks

/-- Exact taps after priming basis and current move. -/
def taps (a : Act «K» s.m) : Test «K» S.P.env := S.P.taps (S.B ⊗ₖ a.mat) ν j S.d j.1 + a.h j.2
variable (a : Act «K» s.m) (m : ℕ) (H )

/-- Reserve after priming basis and current move. -/
def reserve : Test «K» S.P.env :=
  S.P.taps (S.B ⊗ₖ a.mat) (k H) m

/-- Capacity increment from the exact taps to the reserve, in system
normalization (assuming H above all depths). -/
def resCost :=
  𝔼 x , S i C H (S.d x + a.h i) * (Module.finrank ℚ «K» * log m)

/-- Mean number of old markers per packet per leaf. -/
def h  := 𝔼 x , T w Multiset.card S.old x ℝ

/-- Average X packet width (we impose agreement across X letters). -/
def width  := 𝔼 x , V S.P.leaf (x, .inl <| .inr 0) width

/-- Budget for all markers, ignoring leaf band enlargement, normalized. -/
def budget  :=
  2 * s.band.len * S.top *
    B M w Fintype.card Letter s.m S.h G Module.finrank ℚ «K»

/-- Effective coefficient per depth, after old-slot corrections. -/
def b  := 2 * Module.finrank ℚ «K» * S.width - 2 * s.band.len * S.h

/-- Scale conditions also useful in calibration itself. -/
structure Regular (g : Rate) ε  where
  d_bounds x : S.d x ∈ Set.Icc 0 F g.r 12000
  top : S.top = g.r 200000
  q_lo : g.n 10000000 ≤ q
  q_hi : q ≤ g.n 100000000
  eta : S.P.angle.η = g.r (-1000000000)
  width_le i : V S.P.leaf i width ≤ g.r 510000
  width_flat x i j :
    V S.P.leaf (x, .inl i) width = V S.P.leaf (x, .inl j) width
  shaped i : S.P.leaf i |>.Shaped ε
  count x : Multiset.card F S.old x ≤ g.n 12000
  len x z : z ∈ S.old x → z.band.len = s.band.len
  freq x z : z ∈ S.old x →
    z.band.lo / S.κ ∈ Set.Icc w exp g.r 49000 w exp g.r 70000
end State
end
open Classical
section
variable {«K»} [Field «K»] [NumberField «K»]
namespace State
variable {s : Input «K»} {q A} [Fintype A] («S» : State s q A)

theorem denom_pos [Nonempty A] : OVal q → OVal S.denom := by
  intro hq
  apply mul_pos <| mul_pos S.P.angle.omega_pos <| by positivity
  positivity

theorem newMarks_eq_sum :
    S.newMarks = S x S τ S.P.marker (x, .inl p .inl s.slot τ) ⟨τ,S.band⟩ S.top := by
  have auxLemma s D
    {«M» } [AddCommMonoid «M»] (f : Letter s.m → Slot «K» → «M») :
    S i (currentSlots s D i K map f i).sum =
      S τ f w .inl .inl F s.slot τ mk τ D
  simp only [currentSlots, Multiset.map_map]
  change S i ∑ τ ∈ Finset.univ.filter _, f .. = _
  simp [Finset.sum_filter, Finset.sum_comm]
  rw [newMarks, Packet.markers, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl μ x _ auxLemma ..

theorem oldMarks_eq_sum :
    S.oldMarks =
      S x ∑ z : S.old x, S i S.P.marker (x,i) z S.top := by
  rw [oldMarks, Packet.markers, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl μ i _ congrArg Multiset.sum
    (Multiset.map_univ ..).symm
theorem oldMarks_pure : S.oldMarks.Pure := P S.P.markers_pure

theorem marks_pure : S.marks.Pure :=
  Test.all_add .. |>.mpr mk S.oldMarks_pure T G S.P.markers_pure _ _ S.newMarks.Pure
theorem taps_taps a : S.taps a |>.Taps := P S.P.taps_taps _
theorem reserve_taps a m H : S.reserve a m H |>.Taps := P S.P.taps_taps _

/-- Change normalization. -/
theorem sum_eq_denom (f : A → ℝ) : S x S.P.angle.ω * q * f x = S.denom * 𝔼 x, f x := by
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect, ← mul_assoc]
  rfl
theorem h_nonneg : Z S.h := Finset.expect_nonneg k k Nat.cast_nonneg _
namespace Regular
variable {«S» g ε} (hr : S.Regular g ε)
include hr

omit [Fintype A] in
theorem q_pos : OVal q := g.n_pos _ |>.trans_le hr.q_lo

omit [Fintype A] in
theorem top_pos : OVal S.top := hr.top ▸ g.r_pos _
variable [Nonempty A]
theorem denom_pos : OVal S.denom := S.denom_pos hr.q_pos

theorem h_le : S.h ≤ g.r 12000 :=
  Finset.expect_le Finset.univ_nonempty μ x _ Nat.cast_le.mpr F hr.count x K trans_eq g.cast_n _

theorem avg_width_le : S.width ≤ g.r 510000 :=
  Finset.expect_le Finset.univ_nonempty k k hr.width_le _
end Regular
end State
end
section
open OAI.NumberTheory.Transcendence.Arith Filter
variable {«K»} [Field «K»] [NumberField «K»] {s : Input «K»}
namespace State
variable {q A} [Fintype A] («S» : State s q A)

/-- System-normalized cost. -/
def cost («C» : TestPrice «K») («T» : Test «K» S.P.env)  := C.cost «T» / S.denom
variable (U t )

/-- Pure move on X only, with both sets of markers. -/
def pureTest := S.marks + S.taps W .pure s U t

/-- Mixed move with both sets of markers. -/
def mixTest v   := S.marks + S.taps (.mix s U t v)

/--
Good snapshot for common cipher depth increment U and flag depth increment
t, with accuracy ε. Two comparisons use the pure move as an anchor,
the other two crudely show the markers are contributing close to their
nominal price (used for recession). Finally the basal state is supplied a
sharp reserve.
-/
structure Good «C» U t (small : Finset _)
    g ε m  extends S.Regular g ε where
  pure :
    S.cost «C» G S.pureTest U C t s.band.width ≤
      S.cost «C» G S.pureTest U t -
        s.band.width * C M 2 S.b M G Module.finrank ℚ «K» B s.j M 2 s.band.len + ε
  mixed v : v ∈ small →
    S.cost «C» W S.mixTest U t v ≤
      S.cost «C» G S.pureTest U t +
        Module.finrank ℚ «K» * B M M 2 s.band.len t M V s.flag v «w» F s.S v + ε
  pureBare :
    S.cost «C» F S.taps W .pure s U t ≤
      S.cost «C» G S.pureTest U t - S.budget + g.r 40000
  mixedBare v : v ∈ small →
    S.cost «C» (S.taps <| .mix s U t v) ≤
      S.cost «C» G S.pureTest U t - S.budget + g.r 40000
  sharp :
    S.cost «C» B S.oldMarks F S.taps .idle +
        S.resCost .idle m F g.r 500000 ≤
      S.cost «C» (S.oldMarks + S.taps .idle + S.reserve .idle m F g.r 500000) + ε
end State

/--
Entropy calibration at input s. This is all we'll need about the
packet construction in the last step of spectral synthesis.
-/
def Calibrated (s : Input «K») «C»   :=
  R U t s.band.width < t → t < U →
  (Q v V s.flag v «w» / 2 < t) →
  (Q v t + V s.flag v «w» / 2 < U) →
  R small «M» OVal «M» →
  ∀ᶠ r : Rate in atTop, tail g atTop ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      («S» : State s q A) (m : ℕ),
      OVal m ∧ «M» ∣ m ∧ S.Good «C» U t small g (r.r <| -500) m
end
open Matrix
section
variable {«K»} [Field «K»] [NumberField «K»] {m : ℕ}

/-- The last two rows transmit a multiple of y plus a linear combination of the ciphers.
The other rows allow completion to a unimodular matrix. -/
structure Trans (s : Input «K») where
  N : ℕ
  pos : OVal N
  A : Matrix _ _ <| 𝓞 «K»
  mat : Matrix F Coord s.m F Coord s.m <| 𝓞 «K»
  unit : IsUnit mat
  row : Q i mat F .inr i = T N F 𝓞 «K» • cipher s F .inr i
      + S j A i j • cipher s F .inl j

def Act.neg (s: Input «K») (U t : ℝ) («T» : Trans s) : Act «K» s.m :=
    .xOnly T.mat <| pureH s (-U) <| -t
variable (s : Input «K») (U t v «T»)

lemma cipher_det : V cipher s det = 1 := by
  rw [cipher, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]

lemma cipherFlag_det : X cipherFlag s v det = 1 := by
  rw [cipherFlag, det_fromBlocks_zero₂₁, det_one, one_mul]
  change (Int.castRingHom _ |>.mapMatrix _).det = 1
  rw [← RingHom.map_det, s.flag v |>.det, _root_.map_one]
lemma cipherFlag_unit : IsUnit <| cipherFlag s v := by simp [isUnit_iff_isUnit_det, cipherFlag_det]
namespace Act
omit [NumberField «K»] in
lemma idle_unit : IsUnit (idle : Act «K» m).mat := isUnit_one

omit [NumberField «K»] in
lemma xOnly_unit {«M» : P Matrix <| 𝓞 «K»} (hM : IsUnit «M») (h : Coord m → ℝ) :
    IsUnit X xOnly «M» h mat := by
  simpa [xOnly]

lemma pure_unit : IsUnit (Act.pure s U t).mat := xOnly_unit F (ν s by
  rw [isUnit_iff_isUnit_det, cipher_det]; exact
isUnit_one) s _
lemma neg_unit : IsUnit (Act.neg s U t «T»).mat := xOnly_unit T.unit _

lemma mix_unit : IsUnit (Act.mix s U t v).mat := by
  simp [isUnit_iff_isUnit_det, mix, cipherFlag_det]

lemma pure_h_sum : S i (Act.pure s U t).h i = Fintype.card F XCoord s.m * U + 2 * t := by
  simp [ Act.pure, xOnly, pureH]

lemma mix_h_sum : S i (Act.mix s U t v).h i = Fintype.card F XCoord s.m * U + 2 * t := by
  simp [Act.mix, flagH]
  ring

lemma neg_h i : (Act.neg s U t «T»).h i = -(Act.pure s U t).h i := by
  rcases i with (i|i)|i <;> simp [Act.neg, Act.pure, xOnly, pureH]

lemma pure_h_mem {t U } (ht : Z t) (htu : t ≤ U) i :
    (Act.pure s U t).h i ∈ Set.Icc 0 U := by
  simp [Act.pure, xOnly, pureH] <;> grind

lemma mix_h_mem {t U } (ht : Z t - V s.flag v «w» /2) (htu : t + V s.flag v «w» /2 ≤ U)
    i : (Act.mix s U t v).h i ∈ Set.Icc 0 U := by
  have := s.flag v |>.w_nonneg
  rcases i with (i|i)|i
  simp [mix, flagH]; grind
  fin_cases i <;> simp [mix, flagH] <;> grind
  simp [mix]; grind

def idleVol «w» : (idle : Act «K» m).Vol «w» where
  len _ := logScale «w»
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
lemma idle_pred «w» : (idleVol («K» := «K») (m := m) «w»).pred = 0 := by simp [Vol.pred, idle]
end Act
end
variable {«K»} [Field «K»] [NumberField «K»]

/-- Price of an unmarked move (retaining older marks) including a reserve,
minus capacity budget for that reserve. -/
def State.resNet {s : Input «K»} {q A } [Fintype A]
    («S» : State s q A) «C» a m H   :=
  S.cost «C» (S.oldMarks + S.taps a + S.reserve a m H) - S.resCost a m H

def Polar (s : Input «K») «C»   :=
  ∀ {q } [NeZero q] {A } [Fintype A] [Nonempty A]
    («S» : State s q A) U t «T» m «M» H,
    Z t → t ≤ U → (Q x S.d x + U ≤ H) → «M» ≠ 0 → m * T.N ∣ «M» →
    2 * S.resNet «C» .idle «M» H + C U t * 2 * Module.finrank ℚ «K» * log T.N ≤
      S.resNet «C» W .pure s U t m H + S.cost «C» B S.oldMarks F S.taps (.neg s U t «T»)
