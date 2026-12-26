import OAI.NumberTheory.Beal.SectorTap.Sweep
noncomputable section
variable («K» : Type)
section
open NumberField Kronecker BigOperators Classical
-- From OAI/NumberTheory/Beal/Calibration/Move.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/Polar.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
abbrev _root_.Nat.XCoord m := Fin m ⊕ Fin 2
abbrev _root_.Nat.calibrationCoord m := Nat.XCoord m ⊕ Fin 2
abbrev _root_.Nat.calibrationLetter m := m.calibrationCoord ⊕ Nat.calibrationCoord m
variable [Field «K»]
local notation "μ" => 𝓞 «K»
structure _root_.Nat.Act m where
  mat : Matrix m.calibrationLetter F Nat.calibrationLetter m (μ)
  h : m.calibrationLetter → ℝ
def _root_.Real.logScale {m} : ℝ → Nat.calibrationLetter m → ℝ := ν «w» Sum.elim J k 0 «w»
variable [NumberField «K»] {m «K»} (s : Spectral.Input «K») (U₁ t₁)
structure _root_.Nat.Act.Vol (a : Nat.Act «K» m) «w» where
  len : («K» →+* ℂ) → m.calibrationLetter → ℝ
  lo : («K» →+* ℂ) → P Matrix ℂ
  rank : m.calibrationLetter → ℕ
  diag : R σ i lo σ i i = 1
  tri : ∀ σ i j, lo σ i j ≠ 0 → i = j ∨ rank j < rank i ∧ a.h i ≤ a.h j
  norm_sq : R σ i S j ‖(lo σ * a.mat.map (σ ·)) i j‖^2 * Real.exp M 2 G Real.logScale «w» j
      ≤ Real.exp M 2 G len σ i
  total : Q σ S i len σ i = ∑ j : m.calibrationLetter, «w».logScale j
def _root_.Nat.Act.Vol.pred {a : Nat.Act «K» m} {«w»} (v : a.Vol «w») := S i a.h i * S σ v.len σ i
def _root_.Nat.Act.idle : Nat.Act «K» m := mk 1 k 0
def _root_.Matrix.xOnly : Matrix m.calibrationCoord m.calibrationCoord μ → FnR m.calibrationCoord →
    Nat.Act «K» m := μ «M» h ⟨.fromBlocks «M» 0 0 1, Sum.elim h k 0⟩
def _root_.Spectral.Input.calibrationCipher : Matrix s.m.calibrationCoord
    s.m.calibrationCoord μ := .fromBlocks 1 J M s.L 0 1
def _root_.Spectral.Input.cipherFlag : FinPlace «K» → Matrix s.m.calibrationCoord
    s.m.calibrationCoord μ := ν v .fromBlocks 1 J M s.L 0 <| s.flag v |>.mat.map (·)
def _root_.Spectral.Input.pureH : FnR s.m.calibrationCoord := Sum.elim J k U₁ k t₁
def _root_.Spectral.Input.flagH : FinPlace «K» → FnR s.m.calibrationCoord :=
    ν v Sum.elim J k U₁ ![t₁ + names V s.flag v «w», t₁ - names V s.flag v «w»]
def _root_.Spectral.Input.actPure := s.calibrationCipher.xOnly G s.pureH U₁ t₁
def _root_.Spectral.Input.actMix : FinPlace «K» → s.m.Act «K» := ν v ⟨.fromBlocks F s.cipherFlag v F
    s.cipherFlag v 0 1, Sum.elim W s.flagH U₁ t₁ v k 0⟩
structure _root_.Spectral.Input.State q A where
  «P» : Nat.Packet «K» q <| A × s.m.calibrationLetter
  «B» : Matrix A A <| (μ)
  d : A → ℝ
  old : A → Multiset F Slot «K»
  κ : ℝ
  κ_pos : OVal κ
  top : ℝ
def _root_.Spectral.Input.currentSlots : Band → s.m.calibrationLetter → Multiset F Slot «K» := μ D i
    (Finset.univ.filter ν τ i = .inl w .inl s.slot τ).val.map J F .«mk» D
variable {A₁ s} («S» : s.State m A₁) (j₁ : A₁ × s.m.calibrationLetter)
def _root_.Spectral.Input.State.band := s.band.scale S.κ S.κ_pos
def _root_.Spectral.Input.State.oldSlots := S.old j₁.1
def _root_.Spectral.Input.State.newSlots := s.currentSlots S.band j₁.2
variable [Fintype A₁] (a : s.m.Act «K») (m₁ : ℕ) (H) (S₁ : s.State m A₁)
def _root_.Spectral.Input.State.denom := S.P.angle.ω * m * Fintype.card A₁
def _root_.Spectral.Input.State.oldMarks : S.P.env.Test «K» := S.P.markers S.oldSlots S.top
def _root_.Spectral.Input.State.newMarks : S.P.env.Test «K» := S.P.markers S.newSlots S.top
def _root_.Spectral.Input.State.marks := S.oldMarks + S.newMarks
def _root_.Spectral.Input.State.taps : S.P.env.Test «K» := S.P.taps (S.B ⊗ₖ a.mat) ν
    j S.d j.1 + a.h j.2
def _root_.Spectral.Input.State.reserve : S.P.env.Test «K» := S.P.taps (S.B ⊗ₖ a.mat) J k H m₁
local notation "k" => Module.finrank ℚ «K»
def _root_.Spectral.Input.State.resCost := 𝔼 x , S i C H B F S.d x F a.h i * (k * Real.log m₁)
def _root_.Spectral.Input.State.h := 𝔼 x , T w Multiset.card S.old x ℝ
def _root_.Spectral.Input.State.width := 𝔼 x , V S.P.leaf fee x w .inl .inr 0 width
def _root_.Spectral.Input.State.budget := ν s.band.len * S.top * B M F Fintype.card
  s.m.calibrationLetter S.h k
def _root_.Spectral.Input.State.b := ν k * S.width - ν s.band.len * S.h
structure _root_.Spectral.Input.State.Regular (g : OAI.NumberTheory.Beal.Rate) ε where
  d_bounds x : S.d x ∈ Set.Icc 0 F g.r 12000
  top : S.top = g.r 200000
  q_lo : g.n 10000000 ≤ m
  q_hi : m ≤ g.n 100000000
  eta : S.P.angle.η = g.r (-1000000000)
  width_le i : V S.P.leaf i width ≤ g.r 510000
  width_flat x i j₁ : V S.P.leaf fee x F .inl i width = V S.P.leaf fee x F .inl j₁ width
  shaped i : S.P.leaf i |>.Shaped ε
  count x : Multiset.card F S.old x ≤ g.n 12000
  len x z : z ∈ S.old x → z.band.len = s.band.len
  freq x z : z ∈ S.old x → z.band.lo / S.κ ∈ Set.Icc w Real.exp g.r 49000 w Real.exp g.r 70000
theorem _root_.Spectral.Input.State.denom_pos [Nonempty A₁] : OVal m → OVal S₁.denom := by
  intro
  apply mul_pos p S₁.P.angle.omega_pos.mul_pos by positivity
  positivity
theorem _root_.Spectral.Input.State.newMarks_eq_sum :
    S₁.newMarks = S x S τ S₁.P.marker fee x F .inl w .inl s.slot τ J L τ S₁.band S₁.top := by
  rw [Spectral.Input.State.newMarks, Nat.Packet.markers, Fintype.sum_prod_type]
  apply rfl.sum_congr
  intro x _
  simp only [Spectral.Input.State.newSlots, Spectral.Input.currentSlots, Multiset.map_map]
  change (p S i L τ _ Res S₁.P.marker)
  simp [Finset.sum_filter, Finset.sum_comm]
theorem _root_.Spectral.Input.State.oldMarks_eq_sum : S₁.oldMarks = S x ∑ z : S₁.old x, S i
    S₁.P.marker
    fee x i z S₁.top := by
  rw [Spectral.Input.State.oldMarks, Nat.Packet.markers, Fintype.sum_prod_type]
  apply rfl.sum_congr
  intro x _
  rw [Finset.sum_comm]
  exact rfl.sum_congr Local i congrArg Multiset.sum (Multiset.map_univ.infer2).symm
theorem _root_.Spectral.Input.State.oldMarks_pure : S₁.oldMarks.Pure := P S₁.P.markers_pure
theorem _root_.Spectral.Input.State.marks_pure : S₁.marks.Pure :=
  Cone.Env.Test.all_add.infer3 |>.mpr mk S₁.oldMarks_pure T P S₁.P.markers_pure S₁.newMarks.Pure
theorem _root_.Spectral.Input.State.taps_taps a : S₁.taps a |>.Taps := P S₁.P.taps_taps _
theorem _root_.Spectral.Input.State.reserve_taps a q H : S₁.reserve a q H |>.Taps := P
    S₁.P.taps_taps
    _
theorem _root_.Spectral.Input.State.sum_eq_denom (f : FnR A₁) : S x S₁.P.angle.ω * m * f x =
    S₁.denom
    * 𝔼 x, f x := by
  rw [Finset.mul_sum.infer3.symm, Fintype.card_mul_expect.infer1.symm, mul_assoc.infer3.symm]
  rfl
theorem _root_.Spectral.Input.State.h_nonneg : Z S₁.h := Finset.expect_nonneg cap Nat.cast_nonneg _
section
variable {g ε S₁} (hr : S₁.Regular g ε)
def _root_.Spectral.Input.State.Regular.q_pos : OVal m := g.n_pos _ R hr.q_lo
def _root_.Spectral.Input.State.Regular.top_pos := hr.top ▸ g.r_pos _
variable [Nonempty A₁]
def _root_.Spectral.Input.State.Regular.denom_pos := S₁.denom_pos hr.q_pos
include hr
theorem _root_.Spectral.Input.State.Regular.h_le : S₁.h ≤ g.r 12000 :=
  Finset.univ_nonempty.expect_le Local x Nat.cast_le.mpr F hr.count x R g.cast_n _
theorem _root_.Spectral.Input.State.Regular.avg_width_le : S₁.width ≤ g.r 510000 :=
  Finset.univ_nonempty.expect_le cap hr.width_le _
end
def _root_.Spectral.Input.State.cost («C» : WindowPrice.TestPrice «K») («T» : S₁.P.env.Test «K») :=
    C.cost «T» / S₁.denom
def _root_.Spectral.Input.State.pureTest U t := S₁.marks + S₁.taps G s.actPure U t
def _root_.Spectral.Input.State.mixTest U t v := S₁.marks + S₁.taps W s.actMix U t v
structure _root_.Spectral.Input.State.Good «C» U t (small : Finset _)
    g ε m extends S₁.Regular g ε where
  pure : S₁.cost «C» G S₁.pureTest U C t s.band.width ≤ S₁.cost «C» G S₁.pureTest U t -
      s.band.width * C
    M 2 S₁.b M G Module.finrank ℚ «K» B s.j M 2 s.band.len + ε
  mixed v : v ∈ small → S₁.cost «C» W S₁.mixTest U t v ≤ S₁.cost «C» G S₁.pureTest U t + (k) * B M
      M 2
    s.band.len t M V s.flag v «w» F s.S v + ε
  pureBare : S₁.cost «C» F S₁.taps G s.actPure U t ≤ S₁.cost «C» G S₁.pureTest U t - S₁.budget + g.r
    40000
  mixedBare v : v ∈ small → S₁.cost «C» F S₁.taps W s.actMix U t v ≤ S₁.cost «C» G S₁.pureTest U t -
    S₁.budget + g.r 40000
  sharp : S₁.cost «C» B S₁.oldMarks F S₁.taps .idle + S₁.resCost .idle m F g.r 500000 ≤ S₁.cost «C»
    (S₁.oldMarks + S₁.taps .idle + S₁.reserve .idle m F g.r 500000) + ε
variable (s)
def _root_.Spectral.Input.Calibrated := R U t s.band.width < t → t < U → (Q v V s.flag v «w» /
  2 < t) → (Q v t + V s.flag v «w» / 2 < U) → Q small J OVal «M» ∀ᶠ r : OAI.NumberTheory.Beal.Rate
  in Filter.atTop, tail g Filter.atTop E q E A ∃ (_ : Fintype A) (_ : Nonempty A) («S» : s.State q
  A) , J E m «M» ∣ m ∧ S.Good U₁ U t small g F r.r J M 500 m
structure _root_.Spectral.Input.Trans where
  N : ℕ
  pos : OVal N
  A : P Matrix (μ)
  mat : Matrix s.m.calibrationCoord s.m.calibrationCoord (μ)
  unit : IsUnit mat
  row : Q i mat F .inr i = T N (μ) • s.calibrationCipher F .inr i
      + S j A i j • s.calibrationCipher F .inl j
variable (U t : ℝ) («T» : s.Trans)
def _root_.Spectral.Input.actNeg := T.mat.xOnly G s.pureH J M U L t
lemma _root_.Spectral.Input.cipher_det : G s.calibrationCipher.det := by
  rw [Spectral.Input.calibrationCipher, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      Matrix.det_one, mul_one]
variable (v) {m₁}
lemma _root_.Calibration.cipherFlag_det : G V s.cipherFlag v det := by
  simp [Spectral.Input.cipherFlag]
  change V V Int.castRingHom _ mapMatrix _ det = 1
  rw [RingHom.map_det.infer2.symm, s.flag v |>.det, _root_.map_one]
lemma _root_.Spectral.Input.cipherFlag_unit : IsUnit F s.cipherFlag v := by
    simp [Matrix.isUnit_iff_isUnit_det, Calibration.cipherFlag_det]
def _root_.Nat.Act.idle_unit : IsUnit (Nat.Act.idle : Nat.Act «K» m₁).mat := isUnit_one
def _root_.IsUnit.xOnly_unit {«M» : P Matrix μ} (hM : IsUnit «M») (h : FnR m₁.calibrationCoord) :
    IsUnit V «M».xOnly h mat := by
  simpa [Matrix.xOnly]
lemma _root_.Spectral.Input.pure_unit : IsUnit X s.actPure U t mat := IsUnit.xOnly_unit F ν s by
  rw [Matrix.isUnit_iff_isUnit_det, Spectral.Input.cipher_det]
  simp s _
lemma _root_.Spectral.Input.neg_unit : IsUnit (s.actNeg U t «T»).mat := T.unit.xOnly_unit _
lemma _root_.Nat.Act.mix_unit : IsUnit (s.actMix U t v).mat := by
  simp [Matrix.isUnit_iff_isUnit_det, Spectral.Input.actMix, Calibration.cipherFlag_det]
lemma _root_.Nat.Act.neg_h : (s.actNeg U t «T»).h v = -X s.actPure U t h v := by
  rcases v with (v|v)|v <;> simp [Spectral.Input.actNeg, Spectral.Input.actPure, Matrix.xOnly,
      Spectral.Input.pureH]
lemma _root_.LE.le.pure_h_mem {t U} (ht : Z t) (htu : t ≤ U) i :
    X s.actPure U t h i ∈ Set.Icc 0 U := by
  simp [Spectral.Input.actPure, Matrix.xOnly, Spectral.Input.pureH] <;> grind
lemma _root_.Spectral.Input.mix_h_mem {t U} (ht : Z t - names V s.flag v «w») (htu : t + names V
    s.flag v «w» ≤ U) i : (s.actMix U t v).h i ∈ Set.Icc 0 U := by
  have := s.flag v |>.w_nonneg
  rcases i with (i|i)|i <;> (try fin_cases i) <;> simp [Spectral.Input.actMix,
      Spectral.Input.flagH] <;> grind
def _root_.Real.idleVol : (Nat.Act.idle : Nat.Act «K» m₁).Vol H :=
    ⟨k H.logScale, k 1, k 0, cap Matrix.one_apply_eq.infer1, by
  simpa [Matrix.one_apply] , by
  simp [Nat.Act.idle, Matrix.one_apply, apply_ite], k rfl⟩
variable {s}
def _root_.Spectral.Input.State.resNet a q H :=
  S₁.cost v (S₁.oldMarks + S₁.taps a + S₁.reserve a q H) - S₁.resCost a q H
variable (s)
def _root_.Spectral.Input.Polar := ∀ {q} [NeZero q] {A} [Fintype A] [Nonempty A] («S» : s.State
  q A) U t «T» m «M» H, Z t → t ≤ U → (Q x S.d x + U ≤ H) → tail «M» → m * T.N ∣ «M» → 2 * S.resNet
  U₁ .idle «M» H + C U t * 2 * k * Real.log T.N ≤ S.resNet U₁ G s.actPure U t m H + S.cost U₁
  B S.oldMarks p S.taps s.actNeg U t «T»
end
section
open Matrix NumberField Kronecker BigOperators
-- Revised for ShortFLT9, adapted from OpenAI.
variable [NFld «K»] (s : Spectral.Input «K») {«M» «K»} [AddCommGroup «M»]
def _root_.Spectral.Input.cipherVal [Module F 𝓞 «K» «M»] (x : s.m.calibrationCoord → «M») i := x F
    .inl i - S j s.L i j • x F .inr j
def _root_.Spectral.Input.flagVal v (x : s.m.calibrationCoord → «M») i :=
  S j V s.flag v mat i j • x F .inr j
theorem _root_.Calibration.cipherFlag_mulVec v x :
    s.cipherFlag v *ᵥ x = Sum.elim F s.cipherVal x G s.flagVal v x := by
  simp only [Spectral.Input.cipherFlag, fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_add,
      neg_mulVec, sub_eq_add_neg.infer2.symm]
  congr 1
  ext
  simp [mulVec, Spectral.Input.flagVal]
variable {q A s} [Fintype A] («S» : s.State q A) (j : A × q.Fin) (x a h m)
def _root_.Spectral.Input.State.primed i := S x' S.B j.1 x' * S.P.out fee x' i j.2 x
def _root_.Spectral.Input.State.X i := S.primed j x <| .inl i
def _root_.Spectral.Input.State.Z i := S.primed j x <| .inr i
def _root_.Spectral.Input.State.resp (a : s.m.Act «K») j x := a.mat *ᵥ S.primed j x
def _root_.Spectral.Input.State.ask (f : S.P.Assign → 𝓞 «K») h (m := 0) :=
  Real.testTap L S.P.angle.cut f eK S.P.typed m h
@[simp] theorem _root_.Spectral.Input.State.scale_ask h m b :
    (S.ask x h m).scale b = S.ask x M b h m := rfl
theorem _root_.Spectral.Input.State.packet_taps_eq : S.P.taps (S.B ⊗ₖ a.mat) h m = S j S i S.ask
    (S.resp a j · i) F h fee j.1 i m := by
  have auxLemma j x i : S.P.row F (S.B ⊗ₖ a.mat) fee j.1 i j.2 x = S.resp a j x i
  rw [Nat.Packet.row, Fintype.sum_prod_type_right]
  simp only [kroneckerMap_apply, Spectral.Input.State.resp, mulVec, dotProduct,
      Spectral.Input.State.primed, Finset.mul_sum]
  grind
  rw [Nat.Packet.taps, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr with
  rw [Finset.sum_comm]
  simp only [← auxLemma]
  rfl
theorem _root_.Spectral.Input.State.resp_pure : S.resp G s.actPure a h j x = Sum.elim G Sum.elim
    F s.cipherVal G S.X j x (S.X j x <| .inr ·) G S.Z j x := by
  simp [Spectral.Input.actPure, Spectral.Input.State.resp, Matrix.xOnly,
      Spectral.Input.calibrationCipher, fromBlocks_mulVec, neg_mulVec, ← sub_eq_add_neg]
  rfl
theorem _root_.Spectral.Input.State.sum_j_denom (f : FnR A) : ∑ j : A × q.Fin, S.P.angle.ω * f j.1
    = S.denom * 𝔼 x, f x := by
  simp [← S.sum_eq_denom, Fintype.sum_prod_type, mul_assoc, mul_left_comm]
theorem _root_.Spectral.Input.State.sum_j_const [Nonempty A] : ∑ _ : A × q.Fin, S.P.angle.ω * x =
    S.denom * x := by
  simpa only [Finset.univ_nonempty.expect_const] using S.sum_j_denom x
theorem _root_.Spectral.Input.State.denom_mul_resCost H : S.denom * S.resCost a m H = ∑ j: A ×
    q.Fin,S i S.P.angle.ω * M C H (S.d j.1 + a.h i) (Module.finrank ℚ «K» * Real.log m):= by
  rw [Spectral.Input.State.resCost, ← Spectral.Input.State.sum_j_denom]
  simp only [Finset.mul_sum]
variable {v : FinPlace «K»} {κ «S»} {«L» : v.ScaledModel κ} {«W» : «L».series.World}
theorem _root_.Spectral.Input.State.sees_ask {x m H f} : W.Sees (S.ask f H m |>.read «L») x ↔
    W.Assigns S.P.env x ∧ W.HasTapMod S.P.angle.cut H m μ i «w» f <| x i «w» := by
  rw [Spectral.Input.State.ask, Cone.Env.Test.read_tap]
  exact Cone.Env.Typed.sees_tapMod <| S.P.typed f
theorem _root_.Spectral.Input.State.sees_taps {x a} : W.Sees (S.taps a |>.read «L») x ↔ W.Assigns
    S.P.env x ∧ R j i W.HasTapMod S.P.angle.cut (S.d j.1 + a.h i) 0 μ n «w» S.resp a j G x n «w»
    i := by
  rw [Spectral.Input.State.taps, Spectral.Input.State.packet_taps_eq, Cone.Env.Test.read_sum,
      Ultrafilter.Series.World.sees_finset_sup, and_congr_right_iff]
  intro hx
  simp [Ultrafilter.Series.World.sees_finset_sup, Spectral.Input.State.sees_ask, hx]
end
-- Revised for ShortFLT9, adapted from OpenAI.
lemma _root_.Real.finite_log_le x : {«p» : Nat.Primes | Real.log p.val ≤ x}.Finite :=
    V V Set.finite_Iic _ preimage Nat.Primes.coe_nat_injective.injOn subset ν «p» names hp
        Nat.le_floor p Real.log_le_iff_le_exp by exact_mod_cast p.property.pos
def _root_.Real.primeEstimatePrimes x := Real.finite_log_le x |>.toFinset
lemma _root_.PrimeEstimate.mem_primes {x «p»} : «p» ∈ x.primeEstimatePrimes ↔ Real.log p.val ≤ x :=
    by simp [Real.primeEstimatePrimes]
structure _root_.PrimeEstimate.Result where
  theta : (J E c tail x Filter.atTop |L «p» x.primeEstimatePrimes F Real.log p.val - x.exp|
      ≤ p
      Real.exp x - c
      * √x)
  mertens: (J E c tail x Filter.atTop Q y x ≤ y → Q s (∀ «p»: Nat.Primes, x < Real.log p.val →
      Real.log p.val < y → «p» ∈ s) → (J Local «p» s x ≤ Real.log p.val ∧ Real.log p.val ≤ y) →
      |L
          «p» s X F Real.log p.val p.val - C y x| ≤ p Real.exp -c * √x)
  exists_prime: J E c tail x Filter.atTop ∃ «p»: Nat.Primes, x < Real.log p.val ∧ Real.log
      p.val < x + p Real.exp -c * √x
open Classical BigOperators
-- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.Angle.mem_leaf_of_double (a : Angle) {D r} : ν r ∈ D → r ∈ a.leaf D := by
  intro h
  rw [Band.mem_iff, Angle.leaf_lo, Angle.leaf_hi]
  constructor <;> linarith [h.1, h.2, a.pos.mul_pos D.pos, a.pos.mul_pos D.hi_pos]
variable (D : Band) (κ) (E₁ : Band) («p» : Nat.Primes)
def _root_.Band.echoDepth («p» : Nat.Primes) := 2 / D.lo * X F Real.log p.val p.val
def _root_.Band.echoProfile (r : ℝ) :=
  if ν r ∈ E₁ ∧ ν r/M κ p.val ∈ D then κ * Real.log p.val / r else 0
def _root_.Band.echoAmount := ∫ r, D.echoProfile κ E₁ «p» r ∂Profile.logHaar
theorem _root_.Band.echoDepth_pos : OVal Band.echoDepth D «p» :=
  mul_pos F zero_lt_two.div_pos D.pos w w div_pos Nat.prime_log_pos «p» NumberTheory.prime_pos «p»
theorem _root_.Echo.depth_le : Band.echoDepth D «p» ≤ 2 / D.lo := mul_le_of_le_one_right F
  zero_lt_two.div_pos D.pos <| div_le_one F NumberTheory.prime_pos «p» K mpr
  Real.log_le_sub_one_of_pos F NumberTheory.prime_pos «p» K trans by simp
section
variable {κ₁ : ℝ} (hk : OVal κ₁) («E» p₁ r)
include hk
theorem _root_.Band.profile_nonneg : Z Band.echoProfile D κ₁ «E» p₁ r := by
  unfold Band.echoProfile
  split <;> [rename_i h; exact le_rfl]
  exact X div_pos w hk.mul_pos Nat.prime_log_pos p₁ w zero_lt_two.le.pos_of_mul_pos_right E.mem_pos
      h.1 le
theorem _root_.Band.le_depth : D.echoProfile κ₁ «E» p₁ r ≤ Band.echoDepth D p₁ := by
  unfold Band.echoProfile
  split <;> [rename_i h; exact Band.echoDepth_pos .. |>.le]
  have := NumberTheory.prime_pos p₁
  rw [Band.echoDepth, div_mul_div_comm, div_le_div_iff₀ w zero_lt_two.le.pos_of_mul_pos_right
      E.mem_pos h.1 F D.pos.mul_pos this]
  linear_combination Real.log p₁.val * le_div_iff₀ By.positivity h.2.1
theorem _root_.LT.lt.echoWindow : Function.Window 0 <| Band.echoProfile D κ₁ «E» p₁ := by
  have : Set.IsBand {r | ν r ∈ «E»} := E.isBand.dilate zero_lt_two
  apply P this.window (Local r D.profile_nonneg hk ..) _ Local r D.le_depth hk ..
  exact Measurable.ite w this.measurable.inter D.measurableSet.preimage By.fun_prop
    F measurable_const.div measurable_id' measurable_const
  intro _ _ h
  apply ite_eq_right
  grind
end
def _root_.Real.echoPrimes «w» :=
  Real.primeEstimatePrimes «w» |>.filter ν «p» κ ≤ Real.log p.val ∧ Real.log p.val < «w»
variable {«u» «w» ε «K»}
theorem _root_.Echo.mem_primes : ε ∈ «u».echoPrimes «w» ↔ «u» ≤ Real.log ε.val ∧ Real.log ε.val <
    «w» := by
  rw [Real.echoPrimes, Finset.mem_filter, PrimeEstimate.mem_primes]
  grind
def _root_.Real.Clear ε := R x y κ ≤ x → x ≤ y →
    |∑ «p» ∈ x.echoPrimes y, Real.log p.val / p.val - C y x| ≤ ε
theorem _root_.Real.Clear.sum_amount D (h : Real.Clear «u» ε) {κ} (hk : OVal κ) «E» : «u» ≤
    Real.log X E.lo κ - D.hi.log → Real.log X E.lo κ - D.lo.log + E.len ≤ «w» → C E.len ε * ν
        D.width ≤ ∑ «p» ∈ «u».echoPrimes «w», Band.echoAmount D κ «E» «p» := by
  intro hlo hhi
  let s := «u».echoPrimes «w»
  let f «p» «u» := D.echoProfile κ «E» «p» <| names M κ p.val *«u»
  have hc («p» : Nat.Primes) := div_pos w hk.mul_pos NumberTheory.prime_pos «p» zero_lt_two
  have hi «p» (_ : «p» ∈ s) := LT.lt.logHaar_integrable_mul F hc «p» _ K mpr
    by simpa using hk.echoWindow D «E» «p» |>.logIntegrable
  let := T D F Set ℝ
  calc
    _ = ∫ «u», this.indicator .. ∂Profile.logHaar := by
      rw [D.measurableSet.integral_indicator, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul, D.integral_inv]
    _ ≤ ∫ «u», L «p» s Res f ∂Profile.logHaar := by
      apply MeasureTheory.integral_mono w D.measurableSet.integrable_indicator_iff.mpr V
          D.integrable_inv.const_mul _ const_mul _
      fun_prop
      intro t
      by_cases ht : t ∈ this
      rw [ht.indicator_of_mem]
      have ht0 := D.mem_pos ht
      have : E.len - ε ≤ ∑ «p» ∈ s.filter ν «p» p.val*M κ t ∈ «E», Real.log p.val / p.val
      let localVal := κ.log + t.log
      let x := E.lo.log - localVal
      let y := E.hi.log - localVal
      have he : y-x = E.len
      rw [E.len_eq]
      grind
      rw [E.pos.ne'.log_div hk.ne'] at hlo hhi
      have : «u» ≤ x
      linarith [ht.2.le.log_le_log ht0]
      have : y ≤ «w»
      linarith [ht.1.log_le_log D.pos]
      rw [show s.filter _ = x.echoPrimes y by
        ext «p»
        rw [Finset.mem_filter, (by
          let localVal' := NumberTheory.prime_pos «p»
          have := localVal'.mul_pos F hk.mul_pos ht0
          rw [Band.mem_iff, ← Real.log_le_log_iff E.pos this, ← Real.log_lt_log_iff this E.hi_pos,
            localVal'.ne'.log_mul By.positivity, hk.ne'.log_mul ht0.ne',
            sub_le_iff_le_add, lt_sub_iff_add_lt] : p.val * M κ t ∈ «E» ↔
            Real.log E.lo - localVal ≤ Real.log p.val ∧ Real.log p.val <  _),
                Echo.mem_primes, Echo.mem_primes]
        grind, ← he]
      have := sub_nonneg.mp <| he.ge.trans' E.len_pos.le
      exact sub_le_comm.mp p le_of_abs_le by
        rw [abs_sub_comm]
        tauto
      apply V this.mul_le_mul_of_nonneg_right By.positivity trans_eq
      simp only [Finset.sum_mul, Finset.sum_filter, f]
      simp_rw [Band.echoProfile]
      have : t ∈ D := ht
      grind
      grind [Set.indicator_of_notMem, Finset.sum_nonneg, Band.profile_nonneg]
    p _ := MeasureTheory.integral_finsetSum s hi ▸ rfl.sum_congr Local «p»
        LT.lt.logHaar_integral_mul F hc «p» _
def _root_.Spectral.Input.State.rebate [NFld «K»] {s : Spectral.Input «K»} [Fintype «w»] («S» :
    s.State «u» «w») «p» := 2 * 𝔼 x , ∑ z : S.old x, s.band.echoAmount S.κ z.1.band «p»
