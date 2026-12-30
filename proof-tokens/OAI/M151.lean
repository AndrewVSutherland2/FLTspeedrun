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
local notation "ΣK" => μ
structure _root_.Nat.Act m where
  mat : Matrix m.calibrationLetter F Nat.calibrationLetter m ΣK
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
  «B» : Matrix A A <| ΣK
  d : A → ℝ
  old : A → Multiset F Slot «K»
  κ : ℝ
  κ_pos : OVal κ
  top : ℝ
def _root_.Spectral.Input.currentSlots : Band → s.m.calibrationLetter → Multiset F Slot «K» := μ D i
    (Finset.univ.filter ν τ i = .inl w .inl s.slot τ).val.map J F .«mk» D
variable {A₁ s} («S» : s.State m A₁) (j₁ : A₁ × s.m.calibrationLetter)
def _root_.Spectral.Input.State.band := Real.cyclicFreq.scale S.κ S.κ_pos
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
def _root_.Spectral.Input.State.budget := ν Real.cyclicFreq.len * S.top * B M F Fintype.card
  s.m.calibrationLetter S.h k
def _root_.Spectral.Input.State.b := ν k * S.width - ν Real.cyclicFreq.len * S.h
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
  len x z : z ∈ S.old x → z.band.len = Real.cyclicFreq.len
  freq x z : z ∈ S.old x → z.band.lo / S.κ ∈ Set.Icc w Real.exp g.r 49000 w Real.exp g.r 70000
theorem _root_.Spectral.Input.State.denom_pos [Nonempty A₁] : OVal m → OVal S₁.denom := by
  intro
  apply mul_pos p S₁.P.angle.omega_pos.mul_pos By.positivity
  positivity
theorem _root_.Spectral.Input.State.newMarks_eq_sum :
    S₁.newMarks = S x S τ S₁.P.marker fee x F .inl w .inl s.slot τ J L τ S₁.band S₁.top := by
  rw [Spectral.Input.State.newMarks, Nat.Packet.markers, Fintype.sum_prod_type]
  apply rfl.sum_congr
  intro x _
  simp only [Spectral.Input.State.newSlots, Spectral.Input.currentSlots, Multiset.map_map]
  change (p S i L τ _ _)
  simp [Finset.sum_filter, Finset.sum_comm]
theorem _root_.Spectral.Input.State.oldMarks_eq_sum : S₁.oldMarks = S x ∑ z : S₁.old x, S i
    S₁.P.marker
    fee x i z S₁.top := by
  rw [Spectral.Input.State.oldMarks, Nat.Packet.markers, Fintype.sum_prod_type]
  apply rfl.sum_congr
  intros
  rw [Finset.sum_comm]
  exact rfl.sum_congr Local i congrArg.infer1 Multiset.map_univ.infer2.symm
theorem _root_.Spectral.Input.State.oldMarks_pure : S₁.oldMarks.Pure := S₁.P.markers_pure.infer2
theorem _root_.Spectral.Input.State.marks_pure : S₁.marks.Pure :=
  Cone.Env.Test.all_add.infer3 |>.mpr mk S₁.oldMarks_pure S₁.P.markers_pure.infer2
theorem _root_.Spectral.Input.State.taps_taps a : S₁.taps a |>.Taps := S₁.P.taps_taps.infer3
theorem _root_.Spectral.Input.State.reserve_taps a q H : S₁.reserve a q H |>.Taps := P
    S₁.P.taps_taps
    _
theorem _root_.Spectral.Input.State.sum_eq_denom (f : FnR A₁) : S x S₁.P.angle.ω * m * f x =
    S₁.denom
    * 𝔼 x, f x := by
  rw [Finset.mul_sum.infer3.symm, Fintype.card_mul_expect.infer1.symm, mul_assoc.infer3.symm]
  rfl
theorem _root_.Spectral.Input.State.h_nonneg : Z S₁.h := Finset.expect_nonneg By.simp
section
variable {g ε S₁} (hr : S₁.Regular g ε)
def _root_.Spectral.Input.State.Regular.q_pos : OVal m := g.n_pos.infer1 R hr.q_lo
def _root_.Spectral.Input.State.Regular.top_pos := hr.top ▸ g.r_pos.infer1
variable [Nonempty A₁]
def _root_.Spectral.Input.State.Regular.denom_pos := S₁.denom_pos hr.q_pos
include hr
theorem _root_.Spectral.Input.State.Regular.h_le : S₁.h ≤ g.r 12000 :=
  Finset.univ_nonempty.expect_le Local x Nat.cast_le.mpr hr.count.infer1 R g.cast_n.infer1
theorem _root_.Spectral.Input.State.Regular.avg_width_le : S₁.width ≤ g.r 510000 :=
  Finset.univ_nonempty.expect_le cap hr.width_le.infer1
end
def _root_.Spectral.Input.State.cost («C» : WindowPrice.TestPrice «K») («T» : S₁.P.env.Test «K») :=
    C.cost «T» / S₁.denom
def _root_.Spectral.Input.State.pureTest U t := S₁.marks + S₁.taps G s.actPure U t
def _root_.Spectral.Input.State.mixTest U t v := S₁.marks + S₁.taps W s.actMix U t v
structure _root_.Spectral.Input.State.Good «C» U t (small : Finset _)
    g ε m extends S₁.Regular g ε where
  pure : S₁.cost «C» G S₁.pureTest U C t Real.cyclicFreq.width ≤ S₁.cost «C» G S₁.pureTest U t -
      Real.cyclicFreq.width * C
    M 2 S₁.b M G Module.finrank ℚ «K» B s.j M 2 Real.cyclicFreq.len + ε
  mixed v : v ∈ small → S₁.cost «C» W S₁.mixTest U t v ≤ S₁.cost «C» G S₁.pureTest U t + k * B M
      M 2
    Real.cyclicFreq.len t M V s.flag v «w» F s.S v + ε
  pureBare : S₁.cost «C» F S₁.taps G s.actPure U t ≤ S₁.cost «C» G S₁.pureTest U t - S₁.budget + g.r
    40000
  mixedBare v : v ∈ small → S₁.cost «C» F S₁.taps W s.actMix U t v ≤ S₁.cost «C» G S₁.pureTest U t -
    S₁.budget + g.r 40000
  sharp : S₁.cost «C» B S₁.oldMarks F S₁.taps .idle + S₁.resCost .idle m F g.r 500000 ≤ S₁.cost «C»
    (S₁.oldMarks + S₁.taps .idle + S₁.reserve .idle m F g.r 500000) + ε
variable (s)
def _root_.Spectral.Input.Calibrated := R U t Real.cyclicFreq.width < t → t < U →
    (Q v V s.flag v «w» /
  2 < t) → (Q v t + V s.flag v «w» / 2 < U) → Q small J OVal «M» ∀ᶠ r : OAI.NumberTheory.Beal.Rate
  in Filter.atTop, tail g Filter.atTop E q E A ∃ (_ : Fintype A) (_ : Nonempty A) («S» : s.State q
  A) , J E m «M» ∣ m ∧ S.Good U₁ U t small g F r.r J M 500 m
structure _root_.Spectral.Input.Trans where
  N : ℕ
  pos : OVal N
  A : P Matrix ΣK
  mat : Matrix s.m.calibrationCoord s.m.calibrationCoord ΣK
  unit : IsUnit mat
  row : Q i mat F .inr i = T N ΣK • s.calibrationCipher F .inr i
      + S j A i j • s.calibrationCipher F .inl j
variable (U t : ℝ) («T» : s.Trans)
def _root_.Spectral.Input.actNeg := T.mat.xOnly G s.pureH J M U L t
lemma _root_.Spectral.Input.cipher_det : G s.calibrationCipher.det := by
  simp [Spectral.Input.calibrationCipher]
variable (v) {m₁}
lemma _root_.Calibration.cipherFlag_det : G V s.cipherFlag v det := by
  simp [Spectral.Input.cipherFlag]
  change V Int.castRingHom.infer1.mapMatrix _ det = 1
  grind [RingHom.map_det.infer2.symm, s.flag.infer1.det]
def _root_.Nat.Act.idle_unit : IsUnit (Nat.Act.idle : Nat.Act «K» m₁).mat := isUnit_one
def _root_.IsUnit.xOnly_unit {«M» : P Matrix μ} (hM : IsUnit «M») (h : FnR m₁.calibrationCoord) :
    IsUnit V «M».xOnly h mat := by
  simpa [Matrix.xOnly]
lemma _root_.Spectral.Input.pure_unit : IsUnit X s.actPure U t mat := IsUnit.xOnly_unit F ν s by
  simp [Matrix.isUnit_iff_isUnit_det, Spectral.Input.cipher_det] s _
lemma _root_.Spectral.Input.neg_unit : IsUnit (s.actNeg U t «T»).mat := T.unit.xOnly_unit.infer1
lemma _root_.Nat.Act.mix_unit : IsUnit (s.actMix U t v).mat := by
  simp [Matrix.isUnit_iff_isUnit_det, Spectral.Input.actMix, Calibration.cipherFlag_det]
lemma _root_.Nat.Act.neg_h : (s.actNeg U t «T»).h v = -X s.actPure U t h v := by
  rcases v with (v|v)|v <;> simp [Spectral.Input.actNeg, Spectral.Input.actPure, Matrix.xOnly,
      Spectral.Input.pureH]

variable {t U}
lemma _root_.LE.le.pure_h_mem (ht : Z t) (htu : t ≤ U) i :
    X s.actPure U t h i ∈ Set.Icc 0 U := by
  simp [Spectral.Input.actPure, Matrix.xOnly, Spectral.Input.pureH] <;> grind
lemma _root_.Spectral.Input.mix_h_mem (ht : Z t - names V s.flag v «w») (htu : t + names V
    s.flag v «w» ≤ U) i : (s.actMix U t v).h i ∈ Set.Icc 0 U := by
  have := s.flag v |>.w_nonneg
  rcases i with (i|i)|i <;> (try fin_cases i) <;> simp [Spectral.Input.actMix,
      Spectral.Input.flagH] <;> grind
def _root_.Real.idleVol : (Nat.Act.idle : Nat.Act «K» m₁).Vol H :=
    ⟨_, k 1, k 0, cap Matrix.one_apply_eq.infer1, by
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
  congr
  ext
  simp [mulVec, Spectral.Input.flagVal]
variable {q A s} [Fintype A] («S» : s.State q A) (j : A × q.Fin) (x a h m)
def _root_.Spectral.Input.State.primed i := S x' S.B j.1 x' * S.P.out fee x' i j.2 x
def _root_.Spectral.Input.State.X i := S.primed j x <| .inl i
def _root_.Spectral.Input.State.Z i := S.primed j x <| .inr i
def _root_.Spectral.Input.State.resp (a : s.m.Act «K») j x := a.mat *ᵥ S.primed j x
def _root_.Spectral.Input.State.ask (f : S.P.Assign → 𝓞 «K») h (m := 0) :=
  Real.testTap L S.P.angle.cut f S.P.typed.infer1 m h
@[simp] theorem _root_.Spectral.Input.State.scale_ask   b :
    (S.ask x h m).scale b = S.ask x M b h m := rfl
theorem _root_.Spectral.Input.State.packet_taps_eq : S.P.taps (S.B ⊗ₖ a.mat) h m = S j S i S.ask
    (S.resp a j · i) F h fee j.1 i m := by
  have auxLemma j x i : S.P.row F (S.B ⊗ₖ a.mat) fee j.1 i j.2 x = S.resp a j x i
  simp only [Nat.Packet.row, Fintype.sum_prod_type_right, kroneckerMap_apply,
      Spectral.Input.State.resp, mulVec, dotProduct,
      Spectral.Input.State.primed, Finset.mul_sum]
  grind
  rw [Nat.Packet.taps, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr with
  rw [Finset.sum_comm]
  simp  [← auxLemma]
  rfl
theorem _root_.Spectral.Input.State.resp_pure : S.resp G s.actPure a h j x = Sum.elim G Sum.elim
    F s.cipherVal G S.X j x (S.X j x <| .inr ·) G S.Z j x := by
  simp [Spectral.Input.actPure, Spectral.Input.State.resp, Matrix.xOnly,
      Spectral.Input.calibrationCipher, fromBlocks_mulVec, neg_mulVec, sub_eq_add_neg.infer2.symm]
  rfl
theorem _root_.Spectral.Input.State.sum_j_denom (f : FnR A) : ∑ j : A × q.Fin, S.P.angle.ω * f j.1
    = S.denom * 𝔼 x, f x := by
  simp [← S.sum_eq_denom, Fintype.sum_prod_type, mul_assoc, mul_left_comm]
theorem _root_.Spectral.Input.State.sum_j_const [Nonempty A] : ∑ _ : A × q.Fin, S.P.angle.ω * x =
    S.denom * x := by
  simpa   using S.sum_j_denom x
theorem _root_.Spectral.Input.State.denom_mul_resCost H : S.denom * S.resCost a m H = ∑ j: A ×
    q.Fin,S i S.P.angle.ω * M C H (S.d j.1 + a.h i) (Module.finrank ℚ «K» * Real.log m):= by
  grind [Spectral.Input.State.resCost, Spectral.Input.State.sum_j_denom, Finset.mul_sum]
variable {v : FinPlace «K»} {κ «S»} {«L» : v.ScaledModel κ} {«W» : «L».series.World}
theorem _root_.Spectral.Input.State.sees_ask {x m H f} : W.Sees (S.ask f H m |>.read «L») x ↔
    W.Assigns S.P.env x ∧ W.HasTapMod S.P.angle.cut H m μ i «w» f <| x i «w» := by
  simp [Spectral.Input.State.ask]
  exact Cone.Env.Typed.sees_tapMod <| S.P.typed f
theorem _root_.Spectral.Input.State.sees_taps {x a} : W.Sees (S.taps a |>.read «L») x ↔ W.Assigns
    S.P.env x ∧ R j i W.HasTapMod S.P.angle.cut (S.d j.1 + a.h i) 0 μ n «w» S.resp a j G x n «w»
    i := by
  simp [Spectral.Input.State.taps, Spectral.Input.State.packet_taps_eq,
      Ultrafilter.Series.World.sees_finset_sup]
  simp_all [Spectral.Input.State.sees_ask]
end
-- Revised for ShortFLT9, adapted from OpenAI.
lemma _root_.Real.finite_log_le x : {«p» : Nat.Primes | Real.log p.val ≤ x}.Finite :=
    V Set.finite_Iic.infer1.preimage Nat.Primes.coe_nat_injective.injOn subset ν «p» names hp
        Nat.le_floor p Real.log_le_iff_le_exp by exact_mod_cast p.property.pos
def _root_.Real.primeEstimatePrimes x := Real.finite_log_le x |>.toFinset
lemma _root_.PrimeEstimate.mem_primes {x «p»} : «p» ∈ x.primeEstimatePrimes ↔ Real.log p.val ≤ x :=
    by simp [Real.primeEstimatePrimes]
structure _root_.PrimeEstimate.Result where
  theta : (J E c tail x Filter.atTop |L «p» x.primeEstimatePrimes F Real.log p.val - x.exp|
      ≤ p
      Real.exp x - c
      * √x)
open Classical BigOperators
-- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.Angle.mem_leaf_of_double (a : Angle) {D r} : ν r ∈ D → r ∈ a.leaf D := by
  intro h
  simp [Band.mem_iff]
  constructor <;> linarith [h.1, h.2, a.pos.mul_pos D.pos, a.pos.mul_pos D.hi_pos]
variable (κ) (E₁ : Band) («p» : Nat.Primes)
def _root_.Real.cyclicFreq.echoDepth := 2 / Real.cyclicFreq.lo * X F Real.log p.val p.val
def _root_.Real.cyclicFreq.echoProfile (r : ℝ) :=
  if ν r ∈ E₁ ∧ ν r/M κ p.val ∈ Real.cyclicFreq then κ * Real.log p.val / r else 0
def _root_.Real.cyclicFreq.echoAmount :=
    ∫ r, Real.cyclicFreq.echoProfile κ E₁ «p» r ∂Profile.logHaar
theorem _root_.Real.cyclicFreq.echoDepth_pos : OVal Real.cyclicFreq.echoDepth «p» :=
  mul_pos F zero_lt_two.div_pos Real.cyclicFreq.pos w w div_pos Nat.prime_log_pos «p»
    NumberTheory.prime_pos «p»
section
variable {κ₁ : ℝ} (hk : OVal κ₁) («E» p₁ r)
include hk
theorem _root_.Real.cyclicFreq.profile_nonneg : Z Real.cyclicFreq.echoProfile κ₁ «E» p₁ r := by
  unfold Real.cyclicFreq.echoProfile
  split <;> [rename_i h; exact le_rfl]
  exact X div_pos w hk.mul_pos Nat.prime_log_pos p₁ w zero_lt_two.le.pos_of_mul_pos_right E.mem_pos
      h.1 le
theorem _root_.Real.cyclicFreq.le_depth : Real.cyclicFreq.echoProfile κ₁ «E» p₁ r ≤
    Real.cyclicFreq.echoDepth p₁ := by
  unfold Real.cyclicFreq.echoProfile
  split <;> [rename_i h; exact Real.cyclicFreq.echoDepth_pos .. |>.le]
  have := NumberTheory.prime_pos p₁
  rw [Real.cyclicFreq.echoDepth, div_mul_div_comm,
      div_le_div_iff₀ w zero_lt_two.le.pos_of_mul_pos_right
      E.mem_pos h.1 F Real.cyclicFreq.pos.mul_pos this]
  linear_combination Real.log p₁.val * le_div_iff₀ By.positivity h.2.1
theorem _root_.LT.lt.echoWindow : Function.Window 0 <| Real.cyclicFreq.echoProfile κ₁ «E» p₁ := by
  have : Set.IsBand {r | _ ∈ «E»} := E.isBand.dilate zero_lt_two
  apply this.window.infer2 (Local r Real.cyclicFreq.profile_nonneg hk ..)
    _ Local r Real.cyclicFreq.le_depth hk ..
  exact Measurable.ite w this.measurable.inter Real.cyclicFreq.measurableSet.preimage By.fun_prop
    By.fun_prop measurable_const
  intros
  apply ite_eq_right
  grind
end
def _root_.Real.echoPrimes «w» :=
  Real.primeEstimatePrimes «w» |>.filter ν «p» κ ≤ Real.log p.val ∧ Real.log p.val < «w»
variable {«u» «w» ε «K»}
theorem _root_.Echo.mem_primes : ε ∈ «u».echoPrimes «w» ↔ «u» ≤ Real.log ε.val ∧ Real.log ε.val <
    «w» := by
  grind [Real.echoPrimes, PrimeEstimate.mem_primes]
def _root_.Real.Clear δ := Q v κ ≤ v → |L «p» v.primeEstimatePrimes F Real.log p.val - v.exp| ≤ δ *
    Real.exp v
theorem _root_.Real.Clear.sum_amount (h : Real.Clear «u» ε) {κ} (hk : OVal κ) «E» {η} : «u» ≤
    Real.log X E.lo κ - Real.cyclicFreq.hi.log →
    Real.log X E.lo κ - Real.cyclicFreq.lo.log + E.len ≤ «w» → E.len * ε * (Real.cyclicFreq.lo⁻¹
        +
        Real.cyclicFreq.hi⁻¹) ≤ η * Real.cyclicFreq.width →
        C E.len η * ν Real.cyclicFreq.width ≤ ∑ «p» ∈ «u».echoPrimes «w», Real.cyclicFreq.echoAmount
            κ
            «E» «p» := by
  intros
  have hi «p» (_ : «p» ∈ «u».echoPrimes «w»)  :=
      by simpa using hk.echoWindow «E» «p» |>.logIntegrable
  have := Real.cyclicFreq.pos
  have := Real.cyclicFreq.hi_pos
  calc
    _ ≤ ∫ r, Set.indicator «E» (k ν C Real.cyclicFreq.width M ε B Real.cyclicFreq.lo⁻¹
        Real.cyclicFreq.hi⁻¹) ν r ∂Profile.logHaar := by
      simp [zero_lt_two.logHaar_integral_mul, E.measurableSet.integral_indicator, E.logHaar_real]
      linarith
    _ ≤ _ := by
      apply MeasureTheory.integral_mono (zero_lt_two.logHaar_integrable_mul.infer1 K mpr
          E.measurableSet.integrable_indicator_iff.mpr E.logHaar_lt_top.ne.integrableOn_const) <|
            By.fun_prop
      intro r
      beta_reduce
      by_cases hr : ν r ∈ «E»
      rw [hr.indicator_of_mem]
      have  := w zero_lt_two.le.pos_of_mul_pos_right E.mem_pos hr
      have hx : «u» ≤ Real.log (ν r / κ / Real.cyclicFreq.hi)
      rw [Real.log_div By.positivity By.positivity, Real.log_div By.positivity By.positivity]
      linarith [hr.1.log_le_log E.pos, E.pos.ne'.log_div hk.ne']
      have hy : Real.log (ν r / κ / Real.cyclicFreq.lo) < «w»
      rw [Real.log_div By.positivity By.positivity, Real.log_div By.positivity By.positivity]
      linarith [Real.log_lt_log By.positivity hr.2, E.pos.ne'.log_div hk.ne', E.len_eq]
      have hxy : _ ≤ Real.log (ν r / κ / Real.cyclicFreq.lo) := Real.log_le_log
          By.positivity <| Real.cyclicFreq.pos.div_le_div_of_nonneg_left By.positivity
            Real.cyclicFreq.lt.le
      have h1 := h.infer1 hx
      have h2 := h.infer1 <| hx.trans hxy
      rw [Real.exp_log By.positivity] at h1 h2
      have hs : V Real.log (ν r / κ / Real.cyclicFreq.lo) primeEstimatePrimes \
          V Real.log (ν r / κ / Real.cyclicFreq.hi)
          primeEstimatePrimes ⊆ «u».echoPrimes «w»
      intro «p» hp
      simp  [PrimeEstimate.mem_primes] at hp
      exact Echo.mem_primes.mpr By.grind
      refine le_trans J <|
        Finset.sum_le_sum_of_subset_of_nonneg hs k cap Real.cyclicFreq.profile_nonneg hk ..
      refine le_trans J <| Finset.sum_le_sum μ «p» hp (if_pos M hr).ge
      rw [Finset.sum_div.infer3.symm, Finset.mul_sum.infer3.symm, Finset.sum_sdiff_eq_sub μ «p» hp
          PrimeEstimate.mem_primes.mpr <| (PrimeEstimate.mem_primes.mp hp).trans hxy,
              this.le_div_iff₀,
          hk.div_le_iff₀'.symm, Band.width]
      grind
      simp  [PrimeEstimate.mem_primes] at hp
      rw [Real.log_le_log_iff (NumberTheory.prime_pos «p») By.positivity, Real.log_lt_log_iff
          By.positivity <| NumberTheory.prime_pos «p»] at hp
      rwa [Band.mem_iff, div_div.infer3.symm,
          ← le_div_comm₀ (NumberTheory.prime_pos «p») Real.cyclicFreq.pos,
          ← div_lt_comm₀ Real.cyclicFreq.hi_pos <| NumberTheory.prime_pos «p»]
      grind [hr.indicator_of_notMem, Finset.sum_nonneg, Real.cyclicFreq.profile_nonneg]
    p _ := MeasureTheory.integral_finsetSum.infer1 hi
def _root_.Spectral.Input.State.rebate [NFld «K»] {s : Spectral.Input «K»} [Fintype «w»] («S» :
    s.State «u» «w») «p» := 2 * 𝔼 x , ∑ z : S.old x, Real.cyclicFreq.echoAmount S.κ z.1.band «p»
