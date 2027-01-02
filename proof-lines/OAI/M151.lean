-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.SectorTap.Sweep
noncomputable section
variable (K : Type)
section
open NumberField Kronecker BigOperators Classical
  -- From OAI/NumberTheory/Beal/Calibration/Move.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/Calibration/Polar.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
abbrev _root_.Nat.XCoord m :=
  Fin m ⊕ Fin 2
abbrev _root_.Nat.calibrationCoord m :=
  Nat.XCoord m ⊕ Fin 2
abbrev _root_.Nat.calibrationLetter m :=
  m.calibrationCoord ⊕ Nat.calibrationCoord m
variable [Field K]
structure _root_.Nat.Act m where
  mat : Matrix m.calibrationLetter (Nat.calibrationLetter m) (𝓞 K)
  h : m.calibrationLetter → ℝ
def _root_.Real.logScale {m} : ℝ → Nat.calibrationLetter m → ℝ := fun w =>
  Sum.elim (fun _ => 0) w
variable [NumberField K] {m K} (s : Spectral.Input K) (U₁ t₁)
structure _root_.Nat.Act.Vol (a : Nat.Act K m) w where
  len : (K →+* ℂ) → m.calibrationLetter → ℝ
  lo : (K →+* ℂ) → Matrix _ _ ℂ
  rank : m.calibrationLetter → ℕ
  diag : ∀ σ i, lo σ i i = 1
  tri : ∀ σ i j, lo σ i j ≠ 0 → i = j ∨ rank j < rank i ∧ a.h i ≤ a.h j
  norm_sq :
    ∀ σ i,
        ∑ j, ‖(lo σ * a.mat.map (σ ·)) i j‖ ^ 2 * Real.exp (2 * Real.logScale w j) ≤
          Real.exp (2 * len σ i)
  total : ∀ σ, ∑ i, len σ i = ∑ j : m.calibrationLetter, w.logScale j
def _root_.Nat.Act.Vol.pred {a : Nat.Act K m} {w} (v : a.Vol w) :=
  ∑ i, a.h i * ∑ σ, v.len σ i
def _root_.Nat.Act.idle : Nat.Act K m :=
  .mk 1 fun _ => 0
def _root_.Matrix.xOnly :
    Matrix m.calibrationCoord m.calibrationCoord (𝓞 K) →
      FnR m.calibrationCoord → Nat.Act K m :=
  fun M h => ⟨.fromBlocks M 0 0 1, Sum.elim h fun _ => 0⟩
def _root_.Spectral.Input.calibrationCipher :
    Matrix s.m.calibrationCoord s.m.calibrationCoord (𝓞 K) :=
  .fromBlocks 1 (-s.L) 0 1
def _root_.Spectral.Input.cipherFlag (v : FinPlace K) :
    Matrix s.m.calibrationCoord s.m.calibrationCoord (𝓞 K) := .fromBlocks 1 (-s.L) 0
    <| s.flag v |>.mat.map (·)
def _root_.Spectral.Input.pureH : FnR s.m.calibrationCoord :=
  Sum.elim (fun _ => U₁) fun _ => t₁
def _root_.Spectral.Input.flagH : FinPlace K → FnR s.m.calibrationCoord := fun v =>
  Sum.elim (fun _ => U₁) ![t₁ + (s.flag v).w / 2, t₁ - (s.flag v).w / 2]
def _root_.Spectral.Input.actPure :=
  s.calibrationCipher.xOnly (s.pureH U₁ t₁)
def _root_.Spectral.Input.actMix : FinPlace K → s.m.Act K := fun v =>
  ⟨.fromBlocks (s.cipherFlag v) (s.cipherFlag v) 0 1, Sum.elim (s.flagH U₁ t₁ v) fun _ => 0⟩
structure _root_.Spectral.Input.State q A where
  P : Nat.Packet K q <| A × s.m.calibrationLetter
  B : Matrix A A <| 𝓞 K
  d : A → ℝ
  old : A → Multiset (Slot K)
  κ : ℝ
  κ_pos : 0 < κ
  top : ℝ
def _root_.Spectral.Input.currentSlots : Band → s.m.calibrationLetter → Multiset (Slot K) :=
  fun D i => (Finset.univ.filter fun τ => i = .inl (.inl (s.slot τ))).val.map fun xc => .mk xc D
variable {A₁ s} (S : s.State m A₁) (j₁ : A₁ × s.m.calibrationLetter)
def _root_.Spectral.Input.State.band :=
  Real.cyclicFreq.scale S.κ S.κ_pos
def _root_.Spectral.Input.State.oldSlots :=
  S.old j₁.1
def _root_.Spectral.Input.State.newSlots :=
  s.currentSlots S.band j₁.2
variable [Fintype A₁] (a : s.m.Act K) (m₁ : ℕ) (H) (S₁ : s.State m A₁)
def _root_.Spectral.Input.State.denom :=
  S.P.angle.ω * m * Fintype.card A₁
def _root_.Spectral.Input.State.oldMarks : S.P.env.Test K :=
  S.P.markers S.oldSlots S.top
def _root_.Spectral.Input.State.newMarks : S.P.env.Test K :=
  S.P.markers S.newSlots S.top
def _root_.Spectral.Input.State.marks :=
  S.oldMarks + S.newMarks
def _root_.Spectral.Input.State.taps := S.P.taps (S.B ⊗ₖ a.mat) fun j => S.d j.1 + a.h j.2
def _root_.Spectral.Input.State.reserve := S.P.taps (S.B ⊗ₖ a.mat) (fun _ => H) m₁
def _root_.Spectral.Input.State.resCost :=
  𝔼 x, ∑ i, (H - (S.d x + a.h i)) * (Module.finrank ℚ K * Real.log m₁)
def _root_.Spectral.Input.State.h :=
  𝔼 x, (Multiset.card (S.old x) : ℝ)
def _root_.Spectral.Input.State.width :=
  𝔼 x, (S.P.leaf (x, .inl (.inr 0))).width
def _root_.Spectral.Input.State.budget :=
  2 * Real.cyclicFreq.len * S.top *
    (Fintype.card s.m.calibrationLetter * S.h + Module.finrank ℚ K)
def _root_.Spectral.Input.State.b :=
  2 * Module.finrank ℚ K * S.width - 2 * Real.cyclicFreq.len * S.h
structure _root_.Spectral.Input.State.Regular (g : OAI.NumberTheory.Beal.Rate) ε where
  d_bounds x : S.d x ∈ Set.Icc 0 (g.r 12000)
  top : S.top = g.r 200000
  q_lo : g.n 10000000 ≤ m
  q_hi : m ≤ g.n 100000000
  eta : S.P.angle.η = g.r (-1000000000)
  width_le i : (S.P.leaf i).width ≤ g.r 510000
  width_flat x i j₁ : (S.P.leaf (x, .inl i)).width = (S.P.leaf (x, .inl j₁)).width
  shaped i : S.P.leaf i |>.Shaped ε
  count x : Multiset.card (S.old x) ≤ g.n 12000
  len x z : z ∈ S.old x → z.band.len = Real.cyclicFreq.len
  freq x z :
    z ∈ S.old x → z.band.lo / S.κ ∈ Set.Icc (Real.exp (g.r 49000)) (Real.exp (g.r 70000))
theorem _root_.Spectral.Input.State.denom_pos [Nonempty A₁] : 0 < m → 0 < S₁.denom := fun _ => by
  apply mul_pos (S₁.P.angle.omega_pos.mul_pos (by positivity))
  positivity
theorem _root_.Spectral.Input.State.newMarks_eq_sum :
    S₁.newMarks = ∑ x, ∑ τ, S₁.P.marker (x, .inl (.inl (s.slot τ))) ⟨τ, S₁.band⟩ S₁.top := by
  rw [Spectral.Input.State.newMarks, Nat.Packet.markers, Fintype.sum_prod_type]
  exact rfl.sum_congr fun x _ => by
    simp only [Spectral.Input.State.newSlots, Spectral.Input.currentSlots, Multiset.map_map]
    change ∑ i, ∑ τ ∈ _, _ = _
    simp [Finset.sum_filter, Finset.sum_comm]
theorem _root_.Spectral.Input.State.oldMarks_eq_sum :
    S₁.oldMarks = ∑ x, ∑ z : S₁.old x, ∑ i, S₁.P.marker (x, i) z S₁.top := by
  rw [Spectral.Input.State.oldMarks, Nat.Packet.markers, Fintype.sum_prod_type]
  apply rfl.sum_congr
  intros
  rw [Finset.sum_comm]
  exact rfl.sum_congr fun i _ => congrArg.infer1 Multiset.map_univ.infer2.symm
theorem _root_.Spectral.Input.State.oldMarks_pure : S₁.oldMarks.Pure :=
  S₁.P.markers_pure.infer2
theorem _root_.Spectral.Input.State.marks_pure : S₁.marks.Pure :=
  Cone.Env.Test.all_add.infer3 |>.mpr ⟨S₁.oldMarks_pure, S₁.P.markers_pure.infer2⟩
theorem _root_.Spectral.Input.State.taps_taps a : S₁.taps a |>.Taps :=
  S₁.P.taps_taps.infer3
theorem _root_.Spectral.Input.State.reserve_taps a q H : S₁.reserve a q H |>.Taps :=
  S₁.P.taps_taps.infer3
theorem _root_.Spectral.Input.State.sum_eq_denom (f : FnR A₁) :
    ∑ x, S₁.P.angle.ω * m * f x = S₁.denom * 𝔼 x, f x := by
  rw [Finset.mul_sum.infer3.symm, Fintype.card_mul_expect.infer1.symm, mul_assoc.infer3.symm]
  rfl
theorem _root_.Spectral.Input.State.h_nonneg : 0 ≤ S₁.h :=
  Finset.expect_nonneg (by simp)
section
variable {g ε S₁} (hr : S₁.Regular g ε)
def _root_.Spectral.Input.State.Regular.q_pos : 0 < m :=
  Trans.trans g.n_pos.infer1 hr.q_lo
def _root_.Spectral.Input.State.Regular.top_pos :=
  hr.top ▸ g.r_pos.infer1
variable [Nonempty A₁]
def _root_.Spectral.Input.State.Regular.denom_pos :=
  S₁.denom_pos hr.q_pos
include hr
theorem _root_.Spectral.Input.State.Regular.h_le : S₁.h ≤ g.r 12000 :=
  Finset.univ_nonempty.expect_le fun x _ =>
    Trans.trans (Nat.cast_le.mpr hr.count.infer1) g.cast_n.infer1
theorem _root_.Spectral.Input.State.Regular.avg_width_le : S₁.width ≤ g.r 510000 :=
  Finset.univ_nonempty.expect_le fun _ _ => hr.width_le.infer1
end
def _root_.Spectral.Input.State.cost (C : WindowPrice.TestPrice K)
    (T : S₁.P.env.Test K) :=
  C.cost T / S₁.denom
def _root_.Spectral.Input.State.pureTest U t :=
  S₁.marks + S₁.taps (s.actPure U t)
def _root_.Spectral.Input.State.mixTest U t v :=
  S₁.marks + S₁.taps (s.actMix U t v)
structure _root_.Spectral.Input.State.Good C U t (small : Finset _) g ε m extends
    S₁.Regular g ε where
  pure :
    S₁.cost C (S₁.pureTest U (t - Real.cyclicFreq.width)) ≤
      S₁.cost C (S₁.pureTest U t) -
          Real.cyclicFreq.width *
            (2 * S₁.b - Module.finrank ℚ K * (s.j + 2 * Real.cyclicFreq.len)) +
        ε
  mixed v :
    v ∈ small →
      S₁.cost C (S₁.mixTest U t v) ≤
        S₁.cost C (S₁.pureTest U t) +
            Module.finrank ℚ K * (2 * Real.cyclicFreq.len * t + (s.flag v).w * s.S v) +
          ε
  pureBare :
    S₁.cost C (S₁.taps (s.actPure U t)) ≤ S₁.cost C (S₁.pureTest U t) - S₁.budget + g.r 40000
  mixedBare v :
    v ∈ small →
      S₁.cost C (S₁.taps (s.actMix U t v)) ≤
        S₁.cost C (S₁.pureTest U t) - S₁.budget + g.r 40000
  sharp :
    S₁.cost C (S₁.oldMarks + S₁.taps .idle) + S₁.resCost .idle m (g.r 500000) ≤
      S₁.cost C (S₁.oldMarks + S₁.taps .idle + S₁.reserve .idle m (g.r 500000)) + ε
variable (s)
structure _root_.Spectral.Input.Trans where
  N : ℕ
  pos : 0 < N
  A : Matrix _ _ (𝓞 K)
  mat : Matrix s.m.calibrationCoord s.m.calibrationCoord (𝓞 K)
  unit : IsUnit mat
  row :
    ∀ i,
      mat (.inr i) =
        (N : 𝓞 K) • s.calibrationCipher (.inr i) + ∑ j, A i j • s.calibrationCipher (.inl j)
variable (U t : ℝ) (T : s.Trans) (v) {m₁}
def _root_.Spectral.Input.actNeg :=
  T.mat.xOnly (s.pureH (-U) (-t))
lemma _root_.Spectral.Input.cipher_det : s.calibrationCipher.det = 1 := by
  simp [Spectral.Input.calibrationCipher]
lemma _root_.Calibration.cipherFlag_det : (s.cipherFlag v).det = 1 := by
  simp [Spectral.Input.cipherFlag]
  change (Int.castRingHom.infer1.mapMatrix _).det = 1
  grind [RingHom.map_det.infer2.symm, s.flag.infer1.det]
def _root_.IsUnit.xOnly_unit {M : Matrix _ _ (𝓞 K)} (hM : IsUnit M)
    (h : FnR m₁.calibrationCoord) : IsUnit (M.xOnly h).mat := by simpa [Matrix.xOnly]
lemma _root_.Spectral.Input.pure_unit : IsUnit (s.actPure U t).mat :=
  IsUnit.xOnly_unit
    ((fun s => by simp [Matrix.isUnit_iff_isUnit_det, Spectral.Input.cipher_det]) s) _
lemma _root_.Spectral.Input.neg_unit : IsUnit (s.actNeg U t T).mat :=
  T.unit.xOnly_unit.infer1
lemma _root_.Nat.Act.mix_unit : IsUnit (s.actMix U t v).mat := by
  simp [Matrix.isUnit_iff_isUnit_det, Spectral.Input.actMix, Calibration.cipherFlag_det]
lemma _root_.Nat.Act.neg_h : (s.actNeg U t T).h v = -(s.actPure U t).h v := by
  rcases v with (v | v) | v <;>
    simp [Spectral.Input.actNeg, Spectral.Input.actPure, Matrix.xOnly, Spectral.Input.pureH]
variable {t U}
lemma _root_.LE.le.pure_h_mem (ht : 0 ≤ t) (htu : t ≤ U) i : (s.actPure U t).h i ∈ Set.Icc 0 U :=
  by simp [Spectral.Input.actPure, Matrix.xOnly, Spectral.Input.pureH] <;> grind
lemma _root_.Spectral.Input.mix_h_mem (ht : 0 ≤ t - (s.flag v).w / 2)
    (htu : t + (s.flag v).w / 2 ≤ U) i : (s.actMix U t v).h i ∈ Set.Icc 0 U := by
  have := s.flag v |>.w_nonneg
  rcases i with (i | i) | i <;> (try fin_cases i) <;>
      simp [Spectral.Input.actMix, Spectral.Input.flagH] <;>
    grind
def _root_.Real.idleVol : (Nat.Act.idle : Nat.Act K m₁).Vol H :=
  .mk _ (fun _ => 1) (fun _ => 0) (fun _ _ => Matrix.one_apply_eq.infer1) (by simpa
      [Matrix.one_apply])
    (by simp [Nat.Act.idle, Matrix.one_apply, apply_ite]) fun _ => rfl
variable {s} in
def _root_.Spectral.Input.State.resNet a q H :=
  S₁.cost v (S₁.oldMarks + S₁.taps a + S₁.reserve a q H) - S₁.resCost a q H
def _root_.Spectral.Input.Polar :=
  ∀ {q} [NeZero q] {A} [Fintype A] [Nonempty A] (S : s.State q A) U t T m M H,
    0 ≤ t →
      t ≤ U →
        (∀ x, S.d x + U ≤ H) →
          M ≠ 0 →
            m * T.N ∣ M →
              2 * S.resNet U₁ .idle M H +
                  (U - t) * 2 * Module.finrank ℚ K * Real.log T.N ≤
                S.resNet U₁ (s.actPure U t) m H +
                  S.cost U₁ (S.oldMarks + S.taps (s.actNeg U t T))
end
section
open Matrix NumberField Kronecker BigOperators
  -- Revised for ShortFLT9, adapted from OpenAI.
variable [Field K] [NumberField K] (s : Spectral.Input K) {M K} [AddCommGroup M]
def _root_.Spectral.Input.cipherVal [Module (𝓞 K) M] (x : s.m.calibrationCoord → M) i :=
  x (.inl i) - ∑ j, s.L i j • x (.inr j)
def _root_.Spectral.Input.flagVal v (x : s.m.calibrationCoord → M) i :=
  ∑ j, (s.flag v).mat i j • x (.inr j)
theorem _root_.Calibration.cipherFlag_mulVec v x :
    s.cipherFlag v *ᵥ x = Sum.elim (s.cipherVal x) (s.flagVal v x) := by
  simp only [Spectral.Input.cipherFlag, fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_add,
    neg_mulVec, sub_eq_add_neg.infer2.symm]
  congr
  ext
  simp [mulVec, Spectral.Input.flagVal]
variable {q A s} [Fintype A] (S : s.State q A) (j : A × q.Fin) (x a h m)
def _root_.Spectral.Input.State.primed i :=
  ∑ x', S.B j.1 x' * S.P.out (x', i) j.2 x
def _root_.Spectral.Input.State.X i :=
  S.primed j x <| .inl i
def _root_.Spectral.Input.State.Z i :=
  S.primed j x <| .inr i
def _root_.Spectral.Input.State.resp (a : s.m.Act K) j x :=
  a.mat *ᵥ S.primed j x
def _root_.Spectral.Input.State.ask (f : S.P.Assign → 𝓞 K) h (m := 0) :=
  Real.testTap (.mk S.P.angle.cut f S.P.typed.infer1 m) h
@[simp]
theorem _root_.Spectral.Input.State.scale_ask b : (S.ask x h m).scale b = S.ask x (b * h) m :=
  rfl
theorem _root_.Spectral.Input.State.packet_taps_eq :
    S.P.taps (S.B ⊗ₖ a.mat) h m = ∑ j, ∑ i, S.ask (S.resp a j · i) (h (j.1, i)) m := by
  have auxLemma j x i : S.P.row ((S.B ⊗ₖ a.mat) (j.1, i)) j.2 x = S.resp a j x i
  simp only [Nat.Packet.row, Fintype.sum_prod_type_right, kroneckerMap_apply,
    Spectral.Input.State.resp, mulVec, dotProduct, Spectral.Input.State.primed, Finset.mul_sum]
  grind
  rw [Nat.Packet.taps, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr with
  rw [Finset.sum_comm]
  simp [← auxLemma]
  rfl
theorem _root_.Spectral.Input.State.resp_pure :
    S.resp (s.actPure a h) j x =
      Sum.elim (Sum.elim (s.cipherVal (S.X j x)) (S.X j x <| .inr ·)) (S.Z j x) := by
  simp [Spectral.Input.actPure, Spectral.Input.State.resp, Matrix.xOnly,
    Spectral.Input.calibrationCipher, fromBlocks_mulVec, neg_mulVec, sub_eq_add_neg.infer2.symm]
  rfl
theorem _root_.Spectral.Input.State.sum_j_denom (f : FnR A) :
    ∑ j : A × q.Fin, S.P.angle.ω * f j.1 = S.denom * 𝔼 x, f x := by
  simp [← S.sum_eq_denom, Fintype.sum_prod_type, mul_assoc, mul_left_comm]
theorem _root_.Spectral.Input.State.sum_j_const [Nonempty A] :
    ∑ _ : A × q.Fin, S.P.angle.ω * x = S.denom * x := by simpa using S.sum_j_denom x
theorem _root_.Spectral.Input.State.denom_mul_resCost H :
    S.denom * S.resCost a m H =
      ∑ j : A × q.Fin,
        ∑ i, S.P.angle.ω * ((H - (S.d j.1 + a.h i)) * (Module.finrank ℚ K * Real.log m)) :=
  by grind [Spectral.Input.State.resCost, Spectral.Input.State.sum_j_denom, Finset.mul_sum]
variable {v : FinPlace K} {κ S} {L : v.ScaledModel κ} {W : L.series.World}
theorem _root_.Spectral.Input.State.sees_ask {x m H f} :
    W.Sees (S.ask f H m |>.read L) x ↔
      W.Assigns S.P.env x ∧ W.HasTapMod S.P.angle.cut H m fun i w => f <| x i w := by
  simp [Spectral.Input.State.ask]
  exact Cone.Env.Typed.sees_tapMod <| S.P.typed f
theorem _root_.Spectral.Input.State.sees_taps {x a} :
    W.Sees (S.taps a |>.read L) x ↔
      W.Assigns S.P.env x ∧
        ∀ j i,
            W.HasTapMod S.P.angle.cut (S.d j.1 + a.h i) 0 fun n w =>
              S.resp a j (x n w) i := by
  simp [Spectral.Input.State.taps, Spectral.Input.State.packet_taps_eq,
    Ultrafilter.Series.World.sees_finset_sup]
  simp_all [Spectral.Input.State.sees_ask]
end
  -- Revised for ShortFLT9, adapted from OpenAI.
lemma _root_.Real.finite_log_le x : {p : Nat.Primes | Real.log p.val ≤ x}.Finite :=
  (Set.finite_Iic.infer1.preimage Nat.Primes.coe_nat_injective.injOn).subset fun p hp =>
    Nat.le_floor <| Real.log_le_iff_le_exp (mod_cast p.property.pos) hp
def _root_.Real.primeEstimatePrimes x :=
  Real.finite_log_le x |>.toFinset
lemma _root_.PrimeEstimate.mem_primes {x p} :
    p ∈ x.primeEstimatePrimes ↔ Real.log p.val ≤ x := by simp [Real.primeEstimatePrimes]
open Classical BigOperators
  -- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.Angle.mem_leaf_of_double (a : Angle) {D r} : 2 * r ∈ D → r ∈ a.leaf D := fun h => by
  simp [Band.mem_iff]
  constructor <;> linarith [h.1, h.2, a.pos.mul_pos D.pos, a.pos.mul_pos D.hi_pos]
variable (κ) (E₁ : Band) (p : Nat.Primes)
def _root_.Real.cyclicFreq.echoDepth :=
  2 / Real.cyclicFreq.lo * (Real.log p.val / p.val)
def _root_.Real.cyclicFreq.echoProfile (r : ℝ) :=
  if 2 * r ∈ E₁ ∧ 2 * r / (κ * p.val) ∈ Real.cyclicFreq then κ * Real.log p.val / r else 0
def _root_.Real.cyclicFreq.echoAmount :=
  ∫ r, Real.cyclicFreq.echoProfile κ E₁ p r ∂Profile.logHaar
theorem _root_.Real.cyclicFreq.echoDepth_pos : 0 < Real.cyclicFreq.echoDepth p :=
  mul_pos (zero_lt_two.div_pos Real.cyclicFreq.pos)
    ((div_pos (Nat.prime_log_pos p)) (NumberTheory.prime_pos p))
section
variable {κ₁ : ℝ} (hk : 0 < κ₁) (E p₁ r)
include hk
theorem _root_.Real.cyclicFreq.profile_nonneg : 0 ≤ Real.cyclicFreq.echoProfile κ₁ E p₁ r := by
  unfold Real.cyclicFreq.echoProfile
  split <;> [rename_i h; exact le_rfl]
  exact
    (div_pos (hk.mul_pos (Nat.prime_log_pos p₁))
        (zero_lt_two.le.pos_of_mul_pos_right (E.mem_pos h.1))).le
theorem _root_.Real.cyclicFreq.le_depth :
    Real.cyclicFreq.echoProfile κ₁ E p₁ r ≤ Real.cyclicFreq.echoDepth p₁ := by
  unfold Real.cyclicFreq.echoProfile
  split <;> [rename_i h; exact Real.cyclicFreq.echoDepth_pos.infer1 |>.le]
  have := NumberTheory.prime_pos p₁
  rw [Real.cyclicFreq.echoDepth, div_mul_div_comm,
    div_le_div_iff₀ (zero_lt_two.le.pos_of_mul_pos_right (E.mem_pos h.1))
      (Real.cyclicFreq.pos.mul_pos this)]
  linear_combination Real.log p₁.val * le_div_iff₀ (by positivity) h.2.1
theorem _root_.LT.lt.echoWindow : Function.Window 0 <| Real.cyclicFreq.echoProfile κ₁ E p₁ := by
  have : Set.IsBand {r | _ ∈ E} := E.isBand.dilate zero_lt_two
  apply
    this.window.infer2 (fun r _ => Real.cyclicFreq.profile_nonneg hk ..) _ fun r _ =>
      Real.cyclicFreq.le_depth hk ..
  exact
    Measurable.ite (this.measurable.inter (Real.cyclicFreq.measurableSet.preimage (by fun_prop)))
      (by fun_prop) measurable_const
  intros
  exact ite_eq_right <| by grind
end
def _root_.Real.echoPrimes w :=
  Real.primeEstimatePrimes w |>.filter fun p => κ ≤ Real.log p.val ∧ Real.log p.val < w
variable {u w ε K}
theorem _root_.Echo.mem_primes :
    ε ∈ u.echoPrimes w ↔ u ≤ Real.log ε.val ∧ Real.log ε.val < w := by
  grind [Real.echoPrimes, PrimeEstimate.mem_primes]
def _root_.Spectral.Input.State.rebate [Field K] [NumberField K] {s : Spectral.Input K} [Fintype w]
    (S : s.State u w) p :=
  2 * 𝔼 x, ∑ z : S.old x, Real.cyclicFreq.echoAmount S.κ z.1.band p
lemma _root_.PrimeEstimate.th_eq x :
    Chebyshev.theta x.exp = ∑ p ∈ Real.primeEstimatePrimes x, Real.log p.val := by
  symm
  refine Finset.sum_bij.infer1 ?_ (fun _ _ _ _ => Subtype.ext) ?_ (by simp)
  all_goals simp [PrimeEstimate.mem_primes, Nat.le_floor_iff, Real.exp_nonneg]
  exact fun q h => .intro ⟨q.2.pos, Real.log_le_iff_le_exp NumberTheory.prime_pos.infer1 h⟩ q.2
  exact fun q h he hp => ⟨.mk q hp, (Real.log_le_iff_le_exp (Nat.cast_pos.mpr h)).mpr he, rfl⟩
theorem _root_.PrimeEstimate.theta :
    Filter.atTop.Tendsto (fun x => (∑ p ∈ x.log.primeEstimatePrimes, Real.log p.val) / x)
      (nhds 1) :=
  Chebyshev.tendsto_theta_div_atTop.congr' <| by
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [← PrimeEstimate.th_eq, Real.exp_log hx]
-- Adapted from lean/Factorial.lean, Dyadic.lean and Average.lean of FLT Short, edition Tuned
-- (https://github.com/nasqret/flt-short, commit f3d743841d8f, archive fermat-spectral-cut).
-- FLT Short project, coordinated by Bartosz Naskręcki. Apache 2.0. Modified for FLT.
namespace PrimeSum
open Real Finset Chebyshev
open scoped Nat
def M (n : ℕ) := ∑ p ∈ Nat.primesLE n, log p / (p - 1 : ℝ)
def C : ℝ := 2 * log 4 + 4
lemma log_fact (n : ℕ) : log (n ! : ℝ) =
    ∑ p ∈ Nat.primesLE n, ((n !).factorization p : ℝ) * log p := by
  have sub : (n !).factorization.support ⊆ Nat.primesLE n := by
    intro p hp
    have h := Finsupp.mem_support_iff.mp hp
    exact Nat.mem_primesLE.mpr ⟨le_of_not_gt fun h' => h
      (Nat.factorization_factorial_eq_zero_of_lt h'), Nat.prime_of_mem_primeFactors
        (by rwa [← Nat.support_factorization])⟩
  have E : n ! = ∏ p ∈ Nat.primesLE n, p ^ (n !).factorization p := by
    refine (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)).symm.trans ?_
    apply Finset.prod_subset sub
    intro p _ hp
    simp [Finsupp.notMem_support_iff.mp hp]
  have e := congrArg (fun z : ℕ => log (z:ℝ)) E
  simp only [Nat.cast_prod,Nat.cast_pow] at e
  rw [Real.log_prod (fun p hp => pow_ne_zero _
    (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero))] at e
  simpa only [Real.log_pow] using e
lemma lower {n : ℕ} (hn : 0 < n) : log n - 1 ≤ M n := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have hf : 0 < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have ht := Real.log_le_log (div_pos (pow_pos h n) hf)
    (Real.pow_div_factorial_le_exp _ h.le n)
  rw [log_exp, log_div (pow_pos h _).ne' hf.ne', log_pow, log_fact] at ht
  apply le_of_mul_le_mul_left _ h
  unfold M
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ p ∈ Nat.primesLE n, ((n !).factorization p : ℝ) * log p)
    (by linarith) (Finset.sum_le_sum fun p hp => ?_)
  have pr := (Nat.mem_primesLE.mp hp).2
  have h1 : (1:ℝ) < p := by exact_mod_cast pr.one_lt
  have dv := Nat.sub_one_mul_factorization_factorial (n := n) pr
  have b : ((p:ℝ)-1) * ((n !).factorization p : ℝ) ≤ n := by
    rw [← show ((p-1:ℕ):ℝ) = p-1 by rw [Nat.cast_sub pr.one_le, Nat.cast_one]]
    exact_mod_cast (show (p-1) * (n !).factorization p ≤ n by omega)
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < (p:ℝ) - 1)]
  linear_combination (log p) * b
lemma upper {n : ℕ} (hn : 0 < n) : M n ≤ log n + C := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have hf : 0 < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have ht := Real.log_le_log hf
    (show (n ! : ℝ) ≤ (n:ℝ)^n by exact_mod_cast n.factorial_le_pow)
  rw [log_pow] at ht
  have hb : n * M n ≤ log (n ! : ℝ) + Chebyshev.psi n + Chebyshev.theta n := by
    unfold M
    rw [log_fact, psi_eq_sum_mul_log_prime, theta_eq_sum_primesLE_log,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have pr := (Nat.mem_primesLE.mp hp).2
    have h1 : (1:ℝ) < p := by exact_mod_cast pr.one_lt
    have d := List.sum_le_card_nsmul (Nat.digits p n) (p-1)
      (fun x hx => Nat.le_sub_one_of_lt (Nat.digits_lt_base pr.one_lt hx))
    rw [Nat.length_digits _ _ pr.one_lt hn.ne', smul_eq_mul] at d
    have dv := Nat.sub_one_mul_factorization_factorial (n := n) pr
    have b : n ≤ ((p:ℝ)-1) * (((n !).factorization p : ℝ) + Nat.log p n + 1) := by
      have hh : n ≤ (p-1)*((n !).factorization p + Nat.log p n + 1) := by
        rw [add_assoc, mul_add, dv, mul_comm (p-1) (Nat.log p n + 1)]
        omega
      rw [← show ((p-1:ℕ):ℝ) = p-1 by rw [Nat.cast_sub pr.one_le, Nat.cast_one]]
      exact_mod_cast hh
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < (p:ℝ) - 1)]
    linear_combination (log p) * b
  apply le_of_mul_le_mul_left _ h
  unfold C
  linarith only [ht,hb,psi_le_const_mul_self h.le,theta_le_log4_mul_x h.le]
theorem long {b n : ℕ} (hn : 0 < n) (hb : n ≤ b) :
    n * log 2 - (C + 3) ≤
      ∑ p ∈ Nat.primesLE (2^(n-1)*b) \ Nat.primesLE b, log p / (p:ℝ) := by
  let m := 2^(n-1)*b
  have b0 := hn.trans_le hb
  have bm : b ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
  have inc := Nat.primesLE_mono bm
  have bb : (0:ℝ) < b := by exact_mod_cast b0
  have hh : log m = ((n:ℝ)-1)*log 2 + log b := by
    unfold m
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, log_mul (by positivity) bb.ne',
      log_pow, Nat.cast_sub hn, Nat.cast_one]
  have low : ((n:ℝ)-1) * log 2 - (C+1) ≤ M m - M b := by
    linarith only [lower (b0.trans_le bm),upper b0,hh]
  have le : b * (M m - M b) ≤ ((b:ℝ)+1) *
      ∑ p ∈ Nat.primesLE m \ Nat.primesLE b, log p / (p:ℝ) := by
    unfold M
    rw [← sum_sdiff_eq_sub inc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hp',hnp⟩ := Finset.mem_sdiff.mp hp
    have pr := (Nat.mem_primesLE.mp hp').2
    have bp : (b:ℝ) + 1 ≤ p := by
      exact_mod_cast Nat.lt_of_not_ge (fun h => hnp (Nat.mem_primesLE.mpr ⟨h,pr⟩))
    have h1 : (1:ℝ) < p := by linarith
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    linear_combination (log p) * bp
  have lc : 0 ≤ C := by unfold C; positivity
  have h2 : log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have nb : (n:ℝ) ≤ b := by exact_mod_cast hb
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < b + 1 by positivity)
  refine le_trans ?_ le
  have nn : (0:ℝ) ≤ n := by positivity
  linarith only [mul_le_mul_of_nonneg_left low bb.le,
    mul_le_mul_of_nonneg_left h2 bb.le, mul_le_mul_of_nonneg_left h2 nn, nb,lc]
end PrimeSum
namespace DyadicPay
open Real MeasureTheory
open scoped Classical
def mass (p : Nat.Primes) : ℝ := log p.val / p.val
theorem tile (E : Band) (he : E.hi = 2*E.lo) (x : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, if x / 2^j ∈ E then (1:ℝ) else 0) =
      if E.lo ≤ x ∧ x < 2^n * E.lo then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Band.mem_iff, le_div_iff₀ (by positivity),
      div_lt_iff₀ (by positivity), he, pow_succ]
    have h : E.lo ≤ 2^n * E.lo := le_mul_of_one_le_left E.pos.le (one_le_pow₀ (by norm_num))
    have h' : 0 < 2^n * E.lo := mul_pos (by positivity) E.pos
    rw [mul_comm E.lo, show 2 * E.lo * 2^n = 2^n * 2 * E.lo by ring]
    have h₂ : 2^n * E.lo < 2^n * 2 * E.lo := by linarith
    split_ifs <;> grind
variable (E : Band) {k : ℝ} (hk : 0 < k) (p : Nat.Primes)
include hk
theorem rescale (u : ℝ) :
    Real.cyclicFreq.echoProfile k E p (k*p.val/2*u) =
      if p.val*(k*u) ∈ E ∧ u ∈ Real.cyclicFreq then log p.val / p.val * (2 * u⁻¹) else 0 := by
  have := NumberTheory.prime_pos p
  rw [Real.cyclicFreq.echoProfile, show 2*(k*p.val/2*u)/(k*p.val) = u by field_simp,
    show 2*(k*p.val/2*u) = p.val*(k*u) by ring]
  split
  · rename_i h
    have := Real.cyclicFreq.mem_pos h.2
    field_simp
  · rfl
theorem nonneg (n : ℕ) :
    0 ≤ ∑ j ∈ Finset.range n, Real.cyclicFreq.echoAmount (k / 2^j) E p :=
  Finset.sum_nonneg fun j _ =>
    integral_nonneg (Real.cyclicFreq.profile_nonneg (by positivity) E p)
theorem one_prime (he : E.hi = 2*E.lo) (n : ℕ)
    (lo : 2 * E.lo ≤ p.val * k) (hi : p.val * k ≤ 2^n * E.lo) :
    (∑ j ∈ Finset.range n, Real.cyclicFreq.echoAmount (k / 2^j) E p) = 2 * mass p := by
  let f (j : ℕ) (u : ℝ) := Real.cyclicFreq.echoProfile (k / 2^j) E p (k / 2^j * p.val / 2*u)
  have pp := NumberTheory.prime_pos p
  have hs (j : ℕ) : 0 < k / 2^j := by positivity
  have hc (j : ℕ) : 0 < k / 2^j * p.val / 2 := by positivity
  have int (j : ℕ) (_ : j ∈ Finset.range n) : Integrable (f j) Profile.logHaar :=
    ((hc j).logHaar_integrable_mul (Real.cyclicFreq.echoProfile (k / 2^j) E p)).mpr
      (by simpa using ((hs j).echoWindow E p).logIntegrable)
  have row (u : ℝ) : ∑ j ∈ Finset.range n, f j u =
      (Real.cyclicFreq : Set ℝ).indicator (fun u => mass p * (2*u⁻¹)) u := by
    by_cases hu : u ∈ Real.cyclicFreq
    · have hp := mul_pos pp hk
      have u₁ : 2⁻¹ ≤ u := hu.1
      have u₂ : u < 1 := hu.2
      have H : E.lo ≤ p.val * k * u ∧ p.val * k * u < 2^n * E.lo :=
        ⟨by nlinarith, by nlinarith⟩
      rw [Set.indicator_of_mem (show u ∈ (Real.cyclicFreq : Set ℝ) from hu)]
      calc
        _ = (∑ j ∈ Finset.range n, if (p.val*k*u) / 2^j ∈ E then (1:ℝ) else 0) *
            (mass p * (2*u⁻¹)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold f
          rw [rescale E (hs j) p,
            show (p.val:ℝ)*(k / 2^j*u) = p.val*k*u/2^j by ring]
          simp [hu, mass, ite_mul]
        _ = _ := by rw [tile E he _ n, if_pos H, one_mul]
    · rw [Set.indicator_of_notMem (show u ∉ (Real.cyclicFreq : Set ℝ) from hu)]
      exact Finset.sum_eq_zero fun j _ => by
        unfold f
        rw [rescale E (hs j) p, if_neg (fun h => hu h.2)]
  calc
    _ = ∫ u, ∑ j ∈ Finset.range n, f j u ∂Profile.logHaar := by
      rw [integral_finsetSum _ int]
      exact Finset.sum_congr rfl fun j _ => ((hc j).logHaar_integral_mul _).symm
    _ = _ := by
      simp_rw [row]
      rw [integral_indicator Real.cyclicFreq.measurableSet, integral_const_mul,
        integral_const_mul, Real.cyclicFreq.integral_inv]
      norm_num [Real.cyclicFreq, Band.width, q]
      exact mul_comm _ _
def core (E : Band) (k : ℝ) (n : ℕ) (P : Finset Nat.Primes) :=
  P.filter fun p => 2 * E.lo ≤ p.val * k ∧ p.val * k ≤ 2^n * E.lo
def credit {α : Type} (H : Finset α) (B : α → Band) (w : α → ℝ) (P : Finset Nat.Primes)
    (t : ℝ) :=
  ∑ i ∈ H, w i * (2 * ∑ p ∈ P, Real.cyclicFreq.echoAmount t (B i) p)
theorem aggregate {α : Type} (H : Finset α) (B : α → Band) (w : α → ℝ) (P : Finset Nat.Primes)
    (shape : ∀ i ∈ H, (B i).hi = 2 * (B i).lo) (hw : ∀ i ∈ H, 0 ≤ w i) (n : ℕ) :
    (∑ i ∈ H, w i * (2 * ∑ p ∈ core (B i) k n P, 2 * mass p)) ≤
      ∑ j ∈ Finset.range n, credit H B w P (k / 2^j) := by
  unfold credit
  rw [Finset.sum_comm (s := Finset.range n)]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.mul_sum (s := Finset.range n), ← Finset.mul_sum (s := Finset.range n),
    Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  calc
    _ = ∑ p ∈ core (B i) k n P,
        ∑ j ∈ Finset.range n, Real.cyclicFreq.echoAmount (k / 2^j) (B i) p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨_,lo,hi'⟩ := Finset.mem_filter.mp hp
      exact (one_prime _ hk p (shape i hi) n lo hi').symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => nonneg _ hk p n)
end DyadicPay
namespace DyadicPay
open Real Finset
open scoped Classical
variable {k : ℝ} {n L : ℕ} {P : Finset Nat.Primes}
def error : ℝ := PrimeSum.C + 3
theorem interior (E : Band) (hk : 0 < k) (hn : 0 < n) (large : n ≤ 2 * E.lo / k)
    (cover : ∀ p : Nat.Primes, 2 * E.lo ≤ p.val * k → p.val * k ≤ 2^n * E.lo → p ∈ P) :
    n * log 2 - error ≤ ∑ p ∈ core E k n P, mass p := by
  let b := ⌊2 * E.lo / k⌋₊
  let S := Nat.primesLE (2^(n-1)*b) \ Nat.primesLE b
  let f (p : ℕ) := log p / (p:ℝ)
  have e0 : 0 ≤ 2 * E.lo / k := (div_pos (mul_pos two_pos E.pos) hk).le
  have incl : S ⊆ (core E k n P).image (·.val) := by
    intro p hp
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp h
    have low : 2 * E.lo ≤ p*k := by
      have t : b < p := Nat.lt_of_not_ge (fun e => h' (Nat.mem_primesLE.mpr ⟨e,pr⟩))
      exact ((div_lt_iff₀ hk).mp ((Nat.floor_lt e0).mp t)).le
    have high : p*k ≤ (2:ℝ)^n * E.lo := by
      have bound : (p:ℝ) ≤ 2^(n-1) * (b:ℝ) := by exact_mod_cast le
      have fl : (b:ℝ) * k ≤ 2 * E.lo := (le_div_iff₀ hk).mp (Nat.floor_le e0)
      calc
        _ ≤ 2^(n-1) * b * k := by gcongr
        _ ≤ 2^(n-1) * (2 * E.lo) := by rw [mul_assoc]; gcongr
        _ = _ := by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    exact mem_image.mpr ⟨⟨p,pr⟩,mem_filter.mpr ⟨cover ⟨p,pr⟩ low high,low,high⟩,rfl⟩
  have bnd : ∑ p ∈ S, f p ≤ ∑ p ∈ (core E k n P).image (·.val), f p := by
    refine sum_le_sum_of_subset_of_nonneg incl fun p hp _ => ?_
    obtain ⟨p,_,rfl⟩ := mem_image.mp hp
    exact div_nonneg (log_nonneg (by exact_mod_cast p.prop.one_le)) (by positivity)
  rw [sum_image fun (a : Nat.Primes) _ b _ h => Subtype.ext h] at bnd
  exact (PrimeSum.long hn (Nat.le_floor large)).trans bnd
theorem overhead (hL : 0 < L) (upper : ∀ p ∈ P, p.val ≤ L) :
    ∑ p ∈ P, Real.cyclicFreq.echoDepth p ≤ 4 * (log L + PrimeSum.C) := by
  have incl : P.image (·.val) ⊆ Nat.primesLE L := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact Nat.mem_primesLE.mpr ⟨upper q hq,q.prop⟩
  have step : ∑ p ∈ P, mass p ≤ PrimeSum.M L := by
    let f (p : ℕ) := log p / (p-1:ℝ)
    have h : ∑ p ∈ P.image (·.val), f p ≤ PrimeSum.M L := by
      refine sum_le_sum_of_subset_of_nonneg incl fun p hp _ => ?_
      have pr := (Nat.mem_primesLE.mp hp).2
      have h1 : (1:ℝ) ≤ p := by exact_mod_cast pr.one_le
      exact div_nonneg (log_nonneg h1) (by linarith)
    rw [sum_image fun (a : Nat.Primes) _ b _ h => Subtype.ext h] at h
    refine le_trans (sum_le_sum fun p _ => ?_) h
    have h1 : (1:ℝ) < p.val := by exact_mod_cast p.prop.one_lt
    unfold f
    exact div_le_div_of_nonneg_left (log_nonneg h1.le) (by linarith) (by linarith)
  have e (p : Nat.Primes) : Real.cyclicFreq.echoDepth p = 4 * mass p := by
    show 2 / (2:ℝ)⁻¹ * (log p.val / p.val) = 4 * (log p.val / p.val)
    norm_num
  simp only [e, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (step.trans (PrimeSum.upper hL)) (by norm_num)
theorem one_frequency {α : Type} (H : Finset α) (B : α → Band) (w : α → ℝ)
    (hk : 0 < k) (hn : 0 < n)
    (shape : ∀ i ∈ H, (B i).hi = 2 * (B i).lo) (hw : ∀ i ∈ H, 0 ≤ w i)
    (large : ∀ i ∈ H, n ≤ 2 * (B i).lo / k)
    (cover : ∀ i ∈ H, ∀ p : Nat.Primes, 2 * (B i).lo ≤ p.val * k →
      p.val * k ≤ 2^n * (B i).lo → p ∈ P)
    (hL : 0 < L) (upper : ∀ p ∈ P, p.val ≤ L)
    {μ ε : ℝ} (hm : 0 ≤ μ)
    (budget : 4 * error * (∑ i ∈ H, w i) + n * (μ * (4 * (log L + PrimeSum.C))) ≤ n * ε) :
    ∃ j < n, 4 * log 2 * (∑ i ∈ H, w i) - ε ≤
      credit H B w P (k / 2^j) - μ * ∑ p ∈ P, Real.cyclicFreq.echoDepth p := by
  by_contra! h
  have t := sum_lt_sum_of_nonempty (s := range n) ⟨0, mem_range.mpr hn⟩
    fun j hj => h j (mem_range.mp hj)
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at t
  have i : (∑ i ∈ H, w i) * (2 * (2 * (n * log 2 - error))) ≤
      ∑ i ∈ H, w i * (2 * ∑ p ∈ core (B i) k n P, 2 * mass p) := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ zero_le_two) (hw i hi)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (interior _ hk hn (large i hi) (cover i hi)) zero_le_two
  linarith [aggregate hk H B w P shape hw n, mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (overhead hL upper) hm) n.cast_nonneg]
end DyadicPay
