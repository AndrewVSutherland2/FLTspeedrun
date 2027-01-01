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
def _root_.Spectral.Input.Calibrated :=
  ∀ U t,
      Real.cyclicFreq.width < t →
        t < U →
          (∀ v, (s.flag v).w / 2 < t) →
            (∀ v, t + (s.flag v).w / 2 < U) →
              ∀ small M,
                  0 < M →
                    ∀ᶠ r : OAI.NumberTheory.Beal.Rate in Filter.atTop,
                      ∀ᶠ g in Filter.atTop,
                        ∃ q A,
                            ∃ (_ : Fintype A) (_ : Nonempty A) (S : s.State q A),
                              ∃ m, 0 < m ∧ M ∣ m ∧ S.Good U₁ U t small g (r.r (-500)) m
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
structure _root_.PrimeEstimate.Result where
  theta :
    ∃ c,
      0 < c ∧
        ∀ᶠ x in Filter.atTop,
          |∑ p ∈ x.primeEstimatePrimes, Real.log p.val - x.exp| ≤ Real.exp (x - c * √x)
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
def _root_.Real.Clear δ :=
  ∀ v, κ ≤ v → |∑ p ∈ v.primeEstimatePrimes, Real.log p.val - v.exp| ≤ δ * Real.exp v
theorem _root_.Real.Clear.sum_amount (h : Real.Clear u ε) {κ} (hk : 0 < κ) E {η} :
    u ≤ Real.log (E.lo / κ) - Real.cyclicFreq.hi.log →
      Real.log (E.lo / κ) - Real.cyclicFreq.lo.log + E.len ≤ w →
        E.len * ε * (Real.cyclicFreq.lo⁻¹ + Real.cyclicFreq.hi⁻¹) ≤ η * Real.cyclicFreq.width →
          (E.len - η) * (2 * Real.cyclicFreq.width) ≤
            ∑ p ∈ u.echoPrimes w, Real.cyclicFreq.echoAmount κ E p := by
  intros
  have hi p (_ : p ∈ u.echoPrimes w) := by
    simpa using hk.echoWindow E p |>.logIntegrable
  have := Real.cyclicFreq.pos
  have := Real.cyclicFreq.hi_pos
  calc
    _ ≤
        ∫ r,
          Set.indicator E
            (fun _ =>
              2 * (Real.cyclicFreq.width - ε * (Real.cyclicFreq.lo⁻¹ + Real.cyclicFreq.hi⁻¹)))
            (2 * r) ∂Profile.logHaar := by
      simp [zero_lt_two.logHaar_integral_mul, E.measurableSet.integral_indicator,
        E.logHaar_real]
      linarith
    _ ≤ _ := by
      apply
        MeasureTheory.integral_mono
            ((zero_lt_two.logHaar_integrable_mul.infer1).mpr
              (E.measurableSet.integrable_indicator_iff.mpr
                (E.logHaar_lt_top.ne.integrableOn_const eNorm_ne_top))) <|
          by fun_prop
      intro r
      simp only [Function.comp_apply]
      by_cases hr : 2 * r ∈ E
      rw [hr.indicator_of_mem]
      have := zero_lt_two.le.pos_of_mul_pos_right (E.mem_pos hr)
      have hx : u ≤ Real.log (2 * r / κ / Real.cyclicFreq.hi)
      rw [Real.log_div (by positivity) (Real.cyclicFreq.pos.trans Real.cyclicFreq.lt).ne',
        Real.log_div (by positivity) hk.ne']
      linarith [hr.1.log_le_log E.pos, E.pos.ne'.log_div hk.ne']
      have hy : Real.log (2 * r / κ / Real.cyclicFreq.lo) < w
      rw [Real.log_div (by positivity) Real.cyclicFreq.pos.ne',
        Real.log_div (by positivity) hk.ne']
      linarith [Real.log_lt_log (by positivity) hr.2, E.pos.ne'.log_div hk.ne', E.len_eq]
      have hxy : _ ≤ Real.log (2 * r / κ / Real.cyclicFreq.lo) :=
        Real.log_le_log (by positivity) <|
          Real.cyclicFreq.pos.div_le_div_of_nonneg_left (by positivity) Real.cyclicFreq.lt.le
      have h1 := h.infer1 hx
      have h2 := h.infer1 <| hx.trans hxy
      rw [Real.exp_log (by positivity)] at h1 h2
      have hs :
        (Real.log (2 * r / κ / Real.cyclicFreq.lo)).primeEstimatePrimes \
            (Real.log (2 * r / κ / Real.cyclicFreq.hi)).primeEstimatePrimes ⊆
          u.echoPrimes w
      intro p hp
      simp [PrimeEstimate.mem_primes] at hp
      exact Echo.mem_primes.mpr (by grind)
      refine
        le_trans ?_ <|
          Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
            Real.cyclicFreq.profile_nonneg hk ..
      refine le_trans ?_ <| Finset.sum_le_sum fun p hp => (if_pos <| .intro hr ?_).ge
      rw [Finset.sum_div.infer3.symm, Finset.mul_sum.infer3.symm,
        Finset.sum_sdiff_eq_sub fun p hp =>
          PrimeEstimate.mem_primes.mpr <| (PrimeEstimate.mem_primes.mp hp).trans hxy,
        this.le_div_iff₀, hk.div_le_iff₀'.symm, Band.width]
      grind
      simp [PrimeEstimate.mem_primes] at hp
      rw [Real.log_le_log_iff (NumberTheory.prime_pos p) (by positivity),
        Real.log_lt_log_iff (by positivity) <| NumberTheory.prime_pos p] at hp
      rwa [Band.mem_iff, div_div.infer3.symm, ←
        le_div_comm₀ (NumberTheory.prime_pos p) Real.cyclicFreq.pos, ←
        div_lt_comm₀ Real.cyclicFreq.hi_pos <| NumberTheory.prime_pos p]
      grind [hr.indicator_of_notMem, Finset.sum_nonneg, Real.cyclicFreq.profile_nonneg]
    _ = _ := MeasureTheory.integral_finsetSum _ hi
def _root_.Spectral.Input.State.rebate [Field K] [NumberField K] {s : Spectral.Input K} [Fintype w]
    (S : s.State u w) p :=
  2 * 𝔼 x, ∑ z : S.old x, Real.cyclicFreq.echoAmount S.κ z.1.band p
