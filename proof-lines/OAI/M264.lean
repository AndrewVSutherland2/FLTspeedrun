-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.Angle.Small
import OAI.M147
-- From OAI/NumberTheory/Beal/Width/Sphere.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Width/Shape.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Width/Setup.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Width/Gradient.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Width/Step.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Width/Result.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
local instance {ι α : Type} [Finite α] [Nonempty α] : FiniteFamily fun _ : ι => α :=
  FiniteFamily.mk
set_option synthInstance.maxHeartbeats 45000
noncomputable section
variable {D₁ : ℕ}
section
open NumberField Matrix Real Pointwise Kronecker
section
variable (K : Type) [Field K] [NumberField K]
open ComplexConjugate
def _root_.Width.fold (z : ℂ) :=
  z.re + z.im
def _root_.Width.base :=
  RingOfIntegers.basis K |>.reindex (equivReindex K).symm
def _root_.Width.Rmat : Matrix (K →+* ℂ) (K →+* ℂ) ℝ :=
  of fun σ i => Width.fold (σ (Width.base K i))
def _root_.Width.pack n : (n.Fin × (K →+* ℂ) → ℤ) ↪ Fin n → 𝓞 K
    where
  toFun a i := Width.base K |>.equivFun.symm _
  inj' _ _ h := funext fun (i, j) => Width.base K |>.equivFun.symm.injective (h.congrFun i) j
def _root_.Width.block n : Matrix (n.Fin × (K →+* ℂ)) (Fin n × (K →+* ℂ)) ℝ :=
  1 ⊗ₖ Width.Rmat K
def _root_.Width.sphereTerm :=
  ABC.logRootDiscriminant K / 2 - log (2 * π * exp 1) / 2
def _root_.Real.normalizedVol ε (n : ℕ) :=
  ((exp (2 * ε - 1)) * n) ^ n / n.factorial
def _root_.Real.widthRadius ε (n : ℕ) :=
  exp (Width.sphereTerm K + ε) * √(2 * n)
open BigOperators
def _root_.Function.ms {K : Type} [Field K] [NumberField K] (x : Fin D₁ → 𝓞 K) :=
  𝔼 i, 𝔼 σ : K →+* ℂ, ‖σ (x i)‖ ^ 2
end
open BigOperators Classical
section
variable {K Y : Type} [Fintype Y] (x₁ : Y)
def _root_.Function.miss (p : K → Y) : Y → ℝ := fun y =>
  @ite _ (y ∈ Set.range p) Classical.propDecidable.infer1 0 1
def _root_.Width.ker y :=
  (if x₁ = y then (Fintype.card Y : ℝ) else 0) - 1
theorem _root_.Width.expect_ker : 𝔼 y, Width.ker x₁ y = 0 := by
  simp [Fintype.expect_eq_sum_div_card, Width.ker]
variable [Field K] [NumberField K] (v₁ : FinPlace K)
def _root_.FinPlace.widthRes (v : FinPlace K) :=
  _ ⧸ v.asIdeal
instance : Field <| FinPlace.widthRes v₁ :=
  Ideal.Quotient.field.infer1
instance : Fintype <| FinPlace.widthRes v₁ :=
  @Fintype.ofFinite _ <| Ideal.finiteQuotientOfFreeOfNeBot.infer1 v₁.ne_bot
theorem _root_.FinPlace.widthRes.card :
    Fintype.card (FinPlace.widthRes v₁) = Ideal.absNorm v₁.asIdeal :=
  Nat.card_eq_fintype_card.symm.trans Ideal.absNorm_eq_natCard.infer1.symm
def _root_.FinPlace.resRed : 𝓞 K →+* FinPlace.widthRes v₁ :=
  Ideal.Quotient.mk v₁.asIdeal
theorem _root_.FinPlace.widthRes.red_surjective : Function.Surjective v₁.resRed :=
  Ideal.Quotient.mk_surjective
def _root_.FinPlace.widthStart :=
  log (Fintype.card (FinPlace.widthRes v₁)) / (2 * Module.finrank ℚ K)
theorem _root_.Width.start_pow :
    v₁.widthStart.exp ^ (2 * Module.finrank ℚ K) = Fintype.card (FinPlace.widthRes v₁) := by
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  rw [exp_nat_mul.infer2.symm, Nat.cast_mul, Nat.cast_ofNat, FinPlace.widthStart,
    mul_div_cancel₀.infer1 (mul_pos two_pos (Nat.cast_pos.mpr this)).ne',
    exp_log (Nat.cast_pos.mpr Fintype.card_pos)]
def _root_.RingHom.embO : (K →+* ℂ) → 𝓞 K →+* ℂ := fun σ => σ.comp (Algebra.algebraMap ..)
def _root_.Real.widthPower B (x : D₁.Fin → 𝓞 K) :=
  𝔼 i, 𝔼 σ, (1 + (‖RingHom.embO σ (x i)‖ + B) ^ 2)
def _root_.Real.Small C (x : D₁.Fin → 𝓞 K) :=
  ∀ i σ, ‖RingHom.embO σ <| x i‖ ≤ C
structure _root_.FinPlace.Candidates (v : FinPlace K) B L W C q d where
  X : Type
  [fin : Fintype X]
  vec : X ↪ Fin q → 𝓞 K
  size : L * (Fintype.card (FinPlace.widthRes v) : ℝ) ^ d ≤ Fintype.card X
  small x : Real.Small C <| vec x
  bound x : Real.widthPower B (vec x) ≤ W ^ 2
attribute [instance] FinPlace.Candidates.fin
variable {B₁ L W C₁ D₂ v₁}
theorem _root_.FinPlace.Candidates.encode :
    FinPlace.Candidates v₁ B₁ L W C₁ D₁ D₂ →
      0 ≤ B₁ →
        2 < L →
          0 ≤ C₁ →
            2 * C₁ < v₁.widthStart.exp ^ 2 →
              ∃ (T : Matrix ..) (f : (D₂.Fin → FinPlace.widthRes v₁) → D₁.Fin → 𝓞 K),
                (∀ y, T *ᵥ (v₁.resRed <| f y ·) = y) ∧
                  (∀ y, Real.Small (2 * C₁) <| f y) ∧
                    𝔼 y, B₁.widthPower (f y) ≤ (1 + 3 * L⁻¹) * W ^ 2 := by
  intro s hB hL hC hshort
  have := Fintype.card_pos_iff.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) s.size))
  have aux x y : Real.Small (2 * C₁) (s.vec x - s.vec y) := fun i σ => by
    simpa [two_mul] using Trans.trans norm_sub_le.infer2 (add_le_add s.small.infer3 s.small.infer3)
  let vf := fun x i => v₁.resRed (s.vec x i)
  have hv : vf.Injective
  refine fun x y h => s.vec.injective (funext fun i => sub_eq_zero.mp ?_)
  have : v₁.resRed (s.vec x i - s.vec y i) = 0
  simp
  exact sub_eq_zero.mpr (h.congrFun i)
  have h := aux x y i
  let x := s.vec x i - s.vec y i
  refine by_contra fun hne => lt_irrefl (Ideal.absNorm v₁.asIdeal : ℝ) ?_
  calc
    _ ≤ |(Algebra.norm ℤ x : ℝ)| := by
      exact_mod_cast
        Int.le_of_dvd (abs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hne)) <| by
          simpa using
            Int.dvd_natAbs.mpr
              (Ideal.absNorm_dvd_norm_of_mem (Ideal.Quotient.eq_zero_iff_mem.mp this))
    _ = ‖Algebra.algebraMap ℚ ℂ <| Algebra.norm ℚ (x : K)‖ := by simp [← Algebra.coe_norm_int]
    _ ≤ (2 * C₁) ^ Module.finrank ℚ K := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod]
      apply (Finset.prod_le_prod₀ (by simp) fun σ _ => h σ.toRingHom).trans_eq
      simp
    _ < _ ^ Module.finrank ℚ K :=
      hshort.pow_lt_pow_left₀ (by positivity) Module.finrank_pos.ne'
    _ = _ := by rw [pow_mul.infer3.symm, Width.start_pow, FinPlace.widthRes.card]
  obtain ⟨T, h⟩ :
    ∃ M : Matrix D₂.Fin ..,
      𝔼 y, Function.miss (M *ᵥ vf ·) y ≤
        Fintype.card (FinPlace.widthRes v₁) ^ D₂ / Fintype.card s.X := by
    let F := FinPlace.widthRes v₁
    let := D₂.Fin → F
    let p (M : Matrix D₂.Fin D₁.Fin F) x := M *ᵥ vf x
    have h x z : x ≠ z → 𝔼 i, Width.ker (p i x) (p i z) = 0
    intro h
    let ⟨j, hj⟩ := Function.ne_iff.mp <| hv.ne h
    let a := vf x - vf z
    have e (y : this) : 𝔼 i, Width.ker (i *ᵥ a) y = 𝔼 i, Width.ker (p i x) (p i z)
    let N := of fun i j' => if j' = j then -y i / a j else 0
    refine Fintype.expect_equiv (Equiv.addRight N) _ _ fun i => ?_
    have : N *ᵥ a = -y
    funext l
    simp [mulVec, dotProduct, N]
    exact div_mul_cancel₀.infer1 (sub_ne_zero.mpr hj)
    simp only [Width.ker, Equiv.coe_addRight, p, ← sub_eq_zero (a := (i + N) *ᵥ vf x),
      ← mulVec_sub]
    simp [add_mulVec, this, ← sub_eq_add_neg, sub_eq_zero, a, F]
    rw [← Fintype.expect_const (ι := this) <| 𝔼 i, Width.ker.infer2, ←
      rfl.expect_congr fun y _ => e y, Finset.expect_comm]
    simp [Width.expect_ker]
    have auxLemma (p : s.X → this) : 𝔼 y, p.miss y ≤ 𝔼 x, 𝔼 z, Width.ker (p x) (p z)
    have auxLemma (x z : this) : 𝔼 y, Width.ker x y * Width.ker z y = Width.ker x z
    simp only [Width.ker.eq_def z, mul_sub, mul_one, Finset.expect_sub_distrib, Width.expect_ker,
      sub_zero, mul_ite, MulZeroClass.mul_zero]
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq, ite_eq_left Finset.mem_univ.infer1,
      mul_div_cancel_right₀ _ (by positivity)]
    calc
      _ ≤ 𝔼 y, (𝔼 x, Width.ker (p x) y) ^ 2 := Finset.expect_le_expect fun y _ => by
        unfold Function.miss
        split
        positivity
        rename_i h
        have this x : p x ≠ y := by tauto
        simp [Width.ker, this]
      _ = _ := by
        simp_rw [pow_two, Finset.expect_mul, Finset.mul_expect]
        rw [Finset.expect_comm]
        apply rfl.expect_congr
        simp [Finset.expect_comm, auxLemma]
    simpa using
      Finset.exists_le_of_expect_le Finset.univ_nonempty <|
        by
        apply (Finset.expect_le_expect fun i _ => auxLemma (p i)).trans
        rw [Finset.expect_comm]
        exact Finset.univ_nonempty.expect_le fun x _ => by
          rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card]
          apply div_le_div_of_nonneg_right _ (by positivity)
          rw [Fintype.sum_eq_single x (by solve_by_elim)]
          simp [Width.ker, this, F]
  let P (x : D₁.Fin → 𝓞 K) := T *ᵥ fun i => v₁.resRed (x i)
  let p x := P <| s.vec x
  have : 𝔼 y, Function.miss .. ≤ L⁻¹ :=
    h.trans <|
      by
      rw [one_div.infer1.symm, div_le_div_iff₀ (by positivity) <| two_pos.trans hL, one_mul,
        mul_comm]
      exact s.size
  have e y :
    ∃ z, P z = y ∧ Real.Small (2 * C₁) z ∧ B₁.widthPower z ≤ (1 + 3 * p.miss y) * W ^ 2
  unfold Function.miss
  split
  rename_i hy
  obtain ⟨x, rfl⟩ := hy
  exact ⟨s.vec x, rfl, fun i σ => Trans.trans s.small.infer3
      (hC.le_mul_of_one_le_left one_le_two), by simpa using s.bound x⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b, p a - p b = y := by
    have : 𝔼 y, p.miss y < 1 / 2 :=
      this.trans_lt
        (by
          rw [one_div.infer1.symm]
          gcongr)
    generalize p = f at this ⊢
    obtain :=
      Finset.exists_lt_of_expect_lt Finset.univ_nonempty
        (by
          rw [Finset.expect_add_distrib,
            Fintype.expect_equiv (Equiv.addLeft y) (fun ξ₁ => f.miss (y + ξ₁)) _ fun _ => rfl]
          linarith : 𝔼 y, (Function.miss.infer2 + Function.miss f y) < 1)
    grind [Function.miss]
  refine ⟨_, ?_, aux a b, ?_⟩
  simp [p, P, ← mulVec_sub]
  rfl
  let localVal := s.vec b
  let := s.vec a
  have : B₁.widthPower (this - localVal) ≤ 2 * (B₁.widthPower this + B₁.widthPower localVal)
  simp [Real.widthPower, ← Finset.expect_add_distrib, Finset.mul_expect]
  refine Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun σ _ => ?_
  let c := σ.embO (this i)
  let := σ.embO (localVal i)
  nlinarith [norm_sub_le c this, norm_nonneg (c - this), sq_nonneg (‖c‖ - ‖this‖)]
  linarith [s.bound a, s.bound b]
  choose f hf hsmall hpow using e
  use T, f, hf, hsmall, (Finset.expect_le_expect fun y _ => hpow y).trans ?_
  rw [Finset.expect_mul.infer3.symm, Finset.expect_add_distrib, Fintype.expect_const,
    Finset.mul_expect.infer3.symm]
  gcongr
structure _root_.FinPlace.Shape (v : FinPlace K) (D q : ℕ) where
  d : ℕ
  len : q = 2 * d
  M : Matrix ..
  sig : (d.Fin → FinPlace.widthRes v) → q.Fin → 𝓞 K
  target x (i : q.Fin) : v.resRed ((M *ᵥ sig x) i) = if h : i.val < d then x ⟨i, h⟩ else 0
  sub_dvd x i : (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) i - x i
variable (S : FinPlace.Shape v₁ D₂ D₁)
def _root_.FinPlace.Shape.leaf : Nat.Leaf K D₁ :=
  .mk _ S.sig
theorem _root_.FinPlace.Shape.width : 0 < D₁ → S.leaf.width = v₁.widthStart := fun hq => by
  have := Nat.pos_of_mul_pos_left <| S.len ▸ hq
  change log (Fintype.card (S.d.Fin → FinPlace.widthRes v₁)) / _ = _
  simp [S.len, FinPlace.widthStart]
  field_simp
structure _root_.FinPlace.Shape.Bounds B ε C where
  mat i : Real.Small C <| S.M i
  signal x : Real.Small C <| S.sig x
  power_le :
    𝔼 x, Real.widthPower B (S.sig x) ≤ exp (v₁.widthStart + Width.sphereTerm K + ε) ^ 2
end
variable {K} [Field K]
section
structure _root_.Nat.widthLow (K : Type) [Field K] [NumberField K] D where
  gt : 1 < D
  ι : Type
  [fin : Fintype ι]
  v : ι → FinPlace K
  inj : v.Injective
  m : ι → ℕ
  pos : ∀ i, 0 < m i
  factor : Ideal.span {(D : 𝓞 K)} = ∏ i, (v i).asIdeal ^ m i
attribute [instance] Nat.widthLow.fin
variable [NumberField K]
section
variable (L : Nat.widthLow K D₁) (q) (b : ℕ) {q₁}
abbrev _root_.Nat.widthLow.prime :=
  L.v q |>.asIdeal
abbrev _root_.Nat.widthLow.k :=
  FinPlace.widthRes <| L.v q
abbrev _root_.Nat.widthLow.red : 𝓞 K →+* L.k q :=
  FinPlace.resRed.infer1
theorem _root_.Nat.widthLow.dvd_iff : (D₁ : 𝓞 K) ∣ q ↔ ∀ i, q ∈ L.prime i ^ L.m i := by
  rw [Ideal.mem_span_singleton.symm, L.factor, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  simp
  exact fun _ _ _ _ h =>
    (IsDedekindDomain.HeightOneSpectrum.isCoprime_of_ne _ _ (L.inj.ne h)).pow
theorem _root_.Nat.widthLow.prod_card :
    ∏ i, Fintype.card (L.k i) ^ L.m i = D₁ ^ Module.finrank ℚ K := by
  have := congrArg Ideal.absNorm L.factor
  simp_all [Algebra.norm_natCast, RingOfIntegers.rank, FinPlace.widthRes.card]
theorem _root_.Nat.widthLow.crt (n : FnN L.ι) (x : L.ι → _) :
    ∃ y, ∀ i, y - x i ∈ L.prime i ^ n i := by
  obtain ⟨y, h⟩ :=
    IsDedekindDomain.exists_forall_sub_mem_ideal.infer2 (fun i _ => L.v.infer1 |>.prime)
      (fun _ _ => fun _ _ => fun h e => h (L.inj (IsDedekindDomain.HeightOneSpectrum.ext e)))
      (x ·)
  use y, fun _ => h.infer1 Finset.mem_univ.infer1
theorem _root_.Nat.widthLow.exists_uniformizer :
    ∃ x, ∀ i, (L.v i).intValuation x = WithZero.exp (-1) := by
  choose x hx using (L.v · |>.intValuation_exists_uniformizer)
  obtain ⟨y, hy⟩ := L.crt ..
  exact .intro y fun i => by
      rw [← hx]
      apply Valuation.map_eq_of_sub_lt
      exact
        hx i ▸
          (Trans.trans ((((L.v i).intValuation_le_pow_iff_mem _) 2).mpr hy.infer1)
            (WithZero.exp_lt_exp.mpr (by decide)))
def _root_.Nat.widthLow.δ :=
  L.exists_uniformizer.choose
theorem _root_.Nat.widthLow.delta_pow_mem : L.δ ^ b ∈ L.prime q ^ b :=
  L.v q |>.intValuation_le_pow_iff_mem .. <| by
    simp [Nat.widthLow.δ, L.exists_uniformizer.choose_spec]
def _root_.Nat.widthLow.Prefix :=
  _ ⧸ L.prime q ^ (b + 1)
deriving CommRing
instance : Finite <| L.Prefix q b :=
  Ideal.finiteQuotientOfFreeOfNeBot.infer1 <| pow_ne_zero.infer1 (L.v q).ne_bot
def _root_.Nat.widthLow.clip : 𝓞 K →+* L.Prefix q b :=
  Ideal.Quotient.mk.infer1
theorem _root_.Nat.widthLow.clip_shift_zero x :
    L.clip q b (L.δ ^ b * x) = 0 ↔ L.red q x = 0 := by
  erw [Ideal.Quotient.eq_zero_iff_mem,
      IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem.infer3.symm]
  conv_lhs => lhs; simp [Nat.widthLow.δ, L.exists_uniformizer.choose_spec]
  erw [Nat.cast_add, neg_add, WithZero.exp_add, WithZero.exp_pos.mul_le_mul_iff_right₀,
    IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem, pow_one,
    Ideal.Quotient.eq_zero_iff_mem]
def _root_.Nat.widthLow.insertLast : L.k q →+ L.Prefix q b :=
  L.red q |>.toAddMonoidHom.liftOfSurjective FinPlace.widthRes.red_surjective.infer1
    ⟨(L.clip ..).toAddMonoidHom.comp AddMonoidHom.mulLeft.infer1, fun _ =>
      L.clip_shift_zero .. |>.mpr⟩
theorem _root_.Nat.widthLow.insertLast_inj : Function.Injective <| L.insertLast q b := by
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨x, rfl⟩ := y.red_surjective
  erw [AddMonoidHom.liftOfRightInverse_comp_apply]
  exact L.clip_shift_zero.infer3 |>.mp
def _root_.Nat.widthLow.rep (y : L.k q) :=
  (y.red_surjective _).choose
def _root_.Nat.widthLow.table (z : ∀ i, Fin (L.m i) → _) :=
  (L.crt L.m fun i => ∑ k, L.δ ^ k.val * L.rep i (z i k)).choose
abbrev _root_.Nat.widthLow.len i :=
  L.m i * q
abbrev _root_.Nat.widthLow.Digits :=
  ∀ i, Fin (L.len q i) → L.k i
def _root_.Nat.widthLow.signal (z : L.Digits q₁) j :=
  L.table fun i k => z i (finProdFinEquiv (k, j))
end
structure _root_.Nat.Setup K [Field K] [NumberField K] D₁ where
  angle : _root_.Angle
  q : ℕ
  pos : 0 < q
  aux : FinPlace K
  L : Nat.widthLow K D₁
  S : FinPlace.Shape aux D₁ q
section
variable (P : Nat.Setup K D₁)
instance : NeZero P.q :=
  .mk P.pos.ne'
def _root_.Nat.Setup.stage : Nat.Stage K P.q :=
  .mk P.L.δ P.S.M
def _root_.Nat.Setup.packet {A} : (A → Nat.Leaf K P.q) → Nat.Packet K P.q A :=
  .mk P.angle P.stage
def _root_.Nat.Setup.mix (x : P.q.Fin → _) z j :=
  D₁ * x j + P.L.signal z j
def _root_.Nat.Setup.expand : Nat.Leaf K P.q → Nat.Leaf K P.q := fun l =>
  ⟨l.α × _, fun x => P.mix (l.sig x.1) x.2⟩
def _root_.Nat.Setup.leaf : ℕ → Nat.Leaf K P.q :=
  Nat.rec P.S.leaf P.expand
def _root_.Nat.Setup.family : Width.Family K :=
  .mk P.q P.angle P.stage P.leaf
theorem _root_.Nat.Setup.leaf_zero : P.leaf 0 = P.S.leaf :=
  rfl
theorem _root_.Nat.Setup.leaf_succ n : P.leaf (n + 1) = P.expand (P.leaf n) :=
  rfl
def _root_.Nat.Setup.D_two : (2 : ℝ) ≤ D₁ := mod_cast P.L.gt
def _root_.Nat.Setup.D_pos :=
  two_pos.trans_le P.D_two
theorem _root_.Nat.Setup.width_expand l : (P.expand l).width = l.width + log D₁ := by
  have := P.D_pos
  rw [Nat.Leaf.width, Nat.Leaf.width,
    (by
      rw [Nat.card_eq_fintype_card.symm]
      change Nat.card (l.α × _) = _
      rw [Nat.card_prod,
        (by
          rw [← P.L.prod_card, Finset.prod_pow.infer3.symm]
          simp [pow_mul] : Nat.card P.L.Digits.infer1 = (D₁ ^ _) ^ P.q),
        Nat.card_eq_fintype_card] :
      Fintype.card _ = _ * _),
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow,
    log_pow, add_div, mul_assoc.infer3.symm,
    mul_div_cancel_left₀.infer1
      (mul_ne_zero (Nat.cast_ne_zero.mpr P.pos.ne')
        (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'))]
structure _root_.Nat.Setup.Static (g : OAI.NumberTheory.Beal.Rate) ε where
  q_lo : g.n 10000000 ≤ P.q
  q_hi : P.q ≤ g.n 100000000
  m_le i : P.L.m i ≤ g.n 1
  degree : Module.finrank ℚ K ≤ g.r 1
  log_le : log D₁ ≤ g.r 1
  width_zero : (P.leaf 0).width ≤ g.r 10
  shaped n : P.leaf n |>.Shaped ε
  tame n : P.stage.Tame (P.leaf n) <| g.r 10
end
variable {K₁} [Field K₁] [NumberField K₁]
section
variable (P : Nat.Setup K₁ D₁) {B} (hB : 0 ≤ B)
  (hlo : ∀ z : P.L.Digits P.q, Real.Small B (P.L.signal z)) {C ε}
  (hs : P.S.Bounds B ε C)
include hB hlo
theorem _root_.Nat.Setup.margin_mix x z j σ :
    ‖σ.embO (P.mix x z j)‖ + B ≤ D₁ * (‖RingHom.embO σ (x j)‖ + B) := by
  simp [Nat.Setup.mix]
  apply add_le_add_left norm_add_le.infer2 _ |>.trans
  simp
  nlinarith [P.D_two, hlo z j σ]
include hs
theorem _root_.Nat.Setup.shaped n : P.leaf n |>.Shaped ε := by
  rw [Nat.Leaf.Shaped, two_pos.div_le_iff₀', log_le_iff_le_exp (by positivity), two_mul, exp_add,
    pow_two.infer1.symm, add_sub_assoc]
  apply
    le_trans.infer1
      (by
        induction n
        rw [Nat.Setup.leaf_zero, P.S.width P.pos]
        exact hs.power_le
        rename_i n ih
        let := P.leaf n
        rw [Nat.Setup.leaf_succ, Nat.Setup.width_expand]
        refine le_trans ?_ <| (ih.mul_le_mul_of_nonneg_left (sq_nonneg (D₁ : ℝ))).trans_eq ?_
        change 𝔼 y : this.α × P.L.Digits P.q, Real.widthPower .. ≤ _
        rw [Finset.univ_product_univ.symm, Finset.expect_product, Finset.mul_expect]
        refine Finset.expect_le_expect fun x _ => Finset.univ_nonempty.expect_le fun z _ => ?_
        simp [Real.widthPower, Finset.mul_expect]
        gcongr 𝔼 _, 𝔼 _, ?_
        rw [mul_add, mul_one, mul_pow.infer3.symm]
        exact
          add_le_add (one_le_pow₀ (one_le_two.trans P.D_two)) <|
            pow_le_pow_left₀ (by positivity) (P.margin_mix hB hlo ..) _
        simp [exp_add, P.D_pos.exp_log, mul_pow, mul_assoc, mul_left_comm] :
        𝔼 x, Real.widthPower B ((P.leaf n).sig x) ≤ exp.infer1 ^ 2)
  calc
    _ = 𝔼 x, 𝔼 i, 𝔼 σ, (1 + ‖RingHom.embO σ ((P.leaf n).sig x i)‖ ^ 2) := by
      simp only [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      apply Eq.trans _ Finset.expect_comm.infer3
      exact rfl.expect_congr fun _ _ => Finset.expect_comm.infer3
    _ ≤ _ := by
      unfold Real.widthPower
      gcongr
      linarith
end
theorem _root_.LT.lt.exists_setup (hD : 1 < D₁) {ε} (hε : 0 < ε) : ∀ᶠ g in Filter.atTop, ∀ a, ∃ P :
    Nat.Setup K₁ D₁, P.angle = a ∧ P.Static g ε := by
  obtain ⟨L⟩ : Nonempty <| Nat.widthLow K₁ D₁
  classical
  let I := Ideal.span {(D₁ : 𝓞 K₁)}
  have : I ≠ 0 := mt Ideal.span_singleton_eq_bot.mp <| mod_cast by omega
  let m (v : FinPlace K₁) := multiplicity v.asIdeal I
  refine
    .intro
      <| .mk hD (Set.Finite.toFinset <| Ideal.hasFiniteMulSupport I) Subtype.val
        Subtype.val_injective (m ·) ?_ ?_
  intro i
  have : i.val.asIdeal ^ m i ≠ 1 := Set.Finite.mem_toFinset.infer1 i.property
  apply Nat.pos_of_ne_zero
  simp_all
  have := Ideal.finprod_heightOneSpectrum_factorization this
  rw [finprod_eq_prod _ (Ideal.hasFiniteMulSupport I), Finset.prod_attach.infer2.symm] at this
  exact this.symm
  obtain ⟨B, hB, hlo⟩ : ∃ B, 0 ≤ B ∧ ∀ {q} z, Real.Small B <| L.signal z
  let ⟨B, this⟩ :=
    Finite.exists_le fun (p : _ × ∀ i, Fin _ → L.k i) =>
      ‖RingHom.embO p.1 <| L.table p.2‖
  use Max.max 0 B, le_max_left.infer2, fun z j σ => le_max_of_le_right (this (σ, _))
  let ⟨v, C, ⟨b, hb, hs⟩⟩ :
    ∃ (v : FinPlace K₁) (C : ℝ),
      ∃ b, 0 < b ∧ ∀ m, 0 < m → ∃ S : FinPlace.Shape v D₁ (m * b), S.Bounds B ε C := by
    have hD := one_pos.trans hD
    let ⟨L, hL⟩ := NoMaxOrder.exists_gt <| Max.max 2 <| 3 / (ε.exp - 1)
    let ⟨hL, h₃⟩ := max_lt_iff.mp hL
    have hLe : 1 + 3 * L⁻¹ ≤ ε.exp
    have := div_lt_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr hε)) h₃
    field_simp
    linarith
    let δ := ε / 2
    have hε : 0 < δ := hε.half_pos
    let localVal := 1 + B ^ 2
    have auxLemma {A A'} (hA : 0 < A) (h : A < A') C :
      ∀ᶠ t in Filter.atTop, (t * A) ^ 2 + (localVal + 2 * (t * C) * B) ≤ (t * A') ^ 2
    have := sub_pos.mpr (h.pow_lt_pow_left₀ hA.le two_ne_zero)
    filter_upwards [Filter.eventually_ge_atTop 1,
      Filter.eventually_ge_atTop <| (localVal + 2 * C * B) / _] with t ht h
    linarith [mul_le_mul_of_nonneg_left (this.div_le_iff₀.mp h) (zero_le_one.trans ht),
      le_mul_of_one_le_left (show 0 ≤ localVal by positivity) ht]
    have hL0 : 0 ≤ L := (two_pos.trans hL).le
    have hε0 : 0 < δ / 2 := hε.half_pos
    have auxFold x y :
      ∑ σ : K₁ →+* ℂ, Width.fold (σ x) * Width.fold (σ y) =
        ∑ σ : K₁ →+* ℂ, starRingEnd ℂ (σ x) * σ y
    let e := ComplexEmbedding.involutive_conjugate K₁ |>.toPerm
    let f (σ : K₁ →+* ℂ) := ((Width.fold (σ x) * Width.fold (σ y) :) : ℂ)
    let g (σ : K₁ →+* ℂ) := starRingEnd ℂ (σ x) * σ y
    rw [Complex.ofReal_sum]
    have : ∑ σ, (f σ + f (e σ)) = ∑ σ, (g σ + g (e σ)) :=
      rfl.sum_congr fun σ _ => by apply Complex.ext <;> simp [e, f, g, Width.fold] <;> ring
    simp only [Finset.sum_add_distrib, Equiv.sum_comp e] at this
    grind
    have auxDet k :
      |(Width.block K₁ (2 * k)).det| = |(NumberField.discr K₁ : ℝ)| ^ k
    simp [Width.block, det_kronecker, pow_mul]
    congr 1
    have aux i σ : basisMatrix K₁ i σ = σ (Width.base K₁ i) := by simp [Width.base]
    have :=
      congrArg (‖det ·‖) <|
        (by
          ext1
          simp only [Matrix.mul_apply, conjTranspose_apply, transpose_apply, aux]
          tauto :
          Complex.ofRealHom.mapMatrix ((Width.Rmat K₁)ᵀ * Width.Rmat K₁) =
            (basisMatrix K₁)ᵀᴴ * (basisMatrix K₁)ᵀ)
    rw [RingHom.map_det.infer2.symm] at this
    simp only [det_mul, det_conjTranspose, det_transpose, Complex.ofRealHom_eq_coe,
      Complex.norm_real, norm_mul, Real.norm_eq_abs, norm_star, ← pow_two] at this
    rw [abs_of_nonneg sq_nonneg.infer1] at this
    rw [this, norm_pow.infer2.symm, discr_eq_basisMatrix_det_sq.infer2.symm, Complex.norm_intCast]
    have heF : 0 < Module.finrank ℚ K₁ := Module.finrank_pos
    have hvol : Filter.Tendsto (Real.normalizedVol (δ / 2)) Filter.atTop Filter.atTop
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp
        (by
          filter_upwards [Filter.eventually_gt_atTop 0,
            tendsto_one_add_div_pow_exp 1 |>.const_mul _ |>.eventually <|
              lt_mem_nhds
                (by
                  simp [← exp_add]
                  linarith : exp (δ / 2) < exp (2 * (δ / 2) - 1) * exp 1)] with
            n hn h
          have : 0 < Real.normalizedVol (δ / 2) n := by
            unfold Real.normalizedVol
            positivity
          use this, mul_le_mul_of_nonneg_right h.le this.le |>.trans_eq ?_
          simp [Real.normalizedVol, pow_succ, Nat.factorial_succ]
          field_simp
          rw [mul_pow.infer3.symm]
          field_simp :
          ∀ᶠ n in Filter.atTop,
            0 < Real.normalizedVol .. ∧
              exp (δ / 2) * Real.normalizedVol .. ≤ Real.normalizedVol (δ / 2) (n + 1))
    exact Filter.tendsto_add_atTop_iff_nat N |>.mp <| tendsto_atTop_of_geom_le
        (hN (0 + N) (Nat.le_add_left N 0)).1 (one_lt_exp_iff.mpr hε0) fun n => by grind
    let ⟨k, hk, hv⟩ :=
      ((Filter.eventually_gt_atTop 0).and
          ((hvol.comp
                (Filter.tendsto_atTop_mono (fun xc => Nat.le_mul_of_pos_right xc heF)
                  Filter.tendsto_id)).eventually
            (Filter.eventually_gt_atTop L))).exists
    have hs :
      ∀ᶠ t : ℝ in Filter.atTop,
        ∃ S : Finset <| Fin (2 * k) → 𝓞 K₁,
          L * (t ^ (2 * Module.finrank ℚ K₁)) ^ k < S.card ∧
            ∀ x ∈ S, Function.ms x ≤ (t * exp (Width.sphereTerm K₁ + δ / 2)) ^ 2
    have hd : Fintype.card (Fin (2 * k) × (K₁ →+* ℂ)) = 2 * (k * Module.finrank ℚ K₁)
    simp [Embeddings.card, mul_assoc]
    have : NeZero (2 * k) := ⟨by positivity⟩
    let M := Width.block K₁ (2 * k)
    let r := Real.widthRadius K₁ (δ / 2) (k * (Module.finrank ℚ K₁))
    have hv :
      L <
        |M.det|⁻¹ *
          ((r ^ (2 * (k * Module.finrank ℚ K₁))) *
            ((π ^ (k * Module.finrank ℚ K₁)) / (k * Module.finrank ℚ K₁).factorial))
    refine hv.trans_eq <| .symm ?_
    unfold M r
    rw [auxDet,
      (by
        rw [mul_comm k, pow_mul, exp_nat_mul.infer2.symm, ABC.logRootDiscriminant,
          mul_div_cancel₀ _ (Nat.cast_pos.mpr Module.finrank_pos).ne',
          exp_log <| abs_pos.mpr <| mod_cast discr_ne_zero K₁] :
        |(NumberField.discr K₁ : ℝ)| ^ k =
          exp (ABC.logRootDiscriminant K₁) ^ (k * Module.finrank ℚ K₁)),
      pow_mul.infer1 2, mul_div_assoc.infer3.symm, mul_div_assoc.infer3.symm, inv_pow.infer2.symm,
      mul_pow.infer3.symm, mul_pow.infer3.symm]
    congr 2
    rw [Real.widthRadius, mul_pow, sq_sqrt (by positivity), exp_nat_mul.infer2.symm,
      show _ * (Width.sphereTerm K₁ + δ / 2) =
          ABC.logRootDiscriminant K₁ + (2 * (δ / 2) - 1) - log (2 * π)
        by rw [Width.sphereTerm, log_mul (mul_pos two_pos pi_pos).ne' exp_ne_zero.infer1, log_exp]
           ring,
      exp_sub, exp_add, exp_log (by positivity)]
    field_simp
    have hr : 0 ≤ r := by
      unfold r Real.widthRadius
      positivity
    have : M.det ≠ 0 := fun h => by
      simp [h] at hv
      linarith
    let ι := Fin (2 * k) × (K₁ →+* ℂ)
    let iso :=
      M.toLinearEquiv' (M.invertibleOfIsUnitDet this.isUnit) |>.toContinuousLinearEquiv.trans
        EuclideanSpace.equiv.infer2.symm
    let s := iso ⁻¹' r.closedBall 0
    have hc : Convex ℝ s := (convex_closedBall 0 r).linear_preimage iso.toLinearMap
    have hk' : IsCompact s :=
      iso.toHomeomorph.isCompact_preimage.mpr ProperSpace.isCompact_closedBall.infer2
    have hz : 0 ∈ s := by simpa [s]
    have :
      L < MeasureTheory.MeasureSpace.volume.real (toLin' M ⁻¹' WithLp.toLp 2 ⁻¹' r.closedBall 0) :=
      by
      rw [MeasureTheory.Measure.real,
        MeasureTheory.Measure.addHaar_preimage_linearMap.infer1 <| by simp_all,
        LinearMap.det_toLin', abs_inv,
        PiLp.volume_preserving_toLp ι |>.measure_preimage
          measurableSet_closedBall.nullMeasurableSet,
        InnerProductSpace.volume_closedBall_of_dim_even (E := EuclideanSpace ℝ ι) <|
          finrank_euclideanSpace.trans hd,
        finrank_euclideanSpace, hd]
      simpa [hr,
        ENNReal.toReal_ofReal <|
            show 0 ≤ π ^ (k * Module.finrank ℚ K₁) / (k * Module.finrank ℚ K₁).factorial by
              positivity] using
        hv
    filter_upwards [Filter.eventually_gt_atTop 0,
      (tendsto_card_div_pow_atTop_volume' s hk'.isBounded hk'.measurableSet
            (hc.addHaar_frontier _) <|
            by
            rintro x y hx hxy _ ⟨u, hu, rfl⟩
            have := hx.trans_le hxy
            refine
              ⟨_,
                hc.smul_mem_of_zero_mem hz hu ⟨hx.le.div_nonneg this.le, this.div_le_one.mpr hxy⟩,
                ?_⟩
            simp [smul_smul, this.ne'.mul_div_cancel₀.infer1]).eventually
        this.lt_mem_nhds] with
      t ht h
    let A := s ∩ t⁻¹ • Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
    have hx := lt_div_iff₀ ht.pow_pos.infer1 h
    have := (Nat.card_pos_iff.mp (Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hx))).2
    let := Fintype.ofFinite A
    have key (x : A) i : ∃ n : ℤ, n = (t • x.1) i
    simpa using
      Pi.basisFun ℝ ι |>.mem_span_iff_repr_mem .. |>.mp
        (Set.mem_inv_smul_set_iff₀ ht.ne' .. |>.mp x.2.2) i
    choose a he using key
    let : A ↪ _ :=
      .mk a fun x y h =>
        Subtype.ext <| smul_right_injective _ ht.ne' <| funext fun i => by simp [← he, h]
    use Finset.univ.map (this.trans (Width.pack ..))
    refine ⟨by
      simpa [hd, ← pow_mul, mul_assoc, mul_comm (Module.finrank ℚ K₁)] using hx, fun x h => ?_⟩
    obtain ⟨z, -, rfl⟩ := Finset.mem_map.mp h
    let a := a z
    have hm i σ : (Width.block K₁ _ *ᵥ (a ·)) (i, σ) = Width.fold (σ (Width.pack K₁ _ a i))
    simp [Width.block, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, Width.Rmat,
      Width.pack, Width.fold, Finset.sum_add_distrib, mul_comm,
      mul_add]
    simp [Function.ms, Fintype.expect_eq_sum_div_card, Embeddings.card, ← Finset.sum_div, div_div]
    rw [mul_comm (Module.finrank ℚ K₁ : ℝ), div_le_iff₀ (by positivity)]
    have :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp z.2.1) ht.le) 2
    rw [ht.le.norm_of_nonneg.symm, norm_smul.infer2.symm, map_smul.infer3.symm,
      EuclideanSpace.norm_sq_eq, ← funext (he z), ht.le.norm_of_nonneg] at this
    change ∑ i, ‖Width.block K₁ _ *ᵥ (a ·) <| i‖ ^ 2 ≤ _ at this
    unfold r at this
    have aux x : ∑ σ : K₁ →+* ℂ, Width.fold (σ x) ^ 2 = ∑ σ : K₁ →+* ℂ, ‖σ x‖ ^ 2
    apply Complex.ofReal_injective
    simpa only [pow_two.infer1.symm, Complex.conj_mul', Complex.ofReal_sum,
      Complex.ofReal_pow] using auxFold x x
    simp [Fintype.sum_prod_type, hm, aux] at this
    apply this.trans_eq
    simp [Real.widthRadius, mul_pow, mul_assoc]
    let := exp <| Width.sphereTerm K₁ + δ / 2
    let C := this * √((2 * k :) * Module.finrank ℚ K₁)
    let ⟨t, ht⟩ :=
      Filter.eventually_atTop.mp
        ((Filter.eventually_gt_atTop (2 * C)).and
          (auxLemma exp_pos.infer1
              (exp_lt_exp.mpr <| by linarith : this < exp (Width.sphereTerm K₁ + δ)) C |>.and
            hs))
    let ⟨N, hN⟩ := exists_nat_gt (t ^ (2 * Module.finrank ℚ K₁))
    let ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (D₁ + N + 1)
    have : Fact p.Prime := .mk hp'
    let ⟨v, hv⟩ := Classical.ofNonempty (α := Nat.PPlace K₁ p)
    have hvD : (D₁ : 𝓞 K₁) ∉ v.asIdeal
    simpa [v.natCast_mem] using fun h =>
      by
      apply Nat.le_of_dvd hD h |>.not_gt
      omega
    have le : N ≤ Fintype.card (FinPlace.widthRes v)
    rw [FinPlace.widthRes.card, v.absNorm_eq, hv]
    exact
      (show N ≤ p by omega).trans
        (Nat.le_self_pow
          (by
            have := v.f_pos
            omega)
          p)
    have hvw : t ≤ v.widthStart.exp
    by_contra! h
    have := pow_le_pow_left₀ exp_pos.infer1.le h.le (2 * Module.finrank ℚ K₁)
    rw [Width.start_pow] at this
    exact hN.not_ge <| (by simp_all : (N : ℝ) ≤ Fintype.card _).trans this
    let ⟨ht, he, ⟨S, hS, hms⟩⟩ := ht _ hvw
    let := v.widthStart.exp
    have hsmall x (hx : x ∈ S) : Real.Small (this * C) x
    have hx := hms x hx
    intro i σ
    have : 0 < Module.finrank ℚ K₁ := Module.finrank_pos
    simp [Function.ms, Fintype.expect_eq_sum_div_card, Embeddings.card, ← Finset.sum_div, div_div,
      -Nat.cast_mul] at hx
    rw [mul_comm (Module.finrank ℚ K₁ : ℝ), div_le_iff₀ (by positivity)] at hx
    apply le_of_sq_le_sq _ (by positivity)
    rw [show _ * C = _ from mul_assoc.infer3.symm, mul_pow.infer1 <| √_,
      sq_sqrt (by positivity)]
    apply le_trans _ hx
    refine
      le_trans ?_
        (Finset.single_le_sum
          (by
            intros
            positivity)
          (Finset.mem_univ i))
    apply Finset.single_le_sum _ (Finset.mem_univ σ)
    simp
    have hshort : 2 * (this * C) < this ^ 2 := by simpa
        [mul_left_comm, pow_two] using ht.mul_lt_mul_of_pos_left exp_pos.infer1
    have hn : NeZero k := ⟨hk.ne'⟩
    let s :
      FinPlace.Candidates v B L (this * exp (Width.sphereTerm K₁ + δ)) (this * C) (2 * k)
        k
    refine
      .mk S Function.Embedding.subtype.infer1
        (by
        rw [Fintype.card_coe, Width.start_pow.infer1.symm]
        linarith) (fun x => hsmall _ x.2) fun x =>
        le_trans ?_ <| (add_le_add_left (hms _ x.2) _).trans he
    have h := hsmall _ x.2
    change Real.widthPower B x.val ≤ _
    calc
      _ ≤ 𝔼 i, 𝔼 σ, (‖RingHom.embO σ (x.val i)‖ ^ 2 + (1 + B ^ 2 + 2 * (this * C) * B)) := by
        refine Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun σ _ => ?_
        linarith [mul_le_mul_of_nonneg_right (h i σ) hB]
      _ = _ := by
        simp [Finset.expect_add_distrib]
        rfl
    let C := this * C
    let := (D₁ : 𝓞 K₁) ^ 2
    have hlift y : ∃ z, v.resRed z = y ∧ this ∣ z
    obtain ⟨a, ha⟩ := FinPlace.widthRes.red_surjective v _
    exact
      ⟨_ * a,
        (by
          rw [map_mul, map_pow, ha,
            mul_div_cancel₀ _ ((pow_ne_zero _) (hvD.mt Ideal.Quotient.eq_zero_iff_mem.mp))]),
        dvd_mul_right ..⟩
    choose φ hl hdvd using hlift
    let ⟨R, hR⟩ :=
      Finite.exists_le fun (x : FinPlace.widthRes v × (K₁ →+* ℂ)) => ‖RingHom.embO x.2 <| φ x.1‖
    refine ⟨v, Max.max (1 + R) (2 * C), 2 * k, ⟨by positivity, fun m hm => ?_⟩⟩
    let :
      FinPlace.Candidates v B L (v.widthStart.exp * exp (Width.sphereTerm K₁ + ε / 2)) C
        (m * (2 * k)) (m * k)
    let e : Fin _ ≃ m.Fin × Fin (2 * k) := finProdFinEquiv.symm
    let u (x : m.Fin → s.X) i := s.vec (x (e i).1) (e i).2
    refine
      .mk _
        ⟨u, by
          intro x y h
          funext j
          apply s.vec.injective
          funext k
          simpa [u] using h.congrFun (e.symm (j, k))⟩
        ?_ (fun x i => s.small.infer2) ?_
    rw [mul_comm m k, pow_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    apply
      le_trans
        (mul_le_mul_of_nonneg_right ((le_self_pow₀ (one_lt_two.trans hL)) hm.ne')
          (by positivity))
    rw [mul_pow.infer3.symm]
    gcongr
    exact s.size
    intro x
    have : NeZero m := .mk hm.ne'
    calc
      _ = 𝔼 j, Real.widthPower.infer2 := by
        unfold Real.widthPower
        rw [← Finset.expect_product' (ι := m.Fin)]
        exact (e.expect_equiv _ _) fun _ => rfl
      _ ≤ _ := Finset.univ_nonempty.expect_le fun _ _ => s.bound.infer1
    let ⟨T, f, ⟨hf, hsmall, hp⟩⟩ := this.encode hB hL (by positivity) hshort
    let := m * (2 * k)
    let d := m * k
    let I : Matrix this.Fin this.Fin (𝓞 K₁) := 1
    let :=
      of fun i j => φ <| (if hv : (i : this.Fin) < d then T ⟨i, hv⟩ j else 0) - v.resRed (I i j)
    refine
      ⟨.mk d mul_left_comm.infer3 (I + this) f (fun x i => ?_) fun x i => ?_, fun i j σ =>
        le_max_of_le_left ?_, fun x i σ => le_max_of_le_right hsmall.infer3,
        hp.trans ((hLe.mul_le_mul_of_nonneg_right sq_nonneg.infer1).trans_eq ?_)⟩
    simp [mulVec, dotProduct, this, hl]
    split
    exact hf x |>.congrFun _
    simp
    simp [add_mulVec, I]
    simp [mulVec, this]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left hdvd.infer1 _
    simp
    refine Trans.trans norm_add_le.infer2 (add_le_add ?_ (hR (_, σ)))
    simp [I, Matrix.one_apply]
    split <;> simp
    rw [exp_add.infer2.symm, exp_nat_mul.infer2.symm, exp_nat_mul.infer2.symm, exp_add.infer2.symm]
    grind
  let ⟨M, hM⟩ := Finite.exists_le L.m
  let ⟨E, hE⟩ := Finite.exists_le (‖RingHom.embO · L.δ‖)
  filter_upwards [OAI.NumberTheory.Beal.Rate.big_n b, OAI.NumberTheory.Beal.Rate.big_n M,
    OAI.NumberTheory.Beal.Rate.big_r E, OAI.NumberTheory.Beal.Rate.big_r.infer1,
    OAI.NumberTheory.Beal.Rate.big_r v.widthStart, OAI.NumberTheory.Beal.Rate.big_r _,
    OAI.NumberTheory.Beal.Rate.big_r _] with g hb' hm he hc hw hl hd a
  let ⟨S, hS⟩ := hs.infer1 <| g.n_pos 10000000
  let P : Nat.Setup .. := .mk a _ (mul_pos g.n_pos.infer1 hb) v L S
  have hq : P.q ≤ g.n 100000000 := hb'.mul_le_mul_left.infer1.trans
      <| g.n_add.infer2.symm ▸ g.n_strictMono.monotone (by decide)
  have : g.r 1 ≤ g.r 100000000 := g.r_strictMono.monotone (by decide)
  refine
    ⟨P, rfl, hb.le_mul_of_pos_right _, hq, (by grind), hd, hl, ?_, P.shaped hB hlo hS, ?_⟩
  simpa [P.leaf_zero, P.S.width P.pos] using hw.rf (by decide)
  let R := g.r 100000000
  have hR : 1 ≤ R := (g.rc 1 (by norm_num)).rf (by decide)
  have hq : P.q ≤ R := hq.rn
  have hd σ := Trans.trans (hE σ) (he.trans this)
  have hR' : C + B ≤ R := hc.trans this
  have hc : R ^ 9 ≤ exp (g.r 10)
  rw [g.r_pow]
  exact
    Trans.trans (g.r_strictMono.monotone (by decide))
      (g.r_le_exp (g.r_strictMono.monotone (by decide)))
  intro n
  have hx x : Real.Small (R * exp (P.leaf n).width) <| P.leaf n |>.sig x
  have hR := zero_le_one.trans hR
  refine fun j σ => hB.le_add_of_nonneg_right.trans ?_
  induction n
  refine Trans.trans (add_le_add_left hS.signal.infer3 _) (hR'.trans ?_)
  exact
    hR.le_mul_of_one_le_right
      (one_le_exp_iff.mpr
        (by
          unfold Nat.Leaf.width
          positivity))
  rename_i ih
  refine
    Trans.trans (P.margin_mix hB hlo ..)
      ((mul_le_mul_of_nonneg_left (ih x.1) P.D_pos.le).trans_eq ?_)
  rw [P.leaf_succ, P.width_expand, exp_add, P.D_pos.exp_log, mul_comm.infer1, mul_assoc]
  let u := exp (P.leaf n).width
  let localVal := R * u
  let := R * (R * localVal)
  refine ⟨fun σ x y k => ?_⟩
  rw [exp_add, two_mul, exp_add, pow_two.infer1.symm, mul_comm]
  apply le_trans _ (hc.mul_le_mul_of_nonneg_right sq_nonneg.infer1)
  have hM i j := Trans.trans (hS.mat i j σ) (hB.le_add_of_nonneg_right.trans hR')
  have aux {f : P.q.Fin → 𝓞 K₁} {u} :
    0 ≤ u → (∀ i, ‖σ.embO (f i)‖ ≤ u) → ‖RingHom.embO σ (∑ i, f i)‖ ≤ R * u
  intro hu h
  simp
  apply (norm_sum_le_of_le _ fun i _ => h i).trans
  simpa using hq.mul_le_mul_of_nonneg_right hu
  have hv z (hz : Real.Small localVal z) i : ‖σ.embO ((P.stage.M *ᵥ z) i)‖ ≤ this
  refine aux (by positivity) fun j => ?_
  simp
  exact mul_le_mul hM.infer2 hz.infer2 norm_nonneg.infer1 <| zero_le_one.trans hR
  rw [show R ^ 9 * u ^ 2 = R * (R * (R * (this * this))) by ring]
  apply aux _ fun i => aux (by positivity) fun j => ?_
  positivity
  split_ifs <;> simp
  apply le_trans _ (le_mul_of_one_le_left (by positivity) hR)
  all_goals
    first
    | positivity
    |
      gcongr <;>
        first
        | exact hd σ
        | exact hv _ hx.infer1 _
end
variable (S : Nat.Stage K D₁)
def _root_.Nat.Stage.widthTwist (k i j : D₁.Fin) :=
  if i.val + j.val = k.val then 1 else if i.val + j.val = k.val + D₁ then S.δ else 0
theorem _root_.Width.mul_sum x y k :
    S.mul x y k = ∑ i, ∑ j, S.widthTwist k i j * (x i * y j) := by
  simp [Nat.Stage.mul, Nat.Stage.widthTwist]
variable [NumberField K] {D} (P₁ : Nat.Setup K D) (g D₁) (s₁ : ℝ)
def _root_.Nat.Setup.slot : ℕ → P₁.q.Fin := fun a => ⟨a % P₁.q, P₁.pos.mod_lt.infer1⟩
abbrev _root_.Nat.Setup.N i :=
  P₁.L.len P₁.q i
abbrev _root_.Nat.Setup.Idx i :=
  Fin (P₁.N i) ⊕ P₁.q.Fin
def _root_.Nat.Setup.deg {i} : P₁.Idx i → ℕ
  | .inl a => a.val
  | .inr j => P₁.N i + j.val
def _root_.Nat.Setup.term (x : P₁.q.Fin → 𝓞 K) (z : P₁.L.Digits P₁.q) : P₁.Idx g → 𝓞 K
  | .inl a => P₁.L.δ ^ (a.val / P₁.q) * P₁.L.rep g (z g a)
  | .inr j =>
    (P₁.stage.M *ᵥ P₁.mix x z) j -
      ∑ k, P₁.L.δ ^ k.val * P₁.L.rep g (z g (finProdFinEquiv (k, j)))
def _root_.Nat.Setup.contrib x y z w r a b :=
  P₁.stage.widthTwist (P₁.slot r) (P₁.slot (P₁.deg a)) (P₁.slot (P₁.deg b)) *
    (P₁.term g x z a * P₁.term g y w b)
def _root_.Nat.wi a :=
  2 * g - 1 - 2 * a
def _root_.Nat.wo r :=
  2 * g - 1 - r
def _root_.Nat.ig a :=
  2 * s₁ * Nat.wi g a
def _root_.Nat.og H r :=
  2 * s₁ * Nat.wo g r + H
def _root_.Angle.widthWiden (g : _root_.Angle) x :=
  (1 + 2 * g.η) * x
def _root_.Angle.widthCap n H a :=
  Angle.widthWiden g <| Nat.ig n (2 * H) a + H
def _root_.Nat.center :=
  2 * s₁ * D₁
variable {s₂ D₁} (g₁ : _root_.Angle)
theorem _root_.Width.ig_rev (a : D₁.Fin) : D₁.ig g a + D₁.ig g a.rev = 2 * Nat.center D₁ g := by
  rw [Nat.ig, Nat.ig, mul_add.infer3.symm, Nat.cast_add.infer2.symm,
    (by
      unfold Nat.wi
      grind : _ + _ = 2 * D₁),
    Nat.cast_mul, Nat.center]
  ring
theorem _root_.Width.og_zero r : Nat.og g 0 s₁ r = s₁ := by simp [Nat.og]
theorem _root_.Width.ig_zero a : Nat.ig g 0 a = 0 := by simp [Nat.ig]
theorem _root_.Angle.widen_zero : g₁.widthWiden 0 = 0 :=
  MulZeroClass.mul_zero.infer1
theorem _root_.Angle.widen_mono : Monotone g₁.widthWiden := fun _ _ h => by
  apply h.mul_le_mul_of_nonneg_left
  have := g₁.pos
  positivity
theorem _root_.Angle.le_widen : 0 ≤ s₂ → s₂ ≤ g₁.widthWiden s₂ :=
    fun hx => hx.le_mul_of_one_le_left <| by linarith [g₁.pos]
def _root_.Angle.widthSeg (n : ℕ) H h :=
  H * g₁.ω * h * (2 * n * (1 - 10 * g₁.η) - √(2 * n))
def _root_.Angle.widthVal n H h :=
  g₁.widthSeg n H h + n.center H * g₁.ω * (2 * n * h)
def _root_.Angle.spent n H h :=
  ∑ v : Bool × n.Fin, g₁.widthCap n H v.2 * g₁.ω * h
def _root_.Angle.widthGain n H h :=
  2 * g₁.widthVal n H h - g₁.spent n H h
def _root_.Angle.widthLoss u :=
  (22 * g₁.η + 4 * (g₁.η * u)) * u + 2 * √u
theorem _root_.Width.gain_eq n H h :
    g₁.widthGain n H h = g₁.ω * h * (2 * n * H - H * g₁.widthLoss (2 * n)) := by
  have : g₁.spent n H h = 2 * n * H * (4 * n + 1) * (1 + 2 * g₁.η) * g₁.ω * h
  have auxLemma s : _ = n * Nat.center ..
  apply two_ne_zero.mul_left_cancel₀
  calc
    _ = ∑ a : n.Fin, n.ig s a + ∑ a, _ := by
      rw [two_mul, Fin.revPerm.sum_equiv (Nat.ig n s ·.rev) (fun a => Nat.ig ..) fun _ => rfl]
    _ = _ := by
      simp only [Finset.sum_add_distrib.symm, Width.ig_rev]
      simp
      ring
  simp [Angle.spent, Fintype.sum_prod_type, ← Finset.sum_mul, Angle.widthCap, Angle.widthWiden, ←
      Finset.mul_sum,
    Finset.sum_add_distrib, auxLemma]
  grind [Nat.center]
  rw [Angle.widthGain, Angle.widthVal, Angle.widthSeg, Nat.center, this, Angle.widthLoss]
  ring
def _root_.Nat.Setup.totalGain :=
  ∑ i, P₁.angle.widthGain (P₁.N i) g (log (Nat.card (P₁.L.k i)))
structure _root_.Nat.Setup.Run (P : Nat.Setup K D) (A : Type) [Fintype A]
    [DecidableEq A] where
  H : ℝ
  nonneg : 0 ≤ H
  l : A → Nat.Leaf K P.q
  B : Matrix A A <| 𝓞 K
  unit : IsUnit B
  h : A → ℝ
  depth_le : ∀ a, h a ≤ H
  s : A → Multiset (Slot K)
  top : ℝ
  top_le : top ≤ H
variable {A P₁} [Fintype A] [DecidableEq A] (r : Nat.Setup.Run P₁ A)
def _root_.Nat.Setup.Run.old :=
  P₁.packet r.l
def _root_.Nat.Setup.Run.large :=
  P₁.packet fun xc => P₁.expand (r.l xc)
def _root_.Nat.Setup.Run.base :=
  r.old.markers r.s r.top + r.old.taps r.B r.h
def _root_.Nat.Setup.Run.core :=
  r.large.markers r.s r.top + r.large.taps r.B r.h
def _root_.Nat.Setup.Run.reserve :=
  r.large.taps r.B r.H (D ^ 2)
end
open NumberField
variable {ι}
section
variable {u : Ultrafilter ι} {L : Ultrafilter.Series u} {X Y}
  {W₁ : Ultrafilter.Series.World L} {g₁ b₁ s₁ t h} {x₁ : W₁.Val fun _ => X} {y}
structure _root_.Ultrafilter.Series.World.Side (W : Ultrafilter.Series.World L) (g : Angle) b
    (s : ℝ) (x : W.Val fun _ => X) where
  nonneg : 0 ≤ s
  typed : W.Typed (g.side b) x
  high : W.At (Real.coneUp (g.widthWiden s)) x
section
variable (hx : Ultrafilter.Series.World.Side W₁ g₁ b₁ s₁ x₁)
include hx
theorem _root_.Ultrafilter.Series.World.Side.floor : W₁.At 0 x₁ := hx.high.cool
    <| by simpa using hx.nonneg.trans (g₁.le_widen hx.nonneg)
def _root_.Ultrafilter.Series.World.Side.all :=
  hx.typed.mono <| g₁.side_le b₁
end
section
variable (hx : Ultrafilter.Series.World.Side W₁ g₁ Bool.false s₁ x₁)
  (hy : Ultrafilter.Series.World.Side W₁ g₁ Bool.true t y) (hh : 2 * h ≤ s₁ + t)
include hx hy hh
theorem _root_.Ultrafilter.Series.World.Side.combine {G} [FiniteGroups G]
    (f : ∀ i, X → Y → G i) :
    W₁.Has (Plane.probeMask (I := g₁.all) g₁.mid h.coneUp) fun i w =>
      f i (x₁ i w) <| y i w := by
  let ⟨a, ha, hb, hc⟩ :
    ∃ a,
      (∀ r ∈ g₁.left, r.temp a ≤ g₁.widthWiden s₁) ∧
        (∀ r ∈ g₁.right, r.temp a ≤ g₁.widthWiden t) ∧ ∀ r ∈ g₁.mid, h ≤ r.temp a := by
    have hs := hx.nonneg
    have := hy.nonneg
    let X := g₁.right.lo - g₁.left.lo
    let Y := g₁.right.hi - g₁.left.hi
    rcases sub_pos.mpr <| g₁.left.lt.trans g₁.left_lt_right, sub_pos.mpr
        <| g₁.left_lt_right.trans g₁.right.lt with ⟨hx, hy⟩
    let u := WithLp.toLp 2 ![-1 / X, g₁.right.lo / X]
    let v := WithLp.toLp 2 ![1 / Y, -g₁.left.hi / Y]
    let a := g₁.widthWiden s₁ • u + g₁.widthWiden t • v
    have hws := hs.trans (g₁.le_widen hs)
    have := this.trans (g₁.le_widen this)
    have e r :
      r.temp a =
        Angle.widthWiden .. * ((g₁.right.lo - r) / X) + g₁.widthWiden t * ((r - g₁.left.hi) / Y)
    simp [a, Real.temp, u, v]
    ring
    refine ⟨a, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    all_goals rw [e]
    exact
      Trans.trans
        (add_le_of_nonpos_right
          (this.mul_nonpos_of_nonneg_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2) hy.le)))
        (hws.mul_le_of_le_one_right (hx.div_le_one.mpr (hr.1.sub_le_sub_left _)))
    exact
      Trans.trans
        (add_le_of_nonpos_left
          (hws.mul_nonpos_of_nonneg_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.1) hx.le)))
        (this.mul_le_of_le_one_right (hy.div_le_one.mpr (hr.2.sub_le_sub_right _)))
    have wt {x₁ y} (hx : x₁ ∈ g₁.left) (hy : y ∈ g₁.right) :
      (1 - g₁.η) / 2 ≤ (y - r) / (y - x₁) ∧ (1 - g₁.η) / 2 ≤ (r - x₁) / (y - x₁)
    have := sub_pos.mpr (hx.2.trans_lt (g₁.left_lt_right.trans_le hy.1))
    have := g₁.radii (r₁ := (y - r) / (y - x₁)) (r₂ := (r - x₁) / (y - x₁)) hx hy hr zero_le_one
    grind
    apply
      le_trans _
        (add_le_add (mul_le_mul_of_nonneg_left (wt g₁.left.lo_mem g₁.right.lo_mem).1 hws)
          (mul_le_mul_of_nonneg_left (wt g₁.left.hi_mem g₁.right.hi_mem).2 this))
    have wc {s₁} (hx : 0 ≤ s₁) : s₁ ≤ (1 - g₁.η) * g₁.widthWiden s₁
    rw [Angle.widthWiden, mul_assoc.infer3.symm]
    apply hx.le_mul_of_one_le_left
    nlinarith [g₁.pos, g₁.small]
    grind
  have :=
    Ultrafilter.Series.World.has_tap.mpr
      ⟨hx.all.map₂ hy.all f,
        (hx.high.cool_on hx.typed <| by simpa).map₂ (hy.high.cool_on hy.typed (by simpa)) f⟩
  rw [g₁.mid_le.focus_tap.infer1.symm] at this
  exact
    (this.change_focus g₁.mid_le (hx.floor.map₂ hy.floor f)).mono
      (g₁.mid_le.focus_mono (Cone.Sector.Probe.tap_mono (by simpa)))
theorem _root_.Ultrafilter.Series.World.Side.combine_exact {K} [Field K]
    (f : X → Y → 𝓞 K) : W₁.HasTapMod g₁.cut h 0 fun i w => f (x₁ i w) <| y i w :=
  ⟨hx.all.map₂ hy.all _, hx.floor.map₂ hy.floor _, fun φ _ => hx.combine hy hh fun i a b => φ i _⟩
end
variable {W : Ultrafilter.Series.World L} (g n F L) [Field F] [Finite F]
  (h₁ : Fin n → ℝ) {x h₂ k}
abbrev _root_.Ultrafilter.Series.Reading :=
  Ultrafilter.Series.Read L fun _ => Angle.segreEnv g n F
def _root_.Ultrafilter.Series.pureDigits : L.Reading g n F :=
  Finset.univ.sup fun i => Plane.readTap (Real.coneUp (h₁ i.2)) fun _ x => x i
def _root_.Ultrafilter.Series.purePair (k : Fin (2 * n - 1) → ℝ) :=
  L.pureDigits g n F h₁ ⊔
    Finset.univ.sup fun r =>
      Plane.probeMask (I := g.all) g.mid (Real.coneUp (k r)) |>.read fun _ x => x.segreCoeff r
section
variable (hx : W.Assigns (fun _ => Angle.segreEnv g ..) x) {L g n F}
include hx
theorem _root_.Ultrafilter.Series.World.Assigns.sees_digits :
    W.Sees (L.pureDigits g n F h₂) x ↔
      ∀ i, W.At (Real.coneUp (h₂ i.2)) fun j w => x j w i := by
  norm_num [Ultrafilter.Series.pureDigits, Ultrafilter.Series.World.sees_finset_sup,
    Ultrafilter.Series.World.sees_tap, hx]
theorem _root_.Ultrafilter.Series.World.Assigns.sees_pair :
    W.Sees ((L.purePair g n F) h₂ k) x ↔
      (∀ i, W.At (Real.coneUp (h₂ i.2)) fun j w => x j w i) ∧
        ∀ r,
          W.Has ((Plane.probeMask (I := g.all) g.mid) (Real.coneUp (k r))) fun j w =>
            Function.segreCoeff (x j w) r := by
  simp [Ultrafilter.Series.purePair, hx.sees_digits, Ultrafilter.Series.World.sees_finset_sup,
    Filter.Eventually.worldSees_read Segre.typed_output.infer1, hx]
end
def _root_.Ultrafilter.Series.purePlus H :=
  L.purePair g n F (Nat.ig n H ·) (Nat.og n H H ·)
end
section
variable {K} [Field K] [NumberField K] (P : Nat.Setup K D₁) [Fintype ι] [DecidableEq ι]
  (r : Nat.Setup.Run P ι)
abbrev _root_.Nat.Setup.CO i :=
  Fin (2 * P.N i - 1)
def _root_.Nat.Setup.inp s i (j : Fin <| P.N i) :=
  P.angle.widthWiden (Nat.ig (P.N i) s j)
def _root_.Nat.Setup.bump H i (j : Fin <| P.N i) :=
  P.angle.widthCap (P.N i) H j
variable {ι₁ P} {u : Ultrafilter ι₁} {L : Ultrafilter.Series u}
  (W : Ultrafilter.Series.World L) (x : W.Val r.large.Assign) {s₁}
def _root_.Nat.Setup.Run.ori : r.large.Assign → r.old.Assign := fun z a b => z a b |>.1
def _root_.Nat.Setup.Run.digits a i (z : r.large.Assign) (j : Bool × Fin (P.N i)) :=
  z a j.1 |>.2 i j.2
def _root_.Nat.Setup.Run.pfx a i (k : P.CO i) z :=
  P.L.clip i (k.val / P.q) <| r.large.out a (P.slot k) z
def _root_.Nat.Setup.Run.mask {G} [FiniteGroups G] (s : ℝ) i :
    P.CO i → Cone.Sector.Probe L P.angle.all G := fun k =>
  Plane.probeMask P.angle.mid (Real.coneUp (Nat.og (P.N i) s r.H k))
def _root_.Nat.Setup.Run.Given (h : ∀ i, _ → ℝ) :=
  ∀ a i j, W.At (Real.coneUp (h i j.2)) fun z w => r.digits a i (x z w) j
def _root_.Nat.Setup.Run.Prefixes s :=
  ∀ a i k, W.Has (r.mask s i k) fun z w => r.pfx a i k <| x z w
structure _root_.Nat.Setup.Run.Loaded s where
  ax : W.Assigns r.large.env x
  high : r.H ≤ s
  given : r.Given W x <| P.inp s
variable (h : r.Loaded W x s₁) {r W x}
include h
def _root_.Nat.Setup.Run.Loaded.nonneg :=
  r.nonneg.trans h.high
attribute [simp] Width.og_zero Width.ig_zero Angle.widen_zero
theorem _root_.Nat.Setup.Run.Loaded.bottom a b {Y} (f : _ → Y) :
    Ultrafilter.Series.World.Side W P.angle b 0 fun z w => f <| x z w a b := by
  use le_rfl, h.ax.typed <| .of_forall fun _ => r.large.typed_proj.infer2 |>.post f
  simpa using h.ax.zero.map fun _ y => f y.infer2
open Matrix
theorem _root_.Nat.Setup.Run.Loaded.prefix_iff a i k :
    W.Has (r.mask s₁ i k) (fun z w => r.pfx a i k <| x z w) ↔
      W.Has (r.mask s₁ i k) fun z w => Function.segreCoeff (r.digits a i (x z w)) k := by
  have auxLemma' {I} {T} {f g : W.Val fun _ => P.L.Prefix i (k.val / P.q)}
    (h : W.Has T (f - g)) : W.Has T f ↔ W.Has T g
  constructor
  intro hf
  simpa using hf.sub h
  intro hg
  simpa using h.add hg
  have auxLemma b d :
    Ultrafilter.Series.World.Side W P.angle b (Nat.ig (P.N i) s₁ (P.deg d)) fun z w =>
      P.term i ((r.l a).sig (x z w ..).1) (x z w ..).2 d
  cases d
  · rename_i j
    constructor
    have := h.nonneg
    unfold Nat.ig
    positivity
    exact
      h.ax.typed <|
        .of_forall fun _ =>
          r.large.typed_proj a b |>.post fun y => P.term i ((r.l a).sig y.1) y.2 (.inl j)
    exact (h.given a i (b, j) |>.map fun _ p => P.L.δ ^ (j.val / P.q) * P.L.rep i p)
  rw [Nat.Setup.deg, Nat.ig,
    show Nat.wi .. = 0 by
      unfold Nat.wi
      omega,
    Nat.cast_zero, MulZeroClass.mul_zero]
  exact h.bottom a b fun y => P.term i ((r.l a).sig y.1) ..
  refine
    Iff.trans (auxLemma' ?_) <|
      ⟨P.angle.mid_le.has_mask_of_injective.infer1
          (.of_forall fun _ => P.L.insertLast_inj ..),
        fun hy => hy.mask_map P.angle.mid_le _⟩
  let X z w b := (r.l a).sig (x z w a b |>.1)
  let Z z w b := x z w a b |>.2
  let c d e z w :=
    if 2 * Nat.wo (P.N i) k < Nat.wi (P.N i) (P.deg d) + Nat.wi (P.N i) (P.deg e) then
      P.L.clip i (k.val / P.q) <|
        P.contrib i (X z w Bool.false) (X z w Bool.true) (Z z w Bool.false)
          (Z z w Bool.true) k d e
    else 0
  suffices W.Has _ fun z w => ∑ d, ∑ e, c d e z w
    by
    refine this.congr <| .of_forall fun z => funext fun w => ?_
    rw [Pi.sub_apply, Pi.sub_apply, eq_sub_iff_add_eq, add_comm]
    symm
    let x := X z w
    let z := Z z w
    have := k.isLt
    have hsum x z j :
      (∑ a, if P.slot (P.deg a) = j then (P.term i x z) a else 0) =
        (P.stage.M *ᵥ P.mix x z) j
    rw [Fintype.sum_sum_type, ← Equiv.sum_comp finProdFinEquiv .., Fintype.sum_prod_type]
    simp [Nat.Setup.deg, Nat.Setup.term, Nat.Setup.slot, Nat.add_mul_div_left _ _ P.pos,
        Nat.mod_eq_of_lt Fin.isLt.infer1, j.isLt.div_eq_of_lt]
    have twist r a b :
      ∃ c,
        (a + b) / P.q = a / P.q + b / P.q + c ∧
          P.stage.widthTwist (P.slot r) (P.slot a) (P.slot b) =
            if (a + b) % P.q = r % P.q then P.L.δ ^ c else 0
    refine ⟨_, P.pos.add_div, ?_⟩
    have := r.mod_lt P.pos
    simp [Nat.Stage.widthTwist, Nat.Setup.slot, Nat.Setup.stage, Nat.add_mod_eq_sub]
    grind
    have hh x y z w r a b :
      r < P.deg a + P.deg b →
        (P.L.clip i (r / P.q) <| P.contrib i x y z w r a b) = 0
    intro h
    obtain ⟨c, hc, ht⟩ := twist ..
    rw [Nat.Setup.contrib, ht]
    split
    rename_i he
    erw [Ideal.Quotient.eq_zero_iff_mem]
    apply
      Ideal.pow_le_pow_right
        (by
          by_contra! hf
          apply h.not_ge
          simpa [Nat.mod_add_div] using Nat.add_le_add he.le (hf.mul_le_mul_left P.q) :
          r / P.q < (P.deg a + P.deg b) / P.q)
    have tm x z a : P.term i x z a ∈ P.L.prime i ^ (P.deg a / P.q)
    cases a
    exact Ideal.mul_mem_right _ _ P.L.delta_pow_mem.infer2
    rename_i j
    rw [Nat.Setup.term, Nat.Setup.deg,
      (by
        rw [Nat.Setup.N, Nat.widthLow.len, mul_comm, Nat.mul_add_div P.pos, j.isLt.div_eq_of_lt,
          add_zero] :
        (P.N i + j.val) / P.q = P.L.m i),
      sub_add_sub_cancel.infer3.symm]
    apply AddMemClass.add_mem _ (P.L.crt .. |>.choose_spec i)
    apply P.L.dvd_iff.infer1 |>.mp ..
    rw [sub_add_sub_cancel.infer3.symm]
    apply dvd_add (dvd_trans (dvd_pow_self _ two_ne_zero) (P.S.sub_dvd ..))
    erw [Nat.Setup.mix, add_sub_cancel_right]
    simp
    rw [hc, pow_add, pow_add, mul_comm.infer2]
    exact Ideal.mul_mem_mul P.L.delta_pow_mem.infer2 (Ideal.mul_mem_mul tm.infer3 tm.infer3)
    simp
    unfold c Nat.Setup.Run.digits
    change
      P.L.clip i _
          (P.stage.gate (P.mix (x Bool.false) (z Bool.false))
            (P.mix (x Bool.true) (z Bool.true)) (P.slot k.val)) =
        _
    rw [sub_eq_iff_eq_add.symm, eq_comm]
    simp only [Nat.Stage.gate, Width.mul_sum, ← hsum.infer1, Finset.sum_mul, Finset.mul_sum,
        ite_mul,
      mul_ite, MulZeroClass.mul_zero, MulZeroClass.zero_mul,
      Finset.sum_comm (s := Finset.univ (α := P.q.Fin)), Finset.sum_ite_eq, Finset.mem_univ,
      reduceIte]
    rw [Finset.sum_comm]
    simp only [Function.segreCoeff, map_sum, Finset.sum_sub_distrib.infer2.symm]
    unfold Nat.wo Nat.wi
    dsimp only [x, z, Z]
    refine Sum.inl_injective.sum_of_injective _ _ _ ?_ fun a => ?_
    swap
    refine (Sum.inl_injective.sum_of_injective _ _) _ ?_ fun b => ?_
    swap
    rw [Nat.Setup.deg, Nat.Setup.deg]
    split
    rename_i h
    erw [ite_eq_right (by omega), sub_zero]
    obtain ⟨c, hc, ht⟩ := twist ..
    rw [Nat.Setup.term, Nat.Setup.term, ht]
    have rep y : P.L.red i (P.L.rep i y) = y :=
      FinPlace.widthRes.red_surjective.infer2 |>.choose_spec
    change P.L.insertLast i _ (z Bool.false i a * z Bool.true i b) = _
    conv_lhs =>
      erw [← rep (z ..), ← rep (z Bool.true i b), map_mul.infer3.symm, Nat.widthLow.insertLast,
        AddMonoidHom.liftOfRightInverse_comp_apply]
    simp
    grind
    rw [map_zero]
    split
    erw [sub_self]
    rw [sub_zero]
    refine .symm <| hh.infer2 _ _ k.val (.inl a) (.inl b) ?_
    simp only [Nat.Setup.deg]
    omega
    all_goals
      rintro (a | a) ha
      tauto
      try apply Finset.sum_eq_zero; intro b _
      split
      erw [sub_self]
      rw [sub_zero]
      apply hh
      simp only [Nat.Setup.deg] at *
      omega
  simp only [Finset.sum_apply.infer3.symm]
  refine
    Ultrafilter.Series.World.has_sum fun d _ => Ultrafilter.Series.World.has_sum fun e _ => ?_
  unfold c
  split
  rename_i hh
  refine
    auxLemma.infer2 |>.combine auxLemma.infer2 ?_ fun _ u v =>
      P.L.clip.infer2 <| Nat.Stage.widthTwist .. * (u * v)
  unfold Nat.og Nat.ig
  have := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) h.nonneg
  push_cast at this
  linarith [h.high]
  exact Ultrafilter.Series.World.has_zero
end
section
variable [Field ι] [NumberField ι] {P : Nat.Setup ι D₁} {A} [Fintype A] [DecidableEq A]
  {r : Nat.Setup.Run P A}
  {v : FinPlace ι} {L : FinPlace.ScaledModel v 0} {W : Ultrafilter.Series.World L.series}
  {x}
section
def _root_.Nat.Setup.Run.D_ne : (D₁ : 𝓞 ι) ≠ 0 :=
  Nat.cast_ne_zero.mpr P.L.gt.ne_zero_of_lt
variable {s} (h : r.Loaded W x s) [L.WindowLaws]
include h
theorem _root_.Nat.Setup.Run.Loaded.core_iff :
    W.Sees (r.core.read L) x ↔ W.Sees (r.base.read L) fun z w => r.ori <| x z w := by
  have lo a b {Y} (f : P.L.Digits P.q → Y) :
    Ultrafilter.Series.World.Side W P.angle b (2 * r.H) fun z w => f (x z w a b).2
  use two_pos.le.mul_nonneg r.nonneg,
    h.ax.typed <| .of_forall fun _ => r.large.typed_proj a b |>.post fun y => f y.2
  exact
    (by refine
          Ultrafilter.Series.World.known_pi.mpr fun i =>
            Ultrafilter.Series.World.known_pi.mpr fun j => h.given a i (b, j) |>.cool ?_
        simp only [Cone.temp_up]
        refine fun _ =>
          Angle.widen_mono.infer1 ((h.high.mul_le_mul_of_nonneg_left two_pos.le).trans ?_)
        exact le_mul_of_one_le_right (mul_nonneg zero_le_two h.nonneg) <| mod_cast by
          unfold Nat.wi
          omega :
        W.At.infer2) |>.map _
  have : W.Assigns r.old.env fun z w => r.ori _ :=
    h.ax.map (.of_forall fun _ _ _ _ e a b this => congrArg.infer1 (e a b this))
  simp [Nat.Setup.Run.base, Nat.Setup.Run.core]
  apply and_congr
  all_goals
    simp only [Nat.Packet.sees_markers, Nat.Packet.sees_taps, h.ax, this, true_and]
    repeat' apply forall_congr'; intro
  rename_i a d _ b j
  let σ := d.σ⁻¹
  let I := P.angle.leaf d.band
  let new := fun z w => σ • r.large.sig a b j <| x z w
  let old := fun z w => σ • r.old.sig a b j (r.ori (x z w))
  let y := (D₁ : 𝓞 ι) • old
  let c := Cone.Sector.cutFull <| P.angle.side b
  let f := I.up 0 r.top
  have : L.RealizesProfile W c f (new - y)
  have aux (a b : 𝓞 ι) : σ • (D₁ * a + b) - D₁ * σ • a = σ • b := Subtype.ext (by simp : σ (D₁
      * a + b) - (D₁ * σ • a) = σ b)
  rw [(funext fun z => funext fun w => aux (r.old.sig a b j (r.ori (x z w))) _ :
      new - y = fun z w => σ • P.L.signal (x z w a b).2 j)]
  have := lo a b (σ • P.L.signal · j)
  apply FinPlace.ScaledModel.RealizesProfile.up_of_exact.infer1
  apply this.floor.hasTapMod_of_at (c := c) this.typed this.high
  intros
  simp
  have := r.nonneg
  exact (r.top_le.trans (by linarith)).trans (Angle.le_widen _ (mul_nonneg zero_le_two r.nonneg))
  change L.RealizesProfile _ c f new ↔ L.RealizesProfile _ c f old
  apply
    Iff.trans
      ⟨fun hn => by simpa [← sub_eq_add_neg] using hn.add this.neg,
        fun hy => by simpa using this.add hy⟩
  have nn u : 0 ≤ f u
  unfold f Band.up Real.rise
  positivity
  have : Real.Radial 0 f := I.window_up.infer2 |>.toRadial
  simp [y, this.smul_iff <| Nat.Setup.Run.D_ne (P := P), nn]
  rename_i i j
  have := r.depth_le i
  let t := r.h i
  let u := r.B i
  have aux x y z w :
    P.stage.gate (P.mix x z) (P.mix y w) j =
      D₁ ^ 2 * P.stage.gate x y j + D₁ * P.stage.gate x (P.L.signal w) j +
        P.stage.gate (P.L.signal z) (P.mix y w) j
  have h x z : P.mix x z = (D₁ : 𝓞 ι) • x + P.L.signal z := rfl
  simp only [Nat.Stage.gate, Width.mul_sum, h, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.smul_apply, Finset.mul_sum, Finset.sum_add_distrib.symm]
  congr with i
  congr with j
  ring
  let localVal := (D₁ : 𝓞 ι) ^ 2
  let p := fun z w => r.large.row u j <| x z w
  let q := fun z w => localVal * r.old.row u j (r.ori (x z w))
  have : W.HasTapMod P.angle.cut t 0 (p - q)
  refine
    (Ultrafilter.Series.World.hasTapMod_pointwise_sum (s := Finset.univ) fun a _ =>
          (by   refine
                  (((h.bottom a Bool.false fun y => (r.l a).sig y.1).combine_exact
                            (lo a Bool.true P.L.signal) (by linarith) fun u v =>
                            (D₁ : 𝓞 ι) * P.stage.gate u v j).add <|
                        lo a Bool.false P.L.signal |>.combine_exact
                          (h.bottom a Bool.true (r.large.leaf a).sig) (by linarith) fun u v =>
                          P.stage.gate u v j).congr
                    (.of_forall fun z => funext fun w => ?_)
                simp [eq_sub_iff_add_eq, add_comm, add_assoc.infer3.symm]
                exact aux .. |>.symm :
                W.HasTapMod P.angle.cut t 0 fun z w =>
                  r.large.out a j (x z w) -
                    localVal * r.old.out a j (r.ori (x z w))).mul_left <|
            u a).congr <|
      .of_forall fun z => funext fun w => ?_
  simp [p, q, Nat.Packet.row, Finset.mul_sum, ← Finset.sum_sub_distrib]
  grind
  apply
    Iff.trans (b := W.HasTapMod P.angle.cut t 0 q) _
      ⟨fun hq => hq.of_mul (pow_ne_zero _ (Nat.Setup.Run.D_ne (P := P))), fun hy =>
        hy.mul_left localVal⟩
  refine (⟨fun hp => by simpa using hp.sub this, fun hq => ?_⟩ : W.HasTapMod P.angle.cut t 0 p ↔ _)
  simpa using this.add hq
end
variable (hx : W.Assigns (fun _ => r.large.env) x) (r L)
abbrev _root_.Nat.Setup.Run.Request :=
  Ultrafilter.Series.Read L.series fun _ => r.large.env
def _root_.Nat.Setup.Run.path : ℝ → r.Request L := fun s =>
  r.core.read L ⊔
    ((Finset.univ.sup fun a =>
        Finset.univ.sup fun i =>
          Finset.univ.sup fun j =>
            Plane.readTap (Real.coneUp (P.inp s i j.2)) fun _ x => r.digits a i x j) ⊔
      Finset.univ.sup fun a =>
        Finset.univ.sup fun i =>
          Finset.univ.sup fun k => r.mask s i k |>.read fun _ => r.pfx a i k)
def _root_.Nat.Setup.Run.separate :
    r.large.Assign ≃ r.old.Assign × (A → ∀ i, Bool × Fin (P.N i) → P.L.k i)
    where
  toFun x := (r.ori x, fun a i => r.digits a i x)
  invFun x a b := (x.1 .., fun i j => x.2 a i (b, j))
  left_inv _ := rfl
abbrev _root_.Nat.Setup.Run.sepEnv :=
  r.old.env.prod
    (Function.Each.envPi fun _ : A =>
      Function.Each.envPi fun i => Angle.segreEnv P.angle (P.N i) <| P.L.k i)
theorem _root_.Nat.Setup.Run.iso : r.large.env.IsIso r.sepEnv r.separate := fun I x y => ⟨fun h =>
  ⟨fun a b hr => congrArg Prod.fst <| by tauto, fun a i j hr =>
    congrArg (·.2 i j.2) <| h a j.1 hr⟩, fun h a b hr =>
  Prod.ext (h.1.infer2 hr) (funext fun i => funext fun j => h.2 a i (b, j) hr)⟩
def _root_.Nat.Setup.Run.assigns_digits a i :=
  hx.map <| .of_forall fun _ _ _ _ h => r.iso.local h |>.2 a i
def _root_.Nat.Setup.Run.independent
    (T : ∀ i, L.series.Reading P.angle (P.N i) <| P.L.k i) : r.Request L :=
  ((r.base.read L).prod
        (Ultrafilter.Series.Read.pi fun _ => Ultrafilter.Series.Read.pi T)).comap
    fun _ => r.separate
def _root_.Nat.Setup.Run.sees_independent T :
    W.Sees (r.independent L T) x ↔
      (W.Sees (r.base.read L) fun z w => r.ori <| x z w) ∧
        ∀ a i, W.Sees (T i) fun z w => r.digits a i <| x z w := by
  rw [Nat.Setup.Run.independent, Filter.Eventually.sees_comap r.iso.local, and_iff_right hx,
    Ultrafilter.Series.World.sees_prod]
  simp [Ultrafilter.Series.World.sees_pi]
  rfl
end
variable [Field ι] [NumberField ι]
section
variable (P : Nat.Setup ι D₁)
def _root_.Nat.Setup.solo :=
  P.packet fun _ : Unit => P.S.leaf
def _root_.Nat.Setup.reshape : P.solo.Assign ≃ (Bool × P.S.d.Fin → FinPlace.widthRes P.aux)
    where
  toFun x i := x () i.1 i.2
  invFun y _ b j := y (b, j)
theorem _root_.Nat.Setup.reshape_iso : P.solo.env.IsIso (P.angle.segreEnv ..) P.reshape :=
  fun _ _ _ =>
  ⟨fun h i hi => congrFun (by solve_by_elim) i.2,
    fun h _ b hb => funext fun j => h (b, j) hb⟩
end
variable {A} [Fintype A] (C₁ : WindowPrice.System ι)
theorem _root_.WindowPrice.System.widthReserve [Profiles] (P : Nat.Packet ι D₁ A) base B h H
    (hh : ∀ a, h a ≤ H) m :
    m ≠ 0 →
      C₁.C.cost (base + P.taps B h + P.taps B (fun _ => H) m) ≤
        C₁.C.cost (base + P.taps B h) +
          P.angle.ω * D₁ * ∑ a, (H - h a) * (Module.finrank ℚ ι * Real.log m) :=
              fun hm => C₁.C_transfer.cost_le_of_ub fun L => by
              let c a := P.angle.cut.J.mass * (H - h a) * (Module.finrank ℚ ι * Real.log m)
              rw [Cone.Env.Test.read_add, Cone.Env.Test.read_add,
                (by
                  simp [c, Finset.mul_sum]
                  grind :
                  P.angle.ω * D₁ * ∑ a, (H - h a) * (Module.finrank.infer2 * Real.log m) =
                    ∑ a, ∑ _i : Fin D₁, c a)]
              refine
                (by   simp only [Nat.Packet.taps, Nat.Packet.tap, Cone.Env.Test.read_sum,
                        Cone.Env.Test.read_tap, map_sum]
                      exact
                        Ultrafilter.Series.Read.ub_finset_sup fun a _ =>
                          Ultrafilter.Series.Read.ub_finset_sup fun _ _ =>
                            hm.tapMod_grow P.typed_row.infer2 (hh a) :
                      P.taps B _ m |>.read L |>.UB (P.taps B h m |>.read L) _) |>.sup_left
                    _ |>.mono le_rfl (le_rfl.sup_le (le_sup_of_le_right ?_))
              intro W x hx
              exact (P.sees_taps.mp hx).elim fun hx hp =>
                P.sees_taps.mpr ⟨hx, fun _ _ => hp.infer2.dvd dvd_zero.infer1⟩
section
open Kronecker
variable {J} [Fintype J] (P : Nat.Packet ι D₁ <| A × J)
def _root_.Nat.Packet.slicesIso :
    (Function.Each.envPi (P.slice · |>.env)).IsIso P.env
      { toFun x a := x a.2 a.1, invFun x j a := x.infer1 } :=
  fun _ _ _ => ⟨by solve_by_elim, fun h j a => h.infer1⟩
def _root_.Nat.Packet.slicesProj j :
    Function.Each.envPi (P.slice · |>.env) |>.Local (P.slice j).env (· j) :=
  by solve_by_elim
def _root_.Nat.Packet.slicesTaps [DecidableEq J] B h m :
    (P.taps (B ⊗ₖ 1) (h ·.1) m).pull P.slicesIso.local =
      ∑ j, (P.slice j |>.taps B h m).pull (Nat.Packet.slicesProj ..) := by
  simp [Nat.Packet.taps, Fintype.sum_prod_type_right, Nat.Packet.tap]
  refine
    rfl.sum_congr fun j _ =>
      rfl.sum_congr fun a _ =>
        rfl.sum_congr fun i _ =>
          congrArg (fun t => Cone.Env.Cmd.testRun.infer2) <|
            Cone.Env.Tap.ext rfl (funext fun x => ?_) rfl
  simp [Nat.Packet.rowTap, Nat.Packet.row,
    Fintype.sum_prod_type, Matrix.one_apply]
  rfl
end
open Real
variable (g : OAI.NumberTheory.Beal.Rate)
def _root_.OAI.NumberTheory.Beal.Rate.ρ :=
  g.r (-2000000)
section
variable [Profiles] (C : WindowPrice.System ι)
  (sat :
    ∀ L : FinPlace.ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → L.series.Saturated)
  (P : Nat.Setup ι D₁) {ε g} (hs : P.Static g ε) (ha : P.angle.η = g.r (-1000000000))
include sat
set_option maxHeartbeats 500000 in
theorem _root_.WindowPrice.System.coldStep {P : Nat.Setup ι D₁} {A} [Fintype A] [DecidableEq A]
    (r : Nat.Setup.Run P A) :
    C.C.cost r.base + Fintype.card A * P.totalGain r.H ≤ C.C.cost (r.core + r.reserve) := by
  apply C.C_transfer'.le (.add (.cost r.base) (.const _)) <| .cost _
  intro ⟨L, hL⟩
  rw [Ultrafilter.Asymptotic.const_le.symm, map_add, L.const_testPrice, L.const_testPrice]
  have hr := r.nonneg
  have ht a i k : ∀ᶠ _ : L.ι in L.U, r.large.env.Typed P.angle.all <| r.pfx a i k :=
    .of_forall fun _ => r.large.typed.infer1
  have pathEq {W : Ultrafilter.Series.World L.series} {x s} (hx : W.Assigns r.large.env x) :
    W.Sees (r.path L s) x ↔
      W.Sees (r.core.read L) x ∧ r.Given W x (P.inp s) ∧ r.Prefixes W x s
  simp [Nat.Setup.Run.path, Ultrafilter.Series.World.sees_finset_sup,
      Ultrafilter.Series.World.sees_tap,
    hx, Nat.Setup.Run.Given, Nat.Setup.Run.Prefixes]
  intro _ _
  iterate 3 apply forall_congr'; intro
  rename_i a i k
  rw [Filter.Eventually.worldSees_read (ht a i k), and_iff_right hx]
  have mid {a b c} :
    a + b = 2 * c → c.coneUp = (1 - (1 : ℝ) / 2) • a.coneUp + ((1 : ℝ) / 2) • Real.coneUp b
  simp [Cone.up_mul.infer2.symm, Cone.up_add.infer2.symm]
  grind
  have :
    Ultrafilter.Series.Read.Interp (1 / 2) (r.path L 0) (r.path L (2 * r.H)) <| r.path L r.H
  refine Real.interp_refl.infer2 |>.sup (.sup ?_ ?_) <;>
    iterate 3 apply Ultrafilter.Series.Read.interp_finset_sup; intro _ _
  exact
    Ultrafilter.Series.Read.interp_tap.infer1 <|
      mid <| by unfold Nat.Setup.inp Angle.widthWiden Nat.ig; ring
  exact P.angle.mid_le.interp_read_mask ht.infer3 (mid (by unfold Nat.og; ring))
  have :=
    this.mono
        (by
          simp
          intro W x hx
          have h := Ultrafilter.Series.World.sees_sup.mp hx
          refine
            (pathEq hx.assigns).mpr
              ⟨h.1, fun a i j => ?_, fun a i k => by
                simp [Nat.Setup.Run.mask]
                apply
                  (r.unit.hasTapMod_of_mulVec (fun a => r.large.sees_taps.mp h.2 |>.2 ..) a).send
                    fun _ => P.L.clip .. |>.toAddMonoidHom
                intros
                rw [map_nsmul, nsmul_eq_mul, ← map_natCast (P.L.clip ..)]
                apply mul_eq_zero_of_left
                erw [Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
                apply Ideal.pow_le_pow_right (show _ < 2 * P.L.m i from ?_)
                rw [two_mul, pow_add, pow_two]
                have := P.L.dvd_iff _ dvd_rfl i
                exact Ideal.mul_mem_mul this this
                rw [P.pos.div_lt_iff_lt_mul, mul_assoc]
                exact k.isLt.trans_le Nat.sub_le.infer2⟩
          simp [Nat.Setup.inp]
          exact hx.assigns.zero.map fun _ x => r.digits a i x j :
          r.path L 0 ≤ (r.core + r.reserve).read L)
        (fun W x hx => by
          have := hx.assigns
          let ⟨hb, ht⟩ := r.sees_independent L this _ hx
          have hb' : r.Given W x (P.bump r.H) := fun a i =>
            Ultrafilter.Series.World.Assigns.sees_digits (r.assigns_digits L this ..) ht.infer2
          have h : r.Loaded W x (2 * r.H)
          refine .mk this (by linarith) fun a i j => hb'.infer3 |>.cool ?_
          simp
          exact P.angle.widen_mono r.nonneg.le_add_of_nonneg_right
          refine
            (pathEq this).mpr
              ⟨h.core_iff.mpr hb, h.given, fun a i k => h.prefix_iff.infer3 |>.mpr ?_⟩
          have side b j : Ultrafilter.Series.World.Side .. :=
            ⟨add_nonneg
                (by
                  unfold Nat.ig
                  positivity)
                r.nonneg,
              this.typed (.of_forall fun _ => r.large.typed_proj a b |>.post fun y => y.2 ..),
              hb' a i (b, j)⟩
          unfold Function.segreCoeff
          iterate 2
            conv => rhs; ext z; erw [Finset.sum_fn.infer2.symm]
            erw [Finset.sum_fn.infer2.symm]
            apply Ultrafilter.Series.World.has_sum
            intros
          rename_i d _ e _
          split_ifs
          apply side.infer2 |>.combine side.infer2 ..
          rename_i he
          rw [he.symm]
          dsimp only
          rw [Nat.og, Nat.ig, Nat.ig, add_add_add_comm.infer1, mul_add.infer3.symm,
            Nat.cast_add.infer2.symm,
            (by
              unfold Nat.wi Nat.wo
              omega : Nat.wi .. + Nat.wi .. = 2 * Nat.wo (P.N i) (d.val + e.val)),
            Nat.cast_mul]
          exact le_of_eq <| by ring
          exact Ultrafilter.Series.World.has_zero :
          r.path L (2 * r.H) ≤
            r.independent L (Ultrafilter.Series.pureDigits L.series _ _ _ <| P.bump r.H ·))
        (fun W x hx => by
          have := hx.assigns
          let ⟨hc, hd, hp⟩ := pathEq this hx
          have h : r.Loaded .. := .mk this le_rfl hd
          refine
            r.sees_independent L this _ |>.mpr
              (.intro (h.core_iff.mp hc) fun a i =>
                (Ultrafilter.Series.World.Assigns.sees_pair (r.assigns_digits L this ..)).mpr
                  ⟨fun j => ?_, fun k => h.prefix_iff.infer3 hp.infer3⟩)
          apply hd.infer3 |>.cool
          simp
          exact
            Angle.le_widen _
              (by
                unfold Nat.ig
                positivity) :
          r.independent L (fun _ => Ultrafilter.Series.purePlus L.series _ _ _ r.H) ≤
            r.path L r.H) |>.cost
      (by norm_num)
  have := this.add_le_add this
  rw [add_add_add_comm, add_smul.infer3.symm, add_smul.infer3.symm] at this
  norm_num only [one_smul] at this
  have := sub_le_iff_le_add.mpr this
  simp only [Nat.Setup.Run.independent, Filter.Eventually.cost_comap (.of_forall fun _ => r.iso),
    Ultrafilter.Series.Read.prod_cost, Ultrafilter.Series.Read.pi_cost] at this
  rw [add_add_add_comm, add_sub_add_comm, add_sub_cancel_right] at this
  refine le_trans (le_rfl.add_le_add ?_) this
  rw [Nat.Setup.totalGain, nsmul_eq_mul.infer2.symm, Finset.card_univ.symm,
    Finset.sum_const.infer1.symm]
  simp only [map_sum, Finset.sum_add_distrib.symm, Finset.sum_sub_distrib.infer2.symm]
  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ => ?_
  rw [Angle.widthGain, two_mul, map_sub, map_add]
  let g := P.angle
  let n := P.N i
  let F := P.L.k i
  let H := r.H
  have :
    L.U.asymptoticConst (Angle.widthVal g n H (Real.log (Nat.card F))) ≤
      (Ultrafilter.Series.purePlus L.series g n F H).cost := by
    let hi := L.series.purePlus g n F H
    let c := Nat.center n H
    have hc : 0 ≤ c
    unfold c Nat.center
    positivity
    have :
      Ultrafilter.Series.Read.Interp _ hi _ <|
        L.series.purePair g n F (fun _ => c) fun _ => c + H
    refine
      (Ultrafilter.Series.Read.interp_finset_sup fun i _ =>
            Ultrafilter.Series.Read.interp_tap _ <| mid <| Width.ig_rev ..).sup <|
        Ultrafilter.Series.Read.interp_finset_sup fun r _ =>
          LE.le.interp_read_mask Segre.typed_output.infer1 g.mid_le <|
            mid (b := n.og H H r.rev) ?_
    dsimp only [c]
    rw [Nat.og, Nat.og, add_add_add_comm, mul_add.infer3.symm, Nat.cast_add.infer2.symm,
      (by
        unfold Nat.wo
        grind : Nat.wo.infer2 + Nat.wo.infer2 = 2 * n),
      Nat.cast_mul, Nat.center]
    ring
    apply
      le_trans.infer1 <|
        (LE.le.cost_mono
              (@fun W x hx => by
                let ⟨hi, ho⟩ := Ultrafilter.Series.World.Assigns.sees_pair hx.assigns |>.mp hx
                have hs : (W.shift <| -Real.coneUp c).Assigns ..
                rw [Ultrafilter.Series.World.Assigns.assigns_shift_iff hx.assigns, neg_neg]
                exact Ultrafilter.Series.World.known_pi.mpr hi
                rw [LE.le.sees_raise hc, Ultrafilter.Series.segreTaps, Segre.sees_outputs]
                use hs
                intro r
                have := Ultrafilter.Series.World.has_shift (a := -Real.coneUp c).mpr <| ho r
                simp only [Plane.probeMask, Cone.Sector.Probe.shift_focus.infer2 _ g.mid_le,
                  Cone.Sector.Probe.shift_tap, Cone.up_add, add_comm (Real.coneUp c),
                  add_neg_cancel_right] at this
                exact
                  this.change_focus g.mid_le <| hs.zero.map fun _ y => Function.segreCoeff y r :
                (Ultrafilter.Series.segreTaps ..).raise c ≤
                  L.series.purePair g n F (fun _ => c) fun _ => c + H)).trans <|
          by
          simpa [← add_smul] using
            this.cost (by norm_num) |>.trans <|
              add_le_add le_rfl <|
                smul_le_smul_of_nonneg_left
                    (by
                      let f : Function.End <| Bool × n.Fin → F := fun x i => x (i.1, i.2.rev)
                      have : Function.Involutive f := fun x => funext fun i => by simp [f]
                      let A (_ : L.ι) := Angle.segreEnv g n F
                      have he j : A j |>.Local (A j) f := by tauto
                      have hi j : A j |>.IsIso _ this.toPerm :=
                        Cone.Env.isIso_iff.mpr ⟨he j, he j⟩
                      refine
                        le_trans (LE.le.cost_mono ?_)
                          (Filter.Eventually.cost_comap (Filter.Eventually.of_forall hi) _).le
                      refine
                        Ultrafilter.Series.Read.le_iff.mpr fun W x hx =>
                          Ultrafilter.Series.World.Assigns.sees_pair hx.assigns |>.mpr ?_
                      have :=
                        (Filter.Eventually.sees_comap (Filter.Eventually.of_forall he)).mp hx |>.2
                      let ⟨hi, ho⟩ :=
                        Ultrafilter.Series.World.Assigns.sees_pair this.assigns |>.mp this
                      refine ⟨fun i => by simpa [f] using hi (i.1, i.2.rev), ?_⟩
                      intro r
                      have rev (x : Bool × n.Fin → F) (r : Fin (2 * n - 1)) :
                        Function.segreCoeff (f x) r = x.segreCoeff r.rev
                      refine
                        Fin.revPerm.sum_equiv _ _ fun a =>
                          Fin.revPerm.sum_equiv _ _ fun b => ?_
                      simp [n, f,
                        (by grind : a.val + b.val = r.val ↔ a.rev.val + b.rev.val = r.rev.val)]
                      simpa only [rev, Fin.rev_rev] using ho r.rev :
                      (L.series.purePair g n F (n.ig H ·.rev) ..).cost ≤ hi.cost) <|
                  by norm_num
    rw [LE.le.cost_raise _ hc, Angle.widthVal, map_add]
    refine add_le_add (sat L hL g n F H hr) <| le_of_eq ?_
    simp only [Ultrafilter.Series.Read.cost_tap_id_pi, LE.le.cost_tap_id_atom_up hc,
      Angle.mass_side, map_sum.infer3.symm, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]
    grind
  refine sub_le_sub (this.add_le_add this) <| le_of_eq ?_
  let h := P.bump r.H i
  let A (i : Bool × n.Fin) (_ : L.ι) := Cone.Sector.atom (g.side i.1) F
  let d i : Ultrafilter.Series.Read L.series <| A i :=
    Plane.readTap (Real.coneUp (h i.2)) fun _ => id
  rw [(Ultrafilter.Series.Read.ext fun W x hx => by
    simp [hx.sees_digits, Ultrafilter.Series.World.sees_pi, d,
    Ultrafilter.Series.World.sees_tap, A, Ultrafilter.Series.World.assigns_pi.mp hx] :
      L.series.pureDigits g n F h = Ultrafilter.Series.Read.pi d),
    Ultrafilter.Series.Read.pi_cost, Angle.spent, map_sum]
  congr with i
  rw [LE.le.cost_tap_id_atom_up <|
      show 0 ≤ h i.2
        by
        unfold h Nat.Setup.bump Angle.widthCap Angle.widthWiden Nat.ig
        have := g.pos
        positivity,
    Angle.mass_side, mul_comm g.ω]
  rfl
include hs ha
theorem _root_.WindowPrice.System.widthGood : P.family.Good C.C.cost g D₁ ε := by
  have aux t w (hw : 2 * Module.finrank ℚ ι * w ≤ g.r 600000) :
    t * 2 * Module.finrank ℚ ι * w - g.r (-10000) ≤ 2 * Module.finrank ℚ ι * w * (t - g.ρ)
  rw [mul_sub]
  refine sub_le_sub (by grind) ?_
  unfold OAI.NumberTheory.Beal.Rate.ρ
  exact mul_comm _ g.r.infer1 ▸ (le_rfl.rm g.r_pos.infer1.le hw).rf (by decide)
  have hq : g.r 10000000 ≤ P.q := (g.cast_n 10000000).ge.trans (Nat.cast_le.mpr hs.q_lo)
  have gain {H} (hH : 0 ≤ H) (hh : H ≤ g.r 500000) {n : ℕ} (lo : g.r 9000000 ≤ 2 * n)
    (hi : 2 * n ≤ g.r 200000000) (F : Type) [FiniteNE F] :
    P.angle.ω * log (Nat.card F) * (2 * n * (H - g.ρ)) ≤
      Angle.widthGain P.angle n H (log (Nat.card F))
  rw [Width.gain_eq, mul_sub.infer1]
  refine
    mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _)
      (P.angle.omega_pos.le.mul_nonneg (log_nonneg (by exact_mod_cast Nat.card_pos)))
  generalize (2 : ℝ) * n = u at *
  have := Trans.trans g.r_pos.infer1 lo
  rw [(by
      unfold Angle.widthLoss
      grind : Angle.widthLoss .. = u * (22 * P.angle.η + 4 * P.angle.η * u + 2 / √u)),
    mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ this.le
  rw [OAI.NumberTheory.Beal.Rate.ρ]
  have : g.r 4500000 ≤ √u
  apply le_sqrt_of_sq_le
  · rw [g.r_pow]
    exact Trans.trans (g.r_strictMono.monotone (by decide)) lo
  rw [ha, div_eq_mul_inv]
  exact
    (hh.rm hH ((((g.rc 22 (by norm_num)).rm (by positivity) le_rfl).ra
      (((g.rc 4 (by norm_num)).rm (by positivity) le_rfl).rm
        (mul_nonneg (by norm_num) g.r_pos.infer1.le) hi)).ra
      ((g.rc 2 (by norm_num)).rm (by positivity) this.ri))).rf (by decide)
  have total {H} :
    0 ≤ H →
      H ≤ g.r 500000 →
        P.angle.ω * P.q * (2 * Module.finrank ℚ ι * log D₁ * (H - g.ρ)) ≤ P.totalGain H
  intro hH hh
  have := congrArg (fun n : ℕ => log n) P.L.prod_card
  simp [Real.log_prod] at this
  rw [mul_assoc 2 _, this.symm, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  apply le_trans.infer1 <| gain hH hh ..
  simp
  grind
  simp
  apply le_trans _ (le_mul_of_one_le_left (by positivity) one_le_two)
  apply le_trans _ (le_mul_of_one_le_left (Nat.cast_nonneg P.q) _)
  · exact Trans.trans (g.r_strictMono.monotone (by decide)) hq
  · exact_mod_cast P.L.pos i
  simp
  exact ((g.rc 2 (by norm_num)).rm (by positivity)
    ((hs.m_le i).rn.rm (by positivity) hs.q_hi.rn)).rf (by decide)
  have wh n : (P.leaf n).width = (P.leaf 0).width + n * log D₁
  induction n
  simp
  rename_i ih
  simp [P.leaf_succ, P.width_expand, ih, add_mul, add_assoc]
  have hω := P.angle.omega_pos.le.mul_nonneg P.q.cast_nonneg
  exact
    .mk hs.q_lo hs.q_hi ha
        (by
          let ⟨b, h⟩ := Finite.exists_le P.L.m
          use b
          exact
            P.L.dvd_iff.infer1.mpr fun i => Ideal.pow_le_pow_right (h i) P.L.delta_pow_mem.infer2)
        hs.width_zero wh hs.shaped hs.tame
        (by
          refine fun n hn t ht hh => (mul_le_mul_of_nonneg_left (aux t
              (P.leaf n).width ?_) hω).trans ?_
          rw [wh]
          exact (((g.rc 2 (by norm_num)).rm (by positivity) hs.degree).rm (by positivity)
            (hs.width_zero.ra (hn.rn.rm (by positivity) hs.log_le))).rf (by decide)
          clear hn
          have : t ≤ g.r 500000 := hh.rf (by decide)
          induction n
          have aux h (this : 0 ≤ h) :
            P.angle.widthGain P.S.d t h ≤ P.angle.widthSeg P.S.d t h
          rw [Width.gain_eq, mul_comm.infer1 t, mul_sub.infer3.symm, mul_assoc.infer3.symm,
            mul_comm.infer1 t, mul_assoc.infer3.symm]
          apply mul_le_mul_of_nonneg_left
          have := P.angle.pos
          unfold Angle.widthLoss
          nlinarith [Real.sqrt_nonneg (2 * P.S.d),
            show 0 ≤ P.angle.η * P.S.d * P.S.d by positivity]
          have := P.angle.omega_pos
          positivity
          refine
            le_trans ?_
              (le_trans
                (aux (log (Nat.card (FinPlace.widthRes P.aux)))
                  (log_nonneg (by exact_mod_cast Nat.card_pos)))
                ?_)
          swap
          · refine C.C_transfer'.le (.const _) (.cost _) fun ⟨L, hL⟩ => ?_
            rw [Ultrafilter.Asymptotic.const_le.symm, L.const_testPrice]
            apply sat L hL P.angle P.S.d _ t ht |>.trans
            rw [← Filter.Eventually.cost_comap (.of_forall fun _ => P.reshape_iso)]
            apply LE.le.cost_mono
            intro W x hx
            let ⟨hx, hp⟩ := P.solo.sees_taps.mp hx
            rw [Filter.Eventually.sees_comap (.of_forall P.reshape_iso.local),
              Ultrafilter.Series.segreTaps, Segre.sees_outputs]
            refine ⟨hx, hx.map (.of_forall P.reshape_iso.local), fun k => ?_⟩
            let : P.q.Fin :=
              .mk k <| k.isLt.trans_le <| Trans.trans Nat.sub_le.infer2 P.S.len.ge
            exact
              ((hp () this).send_exact P.aux.resRed.toAddMonoidHom).congr
                (.of_forall fun z =>
                  funext fun w => by
                    simp [Nat.Packet.row]
                    have aux x k :
                      P.aux.resRed
                          (P.stage.gate (P.S.sig fun i => x (Bool.false, i))
                            (P.S.sig fun i => x (Bool.true, i)) k) =
                        Function.segreCoeff x k
                    have := P.S.len
                    have : P.S.d ≤ P.q := by omega
                    simp [Nat.Stage.gate, Width.mul_sum, Nat.Setup.stage,
                      P.S.target]
                    symm
                    refine
                      this.castLE_injective.sum_of_injective _ _ _ (fun i hi => ?_)
                        fun i => ?_
                    simp [show ¬i.val < P.S.d by simp_all]
                    refine
                      this.castLE_injective.sum_of_injective _ _ _ (by simp_all) fun j => ?_
                    simp_all
                    grind [Nat.Stage.widthTwist]
                    exact aux (P.reshape _) this)
          have hd : (2 : ℝ) * P.S.d = P.q := mod_cast P.S.len.symm
          apply
            le_trans _
              ((gain ht this
                    (hd ▸ Trans.trans (g.r_strictMono.monotone (by decide)) hq))
                  (hd ▸ hs.q_hi.rn.rf (by decide))
                _)
          have : 0 < Module.finrank ℚ ι := Module.finrank_pos
          simp [hd, P.leaf_zero, P.S.width P.pos, FinPlace.widthStart]
          field_simp
          grind
          rename_i n ih
          refine le_trans ?_ <| le_trans (ih.add_le_add (total ht this)) ?_
          rw [P.leaf_succ, P.width_expand]
          grind
          · let : Nat.Setup.Run P Unit :=
              .mk t ht (P.leaf n) 1 isUnit_one _ (Function.const _ le_rfl) 0 t le_rfl
            have hc :=
              C.coldStep sat this |>.trans
                (by
                  simpa [this, Nat.Setup.Run.core, Nat.Setup.Run.reserve] using
                    C.widthReserve this.large 0 this.B this.h this.H this.depth_le _
                      ((pow_ne_zero _) (one_pos.trans P.L.gt)))
            simpa [Nat.Setup.Run.base, this] using! hc) <|
      by
      intro A _ _ n B hB s top htop h this _ _ H
      let : Nat.Setup.Run .. :=
        .mk H g.r_pos.infer1.le (fun xc => P.leaf (n xc)) B hB h this s top htop
      refine Trans.trans (le_rfl.add_le_add ?_) (C.coldStep sat this)
      rw [mul_comm.infer1 (Fintype.card A : ℝ), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ Nat.cast_nonneg.infer1
      exact
        Trans.trans
          (mul_le_mul_of_nonneg_left (aux H _
            ((((g.rc 2 (by norm_num)).rm (by positivity) hs.degree).rm (by positivity)
              hs.log_le).rf (by decide))) hω)
          (total this.nonneg le_rfl)
end
theorem _root_.WindowPrice.System.of_saturated [Profiles]
    (sat :
      ∀ L : FinPlace.ScaledModel C₁.v₀ 0, L.testPrice.SameTaps C₁.C → L.series.Saturated) :
    Function.API C₁.C.cost
    where
  slice_reserve P s top B h H
    m := by
    have key t {s : ∀ j, _} :
      t.pull (Nat.Packet.slicesIso P).local = ∑ j, (s j).pull (Nat.Packet.slicesProj P j) →
        C₁.C.cost t = ∑ j, C₁.C.cost (s j)
    refine fun e => (C₁.C_transfer.eq (.cost _) <| .sum Finset.univ fun i _ => .cost _) fun L => ?_
    rw [Ultrafilter.Asymptotic.const_inj.symm, L.const_testPrice, ←
      Filter.Eventually.cost_comap (.of_forall fun _ => P.slicesIso)]
    have := congrArg (Cone.Env.Test.read L) e
    simp [Cone.Env.Test.read_pull] at this
    erw [this]
    simp [L.const_testPrice, Ultrafilter.Series.Read.cost_pi]
    apply key
    simp [Nat.Packet.markers, Fintype.sum_prod_type_right, Nat.Packet.marker, map_multiset_sum,
      Nat.Packet.slicesTaps, Finset.sum_add_distrib, P.slicesTaps B H]
    rfl
  reserve := C₁.widthReserve
  eventual D hD ε
    hε := by
    filter_upwards [hD.exists_setup (K₁ := ι) hε,
      OAI.NumberTheory.Beal.Rate.small (by norm_num : (0 : ℝ) < 1 / 10)] with g this hs
    let ⟨a, ha⟩ :=
      Angle.exists_angle (g.r_pos <| -1000000000) <|
        Trans.trans (g.r_strictMono.monotone (by decide)) hs
    obtain ⟨P, rfl, hP⟩ := this a
    exact .intro _ <| C₁.widthGood sat P hP ha
