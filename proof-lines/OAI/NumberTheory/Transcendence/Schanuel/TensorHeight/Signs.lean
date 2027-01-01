-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M86
set_option maxHeartbeats 800000
noncomputable section
open Classical
section
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Nat.wild : ℕ → ℝ := fun p => if p = 2 then 1 else 0
variable (p₁) (short₁ : Bool)
def _root_.Nat.vf :=
  if short₁ then p₁.wild else Nat.wild p₁ / 2
def _root_.Nat.shapeDepth m :=
  m - 2 * Nat.vf p₁ short₁
def _root_.Bool.ε {R} [One R] [Neg R] : Bool → R := fun short => if short then 1 else -1
def _root_.Real.shapeScore σ c d :=
  2 * ((Real.exp (-σ / 2) * q.sqrt * Real.sqrt (d * (2 * c - d))) - c)
inductive _root_.Nat.Primes.shapeLocal (p : Nat.Primes) (x : p.val.PadicAlgCl) gain : Prop
  |
  inactive {m D} (h : m.JExact x (m - D)) (hg : gain = -p.val.wild) (hd : gain ≤ |m| / 2 - D)
    (he : p.val.VExact (x ^ 2 - 1) (2 * Min.min 0 m))
  |
  active short {m} c d (h : m.JExact (x - short.ε) (m - 1)) (hm : p.val.wild < m - p.val.wild)
    (hc : c ≤ p.val.shapeDepth short m) (hd : d ≤ p.val.shapeDepth short m - 1) (hd0 : 0 ≤ d)
    (hdc : d ≤ c) (hg : gain ≤ 2 * p.val.vf short + Real.shapeScore short.weightLog c d)
theorem _root_.LE.le.shapeScore_scale σ c d {t} (ht : 0 ≤ t) : Real.shapeScore σ (t * c) (t * d)
    = t * Real.shapeScore σ c d := by
  unfold Real.shapeScore
  grind [show t * d * (2 * t * c - t * d) = t ^ 2 * (d * (2 * c - d)) by ring, Real.sqrt_mul,
    ht.sqrt_sq]
structure _root_.LT.lt.Credible (F : Spectral.Flag) (σ : ℝ) g where
  gain : g ≤ F.psi Real.cyclicFreq - F.w * σ
  nonneg : 0 < F.w → 0 ≤ σ
  bound_w : F.w ≤ q.sqrt * Real.exp (-σ / 2) * F.c
  bound_g : (q - 1) * g ≤ 2 * (1 - 1 / q.sqrt) * F.w
def _root_.Spectral.Flag.shapePenalty (F : Spectral.Flag) :=
  Real.log (F.α 0 ^ 2 + F.α 1 ^ 2) / 2
variable {p}
def _root_.PadicAlgCl.shapeCorr [Fact p.Prime] (w z : PadicAlgCl p) :=
  Real.log (Max.max 1 ‖z‖) - Real.log (Max.max ‖Fin.shapeRow w z 0‖ ‖Fin.shapeRow w z 1‖)
def _root_.LT.lt.Witness [Fact p.Prime] (w : PadicAlgCl p) z g :=
  w.shapeCorr z ≤ p.wild * Real.log p ∧
    ∃ F,
      F.FitsLocal (Fin.shapeRow w z) ∧
        LT.lt.Credible F F.shapePenalty (g * Real.log p - 2 * w.shapeCorr z) ∧
          (0 < F.w → F.cross (Fin.shapeRow w z) ≠ 0) ∧
            (p ≠ 2 → ‖z ^ 2 - 1‖ = 1 → ‖z ^ 2 + 1‖ = 1 → g = 0 ∧ F.Null)
def _root_.Cyclic.LocalBridge :=
  ∀ p w z t d,
    Cyclic.Shape.Root w →
      z ^ 2 = t → t ≠ 1 → t ≠ -1 → Nat.Primes.shapeLocal p t d → LT.lt.Witness w z d
theorem _root_.Cyclic.psi_freq (F : Spectral.Flag) :
    F.psi Real.cyclicFreq =
      ∫ t in -Real.log q..0,
        Min.min F.w
          (Min.min ((2 * F.c * Real.exp (-t)) - F.w) (F.d * (Real.exp <| -t))) := by
  rw [Spectral.Flag.psi,
    MeasureTheory.setIntegral_map (s := ↑Real.cyclicFreq) measurableSet_Ico
      (by fun_prop) Real.continuous_exp.aemeasurable,
    (by
      ext
      simp [Real.cyclicFreq, Band.mem_iff]
      intro
      rw [← Real.exp_le_exp (x := -q.log), Real.exp_neg, Real.exp_log (zero_lt_one.trans hq)] :
      Real.exp ⁻¹' Real.cyclicFreq = Set.Ico.infer1 0),
    MeasureTheory.integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le <| by linarith [hq.log_pos]]
  simp [div_eq_mul_inv, Real.exp_neg]
def _root_.Real.chosenW σ c d :=
  Real.exp (-σ / 2) * Real.sqrt q * Real.sqrt (d * (2 * c - d))
end
  -- Revised for ShortFLT9, adapted from OpenAI.
  /-
  Adapted from OpenAI's Cyclic/Rational.lean and Cyclic/FiberNumbers.lean
  at d8a83e95f278. Apache-2.0. ShortFLT9 modifies the proof to retain only the square construction
  and exploit the stronger order hypotheses available in Fermat's equation.
  -/
def _root_.Nat.Primes.fiber_ν : Nat.Primes → FnR ℕ := fun p U => U.factorization p.val
section
open BigOperators
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
def _root_.Place.fin_injective : Function.Injective <| Place.fin (K := K) := fun _ _ =>
  Place.fin.inj
@[to_additive]
lemma _root_.Place.finprod_split {M} [CommMonoid M] {f : Place K → M} (hf :
    f.HasFiniteMulSupport) : ∏ᶠ v, f v = (∏ w, f (Place.inf w)) * ∏ᶠ w, f (Place.fin w) := by
  rw [finprod_mem_univ.infer1.symm, ←
  (Set.eq_univ_of_forall <| by
    rintro (_ | _)
    tauto
    tauto : Set.range.infer1 ∪ Set.range Place.fin = Set.univ),
  finprod_mem_union' (by grind) hf.inter_of_right.infer1 hf.inter_of_right.infer1,
  finprod_mem_range fun _ _ => Place.inf.inj, finprod_mem_range Place.fin_injective,
  finprod_eq_prod_of_fintype]
lemma _root_.Place.product_formula x : ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  simp_all
  have :=
    congrArg Real.log
      (by
        rw [Place.finprod_split <|
            (Filter.eventually_cofinite.mp hx.eventually_one).subset fun v hv _ => by simp_all]
        simp_rw [Place.abv.eq_2, Place.deg.eq_2, FinPlace.abv_pow_deg]
        exact
          finprod_comp_equiv NumberField.FinitePlace.equivHeightOneSpectrum.symm (f := (· x)) ▸
            NumberField.prod_abs_eq_one hx :
        ∏ᶠ v : Place K, v.abv x ^ v.deg = 1)
  rw [Real.log_finprod (by simp_all)] at this
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) * (Module.finrank ℚ K : ℝ)⁻¹ := by
      rw [finsum_mul]
      grind [Place.weight, Real.log_pow]
    _ = 0 := by simp_all
lemma _root_.Arith.finsum_fiber {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    (p : α → β) {f : α → M} :
    f.HasFiniteSupport → (∑ᶠ b, ∑ᶠ a, if p a = b then f a else 0) = ∑ᶠ a, f a := @fun hf => by
  rw [finsum_eq_sum.infer1 hf, ← finsum_sum_filter p]
  exact finsum_congr fun _ => by
    rw [Finset.sum_filter]
    apply finsum_eq_sum_of_support_subset
    simp_all [hf.mem_toFinset.mpr]
def _root_.Option.embPlace : (b : Option Nat.Primes) → (K →+* b.closureAt) → Place K
  | Option.none, σ => .inf <| .mk σ
  | Option.some _, σ => σ.ofEmb.place
lemma _root_.Option.expect_place b (f : Place K → ℝ) :
    𝔼 σ, f (b.embPlace σ) = ∑ᶠ v, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter <| Option.embPlace b, finsum_mul]
  exact finsum_congr fun v => by
    split
    subst b
    have : Finset.card {σ | v.base.embPlace σ = v} = v.deg
    cases v <;> rename_i w
    simpa [Place.base, Place.deg, Option.embPlace] using! w.card_filter_mk_eq
    simpa [Place.base, Option.embPlace, Nat.PPlace.place, Subtype.ext_iff, Fintype.card_subtype]
      using! Nat.PPlace.card_fiber ⟨w, rfl⟩ w.resPrime.val.PadicAlgCl
    rw [rfl.sum_congr (g := f v), Finset.sum_const, this, Place.weight]
    ring
    grind
    rename_i this
    rw [Finset.sum_eq_zero, MulZeroClass.zero_mul]
    intro σ hσ
    exact
      (this
          (Trans.trans (congrArg Place.base (Finset.mem_filter.mp hσ |>.2).symm)
            (by
              cases b
              rfl
              exact congrArg Option.some (Subtype.ext σ.ofEmb.property)))).elim
lemma _root_.RingHom.weighted_comap i {f : Place K → ℝ} (hf : f.HasFiniteSupport) : ∑ᶠ w :
    Place L, w.weight * f (w.comap i) = ∑ᶠ v, v.weight * f v := by
  rw [←
    Arith.finsum_fiber (f := fun w => w.weight * _) Place.base
      (Function.HasFiniteSupport.mul_right Place.weight
        (hf.preimage' fun v _ => i.finite_comap v)),
    ← Arith.finsum_fiber (f := fun v => v.weight * _) Place.base <| hf.mul_right Place.weight]
  refine finsum_congr fun b => ?_
  simp [Option.expect_place.infer2.symm, ← i.expect_comp]
  have aux σ : b.embPlace (σ.comp i) = (b.embPlace σ).comap i
  cases b
  rfl
  exact congrArg.infer1 (FinPlace.abv_injective (AbsoluteValue.ext (by simp_all)))
  simp_all
lemma _root_.RingHom.sum_weight_comap [DecidableEq (Place K)] i (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have :=
    i.weighted_comap
      ((Set.finite_singleton v).subset (by simp) :
        Function.HasFiniteSupport fun u => if u = v then (1 : ℝ) else 0)
  rw [finsum_eq_single.infer1 v (by simp_all)] at this
  simp_all
variable (K) in
lemma _root_.Option.sum_weight_base b :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa using (Option.expect_place b fun _ : Place K => 1).symm
lemma _root_.Place.base_surjective : Function.Surjective <| Place.base (K := K) := fun b => by
  by_contra! h
  simpa [h] using b.sum_weight_base K
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {S X Y : Type} [Fintype X] [Fintype Y] {L : Layout S X} {M : Layout S Y}
  {a b}
theorem _root_.Layout.Pure.mask_pow [Field a] [Fintype S] (hm : L.Pure b) n :
    ∃ (B : Type) (_ : Fintype B),
      Fintype.card B ≤ (n + 1) ^ Fintype.card X ∧
        ∃ c : B → a,
          ∃ mask : B → FnZ _,
            (∀ z, n.tpow b z = ∑ i, c i * mask i z) ∧
              (∀ i, (L.pow n).Pure (mask i)) ∧ ∀ i z, mask i z = 0 ∨ mask i z = 1 := by
  let ⟨r, f, hf, h⟩ := hm.factor Finset.univ (by simp)
  let g (z : n.Fin → X) s := ∏ j, f s (z j)
  have hpow z : n.tpow b z = r ^ n * ∏ s, g z s
  simpa [h, Finset.prod_mul_distrib] using .inl Finset.prod_comm ..
  let d (t : X → Fin (n + 1)) s := ∏ x, f s x ^ (t x).val
  let hit z : Set.range d :=
    ⟨g z, z.wordType, funext fun s => by
      simpa [d, Function.wordType] using
      Fintype.prod_fiberwise' z (f s)⟩
  let mask i z : ℤ := if i = hit z then 1 else 0
  refine
    ⟨Set.range d, inferInstance, ?_, fun i => r ^ n * ∏ s, i.val s, mask, fun z => ?_, fun i =>
      ?_, by grind⟩
  simpa using Fintype.card_range_le d
  simpa [mask] using hpow z
  let gate s z : ℤ := if i.val s = g z s then 1 else 0
  refine .intro Finset.univ <| .intro 1 ⟨gate, ?_, fun z => ?_⟩
  intro s x y e
  have : g .. = g .. := rfl.prod_congr fun j _ => hf s _ _ <| e j
  grind
  simpa [gate, Fintype.prod_boole] using rfl.if_congr (Subtype.ext_iff.trans funext_iff) rfl
end
section
  -- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Local.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Span.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Powers.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
section
class _root_.TensorHeight.Places (K : Type) [Field K] [NumberField K] where
  selected : Finset <| FinPlace K
abbrev _root_.TensorHeight.LocalIndex K [Field K] [NumberField K]
    [p : TensorHeight.Places K] :=
  p.selected ⊕ NumberField.InfinitePlace K
variable {K} [Field K] [NumberField K] [p : TensorHeight.Places K]
  (u : TensorHeight.LocalIndex K → ℝ) {X Y : Type} [Fintype X] [Fintype Y]
  (t₁ : TensorHeight.LocalIndex K)
def _root_.TensorHeight.LocalIndex.tensorHeightPlace : TensorHeight.LocalIndex K → Place K :=
  Sum.elim (·.val.place) Place.inf
def _root_.Function.tensorHeightTax :=
  (∑ t, t.tensorHeightPlace.weight * u t) /
    ∑ t : TensorHeight.LocalIndex K, t.tensorHeightPlace.weight
theorem _root_.Real.tax_const x : (Function.tensorHeightTax (K := K) fun _ => x) = x := by
  rw [Function.tensorHeightTax, Finset.sum_mul.infer3.symm, mul_comm,
    mul_div_cancel_right₀.infer1
      (Finset.univ_nonempty.sum_pos fun t _ => t.tensorHeightPlace.weight_pos).ne']
theorem _root_.TensorHeight.tax_add (v : _ → ℝ) :
    Function.tensorHeightTax (fun t => u t + v t) = u.tensorHeightTax + v.tensorHeightTax :=
  by simp [Function.tensorHeightTax, mul_add, Finset.sum_add_distrib, add_div]
theorem _root_.Function.tax_neg_iff :
    u.tensorHeightTax < 0 ↔ ∑ t, t.tensorHeightPlace.weight * u t < 0 := by
  rw [Function.tensorHeightTax,
    div_lt_iff₀ (Finset.univ_nonempty.sum_pos fun t _ => t.tensorHeightPlace.weight_pos),
    MulZeroClass.zero_mul]
theorem _root_.TensorHeight.exit_zero x :
    IsIntegral ℤ x →
      Function.tensorHeightTax u < 0 → (∀ t, t.tensorHeightPlace.abv x ≤ 2 ^ u t) → x = 0 :=
          fun hi hu h => by_contra fun hx => by
        let g (v : Place K) := v.weight * Real.log (v.abv x)
        have hg : g.HasFiniteSupport := Place.hasFiniteSupport_log.infer1.mul_right Place.weight
        have := mul_neg_of_neg_of_pos (u.tax_neg_iff.mp hu) (Real.log_pos (by simpa : (1 : ℝ)
            < 2))
        rw [Finset.sum_mul] at this
        refine
          this.not_ge <|
            (by   have := Place.product_formula x
                  rw [Place.finsum_split hg, add_comm] at this
                  rw [this.symm, Fintype.sum_sum_type]
                  apply add_le_add_left
                  erw [Finset.sum_attach p.selected fun v => g v.place,
                      finsum_mem_coe_finset.infer2.symm,
                    finsum_mem_def]
                  exact
                    finsum_le_finsum (hg.fun_comp_of_injective Place.fin_injective)
                        (p.selected.finite_toSet.subset Set.support_indicator_subset) <|
                      Set.le_indicator (fun _ _ => le_rfl) fun v _ =>
                        mul_nonpos_of_nonneg_of_nonpos Place.weight_pos.infer1.le
                          (Real.log_nonpos v.abv.nonneg.infer1 (v.abv_le_one ⟨x, hi⟩)) :
                  0 ≤ ∑ t, g (TensorHeight.LocalIndex.tensorHeightPlace t)).trans <|
              Finset.sum_le_sum fun t _ => ?_
        have := Real.log_le_log (t.tensorHeightPlace.abv.pos hx) (h t)
        rw [Real.log_rpow (by norm_num)] at this
        simpa [mul_assoc] using this.mul_le_mul_of_nonneg_left t.tensorHeightPlace.weight_pos.le
theorem _root_.TensorHeight.two_add (a : ℝ) b : (2 : ℝ) ^ (a + b) = 2 ^ a * 2 ^ b :=
  Real.rpow_add (by linarith) ..
theorem _root_.LE.le.two_mono {a b : ℝ} : a ≤ b → (2 : ℝ) ^ a ≤ 2 ^ b :=
  by simp
def _root_.FinPlace.finite_sum (v : FinPlace K) {I : Type} [Fintype I] {f : I → K} {r : ℝ} :
    (∀ i, v.abv (f i) ≤ 2 ^ r) → v.abv (∑ i, f i) ≤ 2 ^ r :=
  fun h => by
    rcases isEmpty_or_nonempty I
    simp
    positivity
    let ⟨i, _, hi⟩ := v.isNonarchimedean.finset_image_add_of_nonempty f Finset.univ_nonempty
    exact hi.trans <| h i
def _root_.TensorHeight.LocalIndex.LocalBound (v : X → K) (a : ℝ) :=
  match t₁ with
  | .inl w => ∀ x, w.val.abv (v x) ≤ 2 ^ a
  | .inr σ => σ.archEu v ≤ 2 ^ a
section
variable {t} {a b : ℝ} {v : X → K}
theorem _root_.TensorHeight.LocalIndex.LocalBound.arch_iff σ :
    TensorHeight.LocalIndex.LocalBound (.inr σ) v a ↔ ∑ x, ‖σ.embedding (v x)‖ ≤ 2 ^ a := by
  simp [TensorHeight.LocalIndex.LocalBound, NumberField.InfinitePlace.archEu,
    NumberField.InfinitePlace.norm_embedding_eq, finsum_eq_sum_of_fintype]
section
variable (h : TensorHeight.LocalIndex.LocalBound t v a)
def _root_.TensorHeight.LocalIndex.LocalBound.neg : t.LocalBound (-v) a := by
  cases t with
  | inl
  | inr => simpa [TensorHeight.LocalIndex.LocalBound]
def _root_.TensorHeight.LocalIndex.LocalBound.mono (e : a ≤ b) : t.LocalBound v b := by
  cases t
  exact fun x => Trans.trans (h x) e.two_mono
  exact h.le_trans e.two_mono
end
theorem _root_.TensorHeight.LocalIndex.LocalBound.sum {u : Y → X → K}
    (h : ∀ y, t.LocalBound (u y) a) :
    TensorHeight.LocalIndex.LocalBound t (∑ y, u y) <| a + bits Y := by
  cases t
  intro
  rw [Finset.sum_apply]
  exact
    FinPlace.finite_sum _ fun y =>
      Trans.trans h.infer2 (LE.le.two_mono (le_add_of_nonneg_right Tensor.bits_nonneg.infer1))
  rename_i v
  refine le_trans ?_ <| (Finset.sum_le_sum (s := Finset.univ) fun y _ => h y).trans ?_
  simp [NumberField.InfinitePlace.archEu, finsum_eq_sum_of_fintype,
    ← NumberField.InfinitePlace.norm_embedding_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun x _ => norm_sum_le.infer2
  rw [Finset.sum_const, nsmul_eq_mul, TensorHeight.two_add, mul_comm]
  exact mul_le_mul_of_nonneg_left Tensor.card_le_rpow_bits.infer1 <| by positivity
theorem _root_.TensorHeight.LocalIndex.LocalBound.pi [DecidableEq Y] {u : Y → X → K}
    {b : FnR Y} : (∀ y, t.LocalBound (u y) <| b y) → TensorHeight.LocalIndex.LocalBound t (tpi u)
        (∑ y, b y) :=
  by
  intro h
  cases t
  intro
  rw [Tensor.tpi_apply, map_prod, Real.rpow_sum_of_pos (by norm_num)]
  exact Finset.prod_le_prod₀ (by simp) (by solve_by_elim)
  rw [TensorHeight.LocalIndex.LocalBound, Function.Price.archEu_tpi,
    Real.rpow_sum_of_pos <| by simp_all]
  exact (Finset.prod_le_prod₀ fun _ _ => Function.Price.archEu_nonneg ..) <| by solve_by_elim
end
def _root_.Function.IntegralEntries (v : X → K) :=
  ∀ x, IsIntegral ℤ <| v x
def _root_.Function.IntegralEntries.fits {v : X → K} (h : v.IntegralEntries) :
    ∃ a, ∀ t, TensorHeight.LocalIndex.LocalBound t v a := by
  let ⟨c, hc⟩ := (Set.finite_range fun xc => NumberField.InfinitePlace.archEu xc v) |>.bddAbove
  let ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 2)
  use n
  rintro (w | σ)
  exact fun x =>
    Trans.trans (w.val.abv_le_one <| .mk _ h.infer1)
      (Real.one_le_rpow (by norm_num) Nat.cast_nonneg.infer1)
  simpa [TensorHeight.LocalIndex.LocalBound] using (hc Set.mem_range_self.infer1).trans hn.le
def _root_.TensorHeight.LocalIndex.LocalBound.unit [Unique X] :
    t₁.LocalBound (fun _ : X => 1) 0 := by
  cases t₁
  simp [TensorHeight.LocalIndex.LocalBound]
  rw [TensorHeight.LocalIndex.LocalBound, show (fun _ => (1 : K)) = 1 from rfl,
    Function.Price.archEu_unit, Real.rpow_zero]
end
section
variable {K S X Y} [Field K] [NumberField K] [TensorHeight.Places K] [Fintype X]
  [Fintype Y]
abbrev _root_.TensorHeight.WeightTest K S [Field K] :=
  TensorPrice.Obj K S → FnP ℤ
variable (L₁) (v₁ : X → K) (a₁ b₁ : ℝ) (W₁ : TensorHeight.WeightTest K S)
  {L : Layout S X} {A v} {z : Y → K} {a b a' b' : ℝ}
  {W W' W'' : TensorHeight.WeightTest K S}
def _root_.TensorHeight.WeightTest.LocalExpansion :=
  v₁.IntegralEntries ∧
    ∃ u,
      Function.tensorHeightTax u ≤ a₁ ∧
        ∀ t,
          ∃ (I : Type) (_ : Fintype I),
            Fintype.card I ≤ (2 : ℝ) ^ b₁ ∧
              ∃ (w : I → X → K) (j : FnZ I),
                (∀ x, v₁ x = ∑ i, w i x) ∧
                  ∀ i,
                    TensorHeight.LocalIndex.LocalBound t (w i) (u t + j i) ∧
                      ((L₁.rawOf (w i)).obj ≠ 0 → W₁ (Layout.rawOf L₁ (w i)).obj (j i))
def _root_.Layout.SpanBound :=
  ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ (2 : ℝ) ^ b₁ ∧
      ∃ (c : I → K) (y : I → X → K),
        (∀ x, v₁ x = ∑ i, c i * y i x) ∧ ∀ i, W₁.LocalExpansion L₁ (y i) (a₁ + bits X) b₁
def _root_.TensorPrice.Obj.HasSpanBound (r : TensorPrice.Obj K S) a b W :=
  ∀ ⦃X⦄ [Fintype X] L (v : X → K),
    (L.rawOf v).obj = r → Layout.SpanBound L v a b W
theorem _root_.TensorHeight.WeightTest.LocalExpansion.mono :
    W.LocalExpansion L v a b →
      a ≤ a' → b ≤ b' → (∀ r j, W r j → W' r j) → W'.LocalExpansion L v a' b' := by
  rintro ⟨hv, u, hu, h⟩ ea eb ew
  refine ⟨hv, u, hu.trans ea, fun t => ?_⟩
  let ⟨I, tI, ⟨hi, w, ⟨j, e, g⟩⟩⟩ := h t
  use I, tI, hi.trans eb.two_mono, w, j, e, fun i => ⟨g i, fun h => ew.infer2 <| (g i).2 h⟩
theorem _root_.TensorHeight.WeightTest.LocalExpansion.trivial (hv : v.IntegralEntries) (h :
    (∀ t, TensorHeight.LocalIndex.LocalBound t v a)) (hw : W (L.rawOf v).obj 0) :
    W.LocalExpansion L v a 0 := .intro hv <| .intro _
    <| .intro a.tax_const.le fun t =>
      .intro Unit <| .intro inferInstance ⟨by simp, _, ⟨_, by simp, fun _ => ⟨by grind, fun _ =>
          hw⟩⟩⟩
theorem _root_.TensorHeight.WeightTest.LocalExpansion.prod :
    W.LocalExpansion L v a b →
      W'.LocalExpansion A z a' b' →
        (∀ r j s i, W r j → W' s i → r * s ≠ 0 → W'' (r * s) (j + i)) →
          W''.LocalExpansion (L.prod A) (v.tensorTmul z) (a + a') (b + b') := by
  rintro ⟨hv, u, hu, h⟩ ⟨hz, u', hu', h'⟩ hw
  refine
    ⟨fun _ => (hv.infer1).mul hz.infer1, _, TensorHeight.tax_add.infer2 |>.le.trans
        (hu.add_le_add hu'),
      fun t => ?_⟩
  let ⟨I, tI, ⟨hi, w, ⟨i, e, g⟩⟩⟩ := h t
  let ⟨J, tJ, ⟨hj, w', ⟨j, e', g'⟩⟩⟩ := h' t
  refine
    ⟨I × J, inferInstance, ?_, fun p => Function.tensorTmul (w p.1) (w' p.2), fun p =>
      i p.1 + j p.2, ?_, fun p => ?_⟩
  simp [TensorHeight.two_add]
  gcongr
  simp [*, Fintype.sum_prod_type, Finset.sum_mul_sum]
  let ⟨h, hW⟩ := g p.1
  let ⟨h', hW'⟩ := g' p.2
  constructor
  simp
  rw [add_add_add_comm]
  cases t
  intro
  simp
  rw [TensorHeight.two_add]
  apply mul_le_mul h.infer1 h'.infer1 (by simp) (Real.rpow_nonneg zero_le_two _)
  rw [TensorHeight.LocalIndex.LocalBound, Function.Price.archEu_tmul, TensorHeight.two_add]
  apply h.mul_le_mul h' Function.Price.archEu_nonneg.infer2 (by positivity)
  intro hn
  change (Layout.rawOf ..).obj * (Layout.rawOf ..).obj ≠ 0 at hn
  exact hw.infer2 _ _ (hW hn.left_ne_zero_of_mul) (hW' hn.right_ne_zero_of_mul) hn
theorem _root_.TensorHeight.WeightTest.LocalExpansion.comap (h : W.LocalExpansion L v a b)
    (e : Y ≃ X) (he : A.Local L e) : W.LocalExpansion A (v ∘ e) a b := by
  let ⟨hv, u, hu, h⟩ := h
  use fun y => hv.infer1, u, hu
  refine fun t => (h t).elim fun I ⟨tI, ⟨hi, w, ⟨i, f, g⟩⟩⟩ => ?_
  use I, tI, hi, (w · ∘ e), i, fun y => f.infer1, fun k => .intro ?_ ?_
  have := g k |>.1
  cases t
  exact fun y => this (e y)
  rw [TensorHeight.LocalIndex.LocalBound.arch_iff] at this ⊢
  simpa [← e.sum_comp]
  simpa [(TensorPrice.Raw.obj_eq.mpr <| .inl ⟨e, he, _⟩ :
        Layout.rawOf.infer2.obj = Layout.rawOf.infer2.obj)] using
    g.infer1.2
theorem _root_.Layout.SpanBound.zero : L.SpanBound 0 a b W :=
  .intro Empty <| .intro inferInstance
    ⟨by
        positivity, Empty.elim, by simp⟩
theorem _root_.Layout.SpanBound.liquid :
    L.SpanBound v a b W → TensorPrice.Obj.HasSpanBound (L.rawOf v).obj a b W := by
  intro h Y _ M z eq
  rcases TensorPrice.Raw.obj_eq.mp eq with ⟨e, he, hz⟩ | hz
  exact
    (show z = _ from funext hz) ▸
      by
      let ⟨I, tI, ⟨hi, c, ⟨y, f, g⟩⟩⟩ := h
      use I, tI, hi, c, (y · ∘ e), fun _ => f.infer1
      exact fun i => Equiv.bits_congr e ▸ g.infer1.comap e he
  exact (show z = 0 from hz) ▸ Layout.SpanBound.zero
theorem _root_.TensorPrice.Obj.HasSpanBound.mono :
    A.HasSpanBound a b W →
      a ≤ a' → b ≤ b' → (∀ r j, W r j → W' r j) → TensorPrice.Obj.HasSpanBound A a' b' W' :=
  fun h ea eb ew _ _ L v e =>
  by
  let ⟨I, tI, ⟨hi, c, ⟨y, e, g⟩⟩⟩ := h L v e
  use I, tI, hi.trans eb.two_mono, c, y, e, fun i => g.infer1.mono (by simp_all) eb ew
theorem _root_.TensorPrice.Obj.HasSpanBound.zero : TensorPrice.Obj.HasSpanBound 0 a b W :=
  fun X _ L v e =>
  (show v = 0 from TensorPrice.Raw.obj_zero.mp e) ▸ Layout.SpanBound.zero
theorem _root_.TensorHeight.WeightTest.LocalExpansion.exit :
    W.LocalExpansion L v a b →
      0 ≤ b →
        0 ≤ a' →
          a + (b + a') < 0 →
            (∀ r j, W r j → r ≠ 0 → 0 ≤ j → r ∈ A) →
              Set.Tests A a' (bits (TensorHeight.LocalIndex K) + b) L v := by
  rintro ⟨hv, u, hu, h⟩ _ _ _ _
  choose I tI hi w j e g using h
  let R t :=
    (Finset.univ.filter fun i => 0 ≤ j t i ∧ (L.rawOf (w t i)).obj ≠ 0).image (w t)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  rw [TensorHeight.two_add]
  refine
    le_trans (b := ∑ i, ((R i).card : ℝ)) ?_ <|
      (Finset.sum_le_sum fun t _ => le_trans ?_ <| hi t).trans ?_
  exact_mod_cast Finset.card_biUnion_le
  exact_mod_cast Finset.card_image_le.trans <| Finset.card_le_univ.infer1
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr
  exact Tensor.card_le_rpow_bits.infer1
  grind
  intro f hf hz
  have := (hf · inferInstance |>.1)
  have hterm t i : ∑ x, f x * w t i x = 0 ∨ t.LocalBound ..
  rcases lt_or_ge (j t i) 0 with h | h
  right
  exact (g ..).1.mono (add_le_of_nonpos_right (by exact_mod_cast h.le))
  left
  by_cases hne : (L.rawOf (w t i)).obj = 0
  simp [show w t i = 0 from TensorPrice.Raw.obj_zero.mp hne]
  exact hz _ (by grind)
  apply
    TensorHeight.exit_zero (u · + (b + a')) _ <| IsIntegral.sum _ fun x _ => (this x).mul (hv x)
  rw [TensorHeight.tax_add, Real.tax_const]
  linarith
  intro t
  rw [show ∑ x, f x * v x = ∑ i, ∑ x, f x * w t i x by
      simpa [e t, Finset.mul_sum] using Finset.sum_comm]
  refine
    t.tensorHeightPlace.abv.sum_le.infer2.trans <|
      (Finset.sum_le_card_nsmul.infer2 (2 ^ (u t + a')) fun i _ => ?_).trans ?_
  rcases hterm t i with h | h
  simp [h, Real.rpow_nonneg]
  cases t with
  | inl
    w' =>
    refine
      Trans.trans (w'.val.finite_sum fun x => ?_)
        (LE.le.two_mono (le_add_of_nonneg_right (by positivity)))
    simp
    exact
      Trans.trans (mul_le_of_le_one_left w'.val.abv.nonneg.infer1 (w'.val.abv_le_one ⟨_, this x⟩))
        (h x)
  | inr σ =>
    change σ _ ≤ _
    rw [σ.norm_embedding_eq.infer1.symm, map_sum, TensorHeight.two_add, mul_comm]
    refine
      Trans.trans norm_sum_le.infer2
        (le_trans ?_
          (mul_le_mul_of_nonneg_left (TensorHeight.LocalIndex.LocalBound.arch_iff _ h)
            (by positivity)))
    simp [Finset.mul_sum]
    gcongr
    exact (hf _ inferInstance).2 σ.embedding
  rw [nsmul_eq_mul, add_left_comm, TensorHeight.two_add b]
  exact mul_le_mul_of_nonneg_right (hi t) (by positivity)
end
variable {K S X : Type} [Field K] [NumberField K] [TensorHeight.Places K]
  [Fintype X] {σ} {L : Layout S X}
def _root_.Nat.tensorHeightCharge (d : ℕ) n :=
  d * bits (Fin (n + 1))
theorem _root_.Nat.tensorHeightCharge_nonneg d n : 0 ≤ Nat.tensorHeightCharge d n :=
  mul_nonneg Nat.cast_nonneg.infer1 Tensor.bits_nonneg.infer1
theorem _root_.TensorHeight.two_charge d n :
    (2 : ℝ) ^ Nat.tensorHeightCharge d n = ↑(n + 1) ^ d := by
  rw [Nat.tensorHeightCharge, mul_comm, Real.rpow_mul_natCast (by positivity), Tensor.rpow_bits,
    Fintype.card_fin]
def _root_.Function.tensorHeightAct (d : X × S → ℤ) (v : X → K) y :=
  ∑ x, v x * d (x, y)
universe u
structure _root_.TensorHeight.WeightedPrices K S [Field K] (I : Type u) where
  price : I → TensorPrice.Price K S
  slope : I → ℝ
  nonneg : ∀ i, 0 ≤ slope i
variable {I : Type u} (P : TensorHeight.WeightedPrices K S I)
def _root_.TensorHeight.WeightedPrices.within : FnR I → TensorHeight.WeightTest K S :=
  fun b x j => ∀ i, P.price i x + P.slope i * j ≤ b i
def _root_.TensorHeight.WeightedPrices.PowerBound x a (b : FnR I) :=
  x ≠ 0 →
    ∃ (X : Type) (_ : Fintype X) (L : Layout ..) (v : X → K),
      TensorPrice.Obj.Res (L.rawOf v).obj x ∧
        ∃ d,
          ∀ n,
            TensorHeight.WeightTest.LocalExpansion (L.pow n) (n.tpow v) (n * a)
              (Nat.tensorHeightCharge d n) (P.within (n * b ·))
variable {x y a a' b b' P}
lemma _root_.TensorHeight.WeightedPrices.PowerBound.mono :
    P.PowerBound x a b → a ≤ a' → (∀ i, b i ≤ b' i) → P.PowerBound x a' b' := fun h _ hb hx => by
      let ⟨X, tX, ⟨L, v, ⟨rel, d, g⟩⟩⟩ := h hx
      use X, tX, L, v, rel, d, fun n =>
        g.infer1.mono (by gcongr) le_rfl fun _ _ h i =>
          Trans.trans (h i) (mul_le_mul_of_nonneg_left hb.infer1 Nat.cast_nonneg.infer1)
lemma _root_.TensorHeight.WeightedPrices.PowerBound.res :
    P.PowerBound x a b → x.Res y → P.PowerBound y a b := fun h rel hy => by
      let ⟨X, tX, ⟨L, ⟨v, r, g⟩⟩⟩ := h <| rel.ne hy
      exact .intro X <| .intro tX ⟨L, v, ⟨r.trans rel, g⟩⟩
lemma _root_.TensorHeight.WeightedPrices.PowerBound.mul :
    P.PowerBound x a b →
      P.PowerBound y a' b' → P.PowerBound (x * y) (a + a') fun i => b i + b' i := by
  intro hx hy hn
  let ⟨X, tX, ⟨L, v, ⟨r, c, g⟩⟩⟩ := hx hn.left_ne_zero_of_mul
  let ⟨Y, tY, ⟨M, z, ⟨s, d, h⟩⟩⟩ := hy hn.right_ne_zero_of_mul
  refine ⟨X × Y, inferInstance, L.prod M, v.tensorTmul z, r.mul s, c + d, fun n => ?_⟩
  simp [Nat.tensorHeightCharge, add_mul, mul_add]
  let l := L.rawOf v
  let := M.rawOf z
  have ne : (l.prod.infer1.power n).obj ≠ 0
  simpa using pow_ne_zero n <| r.mul s |>.ne hn
  let ⟨e, he, eq⟩ :=
    ne.iso_of
      (by simp [mul_pow] : ((l.prod this).power n).obj = ((l.power n).prod (this.power n)).obj)
  rw [show n.tpow (v.tensorTmul z) = _ from funext eq]
  refine TensorHeight.WeightTest.LocalExpansion.prod (g n) (h n) ?_ |>.comap e he
  intro x j y k hx hy _ i
  simp
  linarith [hx i, hy i, P.price i |>.mul_le x y]
lemma _root_.Function.IntegralEntries.of_fits :
    σ.IntegralEntries →
      (∀ t, TensorHeight.LocalIndex.LocalBound t σ a) →
        P.PowerBound (L.rawOf σ).obj a fun xc => P.price xc (Layout.rawOf L σ).obj := by
  refine fun hv g _ => ⟨X, inferInstance, L, σ, .refl _, 0, fun n => ?_⟩
  simp [Nat.tensorHeightCharge]
  apply
    TensorHeight.WeightTest.LocalExpansion.trivial (v := n.tpow σ)
      (fun _ => IsIntegral.prod _ fun _ _ => hv.infer1) fun t => by
      simpa using TensorHeight.LocalIndex.LocalBound.pi (Y := n.Fin) fun _ => g t
  intro i
  simp
  change P.price i (Layout.rawOf .. |>.power n).obj ≤ _
  simp
lemma _root_.TensorHeight.WeightedPrices.PowerBound.one : P.PowerBound 1 0 fun _ => 0 := by
  apply
    (Function.IntegralEntries.of_fits (Function.const.infer1 isIntegral_one) fun _ =>
          TensorHeight.LocalIndex.LocalBound.unit.infer1).mono
      le_rfl
  simp
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K : Type} [Field K] [NumberField K] (F : Spectral.Flag) {R} [CommRing R] (a : R)
  (v : FinPlace K) (z)
theorem _root_.Spectral.Flag.det_cast : (F.α 0 : R) * F.β 1 - F.α 1 * F.β 0 = 1 := by

  simpa [Matrix.det_fin_two] using congrArg (fun z : ℤ => (z : R)) F.det
theorem _root_.Spectral.Flag.α_ne_zero [Nontrivial R] : (fun i => (F.α i : R)) ≠ 0 := fun h => by
  have := F.det_cast (R := R)
  simp_all [h.congrFun]
theorem _root_.Spectral.Flag.coords (z : _ → R) i :
    z i = F.pivot z * F.α i + F.cross z * F.β i := by
  rw [Spectral.Flag.pivot, Spectral.Flag.cross]
  rcases show i = 0 ∨ i = 1 by omega
  all_goals grind [F.det_cast (R := R)]
theorem _root_.Spectral.Flag.cross_smul : F.cross (a • z) = a * F.cross z := by
  simp [Spectral.Flag.cross]
  ring
theorem _root_.Spectral.Flag.Null.psi_eq_zero {F : Spectral.Flag} (h : F.Null) band :
    F.psi band = 0 := by simp [Spectral.Flag.psi, h.1, h.2.1, h.2.2]
theorem _root_.Function.finite_delta (z : _ → K) :
    Function.HasFiniteSupport fun xc => Function.spectralDelta xc z :=
  Filter.eventually_cofinite.mp <|
    by
    filter_upwards [Place.eventually_iff_fin.mp Place.eventually_log.infer1,
      Place.eventually_iff_fin.mp Place.eventually_log.infer1] with v h₀ h₁
    rw [Function.spectralDelta, neg_eq_zero, max_def]
    split
    assumption
    assumption
theorem _root_.Spectral.Flag.abv_int_mul_le x (i : ℤ) : v.abv (x * i) ≤ v.abv x := by
  simp
  exact
    mul_le_of_le_one_right v.abv.nonneg.infer1 <|
      v.isNonarchimedean.apply_intCast_le_one map_zero_le.infer2 map_one.infer1 v.abv.map_neg
theorem _root_.Spectral.Flag.abv_pivot_le :
    v.abv (F.pivot z) ≤ Max.max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [Spectral.Flag.pivot, sub_eq_add_neg]
  apply v.isNonarchimedean.infer2 |>.trans
  simpa [v.abv.map_neg] using max_le_max Spectral.Flag.abv_int_mul_le.infer3
      Spectral.Flag.abv_int_mul_le.infer3
theorem _root_.Spectral.Flag.abv_cross_le :
    v.abv (F.cross z) ≤ Max.max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [Spectral.Flag.cross, sub_eq_add_neg, max_comm]
  apply v.isNonarchimedean.infer2 |>.trans
  simpa [v.abv.map_neg, mul_comm.infer1
      (z 0), mul_comm] using max_le_max Spectral.Flag.abv_int_mul_le.infer3
      Spectral.Flag.abv_int_mul_le.infer3
variable (s : Spectral.Input K) {F v z}
theorem _root_.Spectral.Flag.Fits.abv_cross (h : F.Fits v z) :
    v.abv (F.cross z) ≤ Real.exp (-F.c) * v.abv (F.pivot z) := by
  apply (div_le_iff₀ (v.abv.pos h.1)).mp
  have : 1 < (v.resPrime.val : ℝ) := mod_cast v.resPrime.prop.one_lt
  simpa [Spectral.Flag.slope, Nat.VBound, Real.rpow_def_of_pos (zero_lt_one.trans this),
    this.log_pos.ne'.mul_div_cancel₀] using h.2.val
theorem _root_.Spectral.Flag.Fits.delta_eq :
    F.Fits v z → z.spectralDelta v = -Real.log (v.abv (F.pivot z)) := by
  have
  have h i : _
  exact
    Trans.trans (F.coords z i ▸ v.isNonarchimedean ..)
      (max_le_max Spectral.Flag.abv_int_mul_le.infer3 (Spectral.Flag.abv_int_mul_le ..))
  exact le_antisymm ((max_le (h 0)) (h 1)) (max_le (F.abv_pivot_le ..) (F.abv_cross_le ..))
  exact fun h => by
    grind [Function.spectralDelta,
    h.abv_cross.trans
        (mul_le_of_le_one_left v.abv.nonneg.infer1
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr F.c_nonneg)))]
theorem _root_.Spectral.Input.finite_δ : s.δ.HasFiniteSupport :=
  Function.finite_delta.infer1
theorem _root_.Spectral.Input.finite_w : Function.HasFiniteSupport (s.flag · |>.w) :=
  s.finite.subset fun _ hv hn => hv hn.1
theorem _root_.Spectral.Input.finite_psi :
    Function.HasFiniteSupport fun v => s.flag v |>.psi Real.cyclicFreq :=
  s.finite.subset fun _ hv hn => hv hn.psi_eq_zero.infer1
end
section
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K L} [Field K] [Field L] {w₂ : K} {y}
lemma _root_.RingHom.map_row (σ : K →+* L) w z i :
    σ (i.shapeRow w z) = Fin.shapeRow (σ w) (σ z) i := by
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> simp [Fin.shapeRow]
lemma _root_.Cyclic.Shape.Root.map (h : Cyclic.Shape.Root w₂) (σ : K →+* L) :
    Cyclic.Shape.Root <| σ w₂ := by simpa [Cyclic.Shape.Root] using congrArg σ h
lemma _root_.Cyclic.Shape.Root.cases :
    Cyclic.Shape.Root w₂ → Cyclic.Shape.Root y → y = w₂ ∨ y = -w₂ := by grind [Cyclic.Shape.Root]
section
open ComplexConjugate
variable {w : ℂ} (h : Cyclic.Shape.Root w)
include h
lemma _root_.Cyclic.Shape.Root.conj_ne : conj w ≠ w := fun he => by
  obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.mp he
  unfold Cyclic.Shape.Root at h
  have : x ^ 2 = -1 := mod_cast h
  nlinarith
def _root_.Cyclic.Shape.Root.conj :=
  (h.cases h.map.infer1).resolve_left h.conj_ne
end
def _root_.Function.shapeQ (y : Fin 2 → ℂ) :=
  ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2
lemma _root_.Ne.Q_pos (hy : y ≠ 0) : 0 < Function.shapeQ y := by
  let ⟨i, hi⟩ := Function.ne_iff.mp hy
  unfold Function.shapeQ
  fin_cases i <;> norm_num at hi <;> positivity
lemma _root_.Cyclic.Shape.Q_row (hw : Cyclic.Shape.Root y) z :
    Function.shapeQ (Fin.shapeRow y z) = 2 * (1 + ‖z‖ ^ 2) := by
  simp [Function.shapeQ, Fin.shapeRow, ← mul_one_add, mul_pow,
    (by rw [norm_pow.infer2.symm, hw, norm_neg, NormOneClass.norm_one] : ‖y‖ ^ 2 = 1),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_add]
  ring
lemma _root_.Cyclic.Shape.penalty_eq F :
    Spectral.Flag.shapePenalty F = Real.log (Function.shapeQ (F.α ·)) / 2 := by
  simp [Spectral.Flag.shapePenalty, Function.shapeQ]
variable (p : ℕ) (w₂)
theorem _root_.Nat.wild_nonneg : 0 ≤ p.wild := by
  unfold Nat.wild
  positivity
theorem _root_.Nat.vf_le b : p.vf b ≤ p.wild := by
  unfold Nat.vf
  split_ifs <;> linarith [p.wild_nonneg]
def _root_.Cyclic.Shape.det :=
  w₂ + w₂
variable [Fact p.Prime] {w₁ : p.PadicAlgCl} {p}
theorem _root_.Cyclic.Shape.Root.sq : Cyclic.Shape.Root w₁ → w₁ ^ 2 = -1 := fun hw => hw
section
variable (hw : Cyclic.Shape.Root w₁)
include hw
theorem _root_.Cyclic.Shape.Root.jet : Real.JExact w₁ 0 (-p.wild) := by
  simpa using
    (by grind [hw.sq, Real.JExact.one.neg] : Real.JExact.infer2 <| 0 - 0).of_sq (b :=
      Nat.wild.infer1) Nat.VExact.two
theorem _root_.Cyclic.Shape.Root.loss : Real.JExact w₁ 0 (0 - 1) := by
  apply hw.jet.mono
  linarith [(by
      unfold Nat.wild
      grind : Nat.wild p ≤ 1)]
theorem _root_.Cyclic.Shape.Root.jet_det : p.wild.JExact (Cyclic.Shape.det w₁) (p.wild - 1) :=
  by simpa [Cyclic.Shape.det, two_mul.infer1.symm] using! Nat.VExact.two.two_of.mul_loss hw.loss
end
def _root_.Matrix.shapeBare (M : Matrix _ (Fin 2) <| ℤ) : M.det = 1 → Spectral.Flag :=
  fun hM => .mk M hM 0 0 0 le_rfl le_rfl le_rfl
structure _root_.PadicAlgCl.Content (M : p.PadicAlgCl) r δ where
  jet : Real.JExact M r (2 * r - δ - 1)
  sq : Real.JExact (M ^ 2) (2 * r) (2 * r - 1)
structure _root_.PadicAlgCl.TargetRow (w x : p.PadicAlgCl) b F M where
  pow : x ^ 2 = Bool.ε b
  unit : p.VExact x 0
  penalty : Spectral.Flag.shapePenalty F = b.weightLog
  left : 1 - x = M * F.α 0
  right : w + w * x = M * F.α 1
  content : M.Content (p.vf b) p.wild
end
section
open BigOperators
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K : Type*} [Field K] [NumberField K] (f : FinPlace K → ℝ)
def _root_.Function.wsum :=
  ∑ᶠ v, v.place.weight * f v
structure _root_.Real.Total a where
  finite : f.HasFiniteSupport
  eq : f.wsum = a
variable {g : FinPlace K → ℝ} {a b f} (h : Real.Total f a)
lemma _root_.Function.HasFiniteSupport.total_wsum : f.HasFiniteSupport → f.wsum.Total f :=
  by solve_by_elim
lemma _root_.Weighted.total_wsum' : (∀ᶠ v in Filter.cofinite, f v = 0) → f.wsum.Total f :=
  by solve_by_elim
lemma _root_.Weighted.total_zero : Real.Total (fun _ : FinPlace K => 0) 0 := ⟨by fun_prop, by simp
    [Function.wsum]⟩
def _root_.Real.Total.finite' :=
  h.finite.mul_right (·.place.weight)
def _root_.Real.Total.congr (he : ∀ v, f v = g v) :=
  funext he ▸ h
section
variable (hf : Real.Total f a)
include hf
lemma _root_.Real.Total.le : Real.Total g b → (∀ v, f v ≤ g v) → a ≤ b := fun hg h =>
  hf.eq ▸
    hg.eq ▸
      finsum_le_finsum hf.finite' hg.finite' fun v =>
        mul_le_mul_of_nonneg_left (h v) v.place.weight_pos.le
lemma _root_.Real.Total.add (hg : Real.Total g b) : Real.Total (fun v => f v + g v) (a + b) :=
    ⟨hf.finite.add hg.finite, by simpa
    [← hf.eq, ← hg.eq, Function.wsum, mul_add] using finsum_add_distrib hf.finite' hg.finite'⟩
omit hf in
lemma _root_.Real.Total.mul c (hf : a.Total f) : Real.Total (c * f ·) <| c * a :=
    ⟨hf.finite.mul_right.infer1, by grind [hf.eq, Function.wsum, mul_finsum]⟩
lemma _root_.Real.Total.neg : Real.Total (-f ·) <| -a := by simpa using hf.mul (-1)
lemma _root_.Real.Total.sub (hg : b.Total g) : Real.Total (fun v => f v - g v) (a - b) :=
  hf.add hg.neg
lemma _root_.Real.Total.div b : Real.Total (f · / b) <| a / b := by
  simpa [div_eq_inv_mul] using hf.mul.infer1
end
variable {f₁ : FnR Nat.Primes} (K)
lemma _root_.Weighted.total_resPrime (hf : f₁.HasFiniteSupport) :
    (Real.Total fun v : FinPlace K => f₁ v.resPrime) <| ∑ᶠ p, f₁ p := by
  let g (o : Option Nat.Primes) := o.elim 0 f₁
  have : g.HasFiniteSupport
  apply hf.image Option.some |>.subset
  rintro (_ | p) <;> simp [g]
  have h : Function.HasFiniteSupport fun v : Place K => _ :=
    this.preimage' fun b _ => Option.finite_base ..
  use h.preimage Place.fin_injective.injOn
  have : ∑ᶠ v : Place K, _ = ∑ᶠ b, g b
  rw [← Arith.finsum_fiber (f := fun v => v.weight * g v.base) Place.base h.mul_right.infer1]
  exact finsum_congr fun b => by
    rw [← one_mul (g b), ← b.sum_weight_base K, finsum_mul]
    simp_all
  erw [finsum_option (f := g) hf, Place.finsum_split <| h.mul_right Place.weight] at this
  simpa [g]
variable (s : Finset Nat.Primes) {K}
lemma _root_.Weighted.total_log x :
    Real.Total (Real.log <| ·.abv x) <| -𝔼 σ : K →+* ℂ, Real.log ‖σ x‖ := by
  have h := Place.hasFiniteSupport_log x
  refine ⟨h.preimage Place.fin_injective.injOn, eq_neg_of_add_eq_zero_right ?_⟩
  erw [Option.none.expect_place fun v => Real.log <| v.abv x, Place.finsum_split]
  have := Place.product_formula x
  erw [Place.finsum_split <| h.mul_right Place.weight] at this
  simpa
  exact
    Option.finite_base .. |>.subset fun v hv =>
      Classical.byContradiction fun xc => hv (ite_eq_right xc)
theorem _root_.Real.Total.eq_sum (hf : a.Total f) s (hs : ∀ v ∉ s, f v = 0) :
    a = ∑ v ∈ s, v.place.weight * f v :=
  hf.eq ▸ finsum_eq_sum_of_support_subset.infer1 fun v hv => by_contra fun h => by simp_all
theorem _root_.Finset.finite_preimage : {v : FinPlace K | v.resPrime ∈ s}.Finite :=
  s.finite_toSet.preimage' fun p _ => Nat.finite_resPrime .. |>.subset fun _ => congrArg.infer1
variable (K)
def _root_.Finset.overPrimes : Finset <| FinPlace K :=
  s.finite_preimage.toFinset
variable {K} in
@[simp]
theorem _root_.Weighted.mem_overPrimes {v} : v ∈ Finset.overPrimes K b ↔ v.resPrime ∈ b :=
  Set.Finite.mem_toFinset.infer1
theorem _root_.Weighted.sum_overPrimes (f : FnR Nat.Primes) :
    ∑ v ∈ s.overPrimes K, v.place.weight * f v.resPrime = ∑ p ∈ s, f p := by
  have hg := Set.support_indicator_subset (s := s) (f := f)
  have :=
    (Weighted.total_resPrime K (s.finite_toSet.subset hg)).eq_sum.infer1 fun v hv =>
      Set.indicator_of_notMem (hv.mt Weighted.mem_overPrimes.mpr) _
  rw [finsum_eq_sum_of_support_subset.infer1 hg] at this
  refine Trans.trans (rfl.sum_congr (by simp_all)) (this.symm.trans ?_)
  simp_all
end
open NumberField BigOperators Classical
  -- Revised for ShortFLT9, adapted from OpenAI.
open ComplexConjugate
variable {K : Type} [Field K] (σ : K →+* ℂ) (y₁ : Fin 2 → K)
def _root_.RingHom.bridgeSize :=
  Function.shapeQ fun xc => σ (y₁ xc)
variable {y₁}
def _root_.RingHom.size_pos (hy : y₁ ≠ 0) : 0 < RingHom.bridgeSize σ y₁ := by
  apply Ne.Q_pos
  exact (Function.ne_iff.mp hy).elim fun i hi =>
    Function.ne_iff.mpr ⟨i, map_ne_zero.infer1 |>.mpr hi⟩
variable [NumberField K] {ι : Type} (y₁)
def _root_.Function.bridgeHt :=
  𝔼 σ, Real.log (RingHom.bridgeSize σ y₁) -
    2 * Function.wsum fun xc => Function.spectralDelta xc y₁
structure _root_.Function.Framed (L : ℝ) where
  ne_zero : y₁ ≠ 0
  factor : L = 4.001
  data :
    ∃ w z, Cyclic.Shape.Root w ∧ y₁ = Fin.shapeRow w z ∧ ∀ τ : Gal(K/ℚ), τ z ^ 4 = z ^ 4
def _root_.Function.bridgeLift (x : Fin 2 → 𝓞 K) : Fin 2 → K :=
  (x ·)
def _root_.RingHom.bridgeOuter r t :=
  conj (σ (y₁ r)) * σ (y₁ t)
def _root_.RingHom.bridgeGram [Fintype ι] (σ : K →+* ℂ) (v : ι → _) :=
  1 + Matrix.of fun r t => ∑ j, σ.bridgeOuter (Function.bridgeLift (v j)) r t
abbrev _root_.Cyclic.Bridge.J :=
  Bool × Bool × Bool
def _root_.Cyclic.Bridge.J.bridgeRows (w : K) z (j : Cyclic.Bridge.J) :=
  let := bif j.2.2 then w * z else z
  Fin.shapeRow (bif j.1 then -w else w) <| bif j.2.1 then -this else this
def _root_.Cyclic.Bridge.base : Cyclic.Bridge.J :=
  (Bool.false, (Bool.false, Bool.false))
def _root_.RingHom.bridgeRebate σ (M : Matrix (Fin 2) (Fin 2) <| ℂ) :=
  Real.log ‖M.det‖ / 2 - Real.log (RingHom.bridgeSize σ y₁)
def _root_.Band.bridgeCharge band (F : Spectral.Flag) c :=
  F.psi band - F.w * c
def _root_.Spectral.Flag.bridgeDepth (A : Spectral.Flag) (y : Fin 2 → K) v :=
  -Real.log (v.abv (A.cross y)) - y.spectralDelta v
structure _root_.Real.Admissible y (F : FinPlace K → Spectral.Flag)
    (g : FinPlace K → ℝ) where
  fits : ∀ v, F v |>.Fits v y
  cross : ∀ v, 0 < (F v).w → (F v).cross y ≠ 0
  credible : ∀ v, LT.lt.Credible (F v) (Spectral.Flag.shapePenalty (F v)) <| g v
  finite : ∀ᶠ v in Filter.cofinite, (F v).Null
def _root_.FinPlace.bridgeLp (v : FinPlace K) :=
  Real.log v.resPrime.val
variable (K) in
lemma _root_.Function.HasFiniteSupport.total_primes {g} :
    g.HasFiniteSupport →
      Real.Total (fun v : FinPlace K => g v.resPrime * v.bridgeLp) (Function.primeSum g) :=
  fun hg => Weighted.total_resPrime K <| hg.mul_left fun p => Real.log p.val
def _root_.FinPlace.bridgeCorr w z (v : FinPlace K) :=
  PadicAlgCl.shapeCorr (v.embedding w) <| v.embedding z
end
  -- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.Cyclic.localBridge : Cyclic.LocalBridge := by
  intro p w z t g hw he h₁ h₂ h
  have := hq
  subst t
  let y := Fin.shapeRow w z
  have := p.val.wild_nonneg
  have corr {t b} {F : Spectral.Flag} :
    Nat.VExact p.val z t →
      Nat.VExact p.val (F.pivot y) b →
        Nat.VBound p.val (F.slope y) 0 →
          w.shapeCorr z = (b - Min.min 0 t) * Real.log p.val := fun hz hp hs => by
            have hc := hs.mul hp.bound
            rw [Spectral.Flag.slope, hp.ne.div_mul_cancel₀.infer1, zero_add] at hc
            have h := congrArg Real.log hp
            have ht := congrArg Real.log hz
            rw [Real.log_rpow NumberTheory.prime_pos.infer1, neg_mul] at h ht
            rw [PadicAlgCl.shapeCorr,
              (by
                have aux (x : p.val.PadicAlgCl) (i : ℤ) : ‖x * i‖ ≤ ‖x‖
                simp
                apply mul_le_of_le_one_right norm_nonneg.infer1
                simpa [Nat.VBound] using i.intCast.val
                have hh i : ‖y i‖ ≤ ‖F.pivot y‖
                exact
                  Trans.trans (F.coords y i ▸ IsUltrametricDist.norm_add_le_max.infer2)
                    (max_le aux.infer2 <| Trans.trans aux.infer2 (hc.trans hp.ge))
                apply le_antisymm ((max_le (hh 0)) (hh 1))
                rw [Spectral.Flag.pivot, sub_eq_add_neg]
                apply IsUltrametricDist.norm_add_le_max.infer2.trans
                rw [norm_neg]
                grind : max ‖y 0‖ ‖y 1‖ = ‖F.pivot ..‖)]
            rw [← Real.posLog_eq_log_max_one norm_nonneg.infer1, Real.posLog_apply, ht, h, sub_mul,
              min_mul_of_nonneg.infer2 p.val.prime_log_pos.le, zero_mul]
            grind
  have zero {F σ} (hw : F.w = 0) (hd : F.d ≤ 0) {g} : g ≤ F.d → LT.lt.Credible F σ g := fun hg => by
    have := F.c_nonneg
    constructor
    rw [Cyclic.psi_freq, hw, MulZeroClass.zero_mul, sub_zero]
    have h t :
      Min.min 0 (Min.min ((2 * F.c * Real.exp (-t)) - 0) (F.d * Real.exp _)) =
        F.d * Real.exp _
    have := hd.mul_nonpos_of_nonpos_of_nonneg (Real.exp_pos (-t)).le
    rw [sub_zero, min_eq_right <| this.trans (by positivity), this.min_eq_right]
    simp_rw [h]
    norm_num [q, Real.exp_log]
    linarith
    grind
    exact hw ▸ by positivity
    exact hw ▸ by nlinarith
  have chosen {F} {σ} (hσ : 0 ≤ σ) (hw : F.w = Real.chosenW σ F.c F.d) (hd : 0 ≤ F.d)
    {g} : g ≤ Real.shapeScore σ F.c F.d → LT.lt.Credible F σ g
  let f x t := Min.min F.w <| x * Real.exp (-t)
  have hi x : Continuous (f x) := by fun_prop
  have auxLemma :
    F.psi Real.cyclicFreq =
      ((∫ t in -q.log..0, f F.d t) + ∫ t in -q.log..0, f (2 * F.c - F.d) t) - q.log * F.w
  rw [Cyclic.psi_freq, ←
    intervalIntegral.integral_add hi.infer1.intervalIntegrable.infer2
      (hi.infer1 |>.intervalIntegrable ..),
    show q.log * F.w = ∫ _t in -q.log..0, F.w by simp, ←
    intervalIntegral.integral_sub
      (by
        apply Continuous.intervalIntegrable
        fun_prop)
      intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro t _
  have := F.d_le.mul_le_mul_of_nonneg_right (Real.exp_pos (-t)).le
  unfold f
  grind
  intro hg
  change g ≤ 2 * (Real.chosenW .. - F.c) at hg
  rw [hw.symm] at hg
  have hc := F.c_nonneg
  rcases hd.eq_or_lt with hd | hd
  have hw' : F.w = 0 := by simp [hw, Real.chosenW, hd.symm]
  apply zero hw' hd.ge
  nlinarith
  have hd' : 0 < 2 * F.c - F.d := by linarith [F.d_le]
  have : 0 < F.w
  rw [hw, Real.chosenW]
  positivity
  have : F.w ≤ q.sqrt * Real.exp _ * F.c
  rw [hw, Real.chosenW, mul_comm q.sqrt]
  gcongr
  rw [Real.sqrt_le_left hc]
  nlinarith [sq_nonneg (F.c - F.d)]
  constructor
  refine hg.trans <| auxLemma ▸ ?_
  have aux x (hx : 0 < x) :
    (x.log - F.w.log - -q.log) * F.w + F.w - x ≤ ∫ t in -q.log..0, f x t
  let b := x.log - F.w.log
  have hcross : x * Real.exp (-b) = F.w := by grind [neg_sub, Real.exp_sub, Real.exp_log]
  have hf := hi x
  have cross a (f g : FnR ℝ) (hf : Continuous f) (hg : Continuous g) (h₁ : ∀ t ≤ b, g t ≤ f t)
    (h₂ : ∀ t ≥ b, f t ≤ g t) : ∫ t in a..b, g t ≤ ∫ t in a..b, f t
  exact
    sub_le_sub
      (measurableSet_Ioc.setIntegral_mono_on hg.integrableOn_Ioc hf.integrableOn_Ioc
        fun t ht => h₁ t ht.2)
      (measurableSet_Ioc.setIntegral_mono_on hf.integrableOn_Ioc hg.integrableOn_Ioc
        fun t ht => h₂ t ht.1.le)
  have h₁ :=
    cross (-q.log) (f x) _ hf continuous_const
      (fun _ ht => le_rfl.le_min (hcross.ge.trans (by gcongr))) (by grind)
  have :=
    cross 0 _ (f x) (by fun_prop) hf (by grind) fun _ ht =>
      le_min ((by gcongr : _ ≤ x * Real.exp _).trans hcross.le) le_rfl
  simp [f, mul_sub, hcross] at h₁ this
  linear_combination
    h₁ + this -
      intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.MeasureSpace.volume)
        hf.intervalIntegrable.infer2 (hf.intervalIntegrable 0 b)
  have e := congrArg Real.log hw
  simp (disch := positivity) only [Real.chosenW, Real.log_mul, Real.log_sqrt, Real.log_exp] at e
  linear_combination aux _ hd + aux _ hd' + 2 * F.w * e
  grind
  assumption
  have : 1 / q.sqrt * F.w ≤ F.c
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  apply this.trans
  gcongr
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_le_one_iff]
  linarith
  norm_num [q] at this ⊢
  linarith
  cases h with
  | inactive hz hg hg' hr =>
    rename_i m D
    let t := m / 2
    have h₃ := Nat.VExact.one.bound.add_min hz.val.bound
    have hz := hz.of_sq (b := p.val.wild) Nat.VExact.two
    have hplus := Nat.VExact.one.bound.add_min hz.val.bound
    have hx : 1 - z ≠ 0 := by grind
    let ⟨b, hb⟩ := hx.vExactExists (p := p.val)
    have :=
      hb.bound_iff.mp
        ((Nat.VExact.one.bound.mono min_le_left.infer2).sub (hz.val.bound.mono min_le_right.infer2))
    have := hr.neg.bound_iff.mp (((hb.bound.mul hplus).mul h₃).congr (by ring))
    obtain rfl : b = Min.min 0 t := by grind
    have hd : g ≤ 0 := by grind
    have h1 : Real.JExact (1 - z) (Min.min 0 t) (2 * Min.min 0 t - 2 * p.val.wild) := by
      rw [sub_eq_add_neg 1 z] at hb ⊢
      exact
        Real.JExact.one.bound.mono min_le_left.infer2 (by grind) |>.add
            (hz.bound.neg.mono min_le_right.infer2 (by grind)) |>.exact
          hb
    have hs :=
      (hw.jet.bound.add hw.jet.bound).exact hw.jet_det.val |>.bound.mul h1.inv.bound |>.mono
          (by grind) (by grind) |>.add
        hw.jet.bound.neg
    have hl := p.val.prime_log_pos
    let F :=
      {
        Matrix.shapeBare !![1, 0; 0, 1]
          rfl with
        d := g * Real.log p.val
        d_le := hd.mul_nonpos_of_nonpos_of_nonneg hl.le }
    have he' : Nat.VExact p.val (F.pivot y) (Min.min 0 t)
    simpa [F, y, Fin.shapeRow, Matrix.shapeBare, Spectral.Flag.pivot, Spectral.Flag.β] using hb
    have hs' : Real.JBound (F.slope y) 0 g
    simp [F, y, Fin.shapeRow, Matrix.shapeBare, Spectral.Flag.pivot, Spectral.Flag.β,
      Spectral.Flag.cross, Spectral.Flag.α, Spectral.Flag.slope]
    rw [hg]
    convert hs using 1
    field_simp
    ring
    have hcorr := corr hz.val he' hs'.val
    refine
      ⟨hcorr ▸ by nlinarith, F, .intro he'.ne ?_, ?_, (lt_irrefl 0 · |>.elim), ?_⟩
    change Real.JBound _ (0 / _) _
    rwa [zero_div, hl.ne'.mul_div_cancel_right₀.infer1]
    apply zero rfl F.d_le
    linarith
    intro hn _ _
    have : p.val.wild = 0 := by simp [Nat.wild, hn]
    exact ⟨by linarith, ⟨rfl, rfl, mul_eq_zero_of_left (by linarith) _⟩⟩
  | active b c d hz ht hc hd hd₀ hdc hg =>
    rename_i m
    have long {w : p.val.PadicAlgCl} (hw : Cyclic.Shape.Root w) :
      PadicAlgCl.Content (1 - w) (p.val.wild / 2) <| p.val.wild
    have :=
      (by unfold Cyclic.Shape.det
          linear_combination hw.sq : (1 - w) ^ 2 = -Cyclic.Shape.det w) ▸ hw.jet_det.neg
    constructor
    rw [mul_div_cancel₀ _ (by norm_num), sub_self, sub_eq_add_neg]
    apply (Real.JExact.one.mono (by norm_num)).bound.add hw.loss.bound.neg |>.exact
    simpa [sub_eq_add_neg] using this.val.of_pow (by decide)
    grind
    let ⟨x', F', ⟨M', h, hx⟩⟩ :=
      (by
        have auxLemma {M : p.val.PadicAlgCl} {r} (h : Real.JExact M r (r - 1)) :
          PadicAlgCl.Content M r r
        exact ⟨h.mono (by linarith), mod_cast h.pow_loss 2⟩
        have := sub_pos.mp (p.val.wild_nonneg.trans_lt ht)
        have hn : Cyclic.Shape.Root (-w) := by simpa [Cyclic.Shape.Root]
        cases b
        rcases
          (by rwa [hw.sq] : Real.JExact (z ^ 2 - w ^ 2) ..).peel_sq hw.loss Nat.VExact.two this
            ht.le with
          h | h
        case' inl =>
          refine
            .intro w <| .intro (Matrix.shapeBare !![1, -1; 0, 1] rfl)
              ⟨_, .mk hw.sq hw.jet.val ?_ ?_ ?_ <| long hw, h.bound⟩
        case' inr =>
          refine
            ⟨-w, Matrix.shapeBare !![1, 1; 0, 1] rfl, _,
              .mk hn.sq hn.jet.val ?_ ?_ ?_ <| long hn,
              by
              simp
              exact h.bound⟩
        case' true => rcases hz.peel_sq_one Nat.VExact.two this ht.le with h | h
        case' inl =>
          refine
            ⟨1, Matrix.shapeBare !![0, 1; -1, 0] rfl, _,
              ⟨one_pow _, Nat.VExact.one, ?_, ?_, ?_, auxLemma hw.jet_det⟩, h.bound⟩
        case' inr =>
          refine
            ⟨-1, Matrix.shapeBare !![1, 0; 0, 1] rfl, 2,
              .mk ?_ Nat.VExact.one.neg ?_ ?_ ?_ <| auxLemma Nat.VExact.two.two_of,
              by
              simp
              exact h.bound⟩
        all_goals
          norm_num [Spectral.Flag.shapePenalty, Spectral.Flag.α, Matrix.shapeBare, Bool.weightLog,
            Bool.ε, Cyclic.Shape.det, ← sq, hw.sq, add_comm, sub_eq_add_neg] :
        ∃ x F M,
          PadicAlgCl.TargetRow w x b F M ∧
            Real.JBound (z - x) (m - p.val.wild) (m - p.val.wild - 1))
    have cross : M' * F'.cross y = Cyclic.Shape.det w * (z - x')
    simp [y, Spectral.Flag.cross, Fin.shapeRow]
    grind [Cyclic.Shape.det, PadicAlgCl.TargetRow.left, PadicAlgCl.TargetRow.right]
    have he : Real.JBound (F'.pivot y - M') (m - p.val.wild) (m - p.val.wild - 1)
    have hi i : Real.JBound (F'.β i : p.val.PadicAlgCl) 0 (0 - 1)
    apply Int.intCast.infer1 |>.mono le_rfl
    norm_num
    have := hw.loss.bound.mul_loss <| hi 0
    rw [add_zero] at this
    rw [(by
        simp [y, Spectral.Flag.pivot, Fin.shapeRow]
        linear_combination
          F'.β 1 * h.left - F'.β 0 * h.right + M' * F'.det_cast (R := p.val.PadicAlgCl) :
        F'.pivot.infer1 - M' = (z - x') * (-F'.β 1 - w * F'.β 0))]
    simpa [sub_eq_add_neg] using hx.mul_loss <| hi 1 |>.neg.add this.neg
    have hs : Real.JBound (F'.slope y) (p.val.shapeDepth b m) (p.val.shapeDepth b m - 1)
    rw [Spectral.Flag.slope, ← mul_div_mul_left _ _ h.content.jet.val.ne, cross,
      mul_comm.infer1]
    have := p.val.vf_le b
    have a := h.content.sq
    have c := h.content.jet.bound.mul he
    have hy :=
      ((a.bound.mono le_rfl min_le_left.infer2).add
            (c.mono (by linarith) min_le_right.infer2)).exact
        (a.val.add_of_lt c.val (by linarith))
    rw [show ∀ a b : p.val.PadicAlgCl, a ^ 2 + a * (b - a) = a * b
        by
        intros
        ring] at hy
    simpa [Nat.shapeDepth, div_eq_mul_inv, sub_eq_add_neg] using
      (hx.mul_loss hw.jet_det.bound).mul_loss (hy.inv.bound.mono le_rfl (by grind))
    have hp := h.content.jet.val.add_of_lt he.val <| Trans.trans Nat.vf_le.infer2 ht
    have hu := h.unit.add_of_lt hx.val (p.val.wild_nonneg.trans_lt ht)
    simp at hp hu
    have hcorr : w.shapeCorr z = p.val.vf b * Real.log p.val
    simpa using corr hu hp (hs.val.mono (Trans.trans (hd₀.trans hdc) hc))
    have hcl : ‖z ^ 2 - b.ε‖ < 1
    simpa using Nat.VExact.one.norm_lt hz.val.bound <| by grind
    have hne : z ≠ x' := by
      rintro rfl
      cases b <;>
        first
        | exact h₁ h.pow
        | exact h₂ h.pow
    have hne' :=
      (cross ▸ hw.jet_det.val.ne.mul_ne_zero (sub_ne_zero.mpr hne) :
          M' * F'.cross y ≠ 0).right_ne_zero_of_mul
    rw [h.penalty.symm] at hg
    have hσ' :=
      h.penalty.ge.trans'
        (by
          cases b <;>
            first
            | rfl
            | apply div_nonneg (Real.log_nonneg (by norm_num))
              norm_num :
          0 ≤ Bool.weightLog b)
    have := p.val.vf_le b
    have := p.val.prime_log_pos
    refine
      ⟨by simp_all,
        { F' with
          c := Real.log p.val * c
          d := Real.log p.val * d
          w := Real.chosenW F'.shapePenalty (Real.log p.val * c) <| Real.log p.val * d
          w_nonneg := by
            unfold Real.chosenW
            positivity
          c_nonneg := this.le.mul_nonneg (hd₀.trans hdc)
          d_le := by gcongr },
        .intro hp.ne ?_, ?_, fun _ => hne', ?_⟩
    simp_rw [this.ne'.mul_div_cancel_left₀]
    exact hs.mono hc hd
    apply chosen hσ' rfl (this.le.mul_nonneg hd₀)
    rw [hcorr, LE.le.shapeScore_scale _ _ _ this.le]
    nlinarith
    intros
    exact (hcl.ne <| by cases b <;> simpa [Bool.ε]).elim
open NumberField nonZeroDivisors in
-- Revised for ShortFLT9, adapted from OpenAI.

abbrev _root_.Arith.FracIdeal K [Field K] [NumberField K] :=
  FractionalIdeal (𝓞 K)⁰ K
section
open NumberField
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K} [Field K] [NumberField K] (v : Place K) (c : ℝ)
def _root_.Place.gaugeArch :=
  if v.IsInf then c else 0
variable (f : Place K → ℝ) {v}
lemma _root_.Real.arch_eq_zero (h : ¬v.IsInf) c : v.gaugeArch c = 0 :=
  h.ite_eq_right
def _root_.Function.gaugeMean :=
  ∑ᶠ v, v.weight * f v
def _root_.Function.Light :=
  f.HasFiniteSupport
structure _root_.Real.HasMean m where
  light : f.Light
  eq : f.gaugeMean = m
variable (hf : f.Light) {f}
def _root_.Function.Light.hasFiniteSupport : f.HasFiniteSupport :=
  hf
include hf in
theorem _root_.Function.Light.hasMean : f.gaugeMean.HasMean f :=
  by solve_by_elim
variable {g : Place K → ℝ} {a b} (hf₁ : Real.HasMean f a) (hg : Real.HasMean g b)
def _root_.Real.HasMean.le (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [hf₁.eq.symm, hg.eq.symm]
  exact
    finsum_le_finsum hf₁.light.hasFiniteSupport.mul_right.infer1
      hg.light.hasFiniteSupport.mul_right.infer1 fun v =>
      mul_le_mul_of_nonneg_left h.infer1 v.weight_pos.le
theorem _root_.Real.hasMean_arch : Real.HasMean (fun v : Place K => v.gaugeArch c) c := by
  use Place.finite_isInf.subset fun v hv => of_not_not (hv <| Real.arch_eq_zero · c)
  apply
    Eq.trans.infer1 <|
      Trans.trans (congrArg (· * c) (Option.none.sum_weight_base K)) one_mul.infer1
  rw [finsum_mul]
  exact finsum_congr fun v => by by_cases h : v.base = Option.none <;> simp
      [Place.gaugeArch, Place.IsInf, h]
def _root_.Real.HasMean.add : Real.HasMean (fun v => f v + g v) (a + b) := by
  use hf₁.light.hasFiniteSupport.add hg.light.hasFiniteSupport
  simp [← hf₁.eq, ← hg.eq, Function.gaugeMean, mul_add]
  exact
    finsum_add_distrib hf₁.light.hasFiniteSupport.mul_right.infer1
      hg.light.hasFiniteSupport.mul_right.infer1
theorem _root_.Real.HasMean.const_mul c (hf : a.HasMean f) : Real.HasMean (c * f ·) <| c * a :=
    ⟨hf.light.hasFiniteSupport.mul_right.infer1, by grind [hf.eq, Function.gaugeMean, mul_finsum]⟩
theorem _root_.Gauge.finrank_pos : (0 : ℝ) < Module.finrank ℚ K :=
  Nat.cast_pos.mpr Module.finrank_pos
variable (K)
def _root_.Gauge.spanLoss :=
  Real.log <| ⨆ w : InfinitePlace K, ∑ i, w (integralBasis K i)
def _root_.Gauge.fieldLoss :=
  1 + Real.log (NumberField.mixedEmbedding.minkowskiBound K 1).toReal / Module.finrank ℚ K
variable {l : FinPlace K → ℝ} {K}
def _root_.Function.away (f : FinPlace K → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin w => f w
lemma _root_.Filter.Eventually.light_away (hl : ∀ᶠ v in Filter.cofinite, l v = 0) :
    l.away.Light :=
  Place.eventually_iff_fin.mpr hl
theorem _root_.Filter.Eventually.gaugeScaled (hl : ∀ᶠ v in Filter.cofinite, l v = 0)
    (he : ∀ v, ∃ a, v.abv a = Real.exp (l v)) :
    ∃ a,
      a ≠ 0 ∧
        (∀ v, v.abv a ≤ Real.exp (l v)) ∧
          ∀ w : InfinitePlace K,
            w a ≤ Real.exp (Gauge.fieldLoss K - Function.gaugeMean (Function.away l)) := by
  let c := Gauge.fieldLoss K - l.away.gaugeMean
  let d := Module.finrank ℚ K
  have hd : 0 < (d : ℝ) := Gauge.finrank_pos
  exact by
    have choose_power v : ∃ n : ℤ, v.step ^ (-n) = Real.exp (l v)
    let ⟨x, hx⟩ := he v
    have := v.abv.pos_iff.mp <| Real.exp_pos.infer1 |>.trans_eq hx.symm
    use -WithZero.log (v.valuation K x)
    rw [neg_neg, hx.symm, FinPlace.abv_eq_val, FinPlace.valToReal_exp.infer2.symm,
      WithZero.exp_log (by simpa)]
    choose n hn using choose_power
    have hf : ∀ᶠ v in Filter.cofinite, n v = 0
    refine hl.mono fun v hv => (zpow_right_strictMono₀ v.one_lt_step).injective ?_
    simpa [hv] using congrArg Inv.inv (hn v)
    let f v := (v.asIdeal : Arith.FracIdeal K) ^ n v
    let := ∏ᶠ v, f v
    let I :=
      Units.mk0 this <|
        finprod_ne_zero fun w =>
          zpow_ne_zero.infer1 <| FractionalIdeal.coeIdeal_ne_zero.mpr w.ne_bot
    have hlog : Real.log (FractionalIdeal.absNorm I.val) = -(d * l.away.gaugeMean)
    let : Arith.FracIdeal K →*₀ ℝ :=
      Rat.castHom ℝ |>.toMonoidWithZeroHom.comp FractionalIdeal.absNorm
    have hg v : this (f v) = (Real.exp <| l v)⁻¹ ^ v.deg
    change (FractionalIdeal.absNorm _ : ℝ) = _
    rw [map_zpow₀, FractionalIdeal.coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast,
        v.step_pow_deg.symm, hn.infer1.symm, zpow_neg, inv_inv, zpow_natCast.infer2.symm,
        zpow_mul.infer3.symm, mul_comm.infer2,
      zpow_mul, zpow_natCast]
    change Real.log (this <| ∏ᶠ v, f v) = _
    rw [map_finprod this <| hf.mono fun v hv => by simp [f, hv], finprod_congr hg,
      Real.log_finprod fun v => by positivity]
    erw [Function.gaugeMean,
      Place.finsum_split (hl.light_away.hasFiniteSupport.mul_right Place.weight)]
    simp [Function.away, Place.weight, Place.deg, d, mul_finsum, mul_assoc.infer3.symm,
      Gauge.finrank_pos.ne'.mul_div_cancel₀, finsum_neg_distrib]
    let ⟨x, hx, hx0, hx'⟩ :=
      NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_lt K I
        (lt_of_not_ge fun he =>
          (by refine lt_of_lt_of_le ?_ (b := Real.exp (d * c)) ?_
              have :
                (NumberField.mixedEmbedding.minkowskiBound K I).toReal ≤
                  Real.exp
                    (Real.log .. +
                      Real.log (NumberField.mixedEmbedding.minkowskiBound K 1).toReal)
              simp only [NumberField.mixedEmbedding.minkowskiBound,
                NumberField.mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis]
              simp [ENNReal.toReal_mul, mul_assoc]
              rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)),
                Real.exp_add]
              gcongr <;> exact Real.le_exp_log.infer1
              refine this.trans_lt <| Real.exp_lt_exp.mpr (hlog ▸ ?_)
              unfold c Gauge.fieldLoss
              linear_combination hd - hd.ne'.mul_div_cancel₀ Real.log.infer1
              simp [NumberField.mixedEmbedding.convexBodyLT_volume,
                Real.coe_toNNReal _ Real.exp_pos.infer1.le, Finset.prod_pow_eq_pow_sum,
                InfinitePlace.sum_mult_eq, Real.exp_nat_mul, d]
              exact
                le_mul_of_one_le_left (by positivity)
                  NumberField.mixedEmbedding.one_le_convexBodyLTFactor.infer1 :
              (NumberField.mixedEmbedding.minkowskiBound ..).toReal <
                (MeasureTheory.volume <|
                    NumberField.mixedEmbedding.convexBodyLT K fun _ =>
                      (Real.exp c).toNNReal).toReal) |>.not_ge
            (ENNReal.toReal_mono (NumberField.mixedEmbedding.minkowskiBound_lt_top ..).ne he))
    refine .intro x <| .intro hx0 <| .intro ?_ ?_
    intro v
    have :=
      FractionalIdeal.count_mono K v (J := this)
          (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0) <|
        FractionalIdeal.spanSingleton_le_iff_mem.mpr hx
    rw [FractionalIdeal.count_finprod K v n hf] at this
    simpa [(by
          have aux a ha :
            v.abv _ =
              v.step ^
                (-FractionalIdeal.count K v
                    (FractionalIdeal.spanSingleton _ (Algebra.algebraMap (𝓞 K) K a)))
          rw [FractionalIdeal.coeIdeal_span_singleton.infer1.symm,
            FractionalIdeal.count_coe K v <| by simpa, FinPlace.abv_eq_val,
            IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg ha,
            FinPlace.valToReal_exp]
          let ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (𝓞 K) x
          have : Algebra.algebraMap _ K b ≠ 0 := by grind
          rw [div_eq_iff this] at e
          apply mul_right_cancel₀ (v.abv.pos this).ne'
          rw [map_mul.infer3.symm, e.symm, aux a (by grind), aux b (by grind), e, ←
            FractionalIdeal.spanSingleton_mul_spanSingleton,
            FractionalIdeal.count_mul K v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0) <|
              FractionalIdeal.spanSingleton_ne_zero_iff.mpr this,
            neg_add, zpow_add₀ v.step_pos.ne'] :
          v.abv x = v.step ^ (-FractionalIdeal.count K v ..)),
      hn] using zpow_right_mono₀ v.one_lt_step.le <| neg_le_neg this
    exact fun w => by simpa [Real.coe_toNNReal _ Real.exp_pos.infer1.le] using! (hx' w).le
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} (v : Place K) (x : ι → K)
def _root_.Place.abvMax :=
  ⨆ i, v.abv (x i)
variable {x}
lemma _root_.Place.le_abvMax (hx : Set.range x |>.Finite) i : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup
    (show BddAbove (Set.range (v.abv ∘ x))
      by
      simpa [Set.range_comp] using hx.image.infer1.bddAbove)
    i
def _root_.Place.abvMax_le {r} hr (h : ∀ i, v.abv (x i) ≤ r) :=
  Real.iSup_le h hr
lemma _root_.Place.abvMax_pos (hx : (Set.range x).Finite) (hx0 : x ≠ 0) : 0 < v.abvMax x := by
  exact (Function.ne_iff.mp hx0).elim fun i hi =>
    Trans.trans (v.abv.pos hi) (v.le_abvMax hx i)
end
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] (i : K →+* L)
abbrev _root_.RingHom.placeAbove v :=
  { w // Place.comap i w = v }
variable (v₁) {v : FinPlace K}
instance : Fintype (i.placeAbove v₁) :=
  RingHom.finite_comap.infer2.fintype
instance : Nonempty (i.placeAbove v₁) := by
  let :=
    (fun v₁ => by
      by_contra! hv
      exact v₁.weight_pos.ne' <| by simpa [hv] using (i.sum_weight_comap v₁).symm :
          Function.Surjective <| Place.comap i) v₁
  tauto
lemma _root_.RingHom.sum_weight_above : ∑ w : i.placeAbove v₁, w.val.weight = v₁.weight := by
  simp_all [finsum_eq_sum_of_fintype.infer1.symm, finsum_subtype_eq_finsum_cond, finsum_eq_if,
    RingHom.sum_weight_comap]
def _root_.Eq.over' {w : FinPlace L} {i} :
    w.comap i = v → (Place.fin w).comap i = Place.fin v := fun h => congrArg Place.fin h
abbrev _root_.RingHom.finPlaceAbove v :=
  { w // FinPlace.comap i w = v }
variable (v)
def _root_.FinPlace.aboveEquiv : i.finPlaceAbove v ≃ i.placeAbove (Place.fin v) :=
  Equiv.ofBijective (fun ξ₁ => .mk _ <| Eq.over' ξ₁.property)
    ⟨fun _ _ h => Subtype.ext (by simp_all),
      by
      rintro ⟨_ | z, h⟩
      tauto
      exact .intro ⟨z, Place.fin.inj h⟩ rfl⟩
instance : Fintype (i.finPlaceAbove v) :=
  Fintype.ofEquiv.infer1 FinPlace.aboveEquiv.infer2.symm
instance : Nonempty (i.finPlaceAbove v) :=
  ⟨(FinPlace.aboveEquiv.infer2).symm Classical.arbitrary.infer1⟩
