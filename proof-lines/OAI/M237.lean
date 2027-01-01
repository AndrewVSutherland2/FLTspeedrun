-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M226
noncomputable section
attribute [local instance 1] Fintype.ofFinite
open Classical
section
  -- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Expansion.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Defect.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K S : Type}
section
variable [Field K]
def _root_.TensorPrice.Price.AtMost (p : TensorPrice.Price K S) x b :=
  x ≠ 0 → p x ≤ b
def _root_.TensorPrice.Price.AtMost.mono {p : TensorPrice.Price K S} {x b b'}
    (h : p.AtMost x b) (le : b ≤ b') := fun hx => Trans.trans (h hx) le
end
variable {X} [Field K] [NumberField K] [TensorHeight.Places K] [Fintype X]
structure _root_.TensorPrice.Price.PriceDefect (p : TensorPrice.Price K S) where
  tile : TensorPrice.Obj K S
  live : tile ≠ 0
  tests : Finset _
  slope : ℝ
  nonneg : 0 ≤ slope
  bond {T} {I : Type 1} f (P : TensorHeight.WeightedPrices K T I) (scale err : FnR I) :
    (∀ i, 0 ≤ scale i) →
      (∀ i, P.slope i = scale i * slope) →
        (∀ i, ∀ x ∈ tests, P.price i (f.objMap x) ≤ scale i * p x + err i) →
          P.PowerBound (Function.objMap f tile) (-1) fun i =>
            scale i * (p tile - 20) + 2 * err i
variable [Finite S] {p : TensorPrice.Price K S}
def _root_.TensorHeight.cost_other {L : Layout S X} {v} e :
    p.AtMost (L.rawOf (v - e)).obj (p (L.rawOf v).obj) →
      p (L.rawOf e).obj ≤ p (L.rawOf v).obj + p.width id :=
  fun h =>
  calc
    _ = p (L.rawOf (v + -(v - e))).obj := by simp
    _ ≤ _ := by
      let localVal := v - e
      let := (L.rawOf localVal).obj
      refine
        (p.add_le.infer3 id <| by simp).trans
          (add_le_add_left
            (le_rfl.max_le
              ((p.res
                    (by
                      rw [show -localVal = _ from funext fun _ => mul_neg_one.infer1.symm]
                      exact Function.res_pull_mul _ L.local_id L.pure_const.infer1 :
                      TensorPrice.Obj.Res this _)).trans
                ?_))
            _)
      by_cases n : this = 0
      simpa [n, p.zero] using p.nonneg.infer1
      exact h n
variable (K S p)
def _root_.TensorPrice.Price.FiniteObstruction :=
  ∀ {X} [Fintype X] L (v : X → K),
    v ≠ 0 →
      v.IntegralEntries →
        ∀ a,
          Function.tensorHeightTax a < 0 →
            ∀ δ,
              0 < δ →
                ¬∃ᶠ n : ℕ in Filter.atTop,
                    ∀ t,
                      ∃ e,
                        TensorHeight.LocalIndex.LocalBound t e (n * a t) ∧
                          p.AtMost (Layout.rawOf (L.pow n) (n.tpow v - e)).obj
                            (n * (p (Layout.rawOf L v).obj - δ))
variable {K S p}
theorem _root_.TensorHeight.fence_of_no_discount
    (ng : TensorPrice.Price.PriceDefect p → False) : p.FiniteObstruction := by
  intro X tX L v hn hv a ha δ hd fail
  let ⟨b, hb⟩ := hv.fits
  let ⟨m, hm⟩ := (Set.finite_range fun t => b - a t).bddAbove
  let ⟨C, hc⟩ := exists_nat_gt <| Max.max m 0
  rw [max_lt_iff] at hc
  have fit t := (hb t).mono (by linarith [hm <| .intro t rfl, hc.1] : b ≤ a t + C)
  have large {c : ℝ} (hc : 0 < c) a : ∀ᶠ n : ℕ in Filter.atTop, a ≤ n * c
  exact
    (tendsto_natCast_atTop_atTop.atTop_mul_const hc).eventually <| Filter.eventually_ge_atTop a
  have hr := hd.half_pos.div_pos hc.2
  let ⟨M, hM⟩ := large hr (20 + 2 * p.width id) |>.exists
  let ⟨n, choose, taxroom, room⟩ :=
    (fail.and_eventually
        ((large (neg_pos.mpr ha) (M + 3)).and (large hd.half_pos (20 + p.width id)))).exists
  have := (L.rawOf v).power_obj n
  choose e he low using choose
  let w t (i : Bool) := if i then n.tpow v - e t else e t
  let j (i : Bool) : ℤ := if i then n * C else -M
  let o t i := (Layout.rawOf (L.pow n) (w t i)).obj
  let label : TensorPrice.Obj K S := (Function.rawLabel K id <| Fin 2).obj
  refine
    ng
      <| .mk _ (this.symm ▸ pow_ne_zero n <| hn.mt TensorPrice.Raw.obj_zero.mp)
        (Insert.insert label (Finset.univ.image (Function.uncurry o))) _ hr.le ?_
  intro T I f P scale err nn sl test
  let lay := (L.pow n).map f
  have tax c (u : TensorHeight.LocalIndex K → ℝ) :
    Function.tensorHeightTax (c * u ·) = c * u.tensorHeightTax
  simp only [Function.tensorHeightTax, mul_left_comm.infer3, Finset.mul_sum.infer3.symm,
    mul_div_assoc]
  have hu : Function.tensorHeightTax (fun t => n * a t + (M + 2)) ≤ -1
  rw [TensorHeight.tax_add, Real.tax_const, tax]
  linarith
  intro _
  use n.Fin → X, inferInstance, lay, n.tpow v, .refl _, Fintype.card Bool, fun m =>
    ⟨fun _ => IsIntegral.prod.infer1 fun _ _ => IsIntegral.prod.infer1 fun _ _ => hv.infer1, _,
      by rw [tax]; gcongr, fun t => ?_⟩
  have eq : n.tpow v = ∑ i, w t i := by simp [w]
  let q := p (Layout.rawOf (L.pow n) (n.tpow v)).obj
  have h i :
    TensorHeight.LocalIndex.LocalBound t (w t i) (n * a t + (M + 2) - 1 + j i) ∧
      TensorPrice.Price.AtMost p (o t i) (q - 20 - p.width id - δ / 2 / C * j i)
  specialize he t
  cases i <;> simp [o, w, j, q]
  use he.mono <| by linarith
  intro
  apply
    (TensorHeight.cost_other (e t)
        (by
          apply (low t).mono
          rw [this, p.pow]
          nlinarith)).trans
  linarith
  refine .intro ?_ <| (low t).mono ?_
  rw [sub_eq_add_neg]
  have := TensorHeight.LocalIndex.LocalBound.pi (Y := n.Fin) fun _ => fit t
  have := he.neg.mono (by gcongr; simp : _ ≤ n * (a t + C))
  refine TensorHeight.LocalIndex.LocalBound.mono ?_ (by grind : n * (a t + C) + 1 ≤ _)
  simpa using
    TensorHeight.LocalIndex.LocalBound.sum (u := fun i : Bool => if i then n.tpow v else -e t)
      (by simp_all [mul_add])
  rw [this, p.pow, mul_left_comm.infer1, hc.2.ne'.div_mul_cancel₀ _]
  linarith
  let := Bool → Fin (m + 1)
  let wt (r : this) := ∑ i, r i * j i
  let word (f : FnB m.Fin) := tpi (w t <| f ·)
  refine
    .intro this <| .intro inferInstance
      <| .intro (by rw [TensorHeight.two_charge]; simp [this])
        <| .intro (∑ f : { f // f.wordType = · }, word f.val) ⟨wt, fun x => ?_, fun r => ?_⟩
  simp only [Tensor.tpi_apply, eq, Finset.sum_apply]
  exact Trans.trans Fintype.prod_sum.infer1 Fintype.sum_fiberwise.infer2.symm
  let localVal := { f // Function.wordType f = r }
  have wt_eq (f : localVal) : ∑ i, (j (f.val i) : ℝ) = wt r
  simp only [Int.cast_sum.infer2.symm, Int.cast_inj, ← f.property]
  rw [← Fintype.sum_fiberwise f.val]
  simp only [Function.wordType, wt, Nat.card_eq_fintype_card, Finset.card_univ.symm,
    nsmul_eq_mul.infer2.symm, ← Finset.sum_const]
  grind
  have hb : bits localVal ≤ m
  rcases isEmpty_or_nonempty localVal
  simp [bits]
  rw [Tensor.bits_le_iff]
  simpa using Nat.cast_le (α := ℝ).mpr <| Fintype.card_subtype_le (Function.wordType · = r)
  constructor
  have each (f : localVal) := by
    simpa [Finset.sum_add_distrib, wt_eq f, nsmul_eq_mul] using
      TensorHeight.LocalIndex.LocalBound.pi fun i => h (f.val i) |>.1
  apply (TensorHeight.LocalIndex.LocalBound.sum each).mono
  linarith
  intro hn k
  let b i := scale k * (q - 20) + 2 * err k - (P.price k).width f - P.slope k * j i
  have aux i : TensorPrice.Price.AtMost (P.price k) (Function.objMap f (o t i)) (b i)
  unfold b
  intro live
  have : (P.price k).width f ≤ scale k * p.width id + _ :=
    (P.price k |>.width_pull ..).symm.le.trans <|
      test k label <| Finset.mem_insert_self.infer2
  apply
    (test k (o t i)
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(t, i), Finset.mem_univ.infer1,
            rfl⟩))).trans
  rw [sl]
  linarith [mul_le_mul_of_nonneg_left ((h i).2 (by grind)) (nn k)]
  have each (f : localVal) := by
    have hp :
      TensorPrice.Price.AtMost (P.price k)
        (TensorPrice.Raw.pi fun i => lay.rawOf (w t (f.val i))).obj (∑ i, b (f.val i))
    simp only [TensorPrice.Raw.pi_obj]
    intro hn
    exact
      Trans.trans ((P.price k).prod_le ..)
        (Finset.sum_le_sum fun i hi => aux.infer1 <| Finset.prod_ne_zero_iff.mp hn i hi)
    simpa [-TensorPrice.Raw.pi_obj, b, Finset.sum_sub_distrib, ← Finset.mul_sum, wt_eq f,
      nsmul_eq_mul] using hp
  simp only [ne_eq, TensorPrice.Raw.obj_zero] at hn
  let ⟨i, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have := Nonempty.intro i
  let p := P.price k
  let ⟨z, hz⟩ :=
    p.summation (lay.pow m) (fun i => word (i : localVal).val) f
      ((lay.supp_pow m).trans (by rw [Layout.supp_map]; exact Set.image_subset_range.infer2))
  have := hb.mul_le_mul_of_nonneg_left (p.width_nonneg f)
  by_cases h : (Layout.rawOf (lay.pow m) (word z.val)).obj = 0
  rw [h, p.zero] at hz
  linarith [Trans.trans p.nonneg.infer1 (each i (mt TensorPrice.Raw.obj_zero.mp hi.2))]
  linarith [each z h]
end
open Pointwise
  -- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/FiniteGeneration.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Weights.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/UniformBounds.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Plane.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Comparison.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Boundary.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Amplification.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Existence.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {M : Type*} [CommMonoid M] (w : M →* Multiplicative ℤ) (P₁ : Submonoid M)
def _root_.MonoidHom.tensorHeightCut : Submonoid M
    where
  carrier := {x ∈ P₁ | 0 ≤ Multiplicative.toAdd (w x)}
  one_mem' := by simp
  mul_mem' := by
    intro x y ⟨hx, h⟩ ⟨hy, k⟩
    exact ⟨P₁.mul_mem hx hy, by simpa using h.add_nonneg k⟩
variable {a₁ K S P₁} [Field K] {I}
theorem _root_.MonoidHom.fg_cut : P₁.FG → (MonoidHom.tensorHeightCut w P₁).FG := fun hp => by
  obtain ⟨s, rfl⟩ := Submonoid.isMulFG_iff.mp hp
  let G := Multiplicative <| Option s → ℕ
  have : WellQuasiOrderedLE G := inferInstanceAs (WellQuasiOrderedLE (Option s → ℕ))
  let eval : G →* M :=
    { toFun := (∏ a : s, a ^ Multiplicative.toAdd · a)
      map_one' := by simp
      map_mul' := fun x y => by
        rw [Finset.prod_mul_distrib.symm]
        exact rfl.prod_congr fun _ _ => pow_add.infer3 }
  let : G →* Multiplicative ℤ :=
    { toFun := (Multiplicative.ofAdd <| · Option.none)
      map_one' := rfl
      map_mul' := by solve_by_elim }
  suffices
    w.tensorHeightCut (Submonoid.closure s) = Submonoid.map eval ((w.comp eval).eqLocusM this)
    by simpa [this] using Submonoid.fg_eqLocusM.infer2 |>.map _
  ext x
  constructor
  intro ⟨hx, hw⟩
  let ⟨n, _, hn⟩ := Submonoid.mem_closure_finset.mp hx
  let ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hw
  let v : G := fun i => i.elim a (n ·)
  have : eval v = x := Trans.trans s.prod_attach.infer1 hn
  exact ⟨v, (by simp [this, ha.symm] : _ = Multiplicative.ofAdd (a : ℤ)), this⟩
  rintro ⟨v, hv, rfl⟩
  exact ⟨Submonoid.prod_mem.infer1 fun a _ => a.property.subset_closure.pow_mem.infer1, hv ▸
      Int.natCast_nonneg.infer1⟩
structure _root_.Function.Batch (P : M → Set a₁ → FnP ℝ) where
  mono {x s t b c} : P x s b → s ⊆ t → b ≤ c → P x t c
  one : P 1 ∅ 0
  mul {s x y b c} : P x s b → P y s c → P (x * y) s (b + c)
abbrev _root_.TensorHeight.GradedTensor K S [Field K] :=
  (Multiplicative ℕ × TensorPrice.Obj K S) × Multiplicative ℤ
abbrev _root_.Nat.issue : ℕ → TensorPrice.Obj K S → ℤ → TensorHeight.GradedTensor K S :=
  fun n x j => ((Multiplicative.ofAdd n, x), Multiplicative.ofAdd j)
section
variable (P : TensorHeight.WeightedPrices K S I) (b : FnR I)
def _root_.TensorHeight.WeightedPrices.bank : Submonoid (TensorHeight.GradedTensor K S)
    where
  carrier :=
    {t |
      P.within (Multiplicative.toAdd t.1.1 * b ·) t.1.2 (Multiplicative.toAdd t.2) ∧
        ((Multiplicative.toAdd t.1.1 = 0) → t.1.2 = 1)}
  one_mem' := ⟨fun i => by simp, fun _ => rfl⟩
  mul_mem' := by
    intro ⟨.mk n x, j⟩ ⟨.mk m y, k⟩ ⟨h, hx⟩ ⟨g, hy⟩
    constructor
    intro i
    simp
    linarith [h i, g i, P.price i |>.mul_le x y]
    simp_all
def _root_.Nat.issues :
    Submonoid (TensorHeight.GradedTensor K S) → ℕ → TensorHeight.WeightTest K S :=
  fun M n x j => n.issue x j ∈ M
def _root_.TensorHeight.WeightedPrices.tensorHeightReserve
    (s : Set (TensorHeight.GradedTensor K S)) :=
  Submonoid.closure <| s ∩ P.bank b
variable [NumberField K] [TensorHeight.Places K]
def _root_.TensorHeight.WeightedPrices.Cashable a δ
    (t : Multiplicative ℕ × TensorPrice.Obj K S) s c :=
  let := Multiplicative.toAdd t.1
  t.2.HasSpanBound (this * a + (this * δ + c)) (this * δ + c)
    (this.issues (P.tensorHeightReserve b s))
lemma _root_.TensorHeight.WeightedPrices.tensorHeightBatch a δ :
    Function.Batch (P.Cashable b a δ)
    where
  mono h hs
    le := by
    apply h.mono _ _ fun _ _ hx => hx.closure_mono hs.inter_subset_inter_left.infer1
    gcongr
    gcongr
  one := by
    simp [TensorHeight.WeightedPrices.Cashable]
    apply Layout.SpanBound.liquid.infer1
    use Unit, inferInstance, by simp, Function.const.infer1 1, (TensorPrice.Raw.one K S).val,
      by simp, fun _ => ?_
    rw [Tensor.bits_subsingleton, add_zero]
    exact
      TensorHeight.WeightTest.LocalExpansion.trivial (Function.const _ isIntegral_one)
        (fun _ => TensorHeight.LocalIndex.LocalBound.unit.infer1) Submonoid.one_mem.infer1
  mul := by
    rintro _ ⟨_, x⟩ ⟨_, y⟩ _ _ hx hy
    simp [TensorHeight.WeightedPrices.Cashable, add_mul, add_add_add_comm (_
        * δ), add_add_add_comm.infer1]
    by_cases e : x * y = 0
    exact e ▸ TensorPrice.Obj.HasSpanBound.zero
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    have : Nonempty r.X := ⟨(TensorPrice.Raw.exists_ne e.left_ne_zero_of_mul).choose⟩
    have : Nonempty s.X := ⟨(TensorPrice.Raw.exists_ne e.right_ne_zero_of_mul).choose⟩
    apply Layout.SpanBound.liquid.infer1
    let ⟨I, tI, ⟨hi, c, ⟨w, e, g⟩⟩⟩ := hx r.lay r.val rfl
    let ⟨J, tJ, ⟨hj, c', ⟨w', e', g'⟩⟩⟩ := hy s.lay s.val rfl
    refine
      ⟨I × J, inferInstance, ?_, fun p => c p.1 * c' p.2, fun p =>
        Function.tensorTmul (w p.1) (w' p.2), fun x => ?_, fun p => ?_⟩
    rw [Fintype.card_prod, Nat.cast_mul, TensorHeight.two_add]
    gcongr
    rw [Tensor.tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
    simp [Finset.mul_sum, mul_mul_mul_comm]
    simpa [Tensor.bits_prod, add_add_add_comm] using
      g.infer1 |>.prod g'.infer1 fun _ _ _ _ hr hs _ => Submonoid.mul_mem _ hr hs
variable {P}
theorem _root_.Set.Finite.tensorHeightStock {b} {δ} [Finite S] {A : TensorPrice.Alpha ..}
    (hf : A.Finite) (hb : ∀ n x, (n, x) ∈ A → P.PowerBound x (n * a₁) fun i => n * b i) :
    0 < δ →
      ∃ M,
        M.FG ∧
          M ≤ P.bank b ∧
            ∃ c,
              ∀ n,
                ∀ x ∈ A.Words n,
                  x.HasSpanBound (n * a₁ + (n * δ + c)) (n * δ + c) (n.issues M) := by
  intros
  have cash {n : ℕ} {x e c} :
    0 < n →
      x.HasSpanBound (n * a₁ + e) e (P.within (n * b ·)) →
        e ≤ n * δ + c → ∃ s, s.Finite ∧ P.Cashable b a₁ δ (Multiplicative.ofAdd n, x) s c
  intro hn h le
  suffices key :
    ∀ᶠ s : Finset (TensorHeight.GradedTensor K S) in Filter.atTop,
      x.HasSpanBound (n * a₁ + e) e (n.issues (P.tensorHeightReserve b s))
    by
    exact key.exists.elim fun s hs =>
      ⟨s, s.finite_toSet, hs.mono le.add_le_add_right.infer1 le fun _ _ => id⟩
  obtain ⟨r, rfl⟩ := x.exists_rep
  let ⟨J, tJ, ⟨hi, c, ⟨y, e, g⟩⟩⟩ := h r.lay r.val rfl
  refine
    (Filter.eventually_all.mpr fun j => ?_).mono fun i gi =>
      Layout.SpanBound.liquid ⟨J, tJ, .intro hi <| .intro c ⟨y, e, gi⟩⟩
  let ⟨hv, u, hu, h⟩ := g j
  choose I tI hi w m eq g using h
  filter_upwards [Filter.eventually_all.mpr fun t =>
      Filter.eventually_all.mpr fun i =>
        Filter.eventually_finset_mem_atTop (n.issue (r.lay.rawOf (w t i)).obj (m t i))] with
    s hs
  use hv, u, hu, fun t =>
    .intro _ <| .intro _
      <| .intro (hi t) <| .intro _
        ⟨_, eq t, fun i =>
          ⟨g.infer2 |>.1, fun hx =>
            Submonoid.subset_closure ⟨hs t i, g.infer2.2 hx, (hn.ne' · |>.elim)⟩⟩⟩
  have B := P.tensorHeightBatch b a₁ δ
  have : A.generators.Finite := hf.inter_of_left.infer1.image.infer1
  have g : ∀ x ∈ A.generators, ∃ s, s.Finite ∧ ∃ c, ∀ n, P.Cashable b a₁ δ (x ^ n) s c
  rintro _ ⟨⟨n, x⟩, ⟨hx, hn⟩, rfl⟩
  change 0 < n at hn
  by_cases hz : x = 0
  use ∅, Set.finite_empty, 0
  rintro (_ | m)
  simpa using B.one
  simp [TensorHeight.WeightedPrices.Cashable, hz, TensorPrice.Obj.HasSpanBound.zero]
  let ε := n * δ
  have he : 0 < ε := by positivity
  let := bits (NumberField.InfinitePlace K)
  obtain ⟨d, g⟩ :
    ∃ d,
      ∀ j,
        let := this + Nat.tensorHeightCharge d j
        TensorPrice.Obj.HasSpanBound (x ^ j) (j * (n * a₁) + this) this <|
          P.within (j * (n * b ·) ·)
  obtain ⟨r, rfl⟩ := x.exists_rep
  let ⟨X, tX, ⟨L, v, ⟨rel, c, g⟩⟩⟩ := hb n _ hx hz
  have : Nonempty X := ⟨(TensorPrice.Raw.exists_ne (rel.ne hz)).choose⟩
  let ⟨m, hm, hz⟩ := (Layout.res_iff ..) (TensorPrice.Obj.res_obj.mp rel)
  let dg := Fintype.card (X × r.X)
  refine ⟨c + dg, fun n => ?_⟩
  let b := c.tensorHeightCharge n
  have hb := c.tensorHeightCharge_nonneg n
  have := dg.tensorHeightCharge_nonneg n
  have hn := Tensor.bits_nonneg (NumberField.InfinitePlace K)
  rw [Nat.tensorHeightCharge, Nat.cast_add, add_mul, ← Nat.tensorHeightCharge, ←
    Nat.tensorHeightCharge, TensorPrice.Raw.power_obj.infer2.symm]
  let ⟨hv, u, hu, h⟩ := g n
  choose I tI hi w j eq g using h
  let ⟨B, tB, ⟨hB, rr, ⟨mask, ⟨hmask, hpur, hzmask⟩⟩⟩⟩ := hm.mask_pow n
  let D b (z : (n.Fin → X) × (n.Fin → r.X)) := mask b fun j => (z.1 j, z.2 j)
  have em x y : ∏ j, m (x j, y j) = ∑ b, rr b * D b (x, y) := by simpa [D] using hmask.infer1
  let extra := bits (n.Fin → r.X) + b
  have : 0 ≤ extra := add_nonneg Tensor.bits_nonneg.infer1 (by positivity)
  apply Layout.SpanBound.liquid
  refine
    ⟨B, inferInstance, ?_, rr, fun i => Function.tensorHeightAct (D i) (n.tpow v), fun y => ?_,
      fun i => ?_⟩
  apply le_trans _ (LE.le.two_mono (hb.le_add_of_nonneg_left.le_trans hn.le_add_of_nonneg_left))
  rw [TensorHeight.two_charge]
  norm_cast
  rw [Nat.tpow, Tensor.tpi_apply]
  simp_rw [hz, Fintype.prod_sum, Finset.prod_mul_distrib, em, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Function.tensorHeightAct, Finset.mul_sum, Tensor.tpi_apply]
  grind
  refine
    ⟨fun y => IsIntegral.sum _ fun x _ => (hv x).mul isIntegral_intCast.infer1, fun t =>
      extra + u t, ?_, fun t => ?_⟩
  rw [TensorHeight.tax_add, Real.tax_const]
  linarith
  refine
    ⟨_, _, Trans.trans (hi t) (LE.le.two_mono (by linarith)), fun k =>
      Function.tensorHeightAct (D i) <| w t k, j t, fun y => ?_, fun k =>
      .intro ?_ fun hn => ?_⟩
  simpa only [Function.tensorHeightAct, eq t, Finset.sum_mul] using Finset.sum_comm
  rw [add_assoc]
  cases t
  rename_i l
  refine fun y => l.val.finite_sum fun x => ?_
  simp
  exact
    Trans.trans
      (mul_le_of_le_one_right l.val.abv.nonneg.infer1
          (l.val.abv_le_one <| .mk _ isIntegral_intCast.infer1))
      (Trans.trans (((g (.inl l)) k).1 x) this.le_add_of_nonneg_left.two_mono)
  rename_i σ
  rw [TensorHeight.LocalIndex.LocalBound.arch_iff, TensorHeight.two_add]
  simp [Function.tensorHeightAct]
  refine
    (Finset.sum_le_sum fun y _ => norm_sum_le.infer2).trans <|
      le_trans (b := ∑ _y, ∑ x, ‖σ.embedding (w _ k x)‖)
        (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => ?_) ?_
  rcases hzmask i fun j => (x j, y j) with e | e <;> simp [D, e]
  rw [Finset.sum_const, nsmul_eq_mul]
  exact
    mul_le_mul
      (Tensor.card_le_rpow_bits.infer1 |>.trans
        (LE.le.two_mono (le_add_of_nonneg_right (by positivity))))
      (TensorHeight.LocalIndex.LocalBound.arch_iff _ (g ..).1) (by positivity) (by positivity)
  have : ((L.pow n).prod (r.lay.pow n)).Pure (D i) :=
    (hpur i).pull fun s _ _ e j => ⟨e.1 j, e.2 j⟩
  have :
    TensorPrice.Obj.Res (Layout.rawOf ..).obj
      (Layout.rawOf _ (Function.tensorHeightAct _ (w t k))).obj :=
    TensorPrice.Obj.res_obj.mpr <|
      Layout.res_iff .. |>.mpr ⟨_, this.hom (Int.castRingHom K), fun _ => rfl⟩
  exact fun i =>
    Trans.trans (add_le_add_left ((P.price i).res this) _) (g.infer2 |>.2 (this.ne hn) i)
  let c := this + d.tensorHeightCharge 1
  have ht := g 1
  simp at ht
  let ⟨s, fs, t⟩ := cash hn ht he.le.le_add_of_nonneg_left
  obtain ⟨m, hm, hr, cn⟩ :=
    ((Filter.eventually_gt_atTop 0).and
        ((tendsto_natCast_atTop_atTop.eventually
              (Filter.eventually_ge_atTop (this / (ε / 2)))).and <|
          by
          filter_upwards [Nat.eventually_poly_le d he.half_pos] with n hn
          exact
            Real.rpow_le_rpow_left_iff (by norm_num) |>.mp <|
              TensorHeight.two_charge .. |>.le.trans hn)).exists
  have := g m
  simp [← mul_assoc.infer1, ← Nat.cast_mul] at this
  let ⟨u, fu, k⟩ :=
    cash (Nat.mul_pos hm hn) this (c := 0) <|
      by
      rw [Nat.cast_mul]
      dsimp [ε] at hr cn
      linarith [he.half_pos.div_le_iff₀.mp hr]
  have aux {x s e} (hx : P.Cashable b a₁ δ x s e) (n : ℕ) :
    P.Cashable b a₁ δ (x ^ n) s (n * e)
  induction n
  simpa using B.mono B.one s.empty_subset le_rfl
  rename_i ih
  simpa [pow_succ, add_mul] using B.mul ih hx
  refine ⟨_, fs.union fu, m * c, fun j => ?_⟩
  rw [← j.mod_add_div m, pow_add, pow_mul]
  apply
    B.mono
      (B.mul (aux (B.mono t Set.subset_union_left le_rfl) _)
        (aux (B.mono k Set.subset_union_right le_rfl) _))
      Set.Subset.rfl
  simp
  gcongr
  exact add_nonneg Tensor.bits_nonneg.infer1 d.tensorHeightCharge_nonneg.infer1
  exact_mod_cast (j.mod_lt hm).le
  obtain ⟨s, fs, c, g⟩ :
    ∃ s, s.Finite ∧ ∃ c, ∀ x ∈ A.generators.closure, P.Cashable b a₁ δ x s c
  generalize A.generators = U at g this ⊢
  induction U, this using Set.Finite.induction_on
  simp
  use ∅, Set.finite_empty, 0, B.one
  rename_i x _ _ _ ih
  let ⟨u, hu, b, p⟩ := g x Set.mem_insert.infer2
  let ⟨v, hv, c, q⟩ := ih fun y hy => g y (Set.mem_insert_of_mem _ hy)
  use u ∪ v, hu.union hv, b + c
  simp only [Set.singleton_union.symm, Submonoid.closure_union, Submonoid.forall_mem_sup,
    Submonoid.mem_closure_singleton]
  rintro _ ⟨n, rfl⟩ z hz
  exact
    B.mul (B.mono p.infer1 Set.subset_union_left le_rfl)
      (B.mono (q _ hz) Set.subset_union_right le_rfl)
  refine
    ⟨TensorHeight.WeightedPrices.tensorHeightReserve .., ?_,
      Submonoid.closure_le.mpr Set.inter_subset_right, c, fun n x => g.infer1⟩
  refine Submonoid.isMulFG_iff.mpr <| .intro (fs.inter_of_left (P.bank b)).toFinset ?_
  simp
  rfl
def _root_.TensorHeight.WeightedPrices.UniformBound (P : TensorHeight.WeightedPrices K S a₁)
    (U : Set <| _) a b :=
  ∀ x ∈ U, P.PowerBound x a b
end
section
variable [NumberField K] [TensorHeight.Places K] {P : TensorHeight.WeightedPrices K S I}
  {U V a a'} {b b' : FnR I} (h : P.UniformBound U a b)
include h
lemma _root_.TensorHeight.WeightedPrices.UniformBound.mul :
    P.UniformBound V a' b' → P.UniformBound (U * V) (a + a') fun i => b i + b' i := by
  rintro k _ ⟨x, hx, y, hy, rfl⟩
  exact (h.infer1 hx).mul (k.infer1 hy)
lemma _root_.TensorHeight.WeightedPrices.UniformBound.pow (n : ℕ) :
    P.UniformBound (U ^ n) (n * a) (n * b ·) := by
  induction n
  simp
  rintro _ rfl
  exact TensorHeight.WeightedPrices.PowerBound.one
  rename_i ih
  simpa [pow_succ, add_mul] using ih.mul h
end
section
variable [NumberField K] [TensorHeight.Places K] (D Y : TensorPrice.Menu K S)
def _root_.TensorHeight.PriceComparison (lo hi : TensorPrice.Price K S → ℝ) :=
  ∀ a,
    ∃ (J : ℕ) (_ : 0 < J) (T : Type) (_ : Finite T) (i : S → T) (_ : i.Injective) (P
      : TensorHeight.WeightedPrices ..) (_ : ∀ p, (P.price p).pull i = p),
      ∃ U : TensorPrice.Menu ..,
        P.UniformBound U (J * a) (J * hi ·) ∧
          ∀ q : TensorPrice.Price .., J * lo (q.pull i) ≤ q.pay U
def _root_.TensorPrice.Menu.Finance :=
  TensorHeight.PriceComparison (·.pay D) fun p => p.pay Y
universe u
variable {D Y}
lemma _root_.TensorPrice.Menu.Finance.credit s
    (h :
      TensorHeight.PriceComparison (fun p => p.pay D - p.pay s) fun p =>
        p.pay Y - p.pay s) :
    D.Finance Y := by
  have g x :
    ∃ a,
      ∀ {T J} (P : TensorHeight.WeightedPrices K T J) (f : S → T),
        P.PowerBound (f.objMap x) a (P.price · <| f.objMap x)
  obtain ⟨r, rfl⟩ := x.exists_rep
  let ⟨b, h⟩ :=
    IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors (NumberField.RingOfIntegers K)) r.val
  let z := Algebra.algebraMap.infer1 K b.val
  have h : Function.IntegralEntries <| z • r.val
  intro x
  rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def.infer2.symm]
  exact (h x).elim fun y hy =>
    hy ▸ y.property
  let ⟨a, ha⟩ := h.fits
  use a, fun P f => ?_
  let := r.lay.map f
  have scale (w : r.X → K) (a : K) : this.rawOf.infer1.obj.Res (this.rawOf (a • w)).obj
  apply TensorPrice.Obj.res_obj.mpr
  simpa [Pi.smul_def, mul_comm] using w.res_pull_mul this.local_id (this.pure_const a)
  exact
    ((h.of_fits ha).res
          (by simpa [(by simp [z] : z ≠ 0).inv_smul_smul₀] using scale (z • r.val) z⁻¹ :)).mono
      le_rfl fun i => (P.price i).res scale.infer2
  choose mass l using fun x : s => g x.val
  let ⟨y, hy⟩ := Finite.exists_max mass
  intro a
  let ⟨J, hj, ⟨T, ft, ⟨i, hi, ⟨P, ext, ⟨U, fund, low⟩⟩⟩⟩⟩ := h <| a - mass y
  have : P.UniformBound (i.menuMap s) (mass y) fun p => P.price p |>.pull i |>.pay s
  rintro _ ⟨x, hx, rfl⟩
  exact l ⟨x, hx⟩ P i |>.mono (hy _) fun p => P.price p |>.pull i |>.le_pay hx
  refine
    .intro J <| .intro hj
      <| .intro T <| .intro ft
        <| .intro i <| .intro hi
          <| .intro P <| .intro ext
            ⟨i.menuMap s ^ J * U,
              fun x hx => this.pow J |>.mul fund x hx |>.mono (by linarith) ?_, fun q =>
              ?_⟩
  grind
  rw [q.pay_mul, q.pay_pow, q.pay_pull.infer2.symm]
  grind
lemma _root_.TensorPrice.Menu.Finance.tx
    (h :
      ∀ {T} [Finite T] [Nonempty T] (f : S → T),
        TensorPrice.Menu.Finance (f.menuMap D) (f.menuMap Y)) :
    Set.AsymptoticOrder (D : Set (TensorPrice.Obj K S)) Y := by
  intro T ft nt f m x hx s z rel
  rcases m.eq_zero_or_pos with rfl | pos
  exact TensorPrice.Obj.AsymptoticSpan.res ⟨_, Set.mul_mem_mul Set.mem_singleton.infer1 hx, rel⟩
  by_cases hz : z = 0
  simp [hz, TensorPrice.Obj.AsymptoticSpan.zero]
  let := Not.menuSingle s (left_ne_zero_of_mul (rel.ne hz))
  let Y := this * f.menuMap Y ^ m
  have h : TensorPrice.Menu.Finance (this * f.menuMap D ^ m) Y
  apply TensorPrice.Menu.Finance.credit this
  simp [Y]
  intro a
  let ⟨J, hj, ⟨T, ft, ⟨i, hi, ⟨P, ext, ⟨U, fund, low⟩⟩⟩⟩⟩ := h f (a / m)
  refine
    .intro J <| .intro hj
      <| .intro T <| .intro ft
        <| .intro i <| .intro hi ⟨P, ext, ⟨U ^ m, fun x hx => fund.pow m x hx |>.mono ?_ ?_, fun q
            => ?_⟩⟩
  rw [mul_left_comm, mul_div_cancel₀.infer1 (by positivity)]
  simp [mul_left_comm]
  simp_all [mul_left_comm]
  obtain ⟨r, rfl⟩ := z.exists_rep
  rw [TensorPrice.buy_iff]
  apply one_pos.rate_splice Y.live.complete
  intro c hc ε he
  let a := -(ε / 2 + c + 2 * bits r.X)
  let ⟨J, hj, ⟨T, ft, ⟨i, hi, ⟨P, ext, ⟨U, fund, low⟩⟩⟩⟩⟩ := h a
  have := Nonempty.map i inferInstance
  have : TensorPrice.Obj.AsymptoticSpan (i.objMap r.obj ^ J) U
  apply TensorPrice.buy_of_prices.infer2 U.finite U.live
  intro q
  let ⟨y, hy, _, eq⟩ := q.pay_achieve U
  use y, hy, le_trans ?_ <| Trans.trans (low q) eq.le
  rw [q.pow]
  gcongr
  exact ((q.pull i).res rel).trans ((q.pull i).le_pay (Set.mul_mem_mul rfl hx))
  let ⟨g, hg⟩ := hi.hasLeftInverse
  let ⟨D, fd, hd, tickets⟩ := this (c * J) (ε / 2 * J) (by positivity)
  have hb :
    ∀ n y,
        (n, y) ∈ J.tensorPricePad D →
          TensorHeight.WeightedPrices.PowerBound P y (n * a) (n * (·.pay Y) ·)
  intro n y ⟨.mk m z, hz, e⟩
  let ⟨rfl, rfl⟩ := e.inj
  let ⟨w, hw, rel⟩ := hd hz
  simpa [mul_left_comm, mul_assoc] using fund.pow m w hw |>.res rel
  have : (J.tensorPricePad D).Finite := fd.image.infer1
  have eps : 0 < ε / 8 := by positivity
  let ⟨M, fg, ⟨ok, d, stock⟩⟩ := this.tensorHeightStock hb eps
  let : TensorHeight.GradedTensor K T →* _ := MonoidHom.snd.infer2
  let ⟨s, hs⟩ := Submonoid.isMulFG_iff.mp (this.fg_cut fg)
  let B : TensorPrice.Alpha .. :=
    (fun t => (Multiplicative.toAdd t.1.1, t.1.2)) ''
      (s : Set (TensorHeight.GradedTensor K T))
  have good t ht : t ∈ P.bank (·.pay Y) ∧ 0 ≤ Multiplicative.toAdd t.2
  have : t ∈ MonoidHom.tensorHeightCut ..
  exact hs ▸ Submonoid.subset_closure ht
  use ok this.1, this.2
  have all t (ht : t ∈ this.tensorHeightCut M) : t.1.2 ∈ B.Words (Multiplicative.toAdd t.1.1)
  rw [hs.symm] at ht
  induction ht using Submonoid.closure_induction
  rename_i t ht
  rcases Nat.eq_zero_or_pos _ with hz | hp
  exact (good t ht).1.2 hz ▸ hz ▸ TensorPrice.word_one
  exact hp.word_single (by solve_by_elim)
  exact TensorPrice.word_one
  rename_i this k
  exact this.word_mul k
  have large x : ∀ᶠ n : ℕ in Filter.atTop, x < n * (ε / 8) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const eps).eventually Filter.eventually_gt_atTop.infer1
  let r := r.map i
  use J, hj, B.pre i, s.finite_toSet.image.infer1.finite_pre hg
  constructor
  refine fun m y hy hm => LT.lt.padded ?_ hm |>.mono Set.Subset.rfl he.le
  apply TensorPrice.buy_of_prices.infer2 (Y.finite.finite_pow m) <| Y.live.pow m
  intro p
  let ⟨z, hz, _, eq⟩ := p.pay_achieve Y
  refine ⟨z ^ m, hz.pow_mem_pow, congrArg (· y) (ext p) |>.symm.trans_le ?_⟩
  let ⟨t, ht, e⟩ := hy
  obtain ⟨⟨this, _⟩, pos⟩ := good t ht
  obtain ⟨rfl, eqn⟩ := e.inj
  change _ = i.objMap y at eqn
  rw [TensorPrice.Price.pull_apply, p.pow, eq.symm, eqn.symm]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg P.nonneg.infer1 (by positivity))) (this p)
  have := Filter.tendsto_id.tendsto_atTop_mono fun xc => Nat.le_mul_of_pos_left xc hj
  filter_upwards [tickets, this.eventually (large <| -d),
    this.eventually (large (d + bits (TensorHeight.LocalIndex K)))] with n t h1 h2
  apply Real.DualBound.word_unmap hg
  have t := t.mono hj.words_pad le_rfl le_rfl
  simp only [one_mul, map_pow, pow_mul.infer3.symm, mul_assoc, Nat.cast_mul.infer2.symm] at t ⊢
  generalize J * n = n at *
  let := Fintype.ofFinite r.X
  erw [r.power_obj.infer1.symm] at t ⊢
  apply Set.Tests.ticket
  rw [← add_halves ε, add_mul]
  refine (t _ _) _ rfl |>.trans fun this hw => ?_
  let ⟨I, tI, ⟨hi, c', ⟨y, e, g⟩⟩⟩ := stock n _ hw _ this rfl
  choose R small inA test using fun i =>
    g i |>.exit (A := B.Words n) (by linarith) (hc.le.mul_nonneg n.cast_nonneg)
      (by
        rw [Tensor.bits_fun, Nat.card_fin]
        unfold a
        linarith [Tensor.bits_nonneg <| TensorHeight.LocalIndex K,
          mul_nonneg n.cast_nonneg <| Tensor.bits_nonneg r.X])
      fun x j h _ hj => all (Nat.issue n x j) <| .intro h hj
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  refine le_trans (mod_cast Finset.card_biUnion_le) <|
      (Finset.sum_le_sum fun i _ => small i).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  apply le_trans <| mul_le_mul_of_nonneg_right hi (by positivity)
  rw [TensorHeight.two_add.infer2.symm]
  apply LE.le.two_mono
  linarith [Tensor.bits_nonneg <| TensorHeight.LocalIndex K]
  grind
  intro f hf hz
  simp_rw [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => by
    simp_rw [mul_left_comm.infer3, Finset.mul_sum.infer3.symm]
    rw [test i f hf _, MulZeroClass.mul_zero]
    exact fun z h => hz z <| Finset.mem_biUnion.mpr (by solve_by_elim)
end
theorem _root_.TensorPrice.Price.tensorHeightPenalty p base (pos : 0 < p.pay base) {R}
    (compact : IsCompact R) (norm : ∀ q ∈ R, q.pay base = p.pay base) (away : p ∉ R)
    {f : TensorPrice.Price .. → ℝ} (cont : Continuous f) : ∃ x y,
        p.pay x = p.pay y ∧
          (∀ q : TensorPrice.Price K S, q.pay x ≤ q.pay y) ∧
            ∀ q ∈ R, f q ≤ q.pay y - q.pay x := by
  apply compact.induction_on ..
  exact ⟨1, 1, by simp⟩
  grind
  intro s t ⟨x, y, h, g, k⟩ ⟨x', y', ⟨h', g', k'⟩⟩
  refine ⟨x * x', y * y', by simp_all, fun q => ?_, fun q hq => ?_⟩
  simp_all [add_le_add]
  grind [q.pay_mul]
  intro q hq
  have auxLemma {p q : TensorPrice.Price ..} (same : p.pay base = q.pay base)
    (pos : 0 < p.pay base) x (lt : p.pay x < q.pay x) :
    ∃ y z : TensorPrice.Menu K S, p.pay y < p.pay z ∧ q.pay z < q.pay y
  obtain ⟨n, hn⟩ := exists_nat_gt <| p.pay base / _
  rw [div_lt_iff₀ (sub_pos.mpr lt)] at hn
  let a := n * p.pay x / p.pay base
  have : 0 ≤ a := by
    have := p.pay_nonneg x
    positivity
  use x ^ n, base ^ (⌊a⌋₊ + 1)
  simp [same.symm]
  constructor <;>
    linarith [pos.div_lt_iff₀.mp (Nat.lt_floor_add_one a), pos.le_div_iff₀.mp
        this.floor_le]
  have same := (norm q hq).symm
  have : p ≠ q := by grind
  obtain ⟨y, x, h, g⟩ : ∃ y z : TensorPrice.Menu .., p.pay y < p.pay z ∧ q.pay z
      < q.pay y
  obtain ⟨x, hx⟩ : ∃ x, p.pay x ≠ q.pay x
  by_contra! e
  apply this
  ext x
  by_cases h : x = 0
  simp [h]
  simpa using e (h.menuSingle x)
  rcases hx.lt_or_gt_of_ne with lt | gt
  tauto
  let ⟨y, z, h, g⟩ := auxLemma same.symm (pos.trans_eq same) x gt
  use z, y
  obtain ⟨n, hn⟩ := exists_nat_gt <| f q / _
  rw [div_lt_iff₀ <| sub_pos.mpr g, mul_sub] at hn
  let := x ^ n ⊔ y ^ n
  refine
    .intro _
      <| .intro (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt cont (this.pay_continuous.sub
            TensorPrice.Menu.pay_continuous.infer1)).mem_nhds
          (by simpa [this, q.pay_sup] using (by grind) : f q
              < q.pay this - q.pay.infer1)))
      ⟨_, this, ⟨?_, fun q => q.pay_mono le_sup_left, fun _ e => e.le_of_lt⟩⟩
  simp [this, p.pay_sup]
  gcongr
variable [Finite S]
def _root_.TensorHeight.ruler : TensorPrice.Menu K S :=
  Not.menuSingle (id.rawLabel K (Fin 2)).obj ((TensorPrice.Raw.label_ne _ _) _)
def _root_.Set.BoundaryBound (U : Set (TensorPrice.Price K S)) γ R D C Y
    (q : TensorPrice.Price K S) :=
  (∃ (t : ℝ) (ht : 0 < t),
      q.scale t ht.le ∈ U ∧
        t * q.pay D ≤ t * q.pay C + (γ - 1) ∧ t * q.pay C + (γ - 10) ≤ t * q.pay Y) ∨
    q.pay D ≤ q.pay C ∧ q.pay C + R * q.width id ≤ q.pay Y
lemma _root_.LT.lt.boundaryBoundAll {U γ} {D : TensorPrice.Menu K S} {C Y w}
    (hw : 0 < w) (h : ∀ q, q.width id = w → U.BoundaryBound γ a₁ D C Y q) p :
    Set.BoundaryBound U γ a₁ D C Y p := by
  rcases p.width_nonneg id |>.eq_or_lt with he | hp
  right
  rw [he.symm,
    (by
      ext x
      apply le_antisymm.infer1 p.nonneg.infer1
      obtain ⟨r, rfl⟩ := x.exists_rep
      by_cases z : r.obj = 0
      simp_all
      obtain ⟨x⟩ := r.exists_ne z
      have : Nonempty r.X := .intro x
      apply (p.res (r.format id (by simp))).trans
      rw [p.label, he.symm, MulZeroClass.zero_mul] : p = 0)]
  have e m : ((0 : TensorPrice.Price K S) |>.pay m) = 0
  let ⟨_, _, _, e⟩ := (0 : TensorPrice.Price ..).pay_achieve m
  assumption
  grind
  have := hw.div_pos hp
  rcases h (p.scale _ this.le) hp.ne'.div_mul_cancel₀.infer1 with ⟨u, hu, mem, d, y⟩ | ⟨d, y⟩
  left
  refine
    ⟨_, hu.mul_pos this, by
      rwa [(by
          ext
          simp [mul_assoc] : p.scale .. = (p.scale _ this.le).scale u hu.le)],
      ?_, ?_⟩
  simpa [mul_assoc] using d
  simpa [mul_assoc] using y
  right
  simp at d y
  use this.mul_le_mul_iff_right₀.mp d, this.mul_le_mul_iff_right₀.mp ?_
  linarith
def _root_.Schanuel.Cube.Device.tensorHeightGrid {B} (d : Schanuel.Cube.Device K S B) z :=
  d.scaffold.obj * ∏ i, d.place i z
def _root_.TensorHeight.HeightObstruction :=
  ∀ K [Field K] [NumberField K],
    ∃ H,
      H.d = Dist.dist ∧
        TensorPrice.Price.Homog H ∧ ∀ [TensorHeight.Places K], H.FiniteObstruction K
