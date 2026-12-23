-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Hull
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Extract
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor

/-!
# Extracting a multiplicative minorant

Given any flexible price and any positive width, we impose the soft sum
inequality at that width, obtaining a new flexible price below the original
one. Moreover we can control the loss at one specified tensor: whatever
saving the new price sees on it, we can realize that saving asymptotically,
by decomposing powers of the tensor and applying the soft sum bound to the
original prices of the pieces.

First take the subadditive envelope (in exponential units). Then extract
a multiplicative eigenvector in its orbit cone for tensor product. The
required inequalities work because they hold throughout the orbit (not
just for the envelope itself).

The proof uses the orbit-cone extraction lemma `OrbitCone.extract`.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Filter
-- Convert from log units to exponential units (at some positive width).
def expW «w» x := expBot <| scaleBot «w»⁻¹ x
lemma expW_add «w» x y : expW «w» B x y = expW «w» x * expW «w» y := by
  simp  [expW, scaleBot_add, expBot_add]

lemma expW_zero «w» : expW «w» 0 = 1 := by simp [expW]
lemma expW_bot «w» : expW «w» ⊥ = 0 := by simp [expW]

lemma expW_soft {«w»} (hw : OVal «w») {I : Type} [Fintype I] (f : I → WithBot ℝ) :
    expW «w» G soft «w» f = S i expW «w» F f i := expBot_soft hw.ne' _
lemma expW_nonneg «w» x : Z expW «w» x := expBot_nonneg _
lemma expW_strictMono {«w» } (hw : OVal «w») : StrictMono <| expW «w» :=
  expBot_strictMono.comp <| scaleBot_strictMono <| inv_pos.mpr hw

variable {K «S» «X» Y} [Field K] {v : AbsoluteValue K ℝ}
  (p : FlexPrice «S» v)

/-! ## Envelope -/

section
variable [Finite «X»]
abbrev chip (L : Layout «S» «X») («T» : «X» → K) := Raw.of L «T» |>.obj
lemma mul_chip [Finite Y] L («M» : Layout «S» Y)
    («T» : «X» → K) U : chip L «T» * chip «M» U = chip F L.prod «M» G tmul «T» U := rfl
end
def rate («w» : ℝ) [Finite «X»] (L : Layout «S» «X») : («X» → K) → ℝ :=
  hull (expW «w» <| p.val L ·)
section
variable («w») [Finite «X»] (L : Layout «S» «X»)
lemma rate_nonneg «T» : Z rate p «w» L «T» :=
  hull_nonneg (k expW_nonneg ..) _
lemma rate_zero : rate p «w» L 0 = 0 :=
  hull_zero k expW_nonneg ..
end

variable {«w» : ℝ} (hw : OVal «w»)
include hw
section
variable [Finite «X»] [Finite Y] {L : Layout «S» «X»} {«M» : Layout «S» Y}
section
variable (e : («X» → K) →+ Y → K)
def rate_map (h : Q «T» p.val «M» F e «T» ≤ p.val L «T») «T» :=
  hull_map_le (k expW_nonneg ..) (k expW_nonneg ..) e
    (k expW_strictMono hw |>.monotone <| h _) «T»

def rate_map_mul {a }
    (h : Q «T» p.val «M» F e «T» ≤ a + p.val L «T») «T» :=
  hull_map_le_mul (k expW_nonneg ..) (k expW_nonneg ..) e Res expW_nonneg
    (k V V expW_strictMono hw monotone F h _ trans_eq <| expW_add ..) «T»
end

lemma rate_pull {f } (hf : M.Local L f) «T» :
    rate p «w» «M» («T» ∘ f) ≤ rate p «w» L «T» :=
  rate_map p hw ⟨.«mk» _ rfl, μ _ _ rfl⟩
    (p.val_pull_le · hf) «T»

lemma rate_smul L c («T» : «X» → K) :
    rate p «w» L (c • «T») = expW «w» w logBot v c * rate p «w» L «T» := by
  have h d U : rate p «w» L (d • U) ≤ expW .. * rate .. :=
    rate_map_mul p hw ⟨mk _ smul_zero _, smul_add _⟩
      (p.val_smul L d · |>.le) U
  by_cases hc : c = 0
  simp [hc, rate_zero, expW_bot]
  apply le_antisymm <| h ..
  have hh := mul_le_mul_of_nonneg_left (h c⁻¹ <| c • «T») <| expW_nonneg «w» <| logBot <| v c
  rwa [inv_smul_smul₀ hc, ← mul_assoc, ← expW_add, ← logBot_mul, ← map_mul,
    mul_inv_cancel₀ hc, map_one, logBot_one, expW_zero, one_mul] at hh
end

lemma rate_le_rel {r s : Raw ..} : r.Rel s → rate p «w» r.lay r.val ≤ rate p «w» s.lay s.val := by
  intro h
  rcases h with ⟨e, he, h⟩ | ⟨hr, -⟩
  exact funext h ▸ rate_pull p hw he _
  simpa [hr, rate_zero] using rate_nonneg ..

def envelope : Obj K «S» → ℝ :=
  Quotient.lift _ names _ _ h le_antisymm W rate_le_rel p hw h <| rate_le_rel p hw <| Raw.Rel.symm h

lemma envelope_nonneg x : Z envelope p hw x := by
  induction x using Obj.induct
  exact rate_nonneg ..

lemma envelope_bound [Finite «X»] (L : Layout «S» «X») «T» t :
    envelope p hw M G chip L «T» t ≤ expW «w» G p.val L «T» * envelope p hw t := by
  induction t using Obj.induct
  exact rate_map_mul p hw
    ⟨mk _ funext k mul_zero _, μ _ _ funext k mul_add ..⟩
    (k p.val_tmul .. |>.le) _

/-! ## The multiplicative minorant -/

section
variable {p} {hw} {q : Obj K «S» →* ℝ} (hq : OrbitCone G envelope p hw q)
include hq
lemma q_nonneg x : Z q x := hq.nonneg G envelope_nonneg p hw _
section
variable [Finite «X»] (L : Layout «S» «X»)
lemma q_upper «T» : q G chip L «T» ≤ expW «w» G p.val L «T» :=
  hq.bound F map_one q <| envelope_bound p hw L «T»
lemma q_eq_zero «T» : q G chip L «T» = 0 ↔ «T» = 0 := by
  constructor
  intro h
  funext x
  have lower : expW «w» w logBot v F «T» x * q 1 ≤ 1 * q G chip L «T»
  apply hq.coeff_le
  intro t
  obtain ⟨@⟨Y, _, «M», U⟩, rfl⟩ := t.exists_rep
  rw [one_mul, one_mul]
  change _ * rate .. ≤ rate ..
  rw [← rate_smul p hw]
  exact rate_pull p hw (M.local_const L x |>.prod M.local_id) <| tmul «T» U
  rwa [map_one, mul_one, h, one_mul, ← expW_bot «w», expW_strictMono hw |>.le_iff_le,
    le_bot_iff, logBot_eq_bot, v.eq_zero] at lower
  rintro rfl
  apply le_antisymm _ <| q_nonneg hq _
  simpa [expW_bot] using q_upper hq L 0

lemma q_smul c «T» :
    q (chip L <| c • «T») = expW «w» w logBot v c * q G chip L «T» := by
  have he t : envelope p hw M G chip L (c • «T») t =
      expW .. * envelope p hw M G chip L «T» t
  obtain ⟨@⟨Y, _, «M», U⟩, rfl⟩ := t.exists_rep
  change rate p «w» _ G tmul _ U = _ * rate ..
  rw [show tmul _ U = c • tmul «T» U from funext k mul_assoc .., rate_smul p hw]
  apply le_antisymm <| hq.le_mul (he · |>.le)
  exact one_mul (q <| chip L <| c • «T») ▸ hq.coeff_le ν t by rw [one_mul, he]
end

lemma q_sum [Finite «X»] L {I : Type} [Fintype I] («T» : I → «X» → K) :
    q (chip L <| S i «T» i) ≤ S i q G chip L F «T» i := by
  apply hq.le_sum
  intro t
  obtain ⟨@⟨Y, _, «M», U⟩, rfl⟩ := t.exists_rep
  change rate p «w» _ G tmul _ U ≤ S i rate ..
  exact show tmul (S i «T» i) U = S i tmul F «T» i U by ext; simp [Finset.sum_mul] ▸ hull_sum_le
      (k expW_nonneg ..) ..

lemma q_mono [Fintype «X»] [Finite Y] {L «M» «T» U}
    {f : «X» × Y → K} : V L.prod «M» Pure f → (Q i v F f i ≤ 1) → (Q y U y = S x «T» x * f (x, y)) →
        q G chip «M» U ≤ q G chip L «T» :=
  by
  intro hf hi h
  apply hq.le
  intro t
  obtain ⟨@⟨«Z», _, N, «V»⟩, rfl⟩ := t.exists_rep
  change rate p «w» _ G tmul U «V» ≤ rate ..
  -- Tensor the contraction with the identity.
  let e : («X» × «Z» → K) →+ Y × «Z» → K := {
    toFun A yz := S x A (x, yz.2) * f (x, yz.1)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  }
  rw [show tmul U «V» = e G tmul «T» «V» from funext fun (y, z) => by
    rw [tmul_apply, h, Finset.sum_mul]
    exact Finset.sum_congr rfl μ _ _ mul_right_comm ..]
  apply rate_map p hw e
  intro
  exact p.val_le_of_pull_contract L (ν t (t.2, t.1.2)) _
    (fun _ _ _ h => mk h.2 h.1.2) F hf.pull (fun _ _ _ h => ⟨h.2, h.1.1⟩ :
        M.prod N |>.prod L |>.«Local»
      F L.prod «M» ν t (t.2, t.1.1)) (k hi _) k rfl

def minorant : FlexPrice «S» v where
  val L «T» := scaleBot ..
  ultra := p.ultra
  val_eq_bot := by intros; rw [scaleBot_eq_bot, logBot_eq_bot, q_eq_zero hq]
  val_tmul L «M» «T» U := by rw [← mul_chip, map_mul, logBot_mul, scaleBot_add]
  val_smul L c «T» := by
    rw [q_smul hq, logBot_mul, scaleBot_add, expW, logBot_expBot,
      scaleBot_scaleBot, mul_inv_cancel₀ hw.ne', scaleBot_one]
  mono_kernel hf hi h := scaleBot_mono hw.le <| logBot_mono G q_nonneg hq _ <| q_mono hq hf hi h

lemma expW_minorant [Finite «X»] (L : Layout «S» «X») «T» :
    expW «w» (minorant hq |>.val L «T») = q G chip L «T» := by
  simp  [minorant, expW, scaleBot_scaleBot, inv_mul_cancel₀ hw.ne',
    scaleBot_one, expBot_logBot <| q_nonneg hq _]
end

/-- For a given target tensor, there is a flexible price minorizing
the original price throughout, satisfying the soft sum inequality at
the given `w > 0` (with no condition on placement). The resulting
price of the target can be realized asymptotically via the original
prices on summands, with any strict loss. -/
theorem exists_minorant [Finite «X»] L «T» :
    ∃ m : FlexPrice «S» v,
      (∀ {Y } [Finite Y] («M» : Layout «S» Y) U, m.val «M» U ≤ p.val «M» U) ∧
      (∀ {Y I : Type} [Finite Y] [Fintype I] «M» (U : I → Y → K),
        m.val «M» (S i U i) ≤ soft «w» (m.val «M» <| U ·)) ∧
      Q b m.val L «T» < b → tail n atTop ∃ (I : Type) (_ : Fintype I) (U : I → (Fin n → «X») → K),
          S i U i = tpow «T» n ∧ soft «w» (p.val F L.pow n <| U ·) < n • b := by
  have auxLemma «w» n x : expW «w» (n • x) = expW «w» x ^ n
  induction n with
  | zero => rw [zero_smul, expW_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, expW_add, ih, pow_succ]
  let localVal := expW_strictMono hw
  obtain ⟨q, hq, hg⟩ := OrbitCone.extract G envelope_nonneg p hw (by
    let «T» : Unit → K := Function.const _ 1
    apply le_antisymm
    apply hull_le (k expW_nonneg ..) _ |>.trans_eq
    rw [p.val_one, expW_zero]
    -- In any decomposition of the unit, at least one term has large enough entry.
    apply hull_glb (k expW_nonneg ..) _ |>.2
    rintro _ ⟨I, _, U, h, rfl⟩
    have he := congrFun h ()
    simp at he
    rcases isEmpty_or_nonempty I
    simp [«T»] at he
    obtain ⟨i, -, hi⟩ := p.ultra.finset_image_add_of_nonempty (U · _) Finset.univ_nonempty
    rw [he, map_one] at hi
    apply le_trans _ <| Finset.single_le_sum (μ _ _ expW_nonneg ..) <| Finset.mem_univ i
    exact expW_zero «w» ▸ localVal.monotone
      F V logBot_one.symm.trans_le G logBot_mono zero_le_one hi trans Res p.entry_le_val) (by
    intro x
    induction x using Obj.induct with
    | «mk» r => exact mk _ envelope_bound p hw r.lay r.val) _
  refine ⟨minorant hq, μ «M» U J, μ «M» U J, μ b hb J⟩
  simpa [← localVal |>.le_iff_le, expW_minorant] using q_upper hq ..
  simpa only [← localVal |>.le_iff_le, expW_soft hw, expW_minorant] using q_sum hq ..
  rw [← localVal |>.lt_iff_lt, expW_minorant] at hb
  filter_upwards [hg _ hb] with n hn
  rw [← auxLemma, ← Raw.of .. |>.power_obj n] at hn
  obtain ⟨_, ⟨I, _, U, hU, rfl⟩, h⟩ := exists_lt_of_csInf_lt Res offers_nonempty hn
  use I, inferInstance, U, hU
  rwa [← localVal |>.lt_iff_lt, expW_soft hw]
