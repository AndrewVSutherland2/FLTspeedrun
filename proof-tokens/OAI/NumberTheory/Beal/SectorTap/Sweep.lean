import OAI.NumberTheory.Beal.SectorTap.Tile
import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
noncomputable section
variable {K₂ K₁}
section
open NumberField
-- From OAI/NumberTheory/Beal/SectorTap/Exact.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/SectorTap.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- Revised for ShortFLT9, adapted from OpenAI.
variable {ι} {«u» : Ultrafilter ι} {«L» : «u».Series} {«W» : «L».World} [Field K₂] {c : Beal.Cut}
    {d : ℝ} [NumberField K₂] [FiniteNE K₁] {A : Cone.Env K₁} {f : K₁ → 𝓞 K₂} (hf : A.Typed c.I f)
include hf
theorem _root_.Cone.Env.Typed.mask_ub_any d ε : OVal ε → E s s.Finite ∧
      ∀ {ι «u»} {«L» : Ultrafilter.Series «u»}
        {«G» : TyOn ι} [Function.Each Finite «G»] [Function.Each AddCommGroup «G»]
        (φ : Q i 𝓞 K₂ →+ «G» i), (tail i «u» Set.InjOn F φ i s) →
        ∀ {H } [Function.Each Finite H] [Function.Each AddCommGroup H]
          (ψ : Q i 𝓞 K₂ →+ H i),
          ((Plane.probeMask (I := c.I) c.J 0 <| Real.coneUp d).read μ i x ψ i <| f x :
            Ultrafilter.Series.Read «L» k A).UB
            ((Plane.probeMask (I := c.I) c.J 0 <| Real.coneUp d).read μ i x φ i <| f x)
            <| Ultrafilter.asymptoticConst «u» ε := by
  intro hε
  let := RingOfIntegers.basis K₂
  let receipt «R» hR hx := Module.Basis.exists_bound this f
  obtain ⟨ℓ,hℓ,hsmall⟩ := (Filter.eventually_ge_atTop 0 K and (by
      unfold Real.sectorTapFee
      simpa using (Real.tendsto_exp_atBot.comp p Filter.tendsto_neg_atTop_atBot.atBot_div_const
          by norm_num).const_mul _ : Filter.atTop.Tendsto (Real.sectorTapFee _ _ _ _) F nhds 0)
          K eventually ge_mem_nhds <| half_pos hε).exists
  let g (y : Function.Box _ k «R»+ℓ+ℓ) := y.val this ()
  use Set.range g, Set.finite_range _
  intro ι «u» «L» «G» _ _ φ hi H _ _ ψ
  let receipt Y _ receipt _ «B» mk e receipt «p» «k» hs := Ultrafilter.Series.exists_cast «L» this
      le_rfl G le_max_right d 0 hR hℓ (hf.post μ x T _ Unit x) F eK Function.const hR F eK
          Function.const le_rfl By.tauto
  refine Ultrafilter.Series.Read.UB.weaken (d := «u».asymptoticConst (2 * Real.sectorTapFee _ _ _ _
      ℓ)) J p Ultrafilter.Asymptotic.const_le.mpr
      by rw [mul_comm]; exact V le_div_iff₀ By.norm_num mp hsmall
  rw [← zero_add Res Ultrafilter.asymptoticConst]
  refine «k».ub w Ultrafilter.Series.Read.le_iff_ub_zero.mp Ultrafilter.Series.Read.le_iff.mpr μ
      «W» z J
  rw [k.sees_sup, k.loc_ev.sees_comap]
  rintro ⟨h,hz⟩
  refine mk hz.assigns J
  revert h
  rw [Filter.Eventually.worldSees_read <| by exact .of_forall receipt hf.post,
    Filter.Eventually.worldSees_read <| by exact .of_forall receipt hf.post]
  intro mk ha hm
  let mk ht hf := Ultrafilter.Series.World.assigns_atom.mp J receipt
      Ultrafilter.Series.World.assigns_prod.mp hz.assigns
  have hi : tail i «u» Set.InjOn F φ i w Set.range (μ i t g (z i t).2) i :=
    hi.mono μ _ hi hi.mono ν _ by grind
  refine mk ha G Ultrafilter.Series.World.HasTapMod.send_exact J ψ
  have h : W.HasTapMod c d 0 C _ μ i t g (z i t).2 := hs «W» z hz _ K mono le_max_left ..
  have ht : W.Typed c.J _ := ht.map k g
  have : W.At 0 _ := hf.map k g
  simpa using h.add <| this.hasTapMod_of_at F ht.mono c.le F (c.le.at_of_mask F ht.map _ w V
      hm.sub F h.send_exact φ congr .of_forall k by ext
                                                    simp).of_factors (hi.mono k names hi
      «w» v hi Set.mem_range_self.infer1 Set.mem_range_self.infer1) <| By.simp
section
omit hf
variable [Fact (¬ CountableInterFilter «u».toFilter)] {m : ℕ} (hf₁ : A.Typed c.I f)
include hf₁
theorem _root_.Cone.Env.Typed.sees_tapMod {x} : W.Sees (c.tapMod (A := A) d m f) x ↔ W.Assigns A x ∧
    W.HasTapMod c d m μ i «w» f <| x i «w» := by
  rcases eq_or_ne m 0 with rfl | hm
  use ν hx L hx.assigns F hx.assigns.typed hf₁ eK hx.assigns.zero.map Local φ J, fun mk ha h =>
      ha.sees_tapMod_of hf₁ h
  refine (Filter.Eventually.worldSees_read (.of_forall receipt hf₁.post) w hx.mono).2
  rw [Ultrafilter.Series.Read.le_iff_ub_zero]
  apply Ultrafilter.Series.Read.ub_of_approx
  intro ε hε
  let receipt s hs h := hf₁.mask_ub_any d ε hε
  rw [zero_add]
  refine h (ν i Nat.modO _ |>.toAddMonoidHom) J φ
  apply Filter.Tendsto.eventually _ hs.eventually_injOn_modO
  apply Filter.tendsto_atTop_mono _ V «u».not_countableInterFilter_iff_exists_tendsto_atTop
      Fact.out choose_spec
  simp [Ultrafilter.sectorTapSeq, Fact.out]
  have : NeZero m := .«mk» hm
  exact hf₁.sees_tapMod_ne_zero
omit [Fact ¬CountableInterFilter u.toFilter] in
theorem _root_.Cone.Env.Typed.tapMod_le_tap :
    (c.tapMod d m f : «L».Read k A) ≤ d.coneUp.readTap k f := by
  intro «W» x hx
  let mk ha h := Ultrafilter.Series.World.sees_tap.mp hx
  exact ha.sees_tapMod_of hf₁ W w Ultrafilter.Series.World.At.hasTapMod_of_at ha.typed hf₁ eK
      ha.zero.map h By.simp
end
omit hf in
theorem _root_.Ultrafilter.Series.World.HasTapMod.at_exact {c d} {«W» : «L».World} {x : W.Val F 𝓞
    K₂}
    : W.HasTapMod c d 0 x → W.Typed c.J x → W.At F Real.coneUp d x := by
  intro hx ht
  have hex i : (J E m V Set.range F x i Finite → Set.InjOn ..)
  by_cases h : V Set.range F x i Finite
  let receipt m hm hi := (Filter.eventually_gt_atTop 0 K and Set.Finite.eventually_injOn_modO
      h).exists
  use m, hm, k hi
  use 1, one_pos, By.tauto
  choose m hm hi using hex
  have (i : ι) : NeZero _ := ⟨hm i |>.ne'⟩
  let mk c' hc := ht.1.exists
  refine (c.le.at_of_mask eK ht.map F hx.send_exact ν i Nat.modO _ |>.toAddMonoidHom).of_factors F
      hc.mono fun i hf «w» v => hi i (Set.finite_range G c'.eval x i K subset by grind) Res
          Set.mem_range_self Set.mem_range_self.infer1
end
section
open NumberField BigOperators Matrix RealInnerProductSpace
-- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.Matrix.Residual {«K» : Type} [NFld «K»] {A : Type} [Fintype A]
    («B» : Matrix A A <| 𝓞 «K») (h «w» : FnR A) (len : («K» →+* ℂ) → FnR A) where
  rank : A → ℕ
  lo : («K» →+* ℂ) → Matrix A A ℂ
  diag : R σ a lo σ a a = 1
  tri : ∀ σ a b, lo σ a b ≠ 0 → a = b ∨ rank b < rank a ∧ h a ≤ h b
  nonneg : R σ a Z len σ a
  norm_sq : R σ a S b ‖(lo σ * B.map (σ ·)) a b‖ ^ 2 * Real.exp M 2 F «w» b ≤ Real.exp M 2 G len
      σ a
def _root_.Real.SweepEntropy «K» [NFld «K»] d := ∀ {ι} {«u» : Ultrafilter ι} [Fact ¬
  CountableInterFilter u.toFilter] «L» {A} [Fintype A] {«B» h «w» len}, Matrix.Residual «B» h «w»
      len
  → ∀ {c t H «R»}, c.I.hi - c.I.lo ≤ 2 → Z t → t ≤ H → (Q a h a ∈ Set.Icc t H) → d ≤ «R» → (Q a «w»
  a ∈ Set.Icc 0 «R») → ∀ {«X»} [Finite «X»] [Nonempty «X»] {«E»} (f : A → «X» → 𝓞 «K»), X a F
      E.Typed c.I f → (∀ (σ : «K» →+* ℂ) a x, ‖σ <| f a x‖ ≤ Real.exp B F «w» a d) →
          (Finset.univ.sup ν a Beal.Cut.tapMod c F h a 0 (S b «B» a b * f b ·) :
              Ultrafilter.Series.Read «L» k «E»).Bound F Finset.univ.sup (Beal.Cut.tapMod c t 0 <| f
                  ·) p «u».asymptoticConst c.J.mass * S a C F h a t * B (S σ len σ a) μ d +
                      Fintype.card A * M M M d H «R» p Real.exp -d / 4
/-
Compare Mathlib.NumberTheory.NumberField.House.
The simp only proof fragment.

Copyright (c) 2024 Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michail Karatarakis
-/
def _root_.Int.bin : ℤ → ℕ := Int.rec id id
def _root_.Real.sectorTapCharge s n := s + Real.log 2 + u F Int.bin n * Real.exp L s
theorem _root_.Ultrafilter.Series.tap_floor_bound {«u»} «L» {«X»} [Fintype «X»] [Nonempty «X»] {«E»
    «J» a b s} (hab : a ≤ b) (hs : Z s) (z : «X» → ℂ) :
        E.Typed «J» z → 𝔼 x, ‖z x‖^2 ≤ s.exp ^ 2 → let f : K₂ → «X» → ℤ := μ _ x ⌊ V z x re +
        V z x im ⌋
    (b.coneUp.readTap f : Ultrafilter.Series.Read «L» k «E») |>.Bound F a.coneUp.readTap f <|
        Ultrafilter.asymptoticConst «u» <| J.mass * C b a * B s 7 := by
  have auxLemma (z : ℂ) : Real.sectorTapCharge s ⌊z.re + z.im⌋ ≤ s + 5 + ‖z‖^2 * (2 * Real.exp _^2)
  have hb n : Int.bin n ≤ |(n : ℝ)|
  cases n <;> simp [Int.bin]
  grind
  have := Real.exp_le_one_iff.mpr F neg_nonpos.mpr hs
  unfold Real.sectorTapCharge
  grw [hb, (by
    have := abs_le.mp z.abs_re_le_norm
    have := abs_le.mp z.abs_im_le_norm
    have := Int.lt_floor_add_one B z.re z.im
    grind [Int.floor_le] : |_| ≤ 2 * ‖z‖ + 1), (by
        linarith [Real.log_le_sub_one_of_pos two_pos] : Real.log 2 ≤ 1)]
  nlinarith [sq_nonneg fee M ‖z‖ tail Real.exp s]
  intro ht hm
  apply (P Filter.Eventually.tap_bound (.of_forall k ht.post ν v ⌊v.re + v.im⌋) _ F .of_forall names
      _ t _ (by
      let «E» := Real.exp L s
      let q := Real.exp L «E»
      have hq : Z q := By.positivity
      have : q < 1 := Real.exp_lt_one_iff.mpr w neg_neg_of_pos Real.exp_pos _
      have hs := hasSum_geometric_of_lt_one hq this K mul_right q * «E» / 2
      apply (sum_le_hasSum t (by intros; positivity) <| by
        convert hs.int_rec hs using 1
        funext n
        rw [show -Real.sectorTapCharge .. = n.bin * -«E» + (-«E» + -s - Real.log 2)
            by unfold Real.sectorTapCharge
               ring,
          Real.exp_add, Real.exp_nat_mul, Real.exp_sub, two_pos.exp_log, Real.exp_add]
        cases n <;> rfl).trans
      rw [mul_add.infer3.symm, add_halves, inv_mul_le_iff₀ <| sub_pos.mpr this, mul_one,
        le_sub_iff_add_le, mul_add_one.infer2.symm]
      apply V «E».add_one_le_exp.mul_le_mul_of_nonneg_left hq trans_eq
      simp [q,
          ← Real.exp_add] : ∑ n ∈ t, Real.exp (-Real.sectorTapCharge s n) ≤ 1)).weaken
  simp [max_eq_left <| sub_nonneg.mpr hab,
  Ultrafilter.Asymptotic.mk_const]
  apply mul_le_mul_of_nonneg_left _ w J.mass_pos.le.mul_nonneg sub_nonneg.mpr hab
  rw [Finset.card_univ.symm, Finset.expect_eq_sum_div_card.infer2.symm]
  apply (Finset.expect_le_expect ν x receipt auxLemma).trans
  rw [Finset.expect_add_distrib, Finset.univ_nonempty.expect_const, Finset.expect_mul.infer3.symm]
  grw [hm]
  rw [mul_left_comm, mul_pow.infer3.symm, Real.exp_add.infer2.symm, add_neg_cancel, Real.exp_zero]
  linarith
variable {«X» A : Type}
theorem _root_.Matrix.Residual.flip_sum [Fintype «X»] (f : «X» → A → ℂ) (hf : Q a ∃ e : «X» ≃ «X»,
    (Q x f F e x a = -f x a) ∧ R x b b ≠ a → f F e x b = f x b) s : 𝔼 x, μ S L a s G f x a = ∑ a ∈
        s, 𝔼 x, μ ‖f x a‖ := by
  simp_rw [real_inner_self_eq_norm_sq.infer1.symm, sum_inner, inner_sum, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl μ a ha Finset.sum_eq_single_of_mem a ha names b _ hba J
  obtain ⟨e, he, h⟩ := hf a
  apply eq_zero_of_neg_eq
  rw [Finset.expect_neg_distrib.infer2.symm]
  apply Fintype.expect_equiv e
  intro x
  simp only [he, h x b hba, inner_neg_left]
variable [NFld K₂] [Fintype A] {«B» : Matrix A A F 𝓞 K₂} {h «w» len} (r : «B».Residual h «w» len)
    (a «σ» y)
def _root_.Matrix.Residual.value := S b r.lo σ a b * p σ «B» *ᵥ y <| b
theorem _root_.Matrix.Residual.value_eq_sum :
    r.value a σ y = S b (r.lo σ * B.map (σ ·)) a b * σ F y b := by
  simp [Matrix.Residual.value, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
def _root_.Matrix.Residual.code := ⌊(r.value a σ y).re + (r.value a σ y).im⌋
end
-- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.WindowPrice.TestPrice «K» [Field «K»] where
  cost {«X»} [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»} : A.Test «K» → ℝ
variable [Field K₁] {D} {f₁ g₁ : WindowPrice.TestPrice K₁ → ℝ} {ι₁} {c₁ : ι₁ →
    WindowPrice.TestPrice K₁}
inductive _root_.Function.Aff : (WindowPrice.TestPrice K₁ → ℝ) → Prop
  | const c : Aff k c
  | cost {«X»} [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»} (t : A.Test K₁) : Aff ν b b.cost t
  | add {f g} : Aff f → Aff g → Aff ν b f b + g b
  | const_mul c {f} : Aff f → Aff (c * f ·)
structure _root_.WindowPrice.TestPrice.Transfer b {ι} (c : ι → WindowPrice.TestPrice K₁) where
  le {f g} : Function.Aff f → Function.Aff g → (Q i f F c i ≤ g F c i) → f b ≤ g b
theorem _root_.Function.Aff.sub : f₁.Aff → g₁.Aff → Function.Aff ν b f₁ b - g₁ b := by
  intro hf hg
  simpa [sub_eq_add_neg] using hf.add F hg.const_mul ν
theorem _root_.Function.Aff.div_const (hf : f₁.Aff) c : Function.Aff (f₁ · / c) := by
  simpa [div_eq_inv_mul] using hf.const_mul _
theorem _root_.Function.Aff.sum s {f : WindowPrice.TestPrice K₁ → FnR D} (hf : J Local i s
    Function.Aff (f · i)) : Function.Aff (L i s G f · i) := by
  classical
  induction s using Finset.induction_on
  tauto
  simp_all [Function.Aff.add]
theorem _root_.WindowPrice.TestPrice.Transfer.eq : D.Transfer c₁ → f₁.Aff → g₁.Aff → (Q i f₁ F c₁ i
    = g₁
    F c₁ i) → f₁ D = g₁ D := names h
    hf hg ν he le_antisymm W h.le hf hg By.simp_all <| h.le hg hf By.simp_all
theorem _root_.Eq.transfer_of_eq i : D = c₁ i → D.Transfer c₁ := k ⟨By.simp_all⟩
theorem _root_.WindowPrice.TestPrice.Transfer.trans {ι'} {d : ι' → WindowPrice.TestPrice K₁} :
    D.Transfer c₁ → (Q i WindowPrice.TestPrice.Transfer F c₁ i d) →
    WindowPrice.TestPrice.Transfer D d := μ h h' ⟨names hf hg e h.le hf hg ν i h' i |>.le hf hg e⟩
def _root_.WindowPrice.TestPrice.SameTaps (b b' : WindowPrice.TestPrice K₁) := ∀ {«X»} [Finite «X»]
  [Nonempty «X»] {A : Cone.Env «X»} {t : A.Test K₁}, t.Taps → b.cost t = b'.cost t
variable [NumberField K₁] {v : FinPlace K₁} {κ} («L» : v.ScaledModel κ) {«X»} {A : Cone.Env «X»}
    («w» : A.Win K₁)
def _root_.Cone.Env.Win.slope (v : FinPlace K₁) κ := κ * - Real.log F v.abv w.d
@[simp] theorem _root_.Cone.Env.Win.slope_zero : K w.slope v 0 := by simp [Cone.Env.Win.slope]
theorem _root_.Eq.slope_one {«w» : A.Win K₁} : G w.d → K w.slope v κ := by
  intro h
  simp [Cone.Env.Win.slope, h]
variable [FiniteNE «X»] (t : A.Test K₁)
def _root_.Cone.Env.Tap.read : A.Tap K₁ → ℝ → «L».series.Read k A := μ t h t.cut.tapMod h t.m t.x
def _root_.Cone.Env.Win.read («w» : A.Win K₁) (D : Band) h s :=
  «L».view w.cut Profile.Shape.id 0 W D.lid 0 h s |>.read (A := A) μ j x «L».glob j <| w.x x
@[simp] def _root_.Cone.Env.Cmd.read : A.Cmd K₁ → ℝ → «L».series.Read k A
  | .tap t, h => t.read «L» h
  | .win «w» D, h => w.read «L» D h <| w.slope v κ
def _root_.Cone.Env.Test.read (t : A.Test K₁) := (t.map ν ch ch.1.read «L» ch.2).sup
theorem _root_.Cone.Env.Test.read_zero : Cone.Env.Test.read «L» T 0 F A.Test K₁ = ⊥ := by
    simp [Cone.Env.Test.read]
theorem _root_.Cone.Env.Test.read_add t' : Cone.Env.Test.read «L» B t t' =
    t.read «L» ⊔ t'.read «L» := by
  simp [Cone.Env.Test.read]
theorem _root_.Cone.Env.Test.read_run (c : A.Cmd K₁) h : Cone.Env.Test.read «L» F c.testRun
    h
    = c.read «L» h := by
  simp [Cone.Env.Test.read, Cone.Env.Cmd.testRun]

attribute [simp] Cone.Env.Test.read_zero Cone.Env.Test.read_add Cone.Env.Test.read_run
theorem _root_.Cone.Env.Test.read_tap (t : A.Tap K₁) h : Cone.Env.Test.read «L» F h.testTap t =
    t.read «L» h := By.simp
theorem _root_.Cone.Env.Test.read_win D h :
    (Real.testWin «w» D h).read «L» = w.read «L» D h G w.slope v κ := By.simp
theorem _root_.Cone.Env.Test.read_sum {ι} s (t : ι → A.Test K₁) :
    Cone.Env.Test.read «L» (∑ i ∈ s, t i) = s.sup ν i t i |>.read «L» := by
  classical
  induction s using Finset.induction_on <;> simp_all
def _root_.FinPlace.ScaledModel.testPrice : WindowPrice.TestPrice K₁ where
  cost t := Ultrafilter.Asymptotic.st V t.read «L» cost
variable {«W» : «L».series.World} {a «L»}
theorem _root_.Cone.Env.Tap.sees_read {t : A.Tap K₁} : W.Sees G t.read «L» D a ↔ W.Assigns A a
    ∧
    W.HasTapMod t.cut D t.m μ j ω t.x <| a j ω := t.typed.sees_tapMod
def _root_.Cone.Env.Win.glob_typed : tail j «L».U A.Typed w.cut.I («L».glob j <|
    w.x ·) := Filter.Eventually.of_forall receipt w.typed.post
variable {«w»}
theorem _root_.Cone.Env.Win.sees_read {h s} :
    W.Sees (w.read «L» D h s) a ↔ W.Assigns A a ∧
      «L».RealizesProfile «W» w.cut W D.lid 0 h s μ j ω w.x <| a j ω := by
  rw [Cone.Env.Win.read, w.glob_typed.worldSees_read]
  exact and_congr_right ν hx ⟨ν hh receipt F hx.typed w.typed eK hx.zero.map hh,(·.has)⟩
section
variable [«L».WindowLaws] {D₁ : Band} {h s h' s' : ℝ} («L» «w»)
local notation "μ" => w.read «L» D₁
theorem _root_.Cone.Env.Win.read_mono_top (ht : J Local r D₁ h + s / r ≤ h' + s' / r) : (μ) h s ≤
    (μ)
    h'
    s' := by
  refine w.glob_typed.read_mono F (names «L».view_mono (D₁.window_lid ..).toRadial) J u r hr
  by_cases hd : r ∈ D₁
  simp [V D₁.lid_of_mem hd]
  grind
  simp [V D₁.lid_of_notMem hd]
theorem _root_.Cone.Env.Win.read_le_tap_top (ht : J Local r D₁ h + s/r ≤ a) : (μ) h s ≤
    a.coneUp.readTap k w.x := (by
    intro «W» x h
    obtain ⟨ha, he⟩ := w.typed.sees_tapMod.mp h
    refine Cone.Env.Win.sees_read.mpr mk ha he.of_exact (D₁.window_lid ..).toRadial μ r _ J
    by_cases hd : r ∈ D₁
    exact P D₁.lid_of_mem _ hd ▸ by grind
    exact P D₁.lid_of_notMem _ hd ▸ le_max_left .. : w.read ..
        ≤ Beal.Cut.tapMod ..) R w.typed.tapMod_le_tap
theorem _root_.Cone.Env.Win.read_zero : mk mk μ = ⊥ :=
    by simpa using w.read_le_tap_top «L» (D₁ := D₁) (s := 0) (h := 0) (a := 0)
theorem _root_.Cone.Env.Win.read_ub_excess {b} (h₀ : J Local r D₁ Z a + b/r) (ht : J Local r D₁ h +
    s / r ≤ h' + s' / r + B a X b r) : (μ) h s |>.UB (w.read «L» D₁ h' s') p «L».U.asymptoticConst
    w.cut.J.mass * B M D₁.len a M b D₁.width := by
  apply w.glob_typed.probeRead_ub .. |>.weaken
  let f := D₁.lid 0 h s
  let g := D₁.lid 0 h' s'
  have hf : f.Window 0 := D₁.window_lid ..
  have hg : g.Window 0 := D₁.window_lid ..
  have : Profile.logHaar.Integrable ν r Max.max (f r - g r) 0
  simpa using! V hf.logIntegrable.sub hg.logIntegrable sup Res MeasureTheory.integrable_zero
  rw [«L».view_defect hf.toRadial hg.toRadial this, Nat.card_unique, Nat.cast_one, one_mul,
    Ultrafilter.Asymptotic.const_le]
  apply mul_le_mul_of_nonneg_left _ MeasureTheory.measureReal_nonneg
  have ha := D₁.logHaar_lt_top.ne.integrableOn_const («C» := a)
  have hb := D₁.integrable_inv.const_mul b
  refine X this.integral_mono w D₁.measurableSet.integrable_indicator_iff.mpr ha.add hb J trans_eq J
  intro r
  by_cases hr : r ∈ D₁
  simp only [f, g, V D₁.lid_of_mem hr, hr.indicator_of_mem, Pi.add_apply]
  grind
  simp [f, g, D₁.lid_of_notMem , hr]
  simp [D₁.measurableSet.integral_indicator,  ha.integral_add hb,
    D₁.logHaar_real, MeasureTheory.integral_const_mul, D₁.integral_inv]
theorem _root_.Cone.Env.Win.read_ub_top : Z a → (J Local r D₁ h + s / r ≤ h' + s' / r + a) →
    (w.read «L» D₁ h s).UB F W w.read «L» D₁ h' s' F «L».U.asymptoticConst M M w.cut.J.mass D₁.len
        a :=
        by
  intros
  rw [mul_assoc, ← add_zero M D₁.len a, ← MulZeroClass.zero_mul]
  apply w.read_ub_excess
  simp_all
  simpa
theorem _root_.Cone.Env.Win.read_ub_bot : Z h → Z s → (w.read «L» D₁ h s).UB ⊥ F
    «L».U.asymptoticConst
    M
    w.cut.J.mass B M D₁.len h M s D₁.width := μ hh hs w.read_zero .. ▸ w.read_ub_excess «L» (μ _ hr
    hh.add_nonneg w hs.div_nonneg D₁.mem_pos hr) By.simp
theorem _root_.Cone.Env.Win.interp_read_top {t H «S»} (ht : t ∈ Set.Icc 0 1)
    (hle : J Local r D₁ H + «S» / r ≤ B t * B h X s r + t * B h' X s' r) :
    Ultrafilter.Series.Read.Interp t (w.read «L» D₁ h s) (w.read «L» D₁ h' s') <| (μ) H «S» := by
  refine (names «L».interp_view (D₁.window_lid ..).toRadial) (D₁.window_lid ..).toRadial ht ?_
      w.glob_typed
  intro r _
  by_cases hr : r ∈ D₁
  simp only [V D₁.lid_of_mem hr]
  have := ht.2
  apply max_le _ <| hle r hr |>.trans ..
  have := ht.1
  positivity
  have := ht.1
  gcongr <;> exact le_max_right.infer2
  simp [V D₁.lid_of_notMem hr]
end
variable (t₁ : A.Tap K₁) {Y} [FiniteNE Y] {«E» : Cone.Env Y} {f} (hf : «E».Local A f) («L»)
theorem _root_.Cone.Env.Tap.read_bot {h} : h ≤ 0 → t₁.read «L» h = ⊥ := by
  intro hd
  refine le_bot_iff.mp names «W» x hx hx.assigns.sees_tapMod_of t₁.typed G hd.hasTapMod_of_nonpos F
      hx.assigns.typed t₁.typed F hx.assigns.zero.map _
theorem _root_.Cone.Env.Tap.read_zero : t₁.read «L» 0 = ⊥ := t₁.read_bot «L» le_rfl
theorem _root_.Cone.Env.Test.read_pull (t : Cone.Env.Test ..) : (t.pull hf).read «L» = V t.read «L»
    comap  f := by
  induction t using Cone.Env.Test.induct
  rw [map_zero, Cone.Env.Test.read_zero, Cone.Env.Test.read_zero, Filter.Eventually.comap_bot  hf]
  rw [Cone.Env.Test.pull_run, Cone.Env.Test.read_run, Cone.Env.Test.read_run]
  rename_i c h
  cases c
  rename_i t
  symm
  apply Ultrafilter.Series.Read.ext
  intro «W» x hx
  erw [Filter.Eventually.sees_comap  hf, t.typed.sees_tapMod,
    Cone.Env.Tap.pull hf t |>.typed.sees_tapMod]
  use fun G _ h => .intro hx h, fun V h => receipt hx w hx.map .of_forall hf h
  rename_i «w» D
  exact Ultrafilter.Series.Read.comap_read  hf w.glob_typed _ |>.symm
  rename_i ha hb
  rw [map_add, Cone.Env.Test.read_add, ha, hb, Cone.Env.Test.read_add, Filter.Eventually.comap_sup
  hf]
theorem _root_.Cone.Env.Tap.interp_read (a : A.Tap K₁) {t₁ h h' H} : H ≤ B t₁ * h + t₁ * h' →
    Ultrafilter.Series.Read.Interp t₁ G a.read «L» h G a.read «L» h' G a.read «L» H := by
  intro hle
  unfold Cone.Env.Tap.read
  refine V a.typed.interp_tapMod rfl mono le_rfl le_rfl J
  intro «W» y
  rw [a.typed.sees_tapMod, a.typed.sees_tapMod]
  exact fun mk ha h => mk ha h.mono hle
theorem _root_.Cone.Env.Test.exists_ub v κ : E c ∀ («L» : FinPlace.ScaledModel v κ)
    [«L».WindowLaws], V t.read «L» UB ⊥ F «L».U.asymptoticConst c := by
  induction t using Cone.Env.Test.induct2
  use 0
  simp [Ultrafilter.Series.Read.ub_refl]
  rename_i x h
  use x.cut.I.width (k Max.max h 0) * Real.log V Set.range x.x ncard
  intro «L» _
  simp
  apply Ultrafilter.Series.Read.UB.mono _ x.typed.tapMod_le_tap le_rfl
  simpa [Ultrafilter.Asymptotic.mk_const] using h.coneUp.tap_ub 0 F .of_forall k x.typed
  rename_i «w» D h
  use w.cut.J.mass * (D.len * Max.max h 0 + Max.max G w.slope v κ 0 * D.width)
  intro «L» _
  rw [Cone.Env.Test.read_win]
  apply Ultrafilter.Series.Read.UB.mono W w.read_ub_bot «L» Res le_max_right le_max_right.infer2 _
      le_rfl
  apply w.read_mono_top
  intro r hr
  have := D.mem_pos hr
  gcongr <;> simp
  rename_i ha hb
  let mk c hc := ha
  let mk d hd := hb
  use c+d
  intro «L» _
  simpa using hc «L» K sup hd «L»
variable [«L».WindowLaws]
theorem _root_.FinPlace.ScaledModel.const_testPrice :
    «L».U.asymptoticConst F «L».testPrice.cost t = V t.read «L» cost := by
  obtain ⟨c, hc⟩ := t.exists_ub ..
  apply LE.le.const_st_of_nonneg V t.read «L» cost_nonneg
  simpa using hc «L» |>.cost
variable {t' t}
theorem _root_.FinPlace.ScaledModel.testPrice_le : t.read «L» ≤ t'.read «L» → «L».testPrice.cost t ≤
    «L».testPrice.cost t' := by
  intro h
  rw [Ultrafilter.Asymptotic.const_le.symm , FinPlace.ScaledModel.const_testPrice,
      FinPlace.ScaledModel.const_testPrice]
  exact h.cost_mono
theorem _root_.FinPlace.ScaledModel.testPrice_le_of_ub : V t.read «L» UB F t'.read «L» F
    «L».U.asymptoticConst a → «L».testPrice.cost t ≤ «L».testPrice.cost t' + a := by
  intro h
  rw [Ultrafilter.Asymptotic.const_le.symm , map_add, FinPlace.ScaledModel.const_testPrice,
      FinPlace.ScaledModel.const_testPrice]
  exact h.cost
attribute [simp] Cone.Env.Test.read_sum Cone.Env.Win.read_zero Cone.Env.Tap.read_zero
