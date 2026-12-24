import OAI.NumberTheory.Beal.SectorTap.Tile
import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
noncomputable section
section
open NumberField

-- From OAI/NumberTheory/Beal/SectorTap/Exact.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/SectorTap.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

-- Revised for ShortFLT9, adapted from OpenAI.

-- Decode in a shadowed setting: x is the signal, y the box variable.

variable {ι} {«u» : Ultrafilter ι} {«L» : «u».Series} {«W» : L.World} {«K»} [Field «K»] {c :
    Beal.Cut} {d : ℝ} [NumberField «K»] {«X»} [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»} {f :
        «X»
    → 𝓞 «K»} (hf : A.Typed c.I f)
include hf
theorem _root_.Cone.Env.Typed.mask_ub_any d ε : OVal ε → E s s.Finite ∧
      ∀ {ι «u» } {L : Ultrafilter.Series «u»}
        {«G» : ι → Type} [Function.Each Finite «G»] [Function.Each AddCommGroup «G»]
        (φ : Q i 𝓞 «K» →+ «G» i), (tail i «u» Set.InjOn F φ i s) →
        ∀ {H : ι → Type} [Function.Each Finite H] [Function.Each AddCommGroup H]
          (ψ : Q i 𝓞 «K» →+ H i),
          ((Plane.probeMask (I := c.I) c.J 0 <| Real.coneUp d).read μ i x ψ i
              <| f x :
            Ultrafilter.Series.Read L k A).UB
            ((Plane.probeMask (I := c.I) c.J 0 <| Real.coneUp d).read μ i x φ
                i <| f x)
            <| Ultrafilter.asymptoticConst «u» ε := by
  intro hε
  let := RingOfIntegers.basis «K»
  let receipt «R» hR hx := Module.Basis.exists_bound this f
  obtain ⟨ℓ,hℓ,hsmall⟩ := (Filter.eventually_ge_atTop 0 |>.and
    <| (by
      unfold Real.sectorTapFee
      simpa using (Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.atBot_div_const <|
          by norm_num).const_mul _ : Filter.atTop.Tendsto (Real.sectorTapFee _ _ _ _) F nhds 0)
          |>.eventually
      <| ge_mem_nhds <| half_pos hε).exists
  let g (y : Function.Box _ k «R»+ℓ+ℓ) := y.val this ()
  use Set.range g, Set.finite_range _
  intro ι «u» L «G» _ _ φ hi H _ _ ψ
  let receipt Y _ receipt _ «B» mk e receipt «p» «k» hs := Ultrafilter.Series.exists_cast
    L this le_rfl G le_max_right d 0 hR hℓ
    (hf.post μ x (_ : Unit)  x) G Function.const _ hR G Function.const _ le_rfl (by tauto)
  refine Ultrafilter.Series.Read.UB.weaken (d := «u».asymptoticConst (2 * Real.sectorTapFee _ _ _ _
      ℓ)) J <|
      Ultrafilter.Asymptotic.const_le.mpr
    <| by rw [mul_comm]; exact (le_div_iff₀ <| by norm_num).mp hsmall
  rw [← zero_add Res Ultrafilter.asymptoticConst]
  refine «k».ub w Ultrafilter.Series.Read.le_iff_ub_zero.mp Ultrafilter.Series.Read.le_iff.mpr μ
      «W» z J
  rw [k.sees_sup, k.loc_ev.sees_comap]
  rintro ⟨h,hz⟩
  refine mk hz.assigns J
  revert h
  rw [Filter.Eventually.worldSees_read <| by exact .of_forall k hf.post _,
    Filter.Eventually.worldSees_read <| by exact .of_forall k hf.post _]
  intro mk ha hm
  let mk ht hf := Ultrafilter.Series.World.assigns_atom.mp
      (Ultrafilter.Series.World.assigns_prod.mp hz.assigns).2
  have hi : tail i «u» Set.InjOn F φ i w Set.range (μ i t g (z i t).2) i :=
    hi.mono μ _ hi hi.mono ν _ by grind
  refine mk ha G Ultrafilter.Series.World.HasTapMod.send_exact J ψ
  have h : W.HasTapMod c d 0 <| (μ i t f <| «p» <| z i t) - μ i t g (z i
      t).2 := hs «W» z hz () |>.mono <| le_max_left ..
  have ht : W.Typed c.J _ := ht.map k g
  have hf : W.At 0 _ := hf.map k g
  simpa using h.add <| hf.hasTapMod_of_at F ht.mono c.le F (c.le.at_of_mask F ht.map _ w V
      hm.sub F h.send_exact φ congr .of_forall k by ext; simp).of_factors (hi.mono k names hi
      «w» v hi Res Set.mem_range_self Res Set.mem_range_self) <| by simp

section
omit hf
variable [Fact (¬ u.toFilter.CountableInterFilter)] {m : ℕ} (hf : A.Typed c.I f)
include hf
/-- Sector taps realize their semantics, including exact taps. -/
theorem _root_.Cone.Env.Typed.sees_tapMod {x } :
    W.Sees (c.tapMod (A := A) d m f) x ↔
      W.Assigns A x ∧ W.HasTapMod c d m μ i «w» f <| x i «w» := by
  rcases eq_or_ne m 0 with rfl | hm
  use ν hx ⟨hx.assigns, hx.assigns.typed hf,
    hx.assigns.zero.map _, μ φ _ J⟩, fun mk ha h => ha.sees_tapMod_of hf h
  refine Filter.Eventually.worldSees_read (.of_forall k hf.post _) F hx.mono J |>.2
  rw [Ultrafilter.Series.Read.le_iff_ub_zero]
  apply Ultrafilter.Series.Read.ub_of_approx
  intro ε hε
  let receipt s hs h := hf.mask_ub_any d ε hε
  rw [zero_add]
  refine h (ν i Nat.modO _ |>.toAddMonoidHom) J φ
  apply Filter.Tendsto.eventually _ hs.eventually_injOn_modO
  apply Filter.tendsto_atTop_mono _ V «u».not_countableInterFilter_iff_exists_tendsto_atTop
      Fact.out choose_spec
  simp [Ultrafilter.sectorTapSeq, Fact.out]
  have : NeZero m := .«mk» hm
  exact hf.sees_tapMod_ne_zero

omit [Fact (¬ u.toFilter.CountableInterFilter)] in
theorem _root_.Cone.Env.Typed.tapMod_le_tap :
    (c.tapMod d m f : L.Read k A) ≤ d.coneUp.readTap k f := by
  intro «W» x hx
  let mk ha h := Ultrafilter.Series.World.sees_tap.mp hx
  exact ha.sees_tapMod_of hf <| Ultrafilter.Series.World.At.hasTapMod_of_at F ha.typed hf F
      ha.zero.map _ h <| by simp

end
omit hf in
theorem _root_.Ultrafilter.Series.World.HasTapMod.at_exact {c d} {«W» : L.World} {x : W.Val F 𝓞 «K»}
    : W.HasTapMod c d 0 x → W.Typed c.J x → W.At F Real.coneUp d x := by
  intro hx ht
  have hex i : E m OVal m ∧
      (V Set.range F x i Finite → Set.InjOn ..)
  by_cases h : V Set.range F x i Finite
  let receipt m hm hi := (Filter.eventually_gt_atTop 0 |>.and <| Set.Finite.eventually_injOn_modO
      h).exists
  use m, hm, k hi
  use 1, one_pos, (by tauto)
  choose m hm hi using hex
  have (i : ι) : NeZero _ := ⟨hm i |>.ne'⟩
  let mk c' hc := ht.1.exists
  refine (c.le.at_of_mask F ht.map _ <| hx.send_exact ν i Nat.modO _
      |>.toAddMonoidHom).of_factors
    <| hc.mono μ i hf μ «w» v
    hi i (V Set.finite_range G c'.eval x i subset <| by grind) Res Set.mem_range_self Res
        Set.mem_range_self
end

section
open NumberField BigOperators Matrix Module RealInnerProductSpace

-- Revised for ShortFLT9, adapted from OpenAI.

/-- A residual length certificate. -/
structure _root_.Matrix.Residual {«K» : Type} [Field «K»] [NumberField «K»] {A : Type} [Fintype A]
    («B» : Matrix A A <| 𝓞 «K») (h «w» : A → ℝ) (len : («K» →+* ℂ) → A → ℝ) where
  /-- Specifies the earlier rows. -/
  rank : A → ℕ
  /-- Lower-triangular operations furnishing small residuals. -/
  lo : («K» →+* ℂ) → Matrix A A ℂ
  diag : Q σ Q a lo σ a a = 1
  tri : ∀ σ a b, lo σ a b ≠ 0 → a = b ∨ rank b < rank a ∧ h a ≤ h b
  nonneg : Q σ Q a Z len σ a
  norm_sq : Q σ Q a S b ‖(lo σ * B.map (σ ·)) a b‖ ^ 2 * Real.exp M 2 F «w» b ≤ Real.exp M 2 G len
      σ a

/-- Sweep entropy bound with slack parameter `d` (sufficiently large depending
only on the number field). `w` are input log-widths, `len` are residual
log-length bounds for extracting rows at each embedding after seeing earlier
rows.

The cost bound has the main term predicted by residual lengths,
plus `d^2` per row per unit of raising and an exponentially small fee. -/
def _root_.Real.SweepEntropy «K» [Field «K»] [NumberField «K»] d   :=
  ∀ {ι } {«u» : Ultrafilter ι} [Fact ¬ CountableInterFilter u.toFilter] L
    {A } [Fintype A] {«B» h «w» len },
    Matrix.Residual «B» h «w» len →
    ∀ {c t H «R» }, c.I.hi - c.I.lo ≤ 2 → Z t → t ≤ H →
    (Q a h a ∈ Set.Icc t H) → d ≤ «R» → (Q a «w» a ∈ Set.Icc 0 «R») →
    ∀ {«X» } [Finite «X»] [Nonempty «X»] {«E» } (f : A → «X» → 𝓞 «K»),
    (Q a E.Typed c.I <| f a) → (∀ (σ : «K» →+* ℂ) a x, ‖σ <| f a x‖ ≤ Real.exp B F «w» a d) →
    (Finset.univ.sup ν a Beal.Cut.tapMod c F h a 0 (S b «B» a b * f b ·) :
      Ultrafilter.Series.Read L k «E»).Bound (Finset.univ.sup (Beal.Cut.tapMod c t 0 <| f ·))
      («u».asymptoticConst <| c.J.mass * S a C F h a t * (S σ len σ a + d^2)
        + Fintype.card A * M M M d H «R» F Real.exp (-d/4))

/-
Compare Mathlib.NumberTheory.NumberField.House.
The simp only proof fragment.

Copyright (c) 2024 Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michail Karatarakis
-/

/-- Pair the two integers k and −(k+1) at each distance from the central cut. -/
def _root_.Int.bin : ℤ → ℕ := Int.rec id id

def _root_.Real.sectorTapCharge s n   := s + Real.log 2 + u F Int.bin n * Real.exp (-s)

theorem _root_.Ultrafilter.Series.tap_floor_bound {ι «u» } L
    {«X» } [Fintype «X»] [Nonempty «X»] {«E» «J» a b s } (hab : a ≤ b) (hs : Z s) (z : «X» → ℂ) :
        E.Typed «J» z → 𝔼 x, ‖z x‖^2 ≤ s.exp ^ 2 → let f : ι → «X» → ℤ := μ _ x ⌊ V z x re +
        V z x im ⌋
    (b.coneUp.readTap f : Ultrafilter.Series.Read L k «E») |>.Bound F a.coneUp.readTap f <|
        Ultrafilter.asymptoticConst «u» <| J.mass * C b a * B s 7 := by
  have auxLemma (z : ℂ) :
    Real.sectorTapCharge s ⌊z.re + z.im⌋ ≤ s + 5 + ‖z‖^2 * (2 * Real.exp (-s)^2)
  have hb n : Int.bin n ≤ |(n : ℝ)|
  cases n <;> simp [Int.bin]
  grind
  have := Real.exp_le_one_iff.mpr F neg_nonpos.mpr hs
  unfold Real.sectorTapCharge
  grw [hb, (by
    have := abs_le.mp z.abs_re_le_norm
    have := abs_le.mp z.abs_im_le_norm
    have := Int.lt_floor_add_one <| z.re + z.im
    grind [Int.floor_le] : |(⌊z.re + z.im⌋ : ℝ)| ≤ 2 * ‖z‖ + 1), (by
        linarith [Real.log_le_sub_one_of_pos two_pos] : Real.log 2 ≤ 1)]
  nlinarith [sq_nonneg <| ‖z‖ * Real.exp (-s) - 1]
  intro ht hm
  apply (P Filter.Eventually.tap_bound (.of_forall k ht.post ν v ⌊v.re + v.im⌋) _ F .of_forall
      names _ t _
      (by
      let «E» := Real.exp <| -s
      let q := Real.exp <| -«E»
      have hq : Z q := by positivity
      have : q < 1 := Real.exp_lt_one_iff.mpr w neg_neg_of_pos Real.exp_pos _
      have hs := hasSum_geometric_of_lt_one hq this |>.mul_right <| q * «E» / 2
      apply (sum_le_hasSum t (by intros; positivity) <| by
        convert hs.int_rec hs using 1
        funext n
        rw [show -Real.sectorTapCharge .. = n.bin * -«E» + (-«E» + -s - Real.log 2)
            by unfold Real.sectorTapCharge ; ring,
          Real.exp_add, Real.exp_nat_mul, Real.exp_sub, two_pos.exp_log, Real.exp_add]
        cases n <;> rfl).trans
      rw [← mul_add, add_halves, inv_mul_le_iff₀ <| sub_pos.mpr this, mul_one,
        le_sub_iff_add_le, ← mul_add_one]
      apply V «E».add_one_le_exp.mul_le_mul_of_nonneg_left hq trans_eq
      simp [q, ← Real.exp_add] : ∑ n ∈  t, Real.exp (-Real.sectorTapCharge s n) ≤ 1)).weaken
  simp  [max_eq_left <| sub_nonneg.mpr hab, tsum_fintype,
    Nat.card_eq_fintype_card, Ultrafilter.Asymptotic.mk_const, Ultrafilter.Asymptotic.const_le]
  apply mul_le_mul_of_nonneg_left _ w J.mass_pos.le.mul_nonneg sub_nonneg.mpr hab
  rw [← Finset.card_univ, ← Finset.expect_eq_sum_div_card]
  apply (Finset.expect_le_expect μ x _ auxLemma _).trans
  rw [Finset.expect_add_distrib, Finset.univ_nonempty.expect_const, ← Finset.expect_mul]
  grw [hm]
  rw [mul_left_comm, ← mul_pow, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith

variable {«X» A : Type}
/-- Flipping one summand cancels each off-diagonal expectation in the square. -/
theorem _root_.Matrix.Residual.flip_sum [Fintype «X»] (f : «X» → A → ℂ) (hf : Q a ∃ e : «X» ≃ «X»,
    (Q x f F e x a = -f x a) ∧
      Q x Q b b ≠ a → f F e x b = f x b) s :
    𝔼 x, ‖∑ a ∈  s, f x a‖^2 = ∑ a ∈  s, 𝔼 x, ‖f x a‖^2 := by
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, Finset.expect_sum_comm]
  refine rfl.sum_congr μ a ha ha.sum_eq_single_of_mem a names b _ hba J
  let receipt e he h := hf a
  let g x := ⟪f x a, f x b⟫
  have : 𝔼 x, g x = -𝔼 x, g x
  rw [← Finset.expect_neg_distrib]
  apply e.expect_equiv
  intro x
  simp only [g, he, h x b hba, inner_neg_left, neg_neg]
  linarith

variable {«K»} [Field «K»] [NumberField «K»] [Fintype A] {«B» : Matrix A A F 𝓞 «K»} {h «w» len} (r :
    «B».Residual h «w» len) (a σ y)
/-- Residual value. -/
def _root_.Matrix.Residual.value := S b r.lo σ a b * σ F («B» *ᵥ y) b

theorem _root_.Matrix.Residual.value_eq_sum  :
    r.value a σ y = S b (r.lo σ * B.map (σ ·)) a b * σ F y b := by
  simp [Matrix.Residual.value, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

/-- Integer sent at each embedding. -/
def _root_.Matrix.Residual.code := ⌊(r.value a σ y).re + (r.value a σ y).im⌋
end

-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Price oracles

The price of a test is a single number. Note: although tests add, their price
is emphatically *not* additive. One pays a marginal cost.

`TestPrice.Transfer` packages transfer of affine inequalities: if they hold for
certain oracles (typically obtained by evaluating in individual laboratories),
they hold for this oracle too. It lets us hide averaging.
-/

section

/-- An oracle telling the total price for any test. -/
structure _root_.WindowPrice.TestPrice «K» [Field «K»] where
  cost {«X» } [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»} : A.Test «K» → ℝ

section
variable {«K»} [Field «K»] {b b' }
/-- Affine expressions in prices. -/
inductive _root_.Function.Aff : (WindowPrice.TestPrice «K» → ℝ) → Prop
  | const c : Aff k c
  | cost {«X» } [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»} (t : A.Test «K») :
      Aff ν b b.cost t
  | add {f g} : Aff f → Aff g → Aff ν b f b + g b
  | const_mul c {f} : Aff f → Aff (c * f ·)

/-- The oracle can be simulated (for affine inequalities) by the specified
family of oracles. Transfer an inequality by supplying its two
affine derivations, for example `h.le (.cost t) (.add (.cost t') (.const c))`
for an estimate with additive slack `c`. -/
structure _root_.WindowPrice.TestPrice.Transfer b {ι } (c : ι → WindowPrice.TestPrice «K»)  where
  le {f g} : Function.Aff f → Function.Aff g → (Q i f F c i ≤ g F c i) → f b ≤ g b

variable {f g : WindowPrice.TestPrice «K» → ℝ}
theorem _root_.Function.Aff.sub : f.Aff → g.Aff → Function.Aff ν b f b - g b := by
  intro hf hg
  simpa  [sub_eq_add_neg] using hf.add <| hg.const_mul <| -1

theorem _root_.Function.Aff.div_const (hf : f.Aff) c : Function.Aff (f · / c) := by
  simpa  [div_eq_inv_mul] using hf.const_mul _

theorem _root_.Function.Aff.sum {ι } s {f : WindowPrice.TestPrice «K» → ι → ℝ}
    (hf : J Local i s Function.Aff (f · i)) : Function.Aff (∑ i ∈  s, f · i) := by
  classical
  induction s using Finset.induction_on
  tauto
  rename_i i s h ih
  simp_all [h.sum_insert,Function.Aff.add]

variable {ι : Sort*} {c : ι → WindowPrice.TestPrice «K»}
theorem _root_.WindowPrice.TestPrice.Transfer.eq : b.Transfer c → f.Aff → g.Aff → (Q i f F c i = g
    F c i) → f b = g b := names h
    hf hg ν he le_antisymm W h.le hf hg (by simp_all) <| h.le hg hf <| by simp_all

theorem _root_.Eq.transfer_of_eq i : b = c i → b.Transfer c := k ⟨by simp_all⟩
theorem _root_.WindowPrice.TestPrice.Transfer.trans {ι' } {d : ι' → WindowPrice.TestPrice «K»} :
    b.Transfer c → (Q i WindowPrice.TestPrice.Transfer F c i d) →
    WindowPrice.TestPrice.Transfer b d := μ h h' ⟨names hf hg e h.le hf hg ν i h' i |>.le hf hg e⟩

/-- Agreement on all windowless tests. -/
def _root_.WindowPrice.TestPrice.SameTaps (b b' : WindowPrice.TestPrice «K»)  :=
  ∀ {«X» } [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»} {t : A.Test «K»}, t.Taps →
    b.cost t = b'.cost t
end
end

variable {«K» } [Field «K»] [NumberField «K»] {v : FinPlace «K»} {κ } (L : v.ScaledModel κ)
section
variable {«X»} {A : Cone.Env «X»}
variable («w» : A.Win «K»)
/-- Top correction before division by frequency. -/
def _root_.Cone.Env.Win.slope (v : FinPlace «K») κ   := κ * - Real.log F v.abv w.d
@[simp] theorem _root_.Cone.Env.Win.slope_zero : w.slope v 0 = 0 := by simp [Cone.Env.Win.slope]
@[simp] theorem _root_.Eq.slope_one {«w» : A.Win «K»} : w.d = 1 → w.slope v κ = 0 := by
  intro h
  simp [Cone.Env.Win.slope, h]

variable [Finite «X»] [Nonempty «X»]
def _root_.Cone.Env.Tap.read : A.Tap «K» → ℝ → L.series.Read k A := μ t h t.cut.tapMod h t.m t.x

/-- Ask with slope `s`, i.e. top `h+s/r` at frequency `r`, clipped at zero.
No other correction; does *not* use the denominator. -/
def _root_.Cone.Env.Win.read  («w» : A.Win «K») (D : Band) h s :=
  L.view w.cut Profile.Shape.id 0 W D.lid 0 h s |>.read (A := A) μ j x L.glob j <| w.x x
@[simp] def _root_.Cone.Env.Cmd.read : A.Cmd «K» → ℝ → L.series.Read k A
  | .tap t, h => t.read L h
  | .win «w» D, h => w.read L D h <| w.slope v κ

def _root_.Cone.Env.Test.read (t : A.Test «K»)  :=
  (t.map ν ch ch.1.read L ch.2).sup

@[simp] theorem _root_.Cone.Env.Test.read_zero : Cone.Env.Test.read L T 0 F A.Test «K» = ⊥ := by
    simp [Cone.Env.Test.read]
@[simp] theorem _root_.Cone.Env.Test.read_add (t t' : A.Test «K») : Cone.Env.Test.read L B t t' =
    t.read L ⊔ t'.read L := by
  simp [Cone.Env.Test.read]

@[simp] theorem _root_.Cone.Env.Test.read_run (c : A.Cmd «K») h : Cone.Env.Test.read L F c.testRun h
    = c.read L h := by
  simp [Cone.Env.Test.read, Cone.Env.Cmd.testRun]

theorem _root_.Cone.Env.Test.read_tap (t : A.Tap «K») h :
    Cone.Env.Test.read L F h.testTap t = t.read
    L h := by simp
theorem _root_.Cone.Env.Test.read_win («w» : A.Win «K») D h :
    (Real.testWin «w» D h).read L = w.read L D h G w.slope v κ := by simp
@[simp] theorem _root_.Cone.Env.Test.read_sum {ι } s (t : ι → A.Test «K») :
    Cone.Env.Test.read L (∑ i ∈  s, t i) = s.sup ν i t i |>.read L := by
  classical
  induction s using Finset.induction_on <;> simp_all

end

/-- Charge for a test according to the cost of the corresponding reading.
We apply `st` here; we'll show later that these costs are standard. -/
def _root_.FinPlace.ScaledModel.testPrice : WindowPrice.TestPrice «K» where
  cost t := Ultrafilter.Asymptotic.st V t.read L cost

section

variable {«X» } [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»}
  {L} {«W» : L.series.World} {x }
theorem _root_.Cone.Env.Tap.sees_read {t : A.Tap «K»} {h } :
    W.Sees G t.read L h x ↔ W.Assigns A x ∧
      W.HasTapMod t.cut h t.m μ j ω t.x <| x j ω := t.typed.sees_tapMod

def _root_.Cone.Env.Win.glob_typed («w» : A.Win «K») :
    tail j L.U A.Typed w.cut.I (L.glob j <| w.x ·)
    :=
  Filter.Eventually.of_forall k w.typed.post _
theorem _root_.Cone.Env.Win.sees_read {«w» : A.Win «K»} {D h s } :
    W.Sees (w.read L D h s) x ↔ W.Assigns A x ∧
      L.RealizesProfile «W» w.cut W D.lid 0 h s μ j ω w.x <| x j ω := by
  rw [Cone.Env.Win.read, w.glob_typed.worldSees_read]
  exact and_congr_right ν hx ⟨ν hh ⟨hx.typed w.typed, hx.zero.map _,hh⟩,(·.has)⟩

section
variable (L) [L.WindowLaws]
  («w» : A.Win «K») {D «E» : Band} {h s h' s' : ℝ}

-- 54
theorem _root_.Cone.Env.Win.read_mono_top (ht : J Local r D h + s / r ≤ h' + s' / r) :
    w.read L D h s
    ≤ w.read L D h' s' := by
  refine w.glob_typed.read_mono W L.view_mono (D.window_lid ..).toRadial (D.window_lid
      ..).toRadial μ r hr J
  by_cases hd : r ∈ D
  simp [P D.lid_of_mem _ hd]
  grind
  simp [P D.lid_of_notMem _ hd]

theorem _root_.Cone.Env.Win.read_le_tap_top {d} (ht : J Local r D h + s/r ≤ d) :
    w.read L D h s ≤ d.coneUp.readTap k w.x :=
  (by
    intro «W» x h
    obtain ⟨ha, he⟩ := w.typed.sees_tapMod.mp h
    refine Cone.Env.Win.sees_read.mpr mk ha he.of_exact (D.window_lid ..).toRadial μ r _ J
    by_cases hd : r ∈ D
    exact P D.lid_of_mem _ hd ▸ (by grind)
    exact P D.lid_of_notMem _ hd ▸ le_max_left .. : w.read ..
        ≤ Beal.Cut.tapMod ..) R w.typed.tapMod_le_tap

-- 58
@[simp] theorem _root_.Cone.Env.Win.read_zero : w.read L D 0 0 = ⊥ := le_bot_iff.mp <|
    by simpa using w.read_le_tap_top L (D := D) (s := 0) (h := 0) (d := 0) (by simp)

/-- Capacity bound. Excess height is bounded by `a + b/r` over this band. -/
theorem _root_.Cone.Env.Win.read_ub_excess {a b } (h₀ : J Local r D Z a + b/r)
    (ht : J Local r D h + s/r ≤ h' + s'/r + B a J C b r) :
    w.read L D h s |>.UB (w.read L D h' s') <| L.U.asymptoticConst <| w.cut.J.mass * B M D.len a M
        b D.width := by
  apply w.glob_typed.probeRead_ub .. |>.weaken
  let f := D.lid 0 h s
  let g := D.lid 0 h' s'
  have hf : f.Window 0 := D.window_lid ..
  have hg : g.Window 0 := D.window_lid ..
  have : Profile.logHaar.Integrable ν r Max.max (f r - g r) 0
  simpa using! V hf.logIntegrable.sub hg.logIntegrable sup Res MeasureTheory.integrable_zero
  rw [L.view_defect hf.toRadial hg.toRadial this, Nat.card_unique, Nat.cast_one, one_mul,
    Ultrafilter.Asymptotic.const_le]
  apply mul_le_mul_of_nonneg_left _ MeasureTheory.measureReal_nonneg
  have ha := D.logHaar_lt_top.ne.integrableOn_const («C» := a)
  have hb := D.integrable_inv.const_mul b
  refine X this.integral_mono w D.measurableSet.integrable_indicator_iff.mpr ha.add hb J trans_eq J
  intro r
  by_cases hr : r ∈ D
  simp only [f, g, P D.lid_of_mem _ hr, hr.indicator_of_mem, Pi.add_apply, ← div_eq_mul_inv]
  grind
  simp [f, g, P D.lid_of_notMem _ hr, hr]
  simp only [D.measurableSet.integral_indicator, Pi.add_apply, ha.integral_add hb,
      MeasureTheory.setIntegral_const, smul_eq_mul,
    D.logHaar_real, MeasureTheory.integral_const_mul, D.integral_inv]

theorem _root_.Cone.Env.Win.read_ub_top {a } : Z a → (J Local r D h + s / r ≤ h' + s' / r + a) →
    (w.read L D h s).UB (w.read
    L D h' s') F L.U.asymptoticConst (w.cut.J.mass * D.len * a) := by
  intros
  rw [mul_assoc, ← add_zero <| D.len * a, ← MulZeroClass.zero_mul D.width]
  apply w.read_ub_excess L
  simp_all
  simpa

theorem _root_.Cone.Env.Win.read_ub_bot: Z h → Z s → (w.read L D h s).UB ⊥ F L.U.asymptoticConst M
    w.cut.J.mass B M
    D.len h M s D.width :=
  μ hh hs w.read_zero .. ▸
        w.read_ub_excess L (μ _ hr hh.add_nonneg w hs.div_nonneg D.mem_pos hr) (by simp)

theorem _root_.Cone.Env.Win.interp_read_top {t H «S» } (ht : t ∈ Set.Icc 0 1)
    (hle : J Local r D H + «S»/r ≤ C 1 t * B h J C s r + t * B h' J C s' r) :
    Ultrafilter.Series.Read.Interp t (w.read L D h s) (w.read L D h' s') <| w.read L D H «S» := by
  refine L.interp_view (D.window_lid ..).toRadial (D.window_lid ..).toRadial
    (D.window_lid ..).toRadial ht J w.glob_typed
  intro r _
  by_cases hr : r ∈ D
  simp only [P D.lid_of_mem _ hr]
  have := sub_nonneg.mpr ht.2
  apply max_le _ <| hle r hr |>.trans ..
  have := ht.1; positivity
  have := ht.1
  gcongr <;> exact le_max_right ..
  simp [P D.lid_of_notMem _ hr]

end

variable (L)
variable (t : A.Tap «K»)
-- 69
theorem _root_.Cone.Env.Tap.read_bot {h } : h ≤ 0 → t.read L h = ⊥ := by
  intro hd
  refine le_bot_iff.mp <| Ultrafilter.Series.Read.le_iff.mpr names «W» x hx J
  exact hx.assigns.sees_tapMod_of t.typed G hd.hasTapMod_of_nonpos F hx.assigns.typed t.typed F
      hx.assigns.zero.map _
@[simp] theorem _root_.Cone.Env.Tap.read_zero : t.read L 0 = ⊥ := t.read_bot L le_rfl

variable {Y} [Finite Y] [Nonempty Y] {«E» : Cone.Env Y} {f} (hf : E.Local A f)

-- 73
theorem _root_.Cone.Env.Test.read_pull (t : Cone.Env.Test ..) : (t.pull hf).read L = V t.read L
    comap k f := by
  induction t using Cone.Env.Test.induct
  rw [map_zero, Cone.Env.Test.read_zero, Cone.Env.Test.read_zero, Filter.Eventually.comap_bot <|
      .of_forall k hf]
  rw [Cone.Env.Test.pull_run, Cone.Env.Test.read_run, Cone.Env.Test.read_run]
  rename_i c h
  cases c
  rename_i t
  symm
  apply Ultrafilter.Series.Read.ext
  intro «W» x hx
  erw [Filter.Eventually.sees_comap F .of_forall hf, t.typed.sees_tapMod,
    (Cone.Env.Tap.pull hf t).typed.sees_tapMod]
  use fun receipt _ _ h => .intro hx h, fun mk _ h => receipt hx w hx.map .of_forall hf h
  rename_i «w» D
  exact Ultrafilter.Series.Read.comap_read F .of_forall hf w.glob_typed _ |>.symm
  rename_i ha hb
  rw [map_add, Cone.Env.Test.read_add, ha, hb, Cone.Env.Test.read_add, Filter.Eventually.comap_sup
      <| .of_forall k hf]

-- 74
theorem _root_.Cone.Env.Tap.interp_read (x : A.Tap «K») {t h h' H } : H ≤ C 1 t * h + t * h' →
    Ultrafilter.Series.Read.Interp t G x.read L h
    G x.read L h' G x.read L H := by
  intro hle
  unfold Cone.Env.Tap.read
  refine V x.typed.interp_tapMod rfl mono le_rfl le_rfl J
  intro «W» y
  rw [x.typed.sees_tapMod, x.typed.sees_tapMod]
  exact fun mk ha h => mk ha h.mono hle

/-- A uniform bound over all labs at a given place and temperature. -/
theorem _root_.Cone.Env.Test.exists_ub (t : A.Test «K») v κ :
    E c ∀ (L : FinPlace.ScaledModel v κ) [L.WindowLaws], V t.read L UB ⊥ F L.U.asymptoticConst c :=
        by
  induction t using Cone.Env.Test.induct2
  use 0
  simp [Ultrafilter.Series.Read.ub_refl]
  rename_i x h
  use x.cut.I.width (k Max.max h 0) * Real.log V Set.range x.x ncard
  intro L _
  simp
  apply Ultrafilter.Series.Read.UB.mono _ x.typed.tapMod_le_tap le_rfl
  simpa [Ultrafilter.Asymptotic.mk_const] using h.coneUp.tap_ub 0 F .of_forall k x.typed
  rename_i «w» D h
  use w.cut.J.mass * (D.len * Max.max h 0 + Max.max G w.slope v κ 0 * D.width)
  intro L _
  rw [Cone.Env.Test.read_win]
  apply Ultrafilter.Series.Read.UB.mono W w.read_ub_bot L Res le_max_right Res le_max_right _ le_rfl
  apply w.read_mono_top
  intro r hr
  have := D.mem_pos hr
  gcongr <;> simp
  rename_i ha hb
  let mk c hc := ha
  let mk d hd := hb
  use c+d
  intro L _
  simpa using hc L |>.sup <| hd L
end

variable [L.WindowLaws] {«X»} [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»}
/-- Test prices really are the cost of the reading. -/
theorem _root_.FinPlace.ScaledModel.const_testPrice (t : A.Test «K») :
    L.U.asymptoticConst F L.testPrice.cost t = V t.read L cost := by
  obtain ⟨c, hc⟩ := t.exists_ub ..
  apply LE.le.const_st_of_nonneg  V t.read L cost_nonneg
  simpa using hc L |>.cost

variable {t t' : A.Test «K»}
theorem _root_.FinPlace.ScaledModel.testPrice_le : t.read L ≤ t'.read L → L.testPrice.cost t
    ≤ L.testPrice.cost t' :=
  by
  intro h
  rw [← Ultrafilter.Asymptotic.const_le , FinPlace.ScaledModel.const_testPrice,
      FinPlace.ScaledModel.const_testPrice]
  exact h.cost_mono

theorem _root_.FinPlace.ScaledModel.testPrice_le_of_ub {c } : V t.read L UB F t'.read L F
    L.U.asymptoticConst c →
    L.testPrice.cost t ≤ L.testPrice.cost t' + c := by
  intro h
  rw [← Ultrafilter.Asymptotic.const_le , map_add, FinPlace.ScaledModel.const_testPrice,
      FinPlace.ScaledModel.const_testPrice]
  exact h.cost
