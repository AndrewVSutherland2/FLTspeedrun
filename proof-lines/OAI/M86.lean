-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M83
import OAI.NumberTheory.Beal.Gauss.Sign
import OAI.M74
noncomputable section
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open BigOperators
abbrev _root_.Nat.WeakComposition n d :=
  { f : Fin n → ℕ // ∑ i, f i = d }
variable {n : ℕ} {d}
instance : Fintype <| Nat.WeakComposition n d :=
  Fintype.subtype.infer1 fun _ => Finset.Nat.mem_antidiagonalTuple
instance [NeZero n] : Nonempty <| Nat.WeakComposition n d :=
  ⟨Pi.single 0 d, Fintype.sum_pi_single' ..⟩
def _root_.Fin.weakCompositionMore :
    n.Fin → n.WeakComposition d → Nat.WeakComposition n (d + 1) := fun j k => ⟨k.1
        + Pi.single j 1, by simp [Finset.sum_add_distrib, k.2]⟩
variable (i d)
lemma _root_.Fin.expect_step (F G : FnR ℕ)
    (h : ∀ k, (k + 1) * (F (k + 1) - F k) = G k) :
    𝔼 k : n.WeakComposition (d + 1), F (k.val i) =
      𝔼 k : n.WeakComposition d, F (k.val i) +
        (𝔼 k : n.WeakComposition d, G (k.val i)) / (d + n) := by
  have := i.neZero
  have v (k : n.WeakComposition d) : ∑ j, ((k.val j : ℝ) + 1) = d + n
  simp [Finset.sum_add_distrib, ← Nat.cast_sum, k.property]
  have m (F : Nat.WeakComposition .. → ℝ) :
    ∑ k : n.WeakComposition d, ∑ j, (k.val j + 1) * F (j.weakCompositionMore k) =
      (d + 1) * ∑ k, F k := by
    have r j (k : n.WeakComposition (d + 1)) :
      k.val j ≠ 0 → k ∈ Set.range j.weakCompositionMore
    intro
    let ⟨f, hf⟩ :=
      ExistsAddOfLE.exists_add_of_le
        (by
          intro
          grind : Pi.single j 1 ≤ k.1)
    rw [add_comm.infer1 f] at hf
    use ⟨f, by simpa [hf, Finset.sum_add_distrib] using k.property⟩, Subtype.ext hf.symm
    have h j :
      ∑ k, (k.val j + 1) * F (j.weakCompositionMore k) = ∑ k, k.val j * F k
    apply Fintype.sum_of_injective j.weakCompositionMore
    simp [Function.Injective, Fin.weakCompositionMore]
    exact fun k hk => by simp [not_ne_iff.mp fun xc => hk (r.infer2 xc)]
    simp [Fin.weakCompositionMore]
    simp [h, Finset.sum_comm, Finset.sum_mul.infer3.symm, ← Nat.cast_sum, Finset.mul_sum]
    congr with k
    simp [k.property]
  have a (F : Nat.WeakComposition .. → ℝ) :
    𝔼 k : n.WeakComposition d, ∑ j, (k.val j + 1) * F .. = (d + n) * 𝔼 k, F k
  have := m 1
  simp [v] at this
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, m,
    mul_div_assoc.infer3.symm, div_eq_div_iff (by positivity) (by positivity)]
  grind
  have := i.pos
  apply mul_left_cancel₀ <| show (d : ℝ) + n ≠ 0 by positivity
  rw [a.infer1.symm, mul_add, mul_div_cancel₀ _ (by positivity), Finset.mul_expect,
    Finset.expect_add_distrib.infer3.symm]
  congr with k
  rw [← v k, Finset.sum_mul, sub_eq_iff_eq_add'.symm, Finset.sum_sub_distrib.infer2.symm,
    Finset.sum_eq_single i]
  all_goals simp_all [Fin.weakCompositionMore, mul_sub]
lemma _root_.Fin.expect_zero (F : FnR ℕ) :
    𝔼 k : n.WeakComposition 0, F (k.val i) = F 0 := by
  have := i.neZero
  have z (k : Nat.WeakComposition ..) :=
    Nat.eq_zero_of_le_zero <|
      Trans.trans (Finset.single_le_sum (by omega) (Finset.mem_univ i)) k.property
  norm_num [z]
lemma _root_.Nat.WeakComposition.expect_val :
    𝔼 k : n.WeakComposition d, (k.val i : ℝ) = d / n := by
  have := i.pos
  have := i.neZero
  induction d
  simp [Fin.expect_zero]
  rename_i d ih
  rw [i.expect_step.infer2 (· + 1), Finset.expect_add_distrib, ih, Fintype.expect_const]
  push_cast
  field_simp
  simp
def _root_.Nat.weakCompositionFee : ℕ → ℝ := fun x => (x + 1) * x.harmonic - x
end
variable {κ : Type}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.Cone.Rows (X : Type) where
  ι : Type
  [fintype : Fintype ι]
  α : ι → Type
  tag : ι → Cone.Sector
  equiv : X ≃ ∀ i, α i
attribute [instance] Cone.Rows.fintype
variable {Y : Type} {Z e J} (R₁ : Cone.Rows κ) {X₁ : TyOn κ} (S : Cone.Rows Y)
def _root_.Cone.Rows.rel (R : Cone.Rows κ) I x x' :=
  ∀ i, R.tag i ≤ I → R.equiv x i = R.equiv x' i
structure _root_.Cone.Env X where
  rel : Cone.Sector → X → X → Prop
  valid : ∃ R : Cone.Rows X, R.rel = rel
@[ext]
theorem _root_.Cone.Env.ext {A B : Cone.Env κ} (h : ∀ I x x', A.rel I x x' ↔ B.rel I x x') :
    A = B := by
  have := funext fun I => funext fun x => funext fun y => propext <| h I x y
  cases A
  congr
def _root_.Cone.Rows.env : Cone.Env κ :=
  ⟨R₁.rel, R₁, rfl⟩
instance [Nonempty κ] i : Nonempty <| R₁.α i :=
  ⟨R₁.equiv Classical.arbitrary.infer1 i⟩
instance [Finite κ] [Nonempty κ] i : Finite <| R₁.α i :=
  .of_surjective _ <| Function.surjective_eval i |>.comp R₁.equiv.surjective
variable (I : Cone.Sector)
def _root_.Cone.Rows.atom X : Cone.Rows X :=
  .mk Unit X I (Equiv.funUnique ..).symm
theorem _root_.Cone.Rows.atom_rel {x x'} : (Cone.Rows.atom e κ).rel J x x' ↔ e ≤ J → x = x' :=
  .intro (· ()) fun h _ => h
def _root_.Cone.Rows.prod : Cone.Rows <| κ × Y :=
  .mk _ _ (Sum.elim R₁.tag S.tag)
    <| (R₁.equiv.prodCongr S.equiv).trans (Equiv.sumPiEquivProdPi (Sum.elim R₁.α S.α)).symm
theorem _root_.Cone.Rows.prod_rel {x x'} :
    (R₁.prod S).rel e x x' ↔ R₁.rel e x.1 x'.1 ∧ S.rel e x.2 x'.2 := by
  use fun h => ⟨fun xc => h (.inl xc), fun xc => h (.inr xc)⟩
  exact fun h => Sum.rec h.1 h.2
def _root_.Function.Each.rowsPi [Fintype κ] : Cone.Rows.Each X₁ → Cone.Rows (∀ i, X₁ i) :=
  fun R =>
  .mk (Σ i, (R i).ι) _ (fun p => R p.1 |>.tag p.2)
    <| Equiv.piCongrRight (R · |>.equiv) |>.trans (Equiv.piCurry _).symm
variable {x'}
theorem _root_.Cone.Rows.pi_rel [Fintype κ] R {x : ∀ i, X₁ i} :
    (Function.Each.rowsPi R).rel e x x' ↔ ∀ i, (R i).rel e (x i) <| x' i :=
  ⟨fun h i j => h <| .mk i j, by solve_by_elim⟩
theorem _root_.Cone.Env.rows_exists A : ∃ R : Cone.Rows κ, R.env = A := by
  let ⟨R, hR⟩ := A.valid
  use R,
    Cone.Env.ext fun I x x' => hR.symm ▸ by rfl
variable (A : Cone.Env κ) (B : Cone.Env Y)
def _root_.Cone.Env.rows :=
  A.rows_exists.choose
theorem _root_.Cone.Env.rows_env : A.rows.env = A :=
  A.rows_exists.choose_spec
def _root_.Cone.Sector.atom X : Cone.Env X
    where
  rel J x x' := I ≤ J → _
  valid := .intro _ <| funext fun _ => funext fun _ => funext fun _ => propext Cone.Rows.atom_rel
def _root_.Cone.Env.prod : Cone.Env <| κ × Y
    where
  rel I x x' := A.rel I x.1 x'.1 ∧ B.rel I x.2 x'.2
  valid := by
    rw [A.rows_env.symm, B.rows_env.symm]
    use A.rows.prod B.rows
    funext
    exact propext Cone.Rows.prod_rel.infer2
def _root_.Function.Each.envPi [Finite κ] (A : Cone.Env.Each X₁) : Cone.Env (∀ i, X₁ i)
    where
  rel I x x' := ∀ i, A i |>.rel I (x i) <| x' i
  valid := by
    let := Fintype.ofFinite
    choose R hR using (A · |>.valid)
    use Function.Each.rowsPi R
    funext
    simp [Cone.Rows.pi_rel, hR]
def _root_.Cone.Env.Typed I (f : κ → Y) :=
  ∀ ⦃x x'⦄, A.rel I x x' → f x = f x'
def _root_.Cone.Env.Local (f : κ → Y) :=
  ∀ ⦃I x x'⦄, A.rel I x x' → B.rel I (f x) (f x')
def _root_.Cone.Env.IsIso (f : κ ≃ Y) :=
  ∀ I x x', A.rel I x x' ↔ B.rel I (f x) (f x')
variable {f : κ → Y} {g : Y → Z} {A B}
theorem _root_.Cone.Env.rel_refl : A.rel e J J := A.rows_env.symm ▸ by tauto
theorem _root_.Cone.Env.typed_exists (A : Cone.Env κ) : ∃ I, A.Typed I id := by
  obtain ⟨R, rfl⟩ := A.rows_exists
  let ⟨I, hI⟩ := Finite.exists_le R.tag
  use I, fun _ _ h => R.equiv.injective (funext (by solve_by_elim))
theorem _root_.Cone.Env.Typed.mono : A.Typed e f → e ≤ J → A.Typed J f := fun hf hle _ _ h =>
  hf <| by
    obtain ⟨R, rfl⟩ := A.rows_exists
    exact fun i hi => h i <| hi.trans hle
theorem _root_.Cone.Env.Typed.post (hf : A.Typed e f) (g : Y → Z) : A.Typed e <| g ∘ f :=
  fun _ _ h => congrArg g <| hf h
theorem _root_.Cone.Env.Typed.comp : B.Typed e g → A.Local B f → A.Typed e (g ∘ f) :=
  fun hg hf _ _ h => hg (hf h)
theorem _root_.Cone.Env.Local.comp : B.Local e g → A.Local B f → A.Local e (g ∘ f) :=
  fun hg hf _ _ _ h => hg (hf h)
theorem _root_.Cone.Env.local_atom : A.Local (e.atom Y) f ↔ A.Typed e f :=
  ⟨fun h _ _ k => h k le_rfl, fun h _ _ _ k hle => h.mono hle k⟩
theorem _root_.Cone.Env.typed_atom : Cone.Sector.atom e κ |>.Typed e f :=
  fun _ _ h => congrArg f (h le_rfl)
attribute [simps] Cone.Sector.atom Cone.Env.prod
attribute [simp] Cone.Env.rows_env Cone.Env.rel_refl
  Cone.Env.local_atom Cone.Env.typed_atom
theorem _root_.Cone.Env.local_fst : A.prod B |>.Local A Prod.fst := fun _ => by simp_all
theorem _root_.Cone.Env.local_snd : A.prod B |>.Local B Prod.snd := fun _ => by simp
theorem _root_.Cone.Env.IsIso.local : A.IsIso B e → A.Local B e := fun he _ _ _ =>
  he ..
theorem _root_.Cone.Env.IsIso.symm : A.IsIso B e → B.IsIso A e.symm := fun he I => by simp [he I]
theorem _root_.Cone.Env.isIso_iff : A.IsIso B e ↔ A.Local B e ∧ B.Local A e.symm := by
  use fun h => .intro h.local h.symm.local, fun h I x x' => .intro (h.1 ·) fun k => ?_
  simpa using h.2 k
theorem _root_.Cone.Rows.env_atom : (Cone.Rows.atom e κ).env = e.atom κ :=
  Cone.Env.ext fun _ _ _ => Cone.Rows.atom_rel
theorem _root_.Cone.Rows.env_prod : (R₁.prod S).env = R₁.env.prod S.env :=
  Cone.Env.ext fun _ _ _ => R₁.prod_rel S
theorem _root_.Cone.Rows.env_pi [Fintype κ] (R : Cone.Rows.Each X₁) :
    R.rowsPi.env = Function.Each.envPi (R · |>.env) :=
  Cone.Env.ext fun _ _ _ => Cone.Rows.pi_rel.infer1
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open BigOperators
structure _root_.Gauss.Trial A ν X [Field A] where
  env : Cone.Env X
  tap : ExtendedRiemannHypothesis.View Plane X
  S : Type
  idx : S → Type
  [finS : Fintype S]
  [finIdx : Finite.Each idx]
  site : S → Plane
  coeff : ∀ s, idx s → X → MvPolynomial ν A
  sep : ∀ x y, (∀ a, tap.rel a x y) → x = y
  unit : ∀ s, ∃ k, ∀ x, coeff s k x = 1
  integral : ∀ s k x, coeff s k x ∈ Gauss.intPoly ..
attribute [instance] Gauss.Trial.finS Gauss.Trial.finIdx
variable {A B ν : Type} [Field A] [Field B] (T : Gauss.Trial A ν κ)
instance (s) : Nonempty <| T.idx s :=
  T.unit s |>.nonempty
def _root_.Gauss.Trial.scale (g : ℝ) :=
  { T with
    site := (g • T.site ·)
    tap := T.tap.map (g • ·)
    sep := fun x y h => T.sep x y (by solve_by_elim) }
def _root_.Gauss.Trial.dim :=
  Real.log (Nat.card κ) + ∑ s, Real.log (Nat.card (T.idx s))
def _root_.Gauss.Trial.Arch [Fintype κ] i (radius : (B →+* ℂ) → FnR ν) (M : FnR _)
    {J : Type} [Fintype J] (sign : J → FnB ν) :=
  ∀ (σ : A →+* ℂ) (z : ν → ℂ),
    (∀ v, ‖z v‖ = Real.exp (radius (σ.comp i) v)) →
      ∃ b : J → FnR κ,
        (∀ j x (k : ∀ s, _),
            ∏ s, ‖σ.eval₂Hom (fun v => if sign j v then -z v else z v) (T.coeff s (k s) x)‖ ≤
              Real.exp (b j x)) ∧
          𝔼 j, 𝔼 x, b j x ≤ M (σ.comp i)
variable [Finite ν] (a : Gauss.Arena A B) (p : Cone.PriceAt B) (w s)
def _root_.Gauss.Trial.leg : p.lab.Leg κ := by
  apply Cone.PriceModel.legSpan _ fun k x => a.eval w <| T.coeff s k x
  let ⟨k, hk⟩ := T.unit s
  apply Submodule.subset_span
  use k, funext fun x => by simp_all
theorem _root_.Gauss.Trial.gen_leg :
    T.leg a p w s |>.Gen fun k x => a.eval w <| T.coeff s k x :=
  rfl
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
@[ext]
structure _root_.Function.Rig (A X : Type) [Field A] {S : Type} (ι : TyOn S) where
  env : Cone.Env X
  tap : ExtendedRiemannHypothesis.View Plane X
  top : S → ℝ
  coeff : ∀ s, ι s → X → A
  tap_zero : tap.Has 0 id
  integral : ∀ s i x, IsIntegral ℤ <| coeff s i x
variable {A S} [Field A] {ι : TyOn S} (R : ι.Rig A κ)
lemma _root_.Function.Rig.separates : R.tap.Separates := fun _ _ h => R.tap_zero (h 0)
def _root_.Function.Rig.Typed (I : S → Cone.Sector) :=
  ∀ s i, R.env.Typed (I s) <| R.coeff s i
def _root_.Function.Rig.scale g :=
  { R with
    tap := R.tap.map (g • ·)
    top := (g * R.top ·)
    tap_zero := fun _ _ h => R.tap_zero (by simp_all) }
variable [Fintype.Each ι] {B : Type} [CommRing B]
def _root_.Function.Rig.signal (e : A →+* B) (z : ∀ s, ι s → B) s x :=
  ∑ i, z s i * e (R.coeff s i x)
lemma _root_.Function.Rig.signal_typed {I} (h : R.Typed I) e (z : ∀ s, ι s → B) s :
    R.env.Typed (I s) <| R.signal e z s := fun x x' hr => by simp [Function.Rig.signal, h.infer2 hr]
end
section
  -- From OAI/NumberTheory/Beal/PowerPrice/Trial.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/PowerPrice/Penalty.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/PowerPrice/Torus.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {S : Type} {ι : TyOn S} {A : Type} {X B₁} [Field A] [Field B₁]
abbrev _root_.Function.Var (X : Type) (ι : TyOn S) :=
  Sigma ι ⊕ S × Fin (Nat.card X)
def _root_.PowerPrice.sig (z : ι.Var X → κ) s i :=
  z <| .inl <| .mk s i
def _root_.Fin.powerPriceMark [One κ] (z : ι.Var X → κ) s k :=
  if k.val = 0 then 1 else z (.inr <| .mk s k)
def _root_.Function.Var.powerPriceExtend X (w : ∀ s, ι s → ℝ) (f : S → FnR ℕ) :
    ι.Var X → ℝ :=
  Sum.elim (fun p => w p.1 p.2) fun p => f p.1 p.2.val
variable [Fintype S] [Fintype.Each ι] (R : ι.Rig A X) [FiniteNE X]
def _root_.Gauss.Arena.vars X (a : Gauss.Arena A B₁) (w : ∀ s, ι s → ℝ) :=
  PowerPrice.sig (a.x (Function.Var.powerPriceExtend X w 0))
def _root_.Function.Rig.trial : Gauss.Trial A (ι.Var X) X :=
  ⟨R.env, R.tap, S, Fin _, fun s => Real.coneUp <| R.top s, fun s k x =>
    k.powerPriceMark MvPolynomial.X s *
      R.signal MvPolynomial.C (PowerPrice.sig MvPolynomial.X) .. ^ k.val,
    R.separates, fun _ => ⟨.mk 0 Nat.card_pos, by simp [Fin.powerPriceMark]⟩,
    fun s k x => by
      apply MulMemClass.mul_mem
      unfold Fin.powerPriceMark
      split
      simp
      exact Gauss.intPoly_X.infer1
      apply pow_mem
      exact
        sum_mem fun i _ =>
          MulMemClass.mul_mem (Gauss.intPoly_X _) (Gauss.intPoly_C (R.integral s i x))⟩
lemma _root_.Function.Rig.trial_scale g : (R.scale g).trial = R.trial.scale g := by
  simp [Function.Rig.trial, Function.Rig.scale, Cone.up_mul]
  rfl
open BigOperators
def _root_.Real.pen r b (k : ℕ) :=
  k * Max.max 0 (Real.log k - Real.log (b * r) - 1) / (2 * b)
lemma _root_.PowerPrice.pen_zero r b : Real.pen r b 0 = 0 := by simp [Real.pen]
lemma _root_.LE.le.tangent {x y} : 0 ≤ x → 0 < y → x * (y.log - Real.log x + 1) ≤ y := by
  intro hx hy
  rcases hx.eq_or_lt with h | h
  simpa [h.symm] using hy.le
  rw [← hy.ne'.log_div h.ne', mul_comm, h.le_div_iff₀.symm, le_sub_iff_add_le.symm]
  exact Real.log_le_sub_one_of_pos <| by positivity
variable {r b} {S₁ : Type} {ι₁ : TyOn S₁} (Q : ∀ s, ι₁ s → ℝ)
def _root_.Real.powerPriceG r (p : ℝ × ℝ) :=
  p.2 / 2 * (Real.log (p.2 + p.1) - r.log - Real.eulerMascheroniConstant) + r / 2
lemma _root_.PowerPrice.expect_pen_le (hr : 0 < r) (hb : 0 < b) {n} d i :
    𝔼 k : Nat.WeakComposition n d, r.pen b (k.val i) ≤
      Real.powerPriceG r (1 / b, d / n / b) := by
  have auxLemma k :
    r.pen b k ≤ (k * Real.log k - k * (Real.log (b * r) + 1) + b * r) / _
  unfold Real.pen
  gcongr
  rw [mul_max_of_nonneg.infer2 (by positivity)]
  refine max_le (by linear_combination k.cast_nonneg.tangent <| mul_pos hb hr) ?_
  nlinarith
  have := i.neZero
  apply (Finset.expect_le_expect fun k _ => auxLemma.infer1).trans
  rw [Finset.expect_div.infer3.symm, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Fintype.expect_const, Finset.expect_mul.infer3.symm, Nat.WeakComposition.expect_val,
    Real.powerPriceG, add_div.infer3.symm, Real.log_div (by positivity) hb.ne',
    hb.ne'.log_mul hr.ne']
  field_simp
  linear_combination
    (calc
        _ ≤
            𝔼 k : Nat.WeakComposition.infer2,
              (k.val i * harmonic (k.val i) - k.val i * Real.eulerMascheroniConstant) := by
          gcongr
          by_cases k.val i = 0
          simp_all
          rw [mul_sub.infer3.symm]
          gcongr
          grind [Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' <| k.val i,
            Real.eulerMascheroniSeq']
        _ ≤ _ := by
          rw [Finset.expect_sub_distrib, Finset.expect_mul.infer3.symm,
            Nat.WeakComposition.expect_val, mul_sub]
          gcongr
          have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
          have auxLemma d :
            𝔼 k : n.WeakComposition d, Nat.weakCompositionFee (k.val i) =
              (d / n + 1) * (harmonic (d + n) - n.harmonic)
          induction d
          rw [Fin.expect_zero, Nat.weakCompositionFee]
          simp
          rename_i d ih
          rw [i.expect_step d Nat.weakCompositionFee fun x => x.weakCompositionFee + 1 + x]
          simp [Finset.expect_add_distrib, Nat.WeakComposition.expect_val, ih, Nat.succ_add]
          grind
          simp [Nat.weakCompositionFee]
          grind
          have h x : x * x.harmonic = x.weakCompositionFee - harmonic x + x
          unfold Nat.weakCompositionFee
          ring
          simp_rw [h, Finset.expect_add_distrib, Finset.expect_sub_distrib, auxLemma,
            Nat.WeakComposition.expect_val]
          linear_combination
            (by induction d
                simp [i.expect_zero (harmonic ·)]
                rename_i d ih
                rw [i.expect_step d (harmonic ·) fun _ => 1, Fintype.expect_const,
                  Nat.succ_add, harmonic_succ]
                push_cast
                rw [add_sub_right_comm, one_div.infer1.symm]
                exact add_le_add ih (one_div_le_one_div_of_le (by positivity) (by linarith))
                intro
                simp
                field_simp :
                harmonic (d + n) - harmonic n ≤
                  𝔼 k : Nat.WeakComposition n d, (harmonic (k.val i) : ℝ)) +
              d / n *
                (by
                  have := Real.strictAnti_eulerMascheroniSeq'.antitone (Nat.le_add_left n d)
                  simp [Real.eulerMascheroniSeq', i.pos.ne'] at this
                  rw [div_add_one hn.ne', Real.log_div (by positivity) hn.ne']
                  linarith : harmonic (d + n) - harmonic n ≤ Real.log (d / n + 1)) :
      𝔼 k : n.WeakComposition d, k.val i * Real.log (k.val i) ≤
        d / n * (Real.log (d / n + 1) + 1 - Real.eulerMascheroniConstant))
def _root_.Function.Rig.RMS [Fintype.Each ι₁] [NumberField A] [Fintype κ] (R : ι₁.Rig B₁ κ) e
    (ρ : (A →+* ℂ) → ∀ s, ι₁ s → ℝ) :=
  ∃ B : _ → FnR S₁,
    (∀ (σ : B₁ →+* ℂ) s,
        ∑ i, Real.exp (2 * (ρ (σ.comp e)) s i) * 𝔼 x, ‖σ (R.coeff s i x)‖ ^ 2 ≤
          B (σ.comp e) s) ∧
      ∀ s, 𝔼 σ, B σ s ≤ 1
def _root_.Function.powerPriceCharges (m : FnR S₁) α b ε s k :=
  ε * Real.pen (m s * Real.exp (-2 * α)) b k
attribute [simp] Cone.Env.local_fst Cone.Env.local_snd Cone.Rows.env_atom Cone.Rows.env_prod
  PowerPrice.pen_zero
lemma _root_.Function.charges_zero m α b ε (s : S₁) :
    Function.powerPriceCharges m α b ε s 0 = 0 := by simp [Function.powerPriceCharges]
def _root_.PowerPrice.signed (z : _ → ℂ) (d : _ → Bool) (j : ι₁.Var κ) :=
  if d j then -z j else z j
def _root_.Real.powerPriceRadius (ρ : ∀ s, ι₁ s → ℝ) m α b :=
  Function.Var.powerPriceExtend κ (fun s i => α + ρ s i) (Function.powerPriceCharges m α b <| -b)
def _root_.Real.powerPriceWt b s i :=
  Q s i / b
def _root_.Real.powerPriceShift κ α (ρ : ∀ s, ι₁ s → ℝ) s i :=
  Q s i + κ * (α + ρ s i)
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
section
open Classical
variable {L} {X Y : Type} [Finite X] (b : Cone.PriceModel.Body L X)
  {V : ExtendedRiemannHypothesis.View Plane X} (f : X → Y)
def _root_.Cone.PriceModel.Body.Encodes :=
  ∃ V, b + L.bodyView V ≤ b ∧ ∀ x x', (∀ a, V.rel a x x') → f x = f x'
def _root_.Cone.PriceModel.Body.Sep :=
  b.Encodes id
variable {g : X → κ} {b f}
theorem _root_.Cone.PriceModel.Body.Encodes.mono :
    b.Encodes f → (∀ x x', f x = f x' → g x = g x') → b.Encodes g :=
        fun ⟨V, hb, hV⟩ hf => ⟨V, hb, fun x y k => hf x y (hV _ _ k)⟩
theorem _root_.Cone.PriceModel.Body.Encodes.pair :
    b.Encodes f → b.Encodes g → b.Encodes fun x => (f x, g x) :=
        fun ⟨V, hb, hV⟩ ⟨W, hc, hW⟩ => ⟨V ⊔ W, (by grind [Cone.PriceModel.Body.view_sup, Trans.trans
      (hb.add_le_add le_rfl) hc]), fun x y r => Prod.ext (hV x y (by simp_all)) <| hW x y
      (by simp_all)⟩
section
variable (h : b.Encodes f)
include h
theorem _root_.Cone.PriceModel.Body.Encodes.add_right c : b + c |>.Encodes f := by
  refine h.elim fun V ⟨hb, hV⟩ => .intro V <| .intro ?_ ?_
  rw [add_right_comm]
  gcongr
  assumption
theorem _root_.Cone.PriceModel.Body.Encodes.add_left c : c + b |>.Encodes f := by
  rw [add_comm]
  apply h.add_right
theorem _root_.Cone.PriceModel.Body.Encodes.map p : b.map p |>.Encodes f :=
    h.elim fun V ⟨hb, hV⟩ => ⟨V.map p, ⟨by simpa using hb.map_mono p, by tauto⟩⟩
end
section
variable [Finite Y] (h : b.Sep)
include h
theorem _root_.Cone.PriceModel.Body.Sep.add_right c : b + c |>.Sep :=
  Cone.PriceModel.Body.Encodes.add_right h c
def _root_.Cone.PriceModel.Body.Sep.add_left c :=
  Cone.PriceModel.Body.Encodes.add_left h c
theorem _root_.Cone.PriceModel.Body.Sep.encodes_comap (r : Y → X) : b.comap r |>.Encodes r := by
  let ⟨V, hb, hV⟩ := h
  use V.comap r
  constructor
  simpa using hb.bodyComap_mono r
  tauto
theorem _root_.Cone.PriceModel.Body.Sep.comap {r : Y → X} (hr : r.Injective) :
    b.comap r |>.Sep :=
  (h.encodes_comap r).mono (by grind)
def _root_.Cone.PriceModel.Body.Sep.map p :=
  Cone.PriceModel.Body.Encodes.map h p
theorem _root_.Cone.PriceModel.Body.Sep.shift a : b.shift a |>.Sep :=
  h.map.infer1
theorem _root_.Cone.PriceModel.Body.Sep.prod {c : L.Body Y} (k : c.Sep) :
    b.comap Prod.fst + c.comap Prod.snd |>.Sep :=
  h.encodes_comap.infer1.add_right.infer1.pair k.encodes_comap.infer1.add_left.infer1
end
theorem _root_.Cone.PriceModel.Body.sep_pi [Fintype κ] {Y : TyOn κ} [Finite.Each Y]
    {b : ∀ i, L.Body _} : (∀ i, b i |>.Sep) → (∑ i, (b i).comap fun x : ∀ i, Y i => x i).Sep :=
        fun h => by
      have e i : (∑ j, (b j).comap fun x : ∀ i, _ => x j).Encodes _
      rw [← Finset.add_sum_erase.infer2 <| Finset.mem_univ i]
      exact h.infer1.encodes_comap _ |>.add_right _
      choose V hb hV using e
      refine ⟨.join V, ?_, fun x y r => funext (by solve_by_elim)⟩
      rw [Cone.PriceModel.Body.view_join]
      apply Finset.sum_induction.infer1 fun a => _ ≤ _
      intro a c ha hc
      simpa [add_assoc.infer3.symm] using Trans.trans (ha.add_le_add le_rfl) hc
      simp
      tauto
theorem _root_.ExtendedRiemannHypothesis.View.Separates.sep_view :
    V.Separates → (L.bodyView V).Sep := fun h => ⟨V, by simp, h⟩
theorem _root_.Plane.sep_tap a : L.bodyTap a (id : X → X) |>.Sep :=
  ⟨_, (Cone.PriceModel.Body.view_add_self ..).le, by simp⟩
theorem _root_.Finset.Nonempty.sep_taps {S} :
    S.Nonempty → (L.bodyTaps S (id : X → X)).Sep := fun h =>
  ⟨_, (Cone.PriceModel.Body.view_add_self ..).le, fun _ _ k => k.infer1 h.choose_spec⟩
end
open Classical
variable {L X} (R : Cone.Rows X)
def _root_.Real.rearSide (sign s : ℝ) : Finset Plane :=
  let := (1 + Max.max s 0)⁻¹
  {!₂[sign * this, this - 1], !₂[sign * this, -s * this]}
def _root_.Cone.Sector.rear (I : Cone.Sector) :=
  Insert.insert (Real.coneUp (-1)) <| Real.rearSide 1 I.hi ∪ Real.rearSide (-1) (-I.lo)
def _root_.Cone.Rows.backs (r : ℝ) :=
  (ExtendedRiemannHypothesis.View.join fun i =>
        Function.viewCopies (R.tag i).rear fun xc => R.equiv xc i).map
    (r • ·)
theorem _root_.Cone.Rows.backs_has r : (R.backs r).Has (Real.coneUp <| -r) <| id :=
  fun x y k =>
  R.equiv.injective
    (funext fun i =>
      k.infer1 (by norm_num [Cone.up_mul.infer2.symm]) i (Finset.mem_insert_self ..))
theorem _root_.Cone.Rows.backs_separates r : R.backs r |>.Separates := fun _ _ h =>
  R.backs_has r h.infer1
def _root_.Cone.Rows.base :=
  ∑ i, Finset.flatWidth (Insert.insert 0 (R.tag i).rear) * Real.log (Nat.card (R.α i))
def _root_.Cone.Rows.drift a :=
  ∑ i, (R.tag i).dot a * Real.log (Nat.card (R.α i))
def _root_.Cone.Env.drift (A : Cone.Env X) a :=
  A.rows.drift a
def _root_.Cone.PriceModel.Body.ord (b : Cone.PriceModel.Body L X) :=
  L.price.real b.out.lay b.out.total
section
variable [Finite X] (b : Cone.PriceModel.Body L X)
def _root_.Cone.PriceModel.Body.backed (R : Cone.Rows X) r :=
  b + L.bodyView (R.backs r)
theorem _root_.Cone.PriceModel.Body.sep_backed R r : b.backed R r |>.Sep :=
  (ExtendedRiemannHypothesis.View.Separates.sep_view R.backs_separates.infer1).add_left b
def _root_.Cone.PriceModel.Body.cost (A : Cone.Env X) :=
  Filter.atTop.limUnder fun r => (b.backed A.rows r).ord - r * A.rows.base
end
def _root_.Cone.PriceModel.Body.FrameLE (b c : Cone.PriceModel.Body L X) d :=
  ∀ ⦃Y⦄ [Finite Y] [Nonempty Y] f (s : L.Body Y),
    s.Sep → (s + b.comap f).ord ≤ (s + c.comap f).ord + d
theorem _root_.Cone.PriceModel.Body.FrameLE.trans {b : Cone.PriceModel.Body L X} {c e d d'} :
    b.FrameLE c d → c.FrameLE e d' → b.FrameLE e (d + d') := @fun h k Y _ _ f s hs => by
  linarith [h f s hs, k f s hs]
variable {b c : Cone.PriceModel.Body L X}
theorem _root_.Cone.PriceModel.Body.FrameLE.mono {d d'} :
    b.FrameLE c d → d ≤ d' → b.FrameLE c d' := fun h hle Y _ _ f s hs =>
  Trans.trans (h f s hs) (le_rfl.add_le_add hle)
section
variable {d} (h : b.FrameLE c d)
include h
theorem _root_.Cone.PriceModel.Body.FrameLE.add_left a : a + b |>.FrameLE (a + c) d :=
    fun Y _ _ f s hs => by simpa [add_assoc] using h.infer2 hs.add_right.infer1
theorem _root_.Cone.PriceModel.Body.FrameLE.add_right a : b + a |>.FrameLE (c + a) d := by
  grind [h.add_left a]
theorem _root_.Cone.PriceModel.Body.FrameLE.comap (f : κ → X) :
    b.comap f |>.FrameLE (c.comap f) d := by
  exact fun Z _ _ g s hs => by simpa using h.infer2 hs
end
inductive _root_.Cone.PriceModel.Body.Slide {L} (t : ℝ) :
    {X : Type} →
      Cone.PriceModel.Body .. → Cone.PriceModel.Body .. → Cone.PriceModel.Body L X → Prop
  | refl {X : Type} (b : L.Body X) : Slide t b b b
  |
  add {X : Type} {b c e b' c' e' : L.Body X} (h : Slide t b c e) (k : Slide t b' c' e') :
    Slide t (b + b') (c + c') (e + e')
  |
  comap {X κ : Type} {b c e} (h : Slide t b c e) (f : κ → X) :
    Slide t (b.comap f) (c.comap f) <| e.comap f
  |
  shift {X : Type} {b c e : L.Body X} (h : Slide t b c e) a p :
    Slide t (b.shift a) (c.shift p) <| e.shift <| (1 - t) • a + t • p
  |
  leg {X I} [Finite I] {M₀ M₁ Mm : Cone.PriceModel.Leg ..} (f : I → X → L.K)
    (c₀ c₁ cm : I → L.K) a p (n₀ : ∀ i, c₀ i ≠ 0) (n₁ : ∀ i, c₁ i ≠ 0) (nm : ∀ i, cm i ≠ 0)
    (g₀ : M₀.Gen fun i x => c₀ i * f i x) (g₁ : M₁.Gen fun i x => c₁ i * f i x)
    (gm : Mm.Gen fun i x => cm i * f i x)
    (h :
      ∀ i,
        Real.log (L.av (cm i)) =
          (1 - t) * Real.log (L.av (c₀ i)) + t * Real.log (L.av (c₁ i))) :
    Slide t (M₀.atSite a) (M₁.atSite p) <| Mm.atSite <| (1 - t) • a + t • p
theorem _root_.Plane.slide_tap [Finite X] t (f : X → κ) a p :
    Cone.PriceModel.Body.Slide t (Cone.PriceModel.bodyTap L a f)
      (Cone.PriceModel.bodyTap L p f)
      (Cone.PriceModel.bodyTap L ((1 - t) • a + t • p) f) :=
  by simpa using (Cone.PriceModel.Body.Slide.refl <| Cone.PriceModel.bodyTap L 0 f).shift ..
theorem _root_.Cone.PriceModel.Body.slide_sum {I t} s {b c e : I → L.Body X} :
    (∀ i ∈ s, Cone.PriceModel.Body.Slide t (b i) (c i) <| e i) → Cone.PriceModel.Body.Slide t
    (∑ i ∈ s, b i) (∑ i ∈ s, c i) (∑ i ∈ s, e i) :=
  fun h => by induction s using Finset.induction_on <;>
    simp_all [Cone.PriceModel.Body.Slide.add, Cone.PriceModel.Body.Slide.refl]
variable (b) {I}
def _root_.Cone.PriceModel.Body.batch {n} (s : Finset <| Fin n → X) : L.Body s :=
  ∑ i, b.comap fun x => x.val i
open Classical
variable [Fintype I]
theorem _root_.Cone.Fam.Sim.tpi [CommRing κ] {R} {t u : I → Cone.Fam κ X} : (∀ i, t i |>.Sim R
    <| u i) → t.famTpi.Sim R u.famTpi :=
  fun h => by
    let (i : I) := Fintype.ofFinite (t i).idx
    simp [Cone.Fam.sim_iff] at h ⊢
    let ⟨f, hf⟩ := Classical.axiomOfChoice h
    let a i (p : t.famTpi.idx × u.famTpi.idx) := (p.1 i, p.2 i)
    use fun p => ∏ i, f i (a i p),
      Layout.pure_prod fun i _ => (hf i).1.pull fun _ _ _ h => ⟨h.1 i, h.2 i⟩
    simp_all [Fintype.prod_sum, Finset.prod_mul_distrib, a]
theorem _root_.Cone.PriceModel.Body.gen_sum {L} {b : I → Cone.PriceModel.Body L X} {t}
    (h : ∀ i, (b i).Gen (t i)) : ∑ i, b i |>.Gen <| Function.famTpi t := by
  induction he : Fintype.card I using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    rcases isEmpty_or_nonempty I with _ | hn
    · simp
      apply
        Cone.PriceModel.Body.zero_gen.reindex
          ⟨fun _ i => isEmptyElim i, (), Function.const _ rfl, fun _ => funext isEmptyElim⟩
      exact fun _ => fun _ _ => ⟨Function.const _ isEmptyElim, Function.const.infer1 trivial⟩
      simp
    let i := hn.choice
    rw [Fintype.sum_eq_add_sum_subtype_ne]
    let localVal' := { j // j ≠ i }
    let := (t i).tmul (Function.famTpi fun j : localVal' => t j)
    have : t.famTpi.Sim L.int this ∧ _
    apply Equiv.sim_equiv Equiv.piSplitAt.infer2
    refine fun a p q => ⟨by tauto, fun h j => ?_⟩
    by_cases e : j = i
    subst j
    exact h.1
    exact h.2 <| .mk j e
    exact fun x p => Fintype.prod_eq_mul_prod_subtype_ne.infer2
    exact
      ((h i).add
            (ih.infer1 (he ▸ Fintype.card_subtype_lt <| not_not.mpr rfl) (I := localVal') (h ·)
              rfl)).change
        this.2 this.1
abbrev _root_.Cone.Fam.batch [CommMonoid κ] (t : Cone.Fam κ X) {n} (s : Finset <| Fin n → X) :
    Cone.Fam κ s :=
  Function.famTpi fun i => t.comap fun x => x.val i
variable [CommSemiring κ] [Finite X] {V : ExtendedRiemannHypothesis.View Plane X} {n}
theorem _root_.Cone.Fam.total_view_tmul_encode t (h : V.Separates) x j :
    ((V.famView κ).tmul t).total (V.encode x, j) = t.coeff x j := by
  let := Fintype.ofFinite X
  simp [Cone.Fam.total_apply, h.injective.eq_iff]
theorem _root_.Function.total_batch_encode t (h : V.Separates) {s} w (hw : w ∈ s)
    (j : Fin n → t.idx) :
    (((V.famView κ).tmul t).batch s).total (fun i => (V.encode (w i), j i)) =
      ∏ i, t.coeff (w i) (j i) := by
  rw [Cone.Fam.total_apply, Finset.sum_eq_single <| .mk w hw]
  simp
  intro v _ hv
  let ⟨i, hi⟩ := Function.ne_iff.mp (hv.mt Subtype.ext)
  apply Finset.prod_eq_zero <| Finset.mem_univ i
  simp_all [h.injective.eq_iff]
  simp
end
class _root_.Cone.Costs where
  ord_slide {L X} [Finite X] {t} {b₀ b₁ bm : Cone.PriceModel.Body L X} :
    b₀.Slide t b₁ bm → t ∈ Set.Icc 0 1 → bm.ord ≤ (1 - t) * b₀.ord + t * b₁.ord
theorem _root_.LE.le.antitone_of_convex_bdd {f : FnR ℝ} :
    Set.univ.ConvexOn ℝ f → Filter.atTop.IsBoundedUnder (· ≤ ·) f → Antitone f := by
  intro hf ⟨M, hM⟩ x y hxy
  rcases hxy.eq_or_lt with rfl | h
  rfl
  have := by
    apply
      ge_of_tendsto <|
        tendsto_const_nhds (x := M - _).div_atTop <|
          (Filter.tendsto_atTop_add_const_right _ _) Filter.tendsto_id
    filter_upwards [hM, Filter.eventually_gt_atTop y] with z hz hyz
    exact
      Trans.trans (hf.slope_mono_adjacent trivial trivial h hyz)
        (div_le_div_of_nonneg_right (hz.sub_le_sub_right _) (sub_nonneg.mpr hyz.le))
  grind [div_le_iff₀ <| sub_pos.mpr h]
variable [Finite κ] {L}
theorem _root_.Cone.PriceModel.Body.stage_convex [Cone.Costs] (b : Cone.PriceModel.Body L κ)
    R : Set.univ.ConvexOn ℝ fun r => (b.backed R r).ord - r * R.base :=
        .intro convex_univ fun x _ y _ s t hs ht he => by
        have : s = 1 - t := by linarith
        subst s
        refine
          le_trans
            (sub_le_sub_right
              (Cone.Costs.ord_slide (b₀ := b.backed R x) (b₁ := b.backed R y) ?_ ⟨ht, by grind⟩)
              _)
            ?_
        simp [Cone.PriceModel.Body.backed, Cone.Rows.backs, ← Cone.PriceModel.Body.map_view,
          Cone.PriceModel.Body.view_join]
        refine .add (by solve_by_elim) <| Cone.PriceModel.Body.slide_sum.infer1 fun i _ => ?_
        have hh s : (L.bodyTaps s fun xc => R.equiv xc i) = ∑ a ∈ s, L.bodyTap a _
        induction s using Finset.induction_on
        simp
        rename_i h ih
        rw [h.sum_insert, Finset.singleton_union.infer2.symm, Cone.PriceModel.Body.taps_union,
          Cone.PriceModel.Body.taps_singleton, ih]
        simp_all [Cone.PriceModel.bodyTaps, Cone.PriceModel.Body.slide_sum, add_smul,
          SemigroupAction.mul_smul, Plane.slide_tap]
        exact le_of_eq <| by ring
variable [Nonempty κ] {b c : Cone.PriceModel.Body L κ}
theorem _root_.Cone.PriceModel.Body.FrameLE.stage {d} (h : b.FrameLE c d) R r :
    (b.backed R r).ord ≤ (c.backed R r).ord + d := by
  simpa [Cone.PriceModel.Body.backed, add_comm] using
    h id _ (ExtendedRiemannHypothesis.View.Separates.sep_view (R.backs_separates r))
end
variable {S' ι : Type}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable [Field κ] [Finite ι] {v : AbsoluteValue κ ℝ} (p : v.PlanePrice)
theorem _root_.Function.Price.convexOn_real (L : Layout S' ι) T :
    Set.univ.ConvexOn ℝ fun z => p.real (L.map z) T := by
  use convex_univ
  rintro h - k - a b ha hb hab
  let localVal'' := 1 - b
  obtain rfl : a = localVal''
  linarith
  refine p.real_between L T h k _ (by grind) fun i => ?_
  simp [Plane.width_pair, dist_eq_norm]
  let localVal := localVal'' • h i + b • k i
  let := h i - k i
  grind [show _ - localVal = b • this by module,
    show localVal - k i = localVal'' • this by module, norm_smul, hb.norm_of_nonneg,
    ha.norm_of_nonneg]
theorem _root_.Function.Price.translation L (T : ι → κ) z :
    p.real (L.map (· + z)) T = p.real L T := by
  have aux L z : p.real (L.map (· + z)) T ≤ p.real L T
  by_cases hT : T = 0
  simp_all
  have := Function.ne_iff.mp hT |>.nonempty
  let ⟨x, hx⟩ := Finite.exists_max <| v ∘ T
  let f (t : ℝ) i := (1 - t) • i + z
  have : Filter.Tendsto (fun t => p.real (L.map (f t)) T) ..
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply
    squeeze_zero (by simp) fun t =>
      p.move_on L T _ (· + z) _ fun _ hi hn =>
        (hn (L.finite_supp.mem_toFinset.mpr hi)).elim
  simpa [Plane.width_pair, f] using
    ((by fun_prop) :
          Continuous fun t => ∑ i ∈ L.finite_supp.toFinset, dist (f t i) (i + z) * _).tendsto
      0
  apply le_of_tendsto (this.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [zero_lt_one.Ioc_mem_nhdsGT] with t ht
  have :=
    p.convexOn_real L T |>.2 (Set.mem_univ id) (Set.mem_univ fun _ => t⁻¹ • z) (by grind)
      ht.1.le sub_add_cancel.infer2
  simp at this
  rw [show (1 - t) • id + t • _ = f t by
      ext
      simp [f, ht.1.ne'],
    show L.map (fun _ => _ • z) = Layout.atom _ ι
      by
      ext
      use fun h e => L.separate (by solve_by_elim)
      simp_all] at this
  linarith [mul_le_mul_of_nonneg_left
      (by
        rw [WithBot.coe_le_coe.symm, ← p.val_eq_real _ hT, ← p.val_eq_real _ hT,
          p.val_pure (Layout.at_atom _ T).pure x hx]
        exact p.entry_le_val.infer3 : p.real (Layout.atom (t⁻¹ • z) ι) T ≤ p.real L T)
      ht.1.le]
  apply le_antisymm (by solve_by_elim)
  have := aux (L.map (· + z)) <| -z
  rwa [Layout.map_comp.infer3.symm, show _ ∘ _ = id by grind, Layout.map_id] at this
end
section
open Classical
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {L X Y} [Finite X] {t : Cone.Fam L.K X} {u}
  {b : Cone.PriceModel.Body L X}
theorem _root_.Cone.Fam.Sim.val_le_of_sim :
    t.Sim L.int u → L.price.val u.lay u.total ≤ L.price.val t.lay t.total := fun h => by
      let := Fintype.ofFinite
      let ⟨k, hk, e⟩ := Cone.Fam.sim_iff.mp h
      exact L.price.mono_kernel (hk.hom L.int.subtype) (k · |>.property) fun _ => by simpa
          [Cone.Fam.total_apply, e, Finset.sum_mul] using Finset.sum_comm
theorem _root_.Cone.Costs.ord_eq : b.Gen t → b.ord = L.price.real t.lay t.total := fun h =>
  congrArg _
    (le_antisymm (Cone.Fam.Sim.val_le_of_sim (h.sim b.out_gen.mem))
      (Cone.Fam.Sim.val_le_of_sim (b.out_gen.sim h.mem)))
theorem _root_.Cone.PriceModel.Body.Gen.sep_sim_view :
    b.Gen t →
      b.Sep →
        ∃ V, V.Separates ∧ t.Sim L.int (ExtendedRiemannHypothesis.View.famView L.K V) :=
            fun h ⟨V, hb, hV⟩ => .intro V ⟨by assumption, Cone.PriceModel.Body.view_gen ..
                |>.le_iff h
            (b.nonneg.le_add_of_nonneg_left.trans hb)⟩
section
variable [Nonempty X]
theorem _root_.Cone.PriceModel.Body.Gen.total_ne_zero : b.Gen t → b.Sep → t.total ≠ 0 :=
    fun h hb => by
  cases nonempty_fintype X
  let ⟨V, hV, hs⟩ := h.sep_sim_view hb
  intro he
  have := hs.val_le_of_sim
  simp [he, L.price.val_eq_bot] at this
  have := this.congrFun (V.encode (Classical.arbitrary X))
  simp_all [Cone.Fam.total_apply, hV.injective.eq_iff]
theorem _root_.Cone.PriceModel.Body.Gen.val_ord (h : b.Gen t) (hb : b.Sep) :
    L.price.val t.lay t.total = b.ord := by
  simpa [Cone.Costs.ord_eq h] using L.price.val_eq_real.infer1 (h.total_ne_zero hb)
theorem _root_.Cone.Costs.ord_mono : b.Sep → b ≤ u → b.ord ≤ u.ord := fun hb h => by
  apply WithBot.coe_le_coe.mp
  exact
    Trans.trans
      (b.out_gen.val_ord hb ▸ Cone.Fam.Sim.val_le_of_sim (b.out_gen.le_iff u.out_gen h))
      L.price.val_le_real.infer2
end
variable [Finite Y]
theorem _root_.Equiv.ord_equiv (b : L.Body Y) (e : X ≃ Y) : (b.comap e).ord = b.ord := by
  rw [Cone.Costs.ord_eq rfl]
  exact congrArg.infer1 <| funext fun i => finsum_comp_equiv e (f := fun x => b.out.coeff x i)
theorem _root_.Cone.Costs.ord_shift (b : L.Body X) a : (b.shift a).ord = b.ord :=
  Trans.trans (Cone.Costs.ord_eq rfl) (L.price.translation ..)
variable [Nonempty X]
theorem _root_.Cone.PriceModel.Body.Sep.ord_prod [Nonempty Y] {c : L.Body Y} :
    b.Sep → c.Sep → (b.comap Prod.fst + c.comap Prod.snd).ord = b.ord + c.ord := fun hb hc => by
      cases nonempty_fintype X
      cases nonempty_fintype Y
      rw [Cone.Costs.ord_eq (b.out_gen.comap.infer1.add (c.out_gen.comap Prod.snd))]
      refine
        Eq.trans ?_ <|
          L.price.real_tmul _ _ (b.out_gen.total_ne_zero hb) (c.out_gen.total_ne_zero hc)
      congr
      exact funext fun _ => by simp [Cone.Fam.total_apply, Fintype.sum_prod_type,
          Finset.sum_mul_sum]
theorem _root_.Cone.Costs.ord_pi [Fintype κ] {X : TyOn κ} [Finite.Each X] [Nonempty.Each X]
    {b : ∀ i, L.Body _} : (∀ i, b i |>.Sep) → (∑ i, (b i).comap fun x : ∀ i, X i => x i).ord
        = ∑ i, (b i).ord :=
  fun hb => by
    let (i : κ) := Fintype.ofFinite <| X i
    rw [Cone.Costs.ord_eq (Cone.PriceModel.Body.gen_sum (by solve_by_elim))]
    refine
      Eq.trans ?_ <|
        L.price.real_tpi _ fun i => Cone.PriceModel.Body.Gen.total_ne_zero (b i).out_gen <| hb i
    congr
    exact funext fun _ => by simp [Cone.Fam.total_apply, Fintype.prod_sum]
variable (L X)
theorem _root_.Cone.PriceModel.ord_taps :
    u.Nonempty →
      (Cone.PriceModel.bodyTaps L u (id : X → X)).ord =
        u.flatWidth * Real.log (Nat.card X) := by
  intro hs
  let := Fintype.ofFinite
  let V : ExtendedRiemannHypothesis.View Plane X := id.viewCopies u
  have : Cone.PriceModel.bodyTaps .. |>.Gen (V.famView L.K) := rfl
  rw [WithBot.coe_eq_coe.symm, ← this.val_ord hs.sep_taps,
    (funext fun _ => by grind [Cone.Fam.total_apply, Finset.sum_apply] :
      (ExtendedRiemannHypothesis.View.famView ..).total =
        ∑ x, (if · = V.encode x then (1 : L.K) else 0)),
    L.price.direct hs]
  simp [L.price.val_delta, ExtendedRiemannHypothesis.soft_const]
  intro _ ⟨x, y, h⟩
  rcases Quotient.exists_rep.infer1, Quotient.exists_rep.infer1 with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact (Classical.not_imp.mp fun e => h (ha.symm.trans ((Quotient.sound e).trans hb))).1
  intro a ha i j x y hx hy h
  simp_all
  tauto
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (X)
theorem _root_.Tensor.bits_nonneg : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos <| Nat.card X with h | h
  simp_all
  exact Real.logb_nonneg (by norm_num) <| mod_cast h
theorem _root_.Equiv.bits_congr {X Y} : X ≃ Y → bits X = bits Y := fun e => by simp_all
    [bits, Nat.card_congr e]
section
variable [Fintype X]
theorem _root_.Tensor.bits_eq : bits X = Real.logb 2 (Fintype.card X) := by simp [bits]
section
variable [Nonempty X]
theorem _root_.Tensor.bits_le_iff r : bits X ≤ r ↔ Fintype.card X ≤ (2 : ℝ) ^ r := by
  rw [Tensor.bits_eq, Real.logb_le_iff_le_rpow (by norm_num) <| Nat.cast_pos.mpr Fintype.card_pos]
theorem _root_.Tensor.rpow_bits : (2 : ℝ) ^ bits X = Fintype.card X := by
  rw [Tensor.bits_eq,
    Real.rpow_logb two_pos one_lt_two.ne' <| Nat.cast_pos.mpr Fintype.card_pos]
end
theorem _root_.Tensor.card_le_rpow_bits : Fintype.card X ≤ (2 : ℝ) ^ bits X := by
  rcases isEmpty_or_nonempty X
  simp
  positivity
  rw [Tensor.rpow_bits]
end
theorem _root_.Tensor.bits_subsingleton [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X <;> simp [bits]
theorem _root_.Tensor.bits_bool : bits Bool = 1 := by norm_num [Tensor.bits_eq]
variable (I : Type) [Finite X]
theorem _root_.Tensor.bits_fun : bits (X → I) = Nat.card X * bits I := by
  simp [bits, Nat.card_fun, Real.logb_pow]
theorem _root_.Tensor.bits_prod [Finite I] [Nonempty X] [Nonempty I] :
    bits (X × I) = bits X + bits I := by
  simp [bits,
    Real.logb_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
variable {n I}
def _root_.Function.wordType (f : n.Fin → I) : I → Fin (n + 1) := fun i =>
  ⟨_, by
    simpa using Subtype.val_injective.card_le_card_of_injective fun j : { j // f j = i } => j.val⟩
theorem _root_.Eq.perm_of_wordType_eq {f g : Fin n → I} :
    f.wordType = g.wordType → ∃ e : Equiv.Perm _, ∀ j, g (e j) = f j := fun h => by
      classical
      have hc i : Fintype.card { j // f j = i } = Fintype.card { j // g j = i }
      simp only [Nat.card_eq_fintype_card.symm]
      exact congrArg Fin.val h.congrFun.infer1
      exact .intro _ <| Equiv.ofFiberEquiv_map fun xc => Fintype.equivOfCardEq (hc xc)
theorem _root_.Nat.eventually_poly_le k {ε : ℝ} :
    0 < ε → ∀ᶠ n in Filter.atTop, (n + 1 :) ^ k ≤ (2 : ℝ) ^ (ε * n) := fun hε => by
      let r := (2 : ℝ) ^ ε
      have : 1 < r := Real.one_lt_rpow (by norm_num) hε
      have hr0 := zero_lt_one.trans this
      filter_upwards [Filter.tendsto_add_atTop_nat.infer1.eventually
          ((this.tendsto_pow_const_div_const_pow_of_one_lt k).eventually
              (ge_mem_nhds <| (by simpa)) :
            ∀ᶠ m : ℕ in Filter.atTop, _ ≤ 1 / r)] with
        n hn
      have := div_le_iff₀ hr0.pow_pos.infer1 hn
      rwa [pow_succ', mul_assoc.infer3.symm, one_div, hr0.ne'.inv_mul_cancel₀, one_mul, ←
        Real.rpow_mul_natCast (by norm_num)] at this
variable (I)
theorem _root_.LT.lt.eventually_bits_types [Finite I] :
    0 < n → ∀ᶠ ε in Filter.atTop, bits (I → Fin (ε + 1)) ≤ n * ε := fun hε => by
      classical
      let := Fintype.ofFinite I
      exact (Nat.eventually_poly_le.infer1 hε).mono fun ε hn => by rwa
          [Tensor.bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
end
open Classical
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {X} (L₁ : Layout κ X)
abbrev _root_.Layout.scoreKeys :=
  Σ a : L₁.supp, L₁.Leg a.1
noncomputable instance [Finite X] : Fintype L₁.scoreKeys := by
  haveI : Finite L₁.supp := L₁.finite_supp
  exact Fintype.ofFinite.infer1
abbrev _root_.Layout.scoreSector n :=
  L₁.scoreKeys → Fin (n + 1)
variable {n} (L : Layout κ X)
def _root_.Layout.sect (x : n.Fin → X) : L.scoreSector n := fun k =>
  Function.wordType (L.coord k.1.1 <| x ·) k.2
variable [Finite X] {L}
def _root_.Layout.scoreSector.scoreMask K [Zero K] [One K] :
    L.scoreSector n → (n.Fin → X) → K := fun q x => if L.sect x = q then 1 else 0
def _root_.Layout.scoreSector.sample [Nonempty X] (q : L.scoreSector n) :=
  L.sect.invFun q
def _root_.Layout.scoreSector.scorePiece {K} [CommSemiring K] (q : L.scoreSector n) T :=
  n.tpow T * q.scoreMask K
end
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Cone.PriceAt.diag [Field κ] [Finite S'] (p : Cone.PriceAt κ) (D : Layout _ S') T d₀
    d₁ {t} (ht : t ∈ Set.Icc 0 1) (hd₀ : D.Pure d₀) (hd₁ : D.Pure d₁) (n₀ : ∀ x, d₀ x ≠ 0)
    (n₁ : ∀ x, d₁ x ≠ 0)
    (hn : ∀ x, (1 - t) * Real.log (p.av (d₀ x)) + t * Real.log (p.av (d₁ x)) = 0) :
    p.price.real (D.map ((1 - t) • @Prod.fst Plane Plane + t • @Prod.snd Plane Plane)) T ≤
      (1 - t) * p.price.real (D.map Prod.fst) (T * d₀) +
        t * p.price.real (D.map Prod.snd) (T * d₁) := by
  by_cases hT : T = 0
  simp_all
  let ⟨x, hx⟩ := Function.ne_iff.mp hT
  have : Nonempty S' := ⟨x⟩
  let M := D.map fun x => (1 - t) • x.1 + t • x.2
  let s := Insert.insert 0 M.finite_supp.toFinset
  have : s.Nonempty := Finset.insert_nonempty.infer2
  let c := s.flatWidth * Fintype.card D.scoreKeys
  have lim b :=
    tendsto_const_nhds (x := b).add ((Real.tendsto_log_linear 1 zero_le_one).const_mul c)
  simp at lim
  refine lim.infer1.ge_of_tendsto <| (Filter.eventually_gt_atTop 0).mono fun n nh => ?_
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr nh)
  rw [mul_add, mul_div_assoc.infer3.symm, mul_div_cancel₀ _ (by positivity)]
  have ep : ∑ q : D.scoreSector n, q.scorePiece T = n.tpow T := funext fun _ => by simp
      [Layout.scoreSector.scorePiece, Layout.scoreSector.scoreMask]
  let ⟨q, hq, h⟩ :=
    p.price.exists_term_real this ((M.supp_pow n).trans (by simp [s]))
      (ep.trans_ne (hT.tpow_ne_zero n))
  rw [ep, Gauss.real_tpow _ _ hT] at h
  refine h.trans (add_le_add ?_ ?_)
  have := sub_nonneg.mpr ht.2
  simp only [M, Layout.map_pi.infer2.symm]
  apply
    le_trans <|
      p.price.convexOn_real.infer2 |>.2 (Set.mem_univ Prod.fst) (Set.mem_univ Prod.snd) this ht.1
        sub_add_cancel.infer2
  have piece {d} (hd : D.Pure d) (hn : ∀ x, d x ≠ 0) f :
    ∑ i, Real.log (p.av (d (q.sample i))) +
        p.price.real ((D.pow n).map f) (q.scorePiece T) ≤
      n * p.price.real (D.map f) (T * d) := by
    let z := n.tpow d q.sample
    have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hn.infer1
    have : T * d ≠ 0 := Function.ne_iff.mpr ⟨x, hx.mul_ne_zero (hn x)⟩
    rw [← (by simp [z, Real.log_prod, hn] : Real.log (p.av z) = ∑ i, Real.log.infer1), ←
      Gauss.real_smul _ _ hz hq, ← Gauss.real_tpow _ _ this, Layout.pow, Layout.pow,
      Layout.map_pi.infer2.symm, WithBot.coe_le_coe.symm, ←
      p.price.val_eq_real _ (hz.smul_ne_zero hq), ←
      p.price.val_eq_real _ (this.tpow_ne_zero n)]
    have : (D.pow n).Pure (q.scoreMask κ) :=
      Layout.Local.layoutPure_eq
        (Layout.local_pi fun k =>
          (by intro x y h
              unfold Layout.sect
              beta_reduce
              rw [funext (fun j => D.at_coord _ _ _ (h j))] : D.pow n |>.At ..).local_atom)
        fun _ _ _ _ => Layout.refl.infer3
    apply p.price.val_le_of_pull_mul Layout.local_id.infer1 <| this.map f
    intro
    unfold Layout.scoreSector.scoreMask
    split <;> simp
    intro x
    simp [Layout.scoreSector.scorePiece, Layout.scoreSector.scoreMask, Finset.prod_mul_distrib]
    split
    rename_i hx
    have : D.sect q.sample = D.sect x := Trans.trans (Function.invFun_eq (by solve_by_elim)) hx.symm
    have : z = n.tpow d x
    let ⟨c, f, hf, e⟩ := hd.factor D.finite_supp.toFinset (by simp)
    simp only [z, Tensor.tpi_apply, e, Finset.prod_mul_distrib]
    congr 1
    simp_rw [Finset.prod_comm (s := Finset.univ)]
    refine rfl.prod_congr fun a ha => ?_
    let ⟨σ, hσ⟩ :=
      Eq.perm_of_wordType_eq
        (funext fun k => this.congrFun ⟨⟨a, by simp_all⟩, k⟩ :
          Function.wordType (fun i => D.coord ..) = Function.wordType fun i => D.coord ..)
    exact σ.prod_equiv _ _ fun i => hf a _ _ <| D.coord_eq_iff.infer3 (by grind)
    simp_all
    ring
    simp
  have := ht.1
  have := Finset.sum_eq_zero (s := Finset.univ) fun i _ => hn (q.sample i)
  rw [Finset.sum_add_distrib, Finset.mul_sum.infer3.symm, Finset.mul_sum.infer3.symm] at this
  linear_combination (1 - t) * piece hd₀ n₀ Prod.fst + t * piece hd₁ n₁ Prod.snd - this
  simp [c, mul_assoc]
section
  -- From OAI/NumberTheory/Beal/Cone/Rear.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/Cone/Back.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/Cone/Entropy.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
open Topology
section
variable {S T} (I : Cone.Sector)
def _root_.Real.proofTail (r : ℝ) :=
  I.rear.image (r • ·)
theorem _root_.Cone.Sector.rear_ne : I.rear.Nonempty :=
  Finset.insert_nonempty.infer2
theorem _root_.Cone.Proof.tail_ne r : Real.proofTail I r |>.Nonempty :=
  I.rear_ne.image.infer1
theorem _root_.Finset.Nonempty.top_union (hs : S.Nonempty) (ht : T.Nonempty) s :
    s.topTemp (S ∪ T) = Max.max (s.topTemp S) (Real.topTemp T s) := by
  simp [Real.topTemp, hs, ht, Finset.sup'_union]
theorem _root_.LE.le.top_smul (hr : 0 ≤ T) s :
    s.topTemp (S.image (T • ·)) = T * Real.topTemp S s := by
  simp [Real.topTemp, hr.mul₀_sup']
theorem _root_.Cone.Proof.neg_smul (S : Finset Plane) (r : ℝ) :
    (S.image (r • ·)).image (-·) = (S.image (-·)).image (r • ·) := by
  simp [Finset.image_image, Function.comp_def]
theorem _root_.Cone.Proof.width_mono :
    S.Nonempty → S ⊆ T → S.flatWidth ≤ Finset.flatWidth T := fun hs h => by
      simp [Cone.width_eq_integral_add]
      apply add_le_add <;>
        apply
          MeasureTheory.integral_mono Finset.integrable_topTemp.infer1
              Finset.integrable_topTemp.infer1
      exact hs.topTemp_mono h
      exact Finset.Nonempty.topTemp_mono hs.image.infer1 h.image_subset_image
def _root_.Real.proofX (u : ℝ) :=
  (1 + Max.max u 0)⁻¹
theorem _root_.Real.xpos u : 0 < Real.proofX u := by
  unfold Real.proofX
  positivity
def _root_.Real.proofHigh s u :=
  (s - u) * Real.proofX u
def _root_.Real.proofLow s u :=
  -(s + 1) * Real.proofX u + 1
theorem _root_.Cone.Proof.top_both s :
    s.topTemp I.rear = Max.max (-1) (Max.max (s.proofHigh I.hi) (Real.proofHigh (-s) (-I.lo))) ∧
      s.topTemp (I.rear.image (-·)) =
        Max.max 1 (Max.max (s.proofLow I.hi) (Real.proofLow (-s) (-I.lo))) := by
  have e d u :
    s.topTemp (d.rearSide u) = Real.proofHigh (d * s) u ∧
      s.topTemp ((d.rearSide u).image (-·)) = Real.proofLow (d * s) u
  have : u.proofX - 1 ≤ -u * u.proofX
  unfold Real.proofX
  field_simp
  grind
  simp [Real.rearSide, Real.temp, show _⁻¹ = u.proofX from rfl, Real.proofHigh, Real.proofLow]
  grind
  have this d u : Real.rearSide d u |>.Nonempty := Finset.insert_nonempty.infer2
  have aux S (h : S.Nonempty) a :
    s.topTemp (Insert.insert a S) = Max.max (s.temp a) (s.topTemp S) := by
    simp_all [Real.topTemp]
  simp_all [Cone.Sector.rear, Finset.image_union, Finset.Nonempty.top_union]
theorem _root_.Finset.Nonempty.width_tail_sub (hs : S.Nonempty) (ht : T.Nonempty) :
    Filter.atTop.Tendsto
          (fun r =>
            Finset.flatWidth (S ∪ r.proofTail I) - Finset.flatWidth (T ∪ Real.proofTail I r))
          (𝓝 (I.w S - I.w T)) := by
  have top_limit {S T B} (hs : S.Nonempty) (ht : T.Nonempty) (hb : B.Nonempty) {W}
    (hw : W.MeasurableSet)
    (h : ∀ᵐ s ∂Cone.slopeVol, (s ∈ W → s.topTemp B < 0) ∧ (s ∉ W → 0 < s.topTemp B)) :
    Filter.atTop.Tendsto
      (fun r : ℝ =>
        ∫ s, s.topTemp (S ∪ B.image (r • ·)) ∂Cone.slopeVol -
          ∫ s, s.topTemp (T ∪ B.image (r • ·)) ∂Cone.slopeVol)
      (𝓝 (∫ s in W, s.topTemp S ∂Cone.slopeVol - ∫ s in W, s.topTemp T ∂Cone.slopeVol))
  simp_rw [← S.integrable_topTemp.restrict.integral_sub T.integrable_topTemp.restrict,
    hw.integral_indicator.symm, ←
    MeasureTheory.integral_sub Finset.integrable_topTemp.infer1
        Finset.integrable_topTemp.infer1]
  refine
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence.infer1
      (.of_forall (by fun_prop)) ?_ (S.integrable_topTemp.sub T.integrable_topTemp).abs ?_
  exact .of_forall fun r => .of_forall fun s => by
    simpa [hs.top_union hb.image.infer1, ht.top_union hb.image.infer1] using
    abs_max_sub_max_le_abs.infer3
  filter_upwards [h] with s k
  simp [hs.top_union hb.image.infer1, ht.top_union hb.image.infer1]
  apply tendsto_const_nhds.congr'
  by_cases hmem : s ∈ W
  rw [hmem.indicator_of_mem]
  have := Filter.tendsto_id.atTop_mul_const_of_neg <| k.1 hmem
  filter_upwards [Filter.eventually_ge_atTop 0, this.eventually_le_atBot.infer1,
    this.eventually_le_atBot _] with r this h₁ h₂
  erw [this.top_smul, h₁.max_eq_left, h₂.max_eq_left]
  rw [hmem.indicator_of_notMem]
  have := Filter.tendsto_id.atTop_mul_const <| k.2 hmem
  filter_upwards [Filter.eventually_ge_atTop 0, this.eventually_ge_atTop.infer1,
    this.eventually_ge_atTop _] with r this h₁ h₂
  erw [this.top_smul, h₁.max_eq_right, h₂.max_eq_right, sub_self]
  have :=
    (top_limit hs ht I.rear_ne I.measurableSet
          (by
            have k u : ∀ᵐ s ∂Cone.slopeVol, s ≠ u := by simp [MeasureTheory.ae_iff]
            filter_upwards [k I.lo, k I.hi]
            simp [Cone.Proof.top_both.infer2, Cone.Sector.mem_iff, Real.proofHigh,
                mul_pos_iff_of_pos_right Real.xpos.infer1, mul_neg_iff]
            grind [Real.xpos] :
            ∀ᵐ s ∂Cone.slopeVol,
              (s ∈ I → Real.topTemp.infer2 < 0) ∧ (s ∉ I → 0 < Real.topTemp.infer2))).add
      (top_limit (hs.image (-·)) (ht.image (-·)) (I.rear_ne.image
          (-·)) MeasurableSet.empty <| by
        simp [Cone.Proof.top_both.infer2])
  simp at this
  exact this.congr fun _ => by
    simp [Cone.width_eq_integral_add, Finset.image_union, Real.proofTail,
        Cone.Proof.neg_smul,
    add_sub_add_comm]
end
variable {L}
section
attribute [local instance 1] Fintype.ofFinite
variable {r X Y} (d : Cone.PriceModel.Body L X)
variable {b₀ b₁ bm : Cone.PriceModel.Body L κ} in
theorem _root_.Cone.Proof.slide_ord [Finite κ] (hs : b₀.Slide r b₁ bm) (ht : r ∈ Set.Icc 0 1) :
    bm.ord ≤ (1 - r) * b₀.ord + r * b₁.ord := by
  obtain ⟨I, _, D, um, d₀, d₁, g₀, g₁, gm, h₀, h₁, n₀, n₁, h⟩ :
    ∃ (I : Type) (_ : Finite I) (D : Layout ..) (um : _) (d₀ d₁ : _),
      b₀.Gen ⟨I, D.map Prod.fst, fun x => um x * d₀⟩ ∧
        b₁.Gen ⟨I, D.map Prod.snd, fun x => um x * d₁⟩ ∧
          bm.Gen ⟨I, D.map fun a => (1 - r) • a.1 + r • a.2, um⟩ ∧
            D.Pure d₀ ∧
              D.Pure d₁ ∧
                (∀ i, d₀ i ≠ 0) ∧
                  (∀ i, d₁ i ≠ 0) ∧
                    ∀ i, (1 - r) * Real.log (L.av (d₀ i)) + r * Real.log (L.av (d₁ i)) = 0
  induction hs with
  | refl b =>
    let (a : Plane) := (a, a)
    refine
      ⟨_, inferInstance, b.out.lay.map this, b.out.coeff, 1, 1, ?_, ?_, ?_,
          Layout.pure_const.infer2,
        Layout.pure_const.infer2, by simp⟩
    all_goals
      simpa [← Layout.map_comp, Function.comp_def, this, ← add_smul,
        show (fun x : Plane => x) = id from rfl] using b.out_gen
  | add _ _ ih₁
    ih₂ =>
    let ⟨I, _, ⟨D, um, ⟨d₀, d₁, ⟨g₀, g₁, ⟨gm, h₀, ⟨h₁, ⟨n₀, n₁, h⟩⟩⟩⟩⟩⟩⟩ := ih₁
    let ⟨J, _, ⟨D', um', ⟨d₀', d₁', ⟨g₀', g₁', ⟨gm', h₀', ⟨h₁', ⟨n₀', n₁', h'⟩⟩⟩⟩⟩⟩⟩ := ih₂
    refine
      ⟨_, inferInstance, _, fun x => Function.tensorTmul (um x) <| um' x, _, _, ?_, ?_, ?_,
        h₀.tmul h₀', h₁.tmul h₁', ?_⟩
    all_goals simp [Pi.mul_def, mul_mul_mul_comm]
    exact g₀.add g₀'
    exact g₁.add g₁'
    exact gm.add gm'
    grind [Real.log_mul (L.av.ne_zero n₀.infer1) (L.av.ne_zero n₀'.infer1),
      Real.log_mul (L.av.ne_zero n₁.infer1) (L.av.ne_zero n₁'.infer1)]
  | comap _ f ih =>
    let ⟨I, _, ⟨D, um, ⟨d₀, d₁, ⟨g₀, g₁, ⟨gm, h⟩⟩⟩⟩⟩ := ih
    exact ⟨I, inferInstance, ⟨D, _, ⟨d₀, d₁, ⟨g₀.comap f, ⟨g₁.comap f, gm.comap f, h⟩⟩⟩⟩⟩
  | shift _ a p
    ih =>
    let ⟨I, _, ⟨D, um, ⟨d₀, d₁, ⟨g₀, g₁, ⟨gm, h₀, ⟨h₁, h⟩⟩⟩⟩⟩⟩ := ih
    let (x : Plane × Plane) := (x.1 + a, x.2 + p)
    refine ⟨I, inferInstance, _, um, d₀, d₁, ?_, ?_, ?_, h₀.map this, h₁.map this, h⟩
    simpa [Cone.PriceModel.Body.shift, Cone.Fam.map, ← Layout.map_comp, Function.comp_def] using
      g₀.map.infer1
    simpa [Cone.PriceModel.Body.shift, Cone.Fam.map, ← Layout.map_comp, Function.comp_def] using
      g₁.map.infer1
    simpa [Cone.PriceModel.Body.shift, Cone.Fam.map, ← Layout.map_comp, Function.comp_def, this,
      add_add_add_comm] using gm.map.infer1
  | @leg κ I _ _ _ _ f c₀ c₁ cm a p n₀ n₁ nm g₀ g₁
    gm =>
    let (c : I → L.K) x i := c i * f i x
    have e c x i : this c x i = this cm x i * (c i / cm i)
    grind
    refine
      ⟨I, inferInstance, .atom (a, p) _, this cm, c₀ / cm, c₁ / cm, ?_, ?_, ?_,
        Layout.at_atom.infer2 |>.pure, Layout.at_atom.infer2.pure, by simp_all, by simp_all,
        ?_⟩
    simpa [← e, Pi.mul_def] using g₀.atSite a
    simpa [← e, Pi.mul_def] using g₁.atSite p
    simpa using gm.atSite.infer1
    intro
    simp
    rw [Real.log_div (L.av.pos (n₀ _)).ne' (L.av.pos (nm _)).ne',
      Real.log_div (L.av.pos (n₁ _)).ne' (L.av.pos (nm _)).ne']
    grind
  rw [Cone.Costs.ord_eq gm, Cone.Costs.ord_eq g₀, Cone.Costs.ord_eq g₁]
  convert L.core.diag D _ _ _ ht h₀ h₁ n₀ n₁ h <;>
    (exact funext fun _ => by simp [Cone.Fam.total_apply, Finset.sum_mul])
section
variable {b c : Cone.PriceModel.Body L X} {t u}
theorem _root_.Cone.PriceModel.Body.Gen.frame_contract [Fintype u.idx] (ht : b.Gen t)
    (hu : c.out.Sim L.int u) A (e : ∀ x j, t.coeff x j = ∑ i, u.coeff x i * A (i, j))
    {d : ℝ} : L.price.val (u.lay.prod t.lay) A ≤ d → b.FrameLE c d := fun hd Y _ _ f s hs => by
      rw [WithBot.coe_le_coe.symm, ←
        Cone.PriceModel.Body.Gen.val_ord (s.out_gen.add (ht.comap f)) hs.add_right.infer1]
      apply
        Cone.PriceModel.Body.Gen.val_ord (s.out_gen.add (c.out_gen.comap f)) hs.add_right.infer1 ▸
          le_trans.infer1
            (add_le_add (Cone.Fam.Sim.val_le_of_sim (s.out.sim_refl.tmul (hu.comap f))) hd)
      rw [← L.price.val_tmul]
      refine
        L.price.val_le_of_pull_contract u.lay (fun p => ((p.1.1, p.2), (p.2, p.1.2))) _
          ?_ Layout.pure_const.infer2 (fun _ => map_one.infer1.le) ?_
      exact fun _ => by simp_all
      intro
      simp [Cone.Fam.total_apply, e, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      apply Finset.sum_comm
theorem _root_.Cone.PriceModel.Body.Sep.exists_frame [Finite X] (hc : c.Sep)
    (b : Cone.PriceModel.Body ..) : ∃ d, b.FrameLE c d := by
  let ⟨V, hV, hs⟩ := c.out_gen.sep_sim_view hc
  refine
    .intro _
      <| b.out_gen.frame_contract hs ((ExtendedRiemannHypothesis.View.famView ..).tmul b.out).total
        ?_ L.price.val_le_real.infer2
  simp_all [b.out.total_view_tmul_encode]
theorem _root_.Cone.PriceModel.Body.FrameLE.frame_shift (h : b.FrameLE c t) a :
    b.shift a |>.FrameLE (c.shift a) t := by
  intro Y _ _ f s hs
  have := h f _ (hs.shift (-a))
  rw [← Cone.Costs.ord_shift.infer1 a, ← Cone.Costs.ord_shift (_ + _) a] at this
  simp_all
section
variable {M N : L.Leg X} {f g : κ → X → L.K} {a p}
theorem _root_.Cone.PriceModel.Leg.Gen.proofSend [Fintype κ] (hf : M.Gen f) (d : κ → L.K)
    (hg : ∀ i, g i ∈ N.space) (e : ∀ i x, f i x = g i x * d i) {r : ℝ} (hr : Real.soft
        (Dist.dist a p) (fun i => Real.logBot (L.av (d i))) ≤ r) : (M.atSite p).FrameLE
        (N.atSite a) r := by
  have := L.price.val_diag a p d
  rw [Plane.width_pair] at this
  apply
    Cone.PriceModel.Body.Gen.frame_contract (hf.atSite p)
        (by
          exact N.exists_gen.elim fun _ ⟨_, h⟩ =>
            N.atSite.infer1.out_gen.sim h.atSite.infer1.mem |>.trans <| h.sim a hg)
        _ _ <|
      this.trans_le hr
  simp_all
theorem _root_.Cone.Costs.leg_discount a u (hu : u ≠ 0)
    (h : ∀ f ∈ M.space, u • f ∈ N.space) :
    (M.atSite a).FrameLE (N.atSite a) (-Real.log (L.av u)) := by
  let ⟨_, _, hf⟩ := M.exists_gen
  apply hf.proofSend.infer1 (fun i => h _ (hf.mem i))
  intro i x
  rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, hu.mul_inv_cancel₀, one_mul]
  simp [ExtendedRiemannHypothesis.soft_zero,
    Ne.logBot_of_ne_zero (inv_ne_zero (L.av.ne_zero hu))]
variable [Finite X]
theorem _root_.Cone.Costs.wire [Fintype κ] (hg : M.Gen f) (v : X → Y)
    (hv : ∀ x x', v x = v x' → ∀ i, f i x = f i x') (s : FnR κ)
    (hs : ∀ i x, L.av (f i x) ≤ Real.exp (-s i)) (hne : a ≠ p) :
    L.bodyTap a v + M.atSite p |>.FrameLE (L.bodyTap a v) <|
      Dist.dist a p * Real.log (∑ i, Real.exp (-s i / Dist.dist a p)) := by
  suffices h : M.atSite.infer1.FrameLE ((L.legTap v).atSite a) _ by
    simpa using h.add_left (L.bodyTap a v)
  choose d hd using fun i => L.core.onto.infer1 Real.exp_pos.infer1
  apply hg.proofSend (g := fun i x => f i x / d i)
  refine fun i => ⟨fun x => L.core.mem_int.mpr ?_, by tauto⟩
  simpa [hd] using (div_le_one Real.exp_pos.infer1).mpr (by solve_by_elim)
  intros
  rw [div_mul_cancel₀]
  apply L.av.ne_zero_iff.mp
  simp_all
  simp_all
  cases isEmpty_or_nonempty κ
  simp
  simp [Real.soft, hne, Real.scaleBot_coe, div_eq_inv_mul]
  rw [Ne.logBot_of_ne_zero (by positivity)]
  rfl
end
variable {S} {f : X → Y}
section
def _root_.Cone.PriceModel.Body.Holds c :=
  d + c ≤ d
section
variable (h : b.Holds c) {d}
include h
def _root_.Cone.PriceModel.Body.Holds.eq :=
  h.le_antisymm (b.le_add c)
theorem _root_.Cone.PriceModel.Body.Holds.mono : d ≤ c → b.Holds d := fun hd =>
  (le_rfl.add_le_add hd).trans h
theorem _root_.Cone.PriceModel.Body.Holds.left d : Cone.PriceModel.Body.Holds (d + b) c := by
  grind [Cone.PriceModel.Body.Holds, h.eq]
theorem _root_.Cone.PriceModel.Body.Holds.right d : Cone.PriceModel.Body.Holds (b + d) c := by
  simpa [add_comm] using h.left.infer1
theorem _root_.Cone.PriceModel.Body.Holds.comap (f : Y → X) :
    Cone.PriceModel.Body.Holds (b.comap f) <| c.comap f := by
  rw [Cone.PriceModel.Body.Holds, Cone.PriceModel.Body.comap_add.infer3.symm, h.eq]
end
variable [Finite X] {g g' : X → κ}
theorem _root_.Cone.Proof.holds_view {V : ExtendedRiemannHypothesis.View Plane X} :
    Cone.PriceModel.Body.Holds (L.bodyView V) (L.bodyView V) :=
  Cone.PriceModel.Body.view_add_self .. |>.le
theorem _root_.Cone.Proof.holds_taps :
    Cone.PriceModel.Body.Holds (L.bodyTaps S f) (L.bodyTaps S f) :=
  Cone.Proof.holds_view
theorem _root_.Cone.PriceModel.Body.Holds.union :
    b.Holds (L.bodyTaps S f) →
      b.Holds (L.bodyTaps t f) → b.Holds (L.bodyTaps (S ∪ t) f) := by
  exact fun h => by grind [Cone.PriceModel.Body.taps_union, Cone.PriceModel.Body.Holds, h.eq]
theorem _root_.Cone.PriceModel.Body.Holds.swap :
    b.Holds (L.bodyTaps S f) →
      (∀ x y, f x = f y → (g x = g y ↔ g' x = g' y)) →
        b + L.bodyTaps S g = b + L.bodyTaps S g' := fun h he => h.eq ▸ by
          simp [add_assoc, Cone.PriceModel.bodyTaps, ← Cone.PriceModel.Body.view_sup]
          congr 2
          ext
          simp_all
theorem _root_.Cone.Proof.taps_congr (he : ∀ x y, f x = f y ↔ g x = g y) :
    L.bodyTaps S f = L.bodyTaps S g := by
  unfold Cone.PriceModel.bodyTaps
  congr 1
  ext
  simp_all
theorem _root_.Cone.Proof.taps_split [Fintype κ] {Z : TyOn κ} (g : ∀ i, X → Z i) : (∀ x y, f x
    = f y ↔ ∀ i, g i x = g i y) → L.bodyTaps S f = ∑ i, L.bodyTaps S (g i) :=
  fun h => by
    simp [Cone.PriceModel.bodyTaps, ← Cone.PriceModel.Body.view_join]
    congr
    ext
    simpa [h] using forall_comm
theorem _root_.Cone.Proof.taps_insert p S (f : X → Y) :
    L.bodyTaps (Insert.insert p S) f = L.bodyTap p f + L.bodyTaps S f := by
  rw [Finset.singleton_union.infer2.symm, Cone.PriceModel.Body.taps_union,
    Cone.PriceModel.Body.taps_singleton]
end
variable [FiniteNE X] (hb : b.Sep) (hs : S.Nonempty) (h : b.Holds (L.bodyTaps S f))
include hb hs h
theorem _root_.Finset.Nonempty.ord_taps_le [Finite Y] T :
    (b + L.bodyTaps T f).ord ≤
      b.ord + (Finset.flatWidth (S ∪ T) - S.flatWidth) * Real.log (Nat.card Y) := by
  have := Nonempty.map f inferInstance
  let := Fintype.equivFin Y |>.addCommGroup
  induction T using Finset.induction_on
  simp
  rename_i p U _ ih
  rw [Cone.Proof.taps_insert, add_comm (Cone.PriceModel.bodyTap ..), add_assoc.infer3.symm,
    Finset.union_insert]
  have hb := hb.add_right (L.bodyTaps U f)
  have := hs.mono <| Finset.subset_union_left (s₂ := U)
  have h := (h.right (L.bodyTaps U f)).union Cone.Proof.holds_taps.left.infer1
  generalize b + _ = d at hb h ih
  let ⟨a, ha⟩ := this
  let c := L.bodyTaps (S ∪ U) <| @id Y
  have hc : c.Sep := this.sep_taps
  have ka : c.Holds (L.bodyTap a id) :=
    Cone.Proof.holds_taps.mono
      (L.bodyView_mono (ExtendedRiemannHypothesis.View.Has.copy_le (by solve_by_elim)))
  let s := d.comap Prod.fst + L.bodyTap p fun x => x.2 - f x.1
  have h' : _ + c.ord ≤ (s + _).ord
  apply sub_nonpos.mp
  apply
    ge_of_tendsto <|
      ((by fun_prop) :
                Continuous fun r : ℝ =>
                  dist a (p + r • (a - p)) * Real.log (Nat.card Y)).tendsto'
            1 0 (by simp) |>.mono_left <|
        nhdsWithin_le_nhds (s := Set.Ioi 1)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr1 := inv_lt_one_of_one_lt₀ hr.out
  have hr0 := one_pos.trans hr.out
  let e := p + r • (a - p)
  let v := c + L.bodyTap e id
  have k x (hx : v.Holds (L.bodyTap x id)) :
    (s.shift (x - p) + v.comap Prod.snd).ord = (d + L.bodyTap p f).ord + v.ord
  rw [← Cone.Costs.ord_shift (d + _) (x - p), ←
    Cone.PriceModel.Body.Sep.ord_prod hb.add_right.infer1.shift.infer1 hc.add_right.infer1]
  congr 1
  have := (hx.comap Prod.snd).left ((d.comap Prod.fst).shift (x - p))
  simp [← Cone.PriceModel.Body.taps_singleton] at this
  simpa [s, v, add_comm, add_left_comm] using this.swap (by simp)
  have : (L.legTap (@id Y)).Gen _ := Cone.PriceModel.Leg.tapSpace_span
  have j :=
    this.proofSend (a := a) (p := e) (r := dist a e * Real.log (Nat.card Y)) 1 this.mem
        (by simp) (by simp [ExtendedRiemannHypothesis.soft_const]) Prod.snd (s + _) <|
      by
      rw [add_right_comm]
      exact hb.prod hc |>.add_right _
  simp only [Plane.tap_atSite, add_assoc, Cone.PriceModel.Body.comap_add.infer3.symm, ka.eq] at j
  have :=
    Cone.Proof.slide_ord
      (((Cone.PriceModel.Body.Slide.refl s).shift 0 (e - p)).add (.refl (v.comap Prod.snd)))
      ⟨(by positivity), hr1.le⟩
  simp [↓k e (Cone.Proof.holds_view.left _), e, hr0.ne', k a (ka.right _)] at this
  nlinarith [Cone.Costs.ord_mono hc (c.le_add (L.bodyTap e id))]
  let := Equiv.prodCongrRight fun xc => Equiv.addLeft (f xc)
  rw [this.ord_equiv.infer1.symm] at h'
  simp [this, s, c, Function.comp_def] at h'
  have k := h.comap (Prod.fst : X × Y → X)
  simp at k
  have := (S ∪ U).insert_nonempty p
  rw [L.ord_taps Y (by solve_by_elim), add_right_comm,
    k.swap (g' := Prod.snd) (by grind), add_assoc,
    add_comm (Cone.PriceModel.bodyTaps ..), Cone.Proof.taps_insert.infer3.symm, ←
    Function.id_comp <| @Prod.snd X Y, ← Cone.PriceModel.Body.comap_taps,
    hb.ord_prod this.sep_taps, L.ord_taps Y this] at h'
  linarith
theorem _root_.Cone.PriceModel.Body.Holds.ord_taps_image T :
    (b + L.bodyTaps T f).ord ≤
      b.ord +
        (Finset.flatWidth (S ∪ T) - S.flatWidth) * Real.log (Nat.card (Set.range f)) := by
  rw [Cone.Proof.taps_congr (g := Set.rangeFactorization f) (by simp)] at h ⊢
  exact hs.ord_taps_le hb h T
end
variable {M} [AddCommMonoid M] (price : FnR M) (b) {ι₁} [Fintype ι₁] {v : ι₁ → M}
  (R : Cone.Rows X)
theorem _root_.Function.price_add_sum {d : FnR ι₁} : (∀ i c, price (b + c + v i) ≤ price (b + c)
    + d i) → price (b + ∑ i, v i) ≤ price b + ∑ i, d i :=
  by
  generalize (Finset.univ : Finset ι₁) = s
  induction s using Finset.induction_on
  simp
  grind [add_comm, add_left_comm]
theorem _root_.Cone.Proof.price_free_sum (h : ∀ i c, price (b + c + v i) ≤ price (b + c)) :
    price (b + ∑ i, v i) ≤ price b :=
  by simpa using price.price_add_sum b (d := 0) fun i c => (h i c).trans_eq (add_zero _).symm
abbrev _root_.Cone.Rows.proofCoord i x :=
  R.equiv x i
variable [Finite X]
theorem _root_.Cone.Proof.back_sum r :
    b.bodyView (R.backs r) =
      ∑ i, Cone.PriceModel.bodyTaps b (r.proofTail (R.tag i)) (R.proofCoord i) := by
  simp [Cone.Rows.backs, ← Cone.PriceModel.Body.map_view, Cone.PriceModel.Body.view_join]
  exact rfl.sum_congr fun _ _ => Cone.PriceModel.Body.map_taps ..
variable [Nonempty X] {R' : Cone.Rows Y}
theorem _root_.Cone.Proof.ord_backed_taps S r :
    (Cone.PriceModel.bodyTaps b S id |>.backed R r).ord =
      ∑ i, Finset.flatWidth (S ∪ r.proofTail (R.tag i)) * Real.log (Nat.card (R.α i)) := by
  let T i := S ∪ r.proofTail (R.tag i)
  let c i := b.bodyTaps (T i) (id : R.α i → _)
  have ht i : T i |>.Nonempty := Cone.Proof.tail_ne.infer2 |>.mono Finset.subset_union_right
  rw [(by
      simp [Cone.PriceModel.Body.backed,
        Cone.Proof.taps_split R.proofCoord (f := id) fun x y =>
            R.equiv.injective.eq_iff.symm.trans funext_iff,
        Cone.Proof.back_sum, ← Finset.sum_add_distrib, ← Cone.PriceModel.Body.taps_union, c]
      rfl : .backed .. = (∑ i, c.infer1.comap (· i)).comap R.equiv),
    Equiv.ord_equiv, Cone.Costs.ord_pi fun xc => Finset.Nonempty.sep_taps (ht xc)]
  exact rfl.sum_congr fun i _ => Cone.PriceModel.ord_taps _ _ (ht i)
theorem _root_.Cone.PriceModel.ord_std {r} :
    0 ≤ r → (Cone.PriceModel.bodyTap b 0 id |>.backed R r).ord = r * R.base := by
  intro hr
  rw [← Cone.PriceModel.Body.taps_singleton, Cone.Proof.ord_backed_taps]
  have aux I := hr.bealWidth_scale (Insert.insert 0 I)
  simp_all [Cone.Rows.base, Finset.mul_sum, Real.proofTail, mul_assoc]
variable [Finite Y] {d b} in
theorem _root_.LE.le.free_rear (hr : 0 ≤ r) (hb : d.Sep)
    (h : d.Holds ((L.bodyView (R'.backs r)).comap b)) {I} {g : Y → κ} :
    R'.env.Typed I g → (d + L.bodyTaps (r.proofTail I) (g ∘ b)).ord ≤ d.ord := by
  have nested {u v} (h : u ≤ v) s :
    s.proofHigh v ≤ Max.max _ (s.proofHigh u) ∧ s.proofLow v ≤ Max.max 1 (Real.proofLow s u)
  have e u : s.proofHigh u = (s + 1 + Max.max 0 (-u)) * u.proofX - 1 := by
    grind [Real.proofHigh, Real.proofX]
  have aux {a d c} hab : a * v.proofX + c ≤ Max.max c (d * u.proofX + c)
  rcases le_total a 0 with t | t
  exact le_max_of_le_left (add_le_of_nonpos_left (t.mul_nonpos_of_nonpos_of_nonneg v.xpos))
  apply le_max_of_le_right
  have : 0 ≤ d := t.trans hab
  unfold Real.proofX
  gcongr
  rw [e, e]
  use aux (by grind), aux le_rfl
  intro hg
  let v (i : { i // R'.tag i ≤ I }) := R'.proofCoord i ∘ b
  apply (Cone.Costs.ord_mono (hb.add_right _) (le_rfl.add_le_add ?_)).trans
  apply Cone.Proof.price_free_sum (v := fun i => L.bodyTaps (r.proofTail I) (v i))
  intro i c
  have : Cone.PriceModel.Body.Holds (L.bodyView (R'.backs r)) (L.bodyTaps _ (R'.proofCoord i))
  rw [Cone.Proof.back_sum, ← (Finset.add_sum_erase _ _) (by simp)]
  exact Cone.Proof.holds_taps.right _
  have := (h.mono (Trans.trans (le_add_of_nonneg_left (by simp)) (this.comap b))).right c
  simp at this
  refine
    Trans.trans (this.ord_taps_image (hb.add_right c) Cone.Proof.tail_ne.infer2 _)
      (add_eq_left.mpr (mul_eq_zero_of_left (sub_eq_zero.mpr ?_) _))
  let ⟨l, u⟩ := Cone.Sector.le_iff.mp i.2
  simp [Cone.width_eq_integral_add, Real.proofTail, Finset.image_union, Cone.Proof.neg_smul,
    Finset.Nonempty.top_union, hr.top_smul, Cone.Sector.rear_ne, Cone.Proof.top_both]
  congr <;> ext <;> have := l.neg_le_neg <;>
    exact max_eq_left <| mul_le_mul_of_nonneg_left (by grind) hr
  simp [Cone.PriceModel.bodyTaps, ← Cone.PriceModel.Body.view_join]
  exact L.bodyView_mono fun _ _ _ h he => hg fun i hi => h ⟨i, hi⟩ he
variable [FiniteNE Y] {e R} (he : R.env.IsIso R'.env e) (b₂ : Cone.PriceModel.Body L Y)
def _root_.Cone.Env.IsIso.le_iso :
    0 ≤ r → (b₂.backed R' r).ord ≤ ((b₂.comap e).backed R r).ord := fun hr => by
      let := (L.bodyView (R'.backs r)).comap e
      rw [e.ord_equiv.infer1.symm]
      apply
        Cone.Costs.ord_mono (Cone.PriceModel.Body.sep_backed.infer3 |>.comap e.injective)
            (by
              simpa only [Cone.PriceModel.Body.backed, Cone.PriceModel.Body.comap_add] using
                  add_le_add Cone.PriceModel.Body.le_add.infer2 le_rfl :
              _ ≤ (b₂.comap e).backed R r + this) |>.trans
      simp only [this, Cone.Proof.back_sum, Cone.PriceModel.Body.comap_sum]
      exact Cone.Proof.price_free_sum _ _ fun i s => by
          have : R.env.Typed.infer1 <| R'.proofCoord i ∘ e := fun _ _ k => he.local k i le_rfl
          simpa using
            hr.free_rear (Cone.PriceModel.Body.sep_backed.infer3.add_right s)
              (by
                simp
                exact Cone.Proof.holds_view.left.infer1 |>.right s :
                Cone.PriceModel.Body.Holds.infer1 <| Cone.PriceModel.bodyView.infer3 |>.comap id)
              this
def _root_.Cone.Rows.proofStage r :=
  (d.backed b r).ord - r * b.base
def _root_.Cone.PriceModel.Body.stage_iso :
    0 ≤ r → R.proofStage (b₂.comap e) r = R'.proofStage b₂ r := by
  have auxLemma he (b₂ : L.Body Y) hr : ((b₂.comap e).backed R r).ord = (b₂.backed R' r).ord
  apply le_antisymm.infer1 <| Cone.Env.IsIso.le_iso he b₂ hr
  simpa using he.symm.le_iso (b₂.comap e) hr
  intro hr
  rw [Cone.Rows.proofStage, Cone.Rows.proofStage, auxLemma he b₂ hr, ← L.ord_std R hr, ←
    (by
      rw [Cone.PriceModel.Body.comap_tap, ← Cone.PriceModel.Body.taps_singleton, ←
        Cone.PriceModel.Body.taps_singleton]
      exact Cone.Proof.taps_congr fun _ _ => e.injective.eq_iff :
      (Cone.PriceModel.bodyTap L 0 id).comap e = Cone.PriceModel.bodyTap ..),
    auxLemma he _ hr, Cone.PriceModel.ord_std _ _ hr]
end
section
attribute [local simp] Cone.Rows.proofStage
variable [Cone.Costs] [FiniteNE κ] {b c : Cone.PriceModel.Body L κ} {b₂ : L.Body ι}
theorem _root_.Cone.Rows.proofTendsto_cost R (hb : b.Sep) : Filter.atTop.Tendsto
    (Cone.Rows.proofStage b R) (𝓝 (b.cost R.env)) := hb.exists_frame.infer1.elim fun d hd => by
      have : Antitone (R.proofStage b)
      refine (Cone.PriceModel.Body.Sep.exists_frame (Plane.sep_tap 0) b).elim fun d hd =>
        LE.le.antitone_of_convex_bdd (b.stage_convex R) <| .intro d ?_
      change ∀ᶠ r in Filter.atTop, _
      filter_upwards [Filter.eventually_ge_atTop 0] with r hr
      simpa [L.ord_std R hr, add_comm] using hd.stage R r
      have :=
        tendsto_atTop_ciInf this <| by
          use -d
          rintro _ ⟨r, rfl⟩
          apply le_trans.infer1 (this (le_max_left r 0))
          simpa [← L.ord_std] using hd.stage ..
      have : b.cost R.env = _ :=
        (this.congr'
            ((Filter.eventually_ge_atTop 0).mono fun r hr => by
              simpa using
              b.stage_iso (by simp; tauto : R.env.IsIso R.env.rows.env <| .refl κ) hr)).limUnder_eq
      simp_all
theorem _root_.Cone.Costs.cost_iso [FiniteNE ι] {A : Cone.Env κ} {B e} :
    A.IsIso B e → b₂.Sep → (b₂.comap e).cost A = b₂.cost B := fun he hb => by
      rcases A.rows_exists, B.rows_exists with ⟨⟨R, rfl⟩, ⟨R', rfl⟩⟩
      apply
        tendsto_nhds_unique_of_eventuallyEq (R.proofTendsto_cost (hb.comap e.injective))
          (R'.proofTendsto_cost hb)
      exact Filter.eventually_ge_atTop.infer1.mono fun _ => b₂.stage_iso he
theorem _root_.Cone.Rows.tendsto_delta R (hb : b.Sep) (hc : c.Sep) : Filter.atTop.Tendsto
    (fun r => (b.backed R r).ord - (c.backed R r).ord)
          (𝓝 (b.cost R.env - c.cost R.env)) := by
  simpa using (R.proofTendsto_cost hb).sub (R.proofTendsto_cost hc)
theorem _root_.Cone.Costs.cost_mono A : b.Sep → c.Sep → b ≤ c → b.cost A ≤ c.cost A :=
    fun hb hc h => by
  obtain ⟨R, rfl⟩ := A.rows_exists
  exact
    le_of_tendsto_of_tendsto' (R.proofTendsto_cost hb) (R.proofTendsto_cost hc) fun r =>
      sub_le_sub_right
          (Cone.Costs.ord_mono Cone.PriceModel.Body.sep_backed.infer3 (h.add_le_add le_rfl))
        _
theorem _root_.Cone.Costs.cost_slide {t bm} A :
    b.Slide t c bm →
      t ∈ Set.Icc 0 1 → b.Sep → c.Sep → bm.Sep → bm.cost A ≤ (1 - t) * b.cost A + t * c.cost A :=
          fun h ht h₀ h₁ hm => by
        obtain ⟨R, rfl⟩ := A.rows_exists
        apply
          le_of_tendsto_of_tendsto' (R.proofTendsto_cost hm)
            (((R.proofTendsto_cost h₀).const_mul _).add ((R.proofTendsto_cost h₁).const_mul _))
        intro
        simp [Cone.PriceModel.Body.backed]
        linear_combination Cone.Costs.ord_slide (h.add (.refl _)) ht
theorem _root_.Cone.PriceModel.cost_taps L (R : Cone.Rows κ) {S} (hs : S.Nonempty) :
    (Cone.PriceModel.bodyTaps L S id).cost R.env =
        ∑ i, (R.tag i).w S * Real.log (Nat.card (R.α i)) := tendsto_nhds_unique
            (R.proofTendsto_cost hs.sep_taps) (by
            have :=
              Finset.univ.tendsto_finsetSum fun i _ =>
                (hs.width_tail_sub (R.tag i) (Finset.singleton_nonempty 0)).mul_const
                  (Real.log (Nat.card (R.α i)))
            simp at this
            exact this.congr' <| (Filter.eventually_ge_atTop 0).mono fun r hr => by
              simp [← L.ord_std R hr, ← Cone.PriceModel.Body.taps_singleton,
                  Cone.Proof.ord_backed_taps,
              sub_mul])
theorem _root_.Cone.Costs.cost_atom L κ [FiniteNE κ] I {S} :
    S.Nonempty →
      (Cone.PriceModel.bodyTaps L S id).cost (Cone.Sector.atom I κ) =
        I.w S * Real.log (Nat.card κ) := by
  exact fun hs => by simp [Cone.Rows.env_atom.symm, L.cost_taps.infer1 hs, Cone.Rows.atom]
theorem _root_.Cone.PriceModel.cost_tap L (R : Cone.Rows κ) a :
    (Cone.PriceModel.bodyTap L a id).cost R.env = R.drift a := by
  simpa [Cone.Rows.drift] using L.cost_taps R Finset.singleton_nonempty.infer1
theorem _root_.Cone.Costs.cost_tap_zero L (A : Cone.Env κ) :
    (Cone.PriceModel.bodyTap L 0 id |>.cost A) = 0 := by
  obtain ⟨R, rfl⟩ := A.rows_exists
  simp [Cone.PriceModel.cost_tap, Cone.Rows.drift]
theorem _root_.Cone.Costs.drift (L : Cone.PriceModel) (R : Cone.Rows κ) a :
    R.env.drift a = R.drift a := by simp [Cone.Env.drift, ← L.cost_tap]
def _root_.Cone.Costs.drift_mix (A : Cone.Env κ) s t a p :
    A.drift (s • a + t • p) = s * A.drift a + t * A.drift p := by
  simp [Cone.Env.drift, Cone.Rows.drift, add_mul,
    mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
theorem _root_.Cone.Costs.cost_shift A (hb : b.Sep) a :
    (b.shift a).cost A = b.cost A + A.drift a := by
  obtain ⟨R, rfl⟩ := A.rows_exists
  rw [Cone.Costs.drift L]
  have aux {b : L.Body κ} (hb : b.Sep) a : _ ≤ _ + R.drift a
  let F (x : ℝ) := (b.shift <| x • a).cost R.env
  let ⟨d, hd⟩ := Cone.PriceModel.Body.Sep.exists_frame (Plane.sep_tap 0) b
  have hbound (x : ℝ) := by
    have h := hd.frame_shift <| x • a
    simp at h
    have : (L.bodyTap (x • a) id).cost R.env = x * R.drift a
    simp [Cone.PriceModel.cost_tap, Cone.Rows.drift, mul_assoc,
      Finset.mul_sum]
    exact
      this ▸
        le_of_tendsto (R.tendsto_delta (hb.shift _) Plane.sep_tap.infer1)
          (.of_forall fun r => sub_le_iff_le_add'.mpr (h.stage ..))
  simpa [F] using
    zero_le_one.antitone_of_convex_bdd
      (.intro convex_univ fun x _ y _ s t hs ht this => by
        simp_all [F, add_smul, SemigroupAction.mul_smul, eq_sub_of_add_eq this]
        linear_combination
          Cone.Costs.cost_slide R.env
              (Cone.PriceModel.Body.Slide.refl b |>.shift (x • a) <| y • a) ⟨ht, by linarith⟩
              (hb.shift _) (hb.shift _) <|
            hb.shift _)
      <| .intro d <| show ∀ᶠ x in Filter.atTop, F x - x * _ ≤ d from hbound
  apply le_antisymm (aux hb a)
  simpa [Cone.Rows.drift, Cone.Sector.dot, Cone.Sector.width, MeasureTheory.integral_neg] using
    aux (hb.shift a) (-a)
theorem _root_.Cone.Costs.cost_prod [FiniteNE ι] A B (hb : b.Sep) (hc : b₂.Sep) :
    (b.comap Prod.fst + b₂.comap Prod.snd).cost (A.prod B) = b.cost A + b₂.cost B := by
  rcases A.rows_exists, B.rows_exists with ⟨⟨R, rfl⟩, ⟨S, rfl⟩⟩
  refine
    Cone.Rows.env_prod.infer2.symm ▸
      tendsto_nhds_unique (Cone.Rows.proofTendsto_cost _ (hb.prod hc))
        (((R.proofTendsto_cost hb).add (S.proofTendsto_cost hc)).congr ?_)
  intro r
  let localVal := R.prod S
  have :
    (_ + b₂.comap Prod.snd).backed localVal r =
      b.backed.infer2.comap Prod.fst + b₂.backed.infer2.comap Prod.snd
  simp only [Cone.PriceModel.Body.backed, Cone.PriceModel.Body.comap_add, Cone.Proof.back_sum]
  rw [add_add_add_comm]
  simp
  apply congrArg.infer1 Fintype.sum_sum_type.infer1
  rw [Cone.Rows.proofStage, Cone.Rows.proofStage, Cone.Rows.proofStage, this,
    Cone.PriceModel.Body.Sep.ord_prod Cone.PriceModel.Body.sep_backed.infer3
      Cone.PriceModel.Body.sep_backed.infer3,
    (by exact Fintype.sum_sum_type.infer1 : localVal.base = R.base + S.base), mul_add,
    add_sub_add_comm]
variable [Fintype ι] {X : TyOn ι} [Finite.Each X]
def _root_.Cone.Proof.backed_pi R (b : ∀ i, L.Body _) r :
    (∑ i, (b i).comap fun x : ∀ i, X i => x i).backed (Function.Each.rowsPi R) r =
      ∑ i, ((b i).backed (R i) r).comap (· i) := by
  simp [Cone.PriceModel.Body.backed, Finset.sum_add_distrib, Cone.Proof.back_sum]
  apply congrArg.infer1 Fintype.sum_sigma.infer1
theorem _root_.Cone.Costs.cost_pi [Nonempty.Each X] {b : ∀ i, L.Body _} A
    (hb : ∀ i, b i |>.Sep) :
    (∑ i, (b i).comap fun x : ∀ i, X i => x i).cost (Function.Each.envPi A) =
      ∑ i, (b i).cost (A i) := by
  let R i := (A i).rows
  rw [show A = (R · |>.env) from funext (A · |>.rows_env.symm), Cone.Rows.env_pi.infer1.symm]
  refine
    tendsto_nhds_unique (Cone.Rows.proofTendsto_cost.infer1 (Cone.PriceModel.Body.sep_pi hb))
      ((Finset.univ.tendsto_finsetSum fun i _ =>
            Cone.Rows.proofTendsto_cost.infer1 hb.infer1).congr
        ?_)
  have : Function.Each.rowsPi.infer1.base = ∑ i, (R i).base := Fintype.sum_sigma.infer1
  simp [Cone.Proof.backed_pi, Cone.Costs.ord_pi fun i => b i |>.sep_backed .., this,
    Finset.mul_sum]
end
variable (b : Cone.PriceModel.Body L S')
section
def _root_.Nat.proofPower n : L.Body <| Fin n → S' :=
  ∑ i, b.comap (· i)
theorem _root_.Cone.Proof.batch_power {n} s :
    b.batch s = (Nat.proofPower b n).comap Subtype.val := by
  simp [Nat.proofPower, Cone.PriceModel.Body.batch, Function.comp_def]
abbrev _root_.Function.proofWord (f : S' → κ) n (x : Fin n → S') :=
  f ∘ x
abbrev _root_.Cone.Rows.words (R : Cone.Rows S') n :=
  Function.Each.rowsPi fun _ : Fin n => R
variable [Finite S']
theorem _root_.Cone.Proof.power_taps L S (f : S' → κ) n :
    n.proofPower (L.bodyTaps S f) = Cone.PriceModel.bodyTaps L S (f.proofWord n) := by
  simp [Nat.proofPower]
  exact (Cone.Proof.taps_split.infer1 fun _ _ => funext_iff).symm
theorem _root_.Cone.Proof.power_backed R r n :
    n.proofPower (b.backed R r) = (Nat.proofPower b n).backed (R.words n) r :=
  Cone.Proof.backed_pi.infer3.symm
theorem _root_.Cone.Proof.holds_common L (R : Cone.Rows S') r :
    Cone.PriceModel.Body.Holds (L.bodyView (R.backs r)) <|
      Cone.PriceModel.bodyTap L (Real.coneUp <| -r) <| id :=
  Cone.Proof.holds_view.mono <| Cone.PriceModel.bodyView_mono.infer1 R.backs_has.infer1.copy_le
theorem _root_.Plane.full_gen a : (L.bodyTap a id).Gen (id.famBasis (.atom a S')) :=
    Cone.PriceModel.view_gen_basis _ _ _ _ rfl
variable [Nonempty S'] {b}
theorem _root_.Cone.PriceModel.Body.Sep.ord_power (hb : b.Sep) n :
    (Nat.proofPower b n).ord = n * b.ord := by
  rw [Nat.proofPower, Cone.Costs.ord_pi hb]
  simp
theorem _root_.Function.Injective.ord_injection [FiniteNE κ] {a} (h : b.Holds (L.bodyTap a id))
    {e : κ → S'} : e.Injective → (b.comap e).ord ≤ b.ord := fun he => by
      rw [h.eq.symm, add_comm, Cone.PriceModel.Body.comap_add,
        (by
          simp [← Cone.PriceModel.Body.taps_singleton]
          exact Cone.Proof.taps_congr fun _ _ => he.eq_iff :
          (Cone.PriceModel.bodyTap ..).comap e = Cone.PriceModel.bodyTap L a id),
        WithBot.coe_le_coe.symm, ←
        Cone.PriceModel.Body.Gen.val_ord (a.full_gen.add b.out_gen)
          Plane.sep_tap.infer1.add_right.infer1,
        ←
        Cone.PriceModel.Body.Gen.val_ord (a.full_gen.add (b.out_gen.comap e))
          (Plane.sep_tap.infer1.add_right _)]
      refine L.price.val_le_of_pull (f := fun p => (e p.1, p.2)) (fun _ => by simp_all) ?_
      cases nonempty_fintype S'
      cases nonempty_fintype κ
      simp [Cone.Fam.total_apply]
variable (b)
theorem _root_.Cone.Costs.ord_batch_le R r {n} {s : Finset <| Fin n → S'} :
    s.Nonempty → ((b.backed R r).batch s).ord ≤ n * (b.backed R r).ord := fun hs => by
      have := hs.to_subtype
      rw [Cone.Proof.batch_power, ←
        Cone.PriceModel.Body.Sep.ord_power Cone.PriceModel.Body.sep_backed.infer3,
        Cone.Proof.power_backed]
      exact Subtype.val_injective.ord_injection <| Cone.Proof.holds_common.infer3 |>.left _
end
section
variable {n} [Fintype S']
theorem _root_.Function.Injective.kraft [FiniteNE κ] {e : κ → Fin n → S'} (he : e.Injective)
    (c : FnR S') {d B} :
    ∑ x, Real.exp (-c x) ≤ d.exp →
      (∀ z, ∑ i, c (e z i) ≤ B) → Real.log (Nat.card κ) ≤ B + n * d := fun hc h => by
        cases nonempty_fintype κ
        rw [Real.log_le_iff_le_exp <| Nat.cast_pos.mpr Nat.card_pos, Real.exp_add, Real.exp_nat_mul,
          B.exp_pos.div_le_iff₀'.symm, div_eq_mul_inv, Real.exp_neg.infer1.symm,
          show _ * _ = ∑ _z : κ, Real.exp (-B) by simp]
        apply
          le_trans <|
            Finset.sum_le_sum_of_injOn e he.injOn Finset.subset_univ.infer1 _ fun _ => fun _ _ =>
              Finset.prod_nonneg fun _ _ => Real.exp_pos.infer1 |>.le
        refine le_trans ?_ <| pow_le_pow_left₀ (by positivity) hc n
        simpa using le_of_eq (Fintype.prod_sum fun (_ : n.Fin) x => Real.exp <| -c x).symm
        simp_all [← Real.exp_sum]
variable [Nonempty S'] {b}
theorem _root_.Cone.Costs.concentration R (hb : b.Sep) ε :
    0 < ε →
      ∀ᶠ r in Filter.atTop,
        ∃ (n : ℕ) (s : Finset <| n.Fin → S'),
          0 < n ∧
            s.Nonempty ∧
              n * ((b.backed R r).ord - ε) ≤ ((b.backed R r).batch s).ord ∧
                ∀ w ∈ s,
                  ∀ f : FnR S',
                    (∀ x, 0 ≤ f x) → ∑ i, f (w i) ≤ n * (1 + ε) * ((∑ x, f x) / Nat.card S') := by
  let ⟨u, h⟩ := Cone.PriceModel.Body.Sep.exists_frame (Plane.sep_tap 0) b
  let ⟨v, k⟩ := hb.exists_frame (L.bodyTap 0 id)
  intro hε
  let N : ℝ := Nat.card S'
  have hN : 0 < N := Nat.cast_pos.mpr Nat.card_pos
  let t := Real.log (1 + ε)
  have et : t.exp = 1 + ε
  apply Real.exp_log
  positivity
  let δ := (t * (1 + ε) - ε) / N
  have hδ : 0 < δ
  apply div_pos _ hN
  simpa [mul_comm] using Real.self_sub_one_lt_mul_log (x := 1 + ε) (by positivity) (by linarith)
  filter_upwards [Filter.eventually_ge_atTop 0,
    Filter.eventually_gt_atTop <| (u + v + ε) / δ] with r hr hlarge
  let Bd := b.backed R r
  have hb : Bd.Sep := Cone.PriceModel.Body.sep_backed.infer3
  let U := Insert.insert 0 Bd.out.lay.finite_supp.toFinset
  obtain ⟨n, hn⟩ := exists_nat_gt <| Max.max 0 <| U.flatWidth * Real.log _ / ε
  obtain ⟨hn, hcost⟩ := max_lt_iff.mp hn
  let ind (x y : S') : ℝ := if y = x then 1 else 0
  let bad (w : Fin n → S') x := n * ((1 + ε) / N) < ∑ i, ind x (w i)
  let c w := if this : ∃ x, bad w x then Option.some this.choose else Option.none
  let := Function.famTpi fun i => Bd.out.comap (· i : (Fin n → S') → S')
  have ht : (Nat.proofPower Bd n).Gen this :=
    Cone.PriceModel.Body.gen_sum fun i => by solve_by_elim
  let s j := Finset.univ.filter (c · = j)
  let T j := this.comap (Subtype.val : s j → _) |>.total
  have : ∑ j, T j = this.total
  funext
  rw [Finset.sum_apply, Cone.Fam.total_apply, ← Finset.sum_fiberwise.infer1 c]
  congr
  exact funext fun j => Trans.trans Cone.Fam.total_apply.infer2 ((s j).sum_attach _)
  let ⟨j, hz, hprice⟩ :=
    L.price.exists_term_real (Finset.insert_nonempty.infer2 : U.Nonempty)
        (Bd.out.lay.supp_pow n |>.trans <| by simp_all) <|
      this ▸ ht.total_ne_zero (Cone.PriceModel.Body.sep_pi hb)
  have hs : (s j).Nonempty
  by_contra
  have : IsEmpty <| s j := ⟨by simp_all⟩
  exact hz (funext fun i => Trans.trans Cone.Fam.total_apply.infer2 Fintype.sum_empty.infer1)
  have hnear : n * (Bd.ord - ε) ≤ (Bd.batch (s j)).ord
  rw [Cone.Proof.batch_power, mul_sub, hb.ord_power.infer1.symm, Cone.Costs.ord_eq ht,
    Cone.Costs.ord_eq ht.comap.infer1]
  rw [this] at hprice
  linear_combination hprice + hε.div_lt_iff₀.mp hcost
  have : ∀ x ∈ (s j), c x = j := fun x hx => Finset.mem_filter.mp hx
  let s := s j
  cases j with
  | some x =>
    exfalso
    have hb v hv : bad v x
    have := this v hv
    unfold c at this
    split at this <;> grind
    have := hs.to_subtype
    have hK : n * δ ≤ n * Real.log N - Real.log (Nat.card s)
    let c y := -t * ind x y
    have hc' (w : s) : ∑ i, c (w.val i) ≤ -t * (n * ((1 + ε) / N))
    simp only [c, Finset.mul_sum.infer3.symm]
    grind [mul_le_mul_of_nonpos_left, Real.log_pos]
    linear_combination
      Subtype.val_injective.kraft c
        (by
          have e y : Real.exp (-c y) = 1 + if y = x then ε else 0
          by_cases h : y = x <;> simp [c, ind, h, et]
          rw [(by simp [e, N, Finset.sum_add_distrib] : ∑ y, Real.exp.infer1 = N + ε), Real.exp_add,
            hN.exp_log]
          have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε / N)) hN.le
          grind :
          ∑ y, Real.exp.infer1 ≤ Real.exp (Real.log N + ε / N))
        hc'
    have pow {b c : Cone.PriceModel.Body L S'} {d} (h : b.FrameLE c d) :
      (Nat.proofPower b n).FrameLE (n.proofPower c) (n * d)
    unfold Nat.proofPower
    rw [show _ * d = ∑ _ : Fin n, d by simp]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on
    simp [Cone.PriceModel.Body.FrameLE]
    rename_i hi ih
    simpa only [hi.sum_insert] using (h.comap.infer1.add_right _).trans ih.add_left.infer1
    have hpow := pow h
    have hk := pow k
    rw [← Cone.PriceModel.Body.taps_singleton, Cone.Proof.power_taps,
      Cone.PriceModel.Body.taps_singleton,
      show Function.proofWord id n = id from rfl] at hpow hk
    unfold Bd at hnear
    unfold N at hK
    simp [mul_sub, Cone.Proof.batch_power, Cone.Proof.power_backed,
      ← Cone.PriceModel.Body.Sep.ord_power Cone.PriceModel.Body.sep_backed.infer3] at hnear
    let R := R.words n
    let e := (Subtype.val : s → _)
    have :
      r * (Real.log (Nat.card (Fin n → S')) - Real.log (Nat.card s)) ≤
        ((L.bodyTap 0 id).backed R r).ord -
          (Cone.PriceModel.bodyTap L 0 id |>.backed R r |>.comap e).ord
    let S : Finset Plane := {0, Real.coneUp (-r)}
    have hs : S.Nonempty := by simp [S]
    have hw : S.flatWidth = r := by simp [S, Plane.width_pair, Real.coneUp, hr]
    rw [←
      (by
        simpa [S, Cone.Proof.taps_insert, Cone.PriceModel.Body.backed, add_right_comm] using
          Cone.Proof.holds_common.infer3.left _ |>.eq :
        (L.bodyTaps S id).backed R r = L.bodyTap.infer2.backed R r)]
    let f i := R.proofCoord i ∘ e
    let T i := r.proofTail (R.tag i)
    have h i c :
      (_ + L.bodyTaps _ (f i)).ord ≤
        (Cone.PriceModel.bodyTaps .. + c).ord +
          (Finset.flatWidth (S ∪ T i) - S.flatWidth) * Real.log _ :=
      Finset.Nonempty.ord_taps_le ((Finset.Nonempty.sep_taps hs).add_right _) hs
        ((Cone.Proof.holds_taps.right c).mono (L.bodyView_mono fun _ => by simp_all)) _
    have := Cone.PriceModel.Body.ord.price_add_sum _ h
    simp [L.ord_taps s hs, sub_mul, ← Finset.mul_sum,
      ← (by
          rw [Nat.card_congr R.equiv, Nat.card_pi, Nat.cast_prod]
          exact Real.log_prod fun _ _ => Nat.cast_pos.mpr Nat.card_pos |>.ne' :
          Real.log (Nat.card _) = ∑ i, Real.log (Nat.card (R.α i)))] at this
    rw [Cone.Proof.ord_backed_taps]
    simp [Cone.PriceModel.Body.backed, Cone.Proof.back_sum,
      (Cone.Proof.taps_congr fun _ _ => Subtype.val_injective.eq_iff :
          L.bodyTaps S e = L.bodyTaps S id)]
    rw [hw] at this
    linarith
    rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow] at this
    apply lt_irrefl (0 : ℝ)
    linear_combination
      mul_lt_mul_of_pos_left (hδ.div_lt_iff₀.mp hlarge) hn + mul_le_mul_of_nonneg_left hK hr +
              hnear +
            this +
          (by
            rw [Cone.PriceModel.Body.backed, Cone.PriceModel.Body.backed,
              Cone.PriceModel.Body.comap_add, Cone.PriceModel.Body.comap_add, add_comm.infer1,
              add_comm <| Cone.PriceModel.bodyTap .. |>.comap e]
            exact
              hpow _ _ <|
                (ExtendedRiemannHypothesis.View.Separates.sep_view (R.backs_separates r)).comap
                  Subtype.val_injective :
            (Nat.proofPower.infer2.backed .. |>.comap e).ord ≤
              (Cone.PriceModel.bodyTap .. |>.backed .. |>.comap e).ord + _) +
        hk.stage ..
  | none =>
    refine ⟨n, s, (by simp_all), hs, hnear, fun w hw f hf => ?_⟩
    have := this w hw
    unfold c at this
    split at this
    contradiction
    rename_i hgood
    calc
      _ = ∑ i, ∑ x, ind x (w i) * f x := by simp [ind]
      _ ≤ ∑ x, n * _ * f x := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro x _
        rw [Finset.sum_mul.infer3.symm]
        exact mul_le_mul_of_nonneg_right (le_of_not_gt (by solve_by_elim)) <| (by solve_by_elim)
      _ = _ := by
        rw [Finset.mul_sum.infer3.symm]
        grind
end
variable {I S b} {f : S' → κ} {A R}
def _root_.Cone.Sector.proofDiff I S T r :=
  Finset.flatWidth (S ∪ T ∪ r.proofTail I) - Finset.flatWidth (S ∪ Real.proofTail I r)
theorem _root_.LE.le.ord_diff [Finite S'] [FiniteNE ι] {e : ι → S'} (hf : R.env.Typed I f)
    (htap : b.Holds (L.bodyTaps S f)) T (hr : 0 ≤ A) (he : e.Injective) : (((b
        + L.bodyTaps T f).backed R A).comap e).ord ≤
          ((b.backed R A).comap e).ord +
            I.proofDiff S T A * Real.log (Nat.card (Set.range (f ∘ e))) := by
  let d := b.backed R A |>.comap e
  have : d.Sep := Cone.PriceModel.Body.sep_backed.infer3 |>.comap he
  have k :=
    Cone.PriceModel.Body.Holds.ord_taps_image this.add_right.infer1
      (Cone.Proof.tail_ne.infer2.mono Finset.subset_union_right)
      (((by       rw [← Cone.PriceModel.Body.comap_taps]
                  exact htap.right.infer1 |>.comap e :
                      Cone.PriceModel.Body.Holds.infer2).right
              _).union Cone.Proof.holds_taps.left.infer1 :
        Cone.PriceModel.Body.Holds (d + L.bodyTaps (A.proofTail I) (f ∘ e)) _) T
  rw [Finset.union_right_comm] at k
  rw [Cone.PriceModel.Body.backed, add_right_comm, Cone.PriceModel.Body.comap_add,
    Cone.PriceModel.Body.comap_taps]
  exact
    Trans.trans (Cone.Costs.ord_mono this.add_right.infer1 (add_le_add
        d.le_add.infer1 le_rfl))
      (k.trans
        (add_le_add (hr.free_rear this (Cone.Proof.holds_view.left.infer1.comap e) hf)
            le_rfl))
variable [Cone.Costs] [Finite S']
section
variable [Nonempty S'] (hb : b.Sep) (hf : Cone.Env.Typed A I f) (hs : S.Nonempty)
  (htap : b + L.bodyTaps S f ≤ b)
include hb hf hs htap
theorem _root_.Cone.Costs.cost_taps_eq T (ht : ∀ s ∈ I, ∀ a ∈ T, s.temp a ≤ s.topTemp S) :
    (b + L.bodyTaps T f).cost A = b.cost A := by
  apply
    le_antisymm.infer1 <| Cone.Costs.cost_mono A hb hb.add_right.infer1
        Cone.PriceModel.Body.le_add.infer2
  obtain ⟨R, rfl⟩ := A.rows_exists
  have :=
    (Finset.Nonempty.width_tail_sub I (hs.mono (Finset.subset_union_left (s₂ := T)))
          hs).mul_const
      (Real.log (Nat.card (Set.range f)))
  rw [(by
      exact
        I.measurableSet.setIntegral_congr_fun fun s hs' =>
          le_antisymm
            (Finset.Nonempty.topTemp_le (by simp_all) fun a ha =>
              Finset.mem_union.mp ha |>.elim (fun xc => Real.le_topTemp xc s) (by solve_by_elim))
            (hs.topTemp_mono Finset.subset_union_left s) :
      I.w _ = I.w S),
    sub_self, MulZeroClass.zero_mul] at this
  rw [sub_nonpos.symm]
  exact le_of_tendsto_of_tendsto (R.tendsto_delta hb.add_right.infer1 hb) this <|
      (Filter.eventually_ge_atTop 0).mono fun r hr => by
    rw [sub_le_iff_le_add']
    simpa [Cone.Sector.proofDiff] using hr.ord_diff hf htap T Function.injective_id
theorem _root_.Cone.Costs.cost_taps_le T (c : FnR κ)
    (hc : ∀ y : Finset κ, (y : Set κ) ⊆ Set.range f → ∑ z ∈ y, Real.exp (-c z) ≤ 1) :
    (b + L.bodyTaps T f).cost A ≤
      b.cost A + (I.w (S ∪ T) - I.w S) * ((∑' x, c (f x)) / Nat.card S') := by
  obtain ⟨R, rfl⟩ := A.rows_exists
  let := Fintype.ofFinite S'
  rw [Cone.Proof.taps_congr (g := Set.rangeFactorization f) (by simp)] at htap ⊢
  have : R.env.Typed I (Set.rangeFactorization f) := fun _ _ k => Subtype.ext (by solve_by_elim)
  have hc : ∑ y, Real.exp (-c (y : Set.range f)) ≤ 1
  simpa using hc (Finset.univ.image Subtype.val) (by grind)
  let c := fun y : Set.range f => c y.val
  let f := Set.rangeFactorization f
  have hc0 y :=
    Real.exp_le_one_iff.mp
      (le_trans ((Finset.single_le_sum (f := (Real.exp <| -c ·)) <| by intros; positivity)
        (Finset.mem_univ y))
        hc)
  let C := (∑ x, c (f x)) / Nat.card S'
  rw [tsum_fintype, sub_le_iff_le_add'.symm]
  apply
    ge_of_tendsto
      (by
        have := Filter.tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ _)
        simpa using this.const_add 1 |>.mul_const C |>.const_mul _ |>.add this :
        Filter.Tendsto _ _ (𝓝 (_ * C)))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply
    le_of_tendsto_of_tendsto (R.tendsto_delta hb.add_right.infer1 hb)
      (((Finset.Nonempty.width_tail_sub I (by simp_all) hs).mul_const _).add_const ε)
  filter_upwards [Cone.Costs.concentration R (hb.add_right _) ε hε,
    Filter.eventually_ge_atTop 0] with r k hr
  obtain ⟨n, s, hn, hs', hnear, hpay⟩ := k
  have := hs'.to_subtype
  apply le_of_mul_le_mul_left.infer1 <| Nat.cast_pos.mpr hn
  have hd : 0 ≤ I.proofDiff S T r
  exact
    sub_nonneg.mpr
      (Cone.Proof.width_mono (Cone.Proof.tail_ne.infer2.mono Finset.subset_union_right)
        (by grind))
  have :
    (((b + _).backed R r).batch s).ord ≤
      (b.backed.infer2.batch s).ord + I.proofDiff S T r * _
  have aux c : n.proofPower (b + c) = n.proofPower b + n.proofPower c := by
    simp [Nat.proofPower, Finset.sum_add_distrib]
  have : Cone.PriceModel.Body.Holds _ _
  rw [Cone.PriceModel.Body.Holds, ← aux, Cone.PriceModel.Body.Holds.eq htap]
  simp only [Cone.Proof.batch_power, Cone.Proof.power_backed]
  rw [aux]
  rw [Cone.Proof.power_taps] at this ⊢
  apply hr.ord_diff _ this T Subtype.val_injective
  rw [Cone.Rows.env_pi]
  exact fun _ _ this => funext (by solve_by_elim)
  unfold Cone.Sector.proofDiff at *
  linear_combination
    hnear + this + Cone.Costs.ord_batch_le b R r hs' +
      mul_le_mul_of_nonneg_left
        (by
          apply Subtype.val_injective.kraft c (by rwa [Real.exp_zero]) .. |>.trans
          rw [MulZeroClass.mul_zero, add_zero]
          exact fun ⟨_, w, rfl⟩ => by grind :
          Real.log (Nat.card (Set.range (Function.proofWord f n ∘ Subtype.val : s → _))) ≤
            n * (1 + ε) * C)
        hd
end
theorem _root_.Cone.Costs.free_low (hb : b.Sep) I :
    ∃ h,
      ∀ {Y} [Finite Y] [Nonempty Y] {A f},
        A.Typed I f →
          ∀ c : L.Body Y,
            (c + b.comap f).Sep →
              ∀ T,
                (∀ a ∈ T, ∀ s ∈ I, s.temp a ≤ h) →
                  (c + b.comap f + L.bodyTaps T f).cost A = (c + b.comap f).cost A := by
  let ⟨V, hb, hV⟩ := hb
  let := V.finite_supp.fintype
  let g (p : V.supp) x := V.encode x p.val
  choose t ht using fun p : V.supp =>
    CompactIccSpace.isCompact_Icc.bddBelow_image Cone.continuous_temp.infer1.continuousOn
  let ⟨h, hh⟩ := Finite.exists_ge t
  use h
  intro Y _ _ A f hf c hc T hT
  apply
    le_antisymm.infer1 <| Cone.Costs.cost_mono A hc hc.add_right.infer1
        Cone.PriceModel.Body.le_add.infer2
  have e x y : f x = f y ↔ ∀ p, (g p ∘ f) x = (g p ∘ f) y
  use fun k p => congrArg (g p) k, fun k => hV.infer2 fun a => ?_
  by_cases ha : a ∈ V.supp
  exact V.rel_layout_encode.infer3 (k <| .mk a ha)
  apply V.rel_of_notMem ha
  refine Cone.Proof.taps_split.infer1 e ▸
      (Cone.Proof.price_free_sum fun xc => Cone.PriceModel.Body.cost xc A) _ fun p d => ?_
  have : b.Holds <| L.bodyTaps { p.val } <| g p
  simp
  refine Cone.PriceModel.Body.Holds.mono hb <| Cone.PriceModel.bodyView_mono.infer1 ?_
  rintro _ x y k rfl
  exact V.rel_layout_encode.infer3 |>.mpr k
  have := this.comap f |>.left c |>.right d
  rw [Cone.PriceModel.Body.comap_taps] at this
  refine
    Cone.Costs.cost_taps_eq (hc.add_right d) hf.post.infer1 Finset.singleton_nonempty.infer1 this T
        ?_ |>.le
  exact fun s hs a ha => Trans.trans (by solve_by_elim) (Trans.trans (hh p) (ht p ⟨s, hs, rfl⟩))
end
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {I} [Field ι]
open Pointwise
def _root_.Real.ShortEntry (c : ℝ) x :=
  NumberField ι → IsIntegral ℤ x ∧ ∀ σ : ι →+* ℂ, ‖σ x‖ ≤ 2 ^ c
def _root_.Set.Tests (A : Set (TensorPrice.Obj ι κ)) (c b : ℝ) [Fintype S'] L (t : S' → ι) :=
  ∃ W : Finset _,
    (W.card : ℝ) ≤ 2 ^ b ∧
      (∀ w ∈ W, (Layout.rawOf L w).obj ∈ A) ∧
        ∀ f : S' → ι,
          (∀ x, c.ShortEntry <| f x) → (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0
def _root_.Real.DualBound A c b (x : TensorPrice.Obj ι κ) :=
  ∀ X [Fintype X] L (t : X → ι), (L.rawOf t).obj = x → Set.Tests A c b L t
abbrev _root_.TensorPrice.Alpha ι κ [Field ι] :=
  Set <| ℕ × TensorPrice.Obj ι κ
variable (A : TensorPrice.Alpha ι κ) (U : Set <| TensorPrice.Obj ι κ)
def _root_.TensorPrice.Alpha.generators :=
  (fun p => (Multiplicative.ofAdd p.1, p.2)) '' (A ∩ {p | 0 < p.1})
def _root_.Set.Words n :=
  {x | (Multiplicative.ofAdd n, x) ∈ A.generators.closure}
def _root_.Set.Packets : TensorPrice.Alpha ι κ :=
  {p | ∃ y ∈ U ^ p.1, y.Res p.2}
def _root_.TensorPrice.Obj.AsymptoticSpan (x : TensorPrice.Obj ι κ) U :=
  ∀ c ε,
      0 < ε →
        ∃ A,
          A.Finite ∧
            A ⊆ Set.Packets U ∧
              ∀ᶠ n in Filter.atTop, Real.DualBound (A.Words n) (c * n) (ε * n) <| x ^ n
def _root_.Set.AsymptoticOrder V :=
  ∀ T [Finite T] [Nonempty T] f (m : ℕ) x,
    x ∈ (f.objMap '' U) ^ m →
      ∀ s z : TensorPrice.Obj ι T,
        s * x |>.Res z → z.AsymptoticSpan ({ s } * (Function.objMap f '' V) ^ m)
def _root_.Set.Live :=
  ∃ x ∈ U, x ≠ 0
structure _root_.Function.tensorPriceIsPrice (p : TensorPrice.Obj ι κ → ℝ) where
  zero : p 0 = 0
  nonneg x : 0 ≤ p x
  mul {x y} : x ≠ 0 → y ≠ 0 → p (x * y) = p x + p y
  res {x y} : x.Res y → p y ≤ p x
  tx {x V} : V.Finite → V.Live → Set.AsymptoticOrder { x } V → ∃ y ∈ V, p x ≤ p y
def _root_.TensorPrice.Price ι κ [Field ι] :=
  { p : TensorPrice.Obj ι κ → ℝ // p.tensorPriceIsPrice }
instance : CoeFun (TensorPrice.Price ι κ) fun _ => TensorPrice.Obj ι κ → ℝ :=
  .mk Subtype.val
instance : TopologicalSpace (TensorPrice.Price ι κ) := by
  unfold TensorPrice.Price
  infer_instance
variable (p : TensorPrice.Price ι κ) (g : I → κ) {U}
section
@[ext]
lemma _root_.TensorPrice.Price.ext {p q : TensorPrice.Price ι κ} (h : ∀ x, p x = q x) :
    p = q :=
  Subtype.ext <| funext h
def _root_.TensorPrice.Price.spec :=
  p.2
lemma _root_.TensorPrice.Price.zero : p 0 = 0 :=
  p.spec.zero
def _root_.TensorPrice.Price.nonneg x :=
  p.spec.nonneg x
variable {x y}
lemma _root_.TensorPrice.Price.mul : x ≠ 0 → y ≠ 0 → p (x * y) = p x + p y :=
  p.spec.mul
lemma _root_.TensorPrice.Price.res : x.Res y → p y ≤ p x :=
  p.spec.res
lemma _root_.TensorPrice.Price.one : p 1 = 0 := by
  grind [p.mul one_ne_zero one_ne_zero]
attribute [simp] Function.charges_zero Tensor.bits_bool TensorPrice.Price.zero
  TensorPrice.Price.one
lemma _root_.TensorPrice.Price.mul_le x y : p (x * y) ≤ p x + p y := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all [p.mul, p.nonneg]
@[simp]
lemma _root_.TensorPrice.Price.pow x (n : ℕ) : p (x ^ n) = n * p x := by
  induction n
  simp
  by_cases h : x = 0
  simp_all
  grind [pow_succ, p.mul h.pow_ne_zero.infer1]
lemma _root_.TensorPrice.Price.prod s (f : x → _) (h : ∀ i ∈ s, f i ≠ 0) :
    p (∏ i ∈ s, f i) = ∑ i ∈ s, p (f i) := by
  induction s using Finset.induction_on
  simp
  simp_all [p.mul, Finset.prod_ne_zero_iff]
lemma _root_.TensorPrice.Price.prod_le s (f : x → _) : p (∏ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  induction s using Finset.induction_on
  simp
  rename_i ih
  grind [Trans.trans p.mul_le.infer2 le_rfl.add_le_add.infer1]
def _root_.TensorPrice.Price.d a b :=
  p (TensorPrice.Raw.edge ι a b <| Fin 2).obj
def _root_.TensorPrice.Price.width [Finite I] :=
  p (g.rawLabel ι (Fin 2)).obj
end
lemma _root_.Set.AsymptoticOrder.map {V} (h : U.AsymptoticOrder V) (f : κ → S') :
    Set.AsymptoticOrder (f.objMap '' U) <| f.objMap '' V := @fun T _ _ g m => by
  simpa [Set.image_image, Function.objMap_map] using h T _ m
lemma _root_.Set.Live.map (h : U.Live) (f : κ → S') : Set.Live <| f.objMap '' U :=
  let ⟨x, hx, z⟩ := h
  ⟨_, ⟨_, hx, rfl⟩, by simpa⟩
variable (p₁ : TensorPrice.Price ι S') (f : κ → S')
def _root_.TensorPrice.Price.pull : TensorPrice.Price ι κ :=
  ⟨_, by simp, fun _ => p₁.nonneg.infer1,
    @fun x y hx hy => by
    simp [p₁.mul, hx, hy], fun h => p₁.res h.map.infer1,
    @fun x V hf hl h => by
    obtain ⟨_, ⟨y, hy, rfl⟩, g⟩ := p₁.spec.tx (hf.image _) (hl.map f) <| by simpa using h.map f
    exact ⟨_, hy, g⟩⟩
@[simp]
lemma _root_.TensorPrice.Price.pull_apply x : p₁.pull f x = p₁ (f.objMap x) :=
  rfl
lemma _root_.TensorPrice.Price.pull_comp (p : TensorPrice.Price ι I) (f : κ → S') g :
    p.pull (g ∘ f) = (p.pull g).pull f := by
  ext
  simp [Function.objMap_map]
lemma _root_.TensorPrice.Price.d_pull (f : S' → κ) a b : (p.pull f).d a b = p.d (f a) (f b) :=
  (congrArg fun x => p <| TensorPrice.Raw.obj x) <| by simp
variable [Finite I]
lemma _root_.TensorPrice.Price.width_pull f (g : I → S') :
    (p.pull f).width g = p.width (f ∘ g) := (congrArg fun r => p <| TensorPrice.Raw.obj r)
        <| by simp [Function.layoutShared]
def _root_.TensorPrice.Price.scale (c : ℝ) : 0 ≤ c → TensorPrice.Price ι κ := fun h => .mk (c
    * p ·) (by
    constructor
    simp
    exact fun _ => h.mul_nonneg p.nonneg.infer1
    intro x y hx hy
    rw [p.mul hx hy, mul_add]
    exact fun g => (p.res g).mul_le_mul_of_nonneg_left h
    intro x V hf hl t
    exact (p.spec.tx hf hl t).elim fun y ⟨hy, g⟩ =>
      ⟨_, hy, g.mul_le_mul_of_nonneg_left h⟩)
lemma _root_.TensorPrice.Price.scale_apply c h x : p.scale c h x = c * p x :=
  rfl
lemma _root_.TensorPrice.Price.width_scale c h (g : I → κ) :
    (p.scale c h).width g = c * p.width g :=
  rfl
instance : Zero (TensorPrice.Price ι κ) :=
  ⟨_, rfl, Function.const.infer1 le_rfl, by simp, Function.const.infer1 le_rfl,
    by
    rintro x V _ ⟨⟩
    tauto⟩
lemma _root_.TensorPrice.Obj.continuous_eval x :
    Continuous fun p : TensorPrice.Price ι κ => p x :=
  continuous_apply.infer1.comp continuous_subtype_val
lemma _root_.TensorPrice.Price.closed :
    IsClosed {p : TensorPrice.Obj ι κ → ℝ | p.tensorPriceIsPrice} :=
        closure_subset_iff_isClosed.mp fun q h => by
      have aux E hc hs : q ∈ E := closure_minimal hs hc h
      have := @continuous_apply
      use aux.infer1 (isClosed_eq this.infer1 continuous_const) fun _ g => g.zero, fun x =>
        aux.infer1 (isClosed_le continuous_const this.infer1) fun _ => fun g => g.nonneg _,
        fun {x y} hx hy =>
        aux.infer1 (isClosed_eq (this _) (this.infer1.add (this y))) fun _ g => g.mul hx hy,
        fun hxy => aux.infer1 (isClosed_le (this _) (this _)) <| fun _ g => g.res hxy,
        fun {x V} hf hl t =>
        aux {p | ∃ y ∈ V, p x ≤ p y}
          (by
            simpa [Set.iUnion_setOf] using
              hf.isClosed_biUnion fun y _ => isClosed_le (this x) <| this y)
          fun _ g => g.tx hf hl t
lemma _root_.TensorPrice.Price.width_nonneg : 0 ≤ p.width g :=
  p.nonneg.infer1
variable
  [Field S']
    -- Revised for ShortFLT9, adapted from OpenAI.
open Topology
structure _root_.TensorPrice.Price.Outline (H : TensorPrice.Price S' Plane) where
  B : Type
  [fintype : Fintype B]
  [nonempty : Nonempty B]
  b : B → Plane
  unit : ∃ i j, Dist.dist (b i) (b j) = 1
  U : Set _
  nhds : U ∈ 𝓝 (H.pull b)
  β : ℝ
  nonneg : 0 ≤ β
  C : ℕ
attribute [instance] TensorPrice.Price.Outline.fintype TensorPrice.Price.Outline.nonempty
structure _root_.Schanuel.Cube.Device (K S B : Type) [Field K] where
  N : ℕ
  J : ℕ
  Npos : 0 < N
  Jpos : 0 < J
  Tile : Type
  [tiles : Fintype Tile]
  card : Fintype.card Tile = N * J
  X : Type
  [hidden : Fintype X]
  tile : Tile → S → X
  scaffold : TensorPrice.Raw K <| B ⊕ X
  live : scaffold.obj ≠ 0
  indicator : ∀ x, scaffold.val x = 0 ∨ scaffold.val x = 1
attribute [instance] Schanuel.Cube.Device.tiles Schanuel.Cube.Device.hidden
def _root_.Schanuel.Cube.Device.place (d : Schanuel.Cube.Device S' κ ι) :
    d.Tile → TensorPrice.Obj S' κ →*₀ TensorPrice.Obj S' (ι ⊕ d.X) := fun i =>
  Function.objMap <| Sum.inr ∘ d.tile i
structure _root_.TensorPrice.Price.Outline.Good {H : TensorPrice.Price S' Plane} (w : H.Outline)
    s T (L : Finset _) (d : Schanuel.Cube.Device S' κ w.B) where
  sparse : d.scaffold.val.support.ncard ≤ 2 ^ (w.C * d.J)
  lower (q : TensorPrice.Price ..) :
    q.pull Sum.inl ∈ w.U →
      d.J * (w.β + H.pull s T - 1) ≤ q d.scaffold.obj + ∑ i, q (d.place i T)
  upper {B'} [Finite B'] f p :
    p.pull f ∈ w.U →
      ∃ q' : TensorPrice.Price S' <| B' ⊕ d.X,
        q'.pull Sum.inl = p ∧
          let q := q'.pull <| Sum.map f id
          q d.scaffold.obj ≤ d.J * (w.β + 1) ∧
            ∃ e : FnR d.Tile,
              (∀ i, 0 ≤ e i) ∧
                ∑ i, e i ≤ d.N * d.J ∧
                  ∀ i, ∀ W ∈ L, d.N * q (d.place i W) ≤ H.pull s W + e i
  rough {B'} f p :
    ∃ q' : TensorPrice.Price S' <| B' ⊕ d.X,
      q'.pull Sum.inl = p ∧
        let q := q'.pull <| Sum.map f id
        q d.scaffold.obj ≤ w.C * d.J * p.width f ∧ ∀ i W, q (d.place i W) = 0
def _root_.TensorPrice.Price.Square H :=
  ∀ {S} [Finite S] [Nonempty S] s T L,
    ∃ w : TensorPrice.Price.Outline H,
      ∀ t, ∃ d : Schanuel.Cube.Device S' S w.B, t ≤ d.N ∧ w.Good s T L d
def _root_.TensorPrice.Price.Homog (p : TensorPrice.Price S' Plane) :=
  ∀ t, 0 ≤ t → ∀ x, p.pull (t • ·) x = t * p x
def _root_.Schanuel.Cube.Amplification :=
  ∀ K [Field K] [NumberField K],
    ∃ H : TensorPrice.Price K Plane,
      H.d = Dist.dist ∧
        H.Homog ∧
          H.Square
            -- Revised for ShortFLT9, adapted from OpenAI.
abbrev _root_.Finset.sh (s : Finset Plane) I :=
  Function.layoutShared (fun x : s => x.val) I
lemma _root_.Flat.log_two : 0 < Real.log 2 :=
  by positivity
lemma _root_.Flat.bits_log I : bits I * Real.log 2 = Real.log (Nat.card I) := by
  rw [bits, Real.logb, Flat.log_two.ne'.div_mul_cancel₀]
def _root_.Function.Tight (W : Finset Plane → ℝ) :=
  ∀ a b, W { a, b } = Dist.dist a b
def _root_.Layout.ProfileBound [Finite κ] (L : Layout Plane κ) T p :=
  ∀ {W} (P : W.Price (ExtendedRiemannHypothesis.trivAV S')),
    Function.Tight W → P.val L T ≤ ↑(p * Real.log 2)
lemma _root_.Function.Price.val_sh {W}
    (P : Function.Price W <| ExtendedRiemannHypothesis.trivAV S') {s} (hs : s.Nonempty) I
    [FiniteNE I] :
    P.val (s.sh I) ((Function.tensorShared _ _) S') = ↑(W s * Real.log (Nat.card I)) := by
  simp_all [hs.to_subtype, P.val_shared]
def _root_.Layout.Push [CommSemiring κ] {Y} [Fintype ι] [Fintype Y] (L : Layout Plane ι)
    (T : ι → κ) M (U : Y → κ) :=
  ∃ f, L.Local M f ∧ ∀ g : Y → κ, ∑ x, T x * g (f x) = ∑ y, U y * g y
attribute [simp] TensorPrice.Price.d_pull TensorPrice.Price.width_pull
  TensorPrice.Price.scale_apply TensorPrice.Price.width_scale
