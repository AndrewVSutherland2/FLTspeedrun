-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.Constructors
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {«u»} {L : Series «u»}
  {«X» Y : ι → Type}
  {«C» : ι → Type} [Q i Finite F «C» i] [Q i Nonempty F «C» i]
  {D : ι → Type} [Q i Finite F D i] [Q i Nonempty F D i]
section
variable {Γ : Ctx L «C»} {Δ : Ctx L D}
variable {s t}
variable {f e}
  {x x' : Q i «C» i → «X» i} {y}
/-- Swap the last two factors. -/
def swap3 (A «B» «C» : Type) : (A × «B») × «C» ≃ (A × «C») × «B» where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun y := ((y.1.1,y.2),y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
variable [Q i Finite F Y i] [Q i AddCommGroup F Y i]
  {«P» : Raw L «X»} {«Q» : Raw L Y}
section
variable («P» : Raw L «X»)
theorem Raw.shift_zero : P.shift 0 = «P» := by simp [shift]
theorem Raw.shift_shift s t : V P.shift s shift t = P.shift B s t := by
  simp

theorem Raw.seed_shift s : V P.shift s seed = P.seed.shift s :=
  Ctx.ext rfl <| funext k Body.comap_shift ..
end

namespace Ctx
theorem att_ext (Γ : Ctx ..) («P» : Raw L «X») (x : Q i «C» i → «X» i) :
    Γ.Ext G Γ.att «P» x k Prod.fst :=
  ⟨Eventually.of_forall k Env.local_fst,
    Eventually.of_forall k .intro _ rfl⟩

theorem Iso.att (h : Γ.Iso Δ e) «P» (x : Q i «C» i → «X» i) :
    Γ.att «P» x |>.Iso (Δ.att «P» μ i d x i <| e i d)
      ν i e i |>.prodCongr <| Equiv.refl _ := ⟨h.env.mono fun _ hi _ _ _ => and_congr Res hi
        Iff.rfl,
    h.body.mono μ _ hi by
        simp  [att_b,hi,Body.comap_add,Body.comap_comap]
        rfl⟩

theorem att_swap (Γ : Ctx ..)
    «P» («Q» : Raw L Y) (x : Q i «C» i → «X» i) y :
    (Γ.att «P» x |>.att «Q» μ i p y i p.1).Iso
      (Γ.att «Q» y |>.att «P» μ i p x i p.1)
      k swap3 .. := ⟨Eventually.of_forall fun _ _ _ _ => and_right_comm,
    Eventually.of_forall k by
        simp
        exact add_right_comm ..⟩

theorem inc_congr (Γ : Ctx ..) («P» : Raw L «X») («k» : tail i «u» x i = x' i) :
    Γ.inc «P» x = Γ.inc «P» x' := by
  unfold inc
  rw [(price_congr rfl <| k.mono μ _ hi by simp [att_b,hi]: X Γ.att «P» x price
      = X Γ.att «P» x' price)]

section
variable (h : Γ.Supplies «P» x)
include h
theorem Supplies.inc : Γ.inc «P» x = 0 := h <| ext_refl Γ
theorem Supplies.ext («k» : Γ.Ext Δ f) : Δ.Supplies «P» μ i d x i <| f i d :=
  fun _ _ _ _ _ e => h <| k.trans e
theorem Supplies.congr («k» : tail i «u» x i = x' i) : Γ.Supplies «P» x' := fun D _
  _ Δ f he => (inc_congr _ _ <| k.mono μ _ hi by simp  [hi]).trans <| h he
end

theorem Iso.supplies (h : Γ.Iso Δ e) : Δ.Supplies «P» (μ i d x i <| e i d) ↔ Γ.Supplies «P» x := by
  refine ⟨ν «k» J, ν «k» k.ext h.ext⟩
  simpa using k.ext h.symm.ext

theorem prod_att_right (Γ : Ctx L «C») Δ «P» (x : Q i D i → «X» i) :
    V Γ.prod G Δ.att «P» x Iso (Γ.prod Δ |>.att «P» μ i p x i p.2)
      k Equiv.prodAssoc .. := ⟨Eventually.of_forall fun _ _ _ _ => and_assoc,
    Eventually.of_forall k by
        simp
        exact add_assoc ..⟩

theorem inc_shift (Γ : Ctx ..) («P» : Raw L «X») (x : Q i «C» i → «X» i) s :
    V Γ.shift s inc F P.shift s x = Γ.inc «P» x := by
  have auxLemma (Γ : Ctx ..) («P» : Raw L «X») (x : Q i «C» i → «X» i) s :
    X Γ.att «P» x shift s = V Γ.shift s att F P.shift s x
  refine Ctx.ext rfl J
  funext
  simp
  unfold inc
  rw [← auxLemma,Raw.seed_shift,price_shift,price_shift,price_shift,(funext ν i drift_prod F L.lab
      i .. :
      (ν i Γ.att .. |>.A i |>.drift _) =
      ν i V Γ.A i drift _ + V P.seed.A i drift _), Asymptotic.mk_add]
  abel

theorem supplies_shift : V Γ.shift s Supplies F P.shift s x ↔ Γ.Supplies «P» x := by
  constructor
  intro h D _ _ Δ f he
  rw [← inc_shift ..]
  exact h <| he.shift s
  intro h D _ _ Δ f he
  rw [← inc_shift .., Raw.shift_shift, add_neg_cancel, Raw.shift_zero]
  apply h
  simpa [shift_shift] using he.shift <| -s

theorem occurs_shift : V Γ.shift s Occurs F P.shift s x ↔ Γ.Occurs «P» x := by
  refine exists_congr ν y and_congr Iff.rfl J
  simp [free_shift, Raw.shift]

theorem Iso.inc (h : Γ.Iso Δ e) «P» (x : Q i «C» i → «X» i) :
    Δ.inc «P» (μ i d x i <| e i d) = Γ.inc «P» x := by
  unfold Ctx.inc
  rw [h.att .. |>.price,h.price]

section
variable (Γ : Ctx L «C»)
theorem inc_prod_right Δ «P»
    (x : Q i D i → «X» i) :
    V Γ.prod Δ inc «P» (μ i p x i p.2) = Δ.inc «P» x := by
  unfold inc
  rw [Γ.prod_att_right .. |>.price, price_prod, price_prod]
  abel

theorem inc_prod_left (Γ : Ctx ..) (Δ : Ctx L D) «P» (x : Q i «C» i → «X» i) :
    V Γ.prod Δ inc «P» (μ i p x i p.1) = Γ.inc «P» x :=
  (Δ.iso_swap Γ |>.inc «P» μ i p x i p.2).trans <| inc_prod_right ..

theorem inc_zero («P» : Raw L «X») : Γ.inc «P» 0 = 0 := by
  have auxLemma (Γ : Ctx L «C») («P» : Raw L «X») : Γ.att «P» 0 = Γ.prod P.seed
  refine Ctx.ext rfl J
  funext
  simp
  rfl
  simp [inc, auxLemma, price_prod]
end
theorem inc_swap (Γ : Ctx ..)
    «P» («Q» : Raw L Y) (x : Q i «C» i → «X» i) y :
    Γ.inc «P» x + X Γ.att «P» x inc «Q» (μ i p y i p.1) =
      Γ.inc «Q» y + X Γ.att «Q» y inc «P» μ i p x i p.1 := by
  unfold inc
  rw [Γ.att_swap .. |>.price]
  abel

variable (h : Γ.Supplies «P» x)
include h
theorem Supplies.inc_att «Q» (y : Q i «C» i → Y i) :
    X Γ.att «P» x inc «Q» (μ i p y i p.1) = Γ.inc «Q» y := by
  have e := Γ.inc_swap «P» «Q» x y
  rwa [h.inc,zero_add,V h.ext Res Γ.att_ext inc,add_zero] at e

theorem Supplies.att :
    X Γ.att «P» x Supplies «Q» (μ i p y i p.1) ↔ Γ.Supplies «Q» y := by
  refine mk J ν «k» k.ext <| Γ.att_ext ..
  intro «k» D _ _ Δ f he
  have hh := «k» <| (by
    use he.local'.mono fun _ hi _ _ _ e => mk F hi e.1 e.2
    filter_upwards [he.more] with i hi
    obtain ⟨b,hb⟩ := hi
    use b.comap Prod.fst
    simp  [att_b,hb,Body.comap_add,Body.comap_comap]
    exact add_right_comm .. : Γ.att «P» x |>.Ext (Δ.att «P» μ i d x i <| f i d)
      μ i p (f i p.1,p.2))
  exact h.ext he |>.inc_att .. |>.symm.trans hh
end Ctx

/-! ### Occurrence and supply -/

def shearEquiv {U «V» : Type} [AddCommGroup «V»] (f : U → «V») : U × «V» ≃ U × «V» where
  toFun p := (p.1, f p.1 - p.2)
  invFun p := (p.1, f p.1 - p.2)
  left_inv _ := Prod.ext rfl <| sub_sub_cancel ..
  right_inv _ := Prod.ext rfl <| sub_sub_cancel ..

namespace Ctx
/-- A valid body is free once present. -/
theorem free_valid {b } : Valid L b → (tail i «u» E d Γ.b i = d + V b i comap F x i) →
    Γ.Free ν i b i |>.comap <| x i :=
  by
  intro hv h D _ _ Δ f e
  refine le_antisymm G price_le_of_fle rfl J <| price_le_more _ _
  have hid := weak hv |>.idem.comap x |>.comap f
  intro ε hε
  filter_upwards [h, e.more, hid ε hε] with i hi he hid
  obtain ⟨c,hc⟩ := hi
  obtain ⟨d,hd⟩ := he
  rw [more_b, hd, hc, Body.comap_add, add_right_comm _ _ d, add_assoc]
  simp only [Body.comap_add] at hid
  exact hid.add_left _

theorem occurs_att (Γ : Ctx ..) («P» : Raw L «X») (x : Q i «C» i → «X» i) :
    Γ.att «P» x |>.Occurs «P» μ i p x i p.1 := by
  use k Prod.snd, Eventually.of_forall k Env.local_snd
  exact free_valid P.valid <| Eventually.of_forall k .intro _ rfl

theorem price_le_on {b c } (h : FLE L b c) (e : Q i D i ≃ «C» i)
    (he : tail i «u» V Δ.A i IsIso F Γ.A i <| e i) (hb : Q i V Γ.b i comap F e i = b i)
    (hc : Q i Δ.b i = c i) : Γ.price ≤ Δ.price := by
  let Θ : Ctx .. := .«mk» Δ.A _ <| Γ.sep.mono μ i hi hi.comap V e i injective
  rw [← (⟨he, .of_forall ν i rfl⟩ : Γ.Iso Θ e).price]
  exact price_le_of_fle rfl <| by simpa  [Θ, hb, funext hc]

section
variable (h : Γ.Occurs «P» x)
include h
theorem Occurs.inc_sub_le x' :
    Γ.inc «P» C x x' ≤ Γ.inc «P» x' := by
  refine sub_le_sub G sub_le_sub J le_rfl le_rfl
  obtain ⟨y, hy, hf⟩ := h
  -- Keep the occurring body on each side.
  rw [← V hf.ext Res Γ.att_ext price, ← V hf.ext Res Γ.att_ext price]
  let base i := Γ.b i |>.comap (Prod.fst : «C» i × P.Y i → «C» i)
  let a i (p : «C» i × P.Y i) := (x i p.1, y i p.1)
  let b i (p : «C» i × P.Y i) := (x' i p.1, p.2)
  -- Reindex the seed: shear by the occurring seed.
  apply price_le_on (weak P.valid |>.diff a b |>.add_left base) _ <| hy.mono μ i hf by
    have «k» : Γ.A i |>.prod F P.B i |>.«Local» w V Γ.A i prod P.B i <| shearEquiv <| y i
    intro _ _ _ e
    use e.1
    simpa [shearEquiv, sub_eq_add_neg] using P.addB i |>.add F hf e.1 <| P.addB i |>.neg e.2
    exact Env.isIso_iff.mpr mk «k» «k»
  intro i
  simp
  rw [add_assoc, add_comm _ <| P.b i |>.comap _]
  rfl
  intro i
  simp
  rw [add_assoc, add_comm _ <| P.b i |>.comap _]
  rfl

theorem Occurs.inc_sub x' : Γ.inc «P» C x x' = Γ.inc «P» x' :=
  by
  apply le_antisymm <| h.inc_sub_le x'
  simpa   using h.inc_sub_le <| x-x'
end
theorem Occurs.supplies : Γ.Occurs «P» x → Γ.Supplies «P» x := by
  intro h D _ _ Δ f e
  have hLocal : Δ.Occurs «P» μ i d x i <| f i d
  obtain ⟨y,hy,hf⟩ := h
  refine receipt _ F hy.ext e J
  simpa  [Function.comp_def] using hf.ext e
  simpa  [inc_zero] using hLocal.inc_sub 0

theorem supplies_att (Γ : Ctx ..) («P» : Raw L «X») (x : Q i «C» i → «X» i) :
    Γ.att «P» x |>.Supplies «P» μ i p x i p.1 := Γ.occurs_att .. |>.supplies
theorem Supplies.inc_sub (h : Γ.Supplies «P» x) x' :
    Γ.inc «P» C x x' = Γ.inc «P» x' := by
  rw [← h.inc_att .., ← h.inc_att ..]
  exact Γ.occurs_att .. |>.inc_sub _

theorem supplies_const (Γ : Ctx L «C») «P» (x : Q i «X» i) :
    Γ.Supplies «P» μ i _ x i := by
  refine Occurs.supplies receipt _ (Γ.local_const P.B k 0) J
  exact free_zero Γ |>.congr <| weak P.valid |>.const _ |>.mono μ _ hi hi.symm

variable (h : Γ.Supplies «P» x)
include h
theorem Supplies.inc_add x' :
    Γ.inc «P» B x x' = Γ.inc «P» x' := by
  simpa   using V h.inc_sub C 0 x' trans <| Γ.supplies_const «P» 0 |>.inc_sub x'

theorem Supplies.add (h' : Γ.Supplies «P» x') : Γ.Supplies «P» <| x+x' := fun D _ _
  Δ f e => h.ext e |>.inc_add _ |>.trans V h'.ext e inc

theorem Supplies.neg : Γ.Supplies «P» <| -x := by
  intro D _ _ Δ f e
  have eq := h.ext e |>.inc_add <| - μ i d x i <| f i d
  rw [add_neg_cancel,inc_zero] at eq
  exact eq.symm
end Ctx
end

variable {Γ : Ctx L «C»}
variable {s}
  {x : Q i «C» i → «X» i} {y : Q i «C» i → Y i}

theorem ray_growth (g : ℝ → ℝ) (h : Q t Z t → 2 * g t ≤ g B t t) (hz : g 0 ≤ 0)
    {c } («k» : tail t atTop g t ≤ c) {t } : Z t → g t ≤ 0 := by
  intro ht
  rcases ht.eq_or_lt with rfl|ht
  assumption
  by_contra! hg
  obtain ⟨n,hn,hn'⟩ := (((tendsto_pow_atTop_atTop_of_one_lt <| by norm_num).atTop_mul_const ht :
    Tendsto (2^· * t) ..).eventually «k» |>.and <| (tendsto_atTop_of_geom_le (by simpa ) (show
      1 < 2 by norm_num)
      ν n by
        simpa  [pow_succ', two_mul, add_mul] using h _ <| by positivity : Tendsto (ν n g <|
          eK n * t) ..).eventually <| eventually_gt_atTop c).exists
  exact hn'.not_ge hn

/-- Doubling argument on rays. Uniformize the inequality and bound
for the pointwise representative (allowing ε slack), so as to use
Archimedeanity. -/
theorem ray_bound {«F» : (ι → ℝ) → Asymptotic «u»}
    (rep : ∃ f : ι → ℝ → ℝ, Q t «F» t = Asymptotic.mk «u» ν i f i <| t i)
    (mid : Q t Z t → «F» t + «F» t ≤ «F» 0 + «F» B t t) (bd : E c tail t atTop «F» t ≤ c)
    {t} : Z t → «F» t ≤ «F» 0 := by
  have auxLemma s (p : ι → ℝ → Prop)
    (h : ∀ t : ι → ℝ, s ≤ t → tail i «u» p i <| t i) : tail i «u» Q t s i ≤ t → p i t
  choose t hst ht using (by
    intro i
    by_cases «k» : Q t s i ≤ t → p i t
    use s i, le_rfl, Function.const _ «k»
    grind : Q i E t s i ≤ t ∧ (p i t → Q t s i ≤ t → p i t))
  exact h t hst |>.mono ht
  intro ht
  obtain ⟨f,hf⟩ := rep
  obtain ⟨c,hc⟩ := bd
  obtain ⟨c,rfl⟩ := Asymptotic.mk_surjective _ c
  obtain ⟨s,hs⟩ := eventually_atTop.1 hc
  simp only [hf, ← Asymptotic.mk_add, Asymptotic.mk_le] at mid hs ⊢
  intro ε hε
  filter_upwards [
    auxLemma 0 (μ i t f i t + f i t ≤ f i 0 + f i B t t + ε) μ t ht mid t ht ε hε,
    auxLemma s (μ i t f i t ≤ c i + ε) μ t ht hs t ht ε hε] with i h «k»
  rw [← sub_nonpos]
  refine ray_growth (f i · - B G f i 0 ε) J (by linarith) (c := c i - f i 0) J <| ht i
  intro t ht; linarith [h t ht]
  filter_upwards [eventually_ge_atTop _] with t ht; linarith [«k» t ht]

variable [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
variable [Q i Finite F Y i] [Q i AddCommGroup F Y i]
theorem Ctx.price_mid (Γ₀ Γ₁ Γm : Ctx L «C») : Γ₀.A = Γm.A → Γ₁.A = Γm.A → (tail i «u» Body.Slide
    cap 1 2 F Γ₀.b i F Γ₁.b i <| Γm.b i) → Γm.price + Γm.price ≤ Γ₀.price + Γ₁.price :=
  by
  intro e₀ e₁ h
  simp  [price,e₀,e₁,← Asymptotic.mk_add]
  apply Asymptotic.mk_mono
  filter_upwards [Γ₀.sep, Γ₁.sep, Γm.sep, h] with i h₀ h₁ hm hi
  linarith [Costs.cost_slide F Γm.A i hi ⟨by norm_num, by norm_num⟩ h₀ h₁ hm]

theorem slide_mid_shift {K «X» } (b : Body K «X») s :
    Body.Slide cap 1 2 b F b.shift B s s <| b.shift s := by
  simpa [← two_smul ℝ] using Body.Slide.refl (t := 1/2) b |>.shift 0 <| s+s

theorem Ctx.price_shift_double (Γ : Ctx L «C») s :
    V Γ.shift s price + V Γ.shift s price =
      Γ.price + V Γ.shift B s s price := by
  rw [← shift_shift, price_shift <| Γ.shift s, price_shift]
  simp
  abel

/-! ### Saturation high up -/

theorem Raw.exists_high_var «P» (I : ι → Sector) :
    ∃ t : ι → ℝ, ∀ ⦃«C» ⦄ [Q i Finite <| «C» i] [Q i Nonempty <| «C» i]
      ⦃Γ : Ctx L «C»⦄ ⦃x : Q i «C» i → «X» i ⦄, (tail i «u» V Γ.A i Typed F I i <| x i) →
      Γ.At (up <| t ·) x → Γ.Supplies «P» x := by
  have auxLemma (I : Sector) («S» : Finset Plane) :
    E t Local r I Local a «S» temp r a ≤ t
  obtain ⟨t,ht⟩ := isCompact_Icc  (b := I.hi).bddAbove_image
    V continuous_topTemp «S» continuousOn
  use t, fun r hr _ ha => le_topTemp ha r |>.trans <| ht receipt r hr rfl
  obtain ⟨«S»,hS⟩ := Eventually.choice V weak P.valid taps
  choose t ht using ν i auxLemma ..
  use t, fun _ _ _ Γ x hx ha => Ctx.Occurs.supplies receipt _ (Γ.local_const P.B k 0) J
  apply (Ctx.free_taps_of_at ha hx
    <| Eventually.of_forall ν i by simpa using ht i).mono
  filter_upwards [hS] with i hi
  apply Body.comap_mono hi _ |>.trans
  simp
  exact Body.taps_mono _ (by rfl) names _ _ e Prod.ext e rfl

theorem Raw.exists_high «P» I :
    ∃ t : ι → ℝ, ∀ ⦃«C» ⦄ [Q i Finite <| «C» i] [Q i Nonempty <| «C» i]
      ⦃Γ : Ctx L «C»⦄ ⦃x : Q i «C» i → «X» i ⦄, Γ.Typed I x →
      Γ.At (up <| t ·) x → Γ.Supplies «P» x := P.exists_high_var _

namespace Ctx
theorem at_shift_up (Γ : Ctx L «C») (s : ι → ℝ) :
    ∀ᶠ t : ι → ℝ in atTop,
      (Γ.shift (up <| t ·)).At (up <| s ·) k id := by
  obtain ⟨r,hr⟩ := Γ.exists_at
  filter_upwards [eventually_ge_atTop _] with t ht
  exact at_shift.mpr <| hr.cool <| Eventually.of_forall μ i _ by
    simpa using sub_le_comm.mp ht i

theorem supplies_shift_up (Γ : Ctx ..) («P» : Raw L «X») (x : Q i «C» i → «X» i) :
    ∀ᶠ t : ι → ℝ in atTop, (Γ.shift (up <| t ·)).Supplies «P» x := by
  obtain ⟨I,hI⟩ := env_i_exists Γ.A
  obtain ⟨s,hs⟩ := P.exists_high_var I
  filter_upwards [Γ.at_shift_up s] with t ht
  exact hs (Eventually.of_forall ν i hI i |>.post _) <| ht.map x

/-! ### Decoupling

Translate upward the second of two independent contexts. We claim that
the increment on any value, involving both assignments, cannot increase.
-/

theorem inc_prod_shift_le (Γ : Ctx ..) Δ («P» : Raw L «X») (z : Q i «C» i × D i → «X» i)
    {t : ι → ℝ} : Z t → (Γ.prod <| Δ.shift (up <| t ·)).inc «P» z ≤ V Γ.prod Δ inc «P» z := by
  have auxLemma (Γ : Ctx ..) Δ
    («P» : Raw L «X») (z : Q i «C» i × D i → «X» i) s :
    V Γ.prod F Δ.shift s inc «P» z + V Γ.prod F Δ.shift s inc «P» z ≤
      V Γ.prod Δ inc «P» z + V Γ.prod F Δ.shift B s s inc «P» z
  simp only [inc, price_prod, sub_add_sub_comm]
  apply sub_le_sub _ le_rfl
  apply sub_le_sub
  apply price_mid
  funext; simp
  funext; simp
  exact Eventually.of_forall ν i (Body.Slide.refl _ |>.add
      <| slide_mid_shift .. |>.comap _).comap _ |>.add
      <| Body.Slide.refl _
  simp [add_add_add_comm, price_shift_double]
  intro ht
  let «G» (s : ι → ℝ) := Γ.prod <| Δ.shift (up <| s ·)
  have hz : «G» 0 = Γ.prod Δ
  simp [«G», ← Pi.zero_def]
  rw [← hz]
  apply ray_bound («F» := ν s «G» s |>.inc ..) _ _ (by
    obtain ⟨I,hI⟩ := env_i_exists V Γ.prod Δ A
    obtain ⟨s,hs⟩ := P.exists_high_var I
    let Γ' := Γ.more ν i Body.tap _ w up s i id
    use Γ'.price - Γ.price
    filter_upwards [Δ.at_shift_up s] with t ht
    let Δ' := Δ.shift (up <| t ·)
    apply sub_le_sub G sub_le_sub (price_mono rfl
        <| Eventually.of_forall k add_le_add G Body.comap_mono G add_le_add G Body.comap_mono Res
        Body.le_add _ le_rfl _
          le_rfl : (Γ.prod Δ' |>.att ..).price ≤
              (Γ'.prod Δ' |>.att «P» z).price) le_rfl le_rfl |>.trans
    rw [← zero_add <| Γ'.price - _, ← (hs (Eventually.of_forall ν i hI i |>.post _)
        <| V V (at_body <| Eventually.of_forall k by simp
            [Γ',add_assoc]: Γ'.At _ k id).ext F Γ'.prod_ext_left Δ' pair w ht.ext
            Γ'.prod_ext_right Δ' map z :
              Γ'.prod Δ' |>.Supplies «P» z).inc, inc, price_prod,
            price_prod]
    apply le_of_eq
    abel) ht
  let cost {«E» } [Q i Finite <| «E» i] [Q i Nonempty <| «E» i]
      (Θ : Ctx L «E») i := Θ.b i |>.cost <| Θ.A i
  use μ i r cost G («G» k r).att «P» z i -
    cost («G» k r) i - cost P.seed i
  intro
  rfl
  intro s _
  rw [hz]
  simp only [«G», Pi.add_apply, up_add]
  exact auxLemma Γ Δ «P» z _

theorem inc_nonneg (Γ : Ctx ..) («P» : Raw L «X») (x : Q i «C» i → «X» i) : Z Γ.inc «P» x := by
  obtain ⟨t,ht,«k»⟩ := (eventually_ge_atTop 0 |>.and <| Γ.supplies_shift_up «P» x).exists
  have h := Γ.inc_prod_shift_le Γ «P» (μ i p x i p.2) ht
  rwa [inc_prod_right .., inc_prod_right .., k.inc] at h

theorem inc_le_inc_add (Γ : Ctx ..) Δ
    («P» : Raw L «X») (x : Q i «C» i → «X» i) (y : Q i D i → «X» i) :
    Γ.inc «P» x ≤ V Γ.prod Δ inc «P» μ i p x i p.1 + y i p.2 := by
  obtain ⟨t,ht,«k»⟩ := (eventually_ge_atTop 0 |>.and <| Δ.supplies_shift_up «P» y).exists
  apply le_trans _ <| Γ.inc_prod_shift_le Δ «P» _ ht
  rw [← inc_prod_left Γ F Δ.shift _ ..]
  have e := V k.ext F Γ.prod_ext_right _ inc_add μ i p x i p.1
  rw [add_comm] at e
  exact le_of_eq e.symm

/-! ### Products of raw probes -/

@[simps]
def pi {κ: Type} [Fintype κ] {«C»: κ → ι → Type} [R j i Finite <| «C» j i] [R j i Nonempty
    <| «C» j i]
    (Γ : Q j Ctx L <| «C» j) : Ctx L ν i Q j «C» j i where
  A i := Env.pi ν j Γ j |>.A i
  b i := S j (Γ j |>.b i).comap (· j)
  sep := by
    have h : tail i «u» Q j Γ j |>.b i |>.Sep := eventually_all.mpr (Γ · |>.sep)
    exact h.mono μ _ h Body.sep_pi h
end Ctx

theorem Ctx.price_pi {κ : Type} [Fintype κ] {«C» : κ → ι → Type}
    [R j i Finite <| «C» j i] [R j i Nonempty <| «C» j i]
    (Γ : Q j Ctx L <| «C» j) : V Ctx.pi Γ price = S j V Γ j price := by
  unfold price
  rw [← Asymptotic.mk_sum]
  have h : tail i «u» Q j Γ j |>.b i |>.Sep :=
    eventually_all.mpr (Γ · |>.sep)
  exact Asymptotic.mk_congr <| h.mono k Costs.cost_pi _

section
variable {b : Q i Body F L.lab i F «X» i}
variable (h : Valid L b)
theorem Raw.seed_price_ofBody : (Raw.ofBody h).seed.price = 0 := by
  apply Asymptotic.mk_congr
  filter_upwards [weak h |>.const (Y := k Unit) 0] with i hi
  rw [(by
    simp
    assumption : (Raw.ofBody h).seed.b i = 0), ← Body.tap_const  (y := ())]
  exact Costs.cost_tap_zero ..

theorem Ctx.inc_ofBody (Γ : Ctx ..) (h : Valid L b) (x : Q i «C» i → «X» i) :
    Γ.inc F Raw.ofBody h x =
      (Γ.more ν i b i |>.comap <| x i).price - Γ.price := by
  rw [inc, (⟨Eventually.of_forall fun _ _ _ _ => ⟨And.left, (.intro · Env.rel_refl)⟩,
     Eventually.of_forall k by
       simp
       rfl⟩ : (Γ.more ν i b i |>.comap _).Iso G Γ.att F Raw.ofBody h x
      k Equiv.prodPUnit _).price, Raw.seed_price_ofBody, sub_zero]

theorem Ctx.supplies_ofBody :
    Γ.Supplies F Raw.ofBody h x ↔ Γ.Free ν i b i |>.comap <| x i := by
  simp only [Supplies, inc_ofBody, Free, sub_eq_zero, Body.comap_comap, Function.comp_def]
end

theorem Ctx.inc_tap (Γ : Ctx ..) s (x : Q i «C» i → «X» i) :
    Γ.inc F Raw.tap s x =
      (Γ.more ν i Body.tap F L.lab i F s i <| x i).price - Γ.price := by
  simp [Raw.tap, inc_ofBody]

theorem Ctx.supplies_tap : Γ.Supplies F Raw.tap s x ↔ Γ.At s x := by
  simp [Raw.tap, supplies_ofBody, At]

theorem Raw.seed_price_prod («P» : Raw L «X») («Q» : Raw L Y) :
    (P.prod «Q»).seed.price = P.seed.price + Q.seed.price := by
  rw [(by
    refine Ctx.ext rfl J
    funext
    simp
    rfl : V P.prod «Q» seed = P.seed.prod Q.seed), Ctx.price_prod]

theorem Ctx.inc_prod (Γ : Ctx ..) «P» («Q» : Raw L Y)
    (x : Q i «C» i → «X» i) (y : Q i «C» i → Y i) :
    Γ.inc F P.prod «Q» (μ i c (x i c,y i c)) =
      Γ.inc «P» x + X Γ.att «P» x inc «Q» μ i p y i p.1 := by
  unfold inc
  rw [(⟨Eventually.of_forall fun _ _ _ _ => and_assoc,
     Eventually.of_forall k by
       simp
       exact add_assoc ..⟩ : (Γ.att F P.prod «Q» μ i c (x i c, y i c)).Iso
      _
      k Equiv.prodAssoc ..).price, Raw.seed_price_prod]
  abel

theorem Ctx.supplies_prod {«P» «Q» } :
    Γ.Supplies F P.prod «Q» (μ i c (x i c,y i c)) ↔
      Γ.Supplies «P» x ∧ Γ.Supplies «Q» y := by
  have both (h : Γ.Supplies F P.prod «Q» μ i c (x i c,y i c))
      {D } [Q i Finite <| D i] [Q i Nonempty <| D i]
      {Δ : Ctx L D} {f } (e : Γ.Ext Δ f) :
      Δ.inc «P» _ = 0 ∧ Δ.inc «Q» _ = 0
  have he := h e
  rw [inc_prod ..] at he
  use X add_eq_zero_iff_of_nonneg W inc_nonneg _ _ _ W inc_nonneg _ _ _ mp he |>.1
  rw [inc_swap _ _ _ _ μ i d y ..] at he
  exact X add_eq_zero_iff_of_nonneg W inc_nonneg _ _ _ W inc_nonneg _ _ _ mp he |>.1
  use ν h ⟨fun _ _ _ _ _ e => both h e |>.1, fun _ _ _ _ _ e => both h e |>.2⟩
  intro h D _ _ Δ f e
  rw [inc_prod ..,
      h.1.ext e |>.inc, h.1.ext e |>.inc_att _ μ i d y .., h.2.ext e |>.inc, add_zero]

section
variable {κ} [Fintype κ] {«X» : κ → ι → Type}
    [R j i Finite G «X» j i] [R j i AddCommGroup G «X» j i]

theorem Raw.seed_price_pi («P» : Q j Raw L <| «X» j) :
    (Raw.pi «P»).seed.price = S j («P» j).seed.price := by
  rw [(by
    refine Ctx.ext rfl J
    funext
    simp
    rfl : V Raw.pi «P» seed = Ctx.pi («P» · |>.seed)), Ctx.price_pi]

theorem Ctx.inc_pi {«C» : κ → ι → Type} [R j i Finite <| «C» j i] [R j i Nonempty <| «C» j i]
    Γ («P» : Q j Raw L _) (x : R j i «C» j i → «X» j i) :
    V Ctx.pi Γ inc F Raw.pi «P» (names i z j x j i <| z j) =
      S j V Γ j inc F «P» j F x j := by
  unfold inc
  rw [← (⟨Eventually.of_forall fun _ _ _ _ => forall_and,
     Eventually.of_forall k by
       simp only [pi_b, att_b, Raw.pi, Body.comap_add, Body.comap_sum,
         Body.comap_comap, Finset.sum_add_distrib]
       rfl⟩ : Ctx.pi Γ |>.att F Raw.pi «P» _ |>.Iso
      (Ctx.pi ν j Γ j |>.att ..)
      k Equiv.arrowProdEquivProdArrow ..).price, price_pi, price_pi, Raw.seed_price_pi,
        Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
