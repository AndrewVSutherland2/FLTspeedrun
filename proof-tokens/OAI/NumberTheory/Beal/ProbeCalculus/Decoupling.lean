-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.Constructors
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
section
variable {Γ : Ctx L C} {Δ : Ctx L D}
variable {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}
/-- Swap the last two factors. -/
def swap3 (A B C : Type) : (A × B) × C ≃ (A × C) × B where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun y := ((y.1.1,y.2),y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Raw L X} {Q : Raw L Y}
theorem Raw.shift_zero (P : Raw L X) : P.shift 0 = P := by simp [shift]
theorem Raw.shift_shift (P : Raw L X) s t : (P.shift s).shift t = P.shift (s+t) := by
  simp 

theorem Raw.seed_shift (P : Raw L X) s : (P.shift s).seed = P.seed.shift s :=
  Ctx.ext rfl <| funext fun _ => Body.comap_shift ..

namespace Ctx
theorem att_ext (Γ : Ctx ..) (P : Raw L X) (x : ∀ i, C i → X i) :
    Γ.Ext (Γ.att P x) fun _ => Prod.fst :=
  ⟨Eventually.of_forall fun _ => Env.local_fst,
    Eventually.of_forall fun _ => .intro _ rfl⟩

theorem Ext.att (h : Γ.Ext Δ f) P (x : ∀ i, C i → X i) :
    (Γ.att P x).Ext (Δ.att P fun i d => x i <| f i d)
      fun i p => (f i p.1,p.2) := by
  use h.local'.mono fun _ hi _ _ _ e => ⟨hi e.1, e.2⟩
  filter_upwards [h.more] with i hi
  obtain ⟨b,hb⟩ := hi
  use b.comap Prod.fst
  simp  [att_b,hb,Body.comap_add,Body.comap_comap]
  exact add_right_comm ..

theorem Iso.att (h : Γ.Iso Δ e) P (x : ∀ i, C i → X i) :
    (Γ.att P x).Iso (Δ.att P fun i d => x i <| e i d)
      fun i => (e i).prodCongr <| Equiv.refl _ := ⟨h.env.mono fun _ hi _ _ _ => and_congr (hi ..)
        Iff.rfl,
    h.body.mono fun _ hi => by
        simp  [att_b,hi,Body.comap_add,Body.comap_comap]
        rfl⟩

theorem att_swap (Γ : Ctx ..)
    P (Q : Raw L Y) (x : ∀ i, C i → X i) y :
    ((Γ.att P x).att Q fun i p => y i p.1).Iso
      ((Γ.att Q y).att P fun i p => x i p.1)
      fun _ => swap3 .. := ⟨Eventually.of_forall fun _ _ _ _ => and_right_comm,
    Eventually.of_forall fun _ => by
        simp
        exact add_right_comm ..⟩

theorem inc_congr (Γ : Ctx ..) (P : Raw L X) (k : ∀ᶠ i in u, x i = x' i) :
    Γ.inc P x = Γ.inc P x' := by
  unfold inc
  rw [(price_congr rfl <| k.mono fun _ hi => by simp  [att_b,hi] : (Γ.att P x).price = (Γ.att P
    x').price)]

theorem Supplies.inc (h : Γ.Supplies P x) : Γ.inc P x = 0 := h <| ext_refl Γ
theorem Supplies.ext (h : Γ.Supplies P x) (k : Γ.Ext Δ f) : Δ.Supplies P fun i d => x i <| f i d :=
  fun _ _ _ _ _ e => h <| k.trans e
theorem Supplies.congr (h : Γ.Supplies P x) (k : ∀ᶠ i in u, x i = x' i) : Γ.Supplies P x' := fun D _
  _ Δ f he => (inc_congr _ _ <| k.mono fun _ hi => by simp  [hi]).trans <| h he

theorem Occurs.ext (h : Γ.Occurs P x) (k : Γ.Ext Δ f) : Δ.Occurs P fun i d => x i <| f i d := by
  obtain ⟨y,hy,hf⟩ := h
  refine ⟨_,hy.ext k,?_⟩
  simpa  [Function.comp_def] using hf.ext k

theorem Iso.supplies (h : Γ.Iso Δ e) : Δ.Supplies P (fun i d => x i <| e i d) ↔ Γ.Supplies P x := by
  refine ⟨fun k => ?_, fun k => k.ext h.ext⟩
  simpa using k.ext h.symm.ext

theorem prod_att_right (Γ : Ctx L C) Δ P (x : ∀ i, D i → X i) :
    (Γ.prod <| Δ.att P x).Iso ((Γ.prod Δ).att P fun i p => x i p.2)
      fun _ => Equiv.prodAssoc .. := ⟨Eventually.of_forall fun _ _ _ _ => and_assoc,
    Eventually.of_forall fun _ => by
        simp
        exact add_assoc ..⟩

theorem att_zero (Γ : Ctx L C) (P : Raw L X) : Γ.att P 0 = Γ.prod P.seed := by
  refine Ctx.ext rfl ?_
  funext 
  simp
  rfl

theorem shift_att (Γ : Ctx ..) (P : Raw L X) (x : ∀ i, C i → X i) s :
    (Γ.att P x).shift s = (Γ.shift s).att (P.shift s) x := by
  refine Ctx.ext rfl ?_
  funext 
  simp 

theorem inc_shift (Γ : Ctx ..) (P : Raw L X) (x : ∀ i, C i → X i) s :
    (Γ.shift s).inc (P.shift s) x = Γ.inc P x := by
  unfold inc
  rw [← shift_att, Raw.seed_shift, price_shift, price_shift, price_shift, (funext fun i =>
    drift_prod (L.lab i) .. :
      (fun i => ((Γ.att ..).A i).drift _) =
      fun i => (Γ.A i).drift _ + (P.seed.A i).drift _), Asymptotic.mk_add]
  abel

theorem supplies_shift : (Γ.shift s).Supplies (P.shift s) x ↔ Γ.Supplies P x := by
  constructor
  intro h D _ _ Δ f he
  rw [← inc_shift ..]
  exact h <| he.shift s
  intro h D _ _ Δ f he
  rw [← inc_shift .., Raw.shift_shift, add_neg_cancel, Raw.shift_zero]
  apply h
  simpa [shift_shift] using he.shift <| -s

theorem occurs_shift : (Γ.shift s).Occurs (P.shift s) x ↔ Γ.Occurs P x := by
  refine exists_congr fun y => and_congr Iff.rfl ?_
  simp [free_shift, Raw.shift]

theorem Iso.inc (h : Γ.Iso Δ e) P (x : ∀ i, C i → X i) :
    Δ.inc P (fun i d => x i <| e i d) = Γ.inc P x := by
  unfold Ctx.inc
  rw [(h.att ..).price,h.price]

theorem inc_prod_right (Γ : Ctx L C) Δ P
    (x : ∀ i, D i → X i) :
    (Γ.prod Δ).inc P (fun i p => x i p.2) = Δ.inc P x := by
  unfold inc
  rw [(Γ.prod_att_right ..).price, price_prod, price_prod]
  abel

theorem inc_prod_left (Γ : Ctx ..) (Δ : Ctx L D) P (x : ∀ i, C i → X i) :
    (Γ.prod Δ).inc P (fun i p => x i p.1) = Γ.inc P x :=
  ((Δ.iso_swap Γ).inc P fun i p => x i p.2).trans <| inc_prod_right ..

theorem inc_zero (Γ : Ctx L C) (P : Raw L X) : Γ.inc P 0 = 0 := by simp [inc, att_zero, price_prod]
theorem inc_swap (Γ : Ctx ..)
    P (Q : Raw L Y) (x : ∀ i, C i → X i) y :
    Γ.inc P x + (Γ.att P x).inc Q (fun i p => y i p.1) =
      Γ.inc Q y + (Γ.att Q y).inc P fun i p => x i p.1 := by
  unfold inc
  rw [(Γ.att_swap ..).price]
  abel

theorem Supplies.inc_att (h : Γ.Supplies P x) Q (y : ∀ i, C i → Y i) :
    (Γ.att P x).inc Q (fun i p => y i p.1) = Γ.inc Q y := by
  have e := Γ.inc_swap P Q x y
  rwa [h.inc,zero_add,(h.ext <| Γ.att_ext ..).inc,add_zero] at e

theorem Supplies.att (h : Γ.Supplies P x) :
    (Γ.att P x).Supplies Q (fun i p => y i p.1) ↔ Γ.Supplies Q y := by
  refine ⟨?_,fun k => k.ext <| Γ.att_ext ..⟩
  intro k D _ _ Δ f he
  have hh := k <| he.att ..
  exact ((h.ext he).inc_att ..).symm.trans hh
end Ctx

/-! ### Occurrence and supply -/

def shearEquiv {U V : Type} [AddCommGroup V] (f : U → V) : U × V ≃ U × V where
  toFun p := (p.1, f p.1 - p.2)
  invFun p := (p.1, f p.1 - p.2)
  left_inv _ := Prod.ext rfl <| sub_sub_cancel ..
  right_inv _ := Prod.ext rfl <| sub_sub_cancel ..

theorem isIso_shearEquiv {U V } [AddCommGroup V]
    {A : Env U} {B } {f : U → V} (hB : AdditiveEnv B) (hf : A.Local B f) :
    (A.prod B).IsIso (A.prod B) <| shearEquiv f := by
  have k : (A.prod B).Local (A.prod B) <| shearEquiv f
  intro _ _ _ e
  use e.1
  simpa [shearEquiv, sub_eq_add_neg] using hB.add (hf e.1) <| hB.neg e.2
  exact Env.isIso_iff.mpr ⟨k,k⟩

namespace Ctx
/-- A valid body is free once present. -/
theorem free_valid {b } (hv : Valid L b)
    (h : ∀ᶠ i in u, ∃ d, Γ.b i = d + (b i).comap (x i)) : Γ.Free fun i => (b i).comap <| x i := by
  intro D _ _ Δ f e
  refine le_antisymm (price_le_of_fle rfl ?_) <| price_le_more _ _
  have hid := ((weak hv).idem.comap x).comap f
  intro ε hε
  filter_upwards [h, e.more, hid ε hε] with i hi he hid
  obtain ⟨c,hc⟩ := hi
  obtain ⟨d,hd⟩ := he
  rw [more_b, hd, hc, Body.comap_add, add_right_comm _ _ d, add_assoc]
  simp only [Body.comap_add] at hid
  exact hid.add_left _

theorem occurs_att (Γ : Ctx ..) (P : Raw L X) (x : ∀ i, C i → X i) :
    (Γ.att P x).Occurs P fun i p => x i p.1 := by
  use fun _ => Prod.snd, Eventually.of_forall fun _ => Env.local_snd
  exact free_valid P.valid <| Eventually.of_forall fun _ => .intro _ rfl

theorem price_le_on {b c } (h : FLE L b c) (e : ∀ i, D i ≃ C i)
    (he : ∀ᶠ i in u, (Δ.A i).IsIso (Γ.A i) <| e i) (hb : ∀ i, (Γ.b i).comap (e i) = b i)
    (hc : ∀ i, Δ.b i = c i) : Γ.price ≤ Δ.price := by
  let Θ : Ctx .. := .mk Δ.A _ <| Γ.sep.mono fun i hi => hi.comap (e i).injective
  rw [← (⟨he, .of_forall fun i => rfl⟩ : Γ.Iso Θ e).price]
  exact price_le_of_fle rfl <| by simpa  [Θ, hb, funext hc] 

theorem Occurs.inc_sub_le (h : Γ.Occurs P x) x' :
    Γ.inc P (x-x') ≤ Γ.inc P x' := by
  refine sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl
  obtain ⟨y, hy, hf⟩ := h
  -- Keep the occurring body on each side.
  rw [← (hf.ext <| Γ.att_ext ..).price, ← (hf.ext <| Γ.att_ext ..).price]
  let base i := (Γ.b i).comap (Prod.fst : C i × P.Y i → C i)
  let a i (p : C i × P.Y i) := (x i p.1, y i p.1)
  let b i (p : C i × P.Y i) := (x' i p.1, p.2)
  -- Reindex the seed: shear by the occurring seed.
  apply price_le_on (((weak P.valid).diff a b).add_left base) _ <| hy.mono fun i => isIso_shearEquiv
    <| P.addB i
  intro i
  simp
  rw [add_assoc, add_comm _ <| (P.b i).comap _]
  rfl
  intro i
  simp
  rw [add_assoc, add_comm _ <| (P.b i).comap _]
  rfl

theorem Occurs.inc_sub (h : Γ.Occurs P x) x' : Γ.inc P (x-x') = Γ.inc P x' :=
  by
  apply le_antisymm <| h.inc_sub_le x'
  simpa   using h.inc_sub_le <| x-x'
theorem Occurs.supplies (h : Γ.Occurs P x) : Γ.Supplies P x := by
  intro D _ _ Δ f e
  simpa  [inc_zero] using (h.ext e).inc_sub 0

theorem supplies_att (Γ : Ctx ..) (P : Raw L X) (x : ∀ i, C i → X i) :
    (Γ.att P x).Supplies P fun i p => x i p.1 := (Γ.occurs_att ..).supplies
theorem Supplies.inc_sub (h : Γ.Supplies P x) x' :
    Γ.inc P (x-x') = Γ.inc P x' := by
  rw [← h.inc_att .., ← h.inc_att ..]
  exact (Γ.occurs_att ..).inc_sub _

theorem supplies_const (Γ : Ctx L C) P (x : ∀ i, X i) :
    Γ.Supplies P fun i _ => x i := by
  refine Occurs.supplies ⟨_,Γ.local_const P.B fun _ => 0,?_⟩
  exact (free_zero Γ).congr <| ((weak P.valid).const _).mono fun _ hi => hi.symm

theorem Supplies.inc_add (h : Γ.Supplies P x) x' :
    Γ.inc P (x+x') = Γ.inc P x' := by
  simpa   using (h.inc_sub <| 0-x').trans <| (Γ.supplies_const P 0).inc_sub x'

theorem Supplies.add (h : Γ.Supplies P x) (h' : Γ.Supplies P x') : Γ.Supplies P <| x+x' := fun D _ _
  Δ f e => ((h.ext e).inc_add _).trans (h'.ext e).inc

theorem Supplies.neg (h : Γ.Supplies P x) : Γ.Supplies P <| -x := by
  intro D _ _ Δ f e
  have eq := (h.ext e).inc_add <| -fun i d => x i <| f i d
  rw [add_neg_cancel,inc_zero] at eq
  exact eq.symm
end Ctx
end

variable {Γ : Ctx L C}
variable {s : ι → Plane}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}
/-- Adversarial choice along a sequence of tails. -/
theorem ray_uniform s (p : ι → ℝ → Prop)
    (h : ∀ t : ι → ℝ, s ≤ t → ∀ᶠ i in u, p i <| t i) : ∀ᶠ i in u, ∀ t, s i ≤ t → p i t := by
  choose t hst ht using (by
    intro i
    by_cases k : ∀ t, s i ≤ t → p i t
    use s i, le_rfl, fun _ => k
    grind : ∀ i, ∃ t, s i ≤ t ∧ (p i t → ∀ t, s i ≤ t → p i t))
  exact (h t hst).mono ht

theorem ray_growth (g : ℝ → ℝ) (h : ∀ t, 0 ≤ t → 2 * g t ≤ g (t+t)) (hz : g 0 ≤ 0)
    {c } (k : ∀ᶠ t in atTop, g t ≤ c) {t } (ht : 0 ≤ t) : g t ≤ 0 := by
  rcases ht.eq_or_lt with rfl|ht
  assumption
  by_contra! hg
  obtain ⟨n,hn,hn'⟩ := ((((tendsto_pow_atTop_atTop_of_one_lt <| by norm_num).atTop_mul_const ht :
    Tendsto (fun n  => 2^n * t) ..).eventually k).and <| (tendsto_atTop_of_geom_le (by simpa ) (show
      1 < 2 by norm_num)
      fun n => by
        simpa  [pow_succ', two_mul, add_mul] using h _ <| by positivity : Tendsto (fun n  => g <|
          2^n * t) ..).eventually <| eventually_gt_atTop c).exists
  exact hn'.not_ge hn

/-- Doubling argument on rays. Uniformize the inequality and bound
for the pointwise representative (allowing ε slack), so as to use
Archimedeanity. -/
theorem ray_bound {F : (ι → ℝ) → Asymptotic u}
    (rep : ∃ f : ι → ℝ → ℝ, ∀ t, F t = Asymptotic.mk u fun i => f i <| t i)
    (mid : ∀ t, 0 ≤ t → F t + F t ≤ F 0 + F (t+t)) (bd : ∃ c, ∀ᶠ t in atTop, F t ≤ c)
    {t} (ht : 0 ≤ t) : F t ≤ F 0 := by
  obtain ⟨f,hf⟩ := rep
  obtain ⟨c,hc⟩ := bd
  obtain ⟨c,rfl⟩ := Asymptotic.mk_surjective _ c
  obtain ⟨s,hs⟩ := eventually_atTop.1 hc
  simp only [hf, ← Asymptotic.mk_add, Asymptotic.mk_le] at mid hs ⊢
  intro ε hε
  filter_upwards [
    ray_uniform 0 (fun i t => f i t + f i t ≤ f i 0 + f i (t+t) + ε)
      fun t ht => mid t ht ε hε,
    ray_uniform s (fun i t => f i t ≤ c i + ε)
      fun t ht => hs t ht ε hε] with i h k
  rw [← sub_nonpos]
  refine ray_growth (fun t => f i t - (f i 0 + ε)) ?_ (by linarith) (c := c i - f i 0) ?_ <| ht i
  intro t ht; linarith [h t ht]
  filter_upwards [eventually_ge_atTop _] with t ht; linarith [k t ht]

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
theorem Ctx.price_mid (Γ₀ Γ₁ Γm : Ctx L C) (e₀ : Γ₀.A = Γm.A) (e₁ : Γ₁.A = Γm.A)
    (h : ∀ᶠ i in u, Body.Slide (1/2) (Γ₀.b i) (Γ₁.b i) <| Γm.b i) :
    Γm.price + Γm.price ≤ Γ₀.price + Γ₁.price := by
  simp  [price,e₀,e₁,← Asymptotic.mk_add]
  apply Asymptotic.mk_mono
  filter_upwards [Γ₀.sep, Γ₁.sep, Γm.sep, h] with i h₀ h₁ hm hi
  linarith [Costs.cost_slide (Γm.A i) hi ⟨by norm_num, by norm_num⟩ h₀ h₁ hm]

theorem slide_mid_shift {K } {X } (b : Body K X) s :
    Body.Slide (1/2) b (b.shift <| s+s) <| b.shift s := by
  simpa [← two_smul ℝ] using (Body.Slide.refl (t := 1/2) b).shift 0 <| s+s

theorem Ctx.price_shift_double (Γ : Ctx L C) s :
    (Γ.shift s).price + (Γ.shift s).price =
      Γ.price + (Γ.shift <| s+s).price := by
  rw [← shift_shift, price_shift <| Γ.shift s, price_shift]
  simp
  abel

/-! ### Saturation high up -/

theorem exists_bound_temp (I : Sector) (S : Finset Plane) :
    ∃ t, ∀ r ∈ I, ∀ a ∈ S, temp r a ≤ t := by
  obtain ⟨t,ht⟩ := isCompact_Icc  (b := I.hi).bddAbove_image
    (continuous_topTemp S).continuousOn
  use t, fun r hr _ ha => (le_topTemp ha r).trans <| ht ⟨r,hr,rfl⟩

theorem Raw.exists_high_var P (I : ι → Sector) :
    ∃ t : ι → ℝ, ∀ ⦃C ⦄ [∀ i, Finite <| C i] [∀ i, Nonempty <| C i]
      ⦃Γ : Ctx L C⦄ ⦃x : ∀ i, C i → X i⦄, (∀ᶠ i in u, (Γ.A i).Typed (I i) <| x i) →
      Γ.At (fun i => up <| t i) x → Γ.Supplies P x := by
  obtain ⟨S,hS⟩ := Eventually.choice (weak P.valid).taps
  choose t ht using fun i => exists_bound_temp ..
  use t, fun _ _ _ Γ x hx ha => Ctx.Occurs.supplies ⟨_, Γ.local_const P.B fun _ => 0, ?_⟩
  apply (Ctx.free_taps_of_at ha hx 
    <| Eventually.of_forall fun i => by simpa using ht i).mono
  filter_upwards [hS] with i hi
  apply (Body.comap_mono hi _).trans
  simp
  exact Body.taps_mono _ (by rfl) fun _ _ e => Prod.ext e rfl

theorem Raw.exists_high P I :
    ∃ t : ι → ℝ, ∀ ⦃C ⦄ [∀ i, Finite <| C i] [∀ i, Nonempty <| C i]
      ⦃Γ : Ctx L C⦄ ⦃x : ∀ i, C i → X i⦄, Γ.Typed I x →
      Γ.At (fun i => up <| t i) x → Γ.Supplies P x := P.exists_high_var _

namespace Ctx
theorem at_shift_up (Γ : Ctx L C) (s : ι → ℝ) :
    ∀ᶠ t : ι → ℝ in atTop,
      (Γ.shift fun i => up <| t i).At (fun i => up <| s i) fun _ => id := by
  obtain ⟨r,hr⟩ := Γ.exists_at
  filter_upwards [eventually_ge_atTop _] with t ht
  exact at_shift.mpr <| hr.cool <| Eventually.of_forall fun i _ => by
    simpa using sub_le_comm.mp ht i

theorem supplies_shift_up (Γ : Ctx ..) (P : Raw L X) (x : ∀ i, C i → X i) :
    ∀ᶠ t : ι → ℝ in atTop, (Γ.shift fun i => up <| t i).Supplies P x := by
  obtain ⟨I,hI⟩ := env_i_exists Γ.A
  obtain ⟨s,hs⟩ := P.exists_high_var I
  filter_upwards [Γ.at_shift_up s] with t ht
  exact hs (Eventually.of_forall fun i => (hI i).post _) <| ht.map x

/-! ### Decoupling

Translate upward the second of two independent contexts. We claim that
the increment on any value, involving both assignments, cannot increase.
-/

/-- Add a tap to bound the asymptote. -/
theorem inc_prod_bdd (Γ Δ : Ctx ..) (P : Raw L X) (z : ∀ i, C i × D i → X i) :
    ∃ c, ∀ᶠ t : ι → ℝ in atTop,
      (Γ.prod <| Δ.shift fun i => up <| t i).inc P z ≤ c := by
  obtain ⟨I,hI⟩ := env_i_exists (Γ.prod Δ).A
  obtain ⟨s,hs⟩ := P.exists_high_var I
  let Γ' := Γ.more fun i => Body.tap _ (up <| s i) id
  use Γ'.price - Γ.price
  filter_upwards [Δ.at_shift_up s] with t ht
  let Δ' := Δ.shift fun i => up <| t i
  apply (sub_le_sub (sub_le_sub (price_mono rfl <| Eventually.of_forall fun _ =>
      add_le_add (Body.comap_mono (add_le_add (Body.comap_mono (Body.le_add ..) _) le_rfl) _)
        le_rfl : ((Γ.prod Δ').att ..).price ≤ ((Γ'.prod Δ').att P z).price) le_rfl) le_rfl).trans
  rw [← zero_add <| Γ'.price - _, ← (hs (Eventually.of_forall fun i => (hI i).post _)
      <| (((at_body <| Eventually.of_forall fun _ => by simp [Γ', add_assoc] : Γ'.At _ fun _ =>
        id).ext <| Γ'.prod_ext_left Δ').pair
        <| ht.ext <| Γ'.prod_ext_right Δ').map z : (Γ'.prod Δ').Supplies P z).inc, inc, price_prod,
          price_prod]
  apply le_of_eq
  abel

theorem inc_prod_mid (Γ : Ctx ..) Δ
    (P : Raw L X) (z : ∀ i, C i × D i → X i) s :
    (Γ.prod <| Δ.shift s).inc P z + (Γ.prod <| Δ.shift s).inc P z ≤
      (Γ.prod Δ).inc P z + (Γ.prod <| Δ.shift <| s+s).inc P z := by
  simp only [inc, price_prod, sub_add_sub_comm]
  apply sub_le_sub _ le_rfl
  apply sub_le_sub
  apply price_mid
  funext; simp
  funext; simp
  exact Eventually.of_forall fun i =>
    (((Body.Slide.refl _).add <| (slide_mid_shift ..).comap _).comap _).add
      <| Body.Slide.refl _
  simp [add_add_add_comm, price_shift_double]

theorem inc_prod_shift_le (Γ : Ctx ..) Δ (P : Raw L X) (z : ∀ i, C i × D i → X i)
    {t : ι → ℝ} (ht : 0 ≤ t) :
    (Γ.prod <| Δ.shift fun i => up <| t i).inc P z ≤ (Γ.prod Δ).inc P z := by
  let G (s : ι → ℝ) := Γ.prod <| Δ.shift fun i => up <| s i
  have hz : G 0 = Γ.prod Δ
  simp [G, ← Pi.zero_def]
  rw [← hz]
  apply ray_bound (F := fun s => (G s).inc ..) _ _ (inc_prod_bdd ..) ht
  let cost {E } [∀ i, Finite <| E i] [∀ i, Nonempty <| E i]
      (Θ : Ctx L E) i := (Θ.b i).cost <| Θ.A i
  use fun i r => cost ((G fun _ => r).att P z) i -
    cost (G fun _ => r) i - cost P.seed i
  intro 
  rfl
  intro s _
  rw [hz]
  simp only [G, Pi.add_apply, up_add]
  exact inc_prod_mid Γ Δ P z _

theorem inc_nonneg (Γ : Ctx ..) (P : Raw L X) (x : ∀ i, C i → X i) : 0 ≤ Γ.inc P x := by
  obtain ⟨t,ht,k⟩ := ((eventually_ge_atTop 0).and <| Γ.supplies_shift_up P x).exists
  have h := Γ.inc_prod_shift_le Γ P (fun i p => x i p.2) ht
  rwa [inc_prod_right .., inc_prod_right .., k.inc] at h

theorem inc_le_inc_add (Γ : Ctx ..) Δ
    (P : Raw L X) (x : ∀ i, C i → X i) (y : ∀ i, D i → X i) :
    Γ.inc P x ≤ (Γ.prod Δ).inc P fun i p => x i p.1 + y i p.2 := by
  obtain ⟨t,ht,k⟩ := ((eventually_ge_atTop 0).and <| Δ.supplies_shift_up P y).exists
  apply le_trans _ <| Γ.inc_prod_shift_le Δ P _ ht
  rw [← inc_prod_left Γ (Δ.shift _) ..]
  have e := (k.ext <| Γ.prod_ext_right _).inc_add fun i p => x i p.1
  rw [add_comm] at e
  exact le_of_eq e.symm

/-! ### Products of raw probes -/

@[simps]
def pi {κ : Type} [Fintype κ] {C : κ → ι → Type} [∀ j i, Finite (C j i)] [∀ j i, Nonempty (C j i)]
    (Γ : ∀ j, Ctx L (C j)) : Ctx L (fun i => ∀ j, C j i) where
  A i := Env.pi (fun j => (Γ j).A i)
  b i := ∑ j, ((Γ j).b i).comap (fun z => z j)
  sep := by
    have h : ∀ᶠ i in u, ∀ j, ((Γ j).b i).Sep := eventually_all.mpr fun j => (Γ j).sep
    exact h.mono fun _ h => Body.sep_pi h
end Ctx

theorem Ctx.price_pi {κ : Type} [Fintype κ] {C : κ → ι → Type}
    [∀ j i, Finite (C j i)] [∀ j i, Nonempty (C j i)]
    (Γ : ∀ j, Ctx L (C j)) : (Ctx.pi Γ).price = ∑ j, (Γ j).price := by
  unfold price
  rw [← Asymptotic.mk_sum]
  have h : ∀ᶠ i in u, ∀ j, ((Γ j).b i).Sep :=
    eventually_all.mpr fun j => (Γ j).sep
  exact Asymptotic.mk_congr (h.mono fun _ h => Costs.cost_pi _ h)

section
variable {b : ∀ i, Body (L.lab i) (X i)}
theorem Raw.seed_price_ofBody (h : Valid L b) : (Raw.ofBody h).seed.price = 0 := by
  apply Asymptotic.mk_congr
  filter_upwards [(weak h).const (Y := fun _ => Unit) 0] with i hi
  rw [(by
    simp
    assumption : (Raw.ofBody h).seed.b i = 0), ← Body.tap_const  (y := ())]
  exact Costs.cost_tap_zero ..

theorem Ctx.inc_ofBody (Γ : Ctx ..) (h : Valid L b) (x : ∀ i, C i → X i) :
    Γ.inc (Raw.ofBody h) x =
      (Γ.more fun i => (b i).comap <| x i).price - Γ.price := by
  rw [inc, (⟨Eventually.of_forall fun _ _ _ _ => ⟨And.left, fun h => .intro h Env.rel_refl⟩,
     Eventually.of_forall fun _ => by
       simp
       rfl⟩ : (Γ.more fun i => (b i).comap _).Iso (Γ.att (Raw.ofBody h) x)
      fun _ => Equiv.prodPUnit _).price, Raw.seed_price_ofBody, sub_zero]

theorem Ctx.supplies_ofBody (h : Valid L b) :
    Γ.Supplies (Raw.ofBody h) x ↔ Γ.Free fun i => (b i).comap <| x i := by
  simp only [Supplies, inc_ofBody, Free, sub_eq_zero, Body.comap_comap, Function.comp_def]
end

theorem Ctx.inc_tap (Γ : Ctx ..) s (x : ∀ i, C i → X i) :
    Γ.inc (Raw.tap s) x =
      (Γ.more fun i => Body.tap (L.lab i) (s i) <| x i).price - Γ.price := by
  simp [Raw.tap, inc_ofBody]

theorem Ctx.supplies_tap : Γ.Supplies (Raw.tap s) x ↔ Γ.At s x := by
  simp [Raw.tap, supplies_ofBody, At]

theorem Raw.seed_price_prod (P : Raw L X) (Q : Raw L Y) :
    (P.prod Q).seed.price = P.seed.price + Q.seed.price := by
  rw [(by
    refine Ctx.ext rfl ?_
    funext 
    simp
    rfl : (P.prod Q).seed = P.seed.prod Q.seed), Ctx.price_prod]

theorem Ctx.inc_prod (Γ : Ctx ..) P (Q : Raw L Y)
    (x : ∀ i, C i → X i) (y : ∀ i, C i → Y i) :
    Γ.inc (P.prod Q) (fun i c => (x i c,y i c)) =
      Γ.inc P x + (Γ.att P x).inc Q fun i p => y i p.1 := by
  unfold inc
  rw [(⟨Eventually.of_forall fun _ _ _ _ => and_assoc,
     Eventually.of_forall fun _ => by
       simp
       exact add_assoc ..⟩ : (Γ.att (P.prod Q) fun i c => (x i c, y i c)).Iso
      _
      fun _ => Equiv.prodAssoc ..).price, Raw.seed_price_prod]
  abel

theorem Ctx.supplies_prod {P } {Q } :
    Γ.Supplies (P.prod Q) (fun i c => (x i c,y i c)) ↔
      Γ.Supplies P x ∧ Γ.Supplies Q y := by
  have both (h : Γ.Supplies (P.prod Q) fun i c => (x i c,y i c))
      {D } [∀ i, Finite <| D i] [∀ i, Nonempty <| D i]
      {Δ : Ctx L D} {f } (e : Γ.Ext Δ f) :
      Δ.inc P _ = 0 ∧ Δ.inc Q _ = 0
  have he := h e
  rw [inc_prod ..] at he
  use ((add_eq_zero_iff_of_nonneg (inc_nonneg _ _ _) <| inc_nonneg _ _ _).mp he).1
  rw [inc_swap _ _ _ _ fun i d => y ..] at he
  exact ((add_eq_zero_iff_of_nonneg (inc_nonneg _ _ _) <| inc_nonneg _ _ _).mp he).1
  use fun h => ⟨fun _ _ _ _ _ e => (both h e).1, fun _ _ _ _ _ e => (both h e).2⟩
  intro h D _ _ Δ f e
  rw [inc_prod ..,
      (h.1.ext e).inc, (h.1.ext e).inc_att _ fun i d => y .., (h.2.ext e).inc, add_zero]

section
variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]

theorem Raw.seed_price_pi (P : ∀ j, Raw L <| X j) :
    (Raw.pi P).seed.price = ∑ j, (P j).seed.price := by
  rw [(by
    refine Ctx.ext rfl ?_
    funext 
    simp
    rfl : (Raw.pi P).seed = Ctx.pi fun j => (P j).seed), Ctx.price_pi]

theorem Ctx.inc_pi {C : κ → ι → Type} [∀ j i, Finite <| C j i] [∀ j i, Nonempty <| C j i]
    Γ (P : ∀ j, Raw L _) (x : ∀ j i, C j i → X j i) :
    (Ctx.pi Γ).inc (Raw.pi P) (fun i z j => x j i <| z j) =
      ∑ j, (Γ j).inc (P j) (x j) := by
  unfold inc
  rw [← (⟨Eventually.of_forall fun _ _ _ _ => forall_and,
     Eventually.of_forall fun _ => by
       simp only [pi_b, att_b, Raw.pi, Body.comap_add, Body.comap_sum,
         Body.comap_comap, Finset.sum_add_distrib]
       rfl⟩ : ((Ctx.pi Γ).att (Raw.pi P) _).Iso
      (Ctx.pi fun j => (Γ j).att ..)
      fun _ => Equiv.arrowProdEquivProdArrow ..).price, price_pi, price_pi, Raw.seed_price_pi,
        Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
end
end OAI.NumberTheory.Beal.ProbeCalculus
