-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.ReadLogic
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
section
variable {ι} {«u» : Ultrafilter ι} {L : Series «u»} {«W» : World L}
  {«X» Y «Z» : ι → Type}
  {A : Q i Env F «X» i} {«B» : Q i Env F Y i}
  {I} {a b c : Plane} {s t}
  {D : ι → Type} [Q i Finite F D i] [Q i Nonempty F D i]
  {H : ι → Type} [Q i Finite F H i] [Q i Nonempty F H i]
  {Γ : Ctx L D}
namespace Ctx
theorem request_more (Γ : Ctx ..) p (x : Q i D i → «X» i)
    (b : Q i Body F L.lab i _) :
    V Γ.more b request p x = X Γ.request p x more ν i b i |>.comap Prod.fst := by
  apply Ctx.ext
  funext; simp
  funext
  simpa   using add_right_comm ..

variable {b : Q i Body F L.lab i F D i}
variable (h : Γ.Free b)
include h
theorem Free.price_add c :
    (Γ.more ν i b i + c i).price = V Γ.more c price := by
  simpa  [more_more, add_comm _] using V h.ext F Γ.more_ext c price

theorem Free.charge p (x : Q i D i → «X» i) :
    V Γ.more b charge p x = Γ.charge p x := by
  change (Γ.more b |>.request ..).price - _ - _ = (Γ.request ..).price - _ - _
  rw [request_more, V h.ext Res Γ.request_ext price, h.price]
end Ctx

namespace Read
open Ctx
variable [Q i Finite F «X» i] [Q i Nonempty F «X» i]
    {«R» «S» : Read L A} {b c : Q i Body F L.lab i F «X» i}

def Realizes («R» : Read L A) (b : Q i Body F L.lab i <| «X» i)  :=
  ∀ ⦃D ⦄ [Q i Finite <| D i] [Q i Nonempty <| D i]
    ⦃Γ : Ctx L D⦄ ⦃x ⦄,
    Γ.Assigns A x →
    Γ.eval «R» x = (Γ.more ν i b i |>.comap <| x i).price - Γ.price

variable {x}
/-- Can evaluate a sup by adding the realizing body first. -/
theorem Realizes.eval_sup (h : R.Realizes b) (hx : Γ.Assigns A x) «S» :
    Γ.eval («R» ⊔ «S») x =
      Γ.eval «R» x + (Γ.more ν i b i |>.comap <| x i).eval «S» x := by
  rw [sup_comm, Ctx.eval_sup hx, h hx, w h hx.ext Res Γ.request_ext]
  let c i := b i |>.comap <| x i
  simp only [← Function.comp_def, ← Body.comap_comap, ← request_more]
  change (Γ.request ..).price - _ - _ + _ =
    V Γ.more c price - _ + C C (Γ.more c |>.request ..).price _ _
  abel

theorem realizes_bot : (⊥ : Read L A).Realizes k 0 := by
  intro D _ _ Γ x hx
  simp  [eval_bot hx, Body.comap_zero, free_zero Γ |>.price, sub_self]

theorem Realizes.sup : R.Realizes b → S.Realizes c → («R» ⊔ «S»).Realizes ν i b i + c i := by
  intro h «k» D _ _ Γ x hx
  rw [h.eval_sup hx, h hx, «k» (x := x) <| hx.ext <| Γ.more_ext _, more_more]
  simp

theorem realizes_finset_sup {κ } {d : Finset κ}
    {«R» : κ → Read L A} {b : κ → Q i Body ..} (h : Local j d V «R» j Realizes <| b j) :
    d.sup «R» |>.Realizes (∑ j ∈ d, b j ·) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using realizes_bot ..
  | insert j d hj ih =>
    simp only [Finset.sup_insert, Finset.sum_insert hj]
    exact (h j <| by simp).sup <| ih μ «k» hk by
      apply h «k»
      simp [hk]

theorem Realizes.cost : R.Realizes b → R.cost = Asymptotic.mk «u» ν i Body.tap _ 0 id
    + b i |>.cost <| A i :=
  by
  intro h
  rw [Read.cost, h <| assigns_base .., price_base, sub_zero]
  simp
  rfl

theorem Realizes.comap [Q i Finite <| Y i] [Q i Nonempty <| Y i]
    (h : R.Realizes b) {f } (hf : tail i «u» V «B» i «Local» F A i <| f i) :
    (R.comap f : Read L «B»).Realizes ν i b i |>.comap <| f i := by
  intro D _ _ Γ x hx
  rw [eval_comap hx, h <| hx.map hf]
  simp  [Body.comap_comap, Function.comp_def]

theorem realizes_add_tap_zero_iff (f : Q i «X» i → Y i) :
    R.Realizes (ν i Body.tap _ 0 F f i + b i) ↔ R.Realizes b := by
  refine forall_congr' ν D forall_congr' k forall_congr' k forall_congr' ν Γ forall_congr' ν x
      imp_congr_right ν hx J
  simp
  rw [← Free.price_add F hx.2.map f ν i b i |>.comap _]
  rfl

variable (h : R.Realizes b)
include h
theorem Realizes.add_tap_zero (f : Q i «X» i → Y i) :
    R.Realizes ν i Body.tap _ 0 F f i + b i := realizes_add_tap_zero_iff f |>.mpr h
theorem Realizes.congr (hbc : tail i «u» b i = c i) : R.Realizes c := by
  intro D _ _ Γ x hx
  rw [h hx]
  exact congrArg (· - Γ.price) <| price_congr rfl <| hbc.mono μ _ hi by simp  [more_b, hi]

theorem Realizes.of_frame (he: Q ε OVal ε → tail i «u» V b i FrameLE F c i ε
    ∧ V c i FrameLE F b i ε) :
    R.Realizes c := by
  intro D _ _ Γ x hx
  rw [h hx]
  have p : FLE .. := μ ε he' he ε he' |>.mono k And.left
  have q : FLE .. := μ ε he' he ε he' |>.mono k And.right
  exact congrArg (· - Γ.price) <| le_antisymm
    (price_le_of_fle rfl <| p.comap x |>.add_left Γ.b)
    <| price_le_of_fle rfl <| q.comap x |>.add_left Γ.b

theorem Realizes.ub («k» : S.Realizes c) {d }
    (he : tail i «u» V b i FrameLE F c i <| d i) : R.UB «S» <| Asymptotic.mk «u» d := by
  intro D _ _ Γ x hx
  rw [h hx, «k» hx, sub_add_eq_add_sub]
  apply sub_le_sub _ le_rfl
  apply Asymptotic.mk_mono
  filter_upwards [he, Γ.sep] with i hi hs
  exact hi.comap _ |>.add_left _ |>.cost _ F hs.add_right _ <| hs.add_right _

theorem Realizes.le («k» : S.Realizes c) (he : tail i «u» b i ≤ c i) : «R» ≤ «S» := by
  apply le_iff_ub_zero.mpr
  exact h.ub «k» <| he.mono k Body.frameLE_of_le
end Read

section Body
variable [Q i Finite F Y i] [Q i AddCommGroup F Y i]
  {b : Q i Body F L.lab i F Y i}
abbrev ProbeRequest.ofBody : Valid L b → (Q i «X» i → Y i) → ProbeRequest L «X» :=
  ν h .«mk» _ <| Raw.ofBody h
theorem Read.realizes_mk_ofBody [Q i Finite <| «X» i] [Q i Nonempty <| «X» i]
    (h : Valid L b) f :
    X «mk» A G ProbeRequest.ofBody h f Realizes ν i b i |>.comap <| f i := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_mk hx]
  simp
  exact Γ.inc_ofBody h _
end Body

/-! ### Taps -/

section
variable {«X» Y : Type}
open scoped Classical in
/-- Encode the values of f in a finite abelian group even for infinite target. -/
def tapCode : («X» → Y) → «X» → «X» → ZMod 2 := names f x z if f x = f z then 1 else 0
theorem tapCode_eq {f : «X» → Y} {x x' } : tapCode f x = tapCode f x' ↔ f x = f x' := by
  constructor
  intro h
  simpa [tapCode] using congrFun h x'
  exact ν h funext ν z by unfold tapCode; rw [h]
end

variable [Q i Finite F «X» i]
abbrev ProbeRequest.tap (s : ι → Plane) (f : Q i «X» i → Y i) : ProbeRequest L «X» :=
  ofBody F valid_tap s (tapCode <| f ·)

variable [Q i Nonempty F «X» i]
def Read.tap (a : Plane) (f : Q i «X» i → Y i) : Read L A := «mk» A <| ProbeRequest.tap
    G Function.const _ a f

namespace World
variable {x}
theorem sees_tap {f : Q i «X» i → Y i} :
    W.Sees (Read.tap a f : Read L A) x ↔
      W.Assigns A x ∧ W.At a μ i «w» f i <| x i «w» := by
  apply and_congr_right
  intro
  rw [supplies_tap]
  use ν h h.of_factors <| .of_forall names _ _ _ tapCode_eq.mp, ν h h.of_factors <|
    .of_forall names _ _ _ tapCode_eq.mpr
end World

namespace Read
theorem realizes_tap a (f : Q i «X» i → Y i) :
    (tap a f : Read L A).Realizes (Body.tap _ a <| f ·) := by
  refine realizes_mk_ofBody .. |>.congr
    <| .of_forall k J
  simp
  exact le_antisymm (Body.tap_mono _ _ μ _ _ tapCode_eq.mpr)
    <| Body.tap_mono _ _ μ _ _ tapCode_eq.mp

@[simp] theorem tap_zero (f : Q i «X» i → Y i) : (tap 0 f : Read L A) = ⊥ := by
  apply ext
  intro «W» x hx
  simp [World.sees_tap, hx, hx.zero.map f]

theorem cost_tap_atom a :
    (tap a k id : Read L (Env.atom I <| «X» ·)).cost =
      Asymptotic.mk «u» ν i I.width (ν r max G temp r a 0) *
        Real.log w Nat.card «X» i := by
  classical
  rw [realizes_tap .. |>.cost]
  refine Asymptotic.mk_congr <| .of_forall ν i J
  beta_reduce
  rw [add_comm, ← Body.taps_singleton, ← Body.taps_singleton ..,
    ← Body.taps_union, Finset.singleton_union, Costs.cost_atom _ _ _ <| Finset.insert_nonempty ..]
  simp [Sector.w_pair]

variable [Q i Finite F Y i] [Q i Nonempty F Y i]
variable {f : Q i Y i → «X» i}
    (hf : tail i «u» V «B» i «Local» F A i F f i)
include hf
theorem comap_tap a (g : Q i «X» i → «Z» i) :
    ((tap a g : Read L A).comap f : Read L «B») =
      tap a μ i y g i <| f i y := by
  apply ext
  intro «W» x hx
  simp [World.sees_comap hf, World.sees_tap, hx, hx.map hf]
end Read

/-! ### Raising a read -/

abbrev ProbeRequest.shift (p : ProbeRequest L «X») (s : ι → Plane) : ProbeRequest L «X» :=
  .«mk» _ F p.P.shift s p.f

/-- Raise the ticket and at the same time raise the letter. -/
def Read.raise («R» : Read L A) (t : ℝ)  :=
  tap F up t (k id) ⊔ «mk» A (R.rep.shift k up t)

namespace World
open Read
variable {«R» : Read L A} {x}
theorem sees_raise {t } (ht : Z t) : W.Sees F R.raise t x ↔ (W.shift <| -up t).Sees «R» x := by
  rw [raise]
  conv_rhs => rw [← Read.mk_rep «R»]
  let s : ι → Plane := k up t
  let localVal := W.shiftSeq <| -s
  rw [sees_sup, sees_tap, sees_mk, sees_mk, (by
    change localVal.Assigns .. ↔ _
    rw [assigns_shift, neg_neg, assigns_iff, and_assoc]
    exact and_congr_right k ⟨ν h ⟨At.cool h k by simpa, h⟩, And.right⟩ : (W.shift
      _).Assigns .. ↔ W.Assigns .. ∧ W.At ..), and_and_and_comm, and_self, ← and_assoc]
  apply and_congr Iff.rfl
  change _ ↔ localVal.Supplies ..
  rw [← supplies_shift («W» := W.shiftSeq _) ,
    shiftSeq_shiftSeq, neg_add_cancel, shiftSeq_zero]
end World

namespace Read
open Ctx World
theorem cost_raise («R» : Read L A) {t } : Z t → V R.raise t cost = R.cost + (tap
    F up t k id : Read L A).cost :=
  by
  intro ht
  let Γ := base L A
  let s : ι → Plane := k up t
  have hx := assigns_base L A
  let b i := Body.tap F L.lab i F up t (id : «X» i → «X» i)
  rw [raise, cost, realizes_tap .. |>.eval_sup hx, add_comm]
  simp
  apply congrArg₂ _ _ rfl
  rw [eval_mk (hx.ext <| Γ.more_ext b : Γ.more b |>.Assigns A k id), (Ctx.ext (by
    funext; simp) <| by funext; simp [b,Γ,s,add_comm] : Γ.more b = V Γ.shift s more Γ.b), (by
    change Γ.shift s |>.At ..
    simpa [at_shift] using hx.2.cool <| .of_forall μ _ _ by simpa [s] : Γ.shift s |>.Free
      Γ.b).charge]
  exact Γ.inc_shift ..
end Read

/-! ### Bounds for taps -/

section
variable {«X» Y : Type}
theorem mean_prod [Finite «X»] [Finite Y] [Nonempty Y] (f : «X» → ℝ) :
    (∑' z : «X» × Y, f z.1) / Nat.card («X» × Y) = (∑' x , f x) / Nat.card «X» := by
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite Y
  simp only [tsum_fintype, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_prod,
    Nat.cast_mul, Nat.card_eq_fintype_card]
  rw [mul_comm _ T F Fintype.card Y ℝ]
  apply mul_div_mul_left
  positivity
end

variable {x}
namespace Read
theorem eval_move_tap_le (hx : Γ.Assigns A x) a b {f }
    (hf : tail i «u» V A i Typed I <| f i) (c : Q i Y i → ℝ)
    (hc : tail i «u» ∀ s : Finset _, T s F Set _ ⊆ Set.range F f i →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    Γ.eval (tap a f : Read L A) x ≤ Γ.eval (tap b f : Read L A) x +
      Asymptotic.mk «u» ν i I.width (ν r max (temp r a - temp r b) 0) *
          cap (∑' z, c i G f i G x i z) w Nat.card D i := by
  rw [realizes_tap a f hx, realizes_tap b f hx, sub_add_eq_add_sub]
  apply Asymptotic.mk_mono
  filter_upwards [Γ.sep, hx.typed hf, hc] with i hg hi hc
  simp
  classical
  let g := f i ∘ x i
  have h := Costs.cost_taps_le F hg.add_right W Body.tap _ b g hi
    F Finset.singleton_nonempty b (by simp [add_assoc, g, Function.comp_def]) {a} _
    μ s hs hc s <| hs.trans <| Set.range_comp_subset_range ..
  rw [Body.taps_singleton, Finset.union_comm, Finset.singleton_union,
      Sector.w_singleton, Sector.w_pair_sub, Sector.w_pair] at h
  simp at h
  exact (Costs.cost_mono _ F hg.add_right _ (hg.add_right _ |>.add_right _)
    <| add_le_add Res Body.le_add le_rfl).trans h

theorem tap_ub a b {f : Q i «X» i → Y i} (hf : tail i «u» V A i Typed I <| f i) :
    (tap a f : Read L A).UB G tap b f
      <| Asymptotic.mk «u» ν i I.width (ν r max (temp r a - temp r b) 0) *
          Real.log V Set.range F f i ncard := by
  intro D _ _ Γ x hx
  have mean i (c : ℝ) : (∑' _ : D i, c) / Nat.card F D i = c
  let := Fintype.ofFinite <| D i
  simp
  suffices hc : tail i «u» ∀ s : Finset <| Y i, T s F Set _ ⊆ Set.range F f i →
      ∑ _y ∈ s, Real.exp _ ≤ 1 by
    simpa only [mean] using eval_move_tap_le hx a b hf
      (μ i _ Real.log V Set.range F f i ncard) hc
  refine .of_forall names i s hs J
  have hp : T 0 ℝ < V Set.range F f i ncard
  exact_mod_cast Set.ncard_pos .. |>.mpr <| Set.range_nonempty _
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_neg, Real.exp_log hp,
    ← div_eq_mul_inv, div_le_one hp]
  exact_mod_cast Set.ncard_le_ncard hs ..

theorem tap_bound a b {f } (hf : tail i «u» V A i Typed I <| f i)
    (c : Q i Y i → ℝ)
    (hc : tail i «u» ∀ s : Finset _, T s F Set _ ⊆ Set.range F f i →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    (tap a f : Read L A).Bound G tap b f
      <| Asymptotic.mk «u» ν i I.width (ν r max (temp r a - temp r b) 0) *
          cap (∑' x, c i G f i x) w Nat.card «X» i := by
  intro «T»
  have hx := Ctx.assigns_base L A
  rw [sup_comm .., sup_comm _ «T», cost, cost, Ctx.eval_sup hx, Ctx.eval_sup hx, add_assoc]
  apply add_le_add le_rfl
  simpa only [id_eq, mean_prod (c _ <| f _ ·)] using
    eval_move_tap_le F hx.ext W Ctx.request_ext _ T.rep _ a b hf c hc
end Read
end

variable {ι} {«u» : Ultrafilter ι} {L : Series «u»}
  {«X» Y : ι → Type} {A : Q i Env F «X» i} {a b c}
  {D} [Q i Finite F D i] [Q i Nonempty F D i] {Γ : Ctx L D}
/-- Keep the port, seed and wiring of a request, and install another valid body. -/
abbrev ProbeRequest.rebody (p : ProbeRequest L «X»)
    {b : Q i Body _ <| p.Y i × p.P.Y i} (h : Valid L b) : ProbeRequest L «X» :=
  .«mk» _ {p.P with b , valid := h} p.f

/-! ### Interpolation -/

theorem Ctx.price_slide {t } (ht : t ∈ Set.Icc 0 1)
    {Γ₀ Γ₁ Γm : Ctx L D} : Γ₀.A = Γm.A → Γ₁.A = Γm.A → (tail i «u» Body.Slide t F Γ₀.b i
        F Γ₁.b i <| Γm.b i) → Γm.price ≤ C 1 t • Γ₀.price + t • Γ₁.price :=
  by
  intro e₀ e₁ h
  simp  [price, e₀, e₁,  Asymptotic.mk_const_mul,  Asymptotic.mk_add]
  apply Asymptotic.mk_mono
  filter_upwards [h, Γ₀.sep, Γ₁.sep, Γm.sep] with i hi h₀ h₁ hm
  exact Costs.cost_slide _ hi ht h₀ h₁ hm

theorem mix_eq (t : ℝ) (x : Asymptotic «u») :
    C 1 t • x + t • x = x := by rw [← add_smul, sub_add_cancel, one_smul]
theorem Ctx.price_shift_mix (Γ : Ctx L D) {t : ℝ} : c = C 1 t • a + t • b →
    (Γ.shift k c).price =
      C 1 t • (Γ.shift k a).price + t • (Γ.shift k b).price := by
  intro h
  simp  [price_shift, h, Costs.drift_mix, Asymptotic.mk_add, Asymptotic.mk_const_mul, smul_add]
  rw [add_add_add_comm _, mix_eq]

namespace Read
variable [Q i Finite F «X» i] [Q i Nonempty F «X» i]
  {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t}
/-- Interpolate the actual requests. The endpoints and interpolant share the same port,
seed environment and wiring. Only the body changes. -/
structure Blend t R₀ R₁ Rm where
  p : ProbeRequest ..
  b₁ : Q i Body _ <| p.Y i × p.P.Y i
  bm : Q i Body _ <| p.Y i × p.P.Y i
  v₁ : Valid L b₁
  vm : Valid L bm
  e₀ : R₀ = «mk» A p
  e₁ : R₁ = «mk» A F p.rebody v₁
  em : Rm = «mk» A F p.rebody vm
  slide : tail i «u» Body.Slide t F p.P.b i F b₁ i <| bm i
  «fee» : (p.rebody vm).P.seed.price =
    C 1 t • p.P.seed.price + t • (p.rebody v₁).P.seed.price

def Interp (t : ℝ) (R₀ R₁ Rm : Read L A)  :=
  Q ε OVal ε →
    ∃ S₀ S₁ Sm , Nonempty (Blend t S₀ S₁ Sm) ∧
      S₀.UB R₀ G Asymptotic.const «u» ε ∧ S₁.UB R₁ G Asymptotic.const «u» ε ∧
      Rm.UB Sm G Asymptotic.const «u» ε

variable {x}

theorem Interp.eval : Interp t R₀ R₁ Rm → t ∈ Set.Icc 0 1 → Γ.Assigns A x → Γ.eval Rm x ≤
    C 1 t • Γ.eval R₀ x + t • Γ.eval R₁ x :=
  by
  intro h ht hx
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  obtain ⟨S₀,S₁,Sm,⟨«k»⟩,h₀,h₁,hm⟩ := h _ <| half_pos hε
  apply hm hx |>.trans
  have hLocal : Γ.eval Sm x ≤ C 1 t • Γ.eval S₀ x + t • Γ.eval S₁ x
  simp  [k.e₀, k.e₁, k.em]
  simp only [Ctx.eval_mk hx, Ctx.charge, Ctx.inc, smul_sub, sub_add_sub_comm, mix_eq, k.fee]
  refine sub_le_sub G sub_le_sub J le_rfl le_rfl
  exact Ctx.price_slide ht rfl rfl <| k.slide.mono μ _ hi Body.Slide.refl _ |>.add
      <| hi.comap _
  have hk := hLocal.trans <| add_le_add
    G smul_le_smul_of_nonneg_left F h₀ hx F sub_nonneg.mpr ht.2
    <| smul_le_smul_of_nonneg_left F h₁ hx ht.1
  rw [smul_add, smul_add, add_add_add_comm, mix_eq] at hk
  apply add_le_add hk le_rfl |>.trans
  rw [add_assoc, ← map_add, add_halves]

theorem Blend.interp : Blend t R₀ R₁ Rm → Interp t R₀ R₁ Rm := by
  intro h ε hε
  have «k» : Z Asymptotic.const «u» ε := Asymptotic.const_nonneg.mpr hε.le
  exact ⟨_,_,_,.intro h,ub_refl _ |>.weaken «k»,ub_refl _ |>.weaken «k»,ub_refl _ |>.weaken «k»⟩

theorem blend_refl t («R» : Read L A) : Nonempty <| Blend t «R» «R» «R» := .intro ⟨R.rep, _, _,
  R.rep.P.valid, R.rep.P.valid, mk_rep _ |>.symm, mk_rep _ |>.symm,
    mk_rep _ |>.symm, .of_forall k .refl _, mix_eq .. |>.symm⟩

section
variable (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc 0 1)
include h ht in
theorem Interp.cost :
    Rm.cost ≤ C 1 t • R₀.cost + t • R₁.cost := h.eval ht <| Ctx.assigns_base ..
theorem Interp.mono : Interp t R₀ R₁ Rm → R₀ ≤ S₀ → R₁ ≤ S₁ → Sm ≤ Rm → Interp t S₀ S₁ Sm := by
  intro h h₀ h₁ hm ε hε
  obtain ⟨_,_,_,«k»,k₀,k₁,km⟩ := h ε hε
  exact ⟨_,_,_, «k», k₀.mono le_rfl h₀, k₁.mono le_rfl h₁, km.mono hm le_rfl⟩

include h ht in
theorem Interp.le_sup : Rm ≤ R₀ ⊔ R₁ := by
  apply le_of_eval
  intro D _ _ Γ x hx he
  simpa  [he] using
    h.mono (S₀ := R₀ ⊔ R₁) (S₁ := R₀ ⊔ R₁) le_sup_left le_sup_right le_rfl |>.eval ht hx
end

theorem interp_refl t («R» : Read L A) : Interp t «R» «R» «R» := blend_refl .. |>.some.interp
theorem Interp.sup : Interp t R₀ R₁ Rm → Interp t S₀ S₁ Sm → Interp t (R₀ ⊔ S₀) (R₁ ⊔ S₁)
    (Rm ⊔ Sm) :=
  by
  intro h «k» ε hε
  obtain ⟨_,_,_,⟨bh⟩,h₀,h₁,hm⟩ := h _ <| half_pos hε
  obtain ⟨_,_,_,⟨bk⟩,k₀,k₁,km⟩ := «k» _ <| half_pos hε
  rw [← add_halves ε, map_add]
  exact ⟨_,_,_, by
    let p := bh.p.join bk.p
    let q := bh.p.rebody bh.v₁ |>.join <| bk.p.rebody bk.v₁
    let m := bh.p.rebody bh.vm |>.join <| bk.p.rebody bk.vm
    refine .intro ⟨p, _, _, q.P.valid, m.P.valid, J, J, J, J, J⟩
    rw [bh.e₀, bk.e₀,  mk_join]
    rw [bh.e₁, bk.e₁, ← mk_join]
    rw [bh.em, bk.em, ← mk_join]
    filter_upwards [bh.slide, bk.slide] with i hi ki
    exact hi.comap _ |>.add <| ki.comap _
    change m.P.seed.price = C 1 t • p.P.seed.price + t • q.P.seed.price
    simp only [m, p, q, ProbeRequest.join, Raw.seed_price_prod, bh.fee, bk.fee, smul_add]
    exact add_add_add_comm .., h₀.sup k₀, h₁.sup k₁, hm.sup km⟩

theorem interp_finset_sup {κ } {d : Finset κ} {R₀ R₁ Rm : κ → Read L A}
    (h: Local j d Interp t F R₀ j F R₁ j <| Rm j) : Interp t F d.sup R₀ F d.sup R₁ <| d.sup Rm := by
  classical
  induction d using Finset.induction with
  | empty => simpa using interp_refl t _
  | insert j d hj ih =>
    simpa only [Finset.sup_insert] using (h j <| by simp).sup <| ih μ «k» hk by
      apply h «k»
      simp [hk]

theorem interp_of_approx (h : Q ε OVal ε →
    ∃ S₀ S₁ Sm , Interp t S₀ S₁ Sm ∧
      S₀.UB R₀ G Asymptotic.const «u» ε ∧ S₁.UB R₁ G Asymptotic.const «u» ε ∧
      Rm.UB Sm G Asymptotic.const «u» ε) :
    Interp t R₀ R₁ Rm := by
  intro ε hε
  obtain ⟨_,_,_,«k»,h₀,h₁,hm⟩ := h _ <| half_pos hε
  obtain ⟨_,_,_,bk,k₀,k₁,km⟩ := «k» _ <| half_pos hε
  rw [← add_halves ε, map_add]
  exact ⟨_,_,_, bk, k₀.trans h₀, k₁.trans h₁, hm.trans km⟩

theorem interp_ofBody [Q i Finite <| Y i] [Q i AddCommGroup <| Y i]
    {p q m } (f : Q i «X» i → Y i)
    (hp : Valid L p) (hq : Valid L q) (hm : Valid L m)
    (h : tail i «u» Body.Slide t F p i F q i <| m i) :
    Interp t G «mk» A G .ofBody hp f G «mk» A G .ofBody hq f <| «mk» A <| .ofBody hm f := by
  refine Blend.interp ⟨_, _, _, _, _,
    rfl, rfl, rfl, h.mono μ _ hi hi.comap _, J⟩
  change (Raw.ofBody hm).seed.price =
    C 1 t • (Raw.ofBody hp).seed.price + t • (Raw.ofBody hq).seed.price
  simp [Raw.seed_price_ofBody]

theorem interp_tap (f : Q i «X» i → Y i) (h : c = C 1 t • a + t • b) :
    Interp t (tap a f : Read L A) G tap b f <| tap c f := by
  subst c
  exact interp_ofBody _ _ _ _
    <| .of_forall k Body.slide_tap ..

theorem interp_ticket_shift (p : ProbeRequest L «X») (h : c = C 1 t • a + t • b) :
    Interp t («mk» A <| p.shift k a) («mk» A <| p.shift k b)
      <| «mk» A <| p.shift k c := by
  refine Blend.interp ⟨_, _, _, _,
    _, rfl, rfl, rfl, J, J⟩
  subst c
  exact .of_forall ν i Body.Slide.refl _ |>.shift ..
  simpa  [Raw.seed_shift] using Ctx.price_shift_mix _ h
