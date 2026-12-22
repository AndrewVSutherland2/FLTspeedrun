module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.ProbeCalculus.ReadLogic

import OAI.NumberTheory.Beal.Cone.Costs
import OAI.NumberTheory.Beal.Cone.Entropy
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus

open OAI.NumberTheory.Beal.Cone Filter

section

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

namespace Ctx

theorem request_more (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i)
    (b : ∀ i, Body (L.lab i) (D i)) :
    (Γ.more b).request p x = (Γ.request p x).more (fun i => (b i).comap Prod.fst) := by
  refine Ctx.ext (by funext; simp [request]) ?_
  funext i
  simpa only [request, att_b, more_b, Body.comap_add] using add_right_comm ..

variable {b : ∀ i, Body (L.lab i) (D i)}

theorem Free.price_add (h : Γ.Free b) (c : ∀ i, Body (L.lab i) (D i)) :
    (Γ.more (fun i => b i + c i)).price = (Γ.more c).price := by
  simpa only [Body.comap_id, more_more, add_comm (c _)] using (h.ext (Γ.more_ext c)).price

theorem Free.charge (h : Γ.Free b) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    (Γ.more b).charge p x = Γ.charge p x := by
  change ((Γ.more b).request p x).price - _ - _ = (Γ.request p x).price - _ - _
  rw [request_more, (h.ext (Γ.request_ext p x)).price, h.price]

end Ctx

namespace Read
open Ctx

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {R S : Read L A} {b c : ∀ i, Body (L.lab i) (X i)}

def Realizes (R : Read L A) (b : ∀ i, Body (L.lab i) (X i)) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Γ : Ctx L D⦄ ⦃x : ∀ i, D i → X i⦄,
    Γ.Assigns A x →
    Γ.eval R x = (Γ.more (fun i => (b i).comap (x i))).price - Γ.price

variable {x : ∀ i, D i → X i}

/-- Can evaluate a sup by adding the realizing body first. -/
theorem Realizes.eval_sup (h : R.Realizes b) (hx : Γ.Assigns A x) (S : Read L A) :
    Γ.eval (R ⊔ S) x =
      Γ.eval R x + (Γ.more (fun i => (b i).comap (x i))).eval S x := by
  rw [sup_comm, Ctx.eval_sup hx, h hx, h (hx.ext (Γ.request_ext S.rep x))]
  let c i := (b i).comap (x i)
  simp only [← Function.comp_def, ← Body.comap_comap, ← request_more]
  change ((Γ.request S.rep x).price - _ - _) + _ =
    (Γ.more c).price - _ + (((Γ.more c).request S.rep x).price - _ - _)
  rw [sub_add_eq_add_sub, sub_add_sub_cancel', ← add_sub_assoc, sub_add_sub_cancel']

theorem realizes_bot : (⊥ : Read L A).Realizes (fun _ => 0) := by
  intro D _ _ Γ x hx
  simp only [eval_bot hx, Body.comap_zero, (free_zero Γ).price, sub_self]

theorem Realizes.sup (h : R.Realizes b) (k : S.Realizes c) :
    (R ⊔ S).Realizes (fun i => b i + c i) := by
  intro D _ _ Γ x hx
  rw [h.eval_sup hx, h hx, k (x := x) (hx.ext (Γ.more_ext _)), more_more]
  simp [Body.comap_add]

theorem realizes_finset_sup {κ : Type*} {d : Finset κ}
    {R : κ → Read L A} {b : κ → ∀ i, Body (L.lab i) (X i)} (h : ∀ j ∈ d, (R j).Realizes (b j)) :
    (d.sup R).Realizes (fun i => ∑ j ∈ d, b j i) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using (realizes_bot (L := L) (A := A))
  | @insert j d hj ih =>
    simp only [Finset.sup_insert, Finset.sum_insert hj]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

theorem Realizes.cost (h : R.Realizes b) :
    R.cost = Asymptotic.mk u (fun i => (Body.tap (L.lab i) 0 id + b i).cost (A i)) := by
  rw [Read.cost, h (assigns_base ..), price_base, sub_zero]
  simp only [Body.comap_id]
  rfl

theorem Realizes.comap [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (h : R.Realizes b) {f : ∀ i, Y i → X i} (hf : ∀ᶠ i in u, (B i).Local (A i) (f i)) :
    (R.comap f : Read L B).Realizes (fun i => (b i).comap (f i)) := by
  intro D _ _ Γ x hx
  rw [eval_comap hx, h (hx.map hf)]
  simp only [Body.comap_comap, Function.comp_def]

theorem realizes_add_tap_zero_iff (f : ∀ i, X i → Y i) :
    R.Realizes (fun i => Body.tap (L.lab i) 0 (f i) + b i) ↔ R.Realizes b := by
  unfold Realizes
  refine forall_congr' fun D => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Γ => forall_congr' fun x => imp_congr_right fun hx => ?_
  simp only [Body.comap_add, Body.comap_tap]
  rw [← Free.price_add (hx.2.map f) (fun i => (b i).comap (x i))]
  rfl

theorem Realizes.add_tap_zero (h : R.Realizes b) (f : ∀ i, X i → Y i) :
    R.Realizes (fun i => Body.tap (L.lab i) 0 (f i) + b i) := (realizes_add_tap_zero_iff f).mpr h

theorem Realizes.congr (h : R.Realizes b) (hbc : ∀ᶠ i in u, b i = c i) : R.Realizes c := by
  intro D _ _ Γ x hx
  rw [h hx]
  exact congrArg (· - Γ.price) (price_congr rfl (hbc.mono fun _ hi => by simp only [more_b, hi]))

theorem Realizes.of_frame (h : R.Realizes b) (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u,
      (b i).FrameLE (c i) ε ∧ (c i).FrameLE (b i) ε) :
    R.Realizes c := by
  intro D _ _ Γ x hx
  rw [h hx]
  have p : FLE L b c := fun ε he' => (he ε he').mono fun _ => And.left
  have q : FLE L c b := fun ε he' => (he ε he').mono fun _ => And.right
  exact congrArg (· - Γ.price) (le_antisymm
    (price_le_of_fle rfl ((p.comap x).add_left Γ.b))
    (price_le_of_fle rfl ((q.comap x).add_left Γ.b)))

theorem Realizes.ub (h : R.Realizes b) (k : S.Realizes c) {d : ι → ℝ}
    (he : ∀ᶠ i in u, (b i).FrameLE (c i) (d i)) : R.UB S (Asymptotic.mk u d) := by
  intro D _ _ Γ x hx
  rw [h hx, k hx, sub_add_eq_add_sub]
  refine sub_le_sub ?_ le_rfl
  unfold price
  rw [← Asymptotic.mk_add]
  apply Asymptotic.mk_mono
  filter_upwards [he, Γ.sep] with i hi hs
  exact (((hi.comap (x i)).add_left (Γ.b i)).cost (Γ.A i) (hs.add_right _) (hs.add_right _))

theorem Realizes.le (h : R.Realizes b) (k : S.Realizes c) (he : ∀ᶠ i in u, b i ≤ c i) : R ≤ S := by
  apply le_iff_ub_zero.mpr
  rw [← map_zero (Asymptotic.mk u)]
  exact h.ub k (he.mono fun _ hi => Body.frameLE_of_le hi)

end Read

section Body

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {b : ∀ i, Body (L.lab i) (Y i)}

abbrev ProbeRequest.ofBody (h : Valid L b) (f : ∀ i, X i → Y i) : ProbeRequest L X :=
  ⟨_, Raw.ofBody h, f⟩

theorem Read.realizes_mk_ofBody [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (h : Valid L b) (f : ∀ i, X i → Y i) :
    (mk A (ProbeRequest.ofBody h f)).Realizes (fun i => (b i).comap (f i)) := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_mk hx]
  simp only [Body.comap_comap]
  exact Γ.inc_ofBody h _

end Body

/-! ### Taps -/

section

variable {X Y : Type}

open scoped Classical in
/-- Encode the values of f in a finite abelian group even for infinite target. -/
def tapCode (f : X → Y) (x : X) : X → ZMod 2 := fun z => if f x = f z then 1 else 0

theorem tapCode_eq {f : X → Y} {x x' : X} : tapCode f x = tapCode f x' ↔ f x = f x' := by
  exact ⟨fun h => by simpa [tapCode] using congrFun h x',
    fun h => funext fun z => by unfold tapCode; rw [h]⟩

end

variable [∀ i, Finite (X i)]

abbrev ProbeRequest.tap (s : ι → Plane) (f : ∀ i, X i → Y i) : ProbeRequest L X :=
  ofBody (valid_tap s) (fun i => tapCode (f i))

variable [∀ i, Nonempty (X i)]

def Read.tap (a : Plane) (f : ∀ i, X i → Y i) : Read L A := mk A (ProbeRequest.tap (fun _ => a) f)

namespace World

variable {x : W.Val X}

theorem sees_tap {f : ∀ i, X i → Y i} :
    W.Sees (Read.tap a f : Read L A) x ↔
      W.Assigns A x ∧ W.At a (fun i w => f i (x i w)) := by
  rw [Read.tap, sees_mk]
  refine and_congr_right fun _ => ?_
  change W.Supplies (Raw.tap (fun _ => a)) (fun i w => tapCode (f i) (x i w)) ↔ _
  rw [supplies_tap]
  exact ⟨fun h => h.of_factors (.of_forall fun _ _ _ => tapCode_eq.mp),
    fun h => h.of_factors (.of_forall fun _ _ _ => tapCode_eq.mpr)⟩

end World

namespace Read

theorem realizes_tap (a : Plane) (f : ∀ i, X i → Y i) :
    (tap a f : Read L A).Realizes (fun i => Body.tap (L.lab i) a (f i)) := by
  refine (realizes_mk_ofBody (valid_tap (fun _ => a)) (fun i => tapCode (f i))).congr
    (.of_forall fun _ => ?_)
  rw [Body.comap_tap, Function.id_comp]
  exact le_antisymm (Body.tap_mono _ _ fun _ _ => tapCode_eq.mpr)
    (Body.tap_mono _ _ fun _ _ => tapCode_eq.mp)

@[simp] theorem tap_zero (f : ∀ i, X i → Y i) : (tap 0 f : Read L A) = ⊥ := by
  refine ext fun W x hx => ?_
  simp [World.sees_tap, hx, hx.zero.map f]

theorem cost_tap_atom (a : Plane) :
    (tap a (fun _ => id) : Read L (fun i => Env.atom I (X i))).cost =
      Asymptotic.mk u (fun i => I.width (fun r => max (temp r a) 0) *
        Real.log (Nat.card (X i))) := by
  classical
  rw [(realizes_tap ..).cost]
  refine Asymptotic.mk_congr (.of_forall fun i => ?_)
  beta_reduce
  rw [add_comm, ← Body.taps_singleton, ← Body.taps_singleton _ 0,
    ← Body.taps_union, Finset.singleton_union, Costs.cost_atom _ _ _ (Finset.insert_nonempty ..)]
  simp [Sector.w_pair]

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf

theorem comap_tap (a : Plane) (g : ∀ i, X i → Z i) :
    ((tap a g : Read L A).comap f : Read L B) =
      tap a (fun i y => g i (f i y)) := by
  refine ext fun W x hx => ?_
  simp [World.sees_comap hf, World.sees_tap, hx, hx.map hf]

end Read

/-! ### Raising a read -/

abbrev ProbeRequest.shift (p : ProbeRequest L X) (s : ι → Plane) : ProbeRequest L X :=
  ⟨_, p.P.shift s, p.f⟩

/-- Raise the ticket and at the same time raise the letter. -/
def Read.raise (R : Read L A) (t : ℝ) : Read L A :=
  tap (up t) (fun _ => id) ⊔ mk A (R.rep.shift (fun _ => up t))

namespace World
open Read

variable {R : Read L A} {x : W.Val X}

theorem sees_raise {t : ℝ} (ht : 0 ≤ t) : W.Sees (R.raise t) x ↔ (W.shift (-up t)).Sees R x := by
  rw [raise]
  conv_rhs => rw [← Read.mk_rep R]
  let s : ι → Plane := fun _ => up t
  have e : (W.shift (-up t)).Assigns A x ↔ W.Assigns A x ∧ W.At (up t) x := by
    change (W.shiftSeq (-s)).Assigns A x ↔ _
    rw [assigns_shift, neg_neg, assigns_iff, and_assoc]
    exact and_congr_right (fun _ => ⟨fun h => ⟨At.cool h (fun _ => by simpa), h⟩, And.right⟩)
  rw [sees_sup, sees_tap, sees_mk, sees_mk, e, ← and_and_left, ← and_assoc]
  refine and_congr Iff.rfl ?_
  change _ ↔ (W.shiftSeq (-s)).Supplies _ _
  rw [← supplies_shift (W := W.shiftSeq _) (s := s),
    shiftSeq_shiftSeq, neg_add_cancel, shiftSeq_zero]

end World

namespace Read
open Ctx World

theorem cost_raise (R : Read L A) {t : ℝ} (ht : 0 ≤ t) :
    (R.raise t).cost = R.cost + (tap (up t) (fun _ => id) : Read L A).cost := by
  let Γ := base L A
  let s : ι → Plane := fun _ => up t
  have hx := assigns_base L A
  let b i := Body.tap (L.lab i) (up t) (id : X i → X i)
  have he : Γ.more b = (Γ.shift s).more Γ.b :=
    Ctx.ext (by funext; simp) (by funext; simp [b,Γ,s,add_comm])
  have hf : (Γ.shift s).Free Γ.b := by
    change (Γ.shift s).At 0 (fun _ => id)
    simpa [at_shift] using hx.2.cool (.of_forall fun _ _ => by simpa [s])
  have hy : (Γ.more b).Assigns A (fun _ => id) := hx.ext (Γ.more_ext b)
  rw [raise, cost, (realizes_tap ..).eval_sup hx, add_comm]
  simp only [Body.comap_id]
  refine congrArg₂ _ ?_ rfl
  rw [eval_mk hy, he, hf.charge]
  exact Γ.inc_shift R.rep.P R.rep.f s

end Read

/-! ### Bounds for taps -/

section

variable {X Y : Type}

private theorem mean_prod [Finite X] [Finite Y] [Nonempty Y] (f : X → ℝ) :
    (∑' z : X × Y, f z.1) / Nat.card (X × Y) = (∑' x : X, f x) / Nat.card X := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [tsum_fintype, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_prod,
    Nat.cast_mul, Nat.card_eq_fintype_card]
  rw [mul_comm _ (Fintype.card Y : ℝ)]
  exact mul_div_mul_left _ _ (by positivity)

end

variable {x : ∀ i, D i → X i}

namespace Read

theorem eval_move_tap_le (hx : Γ.Assigns A x) (a b : Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    Γ.eval (tap a f : Read L A) x ≤ Γ.eval (tap b f : Read L A) x +
      Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) *
          ((∑' z, c i (f i (x i z))) / Nat.card (D i))) := by
  rw [realizes_tap a f hx, realizes_tap b f hx, sub_add_eq_add_sub]
  refine sub_le_sub ?_ le_rfl
  rw [Ctx.price, Ctx.price, ← Asymptotic.mk_add]
  apply Asymptotic.mk_mono
  filter_upwards [Γ.sep, hx.typed hf, hc] with i hg hi hc
  simp only [Ctx.more_b, Ctx.more_A, Body.comap_tap, Function.comp_def]
  classical
  let g := f i ∘ x i
  have h := Costs.cost_taps_le (hg.add_right (Body.tap (L.lab i) b g)) hi
    (Finset.singleton_nonempty b) (by simp [add_assoc, g, Function.comp_def]) {a} (c i)
    (fun s hs => hc s (hs.trans (Set.range_comp_subset_range _ _)))
  rw [Body.taps_singleton, Finset.union_comm, Finset.singleton_union,
      Sector.w_singleton, Sector.w_pair_sub, Sector.w_pair] at h
  simp only [temp_sub,temp_zero] at h
  exact (Costs.cost_mono _ (hg.add_right _) ((hg.add_right _).add_right _)
    (add_le_add (Body.le_add ..) le_rfl)).trans h

theorem tap_ub (a b : Plane) {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (tap a f : Read L A).UB (tap b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) *
          Real.log (Set.range (f i)).ncard)) := by
  intro D _ _ Γ x hx
  have mean (i : ι) (c : ℝ) : (∑' _ : D i, c) / Nat.card (D i) = c := by
    let := Fintype.ofFinite (D i)
    simp [tsum_fintype, Nat.card_eq_fintype_card]
  suffices hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
      ∑ _y ∈ s, Real.exp (-Real.log (Set.range (f i)).ncard) ≤ 1 by
    simpa only [mean] using eval_move_tap_le hx a b hf
      (fun i _ => Real.log (Set.range (f i)).ncard) hc
  refine .of_forall fun i s hs => ?_
  have hp : (0 : ℝ) < (Set.range (f i)).ncard := by
    exact_mod_cast (Set.ncard_pos (Set.finite_range (f i))).mpr (Set.range_nonempty _)
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_neg, Real.exp_log hp,
    ← div_eq_mul_inv, div_le_one hp]
  exact_mod_cast Set.ncard_le_ncard hs (Set.finite_range (f i))

theorem tap_bound (a b : Plane) {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    (tap a f : Read L A).Bound (tap b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) *
          ((∑' x, c i (f i x)) / Nat.card (X i)))) := by
  intro T
  have hx := Ctx.assigns_base L A
  rw [sup_comm _ T, sup_comm (tap b f) T, cost, cost, Ctx.eval_sup hx, Ctx.eval_sup hx, add_assoc]
  apply add_le_add le_rfl
  simpa only [id_eq, mean_prod (fun x => c _ (f _ x))] using
    eval_move_tap_le (hx.ext (Ctx.request_ext _ T.rep (fun _ => id))) a b hf c hc

end Read

end

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : ι → Type} {A : ∀ i, Env (X i)} {a b c : Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] {Γ : Ctx L D}

/-- Keep the port, seed and wiring of a request, and install another valid body. -/
abbrev ProbeRequest.rebody (p : ProbeRequest L X)
    {b : ∀ i, Body (L.lab i) (p.Y i × p.P.Y i)} (h : Valid L b) : ProbeRequest L X :=
  ⟨_, {p.P with b := b, valid := h}, p.f⟩

/-! ### Interpolation -/

theorem Ctx.price_slide {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {Γ₀ Γ₁ Γm : Ctx L D} (e₀ : Γ₀.A = Γm.A) (e₁ : Γ₁.A = Γm.A)
    (h : ∀ᶠ i in u, Body.Slide t (Γ₀.b i) (Γ₁.b i) (Γm.b i)) :
    Γm.price ≤ (1 - t) • Γ₀.price + t • Γ₁.price := by
  simp only [price, e₀, e₁, ← Asymptotic.mk_const_mul, ← Asymptotic.mk_add]
  exact Asymptotic.mk_mono (by
    filter_upwards [h, Γ₀.sep, Γ₁.sep, Γm.sep] with i hi h₀ h₁ hm
    exact Costs.cost_slide _ hi ht h₀ h₁ hm)

private theorem mix_eq (t : ℝ) (x : Asymptotic u) :
    (1 - t) • x + t • x = x := by rw [← add_smul, sub_add_cancel, one_smul]

theorem Ctx.price_shift_mix (Γ : Ctx L D) {t : ℝ} (h : c = (1-t) • a + t • b) :
    (Γ.shift (fun _ => c)).price =
      (1-t) • (Γ.shift (fun _ => a)).price + t • (Γ.shift (fun _ => b)).price := by
  simp only [price_shift, h, Costs.drift_mix, Asymptotic.mk_add, Asymptotic.mk_const_mul, smul_add]
  rw [add_add_add_comm ((1-t) • Γ.price), mix_eq]

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

/-- Interpolate the actual requests. The endpoints and interpolant share the same port,
seed environment and wiring. Only the body changes. -/
structure Blend (t : ℝ) (R₀ R₁ Rm : Read L A) where
  p : ProbeRequest L X
  b₁ : ∀ i, Body (L.lab i) (p.Y i × p.P.Y i)
  bm : ∀ i, Body (L.lab i) (p.Y i × p.P.Y i)
  v₁ : Valid L b₁
  vm : Valid L bm
  e₀ : R₀ = mk A p
  e₁ : R₁ = mk A (p.rebody v₁)
  em : Rm = mk A (p.rebody vm)
  slide : ∀ᶠ i in u, Body.Slide t (p.P.b i) (b₁ i) (bm i)
  fee : (p.rebody vm).P.seed.price =
    (1 - t) • p.P.seed.price + t • (p.rebody v₁).P.seed.price

def Interp (t : ℝ) (R₀ R₁ Rm : Read L A) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ S₀ S₁ Sm : Read L A, Nonempty (Blend t S₀ S₁ Sm) ∧
      S₀.UB R₀ (Asymptotic.const u ε) ∧ S₁.UB R₁ (Asymptotic.const u ε) ∧
      Rm.UB Sm (Asymptotic.const u ε)

variable {x : ∀ i, D i → X i}

theorem Blend.eval (h : Blend t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : Γ.Assigns A x) :
    Γ.eval Rm x ≤ (1 - t) • Γ.eval R₀ x + t • Γ.eval R₁ x := by
  simp only [h.e₀, h.e₁, h.em]
  simp only [Ctx.eval_mk hx, Ctx.charge, Ctx.inc, smul_sub, sub_add_sub_comm, mix_eq, h.fee]
  refine sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl
  exact Ctx.price_slide ht rfl rfl (h.slide.mono fun _ hi => (Body.Slide.refl _).add (hi.comap _))

/-- Open an approximation at the requested precision. Its blend and the three
error bounds use the same pair of endpoints and the same interpolant. -/
private theorem Interp.with_blend (h : Interp t R₀ R₁ Rm) {ε : ℝ} (hε : 0 < ε)
    {goal : Prop} (use : ∀ {S₀ S₁ Sm : Read L A}, Blend t S₀ S₁ Sm →
      S₀.UB R₀ (Asymptotic.const u ε) → S₁.UB R₁ (Asymptotic.const u ε) →
      Rm.UB Sm (Asymptotic.const u ε) → goal) : goal := by
  obtain ⟨_,_,_,blend,bounds⟩ := h ε hε
  exact use blend.some bounds.1 bounds.2.1 bounds.2.2

theorem Interp.eval (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : Γ.Assigns A x) :
    Γ.eval Rm x ≤ (1 - t) • Γ.eval R₀ x + t • Γ.eval R₁ x := by
  refine Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  refine h.with_blend (half_pos hε) ?_
  intro S₀ S₁ Sm k h₀ h₁ hm
  refine (hm hx).trans ?_
  have hk := (k.eval ht hx).trans (add_le_add
    (smul_le_smul_of_nonneg_left (h₀ hx) (sub_nonneg.mpr ht.2))
    (smul_le_smul_of_nonneg_left (h₁ hx) ht.1))
  rw [smul_add, smul_add, add_add_add_comm, mix_eq] at hk
  exact (add_le_add hk le_rfl).trans (by rw [add_assoc, ← map_add, add_halves])

theorem Blend.interp (h : Blend t R₀ R₁ Rm) : Interp t R₀ R₁ Rm := by
  intro ε hε
  have k : 0 ≤ Asymptotic.const u ε := Asymptotic.const_nonneg.mpr hε.le
  exact ⟨_,_,_,⟨h⟩,(ub_refl _).weaken k,(ub_refl _).weaken k,(ub_refl _).weaken k⟩

theorem blend_refl (t : ℝ) (R : Read L A) : Nonempty (Blend t R R R) := by
  exact ⟨⟨R.rep, _, _, R.rep.P.valid, R.rep.P.valid, (mk_rep _).symm, (mk_rep _).symm,
    (mk_rep _).symm, .of_forall fun _ => .refl _, (mix_eq ..).symm⟩⟩

theorem Blend.sup (h : Blend t R₀ R₁ Rm) (k : Blend t S₀ S₁ Sm) :
    Nonempty (Blend t (R₀ ⊔ S₀) (R₁ ⊔ S₁) (Rm ⊔ Sm)) := by
  let p := h.p.join k.p
  let q := (h.p.rebody h.v₁).join (k.p.rebody k.v₁)
  let m := (h.p.rebody h.vm).join (k.p.rebody k.vm)
  refine ⟨⟨p, _, _, q.P.valid, m.P.valid, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (congrArg₂ (· ⊔ ·) h.e₀ k.e₀).trans mk_join.symm
  · exact (congrArg₂ (· ⊔ ·) h.e₁ k.e₁).trans mk_join.symm
  · exact (congrArg₂ (· ⊔ ·) h.em k.em).trans mk_join.symm
  · filter_upwards [h.slide, k.slide] with i hi ki
    exact (hi.comap _).add (ki.comap _)
  · change m.P.seed.price = (1-t) • p.P.seed.price + t • q.P.seed.price
    simp only [m, p, q, ProbeRequest.join, Raw.seed_price_prod, h.fee, k.fee, smul_add]
    exact add_add_add_comm ..

theorem Interp.cost (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rm.cost ≤ (1 - t) • R₀.cost + t • R₁.cost := h.eval ht (Ctx.assigns_base ..)

theorem Interp.mono (h : Interp t R₀ R₁ Rm) (h₀ : R₀ ≤ S₀) (h₁ : R₁ ≤ S₁) (hm : Sm ≤ Rm) :
    Interp t S₀ S₁ Sm := by
  intro ε hε
  refine h.with_blend hε ?_
  intro _ _ _ k k₀ k₁ km
  exact ⟨_,_,_, ⟨k⟩, k₀.mono le_rfl h₀, k₁.mono le_rfl h₁, km.mono hm le_rfl⟩

theorem Interp.le_sup (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) : Rm ≤ R₀ ⊔ R₁ := by
  refine le_of_eval fun D _ _ Γ x hx he => ?_
  simpa only [mix_eq, he] using
    (h.mono (S₀ := R₀ ⊔ R₁) (S₁ := R₀ ⊔ R₁) le_sup_left le_sup_right le_rfl).eval ht hx

theorem interp_refl (t : ℝ) (R : Read L A) : Interp t R R R := (blend_refl t R).some.interp

theorem Interp.sup (h : Interp t R₀ R₁ Rm) (k : Interp t S₀ S₁ Sm) :
    Interp t (R₀ ⊔ S₀) (R₁ ⊔ S₁) (Rm ⊔ Sm) := by
  intro ε hε
  refine h.with_blend (half_pos hε) ?_
  intro _ _ _ bh h₀ h₁ hm
  refine k.with_blend (half_pos hε) ?_
  intro _ _ _ bk k₀ k₁ km
  rw [← add_halves ε, map_add]
  exact ⟨_,_,_, bh.sup bk, h₀.sup k₀, h₁.sup k₁, hm.sup km⟩

theorem interp_finset_sup {κ : Type*} {d : Finset κ} {R₀ R₁ Rm : κ → Read L A}
    (h : ∀ j ∈ d, Interp t (R₀ j) (R₁ j) (Rm j)) : Interp t (d.sup R₀) (d.sup R₁) (d.sup Rm) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using interp_refl t (⊥ : Read L A)
  | @insert j d hj ih =>
    simpa only [Finset.sup_insert] using (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

theorem interp_of_approx (h : ∀ ε : ℝ, 0 < ε →
    ∃ S₀ S₁ Sm : Read L A, Interp t S₀ S₁ Sm ∧
      S₀.UB R₀ (Asymptotic.const u ε) ∧ S₁.UB R₁ (Asymptotic.const u ε) ∧
      Rm.UB Sm (Asymptotic.const u ε)) :
    Interp t R₀ R₁ Rm := by
  intro ε hε
  obtain ⟨_,_,_,k,h₀,h₁,hm⟩ := h _ (half_pos hε)
  refine k.with_blend (half_pos hε) ?_
  intro _ _ _ bk k₀ k₁ km
  rw [← add_halves ε, map_add]
  exact ⟨_,_,_, ⟨bk⟩, k₀.trans h₀, k₁.trans h₁, hm.trans km⟩

theorem interp_ofBody [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {p q m : ∀ i, Body (L.lab i) (Y i)} (f : ∀ i, X i → Y i)
    (hp : Valid L p) (hq : Valid L q) (hm : Valid L m)
    (h : ∀ᶠ i in u, Body.Slide t (p i) (q i) (m i)) :
    Interp t (mk A (.ofBody hp f)) (mk A (.ofBody hq f)) (mk A (.ofBody hm f)) := by
  refine Blend.interp ⟨.ofBody hp f, _, _, (Raw.ofBody hq).valid, (Raw.ofBody hm).valid,
    rfl, rfl, rfl, h.mono fun _ hi => hi.comap _, ?_⟩
  change (Raw.ofBody hm).seed.price =
    (1-t) • (Raw.ofBody hp).seed.price + t • (Raw.ofBody hq).seed.price
  simp [Raw.seed_price_ofBody]

theorem interp_tap (f : ∀ i, X i → Y i) (h : c = (1 - t) • a + t • b) :
    Interp t (tap a f : Read L A) (tap b f) (tap c f) := by
  subst c
  exact interp_ofBody (fun i => tapCode (f i)) (valid_tap _) (valid_tap _) (valid_tap _)
    (.of_forall fun _ => Body.slide_tap ..)

theorem interp_ticket_shift (p : ProbeRequest L X) (h : c = (1 - t) • a + t • b) :
    Interp t (mk A (p.shift (fun _ => a))) (mk A (p.shift (fun _ => b)))
      (mk A (p.shift (fun _ => c))) := by
  refine Blend.interp ⟨p.shift (fun _ => a), _, _, valid_shift p.P.valid (fun _ => b),
    valid_shift p.P.valid (fun _ => c), rfl, rfl, rfl, ?_, ?_⟩
  · subst c
    exact .of_forall fun i => (Body.Slide.refl (p.P.b i)).shift a b
  · change (p.P.shift (fun _ => c)).seed.price =
      (1-t) • (p.P.shift (fun _ => a)).seed.price + t • (p.P.shift (fun _ => b)).seed.price
    simpa only [Raw.seed_shift] using Ctx.price_shift_mix _ h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
