module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push
import OAI.Arithmetic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Body

open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {L : PriceModel} {X Y Z : Type} [Finite X]
variable {b c : Body L X} {V : View Plane X} {f : X → Y}

/-- `b` carries taps jointly determining `f`. -/
def Encodes (b : Body L X) (f : X → Y) : Prop :=
  ∃ V : View Plane X, b + view L V ≤ b ∧
    ∀ x x', (∀ a, V.rel a x x') → f x = f x'

def Sep (b : Body L X) : Prop := b.Encodes id

theorem Encodes.mono {g : X → Z} (h : b.Encodes f)
    (hf : ∀ x x', f x = f x' → g x = g x') : b.Encodes g := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V,hb,fun x y k => hf x y (hV x y k)⟩

theorem Encodes.add_right (h : b.Encodes f) (c : Body L X) : (b+c).Encodes f := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V,by rw [add_right_comm]; exact add_le_add hb le_rfl,hV⟩

theorem Encodes.add_left (h : b.Encodes f) (c : Body L X) : (c+b).Encodes f := by
  rw [add_comm]; exact h.add_right c

theorem Encodes.pair {g : X → Z} (h : b.Encodes f) (k : b.Encodes g) :
    b.Encodes (fun x => (f x, g x)) := by
  obtain ⟨V,hb,hV⟩ := h
  obtain ⟨W,hc,hW⟩ := k
  refine ⟨V ⊔ W, ?_, fun x y r => Prod.ext (hV x y (fun a => (r a).1)) (hW x y (fun a => (r a).2))⟩
  rw [view_sup, ← add_assoc]
  exact (add_le_add hb le_rfl).trans hc

theorem Encodes.comap [Finite Z] (h : b.Encodes f) (r : Z → X) : (b.comap r).Encodes (f ∘ r) := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V.comap r, by simpa using comap_mono hb r, fun _ _ => hV _ _⟩

theorem Encodes.map (h : b.Encodes f) (p : Plane → Plane) : (b.map p).Encodes f := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V.map p, by simpa using map_mono hb p, fun x y r => hV x y (fun a => r _ a rfl)⟩

theorem encodes_pi {I : Type} [Finite I] {Y : I → Type} {f : X → ∀ i, Y i}
    (h : ∀ i, b.Encodes (fun x => f x i)) : b.Encodes f := by
  choose V hb hV using h
  refine ⟨.join V, ?_, fun x y r => funext fun i => hV i x y (fun a => r a i)⟩
  let := Fintype.ofFinite I
  rw [view_join]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    simpa only [Finset.sum_insert h, ← add_assoc] using (add_le_add (hb i) le_rfl).trans ih

theorem Sep.add_right (h : b.Sep) (c : Body L X) : (b+c).Sep := Encodes.add_right h c

theorem Sep.add_left (h : b.Sep) (c : Body L X) : (c+b).Sep := Encodes.add_left h c

theorem Sep.encodes_comap [Finite Y] (h : b.Sep) (r : Y → X) : (b.comap r).Encodes r :=
  Encodes.comap h r

theorem Sep.comap [Finite Y] (h : b.Sep) {r : Y → X} (hr : Function.Injective r) :
    (b.comap r).Sep := (h.encodes_comap r).mono (fun _ _ e => hr e)

theorem Sep.map (h : b.Sep) (p : Plane → Plane) : (b.map p).Sep := Encodes.map h p

theorem Sep.shift (h : b.Sep) (a : Plane) : (b.shift a).Sep := h.map _

theorem Sep.prod [Finite Y] {c : Body L Y} (h : b.Sep) (k : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).Sep :=
  ((h.encodes_comap Prod.fst).add_right _).pair ((k.encodes_comap Prod.snd).add_left _)

theorem sep_pi {I : Type} [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)]
    {b : ∀ i, Body L (Y i)} (h : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, Y i => x i)).Sep := by
  refine encodes_pi fun i => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact ((h i).encodes_comap _).add_right _

theorem sep_view (h : V.Separates) : (view L V).Sep := ⟨V, (view_add_self ..).le, fun _ _ e => h e⟩

@[simp] theorem encodes_tap (a : Plane) (f : X → Y) : (tap L a f).Encodes f :=
  ⟨.copy a f, (view_add_self ..).le, fun _ _ k => k a rfl⟩

@[simp] theorem sep_tap (a : Plane) : (tap L a (id : X → X)).Sep := encodes_tap _ _

theorem encodes_taps {S : Finset Plane} (h : S.Nonempty) (f : X → Y) : (taps L S f).Encodes f :=
  ⟨.copies S f, (view_add_self ..).le, fun _ _ k => k _ h.choose_spec⟩

theorem sep_taps {S : Finset Plane} (h : S.Nonempty) : (taps L S (id : X → X)).Sep :=
  encodes_taps h _

end OAI.NumberTheory.Beal.Cone.Body

namespace OAI.NumberTheory.Beal.Cone

section

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Classical

variable {L : PriceModel} {X Y : Type}

/-! ### Backs -/

/-- Rear chain on one side. Up to reflection this is the path from (0,-1),
straight towards (1,0), then continuing vertically. We cut it off at
the ray of temperature zero for slope `s`, and use the vertices. -/
def Sector.rearSide (sign s : ℝ) : Finset Plane :=
  let x := (1 + max s 0)⁻¹
  { !₂[sign * x, x - 1], !₂[sign * x, -s * x] }

def Sector.rear (I : Sector) : Finset Plane :=
  insert (up (-1)) (Sector.rearSide 1 I.hi ∪ Sector.rearSide (-1) (-I.lo))

/-- The rear taps at scale `r`. -/
def Rows.backs (R : Rows X) (r : ℝ) : View Plane X :=
  (View.join (fun i => View.copies (R.tag i).rear (fun x => R.equiv x i))).map (r • ·)

theorem Rows.backs_has (R : Rows X) (r : ℝ) : (R.backs r).Has (up (-r)) id := by
  have h : r • up (-1) = up (-r) := by rw [← up_mul]; simp
  exact fun x y k => R.equiv.injective (funext fun i => k _ h i (Finset.mem_insert_self ..))

theorem Rows.backs_separates (R : Rows X) (r : ℝ) : (R.backs r).Separates :=
  fun _ _ h => R.backs_has r (h _)

/-- Ordinary width budget for backs and origin taps at scale one. -/
def Rows.base (R : Rows X) : ℝ :=
  ∑ i, Flat.width (insert 0 (R.tag i).rear) * Real.log (Nat.card (R.α i))

/-- Translation cost. -/
def Rows.drift (R : Rows X) (a : Plane) : ℝ := ∑ i, (R.tag i).dot a * Real.log (Nat.card (R.α i))

def Env.drift (A : Env X) (a : Plane) : ℝ := A.rows.drift a

namespace Body

/-- Ordinary price of the total. Intended with sep, nonempty finite assignments. -/
def ord (b : Body L X) : ℝ := L.price.real b.out.lay b.out.total

/-- Add backs. -/
def backed [Finite X] (b : Body L X) (R : Rows X) (r : ℝ) : Body L X := b + view L (R.backs r)

theorem sep_backed [Finite X] (b : Body L X) (R : Rows X) (r : ℝ) : (b.backed R r).Sep :=
  (sep_view (R.backs_separates r)).add_left b

/-- Cone price. Dummy off separated bodies and nonempty assignments. -/
def cost [Finite X] (b : Body L X) (A : Env X) : ℝ :=
  limUnder atTop (fun r => (b.backed A.rows r).ord - r * A.rows.base)

/-- Adding `b` costs at most `d` more than adding `c`, universally in
ordinary-price contexts with separation. Implies a corresponding
statement for cone prices (even when separation uses added bodies,
since with backs assignment taps are automatic). -/
def FrameLE (b c : Body L X) (d : ℝ) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] [Nonempty Y] (f : Y → X) (s : Body L Y), s.Sep →
    (s + b.comap f).ord ≤ (s + c.comap f).ord + d

theorem FrameLE.trans {b c e : Body L X} {d d' : ℝ} (h : b.FrameLE c d) (k : c.FrameLE e d') :
    b.FrameLE e (d+d') := by
  intro Y _ _ f s hs
  rw [add_comm d, ← add_assoc]
  exact (h f s hs).trans (add_le_add (k f s hs) le_rfl)

theorem FrameLE.mono {b c : Body L X} {d d' : ℝ} (h : b.FrameLE c d) (hle : d ≤ d') :
    b.FrameLE c d' :=
  by
    exact fun Y _ _ f s hs => (h f s hs).trans (add_le_add le_rfl hle)

theorem FrameLE.add_left {b c : Body L X} {d : ℝ} (h : b.FrameLE c d) (a : Body L X) :
    (a+b).FrameLE (a+c) d := by
  intro Y _ _ f s hs
  simpa only [comap_add, ← add_assoc] using h _ _ (hs.add_right _)

theorem FrameLE.add_right {b c : Body L X} {d : ℝ} (h : b.FrameLE c d) (a : Body L X) :
    (b+a).FrameLE (c+a) d := by
  rw [add_comm b,add_comm c]
  exact h.add_left a

theorem FrameLE.add {b c b' c' : Body L X} {d d' : ℝ} (h : b.FrameLE c d) (k : b'.FrameLE c' d') :
    (b+b').FrameLE (c+c') (d+d') := (h.add_right _).trans (k.add_left _)

theorem FrameLE.comap {b c : Body L X} {d : ℝ} (h : b.FrameLE c d) (f : Y → X) :
    (b.comap f).FrameLE (c.comap f) d := by
  intro Z _ _ g s hs
  simpa only [comap_comap] using h (f ∘ g) s hs

/-- A formal interpolation. `Slide t b₀ b₁ bm` implies
`price(bm) ≤ (1-t) price(b₀) + t price(b₁)` when `0 ≤ t ≤ 1`.
One can move legs together and charge diagonal penalties interpolating
log-affinely in norm while doing so. -/
inductive Slide {L : PriceModel} (t : ℝ) : {X : Type} → Body L X → Body L X → Body L X → Prop where
  | refl {X : Type} (b : Body L X) : Slide t b b b
  | add {X : Type} {b c e b' c' e' : Body L X} (h : Slide t b c e) (k : Slide t b' c' e') :
      Slide t (b+b') (c+c') (e+e')
  | comap {X Y : Type} {b c e : Body L X} (h : Slide t b c e) (f : Y → X) :
      Slide t (b.comap f) (c.comap f) (e.comap f)
  | shift {X : Type} {b c e : Body L X} (h : Slide t b c e) (a p : Plane) :
      Slide t (b.shift a) (c.shift p) (e.shift ((1-t) • a + t • p))
  | leg {X I : Type} [Finite I] {M₀ M₁ Mm : Leg L X} (f : I → X → L.K)
      (c₀ c₁ cm : I → L.K) (a p : Plane)
      (n₀ : ∀ i, c₀ i ≠ 0) (n₁ : ∀ i, c₁ i ≠ 0) (nm : ∀ i, cm i ≠ 0)
      (g₀ : M₀.Gen (fun i x => c₀ i * f i x)) (g₁ : M₁.Gen (fun i x => c₁ i * f i x))
      (gm : Mm.Gen (fun i x => cm i * f i x))
      (h : ∀ i, Real.log (L.av (cm i)) =
        (1-t) * Real.log (L.av (c₀ i)) + t * Real.log (L.av (c₁ i))) :
      Slide t (M₀.atSite a) (M₁.atSite p) (Mm.atSite ((1-t) • a + t • p))

theorem slide_tap [Finite X] (t : ℝ) (f : X → Y) (a p : Plane) :
    Slide t (tap L a f) (tap L p f) (tap L ((1-t) • a + t • p) f) := by
  simpa using (Slide.refl (t := t) (tap L 0 f)).shift a p

theorem slide_sum {I : Type*} {t : ℝ} (s : Finset I) {b c e : I → Body L X}
    (h : ∀ i ∈ s, Slide t (b i) (c i) (e i)) :
    Slide t (∑ i ∈ s, b i) (∑ i ∈ s, c i) (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .refl _
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

/-- Restrict a product power to words in `s`. -/
def batch (b : Body L X) {n : ℕ} (s : Finset (Fin n → X)) : Body L s :=
  ∑ i : Fin n, b.comap (fun x => x.val i)

end Body

end

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K X I : Type}

theorem Fam.Sim.tpi [Fintype I] [CommRing K] {R : Subring K} {t u : I → Fam K X}
    (h : ∀ i, (t i).Sim R (u i)) : (Fam.tpi t).Sim R (Fam.tpi u) := by
  let (i : I) := Fintype.ofFinite (t i).idx
  simp only [sim_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (Fam.tpi t).idx × (Fam.tpi u).idx) := (p.1 i, p.2 i)
  have ha (i : I) : ((Fam.tpi t).lay.prod (Fam.tpi u).lay).Local
      ((t i).lay.prod (u i).lay) (a i) := fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), Layout.pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro x y
  simp only [Fam.tpi, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a,
    SubmonoidClass.coe_finsetProd]

theorem Body.gen_sum {L : PriceModel} [Fintype I] {b : I → Body L X} {t : I → Fam L.K X}
    (h : ∀ i, (b i).Gen (t i)) : (∑ i, b i).Gen (Fam.tpi t) := by
  induction he : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl hempty =>
      rw [Fintype.sum_empty]
      let e : Unit ≃ (Fam.tpi t).idx :=
        ⟨fun _ i => isEmptyElim i, fun _ => (), fun _ => rfl,
          fun _ => funext fun i => isEmptyElim i⟩
      apply zero_gen.reindex e
      · exact fun _ _ _ => ⟨fun _ i => isEmptyElim i, fun _ => trivial⟩
      · exact fun _ _ => (Fintype.prod_empty ..).symm
    | inr hn =>
      let i := Classical.choice hn
      have h' := ih _ (he ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
        (I := {j // j ≠ i}) (b := fun j => b j) (t := fun j => t j) (fun j => h j) rfl
      rw [Fintype.sum_eq_add_sum_subtype_ne b i]
      let t' := (t i).tmul (Fam.tpi (fun j : {j // j ≠ i} => t j))
      have hs : (Fam.tpi t).Sim L.int t' ∧ t'.Sim L.int (Fam.tpi t) := by
        refine Fam.sim_equiv (Equiv.piSplitAt i _) ?_ ?_
        · intro a p q
          refine ⟨fun h => ⟨h i, fun j => h j⟩, fun h j => ?_⟩
          by_cases e : j = i
          · subst j; exact h.1
          exact h.2 ⟨j,e⟩
        · exact fun x p => Fintype.prod_eq_mul_prod_subtype_ne _ i
      exact ((h i).add h').change hs.2 hs.1

/-- Restrict a power to words in `s`. -/
abbrev Fam.batch [CommMonoid K] (t : Fam K X) {n : ℕ} (s : Finset (Fin n → X)) : Fam K s :=
  Fam.tpi (fun i => t.comap (fun x => x.val i))

theorem Body.Gen.batch {L : PriceModel} {b : Body L X} {t : Fam L.K X} (h : b.Gen t)
    {n : ℕ} (s : Finset (Fin n → X)) : (b.batch s).Gen (t.batch s) :=
  Body.gen_sum (fun _ => h.comap _)

namespace Fam
variable [CommSemiring K] [Finite X] {V : View Plane X}

theorem total_view_tmul_encode (t : Fam K X) (h : V.Separates) (x : X) (j : t.idx) :
    ((view K V).tmul t).total (V.encode x, j) = t.coeff x j := by
  let := Fintype.ofFinite X
  simp [total_apply, view, tmul, basis, h.injective.eq_iff]

variable {n : ℕ}

theorem total_batch_encode (t : Fam K X) (h : V.Separates) {s : Finset (Fin n → X)}
    (w : Fin n → X) (hw : w ∈ s) (j : Fin n → t.idx) :
    (((view K V).tmul t).batch s).total (fun i => (V.encode (w i), j i)) =
      ∏ i, t.coeff (w i) (j i) := by
  rw [total_apply, Finset.sum_eq_single (⟨w,hw⟩ : s)]
  · simp
  · intro v _ hv
    have hne : ∃ i, V.encode (v.val i) ≠ V.encode (w i) := by
      by_contra! k
      exact hv (Subtype.ext (funext fun i => h.injective (k i)))
    obtain ⟨i, hi⟩ := hne
    dsimp only [batch,tpi,comap,tmul,view,basis]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, zero_mul])
  · simp

theorem total_batch_ne (t : Fam K X) {s : Finset (Fin n → X)} (j : Fin n → V.Space × t.idx)
    (hj : (((view K V).tmul t).batch s).total j ≠ 0) : ∃ w ∈ s, ∀ i, V.encode (w i) = (j i).1 := by
  contrapose! hj
  rw [total_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨i, hi⟩ := hj v.val v.2
  dsimp only [batch,tpi,comap,tmul,view,basis]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, zero_mul])

variable {K' : Type} [CommSemiring K']

theorem total_view_tmul_map (t : Fam K X) (φ : K →+* K') (j : V.Space × t.idx) :
    ((view K' V).tmul (t.mapCoeff φ)).total j =
      φ (((view K V).tmul t).total j) := by
  let := Fintype.ofFinite X
  simp [total_apply, view, tmul, basis, mapCoeff, apply_ite φ]

theorem total_batch_map (t : Fam K X) (φ : K →+* K') (s : Finset (Fin n → X))
    (j : Fin n → V.Space × t.idx) :
    (((view K' V).tmul (t.mapCoeff φ)).batch s).total j =
      φ ((((view K V).tmul t).batch s).total j) := by
  simp [total_apply, batch, tpi, comap, view, tmul, basis, mapCoeff, apply_ite φ]

end Fam

end OAI.NumberTheory.Beal.Cone
end

public noncomputable section

namespace OAI.NumberTheory.Beal.Cone

open Body OAI.NumberTheory.ExtendedRiemannHypothesis Filter
open scoped Classical Topology

/-- The only abstract law is convexity along slides. The other ordinary
pricing laws follow directly from the price model. -/
class Costs : Prop where
  ord_slide {L : PriceModel} {X : Type} [Finite X] {t : ℝ} {b₀ b₁ bm : Body L X}
    (h : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1) :
    bm.ord ≤ (1-t) * b₀.ord + t * b₁.ord

/-- Convex function bounded above far right. -/
theorem antitone_of_convex_bdd {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hb : atTop.IsBoundedUnder (· ≤ ·) f) : Antitone f := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  obtain ⟨M,hM⟩ := hb
  change ∀ᶠ z in atTop, f z ≤ M at hM
  have hinf : Tendsto (fun z : ℝ => z-y) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hq : (f y - f x)/(y-x) ≤ 0 := by
    apply ge_of_tendsto ((tendsto_const_nhds (x := M - f y)).div_atTop hinf)
    filter_upwards [hM, eventually_gt_atTop y] with z hz hyz
    exact (hf.slope_mono_adjacent trivial trivial h hyz).trans <|
      div_le_div_of_nonneg_right (sub_le_sub_right hz _) (sub_nonneg.mpr hyz.le)
  rwa [div_le_iff₀ (sub_pos.mpr h), zero_mul, sub_nonpos] at hq

variable {X Y : Type} [Finite X]

theorem Body.taps_eq_sum (L : PriceModel) (s : Finset Plane) (f : X → Y) :
    taps L s f = ∑ a ∈ s, tap L a f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.sum_insert h, ← Finset.singleton_union, taps_union, taps_singleton, ih]

theorem Rows.view_backs (L : PriceModel) (R : Rows X) (r : ℝ) :
    view L (R.backs r) =
      ∑ i, ∑ a ∈ (R.tag i).rear, tap L (r • a) (fun x => R.equiv x i) := by
  rw [backs, ← map_view, view_join, sum_map]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Body.taps, Body.taps_eq_sum, sum_map]
  simp only [map_tap]

variable {L : PriceModel}

theorem Body.slide_backed (b : Body L X) (R : Rows X) (t x y : ℝ) :
    Slide t (b.backed R x) (b.backed R y) (b.backed R ((1-t)*x + t*y)) := by
  simp only [backed, Rows.view_backs]
  refine .add (.refl _) (slide_sum _ (fun i _ => slide_sum _ (fun a _ => ?_)))
  simp_all [add_smul, mul_smul, slide_tap]

theorem Body.stage_convex [Costs] (b : Body L X) (R : Rows X) :
    ConvexOn ℝ Set.univ (fun r => (b.backed R r).ord - r * R.base) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht he => ?_⟩
  have hst : s = 1-t := eq_sub_of_add_eq he
  subst s
  dsimp only [smul_eq_mul]
  refine (sub_le_sub_right (Costs.ord_slide (b.slide_backed R t x y)
    ⟨ht,by linarith_grobner only [hs]⟩) _).trans ?_
  exact le_of_eq (by grobner)

variable [Nonempty X] {b c : Body L X}
theorem Body.FrameLE.stage {d : ℝ} (h : b.FrameLE c d) (R : Rows X) (r : ℝ) :
    (b.backed R r).ord ≤ (c.backed R r).ord + d := by
  simpa only [comap_id, backed, add_comm (view L _)] using h id _ (sep_view (R.backs_separates r))

end OAI.NumberTheory.Beal.Cone
