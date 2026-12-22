-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.AtSite
import OAI.NumberTheory.Beal.Cone.Environment
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
variable {L : PriceModel} {X Y Z : Type} [Finite X]
variable {b c : Body L X} {V : View Plane X} {f : X → Y}
/-- `b` carries taps jointly determining `f`. -/
def Encodes (b : Body L X) (f : X → Y)  :=
  ∃ V , b + view L V ≤ b ∧
    ∀ x x', (∀ a, V.rel a x x') → f x = f x'

def Sep (b : Body L X)  := b.Encodes id
theorem Encodes.mono {g : X → Z} (h : b.Encodes f)
    (hf : ∀ x x', f x = f x' → g x = g x') : b.Encodes g := by
  obtain ⟨V,hb,hV⟩ := h
  use V, hb, fun x y k => hf x y <| hV x y k

theorem Encodes.add_right (h : b.Encodes f) c : (b+c).Encodes f := by
  obtain ⟨V,hb,hV⟩ := h
  use V
  constructor
  rw [add_right_comm]; exact add_le_add hb le_rfl
  assumption

theorem Encodes.add_left (h : b.Encodes f) c : (c+b).Encodes f := by
  rw [add_comm]; exact h.add_right c

theorem Encodes.pair {g : X → Z} (h : b.Encodes f) (k : b.Encodes g) :
    b.Encodes fun x => (f x, g x) := by
  obtain ⟨V,hb,hV⟩ := h
  obtain ⟨W,hc,hW⟩ := k
  refine ⟨V ⊔ W, ?_, fun x y r => Prod.ext (hV x y fun a => (r a).1) <| hW x y fun a => (r a).2⟩
  rw [view_sup, ← add_assoc]
  exact (add_le_add hb le_rfl).trans hc

theorem Encodes.comap [Finite Z] (h : b.Encodes f) (r : Z → X) : (b.comap r).Encodes <| f ∘ r := by
  obtain ⟨V,hb,hV⟩ := h
  use V.comap r
  constructor
  simpa using comap_mono hb r
  exact fun _ _ => hV _ _

theorem Encodes.map (h : b.Encodes f) p : (b.map p).Encodes f := by
  obtain ⟨V,hb,hV⟩ := h
  use V.map p
  constructor
  simpa using map_mono hb p
  exact fun x y r => hV x y fun a => r _ a rfl

theorem encodes_pi {I : Type} [Finite I] {Y : I → Type} {f : X → ∀ i, Y i}
    (h : ∀ i, b.Encodes fun x => f x i) : b.Encodes f := by
  choose V hb hV using h
  refine ⟨.join V, ?_, fun x y r => funext fun i => hV i x y fun a => r ..⟩
  let := Fintype.ofFinite I
  rw [view_join]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    simpa  [Finset.sum_insert h, ← add_assoc] using (add_le_add (hb i) le_rfl).trans ih

theorem Sep.add_right (h : b.Sep) c : (b+c).Sep := Encodes.add_right h c
theorem Sep.add_left (h : b.Sep) c : (c+b).Sep := Encodes.add_left h c
theorem Sep.encodes_comap [Finite Y] (h : b.Sep) (r : Y → X) : (b.comap r).Encodes r :=
  Encodes.comap h r
theorem Sep.comap [Finite Y] (h : b.Sep) {r : Y → X} (hr : Function.Injective r) :
    (b.comap r).Sep := (h.encodes_comap r).mono fun _ _ e => hr e
theorem Sep.map (h : b.Sep) p : (b.map p).Sep := Encodes.map h p
theorem Sep.shift (h : b.Sep) a : (b.shift a).Sep := h.map _
theorem Sep.prod [Finite Y] {c : Body L Y} (h : b.Sep) (k : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).Sep :=
  ((h.encodes_comap Prod.fst).add_right _).pair <| (k.encodes_comap Prod.snd).add_left _

theorem sep_pi {I } [Fintype I] {Y : I → Type} [∀ i, Finite <| Y i]
    {b : ∀ i, Body L _} (h : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap fun x : ∀ i, Y i => x i).Sep := by
  apply encodes_pi
  intro i
  rw [← Finset.add_sum_erase _ _ <| Finset.mem_univ i]
  exact ((h i).encodes_comap _).add_right _

theorem sep_view (h : V.Separates) : (view L V).Sep := ⟨V, (view_add_self ..).le, fun _ _ e => h e⟩
@[simp] theorem encodes_tap a (f : X → Y) : (tap L a f).Encodes f :=
  ⟨_, (view_add_self ..).le, fun _ _ k => k a rfl⟩
@[simp] theorem sep_tap a : (tap L a (id : X → X)).Sep := encodes_tap ..
theorem encodes_taps {S } (h : S.Nonempty) (f : X → Y) : (taps L S f).Encodes f :=
  ⟨_, (view_add_self ..).le, fun _ _ k => k _ h.choose_spec⟩
theorem sep_taps {S } (h : S.Nonempty) : (taps L S (id : X → X)).Sep :=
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

def Sector.rear (I : Sector)  :=
  insert (up <| -1) <| Sector.rearSide 1 I.hi ∪ Sector.rearSide (-1) (-I.lo)

/-- The rear taps at scale `r`. -/
def Rows.backs (R : Rows X) (r : ℝ)  :=
  (View.join fun i => View.copies (R.tag i).rear fun x => R.equiv x i).map (r • ·)
theorem Rows.backs_has (R : Rows X) r : (R.backs r).Has (up <| -r) id := fun x y k =>
  R.equiv.injective <| funext fun i => k _ (by rw [← up_mul]; simp : r • up _ = up _) i <|
    Finset.mem_insert_self ..

theorem Rows.backs_separates (R : Rows X) r : (R.backs r).Separates :=
  fun _ _ h => R.backs_has r <| h _

/-- Ordinary width budget for backs and origin taps at scale one. -/
def Rows.base (R : Rows X)  :=
  ∑ i, Flat.width (insert 0 (R.tag i).rear) * Real.log (Nat.card <| R.α i)

/-- Translation cost. -/
def Rows.drift (R : Rows X) (a : Plane)  := ∑ i, (R.tag i).dot a * Real.log (Nat.card <| R.α i)
def Env.drift (A : Env X) (a : Plane)  := A.rows.drift a

namespace Body
/-- Ordinary price of the total. Intended with sep, nonempty finite assignments. -/
def ord (b : Body L X)  := L.price.real b.out.lay b.out.total

/-- Add backs. -/
def backed [Finite X] (b : Body L X) (R : Rows X) (r : ℝ)  := b + view L (R.backs r)
theorem sep_backed [Finite X] (b : Body L X) R r : (b.backed R r).Sep :=
  (sep_view <| R.backs_separates r).add_left b

/-- Cone price. Dummy off separated bodies and nonempty assignments. -/
def cost [Finite X] (b : Body L X) (A : Env X)  :=
  limUnder atTop fun r => (b.backed A.rows r).ord - r * A.rows.base

/-- Adding `b` costs at most `d` more than adding `c`, universally in
ordinary-price contexts with separation. Implies a corresponding
statement for cone prices (even when separation uses added bodies,
since with backs assignment taps are automatic). -/
def FrameLE (b c : Body L X) (d : ℝ)  :=
  ∀ ⦃Y ⦄ [Finite Y] [Nonempty Y] f (s : Body L Y), s.Sep →
    (s + b.comap f).ord ≤ (s + c.comap f).ord + d

theorem FrameLE.trans {b c e : Body L X} {d d' } (h : b.FrameLE c d) (k : c.FrameLE e d') :
    b.FrameLE e <| d+d' := by
  intro Y _ _ f s hs
  rw [add_comm d, ← add_assoc]
  exact (h f s hs).trans <| add_le_add (k f s hs) le_rfl

theorem FrameLE.mono {b c : Body L X} {d d' } (h : b.FrameLE c d) (hle : d ≤ d') :
    b.FrameLE c d' :=
  fun Y _ _ f s hs => (h f s hs).trans <| add_le_add le_rfl hle

theorem FrameLE.add_left {b c } {d } (h : b.FrameLE c d) (a : Body L X) :
    (a+b).FrameLE (a+c) d := by
  intro Y _ _ f s hs
  simpa  [ add_assoc] using h _ _ <| hs.add_right _

theorem FrameLE.add_right {b c } {d } (h : b.FrameLE c d) (a : Body L X) :
    (b+a).FrameLE (c+a) d := by
  rw [add_comm b,add_comm c]
  exact h.add_left a

theorem FrameLE.add {b c b' c' : Body L X} {d d' } (h : b.FrameLE c d) (k : b'.FrameLE c' d') :
    (b+b').FrameLE (c+c') <| d+d' := (h.add_right _).trans <| k.add_left _
theorem FrameLE.comap {b c : Body L X} {d } (h : b.FrameLE c d) (f : Y → X) :
    (b.comap f).FrameLE (c.comap f) d := by
  intro Z _ _ g s hs
  simpa   using h _ s hs

/-- A formal interpolation. `Slide t b₀ b₁ bm` implies
`price(bm) ≤ (1-t) price(b₀) + t price(b₁)` when `0 ≤ t ≤ 1`.
One can move legs together and charge diagonal penalties interpolating
log-affinely in norm while doing so. -/
inductive Slide {L } (t : ℝ) : {X : Type} → Body .. → Body .. → Body L X → Prop 
  | refl {X : Type} (b : Body L X) : Slide t b b b
  | add {X : Type} {b c e b' c' e' : Body L X} (h : Slide t b c e) (k : Slide t b' c' e') :
      Slide t (b+b') (c+c') <| e+e'
  | comap {X Y : Type} {b c e } (h : Slide t b c e) (f : Y → X) :
      Slide t (b.comap f) (c.comap f) <| e.comap f
  | shift {X : Type} {b c e : Body L X} (h : Slide t b c e) a p :
      Slide t (b.shift a) (c.shift p) <| e.shift <| (1-t) • a + t • p
  | leg {X I } [Finite I] {M₀ M₁ Mm : Leg ..} (f : I → X → L.K)
      (c₀ c₁ cm : I → L.K) a p
      (n₀ : ∀ i, c₀ i ≠ 0) (n₁ : ∀ i, c₁ i ≠ 0) (nm : ∀ i, cm i ≠ 0)
      (g₀ : M₀.Gen fun i x => c₀ i * f i x) (g₁ : M₁.Gen fun i x => c₁ i * f i x)
      (gm : Mm.Gen fun i x => cm i * f i x)
      (h : ∀ i, Real.log (L.av <| cm i) =
        (1-t) * Real.log (L.av <| c₀ i) + t * Real.log (L.av <| c₁ i)) :
      Slide t (M₀.atSite a) (M₁.atSite p) <| Mm.atSite <| (1-t) • a + t • p

theorem slide_tap [Finite X] t (f : X → Y) a p :
    Slide t (tap L a f) (tap L p f) <| tap L ((1-t) • a + t • p) f := by
  simpa using (Slide.refl  <| tap L 0 f).shift ..

theorem slide_sum {I } {t } s {b c e : I → Body L X}
    (h : ∀ i ∈ s, Slide t (b i) (c i) <| e i) :
    Slide t (∑ i ∈ s, b i) (∑ i ∈ s, c i) <| ∑ i ∈ s, e i := by
  induction s using Finset.induction_on with
  | empty => exact .refl _
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (h i <| by simp).add <| ih fun j hj => by
      apply h j
      simp [hj]

/-- Restrict a product power to words in `s`. -/
def batch (b : Body L X) {n } (s : Finset <| Fin n → X) : Body L s :=
  ∑ i , b.comap fun x => x.val i
end Body
end

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {K X I : Type}
theorem Fam.Sim.tpi [Fintype I] [CommRing K] {R } {t u : I → Fam K X}
    (h : ∀ i, (t i).Sim R <| u i) : (Fam.tpi t).Sim R <| Fam.tpi u := by
  let (i : I) := Fintype.ofFinite (t i).idx
  simp only [sim_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a i (p : (Fam.tpi t).idx × (Fam.tpi u).idx) := (p.1 i, p.2 i)
  have ha i : ((Fam.tpi t).lay.prod (Fam.tpi u).lay).Local
      ((t i).lay.prod _) <| a i := fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  use fun p => ∏ i, f i (a i p), Layout.pure_prod fun i _ => (hf i).1.pull <| ha i
  intro x y
  simp only [Fam.tpi, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a,
    SubmonoidClass.coe_finsetProd]

theorem Body.gen_sum {L } [Fintype I] {b : I → Body L X} {t }
    (h : ∀ i, (b i).Gen <| t i) : (∑ i, b i).Gen <| Fam.tpi t := by
  induction he : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl  =>
      simp
      apply zero_gen.reindex ⟨fun _ i => isEmptyElim i, fun _ => (), fun _ => rfl,
          fun _ => funext isEmptyElim⟩
      exact fun _ _ _ => ⟨fun _ => isEmptyElim, fun _ => trivial⟩
      exact fun _ _ => (Fintype.prod_empty ..).symm
    | inr hn =>
      let i := Classical.choice hn
      rw [Fintype.sum_eq_add_sum_subtype_ne ..]
      let t' := (t i).tmul <| Fam.tpi fun j : {j // j ≠ i} => t j
      have hs : (Fam.tpi t).Sim L.int t' ∧ t'.Sim L.int (Fam.tpi t)
      apply Fam.sim_equiv <| Equiv.piSplitAt ..
      intro a p q
      use fun h => ⟨h i, fun j => h j⟩
      intro h j
      by_cases e : j = i
      subst j; exact h.1
      exact h.2 ⟨j,e⟩
      exact fun x p => Fintype.prod_eq_mul_prod_subtype_ne ..
      exact ((h i).add <| ih _ (he ▸ Fintype.card_subtype_lt  <| not_not.mpr rfl)
        (I := {j // j ≠ i})   (fun j => h j) rfl).change hs.2 hs.1

/-- Restrict a power to words in `s`. -/
abbrev Fam.batch [CommMonoid K] (t : Fam K X) {n } (s : Finset <| Fin n → X) : Fam K s :=
  Fam.tpi fun i => t.comap fun x => x.val i
theorem Body.Gen.batch {L } {b : Body L X} {t } (h : b.Gen t)
    {n } (s : Finset <| Fin n → X) : (b.batch s).Gen <| t.batch s :=
  Body.gen_sum fun _ => h.comap _

namespace Fam
variable [CommSemiring K] [Finite X] {V : View Plane X}
theorem total_view_tmul_encode t (h : V.Separates) x j :
    ((view K V).tmul t).total (V.encode x, j) = t.coeff x j := by
  let := Fintype.ofFinite X
  simp [total_apply, view, tmul, basis, h.injective.eq_iff]

variable {n : ℕ}
theorem total_batch_encode t (h : V.Separates) {s }
    w (hw : w ∈ s) (j : Fin n → t.idx) :
    (((view K V).tmul t).batch s).total (fun i => (V.encode <| w i, j i)) =
      ∏ i, t.coeff (w i) (j i) := by
  rw [total_apply, Finset.sum_eq_single ⟨w,hw⟩]
  simp
  intro v _ hv
  obtain ⟨i, hi⟩ := (by
    by_contra! k
    exact hv <| Subtype.ext <| funext fun i => h.injective <| k i : ∃ i, V.encode _ ≠ V.encode _)
  dsimp  
  apply Finset.prod_eq_zero <| Finset.mem_univ i
  rw [ite_eq_right hi, zero_mul]
  simp

theorem total_batch_ne t {s } (j : Fin n → V.Space × t.idx)
    (hj : (((view K V).tmul t).batch s).total j ≠ 0) : ∃ w ∈ s, ∀ i, V.encode (w i) = (j i).1 := by
  contrapose! hj
  rw [total_apply]
  apply Finset.sum_eq_zero
  intro v _
  obtain ⟨i, hi⟩ := hj v.val v.2
  dsimp  
  apply Finset.prod_eq_zero <| Finset.mem_univ i
  rw [ite_eq_right hi, zero_mul]

variable {K' : Type} [CommSemiring K']
theorem total_view_tmul_map t (φ : K →+* K') (j : V.Space × t.idx) :
    ((view ..).tmul <| t.mapCoeff φ).total j =
      φ (((view ..).tmul t).total j) := by
  let := Fintype.ofFinite X
  simp [total_apply, view, tmul, basis, mapCoeff, apply_ite φ]

theorem total_batch_map t (φ : K →+* K') s
    (j : Fin n → V.Space × t.idx) :
    (((view ..).tmul <| t.mapCoeff φ).batch s).total j =
      φ ((((view ..).tmul t).batch s).total j) := by
  simp [total_apply, batch, tpi, comap, view, tmul, basis, mapCoeff, apply_ite φ]
end Fam
end OAI.NumberTheory.Beal.Cone
end

noncomputable section

namespace OAI.NumberTheory.Beal.Cone
open Body OAI.NumberTheory.ExtendedRiemannHypothesis Filter
open scoped Classical Topology
/-- The only abstract law is convexity along slides. The other ordinary
pricing laws follow directly from the price model. -/
class Costs  where
  ord_slide {L } {X } [Finite X] {t } {b₀ b₁ bm : Body L X}
    (h : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1) :
    bm.ord ≤ (1-t) * b₀.ord + t * b₁.ord

/-- Convex function bounded above far right. -/
theorem antitone_of_convex_bdd {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hb : atTop.IsBoundedUnder (· ≤ ·) f) : Antitone f := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | h
  rfl
  obtain ⟨M,hM⟩ := hb
  have hq  := by
    apply ge_of_tendsto <| tendsto_const_nhds (x := M - f y).div_atTop <|
      tendsto_atTop_add_const_right _ _ tendsto_id
    filter_upwards [hM, eventually_gt_atTop y] with z hz hyz
    exact (hf.slope_mono_adjacent trivial trivial h hyz).trans <|
      div_le_div_of_nonneg_right (sub_le_sub_right hz _) <| sub_nonneg.mpr hyz.le
  rwa [div_le_iff₀ <| sub_pos.mpr h, zero_mul, sub_nonpos] at hq

variable {X Y : Type} [Finite X]
theorem Body.taps_eq_sum L s (f : X → Y) :
    taps L s f = ∑ a ∈ s, tap L a f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.sum_insert h, ← Finset.singleton_union, taps_union, taps_singleton, ih]

theorem Rows.view_backs L (R : Rows X) r :
    view L (R.backs r) =
      ∑ i, ∑ a ∈ (R.tag i).rear, tap L (r • a) fun x => R.equiv x i := by
  rw [backs, ← map_view, view_join, sum_map]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Body.taps, Body.taps_eq_sum, sum_map]
  simp

variable {L : PriceModel}
theorem Body.slide_backed (b : Body L X) R t x y :
    Slide t (b.backed R x) (b.backed R y) <| b.backed R <| (1-t)*x + t*y := by
  simp only [backed, Rows.view_backs]
  refine .add (.refl _) <| slide_sum _ fun i _ => slide_sum _ fun a _ => ?_
  simp_all [add_smul, mul_smul, slide_tap]

theorem Body.stage_convex [Costs] (b : Body L X) R :
    ConvexOn ℝ Set.univ fun r => (b.backed R r).ord - r * R.base := by
  use convex_univ
  intro x _ y _ s t hs ht he
  have hst : s = 1-t
  linarith  
  subst s
  apply (sub_le_sub_right (Costs.ord_slide (b.slide_backed ..)
    ⟨ht,by linarith  ⟩) _).trans
  apply le_of_eq
  ring

variable [Nonempty X] {b c : Body L X}
theorem Body.FrameLE.stage {d } (h : b.FrameLE c d) R r :
    (b.backed R r).ord ≤ (c.backed R r).ord + d := by
  simpa  [backed, add_comm _] using h id _ <| sep_view <| R.backs_separates r
end OAI.NumberTheory.Beal.Cone
