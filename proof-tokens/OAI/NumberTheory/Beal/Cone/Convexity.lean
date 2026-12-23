-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.AtSite
import OAI.NumberTheory.Beal.Cone.Environment
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
variable {L} {«X» Y «Z» : Type} [Finite «X»]
  {b c : Body L «X»} {«V» : View Plane «X»} {f : «X» → Y}
section
variable (b : Body L «X»)
/-- `b` carries taps jointly determining `f`. -/
def Encodes (f : «X» → Y)  :=
  E «V» b + view L «V» ≤ b ∧
    R x x' (Q a V.rel a x x') → f x = f x'

def Sep := b.Encodes id
end
section
variable {g : «X» → «Z»}
theorem Encodes.mono : b.Encodes f → (R x x' f x = f x' → g x = g x') → b.Encodes g :=
  by
  rintro ⟨«V»,hb,hV⟩ hf
  use «V», hb, names x y «k» hf x y <| hV x y «k»

theorem Encodes.add_right (h : b.Encodes f) c : b+c |>.Encodes f := by
  obtain ⟨«V»,hb,hV⟩ := h
  use «V»
  constructor
  rw [add_right_comm]; exact add_le_add hb le_rfl
  assumption

theorem Encodes.add_left (h : b.Encodes f) c : c+b |>.Encodes f := by
  rw [add_comm]; exact h.add_right c

theorem Encodes.pair : b.Encodes f → b.Encodes g → b.Encodes ν x (f x, g x) := by
  rintro ⟨«V»,hb,hV⟩ ⟨«W»,hc,hW⟩
  refine ⟨«V» ⊔ «W», J, names x y r Prod.ext (hV x y (r · |>.1)) <| hW x y (r · |>.2)⟩
  rw [view_sup, ← add_assoc]
  exact add_le_add hb le_rfl |>.trans hc
end

theorem Encodes.map (h : b.Encodes f) p : b.map p |>.Encodes f := by
  obtain ⟨«V»,hb,hV⟩ := h
  use V.map p
  constructor
  simpa using map_mono hb p
  exact names x y r hV x y (r _ · rfl)

theorem encodes_pi {I : Type} [Finite I] {Y : I → Type} {f : «X» → Q i Y i}
    (h : Q i b.Encodes (f · i)) : b.Encodes f := by
  choose «V» hb hV using h
  refine receipt F .join «V» J names x y r funext ν i hV i x y ν a r ..
  let := Fintype.ofFinite I
  rw [view_join]
  generalize T Finset.univ F Finset I = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    simpa  [Finset.sum_insert h, ← add_assoc] using add_le_add F hb i le_rfl |>.trans ih

theorem Sep.add_right (h : b.Sep) c : b+c |>.Sep := Encodes.add_right h c
theorem Sep.add_left (h : b.Sep) c : c+b |>.Sep := Encodes.add_left h c
section
variable [Finite Y]
theorem Sep.encodes_comap (h : b.Sep) (r : Y → «X») : b.comap r |>.Encodes r :=
  (by
  obtain ⟨«V»,hb,hV⟩ := h
  use V.comap r
  constructor
  simpa using comap_mono hb r
  exact μ _ _ hV _ _ : b.comap r |>.Encodes <| id ∘ r)
theorem Sep.comap (h : b.Sep) {r : Y → «X»} (hr : Function.Injective r) :
    b.comap r |>.Sep := h.encodes_comap r |>.mono names _ _ e hr e
theorem Sep.map (h : b.Sep) p : b.map p |>.Sep := Encodes.map h p
theorem Sep.shift (h : b.Sep) a : b.shift a |>.Sep := h.map _
theorem Sep.prod {c : Body L Y} (h : b.Sep) («k» : c.Sep) :
    b.comap Prod.fst + c.comap Prod.snd |>.Sep :=
  h.encodes_comap Prod.fst |>.add_right _ |>.pair <| k.encodes_comap Prod.snd |>.add_left _
end

theorem sep_pi {I } [Fintype I] {Y : I → Type} [Q i Finite <| Y i]
    {b : Q i Body L _} (h : Q i b i |>.Sep) :
    (S i V b i comap fun x : Q i Y i => x i).Sep := by
  apply encodes_pi
  intro i
  rw [← Finset.add_sum_erase _ _ <| Finset.mem_univ i]
  exact h i |>.encodes_comap _ |>.add_right _

theorem sep_view (h : V.Separates) : view L «V» |>.Sep :=
    receipt «V» (view_add_self .. |>.le) names _ _ e h e

@[simp] theorem sep_tap a: tap L a (id: «X» → «X») |>.Sep:= receipt _
    (view_add_self .. |>.le) names _ _ «k» «k» a rfl

theorem sep_taps {«S» } (h : S.Nonempty) : taps L «S» (id : «X» → «X») |>.Sep :=
  receipt _ (view_add_self .. |>.le) names _ _ «k» «k» _ h.choose_spec
end OAI.NumberTheory.Beal.Cone.Body

namespace OAI.NumberTheory.Beal.Cone
section
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Classical
variable {L «X» Y}
/-! ### Backs -/

/-- Rear chain on one side. Up to reflection this is the path from (0,-1),
straight towards (1,0), then continuing vertically. We cut it off at
the ray of temperature zero for slope `s`, and use the vertices. -/
def Sector.rearSide (sign s : ℝ) : Finset Plane :=
  let x := (1 + max s 0)⁻¹
  { !₂[sign * x, x - 1], !₂[sign * x, -s * x] }

def Sector.rear (I : Sector)  :=
  insert (up <| -1) <| Sector.rearSide 1 I.hi ∪ Sector.rearSide (-1) (-I.lo)

section
variable («R» : Rows «X»)
/-- The rear taps at scale `r`. -/
def Rows.backs (r : ℝ)  :=
  (View.join ν i View.copies V R.tag i rear (R.equiv · i)).map (r • ·)
theorem Rows.backs_has r: R.backs r |>.Has (up <| -r) id:= names x y «k» R.equiv.injective
    <| funext ν i «k» _ (by rw [← up_mul]; simp: r • up _ = up _) i <|
    Finset.mem_insert_self ..

theorem Rows.backs_separates r : R.backs r |>.Separates :=
  names _ _ h R.backs_has r <| h _

/-- Ordinary width budget for backs and origin taps at scale one. -/
def Rows.base :=
  S i Flat.width G insert 0 V R.tag i rear * Real.log w Nat.card R.α i

/-- Translation cost. -/
def Rows.drift (a : Plane)  := S i V R.tag i dot a * Real.log w Nat.card R.α i
end
def Env.drift (A : Env «X») (a : Plane)  := A.rows.drift a

namespace Body
/-- Ordinary price of the total. Intended with sep, nonempty finite assignments. -/
def ord (b : Body L «X»)  := L.price.real b.out.lay b.out.total

section
variable [Finite «X»] (b : Body L «X»)
/-- Add backs. -/
def backed («R» : Rows «X») (r : ℝ)  := b + view L F R.backs r
theorem sep_backed «R» r : b.backed «R» r |>.Sep :=
  V sep_view F R.backs_separates r add_left b

/-- Cone price. Dummy off separated bodies and nonempty assignments. -/
def cost (A : Env «X»)  :=
  limUnder atTop ν r X b.backed A.rows r ord - r * A.rows.base
end

/-- Adding `b` costs at most `d` more than adding `c`, universally in
ordinary-price contexts with separation. Implies a corresponding
statement for cone prices (even when separation uses added bodies,
since with backs assignment taps are automatic). -/
def FrameLE (b c : Body L «X») (d : ℝ)  :=
  ∀ ⦃Y ⦄ [Finite Y] [Nonempty Y] f (s : Body L Y), s.Sep →
    (s + b.comap f).ord ≤ (s + c.comap f).ord + d

theorem FrameLE.trans {b c e : Body L «X»} {d d' } : b.FrameLE c d → c.FrameLE e d' → b.FrameLE e
    B d d' :=
  by
  intro h «k» Y _ _ f s hs
  rw [add_comm d, ← add_assoc]
  exact h f s hs |>.trans <| add_le_add W «k» f s hs le_rfl

section
variable {b c : Body L «X»}
theorem FrameLE.mono {d d' } : b.FrameLE c d → d ≤ d' → b.FrameLE c d' :=
  fun h hle Y _ _ f s hs => h f s hs |>.trans <| add_le_add le_rfl hle

theorem FrameLE.add_left {b c d } (h : b.FrameLE c d) (a : Body L «X») :
    a+b |>.FrameLE B a c d := by
  intro Y _ _ f s hs
  simpa  [ add_assoc] using h _ _ <| hs.add_right _

theorem FrameLE.add_right {b c d } (h : b.FrameLE c d) (a : Body L «X») :
    b+a |>.FrameLE B c a d := by
  rw [add_comm b,add_comm c]
  exact h.add_left a

theorem FrameLE.add {b c b' c' : Body L «X»} {d d' } (h : b.FrameLE c d) («k» : b'.FrameLE c' d') :
    b+b' |>.FrameLE B c c' <| d+d' := h.add_right _ |>.trans <| k.add_left _
theorem FrameLE.comap {d } (h : b.FrameLE c d) (f : Y → «X») :
    b.comap f |>.FrameLE F c.comap f d := by
  intro «Z» _ _ g s hs
  simpa   using h _ s hs
end

/-- A formal interpolation. `Slide t b₀ b₁ bm` implies
`price(bm) ≤ (1-t) price(b₀) + t price(b₁)` when `0 ≤ t ≤ 1`.
One can move legs together and charge diagonal penalties interpolating
log-affinely in norm while doing so. -/
inductive Slide {L } (t : ℝ) : {«X» : Type} → Body .. → Body .. → Body L «X» → Prop
  | refl {«X» : Type} (b : Body L «X») : Slide t b b b
  | add {«X» : Type} {b c e b' c' e' : Body L «X»} (h : Slide t b c e) («k» : Slide t b' c' e') :
      Slide t B b b' B c c' <| e+e'
  | comap {«X» Y : Type} {b c e } (h : Slide t b c e) (f : Y → «X») :
      Slide t F b.comap f F c.comap f <| e.comap f
  | shift {«X» : Type} {b c e : Body L «X»} (h : Slide t b c e) a p :
      Slide t F b.shift a F c.shift p <| e.shift <| C 1 t • a + t • p
  | leg {«X» I } [Finite I] {M₀ M₁ Mm : Leg ..} (f : I → «X» → L.K)
      (c₀ c₁ cm : I → L.K) a p
      (n₀ : Q i c₀ i ≠ 0) (n₁ : Q i c₁ i ≠ 0) (nm : Q i cm i ≠ 0)
      (g₀ : M₀.Gen μ i x c₀ i * f i x) (g₁ : M₁.Gen μ i x c₁ i * f i x)
      (gm : Mm.Gen μ i x cm i * f i x)
      (h : Q i Real.log w L.av cm i =
        C 1 t * Real.log w L.av c₀ i + t * Real.log w L.av c₁ i) :
      Slide t F M₀.atSite a F M₁.atSite p <| Mm.atSite <| C 1 t • a + t • p

theorem slide_tap [Finite «X»] t (f : «X» → Y) a p :
    Slide t W tap L a f W tap L p f <| tap L (C 1 t • a + t • p) f := by
  simpa using (Slide.refl  <| tap L 0 f).shift ..

theorem slide_sum {I t } s {b c e : I → Body L «X»}
    (h : Local i s Slide t F b i F c i <| e i) :
    Slide t (∑ i ∈ s, b i) (∑ i ∈ s, c i) <| ∑ i ∈ s, e i := by
  induction s using Finset.induction_on with
  | empty => exact .refl _
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (h i <| by simp).add <| ih μ j hj by
      apply h j
      simp [hj]

/-- Restrict a product power to words in `s`. -/
def batch (b : Body L «X») {n } (s : Finset <| Fin n → «X») : Body L s :=
  S i b.comap ν x x.val i
end Body
end

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {K «X» I}
theorem Fam.Sim.tpi [Fintype I] [CommRing K] {«R» } {t «u» : I → Fam K «X»}
    (h : Q i t i |>.Sim «R» <| «u» i) : Fam.tpi t |>.Sim «R» <| Fam.tpi «u» := by
  let (i : I) := Fintype.ofFinite V t i idx
  simp only [sim_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let localVal := Fam.tpi «u»
  let a i (p : V Fam.tpi t idx × localVal.idx) := (p.1 i, p.2 i)
  have ha i : Fam.tpi t |>.lay.prod localVal.lay |>.«Local»
      (t i |>.lay.prod _) <| a i := fun _ _ _ h => mk F h.1 i h.2 i
  use ν p ∏ i, f i G a i p, Layout.pure_prod μ i _ (hf i).1.pull <| ha i
  intro x y
  simp only [Fam.tpi, (hf · |>.2), Fintype.prod_sum, Finset.prod_mul_distrib, a,
    SubmonoidClass.coe_finsetProd]

theorem Body.gen_sum {L } [Fintype I] {b : I → Body L «X»} {t }
    (h : Q i b i |>.Gen <| t i) : S i b i |>.Gen <| Fam.tpi t := by
  induction he : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl  =>
      simp
      apply zero_gen.reindex ⟨μ _ i isEmptyElim i, k (), Function.const _ rfl,
          k funext isEmptyElim⟩
      exact names _ _ _ mk G Function.const _ isEmptyElim Function.const _ trivial
      exact μ _ _ Fintype.prod_empty .. |>.symm
    | inr hn =>
      let i := Classical.choice hn
      rw [Fintype.sum_eq_add_sum_subtype_ne ..]
      let localVal' := {j // j ≠ i}
      let t' := t i |>.tmul <| Fam.tpi fun j : localVal' => t j
      let localVal := Fam.tpi t
      have hs : localVal.Sim L.int t' ∧ t'.Sim L.int localVal
      apply Fam.sim_equiv <| Equiv.piSplitAt ..
      intro a p q
      use ν h ⟨h i, (h ·)⟩
      intro h j
      by_cases e : j = i
      subst j; exact h.1
      exact h.2 mk j e
      exact μ x p Fintype.prod_eq_mul_prod_subtype_ne ..
      exact (h i |>.add <| ih _ (he ▸ Fintype.card_subtype_lt  <| not_not.mpr rfl)
        (I := localVal')   (h ·) rfl).change hs.2 hs.1

/-- Restrict a power to words in `s`. -/
abbrev Fam.batch [CommMonoid K] (t : Fam K «X») {n } (s : Finset <| Fin n → «X») : Fam K s :=
  Fam.tpi ν i t.comap ν x x.val i
theorem Body.Gen.batch {L } {b : Body L «X»} {t } (h : b.Gen t)
    {n } (s : Finset <| Fin n → «X») : b.batch s |>.Gen <| t.batch s :=
  Body.gen_sum k h.comap _

namespace Fam
variable [CommSemiring K] [Finite «X»] {«V» : View Plane «X»}
theorem total_view_tmul_encode t (h : V.Separates) x j :
    (view K «V» |>.tmul t).total (V.encode x, j) = t.coeff x j := by
  let := Fintype.ofFinite «X»
  simp [total_apply, view, tmul, basis, h.injective.eq_iff]

variable {n}
theorem total_batch_encode t (h : V.Separates) {s }
    «w» (hw : «w» ∈ s) (j : Fin n → t.idx) :
    (view K «V» |>.tmul t |>.batch s).total (ν i (V.encode <| «w» i, j i)) =
      ∏ i, t.coeff F «w» i F j i := by
  rw [total_apply, Finset.sum_eq_single mk «w» hw]
  simp
  intro v _ hv
  obtain ⟨i, hi⟩ := (by
    by_contra! «k»
    exact hv <| Subtype.ext <| funext (h.injective <| «k» ·) : E i V.encode _ ≠ V.encode _)
  dsimp
  apply Finset.prod_eq_zero <| Finset.mem_univ i
  rw [ite_eq_right hi, zero_mul]
  simp

theorem total_batch_ne t {s } (j : Fin n → V.Space × t.idx) :
    (view K «V» |>.tmul t |>.batch s).total j ≠ 0 → ∃ «w» ∈ s, Q i V.encode F «w» i = (j i).1 :=
  by
  intro hj
  contrapose! hj
  rw [total_apply]
  apply Finset.sum_eq_zero
  intro v _
  obtain ⟨i, hi⟩ := hj v.val v.2
  dsimp
  apply Finset.prod_eq_zero <| Finset.mem_univ i
  rw [ite_eq_right hi, zero_mul]

variable {K'} [CommSemiring K']
variable (t) (φ : K →+* K')
theorem total_view_tmul_map (j : V.Space × t.idx) :
    (view .. |>.tmul <| t.mapCoeff φ).total j =
      φ (view .. |>.tmul t |>.total j) := by
  let := Fintype.ofFinite «X»
  simp [total_apply, view, tmul, basis, mapCoeff, apply_ite φ]

theorem total_batch_map s
    (j : Fin n → V.Space × t.idx) :
    V (view .. |>.tmul <| t.mapCoeff φ).batch s total j =
      φ (view .. |>.tmul t |>.batch s |>.total j) := by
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
  ord_slide {L «X» } [Finite «X»] {t } {b₀ b₁ bm : Body L «X»}
    : Slide t b₀ b₁ bm → t ∈ Set.Icc 0 1 → bm.ord ≤ C 1 t * b₀.ord + t * b₁.ord

/-- Convex function bounded above far right. -/
theorem antitone_of_convex_bdd {f : ℝ → ℝ} : ConvexOn ℝ Set.univ f → atTop.IsBoundedUnder (·
    ≤ ·) f → Antitone f :=
  by
  intro hf hb x y hxy
  rcases hxy.eq_or_lt with rfl | h
  rfl
  obtain ⟨«M»,hM⟩ := hb
  have hq  := by
    apply ge_of_tendsto <| tendsto_const_nhds (x := «M» - f y).div_atTop <|
      tendsto_atTop_add_const_right _ _ tendsto_id
    filter_upwards [hM, eventually_gt_atTop y] with z hz hyz
    exact hf.slope_mono_adjacent trivial trivial h hyz |>.trans <|
      div_le_div_of_nonneg_right G sub_le_sub_right hz _ <| sub_nonneg.mpr hyz.le
  rwa [div_le_iff₀ <| sub_pos.mpr h, zero_mul, sub_nonpos] at hq

variable {«X» Y} [Finite «X»]
theorem Body.taps_eq_sum L s (f : «X» → Y) :
    taps L s f = ∑ a ∈ s, tap L a f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.sum_insert h, ← Finset.singleton_union, taps_union, taps_singleton, ih]

theorem Rows.view_backs L («R» : Rows «X») r :
    view L F R.backs r =
      S i ∑ a ∈ V R.tag i rear, tap L (r • a) (R.equiv · i) := by
  rw [backs, ← map_view, view_join, sum_map]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Body.taps, Body.taps_eq_sum, sum_map]
  simp

variable {L}

theorem Body.stage_convex [Costs] (b : Body L «X») «R» :
    ConvexOn ℝ Set.univ ν r X b.backed «R» r ord - r * R.base := by
  use convex_univ
  intro x _ y _ s t hs ht he
  have hst : s = 1-t
  linarith
  subst s
  apply sub_le_sub_right (Costs.ord_slide (by
    simp only [backed, Rows.view_backs]
    refine .add F .refl _ <| slide_sum _ μ i _ slide_sum _ μ a _ J
    simp_all [add_smul, mul_smul, slide_tap] : Slide t G b.backed «R» x G b.backed «R» y
        <| b.backed «R» <| C 1 t*x + t*y)
    mk ht by linarith) _ |>.trans
  apply le_of_eq
  ring

variable [Nonempty «X»] {b c : Body L «X»}
theorem Body.FrameLE.stage {d } (h : b.FrameLE c d) «R» r :
    X b.backed «R» r ord ≤ X c.backed «R» r ord + d := by
  simpa  [backed, add_comm _] using h id _ <| sep_view <| R.backs_separates r
