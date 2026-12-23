-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchDecoder

/-!
# Signed generation on a cut

We use a dissociation argument to produce a small set of
representative inputs generating slices with signed coefficients.
This avoids basis arguments or explicit transition formulas for
interval contractions.

Specifically, consider a cut where the integer target is a sum of
separable pieces of bounded bit length. Slice relations can be tested
componentwise by testing *one* coordinate per piece, giving a
bounded-size summary vector. We take a maximal dissociated subset of
these vectors, working modulo a power of two chosen large enough;
its size is bounded in terms of the number of pieces and the bit
bound.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
theorem dissociated_size {A : Type} [AddCommGroup A] [Fintype A]
    («u» : Finset A) : AddDissociated T «u» F Set A → eK u.card ≤ Fintype.card A := by
  intro hu
  rw [← Finset.card_powerset, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective _
    names t s e Subtype.ext <| hu F Finset.mem_powerset.mp t.property
      F Finset.mem_powerset.mp s.property e

theorem signed_family {«X» «T» : Type} [Fintype «X»] [Fintype «T»] (φ : «X» → «T» → ℤ) {b d } :
    (R x t |φ x t| ≤ eK b) → B B b d 2 * Fintype.card «T» ≤ eK d → ∃ (I: Type) (_: Fintype I) (rep :
    I → «X»),
      Fintype.card I ≤ eK d ∧
      Q x ∃ c : I → ℤ, (Q i |c i| ≤ 1) ∧
        Q t φ x t = S i φ F rep i t * c i := by
  intro hb hT
  classical
  let m := eK  B B b d  2
  let f x t : ZMod m := φ x t
  obtain ⟨s,hs,hc,h⟩ :=
    Finset.exists_subset_addSpan_card_le_of_forall_addDissociated
      (s := Finset.univ.image f)  names «u» _ hu by
        have h := dissociated_size «u» hu
        simp at h
        rw [← pow_mul, pow_le_pow_iff_right₀ <| by decide] at h
        exact h.trans hT
  choose rep _ e using fun i : s => Finset.mem_image.mp <| hs i.property
  have hc' : Fintype.card s ≤ eK d
  simpa
  use s, inferInstance, rep, hc'
  intro x
  obtain ⟨c,hsign,eq⟩ := Finset.mem_addSpan.mp <| h <| Finset.mem_image_of_mem f <| Finset.mem_univ
    x
  have hsign' (i : s) : |c i| ≤ 1
  rcases hsign i with h|h|h <;> simp [h]
  use (c ·), hsign'
  intro t
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, sub_eq_zero]
  change f .. = S i f F rep i t * c i
  rw [← eq, ← s.sum_attach, Finset.sum_apply]
  apply Finset.sum_congr rfl
  simp [Pi.smul_apply, zsmul_eq_mul, e, mul_comm]
  refine abs_sub .. |>.trans_lt <| (add_le_add Res hb
    <| Finset.abs_sum_le_sum_abs .. |>.trans (by
    refine (Finset.sum_le_sum (g := k eK b) μ i _ J).trans J
    simpa   using X mul_le_of_le_one_right F abs_nonneg _ F hsign' i trans <| hb ..
    rw [Finset.sum_const]
    apply mul_le_mul_of_nonneg_right
    exact_mod_cast hc'
    positivity : S i |φ F rep i t * c i| ≤ eK d * eK b)).trans_lt J
  simp  [m, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  nlinarith only [show OVal eK b by positivity, one_le_pow₀ (n := d) <| show 1 ≤ 2 by decide]

variable {«w» s : ℕ}
theorem spanned_of_decomp {τ b d l} {«T»: Type} [Fintype «T»] (piece: «T» → Bdy «w» s → ℤ): (Q x τ x
    = S t piece t x) → (R t x |piece t x| ≤ eK b) → (∀ t x y, piece t W splice l x y * piece t
    W splice l y x =
      piece t x * piece t y) → B B b d  2 * Fintype.card «T» ≤ eK d → Spanned τ d l := by
  intro sum bound rect hT
  classical
  let p t := if h : E x piece t x ≠ 0 then h.choose else default
  let φ x t := piece t <| splice l x <| p t
  obtain ⟨I,_,rep,hI,h⟩ := signed_family φ (μ _ _ bound ..) hT
  apply spanned_of_small_family rep hI
  intro x
  obtain ⟨c,hc,eq⟩ := h x
  use c, hc
  intro z
  simp only [sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hz : E a piece t a ≠ 0
  have factor y :
      piece t W splice l y z * piece t F p t =
        φ y t * piece t W splice l F p t z
  rw [← rect]
  congr 2 <;> funext <;> simp +contextual [splice]
  apply mul_right_cancel₀ (by simpa  [p, dite_eq_left hz] using hz.choose_spec : piece t F p t ≠ 0)
  rw [factor, eq, Finset.sum_mul, Finset.sum_mul]
  grind
  push Not at hz
  simp [hz]

/-! ## Interval trees of cheap cuts

This is the elementary polygon triangulation idea (see also the
November release's `PlanarPatchTriangulation`); no explicit
triangulation is needed.
-/

section
variable (chord : ℕ → ℕ → Prop)
def Noncrossing :=
  ∀ a i b j, a < i → i < b → b < j → chord a b → chord i j → False

/-- The chord (a,b) can coexist with all selected chords. -/
def Allowed (a b : ℕ)  :=
  R i j chord i j → ¬ (a < i ∧ i < b ∧ b < j) ∧ ¬ (i < a ∧ a < j ∧ j < b)
end

variable {chord : ℕ → ℕ → Prop} {a b : ℕ}

/-- Boundary list over [a,b). -/
def interval (s a b : ℕ) : List <| Fin s := List.ofFn id |>.take b |>.drop a
theorem mem_interval i : i ∈ interval s a b ↔ a ≤ i.val ∧ i.val < b := by
  simp only [interval, List.mem_drop_iff_getElem, List.getElem_take, List.getElem_ofFn,
    id_eq, Fin.ext_iff, List.length_take, List.length_ofFn]
  constructor
  rintro ⟨j,h,e⟩; omega
  intro
  use i.val-a
  constructor
  omega
  omega

theorem thin_noncrossing {τ : Bdy «w» s → ℤ} {d N } : Noncrossing chord → OVal s → s ≤ N →
    (R i j chord i j → j < N) → (R a b Allowed chord a b → Spanned τ d W interval s a b) →
    Thin τ d F List.ofFn id :=
  by
  intro hplan hs hsN hc hspan
  suffices ∀ n a b, a < s → a < b → b-a ≤ n → Allowed chord a b →
      Thin τ d W interval s a b by
    simpa  [ (by
      rw [interval, List.drop_zero, List.take_of_length_le <| by simpa] : interval .. = List.ofFn
        id)] using this N 0 N hs (by omega) (by omega) names i j hij by have := hc i j hij; omega
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro a b ha hab hlen h
    have span := hspan a b h
    by_cases hspl : u a < b
    obtain ⟨m,ham,hmb,hL,hR⟩ : E m a < m ∧ m < b ∧ Allowed chord a m ∧ Allowed chord m b
    classical
    let «P» m := m = u a ∨ chord a m
    let m := Nat.findGreatest «P» <| b-1
    have ham : a < m := Nat.le_findGreatest (by omega) <| .inl rfl
    have hl : Allowed chord a m
    intro i j hij
    rcases (Nat.findGreatest_spec (by omega) <| .inl rfl : «P» m) with e|e
    omega
    use fun receipt x y z => hplan _ _ _ _ x y z e hij,fun receipt x y z => hplan _ _ _ _ x y z
        hij e
    refine ⟨m,ham,by
      have : m ≤ b-1 := Nat.findGreatest_le _
      omega,hl,names i j hij J⟩
    have hab' := h i j hij
    have hl' := hl i j hij
    constructor
    omega
    intro hc
    have : i = a
    omega
    subst i
    exact Nat.not_le_of_gt hc.2.1 <| Nat.le_findGreatest (by omega) <| .inr hij
    have h₁ := ih a m ha ham (by omega) hL
    have he := List.drop_take_append_drop F (List.ofFn <| @id <| Fin s).take b a <| m-a
    rw [List.take_drop, Nat.add_sub_of_le ham.le, List.take_take, min_eq_left hmb.le] at he
    rw [show interval .. = interval .. ++ interval .. from he.symm] at span ⊢
    by_cases hm : m < s
    apply h₁.fork (ih m b hm hmb (by omega) hR) _ span
    intro
    grind [mem_interval]
    rwa [(List.eq_nil_iff_forall_not_mem.mpr <| by
      intro ; rw [mem_interval]; omega : interval s m b = []), List.append_nil]
    obtain ⟨«k»,hk⟩ := List.length_eq_one_iff.mp (by
      grind [interval, List.length_drop, List.length_take, List.length_ofFn] : (interval s a
        b).length = 1)
    rw [hk] at span ⊢
    exact Thin.leaf _ span

/-- With the full boundary alphabet as representatives, every cut is allowed. -/
theorem thin_wide (τ : Bdy «w» s → ℤ) (hs : OVal s) : Thin τ M M 2 «w»  s <| List.ofFn id := by
  classical
  refine thin_noncrossing (chord := μ _ _ False) (by simp [Noncrossing]) hs
    le_rfl (by simp) names _ _ _ J
  apply spanned_of_small_family id card_bdy.le
  intro x
  use (if · = x then 1 else 0)
  constructor
  intro y
  by_cases h : y=x <;> simp [h]
  simp

/-!
## Polygon webs

A polygon is a partition function model with local state and strands
between sites (chords carry labels). This is where we will uncross
chords to straighten a patch.

We don't explicitly index local state at every site. Instead our
finite state spaces have a mix operation along every cut, analogous
to how at a cut we splice boundary inputs. Locality of endpoint
readouts, and multiplicativity of the kernel weight, are expressed
entirely via mixing.
-/

open Crossing
abbrev Slice := ℕ → Bool
structure Space where
  el : Type
  [finite : Fintype el]
  mix : Slice → el → el → el
  mix_mix «S» x y : mix «S» W mix «S» x y W mix «S» y x = x
attribute [instance] Space.finite
def Space.prod («X» Y : Space) : Space where
  el := X.el × Y.el
  mix «S» x y := (X.mix «S» x.1 y.1, Y.mix «S» x.2 y.2)
  mix_mix _ _ _ := by simp [Space.mix_mix]

def Space.atom α [Fintype α] (i : ℕ) : Space where
  el := α
  mix «S» x y := if «S» i then x else y
  mix_mix _ _ _ := by split <;> rfl

def Space.family {«V» : Type} (pos : «V» → ℕ) (α : «V» → Type) [Fintype <| Q v α v] : Space where
  el := Q v α v
  mix «S» x y v := if «S» <| pos v then x v else y v
  mix_mix _ _ _ := by funext; beta_reduce; split <;> rfl

variable {«X» : Space} {α β : Type}
def «Local» (i : ℕ) (f : X.el → α)  := ∀ «S» x y, f W X.mix «S» x y = if «S» i then f x else f y
def SeparableAt («S» : Slice) (g : X.el → ℤ)  :=
  R x y g W X.mix «S» x y * g W X.mix «S» y x = g x * g y
def Separable (g : X.el → ℤ)  := Q «S» SeparableAt «S» g
section
variable {i } {f : X.el → α}
lemma Local.post (hf : «Local» i f) (p : α → β) :
    «Local» i (p <| f ·) := by
  intro «S» x y
  beta_reduce; rw [hf]; split <;> rfl
lemma Local.pair {g : X.el → β} : «Local» i f → «Local» i g → «Local» i ν x (f x, g x) :=
  by
  intro hf hg «S» x y
  beta_reduce; rw [hf,hg]; split <;> rfl
end
lemma Local.separable {i } {g : X.el → ℤ} : «Local» i g → Separable g := by
  intro h «S» x y
  rw [h,h]; split; rfl; exact mul_comm ..
lemma Separable.mul {g t : X.el → ℤ} : Separable g → Separable t → Separable ν x g x * t x :=
  by
  intro h «k» «S» x y
  rw [mul_mul_mul_comm,h,«k»,mul_mul_mul_comm]

/-- Sorted edge. -/
@[ext] structure Edge N where
  src : ℕ
  tgt : ℕ
  le : src ≤ tgt
  lt : tgt < N

variable {N : ℕ}
def Edge.code (e : Edge N) : Fin N × Fin N := (mk _ e.le.trans_lt e.lt, .«mk» _ e.lt)
theorem Edge.inj : Function.Injective <| @Edge.code N := by
  intro
  simpa [Edge.code, Edge.ext_iff]

instance : Fintype <| Edge N := Fintype.ofInjective _ Edge.inj
theorem card_edge : Fintype.card F Edge N ≤ N*N := by
  simpa using Fintype.card_le_of_injective _ <| @Edge.inj N

def Edge.cuts («S» : Slice) (e : Edge N)  := «S» e.src != «S» e.tgt
structure Strand («X» : Space) (e : Edge N) where
  d : ℕ
  a : X.el → Label d
  b : X.el → Label d
  la : «Local» e.src a
  lb : «Local» e.tgt b

variable {e : Edge N}
def Strand.Ok (s : Strand «X» e) (x : X.el)  := s.a x = s.b x
def pack a b : Label a × Label b ≃ Label B a b :=
  by
  apply Fintype.equivOfCardEq
  simp [Label,pow_add]

/-- Web puts a strand (possibly width zero) on every edge. -/
structure Web N «X» where
  strand : (e : Edge N) → Strand «X» e

namespace Web
variable («W» : Web N «X»)
def d e := W.strand e |>.d
def Ok (x : X.el)  := Q e W.strand e |>.Ok x
def cost (f : Edge N → ℕ)  := S e W.d e * f e
theorem zero : ∃ «W» : Web N «X», (Q x W.Ok x) ∧ Q f W.cost f = 0 := by
  let «W»: Web N «X»:= ⟨k ⟨0,Function.const _ default,Function.const _ default,names _ _ _
      ite_self .. |>.symm,
      names _ _ _ ite_self .. |>.symm⟩⟩
  use «W», μ _ _ rfl
  simp [«W»,cost,d]

theorem change_strand t :
    ∃ «V» : Web .., V.strand e = t ∧ ∀ p ≠ e , V.strand p = W.strand p := by
  classical
  use ⟨Function.update W.strand e t⟩, Function.update_self e .., μ _ hp Function.update_of_ne
    hp ..

theorem change_effect {«V» : Web ..} (rest : ∀ p ≠ e , V.strand p = W.strand p)
    {«k» } (hd : V V.strand e d = V W.strand e d + «k») {«P» : X.el → Prop}
    (hok : Q x V V.strand e Ok x ↔ V W.strand e Ok x ∧ «P» x) :
    (Q x V.Ok x ↔ W.Ok x ∧ «P» x) ∧ Q f V.cost f = W.cost f + «k» * f e := by
  classical
  constructor
  intro x
  have eq p : V V.strand p Ok x ↔ V W.strand p Ok x ∧ (p = e → «P» x)
  by_cases hp : p = e
  subst p; simpa using hok x
  simp [rest ..,hp]
  simp  [Ok, eq, forall_and, forall_eq]
  have eq p : V.d p = W.d p + if p = e then «k» else 0
  grind [d]
  simp [cost, eq, add_mul, Finset.sum_add_distrib]

theorem add (t : Strand «X» e) :
    ∃ «V» : Web .., (Q x V.Ok x ↔ W.Ok x ∧ t.Ok x) ∧
      Q f V.cost f = W.cost f + t.d * f e := by
  let s := W.strand e
  obtain ⟨«V»,h,rest⟩ := W.change_strand
    ⟨_, _, _, s.la.pair t.la |>.post <| pack .., s.lb.pair t.lb |>.post <| pack ..⟩
  use «V»
  apply W.change_effect rest
  rw [h]
  rw [h]; simp [Strand.Ok, s]

theorem split {«k» } : «k» ≤ W.d e → ∃ (a b : X.el → Label «k») («V» : Web ..),
      «Local» e.src a ∧ «Local» e.tgt b ∧
      (∀ p ≠ e , V.d p = W.d p) ∧
      (Q x W.Ok x ↔ V.Ok x ∧ a x = b x) ∧
      Q f W.cost f = V.cost f + «k» * f e := by
  have auxLemma (s : Strand «X» e) {«k» } (hk : «k» ≤ s.d) :
    ∃ (a b : X.el → Label «k») (t : Strand «X» e),
      «Local» e.src a ∧ «Local» e.tgt b ∧ s.d = t.d + «k» ∧
      Q x s.Ok x ↔ t.Ok x ∧ a x = b x
  let f : Label s.d ≃ Label C s.d «k» × Label «k»
  apply Fintype.equivOfCardEq
  simp [Label, ← pow_add, hk]
  refine ⟨_, _, .«mk» _ _ _ (s.la.post (f · |>.1)) <| s.lb.post (f · |>.1),
    s.la.post (f · |>.2), s.lb.post (f · |>.2),
    Nat.sub_add_cancel hk |>.symm, ν x J⟩
  exact f.injective.eq_iff.symm.trans Prod.ext_iff
  intro hd
  obtain ⟨a,b,t,ha,hb,h,hok⟩ := auxLemma F W.strand e hd
  obtain ⟨«V»,rfl,rest⟩ := W.change_strand t
  exact ⟨a,b,«V»,ha,hb,μ p hp congrArg Strand.d <| rest p hp,
    V.change_effect (μ p hp rest p hp |>.symm) h hok⟩

/-- Read off the labels on all strands crossing the cut. -/
abbrev Tag «S» := (p : {e : Edge N // e.cuts «S»}) → Label <| W.d p

variable («S»)
open Classical in
theorem card_tag :
    Fintype.card F W.Tag «S» =
    2 ^ S e if Edge.cuts «S» e then W.d e else 0 := by
  rw [Fintype.card_pi]
  simp only [Label, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) W.d |>.symm

def tag : X.el → W.Tag «S» := μ x p W.strand p |>.a x

variable {«S»}
/-- Restricted to a fixed tag, admissibility is closed under mixing. -/
theorem rect {t x y} : W.Ok x ∧ W.tag «S» x = t → W.Ok y ∧ W.tag «S» y = t → W.Ok W X.mix «S» x y
    ∧ W.tag «S» W X.mix «S» x y = t :=
  by
  intro hx hy
  constructor
  intro e
  rw [Strand.Ok, W.strand e |>.la, W.strand e |>.lb, ← hx.1 e, ← hy.1 e]
  by_cases h : «S» e.src = «S» e.tgt
  rw [h]
  have eq : V W.strand e a x = V W.strand e a y := congrFun F hx.2.trans hy.2.symm mk e by simpa
    [Edge.cuts]
  simp [eq]
  funext p
  rw [tag, W.strand p |>.la]
  split <;> first | exact congrFun hx.2 p | exact congrFun hy.2 p

/-- Fat strand at width k. -/
def Fat («k» a b : ℕ)  := E e e.src = a ∧ e.tgt = b ∧ «k» ≤ W.d e
end Web

/-- Incidence weight for load (loops count twice). -/
def inc (i : ℕ) (e : Edge N)  := (if i = e.src then 1 else 0) + if i = e.tgt then 1 else 0
def band (a b : ℕ) : Slice := ν i decide <| a ≤ i ∧ i < b

/-- Energy per bit on a strand. -/
def potential (e : Edge N)  := C e.tgt e.src * C N C e.tgt e.src

lemma energy_le («W» : Web N «X») {d } (h : Q i W.cost F inc i ≤ d) :
    W.cost potential ≤ N*N*M d M N N := by
  suffices Q e W.d e * potential e ≤ d * M N N by
    apply (Finset.sum_le_sum μ e _ this e).trans
    simpa  using Nat.mul_le_mul_right _ card_edge
  intro e
  apply Nat.mul_le_mul _ <| Nat.mul_le_mul (Nat.sub_le .. |>.trans e.lt.le) <| Nat.sub_le ..
  calc
    W.d e ≤ W.d e * inc .. :=
      Nat.le_mul_of_pos_right _ <| by unfold inc; rw [ite_eq_left rfl]; omega
    _ ≤ W.cost _ :=
      Finset.single_le_sum (f := (W.d · * inc ..))
        (μ _ _ Nat.zero_le _) <| Finset.mem_univ _
    _ ≤ d := h _

def terminal («w» s : ℕ)  := Space.family (@Fin.val s) k Msg «w»
abbrev Joint «w» s «X» := terminal «w» s |>.prod «X»

/-- Polygon with N sites and s terminals. -/
structure Polygon N «w» s where
  Ω : Space
  web : Web N <| Joint «w» s Ω
  g : (Joint «w» s Ω).el → ℤ
  sep : Separable g

namespace Polygon
variable {«w» s : ℕ} («P» : Polygon N «w» s)
abbrev All := Joint «w» s P.Ω

open Classical in
def part (q : P.All.el → Prop) (x : Bdy «w» s)  := S y if q (x,y) then P.g (x,y) else 0
def eval := P.part P.web.Ok

structure Small «C»  where
  card : Fintype.card P.Ω.el ≤ eK  M «C» «w»
  weight : Q z |P.g z| ≤ eK  M «C» «w»
  load : Q i P.web.cost F inc i ≤ 32*«w»

def energy := P.web.cost potential

variable {«P»} {«C» : ℕ}
variable (h : P.Small «C»)
include h
theorem Small.sum_bound q x :
    |P.part q x| ≤ eK  M M 2 «C»  «w» := by
  refine Finset.abs_sum_le_sum_abs .. |>.trans <|
    (Finset.sum_le_sum (g := k eK  M «C» «w») μ _ _ J).trans J
  split
  exact h.weight _
  apply pow_nonneg
  decide
  rw [Finset.sum_const, two_mul, add_mul, pow_add]
  apply mul_le_mul_of_nonneg_right _ <| pow_nonneg (by decide) _
  exact_mod_cast h.card

theorem Small.eval_bound x : |P.eval x| ≤ eK  M M 2 «C»  «w» := h.sum_bound ..

/-- With no fat crossings a polygon has a narrow decoder. -/
theorem Small.thin {«k» } : N*N*«k» ≤ «w» → OVal s → s ≤ N → 2*«C»*«w» + 100*«w» + 2
    ≤ eK  M 35 «w» → w Noncrossing P.web.Fat «k» → Thin P.eval M 100 «w» F List.ofFn id :=
  by
  have auxLemma (h : P.Small «C»)
    {a b «k»}: N*N*«k» ≤ «w» → Allowed F P.web.Fat «k» a b → 2*«C»*«w» + 100*«w» + 2 ≤ eK M 35 «w» →
        Spanned P.eval M 100 «w» W interval s a b
  have auxLemma {«S» } q (h : R x y q x → q y → q W P.All.mix «S» x y) :
    SeparableAt («X» := terminal ..) «S» <| P.part q
  classical
  have rect x y : q _ ∧ q _ ↔ q x ∧ q y :=
    ⟨fun mk a b => by simpa [Space.mix_mix] using And.intro (h _ _ a b) <| h _ _ b a,
      fun mk a b => ⟨h _ _ a b, h _ _ b a⟩⟩
  intro x x'
  let σ (p : P.Ω.el × P.Ω.el) := (P.Ω.mix «S» p.1 p.2, P.Ω.mix «S» p.2 p.1)
  unfold part
  symm
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv <| (by
    rintro ⟨⟩
    simp [σ, Space.mix_mix] : Function.Involutive σ).toPerm σ
  intro p
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
  exact if_congr (rect ..).symm (P.sep ..).symm rfl
  intro hk hall hsave
  classical
  let «S» := band a b
  let good t z := P.web.Ok z ∧ P.web.tag «S» z = t
  have sp x y : splice W interval s a b x y = X terminal «w» s mix «S» x y
  funext i
  change (if _ then _ else _) = if «S» i.val then x i else y i
  simp [mem_interval, «S», band]
  refine spanned_of_decomp (P.part <| good ·) J (ν t h.sum_bound _) J J
  intro x
  unfold  part
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : P.web.Ok (x,y) <;> simp [good,hy]
  intro t x y
  simpa [sp] using auxLemma _ (μ _ _ P.web.rect) ..
  apply Nat.mul_le_mul hsave (by
    rw [Web.card_tag]
    have hLocal : S e (if Edge.cuts G band a b e then P.web.d e else 0)
      ≤ P.web.cost F inc a + P.web.cost F inc b + N*N*«k»
    suffices Q e (if Edge.cuts .. then P.web.d e else 0)
        ≤ P.web.d e * inc .. + P.web.d e * inc .. + «k» by
      apply (Finset.sum_le_sum μ e _ this e).trans
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const]
      exact Nat.add_le_add_left G Nat.mul_le_mul_right _ card_edge _
    intro e
    split
    rename_i hcut
    by_cases hd : «k» ≤ P.web.d e
    have hall := hall _ _ ⟨e,rfl,rfl,hd⟩
    have he := e.le
    simp [Edge.cuts, band] at hcut
    grind [inc]
    omega
    exact Nat.zero_le _
    apply Nat.pow_le_pow_right _ <| hLocal.trans ..
    decide
    have := h.load a
    have := h.load b
    omega : Fintype.card _ ≤ eK  M 65 «w») |>.trans
  rw [← pow_add, ← add_mul]
  intro hk hs hsN hsave hplan
  apply thin_noncrossing hplan hs hsN _ names _ _ ha auxLemma h hk ha hsave
  rintro _ _ ⟨e,rfl,rfl,_⟩
  exact e.lt
