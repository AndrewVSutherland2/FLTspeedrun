module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchDecoder

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Basic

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

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

private theorem dissociated_size {A : Type} [AddCommGroup A] [Fintype A]
    (u : Finset A) (hu : AddDissociated (u : Set A)) : 2^u.card ≤ Fintype.card A := by
  rw [← Finset.card_powerset, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun t => ∑ x ∈ t.val, x)
    (fun t s e => Subtype.ext (hu (Finset.mem_powerset.mp t.property)
      (Finset.mem_powerset.mp s.property) e))

theorem signed_family {X T : Type} [Fintype X] [Fintype T] (φ : X → T → ℤ) {b d : ℕ}
    (hb : ∀ x t, |φ x t| ≤ 2^b) (hT : (b+d+2) * Fintype.card T ≤ 2^d) :
    ∃ (I : Type) (_ : Fintype I) (rep : I → X),
      Fintype.card I ≤ 2^d ∧
      ∀ x, ∃ c : I → ℤ, (∀ i, |c i| ≤ 1) ∧
        ∀ t, φ x t = ∑ i, φ (rep i) t * c i := by
  classical
  -- Reduce modulo a power of two so the dissociated-set estimate
  -- applies. The final absolute bound lifts the relation back to ℤ.
  let m := 2^(b+d+2)
  have : NeZero m := ⟨(Nat.two_pow_pos _).ne'⟩
  let f (x) (t) : ZMod m := φ x t
  obtain ⟨s,hs,hc,h⟩ :=
    Finset.exists_subset_addSpan_card_le_of_forall_addDissociated
      (s := Finset.univ.image f) (d := 2^d) fun u _ hu => by
        have h := dissociated_size u hu
        rw [Fintype.card_fun, ZMod.card] at h
        change 2^u.card ≤ (2^(b+d+2)) ^ Fintype.card T at h
        rw [← pow_mul, pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))] at h
        exact h.trans hT
  choose rep _ e using fun i : s => Finset.mem_image.mp (hs i.property)
  have hc' : Fintype.card s ≤ 2^d := by simpa
  refine ⟨s, inferInstance, rep, hc', fun x => ?_⟩
  obtain ⟨c,hsign,eq⟩ := Finset.mem_addSpan.mp <| h (Finset.mem_image_of_mem f (Finset.mem_univ x))
  have hsign' (i : s) : |c i| ≤ 1 := by rcases hsign i with h|h|h <;> simp [h]
  refine ⟨fun i => c i, hsign', fun t => ?_⟩
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd (m := m)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, sub_eq_zero]
    change f x t = ∑ i : s, f (rep i) t * c i
    rw [← eq, ← s.sum_attach, Finset.sum_apply]
    apply Finset.sum_congr rfl
    simp [Pi.smul_apply, zsmul_eq_mul, e, mul_comm]
  · have hsum : ∑ i : s, |φ (rep i) t * c i| ≤ 2^d * (2:ℤ)^b := by
      refine (Finset.sum_le_sum (g := fun _ => (2:ℤ)^b) (fun i _ => ?_)).trans ?_
      · simpa only [abs_mul] using (mul_le_of_le_one_right (abs_nonneg _) (hsign' i)).trans (hb ..)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)
    refine (abs_sub ..).trans_lt <| (add_le_add (hb x t)
      ((Finset.abs_sum_le_sum_abs ..).trans hsum)).trans_lt ?_
    -- Both summands are bounded by 2^(b+d). Doubling leaves a spare bit.
    simp only [m, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_comm ((2:ℤ)^d), ← pow_add]
    have hi : (2:ℤ)^b ≤ 2^(b+d) := pow_le_pow_right₀ (by decide) (Nat.le_add_right ..)
    refine (add_le_add hi le_rfl).trans_lt ?_
    rw [← mul_two, ← pow_succ]
    exact pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)

variable {w s : ℕ}

theorem spanned_of_decomp {τ : Bdy w s → ℤ} {b d : ℕ}
    {l : List (Fin s)} {T : Type} [Fintype T] (piece : T → Bdy w s → ℤ)
    (sum : ∀ x, τ x = ∑ t, piece t x) (bound : ∀ t x, |piece t x| ≤ 2^b)
    (rect : ∀ t x y, piece t (splice l x y) * piece t (splice l y x) =
      piece t x * piece t y)
    (hT : (b+d+2) * Fintype.card T ≤ 2^d) : Spanned τ d l := by
  classical
  let p (t) := if h : ∃ x, piece t x ≠ 0 then h.choose else default
  let φ x t := piece t (splice l x (p t))
  obtain ⟨I,_,rep,hI,h⟩ := signed_family φ (fun _ _ => bound ..) hT
  refine spanned_of_small_family rep hI fun x => ?_
  obtain ⟨c,hc,eq⟩ := h x
  refine ⟨c,hc,fun z => ?_⟩
  simp only [sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hz : ∃ a, piece t a ≠ 0
  · have hp : piece t (p t) ≠ 0 := by simpa only [p, dite_eq_left hz] using hz.choose_spec
    -- Expand at one nonzero entry, then cancel it without introducing fractions.
    have factor (y) :
        piece t (splice l y z) * piece t (p t) =
          φ y t * piece t (splice l (p t) z) := by
      rw [← rect]
      unfold φ
      congr 2 <;> funext <;> simp +contextual [splice]
    apply mul_right_cancel₀ hp
    rw [factor, eq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← factor, mul_right_comm _ (piece t (p t))]
  · push Not at hz
    simp [hz]

/-! ## Interval trees of cheap cuts

This is the elementary polygon triangulation idea (see also the
November release's `PlanarPatchTriangulation`); no explicit
triangulation is needed.
-/

def Noncrossing (chord : ℕ → ℕ → Prop) : Prop :=
  ∀ a i b j, a < i → i < b → b < j → chord a b → chord i j → False

/-- The chord (a,b) can coexist with all selected chords. -/
def Allowed (chord : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ i j, chord i j → (¬ (a < i ∧ i < b ∧ b < j)) ∧ (¬ (i < a ∧ a < j ∧ j < b))

variable {chord : ℕ → ℕ → Prop} {a b : ℕ}

theorem Allowed.split (h : Allowed chord a b) (hplan : Noncrossing chord) (hab : a+1 < b) :
    ∃ m, a < m ∧ m < b ∧ Allowed chord a m ∧ Allowed chord m b := by
  classical
  let P (m) := m = a+1 ∨ chord a m
  let m := Nat.findGreatest P (b-1)
  -- A chord to the furthest possible endpoint protects the left
  -- interval. If no chord starts at a, cut off the single site a.
  have base : a+1 ≤ b-1 := Nat.le_pred_of_lt hab
  have ham : a < m := Nat.le_findGreatest base (show P (a+1) from .inl rfl)
  have hmb : m < b :=
    lt_of_le_of_lt (Nat.findGreatest_le _) (Nat.pred_lt (Nat.ne_of_gt (Nat.zero_lt_of_lt hab)))
  have hm : P m := Nat.findGreatest_spec base (show P (a+1) from .inl rfl)
  have hl : Allowed chord a m := by
    intro i j hij
    rcases hm with e|e
    · rw [e]
      exact ⟨fun ⟨x,y,_⟩ => y.not_ge x, fun ⟨_,y,z⟩ => z.not_ge y⟩
    · exact ⟨fun ⟨x,y,z⟩ => hplan _ _ _ _ x y z e hij, fun ⟨x,y,z⟩ => hplan _ _ _ _ x y z hij e⟩
  refine ⟨m,ham,hmb,hl,fun i j hij => ?_⟩
  have hab' := h i j hij
  have hl' := hl i j hij
  refine ⟨fun ⟨x,y,z⟩ => hab'.1 ⟨ham.trans x,y,z⟩, fun ⟨x,y,z⟩ => ?_⟩
  -- A crossing from the left would have to start exactly at a. Its
  -- other endpoint would then contradict the maximality of m.
  rcases lt_trichotomy i a with e | e | e
  · exact hab'.2 ⟨e,ham.trans y,z⟩
  · subst i
    exact y.not_ge (Nat.le_findGreatest (Nat.le_pred_of_lt z) (show P j from .inr hij))
  · exact hl'.1 ⟨e,x,y⟩

/-- Boundary list over [a,b). -/
def interval (s a b : ℕ) : List (Fin s) := ((List.ofFn id).take b).drop a

theorem mem_interval (i : Fin s) : i ∈ interval s a b ↔ a ≤ i.val ∧ i.val < b := by
  simp only [interval, List.mem_drop_iff_getElem, List.getElem_take, List.getElem_ofFn,
    id_eq, Fin.ext_iff, List.length_take, List.length_ofFn]
  constructor
  · rintro ⟨j,h,e⟩
    rw [← e, Nat.add_comm]
    exact ⟨Nat.le_add_left .., lt_of_lt_of_le h (min_le_left ..)⟩
  · intro h
    refine ⟨i.val-a, ?_, Nat.add_sub_of_le h.1⟩
    rw [Nat.sub_add_cancel h.1]
    exact lt_min h.2 i.isLt

theorem thin_noncrossing {τ : Bdy w s → ℤ} {d N : ℕ}
    (hplan : Noncrossing chord) (hs : 0 < s) (hsN : s ≤ N) (hc : ∀ i j, chord i j → j < N)
    (hspan : ∀ a b, Allowed chord a b → Spanned τ d (interval s a b)) :
    Thin τ d (List.ofFn id) := by
  suffices ∀ n a b, a < s → a < b → b-a ≤ n → Allowed chord a b →
      Thin τ d (interval s a b) by
    have hall : Allowed chord 0 N := fun i j hij =>
      ⟨fun ⟨_,_,x⟩ => (hc i j hij).not_gt x, fun ⟨x,_⟩ => x.not_ge (Nat.zero_le _)⟩
    have he : interval s 0 N = List.ofFn id := by
      rw [interval, List.drop_zero, List.take_of_length_le (by simpa)]
    simpa only [← he] using this N 0 N hs (hs.trans_le hsN) (Nat.sub_le ..) hall
  intro n
  induction n with
  | zero =>
    intro a b _ hab hlen
    exact False.elim ((Nat.sub_pos_of_lt hab).not_ge hlen)
  | succ n ih =>
    intro a b ha hab hlen h
    have span := hspan a b h
    by_cases hspl : a+1 < b
    · obtain ⟨m,ham,hmb,hL,hR⟩ := h.split hplan hspl
      have left := Nat.sub_lt_sub_right ham.le hmb
      have right := Nat.sub_lt_sub_left hab ham
      have h₁ := ih a m ha ham (Nat.le_of_lt_succ (left.trans_le hlen)) hL
      have he := List.drop_take_append_drop ((List.ofFn (@id (Fin s))).take b) a (m-a)
      rw [List.take_drop, Nat.add_sub_of_le ham.le, List.take_take, min_eq_left hmb.le] at he
      rw [show interval s a b = interval s a m ++ interval s m b from he.symm] at span ⊢
      by_cases hm : m < s
      · refine h₁.fork (ih m b hm hmb (Nat.le_of_lt_succ (right.trans_le hlen)) hR) ?_ span
        · intro i h₁ h₂
          exact ((mem_interval i).mp h₁).2.not_ge ((mem_interval i).mp h₂).1
      · have : interval s m b = [] := List.eq_nil_iff_forall_not_mem.mpr (by
          intro i hi
          exact hm (((mem_interval i).mp hi).1.trans_lt i.isLt))
        rwa [this, List.append_nil]
    · have hone : (interval s a b).length = 1 := by
        rw [interval, List.length_drop, List.length_take, List.length_ofFn,
          Nat.le_antisymm (le_of_not_gt hspl) hab, min_eq_left ha, Nat.add_sub_cancel_left]
      obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp hone
      rw [hk] at span ⊢
      exact Thin.leaf _ span

/-- With the full boundary alphabet as representatives, every cut is allowed. -/
theorem thin_wide (τ : Bdy w s → ℤ) (hs : 0 < s) : Thin τ (2*w*s) (List.ofFn id) := by
  classical
  refine thin_noncrossing (chord := fun _ _ => False) (by simp [Noncrossing]) hs
    le_rfl (by simp) (fun _ _ _ => ?_)
  exact spanned_of_small_family id card_bdy.le fun x =>
    ⟨fun y => if y = x then 1 else 0, fun y => by by_cases h : y=x <;> simp [h],
     fun z => by simp⟩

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
  mix_mix S x y : mix S (mix S x y) (mix S y x) = x

attribute [instance] Space.finite

def Space.prod (X Y : Space) : Space where
  el := X.el × Y.el
  mix S x y := (X.mix S x.1 y.1, Y.mix S x.2 y.2)
  mix_mix _ _ _ := by simp [Space.mix_mix]

def Space.atom (α : Type) [Fintype α] (i : ℕ) : Space where
  el := α
  mix S x y := if S i then x else y
  mix_mix _ _ _ := by split <;> rfl

def Space.family {V : Type} (pos : V → ℕ) (α : V → Type) [Fintype (∀ v, α v)] : Space where
  el := ∀ v, α v
  mix S x y v := if S (pos v) then x v else y v
  mix_mix _ _ _ := by funext; beta_reduce; split <;> rfl

variable {X : Space} {α β : Type}

def Local (i : ℕ) (f : X.el → α) : Prop := ∀ S x y, f (X.mix S x y) = if S i then f x else f y

def SeparableAt (S : Slice) (g : X.el → ℤ) : Prop :=
  ∀ x y, g (X.mix S x y) * g (X.mix S y x) = g x * g y

def Separable (g : X.el → ℤ) : Prop := ∀ S, SeparableAt S g

lemma Local.post {i : ℕ} {f : X.el → α} (hf : Local i f) (p : α → β) :
    Local i (fun x => p (f x)) := fun S x y => by beta_reduce; rw [hf, apply_ite p]

lemma Local.pair {i : ℕ} {f : X.el → α} {g : X.el → β} (hf : Local i f) (hg : Local i g) :
    Local i (fun x => (f x, g x)) :=
      fun S x y => by beta_reduce; rw [hf, hg, apply_ite₂ Prod.mk]

lemma Local.separable {i : ℕ} {g : X.el → ℤ} (h : Local i g) : Separable g :=
  fun S x y => by rw [h,h]; split; exact rfl; exact mul_comm ..

lemma Separable.mul {g t : X.el → ℤ} (h : Separable g) (k : Separable t) :
    Separable (fun x => g x * t x) := fun S x y => by rw [mul_mul_mul_comm,h,k,mul_mul_mul_comm]

/-- Sorted edge. -/
@[ext] structure Edge (N : ℕ) where
  src : ℕ
  tgt : ℕ
  le : src ≤ tgt
  lt : tgt < N

variable {N : ℕ}

def Edge.code (e : Edge N) : Fin N × Fin N := (⟨_, e.le.trans_lt e.lt⟩, ⟨_,e.lt⟩)

theorem Edge.inj : Function.Injective (@Edge.code N) := by
  intro e f h
  simpa [Edge.code, Edge.ext_iff] using h

instance : Fintype (Edge N) := Fintype.ofInjective _ Edge.inj

theorem card_edge : Fintype.card (Edge N) ≤ N*N := by
  simpa using Fintype.card_le_of_injective _ (@Edge.inj N)

def Edge.cuts (S : Slice) (e : Edge N) : Bool := S e.src != S e.tgt

structure Strand (X : Space) (e : Edge N) where
  d : ℕ
  a : X.el → Label d
  b : X.el → Label d
  la : Local e.src a
  lb : Local e.tgt b

variable {e : Edge N}

def Strand.Ok (s : Strand X e) (x : X.el) : Prop := s.a x = s.b x

def pack (a b : ℕ) : Label a × Label b ≃ Label (a+b) :=
  Fintype.equivOfCardEq (by simp [Label,pow_add])

lemma Strand.split (s : Strand X e) {k : ℕ} (hk : k ≤ s.d) :
    ∃ (a b : X.el → Label k) (t : Strand X e),
      Local e.src a ∧ Local e.tgt b ∧ s.d = t.d + k ∧
      ∀ x, s.Ok x ↔ t.Ok x ∧ a x = b x := by
  let f : Label s.d ≃ Label (s.d - k) × Label k :=
    Fintype.equivOfCardEq (by simp [Label, ← pow_add, hk])
  refine ⟨_, _, ⟨_, _, _, s.la.post (fun i => (f i).1), s.lb.post (fun i => (f i).1)⟩,
    s.la.post (fun i => (f i).2), s.lb.post (fun i => (f i).2),
    (Nat.sub_add_cancel hk).symm, fun x => ?_⟩
  exact f.injective.eq_iff.symm.trans Prod.ext_iff

/-- Web puts a strand (possibly width zero) on every edge. -/
structure Web (N : ℕ) (X : Space) where
  strand : (e : Edge N) → Strand X e

namespace Web
variable (W : Web N X)

def d (e : Edge N) := (W.strand e).d

def Ok (x : X.el) : Prop := ∀ e, (W.strand e).Ok x

def cost (f : Edge N → ℕ) : ℕ := ∑ e, W.d e * f e

theorem zero : ∃ W : Web N X, (∀ x, W.Ok x) ∧ ∀ f, W.cost f = 0 := by
  let W : Web N X := ⟨fun _ =>
    ⟨0, fun _ => default, fun _ => default, fun _ _ _ => (ite_self ..).symm,
      fun _ _ _ => (ite_self ..).symm⟩⟩
  exact ⟨W, fun _ _ => rfl, fun _ => by simp [W,cost,d]⟩

private theorem change_strand (t : Strand X e) :
    ∃ V : Web N X, V.strand e = t ∧ ∀ p, p ≠ e → V.strand p = W.strand p := by
  classical
  exact ⟨⟨Function.update W.strand e t⟩, Function.update_self e t W.strand,
    fun _ hp => Function.update_of_ne hp ..⟩

private theorem change_effect {V : Web N X} (rest : ∀ p, p ≠ e → V.strand p = W.strand p)
    {k : ℕ} (hd : (V.strand e).d = (W.strand e).d + k) {P : X.el → Prop}
    (hok : ∀ x, (V.strand e).Ok x ↔ (W.strand e).Ok x ∧ P x) :
    (∀ x, V.Ok x ↔ W.Ok x ∧ P x) ∧ (∀ f, V.cost f = W.cost f + k * f e) := by
  classical
  constructor
  · intro x
    have eq (p) : (V.strand p).Ok x ↔ (W.strand p).Ok x ∧ (p = e → P x) := by
      by_cases hp : p = e
      · subst p; simpa using hok x
      · simp [rest p hp,hp]
    simp only [Ok, eq, forall_and, forall_eq]
  · intro f
    have eq (p) : V.d p = W.d p + if p = e then k else 0 := by
      by_cases hp : p = e
      · subst p; simpa [d] using hd
      · simp [d, rest p hp, hp]
    simp [cost, eq, add_mul, Finset.sum_add_distrib]

theorem add (t : Strand X e) :
    ∃ V : Web N X, (∀ x, V.Ok x ↔ W.Ok x ∧ t.Ok x) ∧
      (∀ f, V.cost f = W.cost f + t.d * f e) := by
  let s := W.strand e
  obtain ⟨V,h,rest⟩ := W.change_strand
    ⟨_, _, _, (s.la.pair t.la).post (pack ..), (s.lb.pair t.lb).post (pack ..)⟩
  exact ⟨V, W.change_effect rest (by rw [h]) (by rw [h]; simp [Strand.Ok, s])⟩

theorem split {k : ℕ} (hd : k ≤ W.d e) :
    ∃ (a b : X.el → Label k) (V : Web N X),
      Local e.src a ∧ Local e.tgt b ∧
      (∀ p, p ≠ e → V.d p = W.d p) ∧
      (∀ x, W.Ok x ↔ V.Ok x ∧ a x = b x) ∧
      (∀ f, W.cost f = V.cost f + k * f e) := by
  obtain ⟨a,b,t,ha,hb,h,hok⟩ := (W.strand e).split hd
  obtain ⟨V,rfl,rest⟩ := W.change_strand t
  exact ⟨a,b,V,ha,hb,fun p hp => congrArg Strand.d (rest p hp),
    V.change_effect (fun p hp => (rest p hp).symm) h hok⟩

/-- Read off the labels on all strands crossing the cut. -/
abbrev Tag (S : Slice) := (p : {e : Edge N // e.cuts S}) → Label (W.d p)

variable (S : Slice)

open Classical in
theorem card_tag :
    Fintype.card (W.Tag S) =
    2 ^ ∑ e, (if Edge.cuts S e then W.d e else 0) := by
  rw [Fintype.card_pi]
  simp only [Label, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) W.d).symm

def tag (x : X.el) : W.Tag S := fun p => (W.strand p).a x

variable {S}

/-- Restricted to a fixed tag, admissibility is closed under mixing. -/
theorem rect {t : W.Tag S} {x y} (hx : W.Ok x ∧ W.tag S x = t) (hy : W.Ok y ∧ W.tag S y = t) :
    W.Ok (X.mix S x y) ∧ W.tag S (X.mix S x y) = t := by
  constructor
  · intro e
    rw [Strand.Ok, (W.strand e).la, (W.strand e).lb, ← hx.1 e, ← hy.1 e]
    by_cases h : S e.src = S e.tgt
    · rw [h]
    · have ht : e.cuts S := by simpa [Edge.cuts]
      have eq : (W.strand e).a x = (W.strand e).a y := congrFun (hx.2.trans hy.2.symm) ⟨e,ht⟩
      simp [eq]
  · funext p
    rw [tag, (W.strand p).la]
    split <;> first | exact congrFun hx.2 p | exact congrFun hy.2 p

/-- Fat strand at width k. -/
def Fat (k a b : ℕ) : Prop := ∃ e, e.src = a ∧ e.tgt = b ∧ k ≤ W.d e

end Web

/-- Incidence weight for load (loops count twice). -/
def inc (i : ℕ) (e : Edge N) : ℕ := (if i = e.src then 1 else 0) + (if i = e.tgt then 1 else 0)

def band (a b : ℕ) : Slice := fun i => decide (a ≤ i ∧ i < b)

/-- Energy per bit on a strand. -/
def potential (e : Edge N) : ℕ := (e.tgt - e.src) * (N - (e.tgt - e.src))

lemma thin_cut_bound (W : Web N X) {k a b : ℕ} (h : Allowed (W.Fat k) a b) :
    ∑ e, (if Edge.cuts (band a b) e then W.d e else 0)
    ≤ W.cost (inc a) + W.cost (inc b) + (N*N)*k := by
  suffices ∀ e, (if Edge.cuts (band a b) e then W.d e else 0)
      ≤ W.d e * inc a e + W.d e * inc b e + k by
    refine (Finset.sum_le_sum (fun e _ => this e)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, Finset.card_univ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ card_edge) _
  intro e
  rw [← mul_add]
  split
  · rename_i hcut
    by_cases hd : k ≤ W.d e
    · refine (Nat.le_mul_of_pos_right _ ?_).trans (Nat.le_add_right ..)
      have hall := h _ _ ⟨e,rfl,rfl,hd⟩
      have he := e.le
      simp only [Edge.cuts, bne_iff_ne, band, ne_eq, decide_eq_decide] at hcut
      by_contra hn
      have zero := Nat.eq_zero_of_le_zero (le_of_not_gt hn)
      simp [inc] at zero
      -- If neither endpoint meets a or b, entering and exiting the
      -- interval give the two crossings excluded by Allowed.
      apply hcut
      constructor
      · intro hs
        refine ⟨hs.1.trans he, ?_⟩
        by_contra! hb
        exact hall.1 ⟨lt_of_le_of_ne hs.1 zero.1.1, hs.2, lt_of_le_of_ne hb zero.2.2⟩
      · intro ht
        refine ⟨?_, he.trans_lt ht.2⟩
        by_contra! ha
        exact hall.2 ⟨ha, lt_of_le_of_ne ht.1 zero.1.2, ht.2⟩
    · exact (le_of_not_ge hd).trans (Nat.le_add_left ..)
  · exact Nat.zero_le _

lemma energy_le (W : Web N X) {d : ℕ} (h : ∀ i, W.cost (inc i) ≤ d) :
    W.cost potential ≤ (N*N)*(d*(N*N)) := by
  suffices ∀ e, W.d e * potential e ≤ d * (N*N) by
    refine (Finset.sum_le_sum (fun e _ => this e)).trans ?_
    simpa [Finset.sum_const, smul_eq_mul, Finset.card_univ] using Nat.mul_le_mul_right _ card_edge
  intro e
  refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ((Nat.sub_le ..).trans e.lt.le) (Nat.sub_le ..))
  calc
    W.d e ≤ W.d e * inc e.src e :=
      Nat.le_mul_of_pos_right _ (by unfold inc; rw [ite_eq_left rfl]; exact Nat.le_add_right ..)
    _ ≤ W.cost (inc e.src) :=
      Finset.single_le_sum (f := fun p => W.d p * inc e.src p)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    _ ≤ d := h _

def terminal (w s : ℕ) : Space := Space.family (@Fin.val s) (fun _ => Msg w)

abbrev Joint (w s : ℕ) (X : Space) := (terminal w s).prod X

/-- Polygon with N sites and s terminals. -/
structure Polygon (N w s : ℕ) where
  Ω : Space
  web : Web N (Joint w s Ω)
  g : (Joint w s Ω).el → ℤ
  sep : Separable g

namespace Polygon

variable {w s : ℕ} (P : Polygon N w s)

abbrev All := Joint w s P.Ω

open Classical in
def part (q : P.All.el → Prop) (x : Bdy w s) : ℤ := ∑ y : P.Ω.el, if q (x,y) then P.g (x,y) else 0

def eval := P.part P.web.Ok

/-- Restricting a separable product to a rectangle and summing internal states
still gives a separable product. -/
lemma part_rect {S : Slice} (q : P.All.el → Prop) (h : ∀ x y, q x → q y → q (P.All.mix S x y)) :
    SeparableAt (X := terminal w s) S (P.part q) := by
  classical
  let mix := P.All.mix S
  have rect (x y) : q (mix x y) ∧ q (mix y x) ↔ q x ∧ q y :=
    ⟨fun ⟨a,b⟩ => by simpa [mix, Space.mix_mix] using And.intro (h _ _ a b) (h _ _ b a),
      fun ⟨a,b⟩ => ⟨h _ _ a b, h _ _ b a⟩⟩
  intro x x'
  let σ (p : P.Ω.el × P.Ω.el) := (P.Ω.mix S p.1 p.2, P.Ω.mix S p.2 p.1)
  have hs : Function.Involutive σ := fun ⟨_,_⟩ => by simp [σ, Space.mix_mix]
  unfold part
  symm
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (hs.toPerm σ) _ _ (fun p => ?_)
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
  exact if_congr (rect (x',p.2) (x,p.1)).symm (P.sep S (x,p.1) (x',p.2)).symm rfl

structure Small (C : ℕ) : Prop where
  card : Fintype.card P.Ω.el ≤ 2^(C*w)
  weight : ∀ z, |P.g z| ≤ 2^(C*w)
  load : ∀ i, P.web.cost (inc i) ≤ 32*w

def energy := P.web.cost potential

variable {P} {C : ℕ}

theorem Small.sum_bound (h : P.Small C) (q : P.All.el → Prop) (x : Bdy w s) :
    |P.part q x| ≤ 2^((2*C)*w) := by
  refine (Finset.abs_sum_le_sum_abs ..).trans <|
    (Finset.sum_le_sum (g := fun _ => (2:ℤ)^(C*w)) (fun _ _ => ?_)).trans ?_
  · split
    · exact h.weight _
    · rw [abs_zero]; exact pow_nonneg (by decide) _
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, two_mul, add_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card) (pow_nonneg (by decide) _)

theorem Small.eval_bound (h : P.Small C) (x : Bdy w s) : |P.eval x| ≤ 2^((2*C)*w) := h.sum_bound _ x

theorem Small.interval_span (h : P.Small C)
    {a b k : ℕ} (hk : (N*N)*k ≤ w) (hall : Allowed (P.web.Fat k) a b)
    (hsave : (2*C)*w + 100*w + 2 ≤ 2^(35*w)) : Spanned P.eval (100*w) (interval s a b) := by
  classical
  let S := band a b
  let good (t : P.web.Tag S) z := P.web.Ok z ∧ P.web.tag S z = t
  have sp (x y : Bdy w s) : splice (interval s a b) x y = (terminal w s).mix S x y := by
    funext i
    change (if _ then _ else _) = if S i.val then x i else y i
    simp [mem_interval, S, band]
  refine spanned_of_decomp (fun t => P.part (good t)) ?_ (fun t => h.sum_bound _) ?_ ?_
  · intro x
    unfold eval part
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : P.web.Ok (x,y) <;> simp [good,hy]
  · intro t x y
    simpa [sp,sp] using P.part_rect (S := S) (good t) (fun _ _ => P.web.rect) x y
  · have ht : Fintype.card (P.web.Tag S) ≤ 2^(65*w) := by
      rw [Web.card_tag]
      refine Nat.pow_le_pow_right (by decide) ((thin_cut_bound _ hall).trans ?_)
      calc
        _ ≤ 32*w + 32*w + 1*w := Nat.add_le_add
          (Nat.add_le_add (h.load a) (h.load b)) (by simpa using hk)
        _ = 65*w := by rw [← add_mul, ← add_mul]
    refine (Nat.mul_le_mul hsave ht).trans ?_
    rw [← pow_add, ← add_mul]

/-- With no fat crossings a polygon has a narrow decoder. -/
theorem Small.thin (h : P.Small C) {k : ℕ} (hk : (N*N)*k ≤ w) (hs : 0 < s) (hsN : s ≤ N)
    (hsave : (2*C)*w + 100*w + 2 ≤ 2^(35*w)) (hplan : Noncrossing (P.web.Fat k)) :
    Thin P.eval (100*w) (List.ofFn id) := by
  refine thin_noncrossing hplan hs hsN ?_ (fun _ _ ha => h.interval_span hk ha hsave)
  rintro _ _ ⟨e,rfl,rfl,_⟩
  exact e.lt

end Polygon

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
