-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLogic

/-! # Lifting predicates

Two facts for our local checking budgets:

* Image labels under efficiently encodable/decodable maps are efficiently
  testable. Can extend integer outputs by zero outside.
* Lift a test to pairwise projections with unique helper columns.
  With enough helper columns, validity **and** helper data are forced
  just from pairwise agreement with valid inputs. This is used to encode
  advice so that potential challenges are indexable by short strings.

As above, bit costs depend on arities, not the number of possible
functions at a given arity.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {σ α β «w» «k»}
/-! ## Testing images -/

namespace Codec
variable {c : Codec α} {d : Codec β} {f p q}
theorem Easy.from_input (c : Codec α) (g : σ → α) : c.Easy «w» F c.ofFn g «k» g :=
  (Bit.input ⟨·, rfl⟩)

section
variable (h : c.Easy «w» F d.ofFn f q _root_.id)
include h
/-- Decoding only needs to be correct on image points. -/
lemma Easy.decoder :
    E g V word _ Easy «w» d.src q g ∧ Q x g F f x = c.val x := by
  rw [← d.pull_src] at h
  choose t ht he using (h · |>.extend)
  use μ y i t i y, ht, ν x funext ν i he ..

lemma Easy.injective : Function.Injective f := by
  obtain ⟨g, -, hg⟩ := h.decoder
  intro _ _ e
  apply c.inj
  rw [← hg, ← hg, e]
end

section
variable (hc : c.Fast «w» «k») (hf : d.Easy «w» c.src p f) (hb : c.Easy «w» F d.ofFn f q id)
include hc hf hb
/-- The forward map need not land in a fast codec (the input promised a valid target
point). The backward task asks to recover the source given the signals `d.ofFn f`. -/
theorem Fast.test_image_exists {«R» r}: Test «w» c.src r «R» →
    Test «w» d.src B M c.len q B B B «k» r M d.len B p 2 2 ν y E x f x = y ∧ «R» x :=
  by
  intro hr
  obtain ⟨g, hg, hgf⟩ := hb.decoder
  let «T» := d.src ∪ V word _ ofFn g
  have hread : word _ |>.Easy «w» «T» 0 g := Easy.from_input _ _ |>.more Set.subset_union_right
  choose out ho he using (hf · |>.extend_src)
  apply Test.after _ hg.make.keep
  apply hc.test_exists hr |>.rewire («u» := g) hread |>.and (by
    apply Test.all
    intro i
    exact (by simpa using ho i |>.comp_word («u» := g) hread : ).eq (l := 0) <| Bit.src .. |>.more
      Set.subset_union_left : Test «w» «T» M d.len B p 2 ν y Q i out .. = d.val y i) |>.congr
        .. |>.mono
  omega
  intro
  constructor
  rintro ⟨⟨x, hx, h⟩, h'⟩
  use x, d.inj <| funext ν i by rw [← he, hx, h']
  grind

theorem Fast.test_image :
    Test «w» d.src B M c.len q B B «k» M d.len B p 2   2 (· ∈ Set.range f) :=
  by
  apply (hc.test_image_exists hf hb (r := 0) <| .const True).congr
  simp

theorem Fast.digits_extend {z r}: Digits «w» c.src r z →
    Digits «w» d.src B M c.len q B B B «k» r M d.len B p 2 2 (Function.extend f z k 0) :=
  by
  intro hz i
  refine (Test.bit ?_).congr fun _ => Bool.decide_eq_true
  apply hc.test_image_exists hf hb V hz i test |>.congr
  intro y
  by_cases hy : E x f x = y
  grind [hb.injective.eq_iff, hb.injective.extend_apply]
  simp [not_exists.mp hy]
  exact Nat.zero_testBit _
end

/-! ### Wiring into a larger word -/

variable {I : Type}
/-- Zero-padded wiring. -/
def patch (c : Codec α) (e : c.idx ↪ I) (x : α)  :=
  Function.extend e F c.val x k false
section
variable (e : c.idx ↪ I)
theorem patch_apply x i : c.patch e x F e i = c.val x i :=
  e.injective.extend_apply ..
theorem patch_outside x {j } : j ∉ Set.range e → c.patch e x j = false :=
  Function.extend_apply' _ _ _
theorem patch_injective : Function.Injective <| c.patch e :=
  names _ _ h c.inj <| funext ν i by rw [← patch_apply e, h, patch_apply]
end
def intoFin (c : Codec α) {n } (h : c.len ≤ n)  :=
  Finite.equivFin c.idx |>.toEmbedding.trans <| Fin.castLEEmb h

variable [Finite I]
  {«S» : Signals σ} {x}
theorem Easy.patch (h : c.Easy «w» «S» «k» x) (e : c.idx ↪ I) :
    word _ |>.Easy «w» «S» «k» (c.patch e <| x ·) := by
  intro j
  by_cases hj : j ∈ Set.range e
  obtain ⟨i, rfl⟩ := hj
  exact h i |>.congr ν s patch_apply .. |>.symm
  exact Bit.const false |>.congr ν s patch_outside e _ hj |>.symm

theorem Easy.of_patch {e : c.idx ↪ I}
    (h : word _ |>.Easy «w» «S» «k» (c.patch e <| x ·)) : c.Easy «w» «S» «k» x :=
  ν i h _ |>.congr k patch_apply ..
end Codec

/-! ## Pairwise projections -/

/-!
Take a table of columns, one row per accepted input, in some alphabet. Each column is a
function of input. Pairwise agreement for the offered row `x`: in each pair of columns
it agrees with some accepted row. We want to force it to actually be accepted.
-/
namespace JointPairs
/-! Argument: one helper column records the inputs of each gate. If each individual
input has a column forcing correctness, pairwise agreement forces the entire tuple
correct, and this column in turn forces correctness of this gate's output.

Convenient invariant for induction: a pairwise-intersecting family of nonempty sets
of inputs. (Think: inputs accepted and agreeing in one specified column, a set for
each column.) The value of each forced signal is known on one such set.
-/

variable {«S» D q}
abbrev Script «k» q := Fin «k» → Fin q → Bool
theorem helpers (hq : max 4 «w» ≤ q) (h : Makes «w» «S» «k» D) (I : Type) :
    ∃ H : σ → Script ..,
      ∀ («E» : I → Set σ), (R i j «E» i ∩ «E» j |>.Nonempty) →
      Q x (Local b F available «S» E i Local t F «E» i b t = b x) →
      ∀ y : Script «k» q, (Q l E i Local t F «E» i H t l = y l) →
        H x = y ∧ Local b D E i Local t F «E» i b t = b x := by
  induction h with
  | stop h =>
    use names _ _ _ false, fun «E» hE x hx y hy => ⟨funext ν l J, μ _ hb hx _ <| h hb⟩
    obtain ⟨i, hi⟩ := hy l
    obtain ⟨t, ht, _⟩ := hE i i
    exact hi t ht
  | @step «S» «k» D n hn A hA f _ ih =>
    obtain ⟨H, hH⟩ := ih
    let enc := Codec.word _ |>.patch <| Fin.castLEEmb <| hn.trans hq
    let recd x := enc (A · x)
    use ν x Fin.cons F recd x <| H x
    intro «E» hE x hx y hy
    obtain ⟨j, hj⟩ := hy 0
    have ha t (ht : t ∈ «E» j)  := by
      funext a
      obtain ⟨i, hb⟩ := hx _ <| hA a
      obtain ⟨«u», hu, hui⟩ := hE ..
      exact congrFun (Codec.patch_injective _ <| hj t ht |>.trans X hj «u» hu symm) a |>.trans
          <| hb «u»
        hui
    rw [available_insert] at hH
    obtain ⟨he, h⟩ := hH «E» hE x
      (by
        rintro _ (rfl|hb)
        use j, μ t ht congrArg f <| ha t ht
        exact hx _ hb)
      _ ν l hy l.succ
    refine mk J h
    simp  [(by
      obtain ⟨t, ht, _⟩ := hE j j
      exact (congrArg enc <| ha t ht).symm.trans <| hj t ht : recd x = y 0), he]
    exact Fin.cons_self_tail y

/-- Augment the input columns (bits, viewed as repeated words) with helper columns. -/
def view (c : Codec σ) : σ → Script «k» q → c.idx ⊕ Fin «k» → Fin q → Bool :=
  ν x Sum.elim μ i _ c.val x i

/-! ### Short-address challenges -/

section
open Codec
abbrev scriptCodec «k» q : Codec <| Script «k» q := pi k word _
section
variable (c : Codec σ)
def count «k» := Nat.card <| (c.idx ⊕ Fin «k») × (c.idx ⊕ Fin «k»)
theorem count_eq «k» : count c «k» = B c.len «k» ^ 2 := by
  simp [count, Nat.card_prod, Nat.card_sum, len, pow_two]

def width «k» q := Nat.clog 2 G count c «k» + B q q
def pair «k» : Fin G count c «k» ≃ (c.idx ⊕ Fin «k») × (c.idx ⊕ Fin «k») :=
  Finite.equivFin _ |>.symm
abbrev queryCodec «k» q :=
  w V fin G count c «k» prod V word F Fin q prod w word Fin q
end

variable {c : Codec σ} {n}
/-- The tests: one short-address request per pair of columns. -/
def request (hn : width c «k» q ≤ n) (x : σ) (y : Script «k» q)
    i  :=
  queryCodec .. |>.patch (queryCodec .. |>.intoFin <| (by
    have e m : V fin m len = Nat.clog .. := Nat.card_fin _
    simp [queryCodec, e, width] : (queryCodec c «k» q).len = width c «k» q).le.trans hn)
    (i, view c x y (pair c «k» i).1, view c x y (pair c «k» i).2)

theorem easy_request (hn : width .. ≤ n) {«S» r x } {y : α → Script ..}
    (hx: c.Easy «w» «S» r x) (hy : scriptCodec «k» q |>.Easy «w» «S» r y) (i : Fin <| count c «k») :
    word _ |>.Easy «w» «S» r ν a request hn F x a F y a i := by
  have h j : word _ |>.Easy «w» «S» r ν a view c _ _ j :=
    Sum.rec (μ i _ hx i) hy.apply j
  exact Easy.patch G Easy.prod F .const _ w V h _ prod h _ _

theorem realize (hn : width c .. ≤ n) (hq : max 4 «w» ≤ q) (hk : OVal «k»)
    {«R» } : Test «w» c.src «k» «R» → ∃ (allow : (Fin n → Bool) → Bool) (H : σ → Script «k» q),
      R x y (Q i allow (request hn x y i) = true) ↔ «R» x ∧ H x = y := by
  intro h
  classical
  obtain ⟨H, hH⟩ := helpers hq h.bit _
  let allow r := decide <| ∃ (x : σ) (i : Fin _), «R» x ∧ request hn x F H x i = r
  use allow, H, μ x y ⟨ν ha J, J⟩
  let «E» j := {t | «R» t ∧ view c t F H t j = view c x y j}
  have hE j l : «E» j ∩ «E» l |>.Nonempty
  obtain ⟨i, hi⟩ := pair .. |>.surjective (j, l)
  obtain ⟨t, i', ht, he⟩ := of_decide_eq_true <| ha i
  unfold request at he
  have hp := patch_injective _ he
  use t
  grind
  obtain ⟨he, hs⟩ := hH «E» hE x (by
    rintro _ (⟨i, rfl⟩|⟨b, rfl⟩)
    use .inl i, μ _ ht congrFun ht.2 mk 0 by omega
    use .inr mk 0 hk, μ _ _ rfl)
    y ν l mk F .inr l μ _ ht ht.2
  obtain ⟨i, hi⟩ := hs _ rfl
  obtain ⟨t, ht, _⟩ := hE i i
  use V decide_eq_decide.mp G hi t ht mp ht.1
  exact fun ⟨hx, rfl⟩ i => decide_eq_true ⟨x, i, hx, rfl⟩
