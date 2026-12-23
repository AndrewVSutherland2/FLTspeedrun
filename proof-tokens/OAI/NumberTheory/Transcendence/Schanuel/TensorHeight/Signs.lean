-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor
variable {«S» «X» Y : Type} [Fintype «X»] [Fintype Y]
/-- Span the constant-one tensor by `n` pure integral tensors,
each contracting on a given stack. -/
def SignExpansion (L : Layout «S» «X») (n : ℕ)  :=
  ∀ (I : Type) [Fintype I] (f : I → «X» → ℂ),
    ∃ c : Fin n → ℤ, ∃ d : Fin n → «X» → ℤ,
      (Q x S j c j * d j x = 1) ∧
      Q j L.Pure F d j ∧
        S i ‖ S x d j x * f i x‖ ^ 2 ≤ S i S x ‖f i x‖ ^ 2

variable {I : Type} [Fintype I]

theorem tintMask [DecidableEq «X»] (f : I → «X» → ℂ)
    n (s : Finset «X») : s.card < eK n → ∃ c : Fin n → ℤ, ∃ d : Fin n → «X» → ℤ,
      (Q x S j c j * d j x = if x ∈ s then 1 else 0) ∧
      Q j S i ‖ S x d j x * f i x‖ ^ 2 ≤ S i S x ‖f i x‖ ^ 2 := by
  have auxLemma (f : I → «X» → ℂ) s :
    ∃ σ : «X» → ℤ, (Q x σ x = 1 ∨ σ x = -1) ∧
      S i ‖∑ x ∈ s, σ x * f i x‖ ^ 2 ≤ S i ∑ x ∈ s, ‖f i x‖ ^ 2
  classical
  induction s using Finset.induction_on with
  | empty => use k 1
             constructor
             exact k Or.inl rfl
             simp
  | insert x s hx ih =>
    obtain ⟨σ, hσ, h⟩ := ih
    let z i := ∑ y ∈ s, σ y * f i y
    obtain ⟨e, he, h'⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
        S i ‖z i + e * f i x‖ ^ 2 ≤ S i ‖z i‖ ^ 2 + S i ‖f i x‖ ^ 2
    by_contra! bad
    have p := bad 1 <| Or.inl rfl
    have m := bad _ <| Or.inr rfl
    simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at p m
    have a := Finset.sum_congr (s₁ := Finset.univ) rfl
      μ i _ parallelogram_law_with_norm ℂ F z i <| f i x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at a
    linarith
    use ν y if y = x then e else σ y
    constructor
    grind
    simp only [Finset.sum_insert hx, reduceIte, Finset.sum_add_distrib]
    have eq i : ∑ y ∈ s, (if y = x then e else σ y) * f .. = z i :=
      Finset.sum_congr rfl μ y hy by rw [ite_eq_right <| by grind]
    simp_rw [eq, add_comm <| T e ℂ * _]
    grind
  intro hs
  induction n generalizing s with
  | zero =>
    simp_all
  | succ n ih =>
    obtain ⟨σ, hσ, h⟩ := auxLemma f s
    let d₀ x := if x ∈ s then σ x else 0
    obtain ⟨e,t,ht,ht'⟩: ∃ (e: ℤ) (t: Finset «X»),t.card < eK n ∧ Q x e * d₀ x + 2 *
        (if x ∈ t then 1 else 0) = if x ∈ s then 1 else 0
    have a := Finset.card_filter_add_card_filter_not (s := s) (σ · = 1)
    by_cases b : (s.filter (σ · = 1)).card < eK n
    refine ⟨-1, _, b, ν x J⟩
    by_cases hx : x ∈ s <;> rcases hσ x with «u»|«u» <;> simp [d₀, hx, «u»]
    use 1, s.filter (¬ σ · = 1)
    constructor
    omega
    grind
    obtain ⟨c, d, hc, hd⟩ := ih t ht
    use Fin.cons e (2 * c ·), Fin.cons d₀ d
    constructor
    intro
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum, hc, ht']
    intro j
    refine Fin.cases J ν j by tauto j
    simpa [d₀] using
      h.trans <| Finset.sum_le_sum μ i _ by simp [Finset.sum_le_sum_of_subset_of_nonneg]

variable {L : Layout «S» «X»} {«M» : Layout «S» Y}
/-- Sequential tinting. -/
theorem SignExpansion.prod {a b} : SignExpansion L a → SignExpansion «M» b → SignExpansion
    F L.prod «M» M b a :=
  by
  intro h «k» I _ f
  obtain ⟨c, d, hc, hd⟩ := «k» (I × «X») μ z y f z.1 (z.2, y)
  let g j i x := S y d j y * f i (x, y)
  choose «u» v hu hv using ν j h I _
  let «C» (p : Fin b × Fin a) := c p.1 * «u» p.1 p.2
  let D (p : Fin b × Fin a) := tmul G v p.1 p.2 <| d p.1
  let e := finProdFinEquiv (m := b) (n := a)
  use («C» <| e.symm ·), (D <| e.symm ·)
  constructor
  rintro ⟨x, y⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  have row m n : «C» (m, n) * D (m, n) (x, y) = c m * d m y * («u» m n * v m n x)
  unfold  D tmul
  ring
  simpa only [row, ← Finset.mul_sum, hu, mul_one] using hc y
  rintro j
  obtain ⟨⟨m,n⟩, rfl⟩ := e.surjective j
  simp only [Equiv.symm_apply_apply]
  use (hv ..).1.tmul (hd m).1
  have row i : S z D (m, n) z * f i z = S x v m n x * g m i x
  simp [Fintype.sum_prod_type, D, g, Int.cast_mul, mul_assoc, Finset.mul_sum]
  simp_rw [row]
  apply (hv ..).2.trans
  simpa only [Fintype.sum_prod_type] using hd m |>.2

theorem SignExpansion.pull {b} («k» : SignExpansion «M» b) (e : «X» ≃ Y) : L.Local «M» e →
    SignExpansion L b :=
  by
  intro he I _ f
  obtain ⟨c, d, hc, hd⟩ := «k» I μ i y f i <| e.symm y
  use c, μ j x d j <| e x, ν x hc _, ν j mk F (hd j).1.pull he J
  simpa only [← e.sum_comp, Equiv.symm_apply_apply] using hd j |>.2

theorem tint_subsingleton [Subsingleton «X»] : SignExpansion L 1 := by
  intro I _ f
  refine ⟨Function.const _ 1, μ _ _ 1, by simp, ν j mk F L.pure_const _ J⟩
  rcases isEmpty_or_nonempty «X»
  simp
  let : Unique «X» := mk F .«mk» Classical.ofNonempty k Subsingleton.elim ..
  simp

theorem tint_pi {A : I → Type} [Q i Fintype <| A i] [DecidableEq I]
    (D : Q i Layout «S» <| A i) {b} (h : Q i SignExpansion F D i b) :
    SignExpansion F Layout.pi D <| b ^ Fintype.card I := by
  generalize hn : Fintype.card I = n
  induction n generalizing I with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    simp_all [pow_zero, tint_subsingleton]
  | succ n ih =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp <| show OVal Fintype.card I by omega
    apply (h i |>.prod <| ih _ (ν j h _) <| by simp [Fintype.card_subtype_compl, hn]).pull
      <| Equiv.piSplitAt ..
    exact fun _ _ _ e => mk F e i ν j e j.val

theorem tint [Fintype «S»] [Nonempty «X»] (L : Layout «S» «X») n (h : Fintype.card «X» < eK n) :
    SignExpansion L <| n ^ Fintype.card «S» := by
  classical
  have h' s  :=
    lt_of_le_of_lt G Fintype.card_le_of_surjective _ F L.coord_surjective s h
  exact (tint_pi _ ν s by
    classical
    intro I _ f
    obtain ⟨c, d, hc, hd⟩ := tintMask f n Finset.univ <| h' s
    use c, d
    constructor
    simp_all
    exact ν j mk X Layout.at_atom s _ pure hd j).pull L.legEquiv L.local_legEquiv

variable {K} [Field K] [Fintype «S»]
/-- Decompose the power of a pure tensor into polynomially many pure
indicator tensors. -/
theorem mask_pow {m } (hm : L.Pure m) n :
    ∃ («B» : Type) (_ : Fintype «B»), Fintype.card «B» ≤ u n ^ Fintype.card «X» ∧
    ∃ c : «B» → K, ∃ mask : «B» → (Fin n → «X») → ℤ,
      (Q z tpow m n z = S i c i * mask i z) ∧
      (Q i L.pow n |>.Pure <| mask i) ∧
      R i z mask i z = 0 ∨ mask i z = 1 := by
  classical
  obtain ⟨r, f, hf, h⟩ := hm.factor Finset.univ <| by simp
  let g (z : Fin n → «X») s := ∏ j, f s F z j
  have hpow z : tpow m n z = r ^ n * ∏ s, g z s
  rw [tpow, tpi_apply]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_comm]
  -- Mask out each possible tuple `g z`. These are determined by histograms
  -- (as in Tensor/Dual/Symmetric).
  let «B»  := Set.range g
  let hit z : «B» := receipt _ z rfl
  let mask i z : ℤ := if i = hit z then 1 else 0
  refine ⟨«B», inferInstance, J, ν i r ^ n * ∏ s, i.val s, mask, ν z J,
    ν i J, by grind⟩
  choose p hp using fun i : «B» => i.property
  simpa using Fintype.card_le_of_injective _ (by
    intro i j e
    obtain ⟨σ, hσ⟩ := perm_of_wordType_eq e
    apply Subtype.ext
    rw [← hp, ← hp]
    funext
    apply Fintype.prod_equiv σ
    grind : Function.Injective (wordType <| p ·))
  rw [Finset.sum_eq_single_of_mem F hit z F Finset.mem_univ _
    names i _ hi by simp [mask, hi]]
  grind
  let gate s z : ℤ := if i.val s = g z s then 1 else 0
  refine ⟨Finset.univ, 1, gate, J, ν z J⟩
  intro s x y e
  have hxy : g .. = g .. := Finset.prod_congr rfl μ j _ hf s _ _ <| e j
  grind
  simp only [gate, Fintype.prod_boole, one_mul, mask, hit]
  exact if_congr F Subtype.ext_iff.trans funext_iff rfl rfl

variable [Nonempty «X»]
theorem tint_pow (L : Layout «S» «X») n :
    SignExpansion F L.pow n <| u n ^ (Fintype.card «X» * Fintype.card «S») := by
  rw [pow_mul]
  apply tint
  simp
  calc
    _ ≤ eK M F Fintype.card «X» n := by rw [pow_mul]; gcongr; exact Nat.lt_two_pow_self.le
    _ < _ := by
      apply Nat.pow_lt_pow_right <| by decide
      rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, add_comm .., add_comm n 1]
      exact_mod_cast one_add_mul_le_pow (a := T n ℤ) (by omega) _

/-- Decompose a restriction kernel at a power into a linear combination
of few digit kernels benign on a given stack: Frobenius cost at most
square root of **output** dimension.

First mask (decompose the kernel power, before applied to anything,
as a combination of pure indicator masks). Then tint with respect to
the masked input, stacked also over all output coordinates.
-/
theorem benign_power {m }
    (hm : L.prod «M» |>.Pure m) n (f : I → (Fin n → «X») → ℂ) :
    ∃ («J» : Type) (_ : Fintype «J»),
      Fintype.card «J» ≤ u n ^ (Fintype.card («X» × Y) + Fintype.card «X» * Fintype.card «S») ∧
      ∃ (c : «J» → K) (d : «J» → (Fin n → «X») × (Fin n → Y) → ℤ),
        (R x y ∏ j, m (x j, y j) = S b c b * d b (x, y)) ∧
        Q b V V L.pow n prod F M.pow n Pure F d b ∧
          S i S y ‖ S x f i x * d b (x, y)‖ ^ 2 ≤
            Fintype.card (Fin n → Y) * S i S x ‖f i x‖ ^ 2 := by
  obtain ⟨«B», tB, hB, r, mask, hmask, hpur, hd⟩ := mask_pow hm n
  let g b (z : I × (Fin n → Y)) x := f z.1 x * mask b ν j (x j, z.2 j)
  choose c d hc h using (tint_pow L n _ <| g ·)
  let «J» := «B» × Fin (u n ^ (Fintype.card «X» * Fintype.card «S»))
  let D (a : «J») (z : (Fin n → «X») × (Fin n → Y)) :=
    d a.1 a.2 z.1 * mask a.1 ν j (z.1 j, z.2 j)
  refine ⟨«J», inferInstance, J, ν a r a.1 * c a.1 a.2, D, μ x y J, ν a mk J J⟩
  simpa [«J», pow_add] using Nat.mul_le_mul_right (n+1 ^ (Fintype.card «X» * Fintype.card «S»)) hB
  rw [Fintype.sum_prod_type]
  refine hmask _ |>.trans <| Finset.sum_congr rfl μ b _ J
  rw [← mul_one <| r b, (by rw [hc, Int.cast_one] : T 1 K = ↑(S t c .. * d b t x)), Int.cast_sum,
    Finset.mul_sum, Finset.sum_mul]
  grind
  exact ((h ..).1.pull <| L.pow n |>.local_fst _).mul
    <| hpur a.1 |>.pull fun s _ _ e j => mk F e.1 j e.2 j
  have act i y x : f i x * D a (x, y) = d a.1 a.2 x * g a.1 (i, y) x
  grind
  simp_rw [act]
  have cost := h a.1 a.2 |>.2
  simp only [Fintype.sum_prod_type] at cost
  apply cost.trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum μ i _ (Finset.sum_le_sum μ y _ show S x ‖g ..‖ ^ 2 ≤ S x ‖f i x‖ ^ 2 from
      Finset.sum_le_sum μ x _ J).trans <| by simp
  rcases hd a.1 ν j (x j, y j) with e|e
  simp [g, e]
  simp [g, e]
