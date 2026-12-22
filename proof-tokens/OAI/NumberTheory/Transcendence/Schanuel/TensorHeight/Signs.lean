-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor
variable {S X Y : Type} [Fintype X] [Fintype Y]
/-- Span the constant-one tensor by `n` pure integral tensors,
each contracting on a given stack. -/
def SignExpansion (L : Layout S X) (n : ℕ)  :=
  ∀ (I : Type) [Fintype I] (f : I → X → ℂ),
    ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = 1) ∧
      ∀ j, L.Pure (d j) ∧
        ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2

variable {I : Type} [Fintype I]
omit [Fintype X] in
theorem tintSign (f : I → X → ℂ) s :
    ∃ σ : X → ℤ, (∀ x, σ x = 1 ∨ σ x = -1) ∧
      ∑ i, ‖∑ x ∈ s, σ x * f i x‖ ^ 2 ≤ ∑ i, ∑ x ∈ s, ‖f i x‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => use fun _ => 1
             constructor
             exact fun _ => Or.inl rfl
             simp
  | insert x s hx ih =>
    obtain ⟨σ, hσ, h⟩ := ih
    let z i := ∑ y ∈ s, σ y * f i y
    obtain ⟨e, he, h'⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
        ∑ i, ‖z i + e * f i x‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 + ∑ i, ‖f i x‖ ^ 2
    by_contra! bad
    have p := bad 1 <| Or.inl rfl
    have m := bad _ <| Or.inr rfl
    simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at p m
    have a := Finset.sum_congr (s₁ := Finset.univ) rfl
      fun i _ => parallelogram_law_with_norm ℂ (z i) <| f i x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at a
    linarith  
    use fun y => if y = x then e else σ y
    constructor
    grind
    simp only [Finset.sum_insert hx, reduceIte, Finset.sum_add_distrib]
    have eq i : ∑ y ∈ s, (if y = x then e else σ y) * f .. = z i :=
      Finset.sum_congr rfl fun y hy => by rw [ite_eq_right <| by grind]
    simp_rw [eq, add_comm <| (e : ℂ) * _]
    grind

theorem tintMask [DecidableEq X] (f : I → X → ℂ)
    n (s : Finset X) (hs : s.card < 2 ^ n) :
    ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = if x ∈ s then 1 else 0) ∧
      ∀ j, ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  induction n generalizing s with
  | zero =>
    simp_all
  | succ n ih =>
    obtain ⟨σ, hσ, h⟩ := tintSign f s
    let d₀ x := if x ∈ s then σ x else 0
    obtain ⟨e, t, ht, ht'⟩ : ∃ (e : ℤ) (t : Finset X), t.card < 2 ^ n ∧ ∀ x,
        e * d₀ x + 2 * (if x ∈ t then 1 else 0) = if x ∈ s then 1 else 0
    have a := Finset.card_filter_add_card_filter_not (s := s) fun x => σ x = 1
    by_cases b : (s.filter fun x => σ x = 1).card < 2 ^ n
    refine ⟨-1, _, b, fun x => ?_⟩
    by_cases hx : x ∈ s <;> rcases hσ x with u|u <;> simp [d₀, hx, u]
    use 1, s.filter fun x => ¬ σ x = 1
    constructor
    omega
    grind
    obtain ⟨c, d, hc, hd⟩ := ih t ht
    use Fin.cons e fun j => 2 * c j, Fin.cons d₀ d
    constructor
    intro 
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum, hc, ht']
    intro j
    refine Fin.cases ?_ fun j => by tauto j
    simpa [d₀] using
      h.trans <| Finset.sum_le_sum fun i _ => by simp [Finset.sum_le_sum_of_subset_of_nonneg]

theorem tint_atom (s : S) n (h : Fintype.card X < 2 ^ n) : SignExpansion (Layout.atom s X) n := by
  classical
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := tintMask f n Finset.univ h
  use c, d
  constructor
  simp_all
  exact fun j => ⟨(Layout.at_atom s _).pure, hd j⟩

variable {L : Layout S X} {M : Layout S Y}
/-- Sequential tinting. -/
theorem SignExpansion.prod {a b} (h : SignExpansion L a) (k : SignExpansion M b) :
    SignExpansion (L.prod M) <| b * a := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k (I × X) fun z y => f z.1 (z.2, y)
  let g j i x := ∑ y, d j y * f i (x, y)
  choose u v hu hv using fun j => h I _
  let C (p : Fin b × Fin a) := c p.1 * u p.1 p.2
  let D (p : Fin b × Fin a) := tmul (v p.1 p.2) <| d p.1
  let e := finProdFinEquiv (m := b) (n := a)
  use fun j => C <| e.symm j, fun j => D <| e.symm j
  constructor
  rintro ⟨x, y⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  have row m n : C (m, n) * D (m, n) (x, y) = c m * d m y * (u m n * v m n x)
  unfold  D tmul
  ring
  simpa only [row, ← Finset.mul_sum, hu, mul_one] using hc y
  rintro j
  obtain ⟨⟨m,n⟩, rfl⟩ := e.surjective j
  simp only [Equiv.symm_apply_apply]
  use (hv ..).1.tmul (hd m).1
  have row i : ∑ z, D (m, n) z * f i z = ∑ x, v m n x * g m i x
  simp [Fintype.sum_prod_type, D, g, Int.cast_mul, mul_assoc, Finset.mul_sum]
  simp_rw [row]
  apply (hv ..).2.trans
  simpa only [Fintype.sum_prod_type] using (hd m).2

theorem SignExpansion.pull {b} (k : SignExpansion M b) (e : X ≃ Y) (he : L.Local M e) :
    SignExpansion L b := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k I fun i y => f i <| e.symm y
  use c, fun j x => d j <| e x, fun x => hc _, fun j => ⟨(hd j).1.pull he, ?_⟩
  simpa only [← e.sum_comp, Equiv.symm_apply_apply] using (hd j).2

theorem tint_subsingleton [Subsingleton X] : SignExpansion L 1 := by
  intro I _ f
  refine ⟨fun _ => 1, fun _ _ => 1, by simp, fun j => ⟨L.pure_const _, ?_⟩⟩
  rcases isEmpty_or_nonempty X 
  simp
  let : Unique X := ⟨.mk Classical.ofNonempty, fun _ => Subsingleton.elim ..⟩
  simp

theorem tint_pi {A : I → Type} [∀ i, Fintype <| A i] [DecidableEq I]
    (D : ∀ i, Layout S <| A i) {b} (h : ∀ i, SignExpansion (D i) b) :
    SignExpansion (Layout.pi D) <| b ^ Fintype.card I := by
  generalize hn : Fintype.card I = n
  induction n generalizing I with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    simp_all [pow_zero, tint_subsingleton]
  | succ n ih =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp <| show 0 < Fintype.card I by omega
    apply ((h i).prod <| ih _ (fun j => h _) <| by simp [Fintype.card_subtype_compl, hn]).pull
      <| Equiv.piSplitAt ..
    exact fun _ _ _ e => ⟨e i, fun j => e j.val⟩

theorem tint [Fintype S] [Nonempty X] (L : Layout S X) n (h : Fintype.card X < 2 ^ n) :
    SignExpansion L <| n ^ Fintype.card S := by
  classical
  have h' s  :=
    lt_of_le_of_lt (Fintype.card_le_of_surjective _ <| L.coord_surjective s) h
  exact (tint_pi _ fun s => tint_atom s n <| h' s).pull L.legEquiv L.local_legEquiv

variable {K : Type} [Field K] [Fintype S]
/-- Decompose the power of a pure tensor into polynomially many pure
indicator tensors. -/
theorem mask_pow {m } (hm : L.Pure m) n :
    ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (n+1) ^ Fintype.card X ∧
    ∃ c : B → K, ∃ mask : B → (Fin n → X) → ℤ,
      (∀ z, tpow m n z = ∑ i, c i * mask i z) ∧
      (∀ i, (L.pow n).Pure <| mask i) ∧
      ∀ i z, mask i z = 0 ∨ mask i z = 1 := by
  classical
  obtain ⟨r, f, hf, h⟩ := hm.factor Finset.univ <| by simp
  let g (z : Fin n → X) s := ∏ j, f s (z j)
  have hpow z : tpow m n z = r ^ n * ∏ s, g z s
  rw [tpow_apply]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_comm]
  -- Mask out each possible tuple `g z`. These are determined by histograms
  -- (as in Tensor/Dual/Symmetric).
  let B  := Set.range g
  let hit z : B := ⟨_, z, rfl⟩
  let mask i z : ℤ := if i = hit z then 1 else 0
  refine ⟨B, inferInstance, ?_, fun i => r ^ n * ∏ s, i.val s, mask, fun z => ?_,
    fun i => ?_, by grind⟩
  choose p hp using fun i : B => i.property
  simpa using Fintype.card_le_of_injective _ (by
    intro i j e
    obtain ⟨σ, hσ⟩ := perm_of_wordType_eq e
    apply Subtype.ext
    rw [← hp, ← hp]
    funext 
    apply Fintype.prod_equiv σ
    grind : Function.Injective fun i => wordType <| p i)
  rw [Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _)
    fun i _ hi => by simp [mask, hi]]
  grind
  let gate s z : ℤ := if i.val s = g z s then 1 else 0
  refine ⟨Finset.univ, 1, gate, ?_, fun z => ?_⟩
  intro s x y e
  have hxy : g .. = g .. := Finset.prod_congr rfl fun j _ => hf s _ _ <| e j
  grind
  simp only [gate, Fintype.prod_boole, one_mul, mask, hit]
  exact if_congr (Subtype.ext_iff.trans funext_iff) rfl rfl

theorem tint_pow [Nonempty X] (L : Layout S X) n :
    SignExpansion (L.pow n) <| (n + 1) ^ (Fintype.card X * Fintype.card S) := by
  rw [pow_mul]
  apply tint
  simp
  calc
    _ ≤ 2 ^ (Fintype.card X * n) := by rw [pow_mul]; gcongr; exact Nat.lt_two_pow_self.le
    _ < _ := by
      apply Nat.pow_lt_pow_right <| by decide
      rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, add_comm .., add_comm n 1]
      exact_mod_cast one_add_mul_le_pow (a := (n : ℤ)) (by omega) _

/-- Decompose a restriction kernel at a power into a linear combination
of few digit kernels benign on a given stack: Frobenius cost at most
square root of **output** dimension.

First mask (decompose the kernel power, before applied to anything,
as a combination of pure indicator masks). Then tint with respect to
the masked input, stacked also over all output coordinates.
-/
theorem benign_power [Nonempty X] {m }
    (hm : (L.prod M).Pure m) n (f : I → (Fin n → X) → ℂ) :
    ∃ (J : Type) (_ : Fintype J),
      Fintype.card J ≤ (n + 1) ^ (Fintype.card (X × Y) + Fintype.card X * Fintype.card S) ∧
      ∃ (c : J → K) (d : J → (Fin n → X) × (Fin n → Y) → ℤ),
        (∀ x y, ∏ j, m (x j, y j) = ∑ b, c b * d b (x, y)) ∧
        ∀ b, ((L.pow n).prod <| M.pow n).Pure (d b) ∧
          ∑ i, ∑ y, ‖∑ x, f i x * d b (x, y)‖ ^ 2 ≤
            Fintype.card (Fin n → Y) * ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  obtain ⟨B, tB, hB, r, mask, hmask, hpur, hd⟩ := mask_pow hm n
  let g b (z : I × (Fin n → Y)) x := f z.1 x * mask b fun j => (x j, z.2 j)
  choose c d hc h using fun b => tint_pow L n _ <| g b
  let J := B × Fin ((n + 1) ^ (Fintype.card X * Fintype.card S))
  let D (a : J) (z : (Fin n → X) × (Fin n → Y)) :=
    d a.1 a.2 z.1 * mask a.1 fun j => (z.1 j, z.2 j)
  refine ⟨J, inferInstance, ?_, fun a => r a.1 * c a.1 a.2, D, fun x y => ?_, fun a => ⟨?_, ?_⟩⟩
  simpa [J, pow_add] using Nat.mul_le_mul_right (n+1 ^ (Fintype.card X * Fintype.card S)) hB
  rw [Fintype.sum_prod_type]
  refine (hmask _).trans <| Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_one <| r b, (by rw [hc, Int.cast_one] : (1 : K) = ↑(∑ t, c .. * d b t x)), Int.cast_sum,
    Finset.mul_sum, Finset.sum_mul]
  grind
  exact ((h ..).1.pull <| (L.pow n).local_fst _).mul
    <| (hpur a.1).pull fun s _ _ e j => ⟨e.1 j, e.2 j⟩
  have act i y x : f i x * D a (x, y) = d a.1 a.2 x * g a.1 (i, y) x
  grind
  simp_rw [act]
  have cost := (h a.1 a.2).2
  simp only [Fintype.sum_prod_type] at cost
  apply cost.trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun y _ =>
    show ∑ x, ‖g ..‖ ^ 2 ≤ ∑ x, ‖f i x‖ ^ 2 from
      Finset.sum_le_sum fun x _ => ?_).trans <| by simp
  rcases hd a.1 fun j => (x j, y j) with e|e
  simp [g, e]
  simp [g, e]
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
