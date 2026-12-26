module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.MinMax
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Bitwise

/-!
# Bitonic sorting

Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g.  is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Batcher

/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/



/-- A contiguous block of records in the network. -/
abbrev Wires (b : ℕ) (α : Type*) := Fin (2 ^ b) → α

def partner (j x : ℕ) : ℕ := x ^^^ 2 ^ j

@[simp] theorem partner_partner (j x : ℕ) : partner j (partner j x) = x :=
  Nat.xor_xor_cancel_right x (2 ^ j)

/-- A comparator partner is a valid position in the same power-of-two array. -/
theorem partner_lt {b j x : ℕ} (hx : x < 2 ^ b) (hj : j < b) : partner j x < 2 ^ b :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hj)

private theorem partner_split (j site h : ℕ) {off : ℕ} (ho : off < 2 ^ h) :
    partner j (site * 2 ^ h + off) =
      (site ^^^ 2 ^ j / 2 ^ h) * 2 ^ h + (off ^^^ 2 ^ j % 2 ^ h) := by
  have hdiv : (site * 2 ^ h + off) / 2 ^ h = site := by
    rw [Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt ho, Nat.add_zero]
  rw [← Nat.div_add_mod' (partner j (site * 2 ^ h + off)) (2 ^ h)]
  simp only [partner, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, hdiv, Nat.mul_add_mod_of_lt ho]

/-- The low bit belongs to the offset, so every comparator is internal to its site. -/
theorem partner_local (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : j < h) :
    partner j (site * 2 ^ h + off) = site * 2 ^ h + partner j off := by
  have hstride : 2 ^ j < 2 ^ h := Nat.pow_lt_pow_right (by decide) hj
  rw [partner_split j site h ho]
  simp [Nat.div_eq_of_lt hstride, Nat.mod_eq_of_lt hstride, partner]

/-- A high bit changes the site and leaves every within-site offset unchanged. -/
theorem partner_cross (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : h ≤ j) :
    partner j (site * 2 ^ h + off) = partner (j - h) site * 2 ^ h + off := by
  have hm : (2 ^ j : ℕ) % 2 ^ h = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hj)
  rw [partner_split j site h ho]
  simp [Nat.pow_div hj (by decide : 0 < (2 : ℕ)), hm, partner]

/-- The partner of a lower-half index lies at the same offset in the upper half. -/
theorem partner_lo {j i : ℕ} (hi : i < 2 ^ j) : partner j i = i + 2 ^ j := by
  simpa [partner, Nat.add_comm] using (partner_cross 0 hi (le_refl j))

/-- The reverse comparison sends the upper-half index back to its lower-half mate. -/
theorem partner_hi {j i : ℕ} (hi : i < 2 ^ j) : partner j (i + 2 ^ j) = i := by
  rw [← partner_lo hi, partner_partner]

variable {α : Type*} [LinearOrder α]

structure Layer (b : ℕ) where
  j : Fin b
  a : ℕ
  lt : j.val < a

variable {b : ℕ}

def xorBit (j : Fin b) (i : Fin (2 ^ b)) : Fin (2 ^ b) := ⟨partner j i, partner_lt i.isLt j.isLt⟩

def Layer.minSel (l : Layer b) (i : ℕ) : Bool := (i.testBit l.j == i.testBit l.a)

def advance (x : Wires b α) (l : Layer b) : Wires b α :=
  fun i =>
    let a := x i
    let b := x (xorBit l.j i)
    if l.minSel i then min a b else max a b

def strides (b a : ℕ) : (k : ℕ) → k ≤ b → k ≤ a → List (Layer b)
  | 0, _, _ => []
  | k+1, h, ha => ⟨⟨k,h⟩,a,ha⟩ :: strides b a k (Nat.le_of_succ_le h) (Nat.le_of_succ_le ha)

@[simp] theorem length_strides (a k : ℕ) (h : k ≤ b) (ha : k ≤ a) :
    (strides b a k h ha).length = k := by
  induction k <;> simp [strides, *]

def phases (b : ℕ) : (a : ℕ) → a ≤ b → List (Layer b)
  | 0, _ => []
  | a+1, h => phases b a (Nat.le_of_succ_le h) ++ strides b (a+1) (a+1) h le_rfl

theorem length_phases (a : ℕ) (h : a ≤ b) : (phases b a h).length ≤ a ^ 2 := by
  induction a with
  | zero => simp [phases]
  | succ a ih =>
    rw [phases, List.length_append, length_strides, Nat.pow_two, Nat.succ_mul, Nat.mul_succ]
    exact Nat.add_le_add_right ((ih (Nat.le_of_succ_le h)).trans (by
      rw [Nat.pow_two]
      exact Nat.le_add_right ..)) _

def act (x : ℕ → α) (l : Layer b) (i : ℕ) : α :=
  if l.minSel i then min (x i) (x (partner l.j i)) else max (x i) (x (partner l.j i))

def layers (b : ℕ) : List (Layer b) := phases b b le_rfl

theorem length_layers (b : ℕ) : (layers b).length ≤ b ^ 2 := length_phases _ _


/-- The product of comparators acts as a permutation on each input. -/
private theorem permute (l : Layer b) (x : Wires b α) :
    (List.ofFn (advance x l)).Perm (List.ofFn x) := by
  let p := xorBit l.j
  have pinv (i) : p (p i) = i := Fin.ext (partner_partner _ _)
  have flip (i) : l.minSel (p i) = ! l.minSel i := by
    simp [p, Layer.minSel, xorBit, partner, l.lt.ne]
    cases i.val.testBit l.j <;> cases i.val.testBit l.a <;> rfl
  let f i := if advance x l i = x i then i else p i
  have pair (i) (hi : advance x l i ≠ x i) :
      advance x l i = x (p i) ∧ advance x l (p i) ≠ x (p i) := by
    change (if l.minSel i then min (x i) (x (p i)) else max (x i) (x (p i))) ≠ _ at hi
    simp only [advance, show xorBit l.j = p by rfl, pinv, flip]
    rcases le_total (x i) (x (p i)) with h|h <;> cases he : l.minSel i <;>
      simp_all <;> exact Ne.symm hi
  have hf : Function.Involutive f := by
    intro i
    by_cases h : advance x l i = x i
    · simp [f, h]
    · simp [f, h, (pair i h).2, pinv]
  have he : advance x l = x ∘ hf.toPerm := by
    funext i
    change _ = x (f i)
    unfold f
    split
    · assumption
    · exact (pair i ‹_›).1
  rw [he]
  exact hf.toPerm.ofFn_comp_perm x

def sort (x : Wires b α) := (layers b).foldl advance x

theorem sort_perm (x : Wires b α) : (List.ofFn (sort x)).Perm (List.ofFn x) := by
  unfold sort
  generalize layers b = l
  induction l generalizing x with
  | nil => exact .refl _
  | cons l ls ih => exact (ih _).trans (permute l x)

/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

section Pulse

/-- A periodic sequence whose first `ones` positions after shifting are true. -/
def pulse (width shift ones i : ℕ) : Bool := decide ((i + shift) % width < ones)

private theorem opposite_residues (x : ℕ) {n : ℕ} (hn : 0 < n) :
    (x % (2 * n) = x % n ∧ (x + n) % (2 * n) = x % n + n) ∨
    (x % (2 * n) = x % n + n ∧ (x + n) % (2 * n) = x % n) := by
  let r := x % (2 * n)
  have hr : r < 2 * n := Nat.mod_lt _ (Nat.mul_pos (by decide) hn)
  have hsmall : r % n = x % n := Nat.mod_mod_of_dvd _ ⟨2, Nat.mul_comm ..⟩
  have hopp : (r + n) % (2 * n) = (x + n) % (2 * n) := Nat.mod_add_mod ..
  change (r = _ ∧ _) ∨ (r = _ ∧ _)
  rw [← hsmall, ← hopp]
  rw [two_mul] at hr ⊢
  by_cases h : r < n
  · left
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.add_lt_add_right h n)]
    exact ⟨rfl, rfl⟩
  · right
    have hn := Nat.le_of_not_gt h
    have hlow : r - n < n := (Nat.sub_lt_iff_lt_add hn).mpr hr
    have h₁ : r % n = r - n := by rw [Nat.mod_eq_sub_mod hn, Nat.mod_eq_of_lt hlow]
    have h₂ : (r + n) % (n + n) = r - n := by
      rw [Nat.mod_eq_sub_mod (Nat.add_le_add_right hn n), Nat.add_sub_add_right,
        Nat.mod_eq_of_lt (hlow.trans_le (Nat.le_add_right ..))]
    exact ⟨by rw [h₁, Nat.sub_add_cancel hn], h₂.trans h₁.symm⟩

end Pulse

private theorem width_succ (b : ℕ) : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]


private def ordered (b : ℕ) (up : Bool) (k i : ℕ) : Bool :=
  if up then decide (2 ^ b - k ≤ i) else decide (i < k)

private theorem min_bool (x y : Bool) : min x y = (x && y) := by cases x <;> cases y <;> rfl
private theorem max_bool (x y : Bool) : max x y = (x || y) := by cases x <;> cases y <;> rfl


private theorem split_pulse (b s k i : ℕ) :
    let x := pulse (2 ^ (b+1)) s k i
    let y := pulse (2 ^ (b+1)) s k (i+2^b)
    min x y = pulse (2^b) s (k-2^b) i ∧ max x y = pulse (2^b) s (min k (2^b)) i := by
  simp only [min_bool, max_bool, pulse, width_succ, ← Bool.decide_and,
    ← Bool.decide_or, decide_eq_decide, Nat.add_right_comm i (2^b) s]
  have hlt := Nat.mod_lt (i + s) (Nat.two_pow_pos b)
  -- Both wires pass the cut iff the larger residue passes. Either wire
  -- passes iff the smaller residue passes.
  have weaker : (i + s) % (2^b) + 2^b < k → (i + s) % (2^b) < k :=
    fun h => Nat.lt_of_le_of_lt (Nat.le_add_right ..) h
  rw [Nat.lt_sub_iff_add_lt, lt_min_iff, and_iff_left hlt]
  rcases opposite_residues (i + s) (Nat.two_pow_pos b) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂, and_iff_right_of_imp weaker, or_iff_left_of_imp weaker]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [h₁, h₂, and_iff_left_of_imp weaker, or_iff_right_of_imp weaker]
    exact ⟨Iff.rfl, Iff.rfl⟩

private theorem leftBase (k site : ℕ) : (2 * site) * 2 ^ k = site * 2 ^ (k + 1) := by
  rw [width_succ, Nat.mul_comm 2 site, Nat.mul_assoc]

/-- An ascending block fills from the right. In the left half only the excess
over the half-width can be true. -/
private theorem left_cut {i n t : ℕ} (hi : i < n) :
    n - (t - n) ≤ i ↔ n + n - t ≤ i := by
  by_cases ht : n ≤ t
  · rw [Nat.sub_sub_right n ht]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge ht), Nat.sub_zero]
    have h := Nat.add_lt_add hi (Nat.lt_of_not_ge ht)
    exact iff_of_false (Nat.not_le.mpr hi) (Nat.not_le.mpr (Nat.lt_sub_iff_add_lt.mpr h))

/-- In the right half, cancel the offset n from the index and the threshold. -/
private theorem right_cut {i n t : ℕ} (hi : n ≤ i) :
    n - min t n ≤ i - n ↔ n + n - t ≤ i := by
  rw [Nat.min_comm, ← Nat.sub_eq_sub_min, Nat.sub_le_iff_le_add,
    Nat.sub_le_iff_le_add, ← Nat.add_le_add_iff_left (n := n),
    ← Nat.add_assoc, Nat.add_sub_of_le hi]

private theorem rightBase (k site : ℕ) : (2 * site + 1) * 2 ^ k = site * 2 ^ (k + 1) + 2 ^ k := by
  rw [Nat.add_mul, Nat.one_mul, leftBase]

/-- Sort a cyclic run of ones directly with the descending XOR strides. -/
private theorem strides_fold (a k : ℕ) (h : k ≤ b) (ha : k ≤ a) (site : ℕ) (x : ℕ → Bool)
    (up : Bool) (s t : ℕ) (ht : t ≤ 2^k) (hd : ∀ i < 2^k, (site * 2^k + i).testBit a = !up)
    (hx : ∀ i < 2^k, x (site * 2^k + i) = pulse (2^k) s t i) :
    ∀ i < 2^k, (strides b a k h ha).foldl act x (site * 2^k + i) = ordered k up t i := by
  induction k generalizing site x t with
  | zero =>
    intro i hi
    have : i = 0 := by simpa using hi
    rw [strides, List.foldl_nil, hx i hi]
    cases up <;> simp [ordered, pulse] <;> omega
  | succ k ih =>
    have hw := width_succ k
    let l : Layer b := ⟨⟨k,h⟩,a,ha⟩
    let small := t - 2^k
    let large := min t (2^k)
    have bit (i : ℕ) (hi : i < 2^(k+1)) : (site * 2^(k+1) + i).testBit k = i.testBit k := by
      rw [Nat.mul_comm site, Nat.testBit_two_pow_mul_add _ hi, ite_eq_left (Nat.lt_succ_self _)]
    have low {i} (hi : i < 2^k) : i < 2^(k+1) :=
      hi.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    have high {i} (hi : i < 2^k) : i + 2^k < 2^(k+1) := by
      rw [hw, two_mul]
      exact Nat.add_lt_add_right hi _
    have hs : small ≤ 2^k := Nat.sub_le_iff_le_add.mpr (by rwa [← two_mul, ← hw])
    have hl : large ≤ 2^k := Nat.min_le_right ..
    have hL := ih (Nat.le_of_succ_le h) (Nat.le_of_succ_le ha) (2*site)
      (act x l) (if up then small else large)
      (by split <;> assumption)
      (by intro i hi; rw [leftBase]; exact hd _ (low hi)) (by
        intro i hi
        have hp := low hi
        simp only [act, l, Layer.minSel, leftBase]
        rw [partner_local site hp (Nat.lt_succ_self k), partner_lo hi, hd i hp, bit i hp,
          Nat.testBit_lt_two_pow hi, hx i hp, hx _ (high hi)]
        cases up <;> simp [small, large, (split_pulse k s t i).1, (split_pulse k s t i).2])
    have hR := ih (Nat.le_of_succ_le h) (Nat.le_of_succ_le ha) (2*site+1)
      (act x l) (if up then large else small)
      (by split <;> assumption)
      (by intro i hi; rw [rightBase, Nat.add_assoc, Nat.add_comm (2^k)]; exact hd _ (high hi)) (by
        intro i hi
        have hp := high hi
        simp only [act, l, Layer.minSel, rightBase]
        rw [Nat.add_right_comm _ (2^k) i, Nat.add_assoc,
          partner_local site hp (Nat.lt_succ_self k), partner_hi hi, hd _ hp, bit _ hp, hx _ hp,
          hx i (low hi), Nat.add_comm i, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi]
        cases up <;> simp [small, large, min_comm _ (pulse _ _ _ i), max_comm _ (pulse _ _ _ i),
          Nat.add_comm (2^k) i, (split_pulse k s t i).1, (split_pulse k s t i).2])
    intro i hi
    rw [strides, List.foldl_cons]
    by_cases h : i < 2^k
    · rw [← leftBase, hL i h]
      cases up <;> simp [ordered, small, large, hw, two_mul, left_cut h, h]
    · have hn := Nat.le_of_not_gt h
      obtain hhalf : i - 2^k < 2^k := (Nat.sub_lt_iff_lt_add hn).mpr (by rwa [← two_mul, ← hw])
      rw [show site * 2^(k+1) + i = (2*site+1)*2^k + (i-2^k) by
        rw [rightBase, Nat.add_assoc, Nat.add_sub_of_le hn], hR (i-2^k) hhalf]
      cases up <;> simp only [ordered, small, large, Bool.false_eq_true, ite_false, ite_true,
        hw, two_mul, Nat.sub_lt_sub_iff_right hn, right_cut hn]

/-- Placing k ones at the end of the first half and t at the start of the
second makes a cyclic run of k + t ones, starting at n - k. -/
private theorem first_half {i k t n : ℕ} (hi : i < n) (hk : k ≤ n) (ht : t ≤ n) :
    n - k ≤ i ↔ (i + (n + k)) % (2*n) < k + t := by
  rw [Nat.sub_le_iff_le_add, Nat.add_comm n k, ← Nat.add_assoc, two_mul]
  by_cases h : n ≤ i + k
  · have hs : i + k - n < k :=
      (Nat.sub_lt_iff_lt_add h).mpr ((Nat.add_lt_add_right hi k).trans_eq (Nat.add_comm ..))
    rw [Nat.mod_eq_sub_mod (Nat.add_le_add_right h n), Nat.add_sub_add_right,
      Nat.mod_eq_of_lt (hs.trans_le (hk.trans (Nat.le_add_right ..)))]
    exact iff_of_true h (hs.trans_le (Nat.le_add_right ..))
  · rw [Nat.mod_eq_of_lt (Nat.add_lt_add_right (Nat.lt_of_not_ge h) n)]
    exact iff_of_false h (Nat.not_lt.mpr (Nat.add_le_add (Nat.le_add_left ..) ht))

private theorem second_half {j k t n : ℕ} (hj : j < n) (hk : k ≤ n) :
    j < t ↔ (n + j + (n + k)) % (2*n) < k + t := by
  rw [Nat.add_add_add_comm, two_mul, Nat.add_mod_left,
    Nat.mod_eq_of_lt (Nat.add_lt_add_of_lt_of_le hj hk), Nat.add_comm j k,
    Nat.add_lt_add_iff_left]

/-- Alternating ascending and descending halves join into one cyclic run. -/
private theorem phases_fold (a : ℕ) (h : a ≤ b) (site : ℕ) (x : ℕ → Bool) :
    ∃ k ≤ 2^a, ∀ i < 2^a, (phases b a h).foldl act x (site * 2^a + i) =
      ordered a (decide (site % 2 = 0)) k i := by
  induction a generalizing site with
  | zero =>
    refine ⟨if x site then 1 else 0, by split <;> decide, fun i hi => ?_⟩
    have : i = 0 := by simpa using hi
    cases u : x site <;> simp [this, phases, ordered, u]
  | succ a ih =>
    obtain ⟨k,hk,hL⟩ := ih (Nat.le_of_succ_le h) (2*site)
    obtain ⟨t,ht,hR⟩ := ih (Nat.le_of_succ_le h) (2*site+1)
    have hw := width_succ a
    have hkt : k + t ≤ 2^(a+1) := by rw [hw, two_mul]; exact Nat.add_le_add hk ht
    rw [phases, List.foldl_append]
    refine ⟨k+t,hkt,strides_fold _ _ _ _ _ _ _ (2^a+k) _ hkt ?_ ?_⟩
    · intro i hi
      simp [Nat.testBit_eq_decide_div_mod_eq, Nat.mul_comm site,
        Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hi, ← decide_not]
    · intro i hi
      conv => rhs; unfold pulse; rw [hw]
      by_cases h : i < 2^a
      · rw [← leftBase, hL i h]
        simp [ordered]
        simpa only [Nat.sub_le_iff_le_add] using first_half h hk ht
      · have hn := Nat.le_of_not_gt h
        have hj : i - 2^a < 2^a := (Nat.sub_lt_iff_lt_add hn).mpr (by rwa [← two_mul, ← hw])
        rw [show site * 2^(a+1) + i = (2*site+1)*2^a + (i-2^a) by
          rw [rightBase, Nat.add_assoc, Nat.add_sub_of_le hn], hR (i-2^a) hj]
        simp [ordered]
        simpa only [Nat.add_sub_of_le hn] using second_half (t := t) hj hk

private theorem map_layers (cut : α → Bool) (hc : Monotone cut) (ls : List (Layer b))
    (x : Wires b α) (y : ℕ → Bool) (h : ∀ i : Fin (2^b), cut (x i) = y i) :
    ∀ i : Fin (2^b), cut (ls.foldl advance x i) = ls.foldl act y i := by
  induction ls generalizing x y with
  | nil => exact h
  | cons l ls ih =>
    apply ih
    intro i
    simp only [advance, act, apply_ite cut, hc.map_min, hc.map_max, h]
    rfl

theorem sort_monotone (x : Wires b α) : Monotone (sort x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort x i ≤ a)
  have hc : Monotone cut := fun _ _ h => Bool.le_iff_imp.mpr (by
    unfold cut; simp only [decide_eq_true_eq]; exact (·.trans h))
  let y (n : ℕ) := if hn : n < 2 ^ b then cut (x ⟨n,hn⟩) else false
  have hmap := map_layers cut hc (layers b) x y (by intro k; simp [y, k.isLt])
  obtain ⟨k, _, hbits⟩ := phases_fold b (le_refl _) 0 y
  have hm (t : Fin (2^b)) : cut (sort x t) = decide (2 ^ b - k ≤ t.val) := by
    exact (hmap t).trans (by simpa [layers, ordered] using hbits _ t.isLt)
  grind

def logbook (x : Wires b α) (i : Fin ((layers b).length + 1)) : Wires b α :=
  ((layers b).take i).foldl advance x

@[simp] theorem logbook_first (x : Wires b α) : logbook x 0 = x := by simp [logbook]

@[simp] theorem logbook_last (x : Wires b α) :
    logbook x (Fin.last _) = sort x := by simp [logbook, sort]

theorem logbook_succ (x : Wires b α) (i : Fin (layers b).length) :
    logbook x i.succ = advance (logbook x i.castSucc) ((layers b).get i) := by
  simp only [logbook, Fin.val_succ, Fin.val_castSucc,
    List.take_succ_eq_append_getElem i.isLt, List.foldl_append]
  rfl

end OAI.NumberTheory.Transcendence.Batcher
