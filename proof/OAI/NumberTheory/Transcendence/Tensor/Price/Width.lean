module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Flat.Profile

import OAI.Arithmetic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-!
# One code for triangles and cap masks

Encode labels by integer vectors, using a linear and a quadratic
constraint. The quadratic constraint forces a squared norm to vanish.
The cost per label of the two constraints together is asymptotically
one label.

The same code does two jobs. At three sites, each holding a pair of
labels, compare one codeword along each side of the triangle. The three
edge equalities force agreement on both labels, yielding the bound by
half the perimeter. In `Tensor.Flat.Mask` we instead test a single sum
of three codewords to add a new site and extract an independent wire.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

namespace Cap.Code

abbrev Vec (k m : ℕ) := Fin k → Fin m
abbrev Group' (k m : ℕ) := (Fin k → ZMod (4 * m)) × ZMod (k * m ^ 2 + 1)

/-- Each cyclic zero-sum test on `n` values uses at most `3*n` interpolation terms. -/
abbrev Terms (k m : ℕ) := (Fin k → Fin (3 * (4 * m))) × Fin (3 * (k * m ^ 2 + 1))

variable {k m : ℕ}

def entry (x : Vec k m) (i : Fin k) : ℤ := x i

def left (h u : Vec k m) : Group' k m :=
  (fun i => ↑(-entry h i - entry u i),
    ↑(∑ i, (-(entry h i) ^ 2 - 2 * entry h i * entry u i) : ℤ))

def right (h v : Vec k m) : Group' k m := (fun i => ↑(entry v i), ↑(∑ i, 2 * entry h i * entry v i))

def top (g : Vec k m) : Group' k m := (fun i => ↑(entry g i), ↑(∑ i, (entry g i) ^ 2))

lemma diag (h u v g : Vec k m) : left h u + right h v + top g = 0 ↔ g = h ∧ u = v := by
  rw [left, right, top, Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    funext_iff, Pi.add_apply, Pi.zero_apply, ← Int.cast_add,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.sum_add_distrib]

  constructor
  · rintro ⟨lin, quad⟩
    have e (i) : -entry h i - entry u i + entry v i + entry g i = 0 := by
      apply abs_eq_zero.mp
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) ?_ ((dvd_abs _ _).mpr (lin i))
      rw [abs_lt]
      unfold entry
      omega
    have eq (i) : -(entry h i) ^ 2 - 2 * entry h i * entry u i +
        2 * entry h i * entry v i + (entry g i) ^ 2 = (entry g i - entry h i) ^ 2 := by
      linear_combination (norm := grind only) 2 * entry h i * e i
    simp only [eq] at quad
    have eq0 : ∑ i, (entry g i - entry h i) ^ 2 = 0 := by
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_ quad
      have b (i) : (entry g i - entry h i) ^ 2 ≤ (m:ℤ) ^ 2 := by
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        rw [abs_le]
        unfold entry
        omega
      refine (Finset.sum_le_sum (fun i _ => b i)).trans_lt ?_
      simp

    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at eq0
    constructor <;> intro i
    all_goals
      have hg := sq_eq_zero_iff.mp (eq0 _ (Finset.mem_univ i))
      have hl := e i
      unfold entry at hg hl
      omega
  · rintro ⟨h1, h2⟩
    rw [funext h1, funext h2]
    ring_nf
    simp

lemma bits_group [NeZero m] : bits (Group' k m) ≤ bits (Terms k m) := by
  rw [bits_eq, bits_eq]
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  simp only [Terms, Group', Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  exact Nat.cast_le.mpr (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega))

lemma bits_terms [NeZero m] : bits (Terms k m) ≤
    Real.logb 2 (12 ^ k * 3 * (k + 1 : ℝ)) + ((k:ℝ) + 2) * Real.logb 2 m := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hmp : (0:ℝ) < m := by positivity
  rw [bits_eq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin,
    ← show ↑(k + 2 : ℕ) = (k : ℝ) + 2 by simp, ← Real.logb_pow]

  push_cast
  rw [← Real.logb_mul (by positivity) (by positivity)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  rw [pow_add, mul_pow]
  have h := one_le_pow₀ hm (n := 2)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_right h _) (by positivity)) (by positivity)) ?_
  rw [show (12:ℝ) ^ k = 3 ^ k * 4 ^ k by rw [← mul_pow]; norm_num]
  exact le_of_eq (by ring)

/-- Split the block length as `k * d`. First choose enough digits `k`
to amortize the quadratic constraint. Then enlarge each digit by taking
`d` copies of the original alphabet, absorbing the fixed overhead. -/
lemma efficient (I : Type) [Finite I] [Nonempty I] {w ε : ℝ} (hw : 0 ≤ w) (he : 0 < ε) :
    ∃ n k m : ℕ, 0 < n ∧ 0 < m ∧ Nonempty ((Fin n → I) ≃ Vec k m) ∧
      w * bits (Terms k m) ≤ (w * bits I + ε) * n := by
  let := Fintype.ofFinite I
  have hb := bits_nonneg I
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * w * bits I / ε)
  have hk' : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) hk)
  have hr : 0 < k * ε - 2 * w * bits I := sub_pos.mpr ((div_lt_iff₀ he).mp hk)
  let C := Real.logb 2 (12 ^ k * 3 * (k + 1 : ℝ))
  obtain ⟨d,hd⟩ := exists_nat_gt (w * C / (k * ε - 2 * w * bits I))
  let m := Fintype.card I ^ (d+1)
  have hm : 0 < m := pow_pos Fintype.card_pos _
  let : NeZero m := ⟨hm.ne'⟩
  refine ⟨(d+1)*k,k,m,by positivity,hm,⟨Fintype.equivOfCardEq ?_⟩,?_⟩
  · simp [Vec, m, pow_mul]
  have b : Real.logb 2 m = (d + 1 : ℝ) * bits I := by simp [m, Real.logb_pow, bits_eq]
  refine (mul_le_mul_of_nonneg_left bits_terms hw).trans ?_
  rw [b]
  change w * (C + _) ≤ _
  push_cast
  linarith_grobner only [(div_lt_iff₀ hr).mp hd, hr]

/-- On the cycle, the three comparisons yield a zero sum by taking
each term at the opposite vertex. The top codeword determines its
label, so the diagonal test can be used twice. -/
lemma triangle (x y z : Vec k m × Vec k m)
    (hab : left x.1 x.2 = left y.1 y.2) (hbc : right y.1 y.2 = right z.1 z.2)
    (hca : top z.1 = top x.1) : x = y ∧ x = z := by
  obtain ⟨h,u⟩ := x
  obtain ⟨j,v⟩ := y
  obtain ⟨l,w⟩ := z
  dsimp only at hab hbc hca
  have h₁ : h = l := ((diag l w w h).mp (by rw [← hca, diag]; simp)).1
  subst l
  obtain ⟨h₂,h₃⟩ := (diag h u w j).mp (by rw [hab, ← hbc, diag]; simp)
  subst j w
  obtain rfl : u = v := ((diag h u v h).mp (by rw [hbc, diag]; simp)).2
  exact ⟨rfl,rfl⟩

end Cap.Code

open Cap.Code

variable {s : Finset Plane} (a b c : s)

variable {K : Type} [Field K] {W : Finset Plane → ℝ} (P : Price W (trivAV K)) (hw : Tight W)

include P hw

private lemma charge (cover : ∀ i, i = a ∨ i = b ∨ i = c) (k m : ℕ) [NeZero m] :
    W s * bits (Vec k m) ≤ perim3 a.val b.val c.val * bits (Group' k m) := by
  let X := Vec k m × Vec k m
  let G := Group' k m
  let A (x : X) := left x.1 x.2
  let B (x : X) := right x.1 x.2
  let C (x : X) := top x.1
  have hf : (sh s X).Local ((Layout.wire a.val b.val G).prod
      ((Layout.wire b.val c.val G).prod (Layout.wire c.val a.val G)))
      (fun x => ((A (x a), A (x b)), (B (x b), B (x c)), C (x c), C (x a))) :=
    fun _ _ _ h => ⟨⟨fun e => congrArg A (h a e), fun e => congrArg A (h b e)⟩,
      ⟨fun e => congrArg B (h b e), fun e => congrArg B (h c e)⟩,
      fun e => congrArg C (h c e), fun e => congrArg C (h a e)⟩
  have h := P.val_le_of_pull (T := tmul (wire G K) (tmul (wire G K) (wire G K)))
      (U := shared s X K) hf (by
    intro x
    simp only [shared, tmul_apply, wire, ite_mul, one_mul, zero_mul, ← ite_and]
    congr 1
    apply propext
    refine ⟨fun h => by simp [h b a, h c a], fun ⟨ab,bc,ca⟩ => ?_⟩
    obtain ⟨hy,hz⟩ := Cap.Code.triangle (x a) (x b) (x c) ab bc ca
    have e (i : s) : x a = x i := by rcases cover i with rfl|rfl|rfl <;> first | rfl | assumption
    exact fun i j => (e i).symm.trans (e j))
  rw [val_sh P ⟨_,a.property⟩, P.val_tmul, P.val_tmul,
    P.val_wire, P.val_wire, P.val_wire, hw, hw, hw,
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe,
    ← bits_log, ← bits_log, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← add_mul, ← add_mul, mul_le_mul_iff_left₀ log_two] at h
  unfold X G at h
  rw [bits_prod] at h
  unfold perim3
  linarith_grobner only [h]

theorem Tight.triangle (a b c : Plane) : W {a,b,c} ≤ perim3 a b c := by
  let s : Finset Plane := {a,b,c}
  let i : s := ⟨a, by simp [s]⟩
  let j : s := ⟨b, by simp [s]⟩
  let l : s := ⟨c, by simp [s]⟩
  have cover (u : s) : u = i ∨ u = j ∨ u = l := by
    simp only [Subtype.ext_iff, i, j, l]
    simpa only [s, Finset.mem_insert, Finset.mem_singleton] using u.property
  change W s ≤ _

  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨n,k,m,hn,hm,⟨e⟩,hp⟩ := efficient Bool (w := perim3 a b c)
    (by unfold perim3; positivity) he
  let : NeZero m := ⟨hm.ne'⟩
  have h := (charge i j l P hw cover k m).trans
    ((mul_le_mul_of_nonneg_left bits_group (by unfold perim3; positivity)).trans hp)
  rwa [← bits_congr e, bits_fun, Nat.card_fin, bits_bool, mul_one, mul_one,
    mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hn)] at h

end OAI.NumberTheory.Transcendence.Tensor.Flat
