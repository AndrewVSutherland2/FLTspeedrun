-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.LocalModel
import OAI.NumberTheory.Beal.Bose.SeedBasic
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel
open Filter Polynomial
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)
section split
open Finset
variable {D : Type} [Fintype D] {x : D → B} {P : Polynomial B}
structure Good (P : Polynomial B) (x : D → B)  where
  monic : P.Monic
  deg : P.natDegree = Fintype.card D
  inj : Function.Injective x
  root : ∀ i, P.eval (x i) = 0
  mem : ∀ i, x i ∈ L.O
  der : ∀ i, L.av ((derivative P).eval <| x i) = 1

namespace Good
variable {L} (h : Good L P x)
include h
theorem split : P = ∏ i, (X - C (x i)) := by
  refine eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _) h.monic
    (prod_dvd_of_coprime (Pairwise.set_pairwise (pairwise_coprime_X_sub_C h.inj) _)
      fun i _ => dvd_iff_isRoot.mpr <| h.root i) ?_
  simp_all [h.deg]

theorem sep : Pairwise fun i j => L.av (x i - x j) = 1 := by
  intro i j hij
  classical
  have e := h.der i
  rw [h.split, ← mul_prod_erase univ _ <| mem_univ i] at e
  have le k  := L.av_le_one <| L.O.sub_mem (h.mem i) <| h.mem k
  apply le_antisymm <| le j
  rw [← (by simpa [eval_prod] using e : ), ← mul_prod_erase _ _ <| mem_erase.mpr ⟨hij.symm, mem_univ
    j⟩]
  exact mul_le_of_le_one_right (L.av.nonneg _) <| prod_le_one₀ (fun _ _ => L.av.nonneg _)
    fun _ _ => le _

theorem close {z } (hz : L.av (P.eval z) < 1) :
    ∃ i, L.av (z - x i) = L.av (P.eval z) := by
  classical
  have eq : L.av (P.eval z) = ∏ i, L.av (z - x i)
  rw [h.split]; simp [eval_prod]
  rw [eq] at hz ⊢
  obtain ⟨i, hi⟩ : ∃ i, L.av _ < 1
  by_contra! hn
  exact hz.not_ge <| one_le_prod₀ fun i _ => hn i
  use i
  rw [prod_eq_single i]
  intro j _ hji
  rw [← sub_add_sub_cancel ..,
    L.ultra.add_eq_right_of_lt (AbsoluteValue.map_neg _) <| by rwa [h.sep hji.symm],
      h.sep hji.symm]
  simp
end Good
end split

section Teich
open Seed
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (emb : A →+* B) (n : ℕ)
omit [CharZero B] in
theorem teich_integral' (i : Fin <| q p n) : IsIntegral ℤ <| emb <| teich A i :=
  (teich_integral ..).map emb.toIntAlgHom

omit [CharZero B] in
theorem teich_pow' (i : Fin <| q p n) : emb (teich A i) ^ q p n = emb (teich A i) := by
  rw [← map_pow, teich_pow]

theorem teich_good : Good L (X ^ q p n - X) fun i : Fin <| q p n => emb <| teich A i where
  monic := (monic_X_pow _).sub_of_left <| by simpa using one_lt_q ..
  deg := by
    rw [natDegree_sub_eq_left_of_natDegree_lt <| by simpa using one_lt_q ..]
    simp
  inj := emb.injective.comp <| teich_injective A
  root i := by simp [teich_pow']
  mem i := L.mem_O_of_isIntegral <| teich_integral' ..
  der i := by
    rw [map_sub, derivative_X_pow, derivative_X, eval_sub, eval_one, eval_mul, eval_pow, eval_X,
      eval_C, sub_eq_add_neg, L.ultra.add_eq_right_of_lt <| AbsoluteValue.map_neg _]
    simp
    rw [map_mul, L.av.map_neg, map_one]
    apply lt_of_le_of_lt <| mul_le_of_le_one_right (L.av.nonneg _) <| L.av_le_one (L.O.pow_mem
    (L.mem_O_of_isIntegral <| teich_integral' ..) _)
    rw [q, Nat.cast_pow, map_pow]
    exact pow_lt_one₀ (L.av.nonneg _) L.av_p_lt <| Nat.succ_ne_zero _

theorem teich_mem (i : Fin <| q p n) : emb (teich A i) ∈ L.O := (L.teich_good ..).mem i
theorem teich_sep :
    Pairwise fun i j : Fin <| q p n => L.av (emb (teich A i) - emb (teich A j)) = 1 :=
  (L.teich_good ..).sep

theorem teich_add_aux (i j : Fin <| q p n) :
    let z := emb (teich A i) + emb (teich A j)
    L.av (eval z <| X ^ q p n - X) ≤ L.av p.val := by
  let x : L.O := ⟨_, L.teich_mem emb n i⟩
  let y : L.O := ⟨_, L.teich_mem emb n j⟩
  have hx : x ^ q .. = x := Subtype.ext <| teich_pow' ..
  have hy : y ^ q .. = y := Subtype.ext <| teich_pow' ..
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq p.property x ..
  simp
  change L.av ((x + y) ^ q .. - (x + y) : ) ≤ _
  rw [(by
    unfold q at *
    rw [hr, hx, hy]; ring : (x + y) ^ q .. - (x + y) = p.val * (x * y * r)), Subring.coe_mul,
      map_mul]
  exact mul_le_of_le_one_right (L.av.nonneg _) <| L.av_le_one (x*y*r).property

theorem teich_add (i j : Fin <| q p n) :
    ∃ k : Fin <| q p n, ∃ y ∈ L.O,
      emb (teich A i) + emb (teich A j) = emb (teich A k) + p.val * y := by
  let c (i : Fin <| q p n) := emb <| teich A i
  obtain ⟨k, hk⟩ := (L.teich_good emb n).close
    <| lt_of_le_of_lt (L.teich_add_aux emb ..) L.av_p_lt
  have ha i : IsAlgebraic ℚ <| c i := (teich_integral' ..).tower_top.isAlgebraic
  refine ⟨k, (c i + c j - c k) / p.val, L.mem_O_of_alg ?_ ?_, ?_⟩
  simpa  using (div_le_one L.av_p_pos).mpr <| hk.trans_le <| L.teich_add_aux ..
  rw [div_eq_mul_inv]
  exact (((ha i).add <| ha j).sub <| ha k).mul (isIntegral_natCast ..).isAlgebraic.inv
  exact mul_div_cancel₀ _ (L.av.pos_iff.mp L.av_p_pos) ▸ (add_sub_cancel ..).symm
end Teich

/-- Residue-separated roots for the power-root branching argument. -/
theorem branches {m : ℕ} (hm : 0 < m) (h : L.av m = 1) :
    ∃ x : Fin m → B, (∀ i, x i ∈ L.O) ∧ (∀ i, x i ^ m = 1) ∧
      Pairwise fun i j => L.av (x i - x j) = 1 := by
  obtain ⟨emb⟩ := L.hasQbar
  have : NeZero m := .mk hm.ne'
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) m
  let x (i : Fin m) := emb <| ζ ^ i.val
  have hx i : x i ^ m = 1
  rw [← map_pow, pow_right_comm, hζ.pow_eq_one, one_pow, map_one]
  have hx' i : L.av (x i) = 1
  apply (pow_left_inj₀ (L.av.nonneg _) zero_le_one hm.ne').mp
  rw [← map_pow, hx, map_one, one_pow]
  have g : Good L (X ^ m - C 1) x
  constructor
  exact monic_X_pow_sub_C _ hm.ne'
  rw [natDegree_X_pow_sub_C, Fintype.card_fin]
  exact fun i j e => Fin.ext <| hζ.pow_inj i.isLt j.isLt <| emb.injective e
  simp [hx]
  exact fun i => L.mem_O_of_isIntegral <| IsIntegral.of_pow hm <| by rw [hx]; exact isIntegral_one
  simp [derivative_X_pow, h, hx']
  use x, g.mem, hx, g.sep

section
variable {m : ℕ}
/-- A group law on the product of a label and its small-noise coordinate,
together with the additive evaluation in the stage ring. -/
structure Extn (R X : Type) [AddCommGroup R] where
  [group : AddCommGroup X]
  f : X →+ R

instance (R X ) [AddCommGroup R] [AddCommGroup X] : Nonempty <| Extn R X := ⟨.mk 0⟩
theorem extn_aux {i } {c : Fin m → L.R i} {Z : AddSubgroup _} (hz : ∃ j, c j = 0)
    (hadd : ∀ x y, ∃ z, c x + c y - c z ∈ Z) (hinj : Pairwise fun x y => c x - c y ∉ Z) :
    ∃ e : Extn _ <| Fin m × Z, ∀ j y, e.f (j, y) = c j + y.val := by
  let r : Fin m × Z → L.R i := fun p => c p.1 + p.2
  let H : AddSubmonoid _ := {
    carrier := Set.range r
    zero_mem' := by obtain ⟨j,h⟩ := hz; exact ⟨(j,0), by simp [r,h]⟩
    add_mem' := by
      rintro _ _ ⟨⟨x,a⟩,rfl⟩ ⟨⟨y,b⟩,rfl⟩
      obtain ⟨z,h⟩ := hadd x y
      use (z,.mk _ h + a + b)
      simp [r]; abel
  }
  let : AddLeftCancelMonoid H := .mk
  let : AddCommGroup H := { AddLeftCancelMonoid.addGroupOfFinite with add_comm  }
  let u  := Equiv.ofInjective r <| by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    change c x + a = c y + b at h
    have : x = y
    by_contra ne
    apply hinj ne
    exact show c x - c y = b.val - a.val by rw [← add_sub_cancel_right (c x) a.val, h]; abel ▸
      Z.sub_mem b.property a.property
    grind
  let  := u.addCommGroup
  use ⟨H.subtype.comp u.addEquiv.toAddMonoidHom⟩, fun _ _ => rfl

/-- Distinct residues in the stage subring remain distinct modulo p times the lab. -/
theorem not_red_sub_mem_p {i } {x y} (hx : x ∈ L.S i) (hy : y ∈ L.S i) (h : L.av (x - y) = 1) :
    L.red i x - L.red i y ∉ (AddMonoidHom.mulLeft (p.val : L.R i)).range := by
  rintro ⟨z,hz⟩
  have hmul := L.red_mul (natCast_mem _ p.val) <| L.lift_mem z
  simp at hmul
  have eq := (L.red_eq_iff ((L.S i).sub_mem hx hy)
    <| (L.S i).mul_mem (natCast_mem ..) <| L.lift_mem z).mp
      <| by rw [L.red_sub hx hy, hmul]; exact hz.symm
  rw [sub_eq_add_neg ..,
    L.ultra.add_eq_left_of_lt (AbsoluteValue.map_neg _) <| by
    rw [L.av.map_neg, map_mul, h]
    exact (mul_le_of_le_one_right (L.av.nonneg _) <| L.lift_av z).trans_lt L.av_p_lt, h] at eq
  exact (L.threshold_lt i).not_ge eq

theorem sep_lift_red {i } {x y} (hx : x ∈ L.S i) (hy : y ∈ L.S i) (h : L.av (x - y) = 1) :
    L.av (L.lift i (L.red i x) - L.lift i (L.red i y)) = 1 := by
  let a := L.lift i <| L.red i x
  let b := L.lift i <| L.red i y
  rw [show a-b = x-y + (a-x - (b-y)) by ring,
    L.ultra.add_eq_left_of_lt (AbsoluteValue.map_neg _) <| by
    rw [h, sub_eq_add_neg _]
    apply (L.ultra ..).trans_lt
    rw [L.av.map_neg]
    exact lt_of_le_of_lt (max_le (L.lift_red_sub hx) <| L.lift_red_sub hy) <| L.threshold_lt i, h]

open Seed
abbrev Noise i := (AddMonoidHom.mulLeft (p.val : L.R i)).range

/-- Extend Teichmüller labels by a small noise coordinate. -/
theorem teich_extn {A } [Field A] [CharZero A] [IsAlgClosed A] (emb : A →+* B) n :
    ∃ e : ∀ i, Extn _ <| Fin (q p n) × L.Noise i, ∀ᶠ i in U B,
      ∀ j y, (e i).f (j, y) = L.red i (emb <| teich A j) + y.val := by
  let c (j : Fin <| q p n) := emb <| teich A j
  let P i (e : Extn _ <| Fin _ × L.Noise i) := ∀ j y, e.f (j, y) = L.red i (c j) + y.val
  use fun i => Classical.epsilon <| P i
  choose k z hzo hz using L.teich_add emb n
  filter_upwards [eventually_all.mpr fun j => L.eventually_mem_S <| L.teich_mem emb n j,
    eventually_all.mpr fun j => eventually_all.mpr fun l => L.eventually_mem_S <| hzo j l] with i hc
      he
  apply Classical.epsilon_spec (p := P i)
  apply L.extn_aux  ⟨0, by simp [c]⟩
  intro j l
  use k j l, L.red i <| z j l
  rw [← L.red_add (hc _) <| hc _, hz ..,
    L.red_add (hc _) <| (L.S i).mul_mem (natCast_mem ..) <| he .., add_sub_cancel_left,
    L.red_mul (natCast_mem ..) <| he .., red_natCast]
  rfl
  exact fun j l h => L.not_red_sub_mem_p (hc j) (hc l) <| L.teich_sep emb n h
end
end OAI.NumberTheory.Beal.LocalModel
