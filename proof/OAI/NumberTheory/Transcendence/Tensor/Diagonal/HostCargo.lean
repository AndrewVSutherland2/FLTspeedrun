module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Order.Interval.Finset.Fin
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostNetwork

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

/-!
# Distributed cargo check

Each site fields a block of letters: signed amounts addressed to named
addresses. A global condition ("fit") asks, for each address, that the
total addressed to it is at most its threshold (0 or 1).

Certificate: traces. Sort all letters by address. For each segment of
equal-address letters, take the running sum (the certificate includes
these accumulator values). Shift a copy of this array by one to enable
local checking of

* correspondence with the sorted array;
* accumulator recurrence, including resets;
* bound at each segment end.

We prove this works with unique witnesses, a small enough certificate,
and a cheap local predicate. Later this will check global additive conditions
in the signed count computed by our host.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec
variable (s : Scale)

/-- Bit length for amounts and labels. -/
def span := s.B (10^610)

/-- Log letters per site. -/
def ch := (peak-gap/20) * s.T

theorem pow_ch : 2 ^ ch s = s.B (peak-gap/20) := (s.B_eq _).symm

abbrev Label := Fin (span s) → Bool
abbrev labelCodec : Codec (Label s) := word _

/-- Address used to model a soup coordinate; includes threshold. -/
abbrev Box := Bool × Label s
abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)

/-- Boxes carry all soup constraints. The remaining addresses count requests. -/
abbrev Addr := Box s ⊕ s.pid
abbrev addrCodec : Codec (Addr s) := (boxCodec s).sum s.pidCodec

abbrev Amt := Signed (span s)
abbrev amtCodec : Codec (Amt s) := signed _

structure Letter where
  addr : Addr s
  amt : Amt s

def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun l := (l.addr, l.amt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev letterCodec := ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)

variable {s}

def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false

def limit (d : Addr s) : ℤ := (threshold d).toNat

theorem limit_nonneg (d : Addr s) : 0 ≤ limit d := Int.natCast_nonneg _

theorem limit_small (d : Addr s) : (limit d).natAbs ≤ 1 := by
  unfold limit
  cases threshold d <;> decide

def charge (l : Letter s) (d : Addr s) : ℤ := postAt l.addr l.amt.val d

theorem charge_self (l : Letter s) : charge l l.addr = l.amt.val := by simp [charge, postAt_apply]
theorem charge_eq_zero (l : Letter s) {d} (h : d ≠ l.addr) : charge l d = 0 := ite_eq_right h

/-- Our global condition on a collection of letter blocks. -/
def Fits (x : s.pid → Block (ch s) (Letter s)) : Prop := ∀ d, ∑ p, ∑ i, charge (x p i) d ≤ limit d

namespace Letter

def rank (l : Letter s) := toLex ((addrCodec s).encNat l.addr, (amtCodec s).encNat l.amt)

instance : LinearOrder (Letter s) :=
  LinearOrder.lift' rank (fun _ _ h =>
    let h1 := Prod.mk.inj (toLex.injective h)
    (letterEquiv s).injective <| Prod.ext
      ((addrCodec s).encNat.injective h1.1)
      ((amtCodec s).encNat.injective h1.2))

theorem addr_middle {l m n : Letter s} (hl : l ≤ m) (hn : m ≤ n) (e : l.addr = n.addr) :
    l.addr = m.addr :=
  (addrCodec s).encNat.injective (le_antisymm (Prod.Lex.monotone_fst _ _ hl)
    (by rw [e]; exact Prod.Lex.monotone_fst _ _ hn))

end Letter


namespace Cargo

abbrev b (s : Scale) := s.L + ch s
def accBits (s : Scale) := b s + span s
abbrev Acc (s : Scale) := Signed (accBits s)
abbrev accCodec (s : Scale) : Codec (Acc s) := signed _

abbrev Bundle (s : Scale) := Letter s × Acc s
abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)

/-- New segment? -/
def Cut (i : Pos (b s)) (l m : Letter s) : Prop := i.val = 0 ∨ l.addr ≠ m.addr

open Classical

/-- The accumulator recurrence plus the test at segment end. -/
def Step (i : Pos (b s)) (curr before : Bundle s) : Prop :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)

section Running
variable (a : Block (b s) (Letter s))

/-- Correct accumulator value on a sorted array. -/
def running (i : Pos (b s)) : Acc s :=
  ⟨∑ j ∈ Finset.Iic i, charge (a j) (a i).addr, by
    apply (Int.natAbs_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => 2 ^ span s) _).trans
    · simpa [Pos, accBits, b, pow_add] using i.isLt
    · intro j _
      rw [charge, postAt_apply]
      split <;> simp [(a j).amt.property]⟩

private theorem recurrence (ha : Monotone a) (i) :
    (running a i).val = (a i).amt.val +
      (if Cut i (a i) (a (prev i)) then 0 else (running a (prev i)).val) := by
  dsimp only [running]
  rw [Finset.Iic_eq_cons_Iio, Finset.sum_cons, charge_self]
  congr 1
  by_cases hi : i.val = 0
  · rw [ite_eq_left (show Cut i (a i) (a (prev i)) from .inl hi)]
    exact Finset.sum_eq_zero fun j hj =>
      False.elim (Nat.not_lt_zero _ (hi ▸ (Fin.lt_def.mp (Finset.mem_Iio.mp hj))))
  have hp : (prev i).val = i.val - 1 := ite_eq_right hi
  -- Away from zero, the strict prefix ends exactly at the previous position.
  have ep : Finset.Iio i = Finset.Iic (prev i) := by
    ext j
    rw [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, hp,
      Nat.le_sub_one_iff_lt (Nat.pos_of_ne_zero hi)]
  rw [ep]
  split
  next hc =>
    refine Finset.sum_eq_zero fun j hj => charge_eq_zero _ fun e => hc.resolve_left hi ?_
    exact e.trans (Letter.addr_middle (ha (Finset.mem_Iic.mp hj))
      (ha (show (prev i).val ≤ i.val by rw [hp]; exact Nat.sub_le ..)) e.symm)
  next hn => simp only [not_or, not_not, Cut] at hn; rw [hn.2]

private theorem total_at_cut (ha : Monotone a) {i} (hc : Cut i (a i) (a (prev i))) :
    (running a (prev i)).val = ∑ j, charge (a j) (a (prev i)).addr := by
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => charge_eq_zero _ fun e => ?_
  simp only [Finset.mem_Iic, Fin.le_def, prev] at hj
  split at hj
  · exact (hj ((Nat.le_sub_one_iff_lt (Nat.two_pow_pos _)).mpr j.isLt)).elim
  next hi =>
    have hp : (prev i).val = i.val - 1 := ite_eq_right hi
    exact hc.resolve_left hi (Letter.addr_middle
      (ha (show (prev i).val ≤ i.val by rw [hp]; exact Nat.sub_le ..))
      (ha (Nat.le_of_not_lt (mt (Nat.le_sub_one_iff_lt (Nat.pos_of_ne_zero hi)).mpr hj))) e).symm

private theorem exists_cut {d} (hd : ∃ j, d = (a j).addr) :
    ∃ i, Cut i (a i) (a (prev i)) ∧ d = (a (prev i)).addr := by
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j => d = (a j).addr).exists_max_image Fin.val
    (by simpa [Finset.Nonempty])
  have e := (Finset.mem_filter.mp hj).2
  by_cases hl : j.val + 1 < 2^(b s)
  · let i := (⟨_, hl⟩ : Pos (b s))
    have hp : prev i = j := Fin.ext (by simp [prev, i])
    refine ⟨i, ?_⟩
    rw [hp]
    exact ⟨Or.inr fun h => (Nat.not_succ_le_self j.val)
      (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans h.symm⟩)), e⟩
  · have hp : prev (0 : Pos (b s)) = j := by
      have hlast := le_antisymm (Nat.le_of_not_gt hl) j.isLt
      exact Fin.ext (by simp [prev, hlast])
    exact ⟨0, Or.inl rfl, by rwa [hp]⟩

theorem steps_iff (ha : Monotone a) (z : Block (b s) (Acc s)) :
    (∀ i, Step i (a i, z i) (a (prev i), z (prev i))) ↔
      z = running a ∧ ∀ d, ∑ i, charge (a i) d ≤ limit d := by
  constructor
  · intro h
    have e : z = running a := by
      funext i
      induction i using (wellFounded_lt (α := Pos (b s))).induction with
      | _ i ih =>
        apply Subtype.ext
        refine (h i).1.trans ?_
        rw [recurrence _ ha]
        dsimp only
        split
        · rfl
        next hn =>
          have hi : i.val ≠ 0 := fun he => hn (Or.inl he)
          have hp : (prev i).val = i.val - 1 := ite_eq_right hi
          have lt : (prev i).val < i.val := hp.trans_lt (Nat.pred_lt hi)
          rw [ih (prev i) lt]
    refine ⟨e, ?_⟩
    subst z
    intro d
    by_cases hd : ∃ j, d = (a j).addr
    · obtain ⟨i, hc, rfl⟩ := exists_cut a hd
      simpa only [← total_at_cut a ha hc] using (h i).2 hc
    · rw [Finset.sum_eq_zero (fun j _ => charge_eq_zero _ (fun he => hd ⟨j, he⟩))]
      exact limit_nonneg _
  · rintro ⟨rfl, h⟩ i
    exact ⟨recurrence a ha i, fun hc => (total_at_cut a ha hc).le.trans (h _)⟩

end Running

/-! ## Certificate -/

abbrev sortNet (s : Scale) := sorter (s.L + ch s) (Letter s)
abbrev shiftNet (s : Scale) := shift (s.L + ch s) (Bundle s)

abbrev CargoBlock (s : Scale) := Block (ch s) (Letter s)
abbrev AccBlock (s : Scale) := Block (ch s) (Acc s)

abbrev Cert (s : Scale) := (sortNet s).Trace × AccBlock s × (shiftNet s).Trace

abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod <|
    (blockCodec _ (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s))

def bundle (t : (sortNet s).Trace) (z : AccBlock s) : Block (ch s) (Bundle s) :=
  fun i => ((sortNet s).last t i, z i)

def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s) : Prop :=
  let y := bundle (v none).1 (v none).2.1
  (sortNet s).Check p x (fun d => (v d).1) ∧
  (shiftNet s).Check p y (fun d => (v d).2.2) ∧
  ∀ i, Step (slot s _ (p, i)) (y i) ((shiftNet s).last (v none).2.2 i)

section
variable (x : s.pid → CargoBlock s)

def sorted := (sortNet s).output (flatten s _ x)

def totals := (flatten s _).symm (running (sorted x))

def message (z : s.pid → AccBlock s) (p : s.pid) := bundle ((sortNet s).trace x p) (z p)

def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p, (shiftNet s).trace (message x (totals x)) p)

theorem pass_iff (z : s.pid → AccBlock s) :
    (∀ p i, Step (slot s _ (p, i)) (message x z p i)
      ((shiftNet s).last ((shiftNet s).trace (message x z) p) i)) ↔
      z = totals x ∧ Fits x := by
  have sum (d) : ∑ i, charge (sorted x i) d = ∑ p, ∑ i, charge (x p i) d := by
    refine (sorter_sum _ (charge · d)).trans ?_
    rw [← (slot s _).sum_comp, Fintype.sum_prod_type]
    simp only [flatten_slot]
  have msg (i) : flatten s _ (message x z) i = (sorted x i, flatten s _ z i) := by
    obtain ⟨⟨p,j⟩,rfl⟩ := (slot s _).surjective i
    rw [flatten_slot, flatten_slot]
    rfl
  simp only [Fits, ← sum]
  rw [totals, ← (flatten s _).injective.eq_iff, Equiv.apply_symm_apply,
    ← steps_iff (sorted x) (sorter_monotone _)]
  conv => rhs; rw [← (slot s (ch s)).forall_congr_right, Prod.forall]
  refine forall_congr' fun p => forall_congr' fun i => ?_
  rw [Net.last_trace, shift_output, msg, flatten_slot]
  rfl

theorem check_iff (v : s.pid → Cert s) : (∀ p, Check p (x p) (star v p)) ↔ v = cert x ∧ Fits x := by
  constructor
  · intro h
    have ht := ((sortNet s).check_iff x (fun p => (v p).1)).mp (fun p => (h p).1)
    let z p := (v p).2.1
    have ey p : bundle (star v p none).1 (star v p none).2.1 = message x z p :=
      congrArg (bundle · (z p)) (congrFun ht p)
    have hu := ((shiftNet s).check_iff (message x z) (fun p => (v p).2.2)).mp
      (fun p => ey p ▸ (h p).2.1)
    obtain ⟨ez, hf⟩ := (pass_iff x z).mp fun p i => by
      rw [← hu, ← ey]
      exact (h p).2.2 i
    rw [ez] at hu
    exact ⟨funext fun p => Prod.ext (congrFun ht p) (Prod.ext (congrFun ez p) (congrFun hu p)), hf⟩
  · rintro ⟨rfl, hf⟩ p
    exact ⟨(sortNet s).trace_check x p, (shiftNet s).trace_check (message x (totals x)) p,
      (pass_iff x _).mpr ⟨rfl, hf⟩ p⟩

end
end Cargo

/-! ## Complexity -/

theorem fast_word_fin (w n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (Fin n) (w := w)

section

variable (s) (w : ℕ)

theorem fast_label : (labelCodec s).Fast w (span s) := fast_word_fin ..

theorem fast_box : (boxCodec s).Fast w (s.B (10^611)) :=
  (fast_bool.prod (fast_label s w)).mono (by diag_bound s)

theorem fast_addr : (addrCodec s).Fast w (s.B (10^612)) :=
  ((fast_box s w).sum (fast_word_fin w s.L)).mono (by diag_bound s)

theorem fast_amt : (amtCodec s).Fast w (s.B (10^612)) :=
  (fast_signed (span s)).mono (by diag_bound s)

theorem fast_letter : (letterCodec s).Fast w (s.B (10^613)) :=
  (((fast_addr s w).prod (fast_amt s w)).equiv _).mono (by diag_bound s)

namespace Cargo

theorem fast_acc : (accCodec s).Fast w (s.B (10^613)) :=
  (fast_signed (accBits s)).mono (by diag_bound s)

theorem fast_bundle : (bundleCodec s).Fast w (s.B (10^614)) :=
  ((fast_letter s w).prod (fast_acc s w)).mono (by diag_bound s)

theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := sorter_depth ..
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le

theorem fast_cert : (certCodec s).Fast w (s.B (peak-gap/30)) :=
  (((sortNet s).fast_trace (fast_letter s w)).prod
    ((fast_pi_fin _ (fast_acc s w)).prod ((shiftNet s).fast_trace (fast_bundle s w)))).mono (by
      rw [pow_ch]
      diag_bound s [sort_depth s, sh_depth s])

end Cargo
end

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem digits_limit {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Digits w S (k+1) (fun a => limit (d a)) := by
  have ht : Bit w S k (fun a => threshold (d a)) :=
    (hd (.inl (.inr (.inl ())))).congr (fun a => by cases d a <;> rfl)
  exact fun i => ht.map (fun b => (b.toNat : ℤ).testBit i)

theorem easy_letter_iff {f : σ → Letter s} :
    (letterCodec s).Easy w S k f ↔
      (addrCodec s).Easy w S k (fun a => (f a).addr) ∧
      (amtCodec s).Easy w S k (fun a => (f a).amt) := easy_equiv_iff.trans easy_prod_iff

namespace Cargo

theorem test_letter_le {f g : σ → Letter s}
    (hf : (letterCodec s).Easy w S 1 f) (hg : (letterCodec s).Easy w S 1 g) :
    Test w S (s.B (10^615)) (fun a => f a ≤ g a) := by
  obtain ⟨fx, fy⟩ := easy_letter_iff.mp hf
  obtain ⟨gx, gy⟩ := easy_letter_iff.mp hg
  refine (((fx.order_lt gx).or ((fx.eq gx).and (fy.order_le gy))).congr ?_).mono
    (by diag_bound s [(fast_addr s w).len_le, (fast_amt s w).len_le])
  intro a
  change _ ↔ (f a).rank ≤ (g a).rank
  rw [Prod.Lex.le_iff]
  simp only [Letter.rank, ofLex_toLex, EmbeddingLike.apply_eq_iff_eq]
  rfl

variable {p : σ → s.pid}

open Classical

theorem test_step {x y : σ → Bundle s} (hp : s.pidCodec.Easy w S 1 p)
    (hx : (bundleCodec s).Easy w S 1 x) (hy : (bundleCodec s).Easy w S 1 y) (i : Pos (ch s)) :
    Test w S (s.B (10^620)) (fun a => Step (slot s _ (p a, i)) (x a) (y a)) := by
  obtain ⟨xd, xm⟩ := easy_letter_iff.mp hx.fst
  obtain ⟨yd, _⟩ := easy_letter_iff.mp hy.fst
  let C a := Cut (slot s _ (p a, i)) (x a).1 (y a).1
  have hc : Test w S (s.B (10^615)) C :=
    ((test_slot_zero hp i).or (xd.eq yd).not).mono (by diag_bound s [(fast_addr s w).len_le])
  have hd := Digits.ite hc (.const (k := 0) 0) hy.snd.signed_val
  have hbd a : ((x a).1.amt.val + (if C a then 0 else (y a).2.val)).natAbs ≤ 2^(accBits s + 1) := by
    apply (Int.natAbs_add_le ..).trans
    rw [pow_succ, mul_two]
    apply Nat.add_le_add
    · exact (x a).1.amt.property.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
    · split
      · exact Nat.zero_le _
      · exact (y a).2.property
  have he := hx.snd.signed_val.eq (xm.signed_val.add hd _ hbd) _
    (fun a => (x a).2.property.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) hbd
  have hl := hy.snd.signed_val.le (digits_limit yd) _ (fun a => (y a).2.property)
    (fun _ => (limit_small _).trans (Nat.one_le_two_pow))
  exact (he.and (hc.imp hl)).mono (by diag_bound s)

theorem test {x : σ → CargoBlock s} {v : σ → Dir s → Cert s} (hp : s.pidCodec.Easy w S 1 p)
    (hx : (blockCodec _ (letterCodec s)).Easy w S 1 x)
    (hv : ∀ d, (certCodec s).Easy w S 1 (fun a => v a d)) :
    Test w S (s.B (10^1020)) (fun a => Check (p a) (x a) (v a)) := by
  have hy : (blockCodec _ (bundleCodec s)).Easy w S 1
      (fun a => bundle (v a none).1 (v a none).2.1) :=
    easy_pi_iff.mpr fun i =>
      (((hv none).fst.apply (Fin.last _)).apply i).prod ((hv none).snd.fst.apply i)
  have hstep (i) := test_step hp (hy.apply i) (((hv none).snd.snd.apply (Fin.last _)).apply i) i
  have hsort := (sortNet s).test (v := fun a d => (v a d).1)
    (sorter_quick hp (fun _ _ => test_letter_le)) hx (fun d => (hv d).fst)
  have hshift := (shiftNet s).test (v := fun a d => (v a d).2.2)
    (shift_quick hp (bundleCodec s)) hy (fun d => (hv d).snd.snd)
  exact (hsort.and (hshift.and (test_all_fin hstep))).mono (by
    rw [Net.testCost, pow_ch]
    diag_bound s [sort_depth s, sh_depth s, (fast_letter s w).len_le, (fast_bundle s w).len_le])

end Cargo

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
