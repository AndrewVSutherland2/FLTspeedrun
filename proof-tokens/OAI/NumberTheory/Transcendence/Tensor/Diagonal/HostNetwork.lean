-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
import OAI.NumberTheory.Transcendence.Shared.Batcher

/-!
# Distributed verification of traces

We are constructing the diagonalizing host. The state guessed at each
processor will include blocks of records; the global specifications
include sorting and scanning copies of the distributed records. We need
the host tensors to check these specs from data in their immediate
neighborhoods, at bounded costs, and with unique trace witnesses.

Here we formalize this for **networks**. Each layer is given by
an update rule on each entry which can peek at the partner (index
toggling one bit). Records are distributed in blocks at processors
of the hypercube, so layer correctness is checkable locally.

Our networks:

* distributed Batcher sorting from the VP vs VNP release;
* cyclic shift to access predecessor (so we can verify a recurrence
  in a scan of the array).

Thus the traces and their verification can be very simple: logarithmic
or squared-logarithmic layers and direct checks of each update.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec Batcher
variable {s : Scale} {α : Type} {b h : ℕ}
/-! ## Layout -/

abbrev Pos b := Fin <| 2 ^ b
abbrev Block h (α : Type) := Pos h → α
abbrev blockCodec h (c : Codec α) : Codec <| Block h α := pi fun _ => c
theorem testBit_hi (i : Pos b) {j } (hj : b ≤ j) : i.val.testBit j = false :=
  Nat.testBit_lt_two_pow <| i.isLt.trans_le <| Nat.pow_le_pow_right (by decide) hj
theorem pos_ext {i i' : Pos b} (e : ∀ j < b , i.val.testBit j = i'.val.testBit j) : i = i' :=
  Fin.ext <| Nat.eq_of_testBit_eq fun j => (lt_or_ge ..).elim (e j)
    fun hj => by rw [testBit_hi i hj, testBit_hi i' hj]

def bitEquiv b : Pos b ≃ (Fin b → Bool) :=
  Equiv.ofBijective (fun i j => i.val.testBit j.val)
    <| (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => pos_ext fun j hj => congrFun e ⟨j, hj⟩, by simp ⟩

def site (s : Scale) : s.pid ≃ Pos s.L := (bitEquiv _).symm
theorem site_testBit p j hj : (site s p).val.testBit j = p ⟨j, hj⟩ :=
  congrFun ((site s).symm_apply_apply p) ⟨j, hj⟩
theorem xorBit_bit j (i : Pos b) t :
    (xorBit j i).val.testBit t = (i.val.testBit t ^^ decide (j.val = t)) := by
  simp [xorBit, partner, Nat.testBit_two_pow]

theorem site_neighbor p j :
    site s (s.neighbor p j) = xorBit j (site s p) := by
  apply pos_ext
  intro t ht
  rw [xorBit_bit, site_testBit _ _ ht, site_testBit _ _ ht]
  by_cases  j = .mk t ht <;> simp_all [Scale.neighbor, Fin.ext_iff, eq_comm]

def slot (s : Scale) h : s.pid × Pos h ≃ Pos (s.L+h) :=
  (((site s).prodCongr <| .refl _).trans finProdFinEquiv).trans <| finCongr (pow_add ..).symm
theorem slot_val p i :
    (slot s h (p, i)).val = (site s p).val * 2^h + i.val := by
  rw [mul_comm, add_comm _ i.val]
  rfl

def flatten (s : Scale) h : (s.pid → Block h α) ≃ Block (s.L+h) α :=
  (Equiv.curry ..).symm.trans <| (slot ..).arrowCongr <| .refl _
theorem flatten_slot (x : s.pid → Block h α) p i :
    flatten s h x (slot s h (p, i)) = x p i :=
  congrFun (congrFun ((flatten ..).symm_apply_apply x) p) i

variable {σ : Type} {w k : ℕ} {S : Signals σ}
theorem bit_slot {p } (hp : s.pidCodec.Easy w S k p) i j :
    Bit w S k fun x => (slot s h (p x, i)).val.testBit j := by
  simp  [slot_val, mul_comm .., Nat.testBit_two_pow_mul_add ..]
  by_cases hj : j < h
  simp  [ite_eq_left hj]; exact Bit.const _
  simp  [ite_eq_right hj]
  by_cases hj' : j-h < s.L
  simp  [site_testBit _ _ hj']
  exact hp _
  simpa  [testBit_hi _ <| le_of_not_gt hj'] using Bit.const _

abbrev Dir (s : Scale) := Option <| Fin s.L

/-- Direction `none` looks at own processor. -/
def look (p : s.pid) : Dir s → s.pid := fun d => Option.elim d p <| s.neighbor p
theorem look_none (p : s.pid) : look p none = p := rfl
abbrev star (x : s.pid → α) (p : s.pid)  := x ∘ look p
def partnerIndex s h (j : Fin <| s.L+h) (i : Pos h) : Dir s × Pos h :=
  if hj : j.val < h then (none, xorBit ⟨_, hj⟩ i)
  else (some ⟨j.val-h, by omega⟩, i)

theorem xorBit_slot p i j :
    xorBit j (slot s h (p, i)) =
      slot s h (look p (partnerIndex s h j i).1, (partnerIndex s h j i).2) := by
  apply Fin.ext
  change partner .. = _
  rw [slot_val, slot_val]
  unfold partnerIndex
  split
  rename_i hj
  exact partner_local _ i.isLt hj
  rename_i hj
  simp  [look, Option.elim_some, site_neighbor]
  exact partner_cross _ i.isLt <| le_of_not_gt hj

theorem test_all_fin {n } {R : Fin n → σ → Prop} (h : ∀ i, Test w S k <| R i) :
    Test w S (n*(k+1)) fun x => ∀ i, R i x := by simpa only [Nat.card_fin] using Test.all h
theorem fast_pi_fin {c : Codec α} n (h : c.Fast w k) :
    (pi fun _ : Fin n => c).Fast w <| n * (k+1) := by
  simpa only [Nat.card_fin] using Fast.pi fun _ : Fin n => h

/-! ## Networks -/

structure Net b α where
  depth : ℕ
  dir : Fin depth → Fin b
  upd : Fin depth → Pos b → α → α → α
  run : Block .. → Fin (depth+1) → Block ..
  zero x : run x 0 = x
  succ x t i :
    run x t.succ i = upd t i (run x t.castSucc i) (run x t.castSucc <| xorBit (dir t) i)

namespace Net
def output (N : Net b α) (x : Block b α)  := N.run x <| Fin.last _

variable (N : Net (s.L+h) α)
abbrev Trace := Fin (N.depth+1) → Block h α
abbrev traceCodec (c : Codec α) : Codec N.Trace := pi fun _ => blockCodec h c

/-- The mathematically correct trace. -/
def trace (x : s.pid → Block h α) (p : s.pid) : N.Trace :=
  fun t i => N.run (flatten s h x) t <| slot s h (p, i)

/-- Owner `p` starts with block `x`. `v` is a neighborhood of traces. -/
def Check (p : s.pid) (x : Block h α) (v : Dir s → N.Trace)  :=
  (∀ i, v none 0 i = x i) ∧
    ∀ t i,
      let a := partnerIndex s h (N.dir t) i
      v none t.succ i =
        N.upd t (slot s h (p, i)) (v none t.castSucc i) (v a.1 t.castSucc a.2)

theorem trace_check x p : N.Check p (x p) <| star (N.trace x) p := by
  constructor
  intro i
  change N.run _ 0 (slot s h (p, i)) = _
  rw [N.zero, flatten_slot]
  simp_all [star, Function.comp_apply, look_none, trace, N.succ, xorBit_slot]

theorem check_iff x v :
    (∀ p, N.Check p (x p) <| star v p) ↔ v = N.trace x := by
  refine ⟨fun hv => ?_, by rintro rfl; exact N.trace_check _⟩
  funext p t i
  induction t using Fin.induction generalizing p i with
  | zero => exact ((hv p).1 i).trans ((N.trace_check ..).1 i).symm
  | succ t ih =>
      refine ((hv p).2 ..).trans <| Eq.trans ?_ ((N.trace_check ..).2 ..).symm
      exact congrArg₂ _ (ih ..) <| ih ..

def last (v : N.Trace)  := v <| Fin.last _
theorem last_trace x p i :
    N.last (N.trace x p) i = N.output (flatten s h x) (slot s h (p, i)) := rfl

/-! ### Verification costs

With accessor costs bounded by `k` and update result bit costs bounded by `j`
(under these costs), the following suffices to check correctness.
-/

def testCost (c : Codec α) k j :=
  2^h * (c.len * (k+k+2) + 1) + N.depth * (2^h * (c.len * (k+j+2)+1) + 1) + 1

variable {c : Codec α}
theorem fast_trace (hc : c.Fast w k) : (N.traceCodec c).Fast w <| (N.depth+1) * (2^h * (k+1) + 1) :=
  fast_pi_fin _ <| fast_pi_fin _ hc

/-- Cheap update rule (at processor `p`). -/
def Quick (c : Codec α) (w : ℕ) (S : Signals σ) (p : σ → s.pid) (k j : ℕ)  :=
  ∀ t i f g, c.Easy w S k f → c.Easy w S k g →
    c.Easy w S j fun x => N.upd t (slot s h (p x, i)) (f x) <| g x

theorem test {p } {x } {v : σ → Dir s → N.Trace} {j }
    (hu : N.Quick c w S p k j) (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, (N.traceCodec c).Easy w S k fun a => v a d) :
    Test w S (N.testCost c k j) fun a => N.Check (p a) (x a) <| v a := by
  have he d t i  := ((hv d).apply t).apply i
  exact (test_all_fin fun i => (he none 0 i).eq <| hx.apply i).and <| test_all_fin fun t =>
    test_all_fin fun i => (he _ _ _).eq <| hu t i _ _ (he _ _ _) <| he _ _ _
end Net

/-! ## Sorting -/

def sorter b α [LinearOrder α] : Net b α where
  depth := (layers b).length
  dir t := ((layers b).get t).j
  upd t i x y := if ((layers b).get t).minSel i then min x y else max x y
  run := logbook
  zero := logbook_first
  succ x t i := congrFun (logbook_succ ..) i

section
variable [LinearOrder α]
theorem sorter_output x : (sorter b α).output x = sort x := logbook_last x
theorem sorter_depth b α [LinearOrder α] : (sorter b α).depth ≤ b ^ 2 :=
  length_layers _
theorem sorter_monotone x : Monotone <| (sorter b α).output x := by
  simp_all [sorter_output, sort_monotone]

theorem sorter_sum {A } [AddCommMonoid A] x (f : α → A) :
    ∑ i, f ((sorter b α).output x i) = ∑ i, f (x i) := by
  rw [sorter_output]
  simpa  [List.sum_ofFn] using ((sort_perm x).map f).sum_eq

theorem sorter_eq_iff x : (sorter b α).output x = x ↔ Monotone x := by
  use fun h => h ▸ sorter_monotone x
  intro hx
  rw [sorter_output]
  exact List.ofFn_injective <| (sort_perm x).eq_of_pairwise' 
    (List.pairwise_ofFn.mpr fun _ _ h => sort_monotone _ h.le)
    <| List.pairwise_ofFn.mpr fun _ _ h => hx h.le

theorem sorter_quick {p } {c } {j } (hp : s.pidCodec.Easy w S k p)
    (hle : ∀ x y, c.Easy w S k x → c.Easy w S k y →
      Test w S j fun a => x a ≤ y a) :
    (sorter (s.L+h) α).Quick c w S p k <| 4*k+j+3 := by
  intro t i f g hf hg
  let l := (layers _).get t
  classical
  apply ((Easy.ite ((((bit_slot hp i l.j).eq <| bit_slot hp i l.a).congr <| by simp [Layer.minSel] :
    Test w S _ fun a => l.minSel (slot s h (p a, i)) = true).iff <| hle _ _ hf hg) hf hg).mono <| by
      omega).congr
  intro 
  change _ = if l.minSel _ then min .. else max ..
  grind


/-- Local certificate that a distributed array is sorted. -/
def CheckSorted (p : s.pid) (x : Block h α) (v : Dir s → (sorter (s.L+h) α).Trace)  :=
  (sorter ..).Check p x v ∧ ∀ i, (sorter ..).last (v none) i = x i
theorem checkSorted_iff x v :
    (∀ p, CheckSorted p (x p) <| star v p) ↔
      v = (sorter _ α).trace x ∧ Monotone (flatten s h x) := by
  unfold CheckSorted
  rw [forall_and, Net.check_iff, ← sorter_eq_iff]
  apply and_congr_right
  rintro rfl
  simp  [star, Function.comp_apply, look_none, Net.last_trace]
  rw [funext_iff, ← (slot ..).forall_congr_right, Prod.forall]
  simp  [flatten_slot]

theorem test_sorted {p } {x }
    {v : σ → Dir s → (sorter ..).Trace} {c } {j }
    (hu : (sorter (s.L+h) α).Quick c w S p k j) (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, ((sorter ..).traceCodec c).Easy w S k fun a => v a d) :
    Test w S ((sorter (s.L+h) α).testCost c k j + 2^h * (c.len * (k+k+2)+1)+1)
      fun a => CheckSorted (p a) (x a) <| v a :=
  (Net.test _ hu hx hv).and <| test_all_fin fun i =>
    (((hv none).apply _).apply i).eq <| hx.apply i
end

/-! ## Cyclic shift -/

/-- Predecessor with wraparound. -/
def prev {n } (i : Fin n) : Fin n := by
  use if i.val = 0 then n - 1 else i.val - 1
  split <;> omega

namespace Shift
open Classical
/-- A borrow enters bit `j` when all lower bits are zero. -/
def Owe (x j : ℕ)  := ∀ t < j, x.testBit t = false
theorem borrow {x } (hx : 0 < x) j :
    (x-1).testBit j = (x.testBit j ^^ decide (Owe x j)) := by
  have ho : Owe x j ↔ 2 ^ j ∣ x
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < j <;> simp [hi]; exact h i hi
  intro h i hi
  simpa [hi] using congrArg (fun n  => n.testBit i) h
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  rw [Nat.succ_eq_add_one, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, Nat.succ_div]
  grind

def source (t : ℕ) (i : Pos b)  :=
  (bitEquiv b).symm fun j => i.val.testBit j.val ^^ decide (j.val < t ∧ Owe i j.val)
theorem source_test t (i : Pos b) {j } (hj : j < b) :
    (source t i).val.testBit j = (i.val.testBit j ^^ decide (j < t ∧ Owe i j)) :=
  congrFun ((bitEquiv b).apply_symm_apply _) ⟨j, hj⟩

theorem source_last (i : Pos b) : source b i = prev i := by
  apply pos_ext
  intro j hj
  by_cases hi : i.val = 0
  simp [source_test .., hj, prev, hi, Owe, Nat.testBit_two_pow_sub_one]
  simpa [source_test .., hj, prev, hi] using (borrow (Nat.pos_of_ne_zero hi) j).symm

theorem source_succ (t : Fin b) i :
    source (t.val+1) i = if Owe i t then source t <| xorBit t i else source t i := by
  apply pos_ext; intro j hj
  have same (h : j ≤ t.val) : Owe (xorBit t i) j ↔ Owe i j
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [xorBit_bit, (ha.trans_le h).ne']
  rcases lt_trichotomy j t.val with h|rfl|h
  split <;> simp [source_test _ _ hj, xorBit_bit, h, h.ne', h.trans _,
    same h.le]
  split <;> simp_all [source_test .., xorBit_bit]
  split <;> simp
    [source_test _ _ hj, xorBit_bit, h.ne, not_lt_of_ge h.le, show ¬ j < t.val+1 by omega]
end Shift

open Shift
open Classical in
def shift b α : Net b α where
  depth := b
  dir t := t
  upd t i a y := if Owe i t then y else a
  run x t i := x <| source t i
  zero x := by
    funext 
    exact congrArg x <| pos_ext fun j hj => by simp [source_test _ _ hj]
  succ x t i := by grind [source_succ]

theorem shift_depth b α : (shift b α).depth = b := rfl
theorem shift_output x i : (shift b α).output x i = x (prev i) :=
  congrArg x <| source_last i
theorem test_owe {p } (hp : s.pidCodec.Easy w S k p) i t :
    Test w S (t*(k+2)) fun a => Owe (slot s h (p a, i)) t := by
  have hm (j : Fin t) := (bit_slot hp i j.val).eq <| Bit.const (k := 0) false
  exact (test_all_fin hm).congr fun a => ⟨fun e j hj => e ⟨j, hj⟩, fun e j => e _ j.isLt⟩

theorem shift_quick {p } (hp : s.pidCodec.Easy w S k p) c :
    (shift (s.L+h) α).Quick c w S p k <| (s.L+h)*(k+2)+k+k+1 := by
  classical
  intro t i f g hf hg
  exact Easy.ite ((test_owe hp ..).mono <| Nat.mul_le_mul_right _ t.isLt.le) hg hf

theorem test_slot_zero {p } (hp : s.pidCodec.Easy w S k p) i :
    Test w S ((s.L+h)*(k+2)) fun a => (slot s h (p a, i)).val = 0 := by
  refine (test_owe hp i _).congr fun a => ⟨fun h' => congrArg Fin.val <| pos_ext (i' := 0) ?_, ?_⟩
  intro j hj
  exact h' j hj ▸ (Nat.zero_testBit _).symm
  intro e _ _
  rw [e, Nat.zero_testBit]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
