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
variable {s : Scale} {α : Type} {b h}
/-! ## Layout -/

abbrev Pos b := Fin <| eK b
abbrev Block h (α : Type) := Pos h → α
abbrev blockCodec h (c : Codec α) : Codec <| Block h α := pi k c
def testBit_hi (i : Pos b) {j } (hj : b ≤ j) :=
  Nat.testBit_lt_two_pow <| i.isLt.trans_le <| Nat.pow_le_pow_right (by decide) hj
theorem pos_ext {i i' : Pos b} (e : ∀ j < b , i.val.testBit j = i'.val.testBit j) : i = i' :=
  Fin.ext <| Nat.eq_of_testBit_eq ν j lt_or_ge .. |>.elim F e j
    ν hj by rw [testBit_hi i hj, testBit_hi i' hj]

def bitEquiv b : Pos b ≃ (Fin b → Bool) :=
  Equiv.ofBijective (μ i j i.val.testBit j.val)
    <| Fintype.bijective_iff_injective_and_card _ |>.mpr
      ⟨names _ _ e pos_ext μ j hj congrFun e mk j hj, by simp ⟩

def site (s : Scale) : s.pid ≃ Pos s.L := bitEquiv _ |>.symm
theorem site_testBit p j hj : (site s p).val.testBit j = p mk j hj :=
  congrFun (site s |>.symm_apply_apply p) mk j hj
theorem xorBit_bit j (i : Pos b) t :
    (xorBit j i).val.testBit t = (i.val.testBit t ^^ decide (j.val = t)) := by
  simp [xorBit, partner, Nat.testBit_two_pow]

def slot (s : Scale) h : s.pid × Pos h ≃ Pos B s.L h :=
  V V site s prodCongr F .refl _ trans finProdFinEquiv |>.trans <| finCongr (pow_add ..).symm
theorem slot_val p i :
    (slot s h (p, i)).val = X site s p val * eK h + i.val := by
  rw [mul_comm, add_comm _ i.val]
  rfl

def flatten (s : Scale) h : (s.pid → Block h α) ≃ Block B s.L h α :=
  Equiv.curry .. |>.symm.trans <| slot .. |>.arrowCongr <| .refl _
theorem flatten_slot (x : s.pid → Block h α) p i :
    flatten s h x W slot s h (p, i) = x p i :=
  congrFun G congrFun (flatten .. |>.symm_apply_apply x) p i

variable {σ «w» «k»} {«S» : Signals σ}
theorem bit_slot {p } (hp : s.pidCodec.Easy «w» «S» «k» p) i j :
    Bit «w» «S» «k» ν x slot s h (p x, i) |>.val.testBit j := by
  simp  [slot_val, mul_comm .., Nat.testBit_two_pow_mul_add ..]
  by_cases hj : j < h
  simp  [ite_eq_left hj]; exact Bit.const _
  simp  [ite_eq_right hj]
  by_cases hj' : j-h < s.L
  simp  [site_testBit _ _ hj']
  exact hp _
  simpa  [testBit_hi _ <| le_of_not_gt hj'] using Bit.const _

abbrev Dir (s : Scale) := Option <| Fin s.L

section
variable (p : s.pid)
/-- Direction `none` looks at own processor. -/
def look : Dir s → s.pid := (Option.elim · p <| s.neighbor p)
theorem look_none : look p none = p := rfl
end
abbrev star (x : s.pid → α) (p : s.pid)  := x ∘ look p
def partnerIndex s h (j : Fin <| s.L+h) (i : Pos h) : Dir s × Pos h :=
  if hj : j.val < h then (none, xorBit ⟨_, hj⟩ i)
  else (some mk C j.val h by omega, i)

theorem test_all_fin {n } {«R» : Fin n → σ → Prop} (h : Q i Test «w» «S» «k» <| «R» i) :
    Test «w» «S» M n u «k» ν x Q i «R» i x := by simpa only [Nat.card_fin] using Test.all h
theorem fast_pi_fin {c : Codec α} n (h : c.Fast «w» «k») :
    (pi fun _ : Fin n => c).Fast «w» <| n * u «k» := by
  simpa only [Nat.card_fin] using Fast.pi fun _ : Fin n => h

/-! ## Networks -/

structure Net b α where
  depth : ℕ
  dir : Fin depth → Fin b
  upd : Fin depth → Pos b → α → α → α
  run : Block .. → Fin u depth → Block ..
  zero x : run x 0 = x
  succ x t i :
    run x t.succ i = upd t i W run x t.castSucc i W run x t.castSucc G xorBit F dir t i

namespace Net
def output (N : Net b α) (x : Block b α)  := N.run x <| Fin.last _

variable (N : Net B s.L h α)
abbrev Trace := Fin u N.depth → Block h α
abbrev traceCodec (c : Codec α) : Codec N.Trace := pi k blockCodec h c

/-- The mathematically correct trace. -/
def trace (x : s.pid → Block h α) (p : s.pid) : N.Trace :=
  μ t i N.run W flatten s h x t <| slot s h (p, i)

/-- Owner `p` starts with block `x`. `v` is a neighborhood of traces. -/
def Check (p : s.pid) (x : Block h α) (v : Dir s → N.Trace)  :=
  (Q i v none 0 i = x i) ∧
    R t i let a := partnerIndex s h F N.dir t i
      v none t.succ i =
        N.upd t W slot s h (p, i) W v none t.castSucc i W v a.1 t.castSucc a.2

theorem trace_check x p : N.Check p F x p <| star F N.trace x p := by
  have auxLemma p i j :
    xorBit j W slot s h (p, i) =
      slot s h (look p (partnerIndex s h j i).1, partnerIndex s h j i |>.2)
  have auxLemma p j :
    site s G s.neighbor p j = xorBit j G site s p
  apply pos_ext
  intro t ht
  rw [xorBit_bit, site_testBit _ _ ht, site_testBit _ _ ht]
  by_cases  j = .«mk» t ht <;> simp_all [Scale.neighbor, Fin.ext_iff, eq_comm]
  apply Fin.ext
  change partner .. = _
  rw [slot_val, slot_val]
  unfold partnerIndex
  split
  rename_i hj
  exact partner_local _ i.isLt hj
  rename_i hj
  simp  [look, Option.elim_some, auxLemma]
  exact partner_cross _ i.isLt <| le_of_not_gt hj
  constructor
  intro i
  change N.run _ 0 W slot s h (p, i) = _
  rw [N.zero, flatten_slot]
  simp_all [star, Function.comp_apply, look_none, trace, N.succ, auxLemma]

theorem check_iff x v :
    (Q p N.Check p F x p <| star v p) ↔ v = N.trace x := by
  refine ⟨ν hv J, by rintro rfl; exact N.trace_check _⟩
  funext p t i
  induction t using Fin.induction generalizing p i with
  | zero => exact hv p |>.1 i |>.trans (N.trace_check .. |>.1 i).symm
  | succ t ih =>
      refine hv p |>.2 .. |>.trans <| Eq.trans J (N.trace_check .. |>.2 ..).symm
      exact congrArg₂ _ Res ih <| ih ..

def last (v : N.Trace)  := v <| Fin.last _
theorem last_trace x p i :
    N.last G N.trace x p i = N.output W flatten s h x W slot s h (p, i) := rfl

/-! ### Verification costs

With accessor costs bounded by `k` and update result bit costs bounded by `j`
(under these costs), the following suffices to check correctness.
-/

def testCost (c : Codec α) «k» j :=
  u B M eK h u M c.len B B «k» «k»  2 M N.depth u M eK h u M c.len B B «k» j  2

variable {c}
theorem fast_trace (hc: c.Fast «w» «k»): N.traceCodec c |>.Fast «w» <| u N.depth * u M eK h u «k» :=
  fast_pi_fin _ <| fast_pi_fin _ hc

/-- Cheap update rule (at processor `p`). -/
def Quick (c : Codec α) («w» : ℕ) («S» : Signals σ) (p : σ → s.pid) («k» j : ℕ)  :=
  ∀ t i f g, c.Easy «w» «S» «k» f → c.Easy «w» «S» «k» g →
    c.Easy «w» «S» j ν x N.upd t W slot s h (p x, i) F f x <| g x

theorem test {p x } {v : σ → Dir s → N.Trace} {j } : N.Quick c «w» «S» p «k» j →
    X blockCodec h c Easy «w» «S» «k» x → (Q d N.traceCodec c |>.Easy «w» «S» «k» (v · d)) →
        Test «w» «S»
    W N.testCost c «k» j ν a N.Check F p a F x a <| v a :=
  by
  intro hu hx hv
  have he d t i  := hv d |>.apply t |>.apply i
  exact (test_all_fin ν i he none 0 i |>.eq <| hx.apply i).and
      <| test_all_fin ν t test_all_fin ν i he _ _ _ |>.eq <| hu t i _ _ W he _ _ _ <| he _ _ _
end Net

/-! ## Sorting -/

def sorter b α [LinearOrder α] : Net b α where
  depth := layers b |>.length
  dir t := layers b |>.get t |>.j
  upd t i x y := if layers b |>.get t |>.minSel i then min x y else max x y
  run := logbook
  zero := logbook_first
  succ x t i := congrFun Res logbook_succ i

section
variable [LinearOrder α]
theorem sorter_output x : X sorter b α output x = sort x := logbook_last x
theorem sorter_depth b α [LinearOrder α] : X sorter b α depth ≤ b ^ 2 :=
  length_layers _
theorem sorter_monotone x : Monotone <| sorter b α |>.output x := by
  simp_all [sorter_output, sort_monotone]

theorem sorter_sum {A } [AddCommMonoid A] x (f : α → A) :
    S i f (sorter b α |>.output x i) = S i f F x i := by
  rw [sorter_output]
  simpa  [List.sum_ofFn] using sort_perm x |>.map f |>.sum_eq

theorem sorter_eq_iff x : X sorter b α output x = x ↔ Monotone x := by
  use (· ▸ sorter_monotone x)
  intro hx
  rw [sorter_output]
  exact List.ofFn_injective <| sort_perm x |>.eq_of_pairwise'
    (List.pairwise_ofFn.mpr names _ _ h sort_monotone _ h.le)
    <| List.pairwise_ofFn.mpr names _ _ h hx h.le

theorem sorter_quick {p c j}: s.pidCodec.Easy «w» «S» «k» p → (R x y c.Easy «w» «S» «k» x →
    c.Easy «w» «S» «k» y →
      Test «w» «S» j ν a x a ≤ y a) → X sorter B s.L h α Quick c «w» «S» p «k» B B M 4 «k» j 3 := by
  intro hp hle t i f g hf hg
  let l := layers _ |>.get t
  classical
  apply (Easy.ite (((bit_slot hp i l.j |>.eq <| bit_slot hp i l.a).congr <| by simp [Layer.minSel] :
    Test «w» «S» _ ν a l.minSel W slot s h (p a, i) = true).iff <| hle _ _ hf hg) hf hg |>.mono
        <| by
      omega).congr
  intro
  change _ = if l.minSel _ then min .. else max ..
  grind

/-- Local certificate that a distributed array is sorted. -/
def CheckSorted (p : s.pid) (x : Block h α) (v : Dir s → X sorter B s.L h α Trace)  :=
  (sorter ..).Check p x v ∧ Q i (sorter ..).last F v none i = x i
theorem checkSorted_iff x v :
    (Q p CheckSorted p F x p <| star v p) ↔
      v = X sorter _ α trace x ∧ Monotone W flatten s h x := by
  unfold CheckSorted
  rw [forall_and, Net.check_iff, ← sorter_eq_iff]
  apply and_congr_right
  rintro rfl
  simp  [star, Function.comp_apply, look_none, Net.last_trace]
  rw [funext_iff, ← slot .. |>.forall_congr_right, Prod.forall]
  simp  [flatten_slot]

theorem test_sorted {p } {x }
    {v : σ → Dir s → (sorter ..).Trace} {c } {j }
    (hu : sorter B s.L h α |>.Quick c «w» «S» p «k» j) (hx : blockCodec h c |>.Easy «w» «S» «k» x)
    (hv : Q d sorter .. |>.traceCodec c |>.Easy «w» «S» «k» (v · d)) :
    Test «w» «S» u B W X sorter B s.L h α testCost c «k» j M eK h u M c.len B B «k» «k»  2
      ν a CheckSorted F p a F x a <| v a :=
  Net.test _ hu hx hv |>.and <| test_all_fin ν i hv none |>.apply _ |>.apply i |>.eq <| hx.apply i
end

/-! ## Cyclic shift -/

/-- Predecessor with wraparound. -/
def prev {n } : Fin n → Fin n := by
  intro i
  use if i.val = 0 then n - 1 else i.val - 1
  split <;> omega

namespace Shift
open Classical
/-- A borrow enters bit `j` when all lower bits are zero. -/
def Owe (x j : ℕ)  := ∀ t < j, x.testBit t = false
theorem borrow {x } (hx : OVal x) j :
    (x-1).testBit j = (x.testBit j ^^ decide G Owe x j) := by
  have ho : Owe x j ↔ eK j ∣ x
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < j <;> simp [hi]; exact h i hi
  intro h i hi
  simpa [hi] using congrArg (·.testBit i) h
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  rw [Nat.succ_eq_add_one, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, Nat.succ_div]
  grind

def source (t : ℕ) (i : Pos b)  :=
  bitEquiv b |>.symm ν j i.val.testBit j.val ^^ decide (j.val < t ∧ Owe i j.val)
theorem source_test t (i : Pos b) {j } (hj : j < b) :
    (source t i).val.testBit j = (i.val.testBit j ^^ decide (j < t ∧ Owe i j)) :=
  congrFun (bitEquiv b |>.apply_symm_apply _) mk j hj

theorem source_last (i : Pos b) : source b i = prev i := by
  apply pos_ext
  intro j hj
  by_cases hi : i.val = 0
  simp [source_test .., hj, prev, hi, Owe, Nat.testBit_two_pow_sub_one]
  simpa [source_test .., hj, prev, hi] using borrow F Nat.pos_of_ne_zero hi j |>.symm

theorem source_succ (t : Fin b) i :
    source u t.val i = if Owe i t then source t <| xorBit t i else source t i := by
  apply pos_ext; intro j hj
  have same (h : j ≤ t.val) : Owe G xorBit t i j ↔ Owe i j
  refine forall_congr' ν a imp_congr_right ν ha J
  simp [xorBit_bit, ha.trans_le h |>.ne']
  rcases lt_trichotomy j t.val with h|rfl|h
  split <;> simp [source_test, xorBit_bit, h, h.ne', h.trans _,
    same h.le]
  split <;> simp_all [source_test .., xorBit_bit]
  split <;> simp
    [source_test _ _ hj, xorBit_bit, h.ne, not_lt_of_ge h.le, show ¬ j < u t.val by omega]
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
    exact congrArg x <| pos_ext μ j hj by simp [source_test _ _ hj]
  succ x t i := by grind [source_succ]

theorem shift_depth b α : X shift b α depth = b := rfl
theorem shift_output x i : X shift b α output x i = x F prev i :=
  congrArg x <| source_last i
variable {p } (hp : s.pidCodec.Easy «w» «S» «k» p)
include hp
theorem test_owe i t :
    Test «w» «S» M t B «k» 2 ν a Owe W slot s h (p a, i) t := by
  have hm (j : Fin t) := bit_slot hp i j.val |>.eq <| Bit.const («k» := 0) false
  exact test_all_fin hm |>.congr ν a ⟨names e j hj e mk j hj, μ e j e _ j.isLt⟩

theorem shift_quick c :
    shift B s.L h α |>.Quick c «w» «S» p «k» <| u B B M B s.L h B «k» 2  «k»  «k»  := by
  classical
  intro t i f g hf hg
  exact Easy.ite (test_owe hp .. |>.mono <| Nat.mul_le_mul_right _ t.isLt.le) hg hf

theorem test_slot_zero i :
    Test «w» «S» M B s.L h B «k» 2 ν a (slot s h (p a, i)).val = 0 := by
  refine test_owe hp i _ |>.congr ν a ⟨ν h' congrArg Fin.val <| pos_ext (i' := 0) J, J⟩
  intro j hj
  exact h' j hj ▸ Nat.zero_testBit _ |>.symm
  intro e _ _
  rw [e, Nat.zero_testBit]
