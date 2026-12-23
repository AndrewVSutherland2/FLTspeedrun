import OAI.NumberTheory.Transcendence.Shared.Batcher
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBProfile
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostNetwork.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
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
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCargo.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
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
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostPacket.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Packets and plans

We define a universal signed count for the diagonalizing host.

* A packet will, in a simulation, stand for a row of the simulated soup,
  or blank, or an exterior contribution (the use of an input bit in the soup).
  Accordingly it can carry a label, a weight and an
  array of contributions to the charges.
* A plan is one site's block of ordinary packets, with one additional exterior
  packet. In the count we sum over assignments of plans to sites. We ask
  that the distributed array of ordinary packets be sorted (thus summing
  effectively over multisets) and that the charge totals satisfy
  the constraints at their addresses.
* Additionally we require that each packet be **permitted**, according
  to the input bits (which will describe the soup). By the pair lifting
  identity this looks like:
   - The packet consists of the data listed above (the payload), and a script.
   - There is a list of requests depending on this packet and (if exterior)
     the actual site's input data. The requests ask that specific input bits
     be true. The packet is permitted if all its requests are honored.
   - For a given soup we will choose input bits such that the permitted
     packets are in bijection with the options in the simulation.
* Here we also show that all these checks on plans except the sorting amount
  to **one cargo check** on blocks of letters computed cheaply by the sites.
  To incorporate requests, use additive scores on input bits.
-/
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostSimulate.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec Batcher
section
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
  simp [xorBit,  Nat.testBit_two_pow]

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
abbrev star (x : s.pid → α) p   := x ∘ look p

def partnerIndex s h (j : Fin <| s.L+h) (i : Pos h) : Dir s × Pos h :=
  if hj : j.val < h then (none, xorBit ⟨_, hj⟩ i)
  else (some mk C j.val h by omega, i)

theorem test_all_fin {n } {«R» : Fin n → σ → Prop} (h : Q i Test «w» «S» «k» <| «R» i) :
    Test «w» «S» M n u «k» ν x Q i «R» i x := by simpa  using Test.all h

theorem fast_pi_fin {c : Codec α} n (h : c.Fast «w» «k») :
    (pi fun _ : Fin n => c).Fast «w» <| n * u «k» := by
  simpa  using Fast.pi fun _ : Fin n => h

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
def output (N : Net b α) x   := N.run x <| Fin.last _
variable (N : Net B s.L h α)
abbrev Trace := Fin u N.depth → Block h α
abbrev traceCodec (c : Codec α) : Codec N.Trace := pi k blockCodec h c

/-- The mathematically correct trace. -/
def trace (x : s.pid → Block h α) (p : s.pid) : N.Trace :=
  μ t i N.run W flatten s h x t <| slot s h (p, i)

/-- Owner `p` starts with block `x`. `v` is a neighborhood of traces. -/
def Check (p : s.pid) (x : Block ..) (v : Dir s → N.Trace)  :=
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
  simp  [look,  auxLemma]
  exact partner_cross _ i.isLt <| le_of_not_gt hj
  constructor
  intro i
  change N.run _ 0 W slot s h (p, i) = _
  rw [N.zero, flatten_slot]
  simp_all [ look_none, trace, N.succ]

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
def Quick (c : Codec α) «w» «S»  (p : σ → s.pid) «k» j   :=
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
  length_phases ..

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
  apply (Easy.ite (((bit_slot hp i l.j |>.eq <| bit_slot hp i l.a).congr <| by simp [Layer.minSel] :
    Test «w» «S» _ ν a l.minSel W slot s h (p a, i) = true).iff <| hle _ _ hf hg) hf hg |>.mono
        <| by
      omega).congr
  intro
  change _ = if l.minSel _ then min .. else max ..
  grind

/-- Local certificate that a distributed array is sorted. -/
def CheckSorted (p : s.pid) (x : Block h α) v   :=
  (sorter ..).Check p x v ∧ Q i (sorter ..).last F v none i = x i

theorem checkSorted_iff x v :
    (Q p CheckSorted p F x p <| star v p) ↔
      v = X sorter _ α trace x ∧ Monotone W flatten s h x := by
  unfold CheckSorted
  rw [forall_and, Net.check_iff, ← sorter_eq_iff]
  apply and_congr_right
  rintro rfl
  simp  [ look_none, Net.last_trace]
  rw [funext_iff, ← slot .. |>.forall_congr_right]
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
  have ho : Owe .. ↔ eK j ∣ x
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < j <;> simp [hi]; exact h i hi
  intro h i hi
  simpa [hi] using congrArg (·.testBit i) h
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  rw [ Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, Nat.succ_div]
  grind

def source t  (i : Pos b)  :=
  bitEquiv b |>.symm ν j i.val.testBit j.val ^^ decide (j.val < t ∧ Owe i j.val)

theorem source_test t (i : Pos b) {j } (hj : j < b) :
    (source t i).val.testBit j = (i.val.testBit j ^^ decide (j < t ∧ Owe i j)) :=
  congrFun (bitEquiv b |>.apply_symm_apply _) mk j hj

theorem source_last (i : Pos b) : source b i = prev i := by
  apply pos_ext
  intro j hj
  by_cases hi : i.val = 0
  simp [source_test .., hj, prev, hi, Owe]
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
end
section
set_option exponentiation.threshold 6000
variable (s : Scale)

/-- Bit length for amounts and labels. -/
def span := s.B <| 10^610

/-- Log letters per site. -/
def ch := C peak  cap gap 20 * s.T
theorem pow_ch : 2 ^ ch s = s.B C peak  cap gap 20 := s.B_eq _ |>.symm
abbrev Label := Fin F span s → Bool
abbrev labelCodec : Codec <| Label s := word _

/-- Address used to model a soup coordinate; includes threshold. -/
abbrev Box := Bool × Label s
abbrev boxCodec : Codec <| Box s := bool.prod <| labelCodec s

/-- Boxes carry all soup constraints. The remaining addresses count requests. -/
abbrev Addr := Box s ⊕ s.pid
abbrev addrCodec : Codec <| Addr s := boxCodec s |>.sum s.pidCodec
abbrev Amt := Signed <| span s
abbrev amtCodec : Codec <| Amt s := signed _

structure Letter where
  addr : Addr s
  amt : Amt s

def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun l := (l.addr, l.amt)
  invFun p := mk p.1 p.2

 

abbrev letterCodec := V V addrCodec s prod F amtCodec s equiv <| letterEquiv s
variable {s}

def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false
def limit (d : Addr s) : ℤ := threshold d |>.toNat
variable (l : Letter s)
def charge d   := postAt l.addr l.amt.val d
theorem charge_eq_zero {d} (h : d ≠ l.addr) : charge l d = 0 := ite_eq_right h

/-- Our global condition on a collection of letter blocks. -/
def Fits (x : s.pid → Block F ch s F Letter s)  := Q d S p S i charge G x p i d ≤ limit d
namespace Letter
def rank  := toLex (addrCodec s |>.encNat l.addr, amtCodec s |>.encNat l.amt)

instance : LinearOrder <| Letter s :=
  LinearOrder.lift' rank names _ _ h let h1 := Prod.mk.inj <| toLex.injective h
    letterEquiv s |>.injective <| Prod.ext
      (addrCodec s |>.encNat.injective h1.1)
      <| amtCodec s |>.encNat.injective h1.2

theorem addr_middle {l m n : Letter s} : l ≤ m → m ≤ n → l.addr = n.addr → l.addr = m.addr :=
  names hl hn e addrCodec s |>.encNat.injective <| le_antisymm W Prod.Lex.monotone_fst _ _ hl
    <| e ▸ Prod.Lex.monotone_fst _ _ hn
end Letter
namespace Cargo
abbrev b s := s.L + ch s
def accBits s := b s + span s
abbrev Acc s := Signed <| accBits s
abbrev accCodec s : Codec <| Acc s := signed _
abbrev Bundle s := Letter s × Acc s
abbrev bundleCodec s : Codec <| Bundle s := letterCodec s |>.prod <| accCodec s

/-- New segment? -/
def Cut (i : Pos <| b s) (l m : Letter s)  := i.val = 0 ∨ l.addr ≠ m.addr
open Classical

/-- The accumulator recurrence plus the test at segment end. -/
def Step i (curr before : Bundle s)  :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)
section
variable (a : Block F b s F Letter s)

/-- Correct accumulator value on a sorted array. -/
def running (i : Pos <| b s) : Acc s :=
  by
  use ∑ j ∈ Finset.Iic i, charge F a j V a i addr
  apply Int.natAbs_sum_le .. |>.trans
  apply Finset.sum_le_sum (g := k 2 ^ span s) _ |>.trans
  simpa [accBits, pow_add] using i.isLt
  intro j _
  rw [charge, postAt_apply]
  split <;> simp [a j |>.amt.property]
variable (ha : Monotone a)
include ha

theorem total_at_cut {i} (hc : Cut i F a i <| a <| prev i) :
    X running a F prev i val = S j charge F a j V a F prev i addr := by
  refine Finset.sum_subset F Finset.subset_univ _ names j _ hj charge_eq_zero _ ν e J
  simp only [Finset.mem_Iic, Fin.le_def, prev] at hj
  split at hj
  omega
  next hi =>
    have hp : V prev i val = i.val - 1 := ite_eq_right hi
    exact hc.resolve_left hi (Letter.addr_middle (ha <| show V prev i val ≤ i.val by omega)
      (ha <| show i.val ≤ j.val by omega) e).symm

theorem steps_iff (z : Block ..) :
    (Q i Step i (a i, z i) (a <| prev i, z <| prev i)) ↔
      z = running a ∧ Q d S i charge F a i d ≤ limit d := by
  have auxLemma _ i :
    X running a i val = (a i).amt.val +
      if Cut i F a i <| a <| prev i then 0 else X running a F prev i val
  have auxLemma l  : charge l l.addr = l.amt.val
  simp [charge, postAt_apply]
  dsimp  [running]
  rw [Finset.Iic_eq_cons_Iio, Finset.sum_cons, auxLemma]
  congr
  by_cases hi : i.val = 0
  exact ite_eq_left (show Cut .. from .inl hi) ▸ Finset.sum_eq_zero μ j hj by
    simp only [Finset.mem_Iio, Fin.lt_def] at hj; omega
  have hp : V prev i val = i.val - 1 := ite_eq_right hi
  rw [(by grind : Finset.Iio i = Finset.Iic F prev i)]
  split
  next hc =>
    refine Finset.sum_eq_zero μ j hj charge_eq_zero _ ν e hc.resolve_left hi J
    exact e.trans <| Letter.addr_middle w ha Finset.mem_Iic.mp hj
      (ha <| show V prev i val ≤ i.val by omega) e.symm
  next hn => simp  [ Cut] at hn; rw [hn.2]
  constructor
  intro h
  have e : z = running a
  funext i
  induction i using wellFounded_lt (α := Pos _).induction with
  | _ i ih =>
    apply Subtype.ext
    apply (h i).1.trans
    rw [auxLemma ha]
    split
    rfl
    next hn =>
      have hi : i.val ≠ 0 := (hn <| Or.inl ·)
      let localVal := prev i
      have hp : localVal.val = i.val - 1 := ite_eq_right hi
      rw [ih _ <| show localVal.val < i.val by omega]
  use e
  subst z
  intro d
  by_cases hd : E j d = V a j addr
  obtain ⟨i, hc, rfl⟩ : E i Cut i F a i w a prev i ∧ d = V a F prev i addr
  obtain ⟨j, hj, hmax⟩ := Finset.univ.filter _ |>.exists_max_image Fin.val
    <| by simpa [Finset.Nonempty]
  have e := Finset.mem_filter.mp hj |>.2
  by_cases hl : u j.val < 2^ b s
  let i := (.«mk» _ hl : Pos _)
  use i
  use Or.inr ν h Nat.not_succ_le_self j.val
    <| hmax i <| Finset.mem_filter.mpr mk F Finset.mem_univ _ e.trans h.symm, e
  use 0, Or.inl rfl
  rwa [(Fin.ext <| by simp [prev]; omega : prev 0 = j)]
  simpa  [ total_at_cut a ha hc] using h i |>.2 hc
  exact Finset.sum_eq_zero (μ j _ charge_eq_zero _ (hd ⟨j, ·⟩)) ▸
      F Int.natCast_nonneg _
  rintro ⟨rfl, h⟩ i
  use auxLemma ha i, ν hc total_at_cut a ha hc |>.le.trans <| h _
end

/-! ## Certificate -/

abbrev sortNet s := sorter B s.L F ch s <| Letter s
abbrev shiftNet s := shift B s.L F ch s <| Bundle s
abbrev CargoBlock s := Block F ch s <| Letter s
abbrev AccBlock s := Block F ch s <| Acc s
abbrev Cert s := V sortNet s Trace × AccBlock s × V shiftNet s Trace

abbrev certCodec s : Codec <| Cert s :=
  w V V sortNet s traceCodec F letterCodec s prod X blockCodec _ F accCodec s prod w V shiftNet s
      traceCodec bundleCodec s

def bundle : V sortNet s Trace → AccBlock s → Block F ch s F Bundle s :=
  names t z i (sortNet s |>.last t i, z i)

def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s)  :=
  let y := bundle (v none).1 (v none).2.1
  V sortNet s Check p x (v · |>.1) ∧
  V shiftNet s Check p y (ν d (v d).2.2) ∧
  Q i Step W slot s _ (p, i) F y i <| shiftNet s |>.last (v none).2.2 i
variable (x : s.pid → CargoBlock s)
def sorted := sortNet s |>.output <| flatten s _ x
def totals := flatten .. |>.symm <| running <| sorted x
def message (z : s.pid → AccBlock s) p := bundle (sortNet s |>.trace x p) <| z p

def cert (p : s.pid) : Cert s :=
  (sortNet s |>.trace x p, totals x p, shiftNet s |>.trace G message x F totals x p)

theorem pass_iff z :
    (R p i Step W slot s _ (p, i) (message x z p i)
      <| shiftNet s |>.last (shiftNet s |>.trace G message x z p) i) ↔
      z = totals x ∧ Fits x := by
  have sum d : S i charge G sorted x i d = S p S i charge G x p i d
  apply (sorter_sum _ (charge · d)).trans
  rw [← slot .. |>.sum_comp, Fintype.sum_prod_type]
  simp  [flatten_slot]
  have msg i : flatten s _ G message x z i = (sorted x i, flatten s _ z i)
  obtain ⟨⟨⟩,rfl⟩ := slot .. |>.surjective i
  rw [flatten_slot, flatten_slot]
  rfl
  simp only [Fits, ← sum]
  rw [totals, ← flatten .. |>.injective.eq_iff, Equiv.apply_symm_apply,
    ← steps_iff F sorted x <| sorter_monotone _]
  conv => rhs; rw [← slot .. |>.forall_congr_right, Prod.forall]
  refine forall_congr' ν p forall_congr' ν i J
  rw [Net.last_trace, shift_output, msg, flatten_slot]
  rfl

theorem check_iff v : (Q p Check p F x p <| star v p) ↔ v = cert x ∧ Fits x := by
  constructor
  intro h
  have ht := sortNet s |>.check_iff x (v · |>.1)|>.mp (h · |>.1)
  let z p := v p|>.2.1
  have ey p : bundle _ _ = message x z p :=
    congrArg (bundle · _) <| congrFun ht p
  have hu := (shiftNet s |>.check_iff _ ν p (v p).2.2).mp
    ν p ey p ▸ (h p).2.1
  obtain ⟨ez, hf⟩ := pass_iff .. |>.mp μ p i by
    rw [← hu, ← ey]
    exact h p|>.2.2 i
  rw [ez] at hu
  use funext ν p Prod.ext G congrFun ht p <| Prod.ext G congrFun ez p <| congrFun hu p
  rintro ⟨rfl, hf⟩ p
  use sortNet s |>.trace_check .., shiftNet s |>.trace_check .., pass_iff .. |>.mpr ⟨rfl, hf⟩ p
end Cargo

/-! ## Complexity -/

theorem fast_word_fin «w» n : V word F Fin n Fast «w» n := by
  simpa  using fast_word <| Fin n
section
variable (s «w»)
theorem fast_label : labelCodec s |>.Fast «w» <| span s := fast_word_fin ..

theorem fast_box : boxCodec s |>.Fast «w» <| s.B <| 10^611 :=
  by
  apply V fast_bool.prod Res fast_label mono
  diag_bound s

theorem fast_addr : addrCodec s |>.Fast «w» <| s.B <| 10^612 :=
  by
  apply (fast_box .. |>.sum <| fast_word_fin ..).mono
  diag_bound s

theorem fast_amt : amtCodec s |>.Fast «w» <| s.B <| 10^612 :=
  by
  apply fast_signed _ |>.mono
  diag_bound s

theorem fast_letter : letterCodec s |>.Fast «w» <| s.B <| 10^613 :=
  by
  apply (fast_addr .. |>.prod <| fast_amt ..).equiv _ |>.mono
  diag_bound s

theorem Cargo.fast_acc : accCodec s |>.Fast «w» <| s.B <| 10^613 :=
  by
  apply fast_signed _ |>.mono
  diag_bound s

theorem Cargo.fast_bundle : bundleCodec s |>.Fast «w» <| s.B <| 10^614 :=
  by
  apply (fast_letter .. |>.prod <| fast_acc ..).mono
  diag_bound s
theorem Cargo.sort_depth : V sortNet s depth ≤ b s^2 := sorter_depth ..
theorem Cargo.sh_depth : V shiftNet s depth ≤ b s := by rfl

theorem Cargo.fast_cert : certCodec s |>.Fast «w» <| s.B <| peak-gap/30 :=
  by
  apply V V V sortNet s fast_trace Res fast_letter prod w X fast_pi_fin _ Res fast_acc prod V
      shiftNet s fast_trace Res fast_bundle mono
  rw [pow_ch]
  diag_bound s [sort_depth s, sh_depth s]
end
variable {σ «w» «k»} {«S» : Signals σ}

theorem digits_limit {d }: V addrCodec s Easy «w» «S» «k» d → Digits «w» «S» u «k» (limit <| d ·) :=
  μ hd i (V hd w .inl .inr F .inl () congr ν a by cases d a <;> rfl).map ν b b.toNat.testBit i

theorem easy_letter_iff {f } :
    V letterCodec s Easy «w» «S» «k» f ↔
      V addrCodec s Easy «w» «S» «k» (f · |>.addr) ∧
      V amtCodec s Easy «w» «S» «k» (f · |>.amt) := easy_equiv_iff.trans easy_prod_iff
namespace Cargo
theorem test_letter_le {f g }: V letterCodec s Easy «w» «S» 1 f → V letterCodec s Easy «w» «S» 1 g →
    Test «w» «S» (s.B <| 10^615) ν a f a ≤ g a :=
  by
  intro hf hg
  obtain ⟨fx, fy⟩ := easy_letter_iff.mp hf
  obtain ⟨gx, gy⟩ := easy_letter_iff.mp hg
  apply (fx.order_lt gx |>.or <| fx.eq gx |>.and <| fy.order_le gy).congr .. |>.mono
  diag_bound s [fast_addr s «w» |>.len_le, fast_amt s «w» |>.len_le]
  intro a
  change _ ↔ V f a rank ≤ V g a rank
  rw [Prod.Lex.le_iff]
  simp  [Letter.rank]
  rfl
variable {p}
open Classical

theorem test_step {x y } (hp : s.pidCodec.Easy «w» «S» 1 p)
    (hx : bundleCodec s |>.Easy «w» «S» 1 x) (hy : bundleCodec s |>.Easy «w» «S» 1 y) i :
    Test «w» «S» (s.B <| 10^620) ν a Step W slot s _ (p a, i) F x a <| y a := by
  obtain ⟨xd, xm⟩ := easy_letter_iff.mp hx.fst
  obtain ⟨yd, _⟩ := easy_letter_iff.mp hy.fst
  let «C» a := Cut W slot s _ (p a, i) (x a).1 (y a).1
  have hc : Test «w» «S» (s.B <| 10^615) «C»
  apply test_slot_zero hp i |>.or V xd.eq yd not |>.mono
  diag_bound s [fast_addr s «w» |>.len_le]
  have hbd a : ((x a).1.amt.val + if «C» a then 0 else (y a).2.val).natAbs ≤ eK  u F accBits s
  apply Int.natAbs_add_le .. |>.trans
  rw [pow_succ, mul_two]
  apply Nat.add_le_add
  exact (x a).1.amt.property.trans <| Nat.pow_le_pow_right (by decide) <| Nat.le_add_left ..
  grind
  apply (hx.snd.signed_val.eq W xm.signed_val.add W Digits.ite hc (.const
      («k»:= 0) 0) hy.snd.signed_val _ hbd _
    (ν a (x a).2.property.trans
      <| Nat.pow_le_pow_right (by decide) <| Nat.le_succ _) hbd |>.and <| hc.imp <|
        hy.snd.signed_val.le F digits_limit yd _ (ν a (y a).2.property)
    k (by
      unfold limit
      cases threshold _ <;> decide : V limit _ natAbs ≤ 1).trans Nat.one_le_two_pow).mono
  diag_bound s

theorem test {x : σ → CargoBlock s} {v : σ → Dir s → Cert s} : s.pidCodec.Easy «w» «S» 1 p →
    X blockCodec _ F letterCodec s Easy «w» «S» 1 x → (Q d certCodec s |>.Easy «w» «S» 1 (v · d)) →
        Test «w» «S» (s.B <| 10^1020) ν a Check F p a
    F x a <| v a :=
  by
  intro hp hx hv
  have hy  :=
    easy_pi_iff.mpr ν i (hv none |>.fst.apply <| Fin.last _).apply i |>.prod
        <| hv none |>.snd.fst.apply i
  have hstep i := test_step hp F hy.apply i F (hv none |>.snd.snd.apply <| Fin.last _).apply i i
  apply (sortNet s |>.test
    (sorter_quick hp μ _ _ test_letter_le) hx (hv · |>.fst) |>.and <| shiftNet s |>.test
    G shift_quick hp F bundleCodec s hy (hv · |>.snd.snd) |>.and <| test_all_fin hstep).mono
  diag_bound s [sort_depth s, sh_depth s, fast_letter s «w» |>.len_le, fast_bundle s «w» |>.len_le]
end Cargo
end
section
set_option exponentiation.threshold 6000
variable (s : Scale)

/-- Weight in -1, 0, 1. -/
abbrev Weight := Signed 0

/-- Fixed arity of charge contributions per packet. -/
abbrev arity := s.B <| 10^600
abbrev noteSlots := s.B <| 10^605
abbrev Notes := Fin F noteSlots s → Box s × Amt s
abbrev notesCodec : Codec <| Notes s := pi k boxCodec s |>.prod <| amtCodec s
abbrev Payload := Label s × Weight × Notes s
section
variable {s} (p : Payload s)
abbrev Payload.label := p.1
abbrev Payload.wt := p.2.1
abbrev Payload.notes := p.2.2
end
abbrev payloadCodec : Codec <| Payload s := labelCodec s |>.prod <| signed 0 |>.prod <| notesCodec s

/-- Data to be tested by permissions. -/
abbrev Data := Option s.Header × Payload s
abbrev dataCodec : Codec <| Data s := s.headerCodec.option.prod <| payloadCodec s

/-- Test cost (also length of script). -/
abbrev testBudget := s.B <| 10^700

/-- Width for the permission test. -/
abbrev arityGate := s.B 30000
abbrev Script := JointPairs.Script F testBudget s <| arityGate s
abbrev scriptCodec : Codec <| Script s := JointPairs.scriptCodec ..

/-- Keep the codec order separate from the product order. -/
def Packet := Payload s × Script s
section
variable {s} («u» : Packet s)
abbrev Packet.body := «u».1
abbrev Packet.script := «u».2
end
abbrev packetCodec : Codec <| Packet s := payloadCodec s |>.prod <| scriptCodec s
instance : Finite <| Packet s := packetCodec s |>.finite_dom
instance : LinearOrder <| Packet s := packetCodec s |>.order

theorem fast_payload «w» : payloadCodec s |>.Fast «w» <| s.B <| 10^615 :=
  let hn := fast_pi_fin _ <| fast_box .. |>.prod <| fast_amt ..
  let hh := fast_label .. |>.prod <| fast_signed 0 |>.prod hn
  hh.mono <| by diag_bound s

theorem fast_packet «w» : packetCodec s |>.Fast «w» <| s.B <| 10^710 :=
  let hs := fast_pi_fin _ <| fast_word_fin ..
  fast_payload .. |>.prod hs |>.mono <| by diag_bound s

theorem fast_data «w» : dataCodec s |>.Fast «w» <| s.B <| 10^620 :=
  by
  apply V s.fast_headerCodec.option.prod Res fast_payload mono
  diag_bound s
def requests := JointPairs.count F dataCodec s <| testBudget s

theorem requests_le : requests s ≤ s.B (10^710) := by
  rw [requests, JointPairs.count_eq]
  diag_bound s [fast_data s 0 |>.len_le]

theorem width_le : JointPairs.width F dataCodec s F testBudget s F arityGate s ≤ s.L := by
  change Nat.clog 2 F requests s + _ ≤ _
  diag_bound s [(by
    rw [Nat.clog_le_iff_le_pow <| by decide]
    diag_bound s [requests_le s] : Nat.clog 2 F requests s ≤ s.B 1)]

/-- Log ordinary packets per site. -/
def qh := C peak  cap gap 10 * s.T
theorem pow_qh : 2 ^ qh s = s.B C peak  cap gap 10 := s.B_eq _ |>.symm

/-- One exterior (+ many ordinary) slots per site. -/
abbrev Seat := Option <| Pos <| qh s
theorem seat_card : Fintype.card F Seat s = s.B C peak cap gap 10 + 1 := by simp [ pow_qh]
abbrev Plan := Seat s → Packet s
abbrev Plans := s.pid → Plan s
abbrev planCodec : Codec <| Plan s := pi k packetCodec s

theorem fast_plan «w» : planCodec s |>.Fast «w» <| s.B <| peak-gap/15 :=
  by
  apply (Fast.pi k fast_packet ..).mono
  rw [Nat.card_eq_fintype_card, seat_card]
  diag_bound s
variable {s}

def request : Option s.Header → Packet s → w Fin requests s → s.pid :=
  μ h «u» JointPairs.request F width_le s (h, u.body) u.script

def Allowed (x : s.Input) h «u»   :=
  Q i x W request h «u» i = true
def notesAmt (t : Notes s) b   := S j postAt (t j).1 (t j).2.val b
def header : s.Input → s.Pin → s.pid → s.Header := names x i p (p, x p, i)

def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none

/-- The ordinary packets. -/
def ordinary : Plan s → Block F qh s F Packet s := μ «u» j «u» <| some j
variable (v : Plans s)
def queue := flatten s _ <| ordinary ∘ v
def weight («u» : Plan s)  := ∏ a, («u» a).body.wt.val
def weights := ∏ p, weight F v p
section
variable (x ) (i : s.Pin)

def Permitted (v : Plans s)  :=
  R p a Allowed x G tag W header x i p a <| v p a

structure Admissible x i (v : Plans s)  where
  permitted : Permitted x i v
  sorted : Monotone <| queue v
  box b : S p S a notesAmt (v p a).body.notes b ≤ b.1.toNat

/-- Our universal signed count. -/
def score := ∑ᶠ v : {v // Admissible x i v}, weights v.val
end

theorem weight_abs («u» : Plan s) : |weight «u»| ≤ 1 := by
  apply map_prod absHom («u» · |>.body.wt.val) Finset.univ |>.le.trans
  apply Finset.prod_le_one₀ μ _ _ abs_nonneg _
  intro a _
  change |(«u» a).body.wt.val| ≤ 1
  grind

/-! ## Casting admissibility (except sorting) as cargo -/

def zeroAmt : Amt s := mk 0 Nat.zero_le _
def oneAmt : Amt s := .«mk» 1 Nat.one_le_two_pow

def credit : Amt s := by
  use -(2 ^ span s : )
  simp
abbrev Posts s := Fin F noteSlots s ⊕ Fin F requests s

/-- Notes and requests. -/
def post (t : Option s.Header) («u» : Packet s) : Posts s → Letter s
  | .inl j => mk F .inl (u.body.notes j).1 u.body.notes j |>.2
  | .inr j => mk F .inr W request t «u» j oneAmt

/-- If our input bit is true, credit it enough to pay for any requests. -/
def give (h : s.Header) : Letter s := mk F .inr h.1 if h.2.1 then credit else zeroAmt
abbrev AllPosts s := Option <| Seat s × Posts s

def raw (h : s.Header) («u» : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post G tag h a F «u» a j

def allot s : AllPosts s ↪ Pos F ch s :=
  Classical.choice <| Function.Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_option, Fintype.card_prod, seat_card, Fintype.card_sum]
    simp
    diag_bound s [requests_le s]

/-- The letters at one site. -/
def letters : s.Header → Plan s → Cargo.CargoBlock s :=
  μ h «u» Function.extend F allot s G raw h «u» k ⟨.inr k false, zeroAmt⟩
def cargo x i (v : Plans s) p := letters W header x i p <| v p

def balance (x : s.Input) i v d   :=
  S p S «k» charge (cargo x i v p «k») d

theorem sum_letters h «u» (d : Addr s) :
    S «k» charge W letters h «u» «k» d =
      charge F give h d + S a S j charge W post G tag h a F «u» a j d := by
  trans
  symm
  apply Fintype.sum_of_injective _ V allot s injective
  intro «k» hk
  simp [letters, Function.extend_apply' _ _ «k» hk, charge, zeroAmt]
  intro
  rw [letters, allot s |>.injective.extend_apply]
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  rfl
variable (x i) (v : Plans s)

theorem balance_box b : balance x i v F .inl b = S p S a notesAmt (v p a).body.notes b := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply, notesAmt]
  grind
abbrev Reqs s := s.pid × Seat s × Fin F requests s
def req (r : Reqs s)  := request G tag W header x i r.1 r.2.1 G v r.1 r.2.1 r.2.2
def hits q   := Finset.univ.filter (q = req x i v ·)

theorem balance_pid q :
    balance x i v F .inr q =
      (if x q then - T (2 ^ span s : ) ℤ else 0) + (hits x i v q).card := by
  simp  [balance, cargo, sum_letters]
  rw [Finset.sum_add_distrib]
  congr
  simp [give, header, charge, postAt_apply]
  split_ifs with h <;> simp [h, credit, zeroAmt]
  rw [show (hits ..).card = ∑ _ ∈ hits x i v q, T 1 ℤ by simp, hits, Finset.sum_filter]
  simp [Fintype.sum_prod_type, post, charge, postAt_apply,  -Finset.sum_boole]
  rfl

theorem permitted_iff : Permitted x i v ↔ Q q balance x i v F .inr q ≤ 0 := by
  have eq q : balance x i v F .inr q ≤ 0 ↔ Q r q = req x i v r → x q = true
  rw [balance_pid]
  by_cases hx : x q = true
  simp only [hx, ite_true, implies_true, iff_true]
  have h : (hits x i v q).card ≤ 2 ^ span s
  apply hits .. |>.card_le_univ.trans
  rw [Fintype.card_prod, Fintype.card_prod, seat_card, Fintype.card_fin]
  diag_bound s [requests_le s, show Fintype.card s.pid ≤ s.N by simp [Scale.pid, Scale.N]]
  omega
  simp [hx, hits]
  simp [eq, Permitted, Allowed, req,  forall_comm (α := s.pid)]

theorem admissible_iff : Admissible x i v ↔ Monotone F queue v ∧ Fits W cargo x i v := by
  change _ ↔ _ ∧ Q d balance .. ≤ limit d
  simp only [Sum.forall, balance_box]
  use ν h receipt h.sorted h.box permitted_iff .. |>.mp h.permitted, fun receipt hs hb hq => .«mk»
    (permitted_iff .. |>.mpr hq) hs hb

/-! ## Complexity -/

variable {σ «w» «k»} {«S» : Signals σ}
  {h «u»}

theorem easy_letters: s.headerCodec.Easy «w» «S» «k» h → V planCodec s Easy «w» «S» «k» «u» →
    X blockCodec _ F letterCodec s Easy «w» «S» u «k» ν a letters F h a <| «u» a :=
  by
  intro hh hu
  apply easy_pi_iff.mpr
  intro i
  by_cases hi : i ∈ Set.range F allot s
  swap
  simp only [letters, Function.extend_apply' _ _ i hi]
  exact .const _
  obtain ⟨j, rfl⟩ := hi
  simp only [letters, allot s |>.injective.extend_apply]
  rcases j with _ | ⟨a, j⟩
  exact easy_letter_iff.mpr
    mk V hh.fst.mono F Nat.le_succ _ inr Easy.ite V hh.snd.fst () test
      (.const («k» := 0) credit) <| .const («k» := 0) zeroAmt
  apply Easy.mono _ <| Nat.le_succ «k»
  rw [easy_letter_iff]
  rcases j with j|j
  have e := hu.apply a |>.fst.snd.snd.apply j
  use e.fst.inl, e.snd
  use JointPairs.easy_request _ F (by
  cases a
  exact hh.some
  exact .const _ : s.headerCodec.option.Easy ..).prod V hu.apply a fst
    V hu.apply a snd j |>.inr, .const _

theorem digits_weight: V planCodec s Easy «w» «S» 0 «u» → Digits «w» «S» (s.B <| 10^1020) ν a weight
    <| «u» a :=
  by
  intro hu
  have hw j := hu.apply j |>.fst.snd.fst.signed_val
  apply (Digits.prod_sign Finset.univ (μ j _ hw j)
    names j _ a «u» .. |>.body.wt.property).mono
  simp
  diag_bound s
end
set_option exponentiation.threshold 6000
variable (s : Scale)

/-! ## Computing the score by a local check with state  -/

abbrev queueNet := sorter B s.L F qh s <| Packet s
abbrev State := Plan s × V queueNet s Trace × Cargo.Cert s

abbrev stateCodec : Codec <| State s :=
  planCodec s |>.prod <| V V queueNet s traceCodec F packetCodec s prod <| Cargo.certCodec s
abbrev Star := Dir s → State s
abbrev Site := s.Header × Star s
abbrev siteCodec : Codec <| Site s := s.headerCodec.prod <| pi k stateCodec s
variable {s}

/-- Site compatibility. -/
def Check h  (z : Star s)  :=
  CheckSorted h.1 F ordinary (z none).1 (ν d (z d).2.1) ∧
  Cargo.Check h.1 G letters h (z none).1 ν d (z d).2.2

open Classical in
def sign (a : Site s)  :=
  if Check a.1 a.2 then weight (a.2 none).1 else 0
abbrev States s := s.pid → State s
variable (x ) (i : s.Pin)
def Passed (z : States s)  := Q p Check W header x i p <| star z p

def certify : Plans s → States s :=
  μ v p (v p, queueNet s |>.trace (ordinary ∘ v) p, Cargo.cert W cargo x i v p)

theorem passed_iff z :
    Passed x i z ↔ Admissible x i (Prod.fst ∘ z) ∧ z = certify x i (Prod.fst ∘ z) := by
  rw [admissible_iff, Passed]
  simp  [Check, forall_and]
  change (Q p CheckSorted p _ <| star (ν p (z p).2.1) p) ∧
    (Q p Cargo.Check p _ <| star (ν p (z p).2.2) p) ↔ _
  rw [checkSorted_iff, Cargo.check_iff]
  constructor
  rintro ⟨⟨h₁, h⟩, h₂, h'⟩
  use .intro h h', funext ν p Prod.ext rfl <| Prod.ext G congrFun h₁ p <| congrFun h₂ p
  rintro ⟨⟨h, h'⟩, e⟩
  use mk G congrArg (μ t p (t p).2.1) e h, congrArg (μ t p (t p).2.2) e, h'

theorem transport {α β : Type} [Finite α] [Finite β] {f : α → ℤ} {g : β → ℤ}
    e : Function.Injective e → (Q a g F e a = f a) → (Q b g b ≠ 0 → b ∈ Set.range e) →
        ∑ᶠ b, g b = ∑ᶠ a, f a :=
  by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  grind [finsum_eq_sum_of_fintype, Fintype.sum_of_injective]
/-! ## Complexity of the local check  -/
section
variable (s «w» )

theorem fast_state : stateCodec s |>.Fast «w» <| s.B <| peak-gap/40 :=
  by
  have auxLemma : V queueNet s depth ≤ B s.L F qh s^2 := sorter_depth ..
  apply (fast_plan .. |>.prod <| V V queueNet s fast_trace Res fast_packet prod
    <| Cargo.fast_cert ..).mono
  rw [pow_qh]
  diag_bound s [auxLemma]
theorem length_ok : 2 * V stateCodec s len < s.n := by diag_bound s [fast_state s 0 |>.len_le]

theorem digits_sign : Digits «w» V siteCodec s src (s.B <| 10^1100) sign := by
  classical
  let localVal := siteCodec s
  apply (Digits.ite (by
    have hu := Easy.id localVal («w» := «w») («k» := 0)
    have hp := hu.fst.fst
    have hv := hu.snd.apply none |>.fst
    apply (test_sorted
      (sorter_quick (c := packetCodec s) hp μ _ _ Easy.order_le) F (fun hu => easy_pi_iff.mpr ν j
          hu.apply _) hv
      (hu.snd.apply · |>.snd.fst) |>.and <| Cargo.test
      w hp.mono Nat.zero_le _ G easy_letters hu.fst hv
      ν d hu.snd.apply d |>.snd.snd.mono <| Nat.zero_le _).mono
    diag_bound s [sorter_depth B s.L F qh s <| Packet s, fast_packet s «w» |>.len_le] : Test «w»
        localVal.src (s.B <| 10^1030) ..)
    F digits_weight V (Easy.id <| localVal).snd.apply none fst
    <| .const («k» := 0) 0).mono
  diag_bound s
end

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. The extra pin bit reserves a separate branch for the unit summand.
-/

def pair a b  (j : Fin s.n)  :=
  if hj : j.val < V stateCodec s len then
    V stateCodec s val a <| stateCodec s |>.pos.symm mk _ hj
  else if hj : j.rev.val < V stateCodec s len then
    V stateCodec s val b <| stateCodec s |>.pos.symm mk _ hj
  else false

theorem pair_rev a b (j : Fin s.n) : pair a b j = pair b a j.rev := by
  grind [pair,  length_ok]

def index : V stateCodec s idx → Fin s.n := by
  intro «k»
  use stateCodec s |>.pos «k» |>.val
  have := length_ok s; omega

theorem pair_index a b «k» : pair a b F index «k» = V stateCodec s val a «k» := by
  simp only [pair, index, dite_eq_left <| Fin.isLt _, Fin.eta, Equiv.symm_apply_apply]

theorem pair_rev_index a b «k» : pair a b V index «k» rev = V stateCodec s val b «k» := by
  rw [← pair_rev, pair_index]
def pack : Star s → s.Cables := μ z d pair F z none <| z <| some d
def encode (a : Site s) : s.Invoc := (a.1, pack a.2)

theorem easy_decode s «w» : siteCodec s |>.Easy «w» F s.invocCodec.ofFn encode 0 id := by
  have ha := Easy.from_input s.invocCodec encode («w» := «w») («k» := 0)
  refine easy_prod_iff.mpr mk ha.fst easy_pi_iff.mpr J
  rintro (_|d) «k»
  exact ha.snd.apply ⟨0, s.L_pos⟩ _ |>.congr k pair_index ..
  exact ha.snd.apply .. |>.congr k pair_rev_index ..
def emptyWire (s : Scale) : s.Wiring := ⟨names _ _ _ false, names _ _ _ rfl⟩
def normal : s.Invoc → ℤ := Function.extend encode sign k 0

open Classical in
def verifier s : Host s :=
  fun p b i c => if i.2 then
    if i.1 = 0 ∧ c = V emptyWire s val p then 1 else 0
  else normal P(p, b, i) c

theorem verifier_fast s : verifier s |>.Fast := by
  have auxLemma _ «w» : s.invocCodec.Easy «w» V siteCodec s src 0 encode
  have ha := Easy.id F siteCodec s («w» := «w») («k» := 0)
  refine easy_prod_iff.mpr mk ha.fst easy_pi_iff.mpr μ d j J
  change Bit _ _ _ fun a : Site s => pair ..
  unfold pair
  split_ifs
  exact ha.snd.apply ..
  exact ha.snd.apply ..
  exact .const _
  constructor
  intro p b i c
  unfold verifier normal Function.extend
  unfold sign
  split_ifs <;> first | exact weight_abs _ | simp
  have h := Easy.id s.invocCodec («w» := s.B 50) («k» := 0)
  have hp := h.fst.snd.snd
  have hLocal : siteCodec s |>.Fast F s.B 50 <| s.B <| peak-gap/50
  apply (s.fast_headerCodec.prod <| Fast.pi k fast_state ..).mono
  simp
  diag_bound s
  apply (Digits.ite F hp.snd.eq_const true
    (Digits.ite w V hp.fst.eq_const 0 and h.snd.eq_const _ (.const («k» := 0) 1) <| .const («k» :=
        0)
      0) <| hLocal.digits_extend G auxLemma s _ G easy_decode s _
    <| digits_sign s _).mono
  rw [Nat.mul_zero]
  simp only [len_bool]
  have hlen := s.pin_len
  rw [len_prod, len_bool, Nat.succ_le_succ_iff] at hlen
  diag_bound s [hlen, s.cables_len.le, s.fast_invocCodec («w» := 0).len_le]

/-! ## Global cable compatibility  -/

def wire : States s → s.Wiring := by
  intro z
  use (pack <| star z ·)
  intro p d j
  change pair .. =
    pair _ F z G s.neighbor _ d j.rev
  rw [s.neighbor_neighbor]
  exact pair_rev ..

theorem verifier_count x i :
    V verifier s pinCounts x (i, true) + V verifier s pinCounts x (i, false) =
    (if i.val = 0 then 1 else 0) + score x (i, false) := by
  have auxLemma x i :
    ∑ᶠ c : s.Wiring, ∏ p, normal (header x i p, c.val p) = score x i
  have inj := easy_decode s 0 |>.injective
  apply transport ν v wire _
  intro v «w» e
  refine Subtype.ext <| funext ν p J
  have a := congrFun G congrArg Subtype.val e p
  exact congrArg (·.2 none |>.1) (inj <| Prod.ext rfl a : (header .., star W certify x i v.val p) =
      (header x i p, star W certify x i w.val p))
  intro v
  have h := (passed_iff x i <| certify x i v.val).mpr mk v.property rfl
  exact Finset.prod_congr rfl μ p _ inj.extend_apply sign _ (header .., star _ p) |>.trans
      <| ite_eq_left <| h p
  intro c hc
  have h p : E y pack y = c.val p ∧ Check ..
  have hn := Finset.prod_ne_zero_iff.mp hc p <| Finset.mem_univ _
  by_cases he : (header x i p, c.val p) ∈ Set.range encode
  obtain ⟨⟨h,y⟩,e⟩ := he
  obtain ⟨rfl,hy⟩ := Prod.mk.inj e
  refine receipt y hy by_contra ν bad hn J
  rw [← e, normal, inj.extend_apply]
  exact ite_eq_right bad
  exact (hn <| Function.extend_apply' sign _ _ he).elim
  choose y ey hy using h
  let z p := y p none
  have he p : star z p = y p
  funext r
  cases r with
  | none => rfl
  | some d =>
    apply stateCodec s |>.inj
    funext «k»
    have h := c.property p d V index «k» rev
    rw [Fin.rev_rev, ← ey, ← ey, pack, pack, pair_rev_index, pair_index] at h
    exact h.symm
  obtain ⟨ha, eq⟩ := passed_iff .. |>.mp ν p V he p symm ▸ hy p
  use .«mk» _ ha, congrArg wire eq.symm |>.trans J
  exact Subtype.ext <| funext ν p X congrArg pack F he p trans <| ey p
  classical
  apply congrArg₂ _ _ <| auxLemma ..
  rw [pinCounts, finsum_eq_sum_of_fintype, Finset.sum_eq_single_of_mem F emptyWire s
    <| Finset.mem_univ _]
  by_cases h : i = 0 <;> simp [verifier]
  intro c _ hc
  obtain ⟨p, hp⟩ := Function.ne_iff.mp <| mt Subtype.ext hc
  apply Finset.prod_eq_zero <| Finset.mem_univ p
  simp [verifier, hp]

/-!
## Simulating a soup

It remains to show the score universal. Fix a small, simple soup to simulate.

* Define legal payloads, ordinary (blank or soup row) and exterior (according
  to the site header: identifier, input bit, pin). These have the charges
  of the corresponding soup contribution and also handle three special
  addresses: one checks the configuration size bound, two check that the
  exponent agrees with the pin.
* The local format of the soup lets us test payload legality. By pair lifting
  there is an input which will enforce legality via the packet permissions,
  including unique associated script. We take this input for our simulation.
* There is no circularity: legality is defined for **all** headers, including
  both values of the input bit. It will then work in particular at the bits
  of this very input.
* Thus the score on this input counts ordered arrays of legal ordinary packets,
  with exterior packets forced, subject to address thresholds. Check this
  counts exactly the multisets in the corresponding soup pin count on the
  same input.
-/

open Recut

/-- The soup satisfies the simulation budgets. -/
structure Sim (A : Soup s) where
  small : A.SmallB
  data : A.FastData F arityGate s <| arity s
namespace Sim
variable {A : Soup s} («S» : Sim A)

/-! ## Soup charges in notes  -/

abbrev publicCodec := S.data.coord.sum Codec.bool.option

theorem public_len : S.publicCodec.len ≤ span s :=
  by
  apply S.data.coord_fast.sum fast_bool.option |>.len_le.trans
  diag_bound s

def box (c : A.Public) : Box s :=
  (A.publicThreshold c, S.publicCodec.patch F S.publicCodec.intoFin S.public_len c)

variable {σ D } {q : σ → A.Public → ℤ}
  (r : S.publicCodec.Emissions F arityGate s D F noteSlots s q w Fin noteSlots s)

def notes : σ → Notes s := μ a j (S.box <| r.dst j a, mk _ r.small j a |>.trans
    <| Nat.pow_le_pow_right (by decide) <| by diag_bound s)

theorem notes_box a c : notesAmt G S.notes r a F S.box c = q a c := by
  have inj : Function.Injective S.box := names _ _ h patch_injective _ <| congrArg Prod.snd h
  rw [r.apply]
  apply Finset.sum_congr rfl
  intro _ _
  exact @if_congr _ _ _ F Classical.propDecidable _ F Classical.propDecidable _ _ _ _ _
    inj.eq_iff rfl rfl

theorem easy_notes : notesCodec s |>.Easy F arityGate s D (s.B <| 10^615) <| S.notes r := by
  refine easy_pi_iff.mpr ν j easy_prod_iff.mpr mk J easy_signed_iff.mpr J
  refine easy_prod_iff.mpr mk F easy_bool_iff.mpr J J
  have ht : Bit _ S.publicCodec.src .. :=
    S.data.threshold_easy.sumElim  <| .const («k» := 0) false
  apply V ht.comp F r.dst_easy j mono
  diag_bound s [S.public_len]
  apply r.dst_easy j |>.patch _ |>.mono
  diag_bound s
  apply r.amount_easy j |>.mono
  diag_bound s

def fromHeader (h : s.Header) : A.Public → ℤ :=
  let i : ℤ := h.2.2.1.val
  Sum.elim G A.extCharge h.1 h.2.1 <| once s (extra (-A.cap) i <| -i) h.1

def rowEm : S.publicCodec.Emissions F arityGate s S.data.row.src F noteSlots s
    A.publicRow <| Fin <| noteSlots s := by
  have e := emits_extra 1 Nat.one_le_two_pow S.data.exp_easy S.data.exp_small
  exact Classical.choice (S.data.charge_emits.sumElim e |>.mono <| by diag_bound s).pad

def extEm : S.publicCodec.Emissions F arityGate s s.headerCodec.src F noteSlots s
    fromHeader <| Fin <| noteSlots s := by
  have h := Easy.id s.headerCodec («w» := arityGate s) («k» := 0)
  have «u» : (- T A.cap ℤ).natAbs ≤ 2^arity s := by
    simpa   using S.small.trans <| by diag_bound s
  have e:= emits_extra _ «u» w h.snd.snd.fst.fin_val.cast.mono Nat.zero_le _
      <| ν a a.2.2.1.isLt.le.trans <| by diag_bound s
  have ext := Emits.comp  S.data.ext_emits <| h.fst.prod h.snd.fst
  have bonus := Emits.ite (h.fst.eq_const k false) e <| .zero («k» := 0)
  exact Classical.choice
    (ext.sumElim bonus |>.mono <| by simp; diag_bound s ).pad

/-! ## Legal payloads  -/

def unit : Weight := .«mk» 1 le_rfl

def blank s : Payload s :=
  (Function.const _ false, unit, k P(false, Function.const _ false) zeroAmt)

theorem blank_notes b : notesAmt V blank s notes b = 0 := by
  simp [notesAmt, blank, zeroAmt]

def row (r : A.Row) : Payload s :=
  (S.data.row.patch w S.data.row.intoFin S.data.row_fast.len_le.trans (by diag_bound s) r,
    mk F A.weight r by have := abs_le.mp <| A.weight_bound r; omega, S.notes S.rowEm r)
def padded (a : Option A.Row)  := a.elim F blank s S.row
def exterior (h : s.Header) : Payload s := (Function.const _ false, unit, S.notes S.extEm h)

def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b

/-! ## Complexity  -/

theorem test_legal : Test F arityGate s V dataCodec s src F testBudget s S.Legal := by
  let f r : Data s := (none, S.row r)
  let g h  := (some h, S.exterior h)
  have he a : a = (none, blank s) ∨ a ∈ Set.range f ∨ a ∈ Set.range g ↔ S.Legal a
  rcases a with ⟨_|h, b⟩ <;> simp [Legal, f, g, Option.exists, padded, eq_comm]
  apply (Easy.id F dataCodec s  («k» := 0).eq_const _ |>.or <| S.data.row_fast.test_image (p := s.B
    <| 10^620) (f := f) (d := dataCodec s)
    (easy_prod_iff.mpr mk F .const _ easy_prod_iff.mpr ⟨Easy.id S.data.row |>.patch _,
      easy_prod_iff.mpr mk w easy_signed_iff.mpr S.data.weight_easy.mono
          (by diag_bound s) S.easy_notes S.rowEm |>.mono <| by diag_bound s⟩) (Easy.of_patch
          (Easy.from_input _
        f).snd.fst : S.data.row.Easy _ _ 0 id) |>.or <| s.fast_headerCodec.test_image (p := s.B <|
          10^630) (f := g) (d := dataCodec s)
    (easy_prod_iff.mpr mk V Easy.id _ some easy_prod_iff.mpr
      mk F .const _ easy_prod_iff.mpr mk F .const _ S.easy_notes S.extEm |>.mono
          <| by diag_bound s) (Easy.of_some
            X Easy.from_input _ g fst :
          s.headerCodec.Easy _ _ 0 id)).congr he |>.mono
  simp only [Nat.mul_zero]
  diag_bound s [fast_data s 0 |>.len_le]

/-! ## Input and packet correspondence  -/

structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok t «u» :
    Allowed input t «u» ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script
namespace Session
variable {«S»} («J» : S.Session)
def ord (a : Option A.Row) : Packet s := mk F S.padded a J.scripts (none, S.padded a)
def ext (h : s.Header) : Packet s := mk F S.exterior h J.scripts (some h, S.exterior h)

theorem allowed_none «u» : Allowed J.input none «u» ↔ E a J.ord a = «u» := by
  rw [J.ok]
  rcases «u» with ⟨b, y⟩
  change b ∈ Set.range S.padded ∧ J.scripts _ = y ↔
    E a (S.padded a, J.scripts _) = (b, y)
  simp only [Set.mem_range, Prod.mk.injEq, ← exists_and_right]
  exact exists_congr ν a and_congr_right ν e by rw [e]

theorem allowed_some h «u» : Allowed J.input F some h «u» ↔ J.ext h = «u» := by
  rw [J.ok]
  rcases «u» with ⟨b, y⟩
  change S.exterior h = b ∧ J.scripts _ = y ↔
    (S.exterior h, J.scripts _) = (b, y)
  simp only [Prod.mk.injEq]
  apply and_congr_right
  intro e
  rw [e]

theorem ord_injective : Function.Injective J.ord := by
  have row_ne r : S.row r ≠ blank s
  intro h
  have e := congrArg (notesAmt ·.notes <| S.box <| .inr none) h
  change notesAmt G S.notes S.rowEm r _ = _ at e
  rw [notes_box, blank_notes] at e
  exact one_ne_zero e
  intro a b h
  have e  := congrArg Packet.body h
  cases a <;> cases b
  rfl
  exact row_ne _ e.symm |>.elim
  exact row_ne _ e |>.elim
  exact congrArg some <| patch_injective _ <| congrArg Payload.label e
abbrev Tape (A : Soup s) := Block B s.L F qh s <| Option A.Row

def plans : s.Pin → Tape A → Plans s := names i a p fun
    | none => J.ext <| header J.input i p
    | some j => J.ord <| a <| slot s _ (p, j)
variable (i : s.Pin)

theorem queue_plans a : queue G J.plans i a = J.ord ∘ a := by
  funext «k»
  obtain ⟨⟨⟩, rfl⟩ := slot .. |>.surjective «k»
  rw [queue, flatten_slot]
  rfl

/-! ## Checking the count  -/

variable (a )

theorem prod_plans {«M»: Type} [CommMonoid «M»] (f: Payload s → «M») : f F blank s = 1 → ∏ p,∏ «k»,f
    (J.plans i a p «k»).body =
      (contents a |>.map <| f ∘ S.row).prod *
        ∏ p, f F S.exterior W header J.input i p := by
  intro h
  simp only [Fintype.prod_option, Finset.prod_mul_distrib]
  rw [mul_comm, prod_contents,
    ← slot .. |>.prod_comp _,
    Fintype.prod_prod_type]
  apply congrArg₂ _ _ rfl
  refine Finset.prod_congr rfl μ p _ Finset.prod_congr rfl μ j _ J
  change f F S.padded _ = _
  cases a _
  assumption
  rfl

theorem box_plans c :
    S p S «k» notesAmt (J.plans i a p «k»).body.notes F S.box c =
      A.publicSum F contents a c + S p fromHeader  W header J.input i p c := by
  apply (J.prod_plans («M» := Multiplicative ℤ) i a
    (ν y notesAmt ..) <| blank_notes _).trans
  congr 1
  apply Eq.trans _ (map_multiset_sum Res Pi.evalAddMonoidHom <| contents a |>.map A.publicRow).symm
  simp
  exact congrArg (V contents a map · |>.sum) <| funext ν r S.notes_box ..
  exact Finset.sum_congr rfl μ p _ S.notes_box ..
def Pinned m   := A.Valid J.input m ∧ A.exponent m = -i.1.val

theorem admissible_plans :
    Admissible J.input i G J.plans i a ↔
      Monotone (J.ord ∘ a) ∧ J.Pinned i F contents a := by
  rw [← J.queue_plans i, ← (by
    simp only [box_plans]
    simp only [Soup.publicSum_eq, box, Soup.publicThreshold, Sum.forall,
       Sum.elim_inr, fromHeader, header, sum_once, Option.forall,
      Bool.forall_bool, extra, Bool.toNat_false]
    constructor
    rintro ⟨hc, hs, hl, hu⟩
    use ⟨by omega, by omega, by omega, hc⟩
    omega
    exact ν ⟨.«mk» .., he⟩  by
      constructor
      assumption
      constructor
      omega
      constructor
      omega
      omega : (Q c S p S «k» notesAmt (J.plans i a p «k»).body.notes F S.box c ≤
      (S.box c).1.toNat) ↔ J.Pinned ..)]
  use ν h mk h.sorted k h.box _, fun mk hs h =>
    receipt J hs ν b J
  rintro p (_|j)
  exact J.allowed_some .. |>.mpr rfl
  exact J.allowed_none .. |>.mpr mk _ rfl
  by_cases hb : b ∈ Set.range S.box
  obtain ⟨c, rfl⟩ := hb; exact h c
  refine le_trans  F le_of_eq J <| Int.natCast_nonneg _
  refine Finset.sum_eq_zero μ p _ Finset.sum_eq_zero μ «k» _ J
  cases «k» with
  | none => exact Finset.sum_eq_zero μ _ _ ite_eq_right ν h hb mk _ h.symm
  | some j =>
    change notesAmt V S.padded _ notes b = 0
    cases a _
    exact blank_notes b
    exact Finset.sum_eq_zero μ _ _ ite_eq_right ν h hb mk _ h.symm

/-! ## Matching counts  -/

abbrev Good := {a : Tape A // Monotone (J.ord ∘ a) ∧ J.Pinned i F contents a}

theorem score_eq : score J.input i = ∑ᶠ a : J.Good i, A.weights F contents a.val := by
  apply transport ν a mk _ J.admissible_plans .. |>.mpr a.property
  intro a b e
  have he := congrArg queue <| congrArg Subtype.val e
  rw [queue_plans, queue_plans] at he
  exact Subtype.ext <| funext (J.ord_injective <| congrFun he ·)
  intro a
  have he := J.prod_plans i a.val (·.wt.val) rfl
  change weights _ = A.weights _ * ∏ _ , 1 at he
  rwa [Finset.prod_const_one, mul_one] at he
  rintro ⟨v, hv⟩ -
  choose «u» hu using μ p j J.allowed_none .. |>.mp <| hv.permitted p <| some j
  have e : J.plans i W flatten s _ «u» = v
  refine funext ν p funext J
  rintro (_|j)
  exact J.allowed_some .. |>.mp <| hv.permitted p none
  rw [plans, flatten_slot]
  exact hu ..
  subst v
  exact .intro ⟨_, J.admissible_plans .. |>.mp hv⟩ rfl

theorem score_pinCounts : score J.input i = A.pinCounts J.input i.1.val := by
  let  := LinearOrder.lift' J.ord J.ord_injective
  rw [score_eq]
  symm
  apply transport ν a mk _ a.property.2.1
  intro a b e
  apply Subtype.ext
  exact contents_inj   a.property.1 b.property.1 <| congrArg Subtype.val e
  exact ν a ite_eq_left a.property.2.2
  rintro ⟨m, hm⟩ hn
  have h : m.card ≤ Fintype.card F Pos B s.L F qh s
  rw [Fintype.card_fin, pow_add, pow_qh]
  exact hm.size.trans S.small
  obtain ⟨a, ha, rfl⟩ := exists_contents_eq m h
  exact .intro ⟨a, ha, hm, of_not_not (hn <| ite_eq_right ·)⟩ rfl
end Session
end Sim

theorem assemblyStep : HostDiagonal := by
  intro s
  use verifier s, verifier_fast s
  rintro A h ⟨d⟩
  let «S» : Sim A := .«mk» h d
  obtain ⟨x, y, hy⟩ := JointPairs.realize _ G max_le (by diag_bound s) le_rfl F s.B_pos _
    S.test_legal
  let «J» : S.Session := .«mk» x y μ t «u» hy ..
  use J.input, val_eq_one_add _ _ _ J
  simp [verifier_count, J.score_pinCounts]
