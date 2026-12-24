import OAI.M40
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Bitonic sorting

Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g.  is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.
-/

/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

/-- A contiguous block of records in the network. -/
abbrev _root_.Nat.batcherWires b (α : Type*) := Fin J B b → α

def _root_.Nat.partner j x   := x ^^^ J B j

@[simp] theorem _root_.Batcher.partner_partner j x : Nat.partner j F j.partner x = x :=
  Nat.xor_xor_cancel_right ..

/-- The low bit belongs to the offset, so every comparator is internal to its site. -/
theorem _root_.LT.lt.partner_local site {h j off} (ho : off < J B h) :
    j < h → j.partner B M site J B
    h off = site * J B h + j.partner
    off := by
  intro hj
  have : J B j < J B h := Nat.pow_lt_pow_right (by decide) hj
  rw [← Nat.div_add_mod' Res Nat.partner J B h]
  simp [Nat.xor_div_two_pow, Nat.xor_mod_two_pow, site.mul_comm, Nat.mul_add_div, ho.div_eq_of_lt,
      ho.mod_eq_of_lt, this.div_eq_of_lt, this.mod_eq_of_lt, Nat.partner]

structure _root_.Nat.Layer b where
  j : Fin b
  a : ℕ
  lt : j.val < a

variable {α} [LinearOrder α] {b}
def _root_.Fin.xorBit : b.Fin → Fin J B b → Fin J B b := μ j i mk _ Nat.xor_lt_two_pow i.isLt
    <| Nat.pow_lt_pow_right (by decide) j.isLt

def _root_.Nat.Layer.minSel (l : Nat.Layer b) (i : ℕ)  := i.testBit l.j == i.testBit l.a

def _root_.Nat.batcherWires.advance : b.batcherWires α → Nat.Layer b → b.batcherWires α := names x
    l i
    let a := x i
    let := x F l.j.xorBit i
    if l.minSel i then Min.min a this else Max.max a this

def _root_.Nat.strides b a : («k» : ℕ) → «k» ≤ b → «k» ≤ a → List b.Layer
  | 0, _, _ => []
  | u «k», h, ha => .«mk» ⟨«k»,h⟩ a ha :: Nat.strides b a «k» (by omega) (by omega)

def _root_.Nat.phases b : (a : ℕ) → a ≤ b → List b.Layer
  | 0, _ => []
  | u a, h => Nat.phases b a (by omega) ++ P b.strides h le_rfl

def _root_.Batcher.act (x : ℕ → α) (l : Nat.Layer b) i   :=
  if l.minSel i then Min.min F x i p x Nat.partner l.j i else Max.max F x i p x Nat.partner
      l.j i

def _root_.Nat.layers b  := Nat.phases b b le_rfl

variable (x : Nat.batcherWires b α)
def _root_.Function.sort := b.layers.foldl Nat.batcherWires.advance x

theorem _root_.Function.sort_perm : V List.ofFn x.sort Perm F List.ofFn x := by
  unfold Function.sort
  generalize b.layers = l
  induction l generalizing x
  rfl
  rename_i l ls ih
  exact V ih _ trans (by
    let := l.j.xorBit
    have pinv i : this F this i = i := Fin.ext Res Batcher.partner_partner
    have flip i : l.minSel F this i = ! l.minSel i
    simp [this, Nat.Layer.minSel, Fin.xorBit, l.lt.ne]
    grind
    let f i := if x.advance l i = x i then i else this i
    have pair i (hi : x.advance l i ≠ x i) :
        x.advance l i = x F this i ∧ x.advance l F this i ≠ x F this i
    simp only [Nat.batcherWires.advance, show l.j.xorBit = this by rfl] at hi ⊢
    grind
    have : f.Involutive
    intro
    grind
    exact (by
      funext i
      change _ = x F f i
      grind: Nat.batcherWires.advance x l=x ∘ this.toPerm) ▸ this.toPerm.ofFn_comp_perm x:
          List.ofFn G Nat.batcherWires.advance x l K Perm List.ofFn x)

/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

/-- A periodic sequence whose first `ones` positions after shifting are true. -/
def _root_.Batcher.pulse (width shift ones i : ℕ)  := Decidable.decide <| B i shift % width < ones

def _root_.Nat.ordered b  (up : Bool) «k» i   :=
  if up then Decidable.decide <| J B b - «k» ≤ i else Decidable.decide <| i < «k»

theorem _root_.LE.le.sort_monotone : Monotone x.sort := by
  have md {x n : ℕ} (h : x < 2*n) : x % n = if x < n then x else x-n
  split
  exact Nat.mod_eq_of_lt ‹_›
  rw [Nat.mod_eq_sub_mod <| by omega, Nat.mod_eq_of_lt <| by omega]
  have lb «k» site : 2 * site * J B «k» = site * J B u «k» := by ring
  have right {n i} s (h : ¬ i < J B
      n) : s*J B u n+i = u M 2 s*J B n+C i J B n := by rw [Nat.succ_mul,lb]; omega
  have go a «k» h ha site x up s t: t≤J B «k»→(∀ i<J B «k»,(site*J B «k»+i).testBit a=!up)→(∀ i<J B
      «k»,x B M site J B «k»
          i = Batcher.pulse J B «k» s t i)→∀ i<J B «k», (b.strides a «k» h ha).foldl Batcher.act x B
              M site J B «k» i
          = «k».ordered up t i := by
    have auxLemma b «k» i :
      let x := Batcher.pulse J B u b s «k» i
      let := Batcher.pulse J B u b s «k» <| i+ J B b
      Min.min x this = Batcher.pulse J B b s C «k»  J B b i ∧ Max.max x this =
          Batcher.pulse J B b s G
          Min.min «k» J B b i
    simp [Batcher.pulse, pow_succ', ← Bool.decide_and, ← Bool.decide_or, add_right_comm i _ s]
    have := b.two_pow_pos
    generalize i + s = a
    generalize J B b = n at *
    let r := a % M 2 n
    have : r < 2*n := Nat.mod_lt _ <| by omega
    rw [← Nat.mod_mod_of_dvd a G dvd_mul_left n 2, ← Nat.mod_add_mod, md this, md <|
        show r+n < 2*M 2 n by omega]
    split_ifs <;> omega
    intro ht hd hx
    induction «k» generalizing site x t
    intro i hi
    rw [Nat.strides, List.foldl_nil, hx i hi]
    cases up <;> simp [Nat.ordered, Batcher.pulse] <;> omega
    rename_i «k» ih
    have lo {i} (hi : i < J B «k») : «k».partner i = i + J B «k»
    rw [← Nat.div_add_mod' Res Nat.partner J B «k»]
    simp [Nat.partner, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, hi.div_eq_of_lt, hi.mod_eq_of_lt,
        Nat.add_comm]
    have bit i hi  : (site * J B  u «k» + i).testBit «k» = i.testBit «k»
    rw [site.mul_comm, Nat.testBit_two_pow_mul_add _ hi, ite_eq_left <| Nat.lt_succ_self _]
    intro i hi
    rw [Nat.strides, List.foldl_cons]
    by_cases h : i < J B «k»
    case' pos =>
     rw [← lb, P P ih (if up then t-J B «k» else Min.min t J B «k») _
         (by intro i hi; rw [lb]; apply hd; omega) (by
        intro i hi
        have : i < J B  u «k»
        omega
        simp only [Batcher.act, Nat.Layer.minSel, lb]
        rw [this.partner_local site «k».lt_succ_self, lo hi, hd i this, bit i this,
          hi.testBit_lt_two_pow, hx i this, hx _ <| by omega]
        cases up <;> simp [auxLemma ..]) i h]
    case' neg =>
     rw [right _ h,
        P P ih (if up then Min.min t J B «k» else t - J B «k») _ (by
            intro i hi; rw [Nat.succ_mul, lb, Nat.add_assoc]; apply hd; omega) (by
        intro i hi
        have : i + J B «k» < J B  u «k»
        omega
        simp only [Batcher.act,  Nat.Layer.minSel, Nat.succ_mul M 2 site, lb]
        rw [Nat.add_assoc, Nat.add_comm J B «k» i,
          this.partner_local site «k».lt_succ_self, (by
            rw [← lo hi, Batcher.partner_partner] : Nat.partner «k» ..
                = i), hd _ this, bit _ this, hx _ this,
          hx i <| by omega, i.add_comm, Nat.testBit_two_pow_add_eq, hi.testBit_lt_two_pow]
        cases up <;> simp [min_comm .., max_comm ..,
          Nat.add_comm .., auxLemma ..]) _ <| by omega]
    all_goals
     cases up <;> simp  [Nat.ordered] <;> omega
  have auxLemma a h site x :
    ∃ «k» ≤ J B a, ∀ i < J B a, (Nat.phases b a h).foldl Batcher.act x B M site J B a i =
      a.ordered F Decidable.decide (site % 2 = 0) «k» i
  induction a generalizing site
  use if x site then 1 else 0
  simp [Nat.phases, Nat.ordered]
  grind
  rename_i a ih
  obtain ⟨«k»,hk,hL⟩ := ih ..
  obtain ⟨t,ht,hR⟩ := ih ..
  rw [Nat.phases, List.foldl_append]
  let := J B a+«k»
  use «k»+t, by omega, P P P go _ this _ (by omega) J J
  intro i hi
  simp [Nat.testBit_eq_decide_div_mod_eq, site.mul_comm,
    Nat.mul_add_div _,
    hi.div_eq_of_lt, ← decide_not]
  intro i hi
  conv => rhs; unfold Batcher.pulse; rw [pow_succ', md <| by omega]
  by_cases h : i < J B a
  case' pos => rw [← lb, hL i h]
  case' neg => rw [right _ h, hR _ <| by omega]
  all_goals try simp [Nat.ordered] <;> split <;> omega
  intro i
  let cut := (Decidable.decide <| x.sort i ≤ ·)
  let y n := if hn : n < J B b then cut <| x mk n hn else Bool.false
  let receipt «k» _ hbits := auxLemma b le_rfl 0 y
  have hm t : cut F x.sort t = Decidable.decide (J B b - «k» ≤ t.val)
  have : Monotone cut
  intro _ _ h
  apply Bool.le_iff_imp.mpr
  grind
  refine Eq.trans (List.foldl_rel (a := x) (r := μ x y Q i cut F x i = y i) (g := Batcher.act) (b
      := y)
      (by grind) J t) J
  intro _ _ _ _ h _
  simp [Nat.batcherWires.advance, apply_ite cut, this.map_min, this.map_max, h]
  rfl
  simpa [Nat.layers, Nat.ordered] using hbits _ t.isLt
  grind

def _root_.Nat.batcherWires.logbook (i : Fin u b.layers.length)  :=
  Nat.layers b |>.take i |>.foldl Nat.batcherWires.advance x

@[simp] theorem _root_.Batcher.logbook_first : x.logbook 0 = x := rfl

theorem _root_.Batcher.logbook_succ i :
    x.logbook i.succ = Nat.batcherWires.advance F x.logbook i.castSucc F b.layers.get i := by
  simp only [Nat.batcherWires.logbook, Fin.val_succ,
    List.take_succ_eq_append_getElem i.isLt, List.foldl_append]
  rfl
end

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

section
variable {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} {α : Type} {b h}

/-! ## Layout -/

abbrev _root_.Nat.Pos b := Fin J B b
abbrev _root_.Nat.Block h (α : Type) := Nat.Pos h → α
abbrev _root_.Nat.blockCodec h (c : Codec α) : Codec <| Nat.Block h α := Function.Each.codecPi c

def _root_.LE.le.hostTestBit_hi (i : Nat.Pos b) {j } (hj : b ≤ j) :=
  Nat.testBit_lt_two_pow w i.isLt.trans_le hj.pow_le_pow_right (by decide)

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pos_ext {i i' : Nat.Pos b}
    (e : ∀ j < b , i.val.testBit j = i'.val.testBit j) : i = i' :=
  Fin.ext F Nat.eq_of_testBit_eq ν j lt_or_ge .. |>.elim F e j ν hj by simp [hj.hostTestBit_hi _]

def _root_.Nat.bitEquiv b : b.Pos ≃ (Fin b → Bool) :=
  Equiv.ofBijective (μ i j i.val.testBit j.val) F V Fintype.bijective_iff_injective_and_card _ mpr
      ⟨J P e OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pos_ext μ j hj
          e.congrFun mk j hj, by simp ⟩
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSite (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) : s.pid ≃
    s.L.Pos := Nat.bitEquiv _ |>.symm

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.site_testBit «p» j hj :
    V s.hostSite «p» val.testBit j = «p» mk j hj :=
  s.hostSite.symm_apply_apply «p» mk j hj

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) h : s.pid ×
    h.Pos ≃ Nat.Pos B s.L h :=
  V s.hostSite.prodCongr eK .refl trans finProdFinEquiv K trans finCongr <| by grind

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.slot_val «p» i :
    G s.hostSlot h fee «p» i = V s.hostSite «p» val * J B h + i.val := by
  rw [mul_comm, add_comm _ i.val]
  rfl

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostFlatten (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) h : (s.pid
    → h.Block α) ≃ Nat.Block B s.L h α :=
  Equiv.curry .. K symm.trans OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot ..
      K arrowCongr .refl _

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot (x : s.pid →
    Nat.Block h α) «p» i :
    s.hostFlatten h x G s.hostSlot h fee «p» i = x «p» i :=
  G (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostFlatten ..).symm_apply_apply x «p» i
variable {σ «w» «k»} {«S» : Signals σ}

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Dir (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) := Option s.L.Fin
section
variable («p» : s.pid)

/-- Direction `none` looks at own processor. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.look : s.Dir → s.pid :=
    (Option.elim · «p» <| s.neighbor «p»)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.look_none : p.look
    Option.none = «p» := rfl
end
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.hostStar (x : s.pid → α) «p»
    := x ∘ OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.look «p»

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.partnerIndex s h (j : Fin <| s.L+h)
    : h.Pos → OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Dir s × h.Pos :=
        ν i if hj : j.val < h then fee Option.none G Fin.xorBit ⟨_, hj⟩ i
  else (Option.some mk C j.val h by omega, i)

/-! ## Networks -/

structure _root_.Nat.Net b α where
  depth : ℕ
  dir : depth.Fin → Fin b
  upd : depth.Fin → b.Pos → α → α → α
  run : Nat.Block .. → Fin u depth → Nat.Block ..
  zero x : run x 0 = x
  succ x t i :
    run x t.succ i = upd t i W run x t.castSucc i W run x t.castSucc G Fin.xorBit F dir t i
section
def _root_.Nat.Net.output (N : Nat.Net b α) x   := N.run x <| Fin.last _
variable (N : Nat.Net B s.L h α)
abbrev _root_.Nat.Net.Trace := Fin u N.depth → h.Block α
abbrev _root_.Nat.Net.traceCodec : Codec α → Codec N.Trace := ν c Function.Each.codecPi k
    h.blockCodec c

/-- The mathematically correct trace. -/
def _root_.Nat.Net.trace (x : s.pid → h.Block α) : s.pid → N.Trace :=
    ν «p» μ t i N.run G s.hostFlatten h x t G s.hostSlot h fee «p» i

/-- Owner `p` starts with block `x`. `v` is a neighborhood of traces. -/
def _root_.Nat.Net.Check («p» : s.pid) (x : Nat.Block ..) (v : s.Dir → N.Trace)  :=
  (Q i v Option.none 0 i = x i) ∧
    Q t Q i let := s.partnerIndex h F N.dir t i
      v Option.none t.succ i =
        N.upd t G s.hostSlot h fee «p» i W v Option.none t.castSucc i W v this.1 t.castSucc this.2

theorem _root_.Nat.Net.trace_check x «p» : N.Check «p» F x «p» w p.hostStar N.trace x := by
  have auxLemma i j :
    j.xorBit G s.hostSlot h fee «p» i =
      s.hostSlot h (p.look (s.partnerIndex h j i).1, s.partnerIndex h j i |>.2)
  have auxLemma j :
    s.hostSite G s.neighbor «p» j = j.xorBit F s.hostSite «p»
  apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pos_ext
  intro t ht
  simp only [Fin.xorBit, Nat.testBit_xor, Nat.testBit_two_pow, P
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.site_testBit ht, P
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.site_testBit ht]
  by_cases  j = .«mk» t ht <;> simp_all
      [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor, Fin.ext_iff, eq_comm]
  apply Fin.ext
  change Nat.partner .. = _
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.slot_val,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.slot_val]
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.partnerIndex
  split
  rename_i hj
  exact i.isLt.partner_local _ hj
  rename_i hj
  simp  [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.look,  auxLemma]
  have ho := i.isLt
  have := le_of_not_gt hj
  rw [← Nat.div_add_mod' Res Nat.partner J B h]
  simp [Nat.xor_div_two_pow, Nat.xor_mod_two_pow, Nat.mul_comm _ <| 2^_, Nat.mul_add_div,
      ho.div_eq_of_lt, ho.mod_eq_of_lt, Nat.pow_div this _,
      Nat.mod_eq_zero_of_dvd F this.pow_dvd_pow 2, Nat.partner,Fin.xorBit]
  constructor
  intro i
  change N.run _ 0 G s.hostSlot h fee «p» i = _
  rw [N.zero, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot]
  simp_all [ OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.look_none, Nat.Net.trace,
      N.succ]

theorem _root_.Nat.Net.check_iff x v :
    (Q «p» N.Check «p» F x «p» F p.hostStar v) ↔ v = N.trace x := by
  refine ⟨ν hv J, by rintro rfl; apply N.trace_check⟩
  funext «p» t i
  induction t using Fin.induction generalizing «p» i
  exact J mk hv «p» i R N.trace_check .. |>.1 i |>.symm
  rename_i ih
  refine (hv «p»).2 .. R Eq.trans J (N.trace_check .. |>.2 ..).symm
  simp_all
def _root_.Nat.Net.last (v : N.Trace)  := v <| Fin.last _

theorem _root_.Nat.Net.last_trace x «p» i :
    N.last G N.trace x «p» i = N.output G s.hostFlatten h x G s.hostSlot h fee «p» i := rfl

/-! ### Verification costs

With accessor costs bounded by `k` and update result bit costs bounded by `j`
(under these costs), the following suffices to check correctness.
-/

def _root_.Nat.Net.testCost (c : Codec α) «k» j :=
  u B M J B h u M c.len B B «k» «k»  2 M N.depth u M J B h u M c.len B B «k» j  2
variable {c}

/-- Cheap update rule (at processor `p`). -/
def _root_.Nat.Net.Quick (c : Codec α) «w» «S»  («p» : σ → s.pid) «k» j   :=
  ∀ t i f g, c.Easy «w» «S» «k» f → c.Easy «w» «S» «k» g →
    c.Easy «w» «S» j ν x N.upd t G s.hostSlot h fee F «p» x i F f x F g x

end

/-! ## Sorting -/

def _root_.Nat.sorter b α [LinearOrder α] : Nat.Net b α := ⟨b.layers.length, ν t V b.layers.get t
    j, names t i x ν y if V b.layers.get t minSel i then Min.min x y else Max.max x y,
    Nat.batcherWires.logbook, Batcher.logbook_first, names x t i congrFun Res Batcher.logbook_succ
    i⟩
section
variable [LinearOrder α]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sorter_output x : X
    Nat.sorter b α output x = x.sort := by simp [Nat.Net.output, Nat.sorter,
    Nat.batcherWires.logbook, Function.sort]

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sorter_depth b α
    [LinearOrder α] : X Nat.sorter b α depth ≤ b ^ 2 := by
  have h a «k» h ha :
    (b.strides a «k» h ha).length = «k»
  induction «k» <;> simp [Nat.strides, *]
  suffices Q a Q h X b.phases a h length ≤ a ^ 2 from this ..
  intro a
  induction a <;> grind [Nat.phases]

/-- Local certificate that a distributed array is sorted. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.CheckSorted («p» : s.pid) (x :
    Nat.Block h α) v   :=
  (Nat.sorter ..).Check «p» x v ∧ Q i (Nat.sorter ..).last F v Option.none i = x i

end

/-! ## Cyclic shift -/

/-- Predecessor with wraparound. -/
def _root_.Fin.prev {n } : n.Fin → Fin n := by
  intro i
  use if i.val = 0 then n - 1 else i.val - 1
  split <;> omega
section
open Classical

/-- A borrow enters bit `j` when all lower bits are zero. -/
def _root_.Nat.Owe (x j : ℕ)  := ∀ t < j, x.testBit t = Bool.false

def _root_.Nat.Pos.shiftSource t  (i : Nat.Pos b)  :=
  b.bitEquiv.symm ν j i.val.testBit j.val ^^ Decidable.decide (j.val < t ∧ Nat.Owe i j.val)

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_test t (i :
    b.Pos) {j } : j < b → V i.shiftSource t val.testBit j = (i.val.testBit j
    ^^ Decidable.decide (j < t ∧ Nat.Owe i j)) := ν hj b.bitEquiv.apply_symm_apply _ mk j hj

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_succ (t : Fin
    b) i :
    Nat.Pos.shiftSource u t.val i = if Nat.Owe i t then Nat.Pos.shiftSource t F t.xorBit i else
        i.shiftSource t := by
  apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pos_ext; intro j hj
  have same (h : j ≤ t.val) : Nat.Owe F t.xorBit i j ↔ Nat.Owe i j
  refine forall_congr' ν a imp_congr_right ν ha J
  simp [Fin.xorBit, Nat.testBit_two_pow, ha.trans_le h |>.ne']
  simp only [Fin.xorBit] at same
  rcases lt_trichotomy j t.val with h|rfl|h
  split <;> simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_test,
      Fin.xorBit, Nat.testBit_two_pow, h, h.ne', h.trans _,
    same h.le]
  split <;> simp_all [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_test
      .., Fin.xorBit, Nat.testBit_two_pow]
  split <;> simp
    [P OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_test hj, Fin.xorBit,
        Nat.testBit_two_pow, h.ne, h.le.not_lt_of_ge, show ¬ j < u t.val
        by omega]
end

open Classical in
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.shift b α : Nat.Net b α where
  depth := b
  dir t := t
  upd t i a y := if Nat.Owe i t then y else a
  run x t i := x F i.shiftSource t
  zero x := by
    funext
    exact congrArg x <| OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pos_ext μ j hj by
        simp [P OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_test hj]
  succ x t i := by
      grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_succ]

variable {«p» } (hp : s.pidCodec.Easy «w» «S» «k» «p»)
include hp

end
section
set_option exponentiation.threshold 6000
variable (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)

/-- Bit length for amounts and labels. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSpan := s.B <| 10^610

/-- Log letters per site. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ch := C
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak  J C
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap 20 * s.T
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostLabel := FnB s.hostSpan.Fin
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.labelCodec : Codec s.hostLabel
    := Codec.word _

/-- Address used to model a soup coordinate; includes threshold. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox := Bool × s.hostLabel
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.boxCodec : Codec s.hostBox :=
    Codec.bool.prod s.labelCodec

/-- Boxes carry all soup constraints. The remaining addresses count requests. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr := s.hostBox ⊕ s.pid
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.addrCodec : Codec s.Addr :=
    s.boxCodec.sum s.pidCodec
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Amt := s.hostSpan.Signed
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.amtCodec : Codec s.Amt :=
    Nat.codecSigned _

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Letter where
  addr : s.Addr
  amt : s.Amt

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.letterEquiv : s.Letter ≃ s.Addr ×
    s.Amt where
  toFun l := fee l.addr l.amt
  invFun «p» := mk «p».1 «p».2

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.letterCodec := V
    s.addrCodec.prod s.amtCodec equiv s.letterEquiv
variable {s}

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostThreshold : FnB s.Addr
  | .inl «p» => «p».1
  | .inr _ => Bool.false
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostLimit : s.Addr → ℤ :=
    ν d d.hostThreshold.toNat
variable (l : s.Letter)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge d   :=
    l.amt.val.postAt l.addr d

/-- Our global condition on a collection of letter blocks. -/
def _root_.Function.hostFits (x : s.pid → s.ch.Block s.Letter)  :=
    Q d S «p» S i d.hostCharge G x «p»
    i ≤ OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostLimit d

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Letter.rank  := toLex
    (s.addrCodec.encNat l.addr, s.amtCodec.encNat l.amt)

instance : LinearOrder s.Letter :=
  LinearOrder.lift' OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Letter.rank J P h
      let := Prod.mk.inj <| toLex.injective h
    s.letterEquiv.injective G Prod.ext F s.addrCodec.encNat.injective this.1 F
        s.amtCodec.encNat.injective this.2

section
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cargoB s := s.L +
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ch s
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.accBits s := s.cargoB +
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSpan s
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Acc s := Nat.Signed <|
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.accBits s
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.accCodec s : Codec <|
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Acc s := Nat.codecSigned _
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bundle s :=
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Letter s × s.Acc
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.bundleCodec s : Codec <|
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bundle s := s.letterCodec.prod s.accCodec

/-- New segment? -/
def _root_.Nat.Pos.cargoCut (i : s.cargoB.Pos) (l m : s.Letter)  := i.val = 0 ∨ l.addr ≠ m.addr
open Classical

/-- The accumulator recurrence plus the test at segment end. -/
def _root_.Nat.Pos.cargoStep i (curr before : s.Bundle)  :=
  curr.2.val = curr.1.amt.val + (if Nat.Pos.cargoCut i curr.1 before.1 then 0 else before.2.val) ∧
    (i.cargoCut curr.1 before.1 → before.2.val ≤ before.1.addr.hostLimit)
section
variable (a : s.cargoB.Block s.Letter)

/-- Correct accumulator value on a sorted array. -/
def _root_.Nat.Block.running (i : s.cargoB.Pos) : s.Acc :=
  by
  use ∑ j ∈ Finset.Iic i, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge F a
      j V a i addr
  apply Int.natAbs_sum_le .. |>.trans
  apply Finset.sum_le_sum (g := 2 ^ s.hostSpan) _ |>.trans
  simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.accBits, pow_add] using i.isLt
  intro j _
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge, Diagonal.postAt_apply]
  split <;> simp [a j |>.amt.property]
variable (ha : Monotone a)
include ha

end

/-! ## Certificate -/

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.sortNet s := Nat.sorter B s.L
    s.ch F OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Letter s
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shiftNet s :=
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.shift B s.L s.ch F
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bundle s
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.CargoBlock s := Nat.Block s.ch F
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Letter s
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.AccBlock s := Nat.Block s.ch F
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Acc s
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cargoCert s := s.sortNet.Trace ×
    s.AccBlock × V OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shiftNet s Trace

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.certCodec s : Codec <|
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cargoCert s :=
  V s.sortNet.traceCodec s.letterCodec prod w X Nat.blockCodec _ s.accCodec prod
      s.shiftNet.traceCodec s.bundleCodec

def _root_.Fin.bundle : s.sortNet.Trace → s.AccBlock → s.ch.Block s.Bundle :=
  names t z i (s.sortNet.last t i, z i)

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.cargoCheck («p» : s.pid) (x :
    s.CargoBlock) (v : s.Dir → s.cargoCert)  :=
  let := Fin.bundle J mk v Option.none (v Option.none).2.1
  s.sortNet.Check «p» x J T v ∧
  s.shiftNet.Check «p» this (v · |>.2.2) ∧
  Q i Nat.Pos.cargoStep G s.hostSlot _ («p», i) F this i G s.shiftNet.last (v Option.none).2.2 i
variable (x : s.pid → s.CargoBlock)
def _root_.Function.cargoSorted := s.sortNet.output G s.hostFlatten _ x
def _root_.Function.cargoTotals := OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostFlatten
    .. |>.symm x.cargoSorted.running
def _root_.Function.message (z : s.pid → s.AccBlock) «p» :=
    Fin.bundle G s.sortNet.trace x «p» F z «p»

def _root_.Function.cargoCert : s.pid → s.cargoCert :=
    ν «p» (s.sortNet.trace x «p», x.cargoTotals «p», s.shiftNet.trace F x.message x.cargoTotals «p»)

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Cargo.check_iff v : (Q «p»
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.cargoCheck «p» F x «p» F p.hostStar v)
        ↔ v
    = x.cargoCert ∧
    x.hostFits := by
  have sh {b α} x i : X OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.shift b α output
      x i = x i.prev
  apply congrArg x
  change i.shiftSource b = _
  apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pos_ext
  intro j hj
  by_cases hi : i.val = 0
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_test .., hj,
      Fin.prev, hi, Nat.Owe]
  simp [P OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_test hj, hj,
      Fin.prev, hi]
  generalize i.val = x at *
  have : Nat.Owe .. ↔ J B j ∣ x
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < j <;> simp [hi]
  exact h i hi
  intro h i hi
  simpa [hi] using congrArg (·.testBit i) h
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  simp only [
    Nat.testBit_eq_decide_div_mod_eq, Nat.succ_div]
  grind
  have hp z :
    (Q «p» Q i Nat.Pos.cargoStep G s.hostSlot _ fee «p» i W x.message z «p» i G s.shiftNet.last G
        s.shiftNet.trace F x.message z «p» i) ↔
      z = x.cargoTotals ∧ x.hostFits
  have sum d : S i d.hostCharge F x.cargoSorted i = S «p» S i
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge G x «p» i d
  apply Eq.trans (b := S i d.hostCharge W s.hostFlatten _ x i)
  simpa [Function.cargoSorted,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sorter_output, List.sum_ofFn] using
      s.hostFlatten _ x |>.sort_perm.map
      J F OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge d |>.sum_eq
  simp [← OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot .. |>.sum_comp,
      Fintype.sum_prod_type, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot]
  have msg i : s.hostFlatten _ F x.message z i = (x.cargoSorted i, s.hostFlatten _ z i)
  obtain ⟨⟨⟩, rfl⟩ := OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot ..
      |>.surjective i
  simp only [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot]
  rfl
  simp only [Function.hostFits, ← sum]
  rw [Function.cargoTotals, ← OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostFlatten ..
      |>.injective.eq_iff, Equiv.apply_symm_apply]
  let a := x.cargoSorted
  have ha : Monotone a := by
      simp [Function.cargoSorted,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sorter_output,
          LE.le.sort_monotone, a]
  generalize hz : s.hostFlatten _ z = b
  apply Iff.trans (b := Q i Nat.Pos.cargoStep i (a i, b i) (a i.prev, b i.prev))
  subst b
  rw [← OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot .. |>.forall_congr_right,
      Prod.forall]
  congr! 2 with «p» i
  rw [Nat.Net.last_trace, sh, msg,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot]
  rfl
  clear hz
  have mid {i j l} (e : V a i addr = V a l addr) (h : i ≤ j) (g : j ≤ l) :=
    s.addrCodec.encNat.injective <| le_antisymm V ha h monotone_fst <| e ▸ V ha g monotone_fst
  have cut {i} : Nat.Pos.cargoCut i F a i F a i.prev → F a.running
    i.prev = S j OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge F a j V a
        i.prev addr
  intro hc
  refine Finset.sum_subset eK Finset.subset_univ names j _ hj ite_eq_right ν e J
  grind [Fin.prev, Nat.Pos.cargoCut]
  have auxLemma i :
    F a.running i = V a i amt.val +
      if i.cargoCut F a i F a i.prev then 0 else V a.running i.prev val
  dsimp  [Nat.Block.running]
  rw [Finset.Iic_eq_cons_Iio, Finset.sum_cons,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge, Diagonal.postAt_apply,
      if_pos rfl]
  congr
  split
  refine Finset.sum_eq_zero μ j hj ite_eq_right J
  grind [Fin.prev,Nat.Pos.cargoCut]
  next hn =>
    simp [Nat.Pos.cargoCut] at hn
    rw [hn.2,(by grind [Fin.prev] : Finset.Iio i = Finset.Iic F Fin.prev i)]
  constructor
  intro h
  have : b = a.running
  funext i
  induction i using WellFoundedLT.induction
  rename_i i ih
  apply Subtype.ext
  apply (h i).1.trans
  rw [auxLemma]
  split
  rfl
  rw [ih i.prev <| by grind only [Fin.prev,Nat.Pos.cargoCut]]
  use this
  subst b
  intro d
  by_cases hd : E j d = V a j addr
  obtain ⟨i, hc, rfl⟩ : E i Nat.Pos.cargoCut i F a i F a i.prev ∧ d = V a i.prev addr
  obtain ⟨j, hj, hmax⟩ := Finset.univ.filter _ |>.exists_max_image Fin.val
    <| by simpa [Finset.Nonempty]
  have := Finset.mem_filter.mp hj |>.2
  by_cases hl : u j.val < 2^(s.L+s.ch)
  let i := (.«mk» _ hl : Nat.Pos _)
  use i
  use Or.inr ν h j.val.not_succ_le_self G hmax i F Finset.mem_filter.mpr mk eK Finset.mem_univ
      this.trans h.symm, this
  use 0, Or.inl rfl
  rwa [(Fin.ext <| by simp [Fin.prev]; omega : Fin.prev 0 = j)]
  simpa  [ cut hc] using h i |>.2 hc
  refine le_trans F le_of_eq (Finset.sum_eq_zero Local j ite_eq_right <|
      by tauto) eK Int.natCast_nonneg
  rintro ⟨rfl, h⟩ i
  use auxLemma i, ν hc cut hc |>.le.trans eK h
  constructor
  intro h
  have ht := s.sortNet.check_iff x J T v J T h
  let z «p» := v «p»|>.2.1
  have ey «p» : P Fin.bundle = x.message z «p» :=
    congrArg J F Fin.bundle _ F ht.congrFun «p»
  have := s.shiftNet.check_iff _ (v · |>.2.2) ν «p» ey «p» ▸ (h «p»).2.1
  let mk ez hf := hp z μ «p» i by
    rw [← this, ← ey]
    exact h «p»|>.2.2 i
  rw [ez] at this
  use funext ν «p» Prod.ext F ht.congrFun «p» G Prod.ext F ez.congrFun «p» F this.congrFun «p»
  rintro ⟨rfl, hf⟩ «p»
  use s.sortNet.trace_check .., s.shiftNet.trace_check .., V hp _ mpr ⟨rfl, hf⟩ «p»
end

/-! ## Complexity -/

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_word_fin «w» n : V
    Codec.word n.Fin Fast «w» n := by
  simpa  using Codec.fast_word n.Fin
section
variable (s «w»)

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_addr : s.addrCodec.Fast
    «w» p s.B 10^612 :=
  by
  apply V V Codec.fast_bool.prod Res
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_word_fin sum Res
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_word_fin mono
  diag_bound s

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_amt : s.amtCodec.Fast «w»
    p s.B 10^612 :=
  by
  apply Codec.fast_signed _ |>.mono
  diag_bound s

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_letter :
    s.letterCodec.Fast «w» p s.B 10^613 :=
  by
  apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_addr .. |>.prod Res
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_amt |>.equiv _ |>.mono
  diag_bound s

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_bundle :
    s.bundleCodec.Fast «w» p s.B 10^614 :=
  by
  apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_letter ..
      |>.prod eK Codec.fast_signed |>.mono
  diag_bound s
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.sort_depth : s.sortNet.depth ≤
    s.cargoB^2 := OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sorter_depth ..

end
variable {σ «w» «k»} {«S» : Signals σ}

section
variable {«p»}
open Classical

end
end
section
set_option exponentiation.threshold 6000
variable (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)

/-- Weight in -1, 0, 1. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Weight := Nat.Signed 0

/-- Fixed arity of charge contributions per packet. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostArity := s.B <| 10^600
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.noteSlots := s.B <| 10^605
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Notes := s.noteSlots.Fin →
    s.hostBox × s.Amt
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.notesCodec : Codec s.Notes :=
    Function.Each.codecPi k s.boxCodec.prod s.amtCodec
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Payload := s.hostLabel ×
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Weight × s.Notes
section
variable {s} («p» : s.Payload)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Payload.label := «p».1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Payload.wt := «p».2.1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Payload.notes := «p».2.2
end
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.payloadCodec : Codec s.Payload
    := s.labelCodec.prod F V Nat.codecSigned 0 prod s.notesCodec

/-- Data to be tested by permissions. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostData := Option s.Header ×
    s.Payload
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.dataCodec : Codec s.hostData :=
    s.headerCodec.option.prod s.payloadCodec

/-- Test cost (also length of script). -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.testBudget := s.B <| 10^700

/-- Width for the permission test. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.arityGate := s.B 30000
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostScript :=
    s.testBudget.jointPairsScript s.arityGate
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostScriptCodec : Codec
    s.hostScript := Nat.jointPairsScriptCodec ..

/-- Keep the codec order separate from the product order. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Packet := s.Payload × s.hostScript
section
variable {s} («u» : s.Packet)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Packet.body := «u».1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Packet.script := «u».2
end
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPacketCodec : Codec s.Packet
    := s.payloadCodec.prod s.hostScriptCodec
instance : Finite s.Packet := s.hostPacketCodec.finite_dom
instance : LinearOrder s.Packet := s.hostPacketCodec.order

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_payload «w» :
    s.payloadCodec.Fast «w» p s.B 10^615 :=
  let := OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_word_fin .. |>.prod w V
      Codec.fast_signed 0 prod Codec.Fast.pi k V Codec.fast_bool.prod Res
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_word_fin prod Res
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_amt
  this.mono <| by simp; diag_bound s

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_packet «w» :
    s.hostPacketCodec.Fast «w» p s.B 10^710 :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_payload .. |>.prod (Codec.Fast.pi
      k Res OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_word_fin) |>.mono <| by
        simp; diag_bound s

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_data «w» :
    s.dataCodec.Fast «w» p s.B 10^620 :=
  by
  apply V s.fast_headerCodec.option.prod Res
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_payload mono
  diag_bound s
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostRequests :=
    s.dataCodec.jointPairsCount s.testBudget

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.requests_le : s.hostRequests ≤
    s.B J G 10 710 := by
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostRequests, Codec.jointPairsCount, ←
      pow_two]
  have := V s.fast_data 0 len_le
  unfold Codec.len at this
  diag_bound s [this]

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostWidth_le :
    s.dataCodec.jointPairsWidth s.testBudget s.arityGate ≤ s.L := by
  change Nat.clog 2 s.hostRequests + _ ≤ _
  diag_bound s [(by
    rw [Nat.clog_le_iff_le_pow <| by decide]
    diag_bound s [s.requests_le] : Nat.clog 2 F
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostRequests s ≤ s.B 1)]

/-- Log ordinary packets per site. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.qh := C
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak  J C
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap 10 * s.T
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pow_qh : 2 ^ s.qh = s.B C
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak  J C
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap 10 := s.B_eq _ |>.symm

/-- One exterior (+ many ordinary) slots per site. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Seat := Option s.qh.Pos
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.seat_card : Fintype.card
    s.Seat = s.B C OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak J C
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap 10 + 1 := by
      simp [ OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pow_qh]
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPlan := s.Seat → s.Packet
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Plans := s.pid → s.hostPlan
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.planCodec : Codec s.hostPlan :=
    Function.Each.codecPi s.hostPacketCodec

variable {s}

def _root_.Fin.hostRequest : Option s.Header → s.Packet → s.hostRequests.Fin → s.pid :=
  μ h «u» s.hostWidth_le.jointPairsRequest fee h u.body u.script

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostAllowed (x : s.Input) h
    «u»   :=
  Q i x W Fin.hostRequest h «u» i = Bool.true
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt (t : s.Notes) b
    := S j Int.postAt J mk t j (t j).2.val b
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHeader : s.Input → s.Pin
    → s.pid → s.Header := names x i «p» («p», x «p», i)

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Seat.hostTag (h : s.Header) :
    s.Seat → Option s.Header
  | Option.none => Option.some h
  | Option.some _ => Option.none

/-- The ordinary packets. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.ordinary : s.hostPlan →
    s.qh.Block s.Packet := μ «u» j «u» <| Option.some j
variable (v : s.Plans)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Plans.queue := s.hostFlatten _ <|
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.ordinary ∘ v
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPlan.hostWeight («u» :
    s.hostPlan)  := ∏ a, V «u» a body.wt.val
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Plans.hostWeights := ∏ «p»,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPlan.hostWeight F v «p»
section
variable (x ) (i : s.Pin)

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.Permitted (v : s.Plans)  :=
  Q «p» Q a OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostAllowed x F a.hostTag G
      x.hostHeader i «p» G v «p» a

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.Admissible x i (v :
    s.Plans)  where
  permitted : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.Permitted x i v
  sorted : Monotone v.queue
  box b : S «p» S a OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt (v «p»
      a).body.notes b ≤ b.1.toNat

/-- Our universal signed count. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostScore := ∑ᶠ v : {v //
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.Admissible x i v}, v.val.hostWeights
end

/-! ## Casting admissibility (except sorting) as cargo -/

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt : s.Amt := mk 0
    Nat.zero_le _
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.oneAmt : s.Amt := .«mk» 1
    Nat.one_le_two_pow

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.credit : s.Amt := by
  use -(2 ^ s.hostSpan : )
  simp
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPosts s := s.noteSlots.Fin ⊕
    Fin F OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostRequests s

/-- Notes and requests. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPosts.hostPost (t : Option
    s.Header) («u» : s.Packet) : s.hostPosts → s.Letter
  | .inl j => mk F .inl J mk u.body.notes j u.body.notes j |>.2
  | .inr j => mk F .inr G j.hostRequest t «u»
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.oneAmt

/-- If our input bit is true, credit it enough to pay for any requests. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.give : s.Header → s.Letter :=
    ν h mk F .inr h.1 if h.2.1 then
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.credit else
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.AllPosts s := Option <| s.Seat ×
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPosts s

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostRaw (h : s.Header) («u»
    : s.hostPlan) : s.AllPosts → s.Letter
  | Option.none => h.give
  | Option.some fee a j => j.hostPost F a.hostTag h F «u» a

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.allot s : s.AllPosts ↪ Nat.Pos F
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ch s :=
  Classical.choice p Function.Embedding.nonempty_of_card_le by
    rw [Fintype.card_option, Fintype.card_prod,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.seat_card, Fintype.card_sum]
    simp
    diag_bound s [s.requests_le]

/-- The letters at one site. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters : s.Header →
    s.hostPlan → s.CargoBlock :=
  μ h «u» Function.extend s.allot F h.hostRaw «u» k ⟨.inr Bool.false,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt⟩
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.cargo x i (v : s.Plans) «p» :=
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters W
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHeader x i «p» <| v «p»

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostBalance (x : s.Input) i v
    d   :=
  S «p» S «k» OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge (x.cargo i v «p»
      «k») d

variable (x i) (v : s.Plans)

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Reqs s := s.pid × s.Seat × Fin F
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostRequests s
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.req (r : s.Reqs)  :=
    r.2.2.hostRequest F r.2.1.hostTag W
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHeader x i r.1 G v r.1 r.2.1
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHits q   :=
    Finset.univ.filter (q = OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.req x i v ·)

/-! ## Complexity -/

variable {σ «w» «k»} {«S» : Signals σ}
  {h «u»}

end
set_option exponentiation.threshold 6000
variable (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)

/-! ## Computing the score by a local check with state  -/

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.queueNet := Nat.sorter B s.L
    s.qh s.Packet
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState := s.hostPlan ×
    s.queueNet.Trace × s.cargoCert

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.stateCodec : Codec s.hostState :=
  s.planCodec.prod F V s.queueNet.traceCodec s.hostPacketCodec prod s.certCodec
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Star := s.Dir → s.hostState
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site := s.Header × s.Star
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.siteCodec : Codec s.Site :=
    s.headerCodec.prod F Function.Each.codecPi s.stateCodec
variable {s}

/-- Site compatibility. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostCheck h  (z : s.Star)  :=
  h.1.CheckSorted F OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.ordinary J mk z
      Option.none (z · |>.2.1) ∧
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.cargoCheck h.1 G
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters h J mk z Option.none
      (z · |>.2.2)

open Classical in
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sign (a : s.Site)  :=
  if a.1.hostCheck a.2 then
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPlan.hostWeight J mk a.2 Option.none
      else 0
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostStates s := s.pid →
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState s
variable (x ) (i : s.Pin)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.Passed (z : s.hostStates)  :=
    Q «p» OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostCheck W
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHeader x i «p» F p.hostStar z

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.certify : s.Plans →
    s.hostStates :=
  μ v «p» (v «p»,
      s.queueNet.trace J W OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.ordinary v
      «p», Function.cargoCert W OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.cargo
      x i v «p»)

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.transport {α β : Type}
    [Finite α] [Finite β] {f : FnZ α} {g : FnZ β}
    e : e.Injective → (Q a g F e a = f a) → (Q b g b ≠ 0 → b ∈ Set.range e) →
        ∑ᶠ b, g b = ∑ᶠ a, f a :=
  by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  grind [finsum_eq_sum_of_fintype, Fintype.sum_of_injective]
/-! ## Complexity of the local check  -/
section
variable (s «w» )

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_state : s.stateCodec.Fast
    «w» p s.B OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap / 40 :=
  by
  have : s.queueNet.depth ≤ B s.L s.qh^2 :=
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sorter_depth ..
  apply ((Codec.Fast.pi k OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_packet
      ..).prod w (Codec.Fast.pi k Codec.Fast.pi k Res
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_packet).prod (Codec.Fast.pi k
              Codec.Fast.pi k Res
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_letter).prod w (Codec.Fast.pi k
              Codec.fast_signed _).prod Codec.Fast.pi k Codec.Fast.pi k Res
              OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_bundle).mono
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.seat_card,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pow_qh, show 2^s.ch = _ from V
      s.B_eq (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap / 20) symm]
  diag_bound s [this, s.sort_depth]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.length_ok : 2 *
    s.stateCodec.len < s.n := by diag_bound s [V s.fast_state 0 len_le]

end

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. The extra pin bit reserves a separate branch for the unit summand.
-/

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair a b  (j :
    s.n.Fin)  :=
  if hj : j.val < s.stateCodec.len then
    s.stateCodec.val a F s.stateCodec.pos.symm mk _ hj
  else if hj : j.rev.val < s.stateCodec.len then
    s.stateCodec.val b F s.stateCodec.pos.symm mk _ hj
  else Bool.false

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_rev a b (j : s.n.Fin)
    : a.hostPair b j = OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair b a
    j.rev := by
  grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.length_ok]

def _root_.Codec.idx.hostIndex : s.stateCodec.idx →
    s.n.Fin := by
  intro «k»
  use s.stateCodec.pos «k»
  have := s.length_ok; omega

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_index a b «k» :
    a.hostPair b «k».hostIndex = s.stateCodec.val a «k» := by
  simp only [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair,
      Codec.idx.hostIndex, dite_eq_left <| Fin.isLt _, Fin.eta,
      Equiv.symm_apply_apply]

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_rev_index a b «k» :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair a b «k».hostIndex.rev =
    s.stateCodec.val
    b «k» := by
  rw [← OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_rev,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_index]
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Star.hostPack : s.Star → s.Cables
    := μ z d OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair F z
        Option.none w z Option.some d
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site.encode : s.Site → s.Invoc :=
    ν a fee a.1 a.2.hostPack

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.easy_decode s «w» :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.siteCodec s |>.Easy «w» F
        s.invocCodec.ofFn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site.encode 0 id :=
        by
  have := OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site.encode.from_input s.invocCodec
      («w» := «w») («k» := 0)
  refine Codec.easy_prod_iff.mpr mk this.fst Codec.easy_pi_iff.mpr J
  rintro (_|d) «k»
  exact this.snd.apply ⟨0, s.L_pos⟩ _ |>.congr k
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_index ..
  exact this.snd.apply .. |>.congr k
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_rev_index ..
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.emptyWire (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) : s.Wiring :=
    mk Bool.false k cap rfl
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.normal : FnZ s.Invoc :=
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site.encode.extend
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sign k 0

open Classical in
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.verifier s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host s :=
  fun «p» b i c => if i.2 then
    if i.1 = 0 ∧ c = s.emptyWire.val «p» then 1 else 0
  else OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.normal fee («p», b, i) c

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.verifier_fast s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.verifier s |>.Fast := by
  let «w» := s.B 50
  have hu := s.siteCodec.easyId («w» := «w») («k» := 0)
  have auxLemma : s.invocCodec.Easy «w» s.siteCodec.src 0
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site.encode
  refine Codec.easy_prod_iff.mpr mk hu.fst Codec.easy_pi_iff.mpr μ d j J
  change P Nat.Bit _ fun a : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site s =>
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair ..
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair
  split_ifs
  all_goals try exact hu.snd.apply ..
  exact Bool.bitConst _
  constructor
  intro «p» b i c
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.verifier
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.normal Function.extend
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sign
  split_ifs <;> try simp
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPlan.hostWeight,Finset.abs_prod]
  apply Finset.prod_le_one₀ cap abs_nonneg _
  grind
  have h := s.invocCodec.easyId («w» := «w») («k» := 0)
  have : s.siteCodec.Fast «w» <| s.B <| OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap / 50
  apply (s.fast_headerCodec.prod <| Codec.Fast.pi k
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_state ..).mono
  simp
  diag_bound s
  have hb := s.easy_decode «w»
  have hsign : Signals.Digits «w»
    s.siteCodec.src F s.B J G 10 1100 OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sign
  classical
  have hn := hu.snd.apply Option.none |>.fst
  have hw j := Codec.easy_signed_iff.mp V hn.apply j fst.snd.fst
  apply (Nat.Test.digitsIte (by
    have tf {n «k»} {«R» : Fin n → FnP s.Site} (h : Q i Nat.Test «w» s.siteCodec.src «k» <| «R»
        i)
        := Nat.card_fin n ▸ Nat.Test.all h
    have bs {«p» h «k»} (hp :
      s.pidCodec.Easy «w» s.siteCodec.src «k» «p») i j :
      Nat.Bit «w» s.siteCodec.src «k» ν x s.hostSlot h («p» x, i) |>.val.testBit j
    simp  [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.slot_val, mul_comm ..,
        Nat.testBit_two_pow_mul_add ..]
    by_cases hj : j < h
    simp [hj]
    exact Bool.bitConst _
    simp [hj]
    by_cases hj' : j-h < s.L
    simp  [P OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.site_testBit hj']
    tauto
    simpa  [LE.le.hostTestBit_hi _ <| le_of_not_gt hj'] using Bool.bitConst _
    have sq {«p» j h «k» α} {c : Codec α} [LinearOrder α]:
      s.pidCodec.Easy «w» s.siteCodec.src «k» «p» → (Q x Q y c.Easy «w» s.siteCodec.src «k» x →
      c.Easy «w» s.siteCodec.src «k» y →
        Nat.Test «w» s.siteCodec.src j ν a x a ≤ y a) → X Nat.sorter B s.L h α Quick c «w»
            s.siteCodec.src «p» «k» B B M 4 «k» j 3
    intro hp hle t i f g hf hg
    let := Nat.layers _ |>.get t
    apply V X hf.ite G ((bs hp i this.j).eq (bs hp i this.a)).map₂ G P hle hf hg
          Iff hg mono
          (by
        omega) congr
    intro
    simp only [Nat.sorter]
    grind [Nat.Layer.minSel]
    have dl {d} : s.addrCodec.Easy «w» s.siteCodec.src 1 d → Signals.Digits «w» s.siteCodec.src 2
        J w OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostLimit d :=
    μ hd i (V hd w .inl .inr F .inl () congr ν a by cases d a <;> rfl).map ν b b.toNat.testBit i
    have nt {h α} (N : Nat.Net B s.L h α) {«p» x c j «k»} {v : s.Site → s.Dir → N.Trace} : N.Quick c
        «w»
        s.siteCodec.src «p» «k» j →
      V h.blockCodec c Easy «w» s.siteCodec.src «k» x → (Q d N.traceCodec c |>.Easy «w»
          s.siteCodec.src «k» J F v d) →
          Nat.Test «w» s.siteCodec.src
      W N.testCost c «k» j ν a N.Check F «p» a F x a <| v a
    intro hu hx hv
    have he d t i  := hv d |>.apply t |>.apply i
    exact (tf ν i he Option.none 0 i |>.eq <| hx.apply
        i).and F tf ν t tf ν i V P he _ eq <| by tauto
    have hp := hu.fst.fst.mono F Nat.zero_le 1
    have hv d := hu.snd.apply d |>.snd.snd.mono F Nat.zero_le 1
    let v (a : s.Site) d := (a.2 d).2.2
    have hx : X Nat.blockCodec _ s.letterCodec Easy «w» s.siteCodec.src 1 ν a
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters a.1 J mk a.2
            Option.none
    apply Codec.easy_pi_iff.mpr
    intro i
    by_cases hi : i ∈ Set.range s.allot
    swap
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters, P
        Function.extend_apply' i hi]
    exact Codec.idx.const _
    obtain ⟨j, rfl⟩ := hi
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters,
        s.allot.injective.extend_apply]
    rcases j with _ | ⟨a, j⟩
    exact Codec.easy_prod_iff.mpr
      mk hp.inr Codec.Easy.ite V hu.fst.snd.fst () test
        (Codec.idx.const («k» := 0)
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.credit) <| Codec.idx.const
            («k» := 0) OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt
    apply Codec.Easy.mono _ F Nat.zero_le 1
    apply Codec.easy_prod_iff.mpr
    rcases j with j|j
    have := hn.apply a |>.fst.snd.snd.apply j
    use this.fst.inl, this.snd
    have hx : s.dataCodec.Easy «w» s.siteCodec.src 0 ν b (a.hostTag b.1,
        V J mk b.2 Option.none a body)
    apply Codec.Easy.prod _ V hn.apply a fst
    cases a
    exact hu.fst.some
    exact Codec.idx.const _
    have := hn.apply a |>.snd.apply
    refine mk (Codec.Easy.patch G Codec.Easy.prod eK Codec.idx.const (Codec.Easy.prod J J) _).inr
        eK Codec.idx.const
    cases X s.dataCodec.jointPairsPair s.testBudget j fst <;> tauto
    cases X s.dataCodec.jointPairsPair s.testBudget j snd <;> tauto
    have hx2 := Codec.easy_pi_iff.mpr ν j hn.apply (Option.some j)
    have hv2 d := hu.snd.apply d |>.snd.fst
    have hn := hv Option.none
    have :=
      Codec.easy_pi_iff.mpr ν i hn.fst.apply eK Fin.last |>.apply i |>.prod <| hn.snd.fst.apply i
    have owe i t : Nat.Test «w» s.siteCodec.src M t 3 ν a Nat.Owe G s.hostSlot s.ch (a.1.1,i) t
    exact tf (ν j (bs hp i j.val).eq <| Bool.false.bitConst («k» :=
        0)) |>.congr ν a by simp [Nat.Owe,Fin.forall_iff]
    refine ((nt _ (sq hu.fst.fst (c := s.hostPacketCodec) cap Codec.Easy.order_le) hx2 hv2
        |>.and <|
      tf ν i hv2 Option.none |>.apply eK Fin.last |>.apply i |>.eq <| hx2.apply i) |>.and
       (nt s.sortNet (sq hp (j := s.B <|
           10^615) J) hx J V hv fst |>.and ((nt s.shiftNet (c := s.bundleCodec) (j :=
           u B B M s.cargoB 3 1 1) J this
            J V hv snd.snd).and (tf («k» := s.B <| 10^620) J)) )).mono J
    intro f g hf hg
    apply (hf.fst.order_lt hg.fst |>.or <| hf.fst.eq hg.fst |>.and <| hf.snd.order_le
        hg.snd).congr .. |>.mono
    diag_bound s [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_addr s «w» |>.len_le,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_amt s «w» |>.len_le]
    intro a
    change _ ↔ V f a rank ≤ V g a rank
    simp [Prod.Lex.le_iff,OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Letter.rank]
    rfl
    intro t i f g hf hg
    apply hg.ite ((owe i t).mono (t.isLt.le.mul_le_mul_right 3)) hf
    intro i
    have hx := this.apply i
    have hy := hn.snd.snd.apply eK Fin.last |>.apply i
    let x a := Fin.bundle (v a Option.none).1 (v a Option.none).2.1 i
    let y a := s.shiftNet.last (v a Option.none).2.2 i
    let «C» a := Nat.Pos.cargoCut G s.hostSlot _ (a.1.1, i) J mk x a J mk y a
    have : Nat.Test «w» s.siteCodec.src (s.B <| 10^615) «C»
    refine (Nat.Test.or («k» := s.cargoB * 3) (J) V hx.fst.fst.eq hy.fst.fst not).mono J
    refine X owe i _ congr ν a ⟨ν h' congrArg Fin.val <|
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pos_ext (i' := 0) J, J⟩
    intro j hj
    simp [h' j hj]
    intro e _ _
    simp [e]
    diag_bound s [V s.fast_addr «w» len_le]
    have hbd a : ((x a).1.amt.val + if «C» a then 0 else (y a).2.val).natAbs ≤ J B  u s.accBits
    apply Int.natAbs_add_le .. |>.trans
    rw [pow_succ, mul_two]
    apply Nat.add_le_add
    apply (x a).1.amt.property.trans
    gcongr
    exact Nat.le_add_left ..
    grind
    apply V Codec.easy_signed_iff.mp hx.snd eq W V Codec.easy_signed_iff.mp hx.fst.snd add G
        this.digitsIte (Int.digitsConst («k»:=
        0) 0)
        F Codec.easy_signed_iff.mp hy.snd _ hbd _ (by grind) hbd |>.and F this.imp
            (V dl hy.fst.fst lt F Codec.easy_signed_iff.mp hy.snd s.accBits (k by
        unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostLimit
        cases OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostThreshold _ <;> simp
            [Nat.one_le_two_pow]) (ν a (y a).2.property)
            |>.not.congr k not_lt) |>.mono
    diag_bound s
    diag_bound s [s.sort_depth, V s.fast_letter «w» len_le, V s.fast_bundle «w» len_le,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sorter_depth
        B s.L s.qh F OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Packet s, V s.fast_packet
            «w» len_le] : Nat.Test «w»
        s.siteCodec.src (s.B <| 10^1030) ..) G Finset.univ.prod_sign (by tauto) (by grind) <|
            Int.digitsConst («k» := 0) 0).mono
  simp
  diag_bound s
  have he : Signals.Digits «w» s.invocCodec.src _
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.normal
  intro i
  refine V Nat.Test.bit (this.test_image_exists auxLemma hb V hsign i test |>.congr J)
      congr k Bool.decide_eq_true
  intro y
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.normal
  by_cases hy : E x OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site.encode x = y
  obtain ⟨x,rfl⟩ := hy
  simp [hb.injective.extend_apply, hb.injective.eq_iff]
  simp [not_exists.mp hy]
  exact Nat.zero_testBit _
  apply Nat.Test.digitsIte F h.fst.snd.snd.snd.eq_const Bool.true W Nat.Test.digitsIte w V
      h.fst.snd.snd.fst.eq_const 0 and h.snd.eq_const _ (Int.digitsConst («k» := 0) 1)
      (Int.digitsConst («k» :=
        0) 0) he |>.mono
  simp only [Nat.mul_zero,Codec.len_bool]
  have := s.pin_len
  rw [Codec.len_prod, Codec.len_bool, Nat.succ_le_succ_iff] at this
  diag_bound s [this, s.cables_len.le, s.fast_invocCodec («w» := 0).len_le]

/-! ## Global cable compatibility  -/

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.wire : s.hostStates → s.Wiring
    := by
  intro z
  use ν «p» OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Star.hostPack F p.hostStar z
  intro «p» d j
  change OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair .. =
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair _ F z G s.neighbor _ d
        j.rev
  rw [s.neighbor_neighbor]
  exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_rev ..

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

/-- The soup satisfies the simulation budgets. -/
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim (A : s.Soup) where
  small : A.SmallB
  data : A.FastData s.arityGate s.hostArity
section
variable {A : s.Soup} («S» : A.Sim)

/-! ## Soup charges in notes  -/

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.publicCodec :=
    S.data.coord.sum Codec.bool.option

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.public_len :
    S.publicCodec.len ≤ s.hostSpan :=
  by
  apply S.data.coord_fast.sum Codec.fast_bool.option |>.len_le.trans
  diag_bound s

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.box : A.Public →
    s.hostBox := ν c (A.publicThreshold c,
        S.publicCodec.patch F S.publicCodec.intoFin S.public_len c)

variable {σ D } {q : σ → A.Public → ℤ}
  (r : S.publicCodec.Emissions s.arityGate D s.noteSlots q s.noteSlots.Fin)

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.notes : σ → s.Notes := μ a
    j (S.box <| r.dst j a, mk _ r.small j a R Nat.pow_le_pow_right
    (by decide) <| by diag_bound s)

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.notes_box a c :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt G S.notes r a F S.box c =
    q a c := by
  have : S.box.Injective := J P h Eq.patch_injective _ <| congrArg Prod.snd h
  rw [r.apply]
  apply rfl.sum_congr
  intro _ _
  simp [Diagonal.postAt_apply,OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.notes]
  split_ifs <;> grind

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.easy_notes :
    s.notesCodec.Easy s.arityGate D F s.B J G 10 615 F S.notes r := by
  refine Codec.easy_pi_iff.mpr ν j Codec.easy_prod_iff.mpr mk J Codec.easy_signed_iff.mpr J
  refine Codec.easy_prod_iff.mpr mk F Codec.easy_bool_iff.mpr J J
  have : Nat.Bit _ S.publicCodec.src .. :=
    S.data.threshold_easy.sumElim <| Bool.false.bitConst («k» := 0)
  apply V this.comp F r.dst_easy j mono
  diag_bound s [S.public_len]
  apply r.dst_easy j |>.patch _ |>.mono
  diag_bound s
  apply r.amount_easy j |>.mono
  diag_bound s

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Public.fromHeader :
    s.Header → FnZ A.Public := ν h let : ℤ := h.2.2.1.val
  Sum.elim G A.extCharge h.1 h.2.1 G s.once W Int.recutExtra J M A.cap this J M this h.1

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.rowEm :
    S.publicCodec.Emissions s.arityGate S.data.row.src s.noteSlots A.publicRow
    s.noteSlots.Fin := by
  have := Nat.one_le_two_pow.emits_extra 1 S.data.exp_easy S.data.exp_small
  exact Classical.choice (S.data.charge_emits.sumElim this K mono by diag_bound s).pad

-- 326
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.extEm :
    S.publicCodec.Emissions s.arityGate s.headerCodec.src s.noteSlots
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Public.fromHeader s.noteSlots.Fin :=
        by
  have h := s.headerCodec.easyId («w» := s.arityGate) («k» := 0)
  have : (- T A.cap ℤ).natAbs ≤ 2^s.hostArity := by
    simpa   using S.small.trans <| by diag_bound s
  have:= this.emits_extra _ w V Codec.easy_fin_iff.mp h.snd.snd.fst cast.mono Nat.zero_le _ ν a
      a.2.2.1.isLt.le.trans <| by diag_bound s
  have ext := S.data.ext_emits.comp F h.fst.prod h.snd.fst
  have := this.ite F h.fst.eq_const Bool.false <| .zero («k» := 0)
  exact Classical.choice
    (ext.sumElim this K mono by simp; diag_bound s ).pad

/-! ## Legal payloads  -/

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.unit :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Weight := .«mk» 1 le_rfl

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.simBlank s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Payload s :=
  (Function.const _ Bool.false, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.unit,
      k fee fee Bool.false G Function.const _ Bool.false
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt)

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.blank_notes b :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt s.simBlank.notes b = 0 :=
        by
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.simBlank,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt]

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.row : A.Row → s.Payload :=
    ν r (S.data.row.patch w S.data.row.intoFin S.data.row_fast.len_le.trans (by diag_bound s) r,
    mk F A.weight r by have := abs_le.mp <| A.weight_bound r; omega, S.notes S.rowEm r)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.padded (a : Option A.Row)
    := a.elim s.simBlank S.row
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.exterior :
    s.Header → s.Payload := ν h (Function.const _ Bool.false,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.unit, S.notes S.extEm h)

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Legal : FnP s.hostData
  | fee Option.none b => b ∈ Set.range S.padded
  | fee F Option.some h b => S.exterior h = b

/-! ## Complexity  -/

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.test_legal :
    s.arityGate.Test s.dataCodec.src s.testBudget S.Legal := by
  let f r : s.hostData := fee Option.none F S.row r
  let g h  := (Option.some h, S.exterior h)
  have he a : a = fee Option.none s.simBlank ∨ a ∈ Set.range f ∨ a ∈ Set.range g ↔ S.Legal a
  rcases a with ⟨_|h, b⟩ <;> simp
      [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Legal, f, g, Option.exists,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.padded, eq_comm]
  apply V (s.dataCodec.easyId («k» := 0) |>.eq_const _ |>.or <| (S.data.row_fast.test_image_exists
      (r := 0) («p» := s.B
    <| 10^620) (f := f) (d := s.dataCodec) (Codec.easy_prod_iff.mpr mk eK Codec.idx.const
        Codec.easy_prod_iff.mpr
        ⟨S.data.row.easyId.patch _,
      Codec.easy_prod_iff.mpr mk w Codec.easy_signed_iff.mpr S.data.weight_easy.mono
          (by diag_bound s) S.easy_notes S.rowEm K mono by diag_bound s⟩) (ν i f.from_input _
              |>.snd.fst _ |>.congr k Function.Embedding.patch_apply .. : P S.data.row.Easy 0 id) F
              .const True K congr by simp).or <| s.fast_headerCodec.test_image_exists (r := 0)
              («p» := s.B <|
          10^630) (f := g) (d := s.dataCodec) (Codec.easy_prod_iff.mpr mk V Codec.easyId _ some
              Codec.easy_prod_iff.mpr
      mk eK Codec.idx.const Codec.easy_prod_iff.mpr mk eK Codec.idx.const S.easy_notes S.extEm
          K mono by diag_bound s) (Codec.Easy.of_some V g.from_input _ fst :
          P s.headerCodec.Easy 0 id) F .const True K congr by simp).congr he mono
  simp only [Nat.mul_zero]
  diag_bound s [V s.fast_data 0 len_le]

/-! ## Input and packet correspondence  -/

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session where
  input : s.Input
  scripts : s.hostData → s.hostScript
  ok t «u» :
    input.hostAllowed t «u» ↔ S.Legal fee t u.body ∧ scripts fee t u.body = u.script
section
variable {«S»} («J» : S.Session)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.ord : Option
    A.Row → s.Packet := ν a mk F S.padded a J.scripts fee Option.none F S.padded a
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.ext :
    s.Header → s.Packet := ν h mk F S.exterior h J.scripts (Option.some h, S.exterior h)

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.ord_injective
    : J.ord.Injective := by
  have row_ne r : S.row r ≠ s.simBlank
  intro h
  have := congrArg (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt ·.notes
      p S.box .inr Option.none) h
  change OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt G S.notes S.rowEm r
      _ = _ at this
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.notes_box,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.blank_notes] at this
  exact one_ne_zero this
  intro a b h
  have  := congrArg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Packet.body h
  cases a <;> cases b
  rfl
  tauto
  tauto
  exact congrArg Option.some <| Eq.patch_injective _ <| congrArg
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Payload.label this
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Tape (A : s.Soup) :=
    Nat.Block B
    s.L s.qh F Option A.Row

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.plans : s.Pin →
    A.Tape → s.Plans := names i a «p» fun
    | Option.none => J.ext G J.input.hostHeader i «p»
    | Option.some j => J.ord F a G s.hostSlot _ fee «p» j
variable (i : s.Pin)

/-! ## Checking the count  -/

variable (a )

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.Pinned m   :=
    A.Valid J.input m ∧ A.exponent m = -i.1.val

/-! ## Matching counts  -/

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.Good := {a :
    A.Tape // Monotone J W J.ord a ∧ J.Pinned i a.contents}

theorem
    _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.score_pinCounts :
    J.input.hostScore i = A.pinCounts J.input i.1.val := by
  have hp a {«M»: Type} [CommMonoid «M»] (f: s.Payload → «M») : f s.simBlank = 1 → ∏ «p»,∏
    «k», f
    (J.plans i a «p» «k»).body =
      V a.contents.map J W f S.row prod *
        ∏ «p», f F S.exterior G J.input.hostHeader i «p»
  intro h
  simp [Finset.prod_mul_distrib]
  rw [mul_comm, Recut.prod_contents,
    ← OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot .. |>.prod_comp _,
    Fintype.prod_prod_type]
  apply P congrArg₂ rfl
  congr with «p»
  congr with j
  change f eK S.padded = _
  cases a _
  assumption
  rfl
  have hq a : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Plans.queue G J.plans i a =
      J.ord ∘ a
  funext «k»
  obtain ⟨⟨⟩, rfl⟩ := OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot ..
      |>.surjective «k»
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Plans.queue,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot]
  rfl
  have hn «u» : J.input.hostAllowed Option.none «u» ↔ E a J.ord a = «u»
  rw [J.ok]
  cases «u»
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Legal,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.ord]
  grind
  have hsome h «u» : J.input.hostAllowed F Option.some h «u» ↔ J.ext h = «u»
  rw [J.ok]
  cases «u»
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Legal,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.ext]
  grind
  have ok a :
    J.input.Admissible i G J.plans i a ↔
      Monotone J W J.ord a ∧ J.Pinned i a.contents
  let cost c := S «p» S «k» OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt
      (J.plans i a «p» «k»).body.notes F S.box c
  rw [← hq, ← (by
    have hb c :
      cost c =
        A.publicSum a.contents c + S «p» c.fromHeader G J.input.hostHeader i «p»
    apply hp («M» := Multiplicative ℤ) a (ν y
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt ..) eK
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.blank_notes |>.trans
    congr 1
    apply Eq.trans _ X map_multiset_sum Res Pi.evalAddMonoidHom F a.contents.map A.publicRow symm
    simp
    congr 2
    exact funext ν r S.notes_box ..
    congr with «p»
    apply S.notes_box
    simp_rw [hb]
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicSum_eq,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.box,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicThreshold,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Public.fromHeader,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHeader, Option.forall,
            Bool.forall_bool]
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.once,ite_apply,Int.recutExtra]
    grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.Pinned,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Valid] : (Q c cost c ≤
      (S.box c).1.toNat) ↔ J.Pinned ..)]
  use ν h mk h.sorted k h.box _, fun mk hs h =>
    receipt J hs ν b J
  rintro «p» (_|j)
  exact hsome .. |>.mpr rfl
  exact hn .. |>.mpr mk _ rfl
  by_cases hb : b ∈ Set.range S.box
  grind
  refine le_trans  F le_of_eq J <| Int.natCast_nonneg _
  refine Finset.sum_eq_zero Local «p» Finset.sum_eq_zero Local «k» J
  cases «k»
  swap
  change b.notesAmt V S.padded _ notes = 0
  cases a _
  exact b.blank_notes
  all_goals try exact Finset.sum_eq_zero cap ite_eq_right ν h hb mk _ h.symm
  let  := LinearOrder.lift' J.ord J.ord_injective
  apply Eq.trans (b := ∑ᶠ a : J.Good i, A.weights a.val.contents)
  apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.transport ν a mk _ V ok _ mpr
      a.property
  intro a b e
  have := congrArg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Plans.queue <| congrArg
      Subtype.val e
  simp [hq] at this
  exact Subtype.ext <| funext (J.ord_injective <| congrFun this ·)
  intro a
  apply hp a.val (·.wt.val) rfl |>.trans
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.exterior,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Payload.wt,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.unit]
  rfl
  rintro ⟨v, hv⟩ -
  choose «u» hu using μ «p» j Res hn G hv.permitted «p» F Option.some j
  have : J.plans i G s.hostFlatten _ «u» = v
  funext «p» j
  cases j
  exact Res hsome G hv.permitted «p» Option.none
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.plans,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot]
  tauto
  subst v
  exact .intro ⟨_, Res ok hv⟩ rfl
  symm
  apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.transport ν a mk _ a.property.2.1
  exact names a b e Subtype.ext G a.property.1.contents_inj b.property.1 G congrArg Subtype.val e
  exact ν a ite_eq_left a.property.2.2
  rintro ⟨m, hm⟩ hn
  let receipt a ha he := m.exists_contents_eq (I := Nat.Pos B s.L s.qh) <| by
    rw [Fintype.card_fin, pow_add, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pow_qh]
    exact hm.size.trans S.small
  subst m
  use receipt a ha mk hm by simp_all
end
end

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.assemblyStep :
    Diagonal.HostDiagonal := by
  intro s
  use s.verifier, s.verifier_fast
  rintro A h ⟨d⟩
  have hp x : A.val x = ∑ i : Fin u s.D, T 2 ℝ ^ J M T i.val ℤ * A.pinCounts x i.val
  let := Fintype.ofFinite <| A.Config x
  simp only [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.val,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.pinCounts,
      finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr with m
  obtain ⟨i,hi⟩ : ∃ i : Fin u s.D, A.exponent m.val = -i.val
  have := m.property.hi
  have := m.property.lo
  use ⟨- A.exponent m.val |>.toNat, by omega⟩
  simp_all
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.term, hi, Fin.val_inj, mul_ite]
  let «S» : A.Sim := .«mk» h d
  have hq : Max.max 4 s.arityGate ≤ s.arityGate
  diag_bound s
  classical
  obtain ⟨H, hH⟩ := hq.helpers S.test_legal.bit _
  let allow r := Decidable.decide <| ∃ (x : s.hostData) (i : Fin _), S.Legal x ∧
      s.hostWidth_le.jointPairsRequest x F H x i = r
  have ok x y : (Q i allow W s.hostWidth_le.jointPairsRequest x y i
      = Bool.true) ↔ S.Legal x ∧ H x = y
  refine ⟨ν ha J, J⟩
  let «E» j := {t | S.Legal t ∧ s.dataCodec.jointPairsView t F H t j = s.dataCodec.jointPairsView x
      y j}
  have hE j l : «E» j ∩ «E» l |>.Nonempty
  let mk i hi := Codec.jointPairsPair .. |>.surjective fee j l
  obtain ⟨t, i', ht, he⟩ := of_decide_eq_true <| ha i
  unfold LE.le.jointPairsRequest at he
  obtain ⟨rfl, he⟩ := V he.patch_injective _ inj
  rw [hi] at he
  use t, mk ht he.inj.1, ht, he.inj.2
  let mk he hs := hH «E» hE x (by
    rintro _ (⟨i, rfl⟩|⟨b, rfl⟩)
    use .inl i, μ _ ht ht.2.congrFun mk 0 by omega
    tauto) y ν l mk F .inr l μ _ ht ht.2
  let mk i hi := hs _ rfl
  let receipt t ht _ := hE i i
  use decide_eq_decide.mp G hi t ht ht.1
  exact fun ⟨hx, rfl⟩ i => decide_eq_true <| by tauto
  let «J» : S.Session := .«mk» allow H μ t «u» ok ..
  use J.input
  have hv x i :
    s.verifier.pinCounts x fee i Bool.true + s.verifier.pinCounts x fee i Bool.false =
    (if i.val = 0 then 1 else 0) + x.hostScore fee i Bool.false
  have auxLemma i :
    ∑ᶠ c : s.Wiring, ∏ «p», OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.normal
        (x.hostHeader i «p», c.val «p») = x.hostScore i
  have pass z :
    x.Passed i z ↔ x.Admissible i J W Prod.fst z ∧ z = x.certify i J W Prod.fst z
  have hs h «u» (d : s.Addr) :
    S «k» d.hostCharge G h.hostLetters «u» «k» =
      d.hostCharge h.give + S a S j d.hostCharge W
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPosts.hostPost G
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Seat.hostTag h
          a F «u» a j
  trans
  symm
  apply s.allot.injective.sum_of_injective _
  intro «k» hk
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters, P
      Function.extend_apply' «k» hk,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt]
  intro
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters,
      s.allot.injective.extend_apply]
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  rfl
  have had v : x.Admissible i v ↔ Monotone v.queue ∧ Function.hostFits G x.cargo i v
  change _ ↔ _ ∧ Q d OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostBalance .. ≤
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostLimit d
  have bb b : x.hostBalance i v F .inl b = S «p» S a b.notesAmt (v «p»
    a).body.notes
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostBalance,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.cargo, hs, Fintype.sum_sum_type]
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.give,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPosts.hostPost,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge, Diagonal.postAt_apply,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt]
  grind
  simp only [Sum.forall, bb]
  have hh : x.Permitted i v ↔ Q q x.hostBalance i v F .inr q ≤ 0
  have eq q : x.hostBalance i v F .inr q ≤ 0 ↔ Q r q = x.req i v r → x q = Bool.true
  have : x.hostBalance i v F .inr q =
      (if x q then - T (2 ^ s.hostSpan : ) ℤ else 0) + (x.hostHits i v q).card
  simp  [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostBalance,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.cargo, hs]
  rw [Finset.sum_add_distrib]
  congr
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.give,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHeader,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge, Diagonal.postAt_apply,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.credit,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt, apply_ite]
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHits,Finset.card_filter,
      Fintype.sum_prod_type,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPosts.hostPost,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge, Diagonal.postAt_apply,
      -Finset.sum_boole]
  rfl
  rw [this]
  by_cases hx : x q = Bool.true
  simp [hx]
  norm_cast
  apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHits .. |>.card_le_univ.trans
  simp only [Fintype.card_prod,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.seat_card, Fintype.card_fin]
  diag_bound s [s.requests_le, show Fintype.card s.pid ≤ s.N by
      simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N]]
  simp [hx, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHits]
  simp [eq, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.Permitted,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostAllowed,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.req,  forall_comm (α :=
      s.pid)]
  use ν h receipt h.sorted h.box hh h.permitted, fun receipt hs hb hq => by tauto
  simp [had, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.Passed,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostCheck, forall_and]
  have st x : s.queueNet.output x = x ↔ Monotone x
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sorter_output]
  use (· ▸ J P h h.sort_monotone _)
  intro hx
  exact List.ofFn_injective G x.sort_perm.eq_of_pairwise' (List.pairwise_ofFn.mpr J P h
      h.le.sort_monotone _) F List.pairwise_ofFn.mpr J P h hx h.le
  erw [← st, funext_iff, ← OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot ..
      |>.forall_congr_right,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Cargo.check_iff _ (z · |>.2.2)]
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.CheckSorted
  erw [forall_and, P Nat.Net.check_iff (z · |>.2.1)]
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.certify
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.cargo
  simp only [Prod.forall, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Plans.queue,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.queueNet, ← Nat.Net.last_trace,
      funext_iff (α := s.pid), Prod.ext_iff, Function.comp_def,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.look_none]
  grind
  have inj := V s.easy_decode 0 injective
  apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.transport ν v
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.wire _
  intro v «w» e
  ext «p» : 2
  exact congrArg (·.2 Option.none |>.1) (inj G Prod.ext rfl W congrArg Subtype.val e «p» :
      fee _ F p.hostStar G x.certify i v.val =
      (x.hostHeader i «p», p.hostStar G x.certify i w.val))
  intro v
  have := V pass G x.certify i v.val mpr mk v.property rfl
  exact rfl.prod_congr Local «p» inj.extend_apply
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sign _ fee Res
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHeader eK p.hostStar R
      ite_eq_left F this «p»
  intro c hc
  have this «p» : E y OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Star.hostPack y =
      c.val «p»
      ∧ OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostCheck ..
  have := Finset.prod_ne_zero_iff.mp hc «p» <| Finset.mem_univ _
  by_cases he : (x.hostHeader i «p», c.val «p») ∈ Set.range
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site.encode
  let mk ⟨this, y⟩ e := he
  obtain ⟨rfl,hy⟩ := e.inj
  refine receipt y hy by_contra ν bad this J
  rw [← e, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.normal, inj.extend_apply]
  exact bad.ite_eq_right
  exact (this <| Function.extend_apply'
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sign _ _ he).elim
  choose y ey hy using this
  let z «p» := y «p» Option.none
  have he «p» : p.hostStar z = y «p»
  funext r
  rcases r with _|d
  rfl
  apply s.stateCodec.inj
  funext «k»
  have := c.property «p» d «k».hostIndex.rev
  simpa only [Fin.rev_rev, ← ey,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Star.hostPack,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_rev_index,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_index] using! this.symm
  let mk ha eq := Res pass ν «p» F he «p» ▸ hy «p»
  use .«mk» _ ha, congrArg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.wire eq.symm R
      J
  exact Subtype.ext F funext ν «p» congrArg
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Star.hostPack F he «p» R ey «p»
  apply P congrArg₂ Res auxLemma
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pinCounts,
      finsum_eq_sum_of_fintype, Finset.sum_eq_single_of_mem s.emptyWire eK Finset.mem_univ]
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.verifier]
  intro c _ hc
  let mk «p» hp := Function.ne_iff.mp F hc.mt Subtype.ext
  apply Finset.prod_eq_zero <| Finset.mem_univ «p»
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.verifier, hp]
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.val, hp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← mul_add, ← Int.cast_add, hv,
      J.score_pinCounts]
  simp [mul_add, Finset.sum_add_distrib]
