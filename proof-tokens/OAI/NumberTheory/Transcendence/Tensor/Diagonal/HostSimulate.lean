-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostPacket
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBProfile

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
set_option exponentiation.threshold 6000
open Codec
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
def Check (h : s.Header) (z : Star s)  :=
  CheckSorted h.1 F ordinary (z none).1 (ν d (z d).2.1) ∧
  Cargo.Check h.1 G letters h (z none).1 ν d (z d).2.2

open Classical in
def sign (a : Site s)  :=
  if Check a.1 a.2 then weight (a.2 none).1 else 0
abbrev States s := s.pid → State s

section
variable (x : s.Input) (i : s.Pin)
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
end

/-! ## Complexity of the local check  -/

section
variable (s) («w» : ℕ)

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
      (sorter_quick (c := packetCodec s) hp μ _ _ Easy.order_le) F easy_ordinary hv
      (hu.snd.apply · |>.snd.fst) |>.and <| Cargo.test
      w hp.mono Nat.zero_le _ G easy_letters hu.fst hv
      ν d hu.snd.apply d |>.snd.snd.mono <| Nat.zero_le _).mono
    diag_bound s [sorter_depth B s.L F qh s <| Packet s, fast_packet s «w» |>.len_le] : Test «w»
        localVal.src (s.B <| 10^1030) ν a Check a.1 a.2)
    F digits_weight V (Easy.id <| localVal).snd.apply none fst
    <| .const («k» := 0) 0).mono
  diag_bound s
end

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. The extra pin bit reserves a separate branch for the unit summand.
-/

def pair (a b : State s) (j : Fin s.n)  :=
  if hj : j.val < V stateCodec s len then
    V stateCodec s val a <| stateCodec s |>.pos.symm mk _ hj
  else if hj : j.rev.val < V stateCodec s len then
    V stateCodec s val b <| stateCodec s |>.pos.symm mk _ hj
  else false

theorem pair_rev a b (j : Fin s.n) : pair a b j = pair b a j.rev := by
  grind [pair, Fin.rev_rev, length_ok]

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
  else normal ((p, b, i), c)

theorem verifier_fast s : verifier s |>.Fast := by
  have auxLemma (s : Scale) «w» : s.invocCodec.Easy «w» V siteCodec s src 0 encode
  have ha := Easy.id F siteCodec s («w» := «w») («k» := 0)
  refine easy_prod_iff.mpr mk ha.fst easy_pi_iff.mpr μ d j J
  change Bit _ _ _ fun a : Site s => pair ..
  unfold pair
  split_ifs
  exact ha.snd.apply ..
  exact ha.snd.apply ..
  exact .const _
  classical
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
  have h p : E y pack y = c.val p ∧ Check W header x i p y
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
  by_cases h : i = 0 <;> simp [verifier, h]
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
variable {s : Scale}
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

section
variable {σ : Type} {D : Signals σ} {q : σ → A.Public → ℤ}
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
end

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
  (Function.const _ false, unit, k ((false, Function.const _ false), zeroAmt))
theorem blank_notes b : notesAmt V blank s notes b = 0 := by
  simp [notesAmt, blank, zeroAmt, Payload.notes]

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
  rcases a with ⟨_|h, b⟩ <;> simp [Legal, Set.mem_range, f, g, Option.exists, padded, eq_comm]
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

variable (a : Tape A)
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

def Pinned (m : Multiset A.Row)  := A.Valid J.input m ∧ A.exponent m = -i.1.val
theorem admissible_plans :
    Admissible J.input i G J.plans i a ↔
      Monotone (J.ord ∘ a) ∧ J.Pinned i F contents a := by
  rw [← J.queue_plans i, ← (by
    simp only [box_plans]
    simp only [Soup.publicSum_eq, box, Soup.publicThreshold, Sum.forall,
      Sum.elim_inl, Sum.elim_inr, fromHeader, header, sum_once, Option.forall,
      Bool.forall_bool, extra, Bool.toNat_false, Nat.cast_zero]
    constructor
    rintro ⟨hc, hs, hl, hu⟩
    use ⟨by omega, by omega, by omega, hc⟩
    omega
    exact fun ⟨.«mk» hs _ _ hc, he⟩ => by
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
