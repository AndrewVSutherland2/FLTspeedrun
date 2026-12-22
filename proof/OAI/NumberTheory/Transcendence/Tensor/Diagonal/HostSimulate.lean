module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostPacket
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBProfile

import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

/-! ## Computing the score by a local check with state  -/

abbrev queueNet := sorter (s.L + qh s) (Packet s)

abbrev State := Plan s × (queueNet s).Trace × Cargo.Cert s
abbrev stateCodec : Codec (State s) :=
  (planCodec s).prod (((queueNet s).traceCodec (packetCodec s)).prod (Cargo.certCodec s))

abbrev Star := Dir s → State s

abbrev Site := s.Header × Star s
abbrev siteCodec : Codec (Site s) := s.headerCodec.prod (pi fun _ => stateCodec s)

variable {s}

/-- Site compatibility. -/
def Check (h : s.Header) (z : Star s) : Prop :=
  CheckSorted h.1 (ordinary (z none).1) (fun d => (z d).2.1) ∧
  Cargo.Check h.1 (letters h (z none).1) (fun d => (z d).2.2)

open Classical in
def sign (a : Site s) : ℤ :=
  if Check a.1 a.2 then weight (a.2 none).1 else 0

abbrev States (s : Scale) := s.pid → State s

section
variable (x : s.Input) (i : s.Pin)

def Passed (z : States s) : Prop := ∀ p, Check (header x i p) (star z p)

def certify (v : Plans s) : States s :=
  fun p => (v p, (queueNet s).trace (ordinary ∘ v) p, Cargo.cert (cargo x i v) p)

theorem passed_iff (z : States s) :
    Passed x i z ↔ Admissible x i (Prod.fst ∘ z) ∧ z = certify x i (Prod.fst ∘ z) := by
  let v := Prod.fst ∘ z
  rw [admissible_iff, Passed]
  simp only [Check, forall_and]
  change (∀ p, CheckSorted p ((ordinary ∘ v) p) (star (fun p => (z p).2.1) p)) ∧
    (∀ p, Cargo.Check p (cargo x i v p) (star (fun p => (z p).2.2) p)) ↔ _
  rw [checkSorted_iff, Cargo.check_iff]
  constructor
  · rintro ⟨⟨h₁, h⟩, h₂, h'⟩
    exact ⟨⟨h, h'⟩, funext fun p => Prod.ext rfl (Prod.ext (congrFun h₁ p) (congrFun h₂ p))⟩
  · rintro ⟨⟨h, h'⟩, e⟩
    exact ⟨⟨congrArg (fun t p => (t p).2.1) e, h⟩, congrArg (fun t p => (t p).2.2) e, h'⟩

theorem transport {α β : Type} [Finite α] [Finite β] {f : α → ℤ} {g : β → ℤ}
    (e : α → β) (hi : Function.Injective e) (he : ∀ a, g (e a) = f a)
    (hs : ∀ b, g b ≠ 0 → b ∈ Set.range e) : ∑ᶠ b, g b = ∑ᶠ a, f a := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_of_injective e hi f g
    (fun b h => by_contradiction fun ne => h (hs b ne)) (fun a => (he a).symm)).symm

end

/-! ## Complexity of the local check  -/

section
variable (s) (w : ℕ)

theorem queue_depth : (queueNet s).depth ≤ (s.L + qh s)^2 := sorter_depth ..

theorem fast_state : (stateCodec s).Fast w (s.B (peak-gap/40)) :=
  ((fast_plan s w).prod (((queueNet s).fast_trace (fast_packet s w)).prod
    (Cargo.fast_cert s w))).mono (by
      rw [pow_qh]
      diag_bound s [queue_depth s])

theorem fast_site : (siteCodec s).Fast w (s.B (peak-gap/50)) :=
  (s.fast_headerCodec.prod (Fast.pi fun _ => fast_state s w)).mono (by
    rw [show Nat.card (Dir s) = s.L + 1 by simp [Dir]]
    diag_bound s)

theorem length_ok : 2 * (stateCodec s).len < s.n := by diag_bound s [(fast_state s 0).len_le]

theorem test_pass : Test w (siteCodec s).src (s.B (10^1030)) (fun a => Check a.1 a.2) := by
  have hu := Easy.id (siteCodec s) (w := w) (k := 0)
  have hp := hu.fst.fst
  have hv := (hu.snd.apply none).fst
  have hc := Cargo.test (v := fun (a : Site s) d => (a.2 d).2.2)
    (hp.mono (Nat.zero_le _)) (easy_letters hu.fst hv)
    (fun d => (hu.snd.apply d).snd.snd.mono (Nat.zero_le _))
  have hs := test_sorted (v := fun (a : Site s) d => (a.2 d).2.1)
    (sorter_quick (c := packetCodec s) hp (fun _ _ => Easy.order_le)) (easy_ordinary hv)
    (fun d => (hu.snd.apply d).snd.fst)
  exact (hs.and hc).mono (by
    rw [Net.testCost, pow_qh]
    diag_bound s [sorter_depth (s.L + qh s) (Packet s), (fast_packet s w).len_le])

theorem digits_sign : Digits w (siteCodec s).src (s.B (10^1100)) sign := by
  classical
  exact (Digits.ite (test_pass s w)
    (digits_weight (((Easy.id (siteCodec s)).snd.apply none).fst))
    (.const (k := 0) 0)).mono (by diag_bound s)

end

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. The extra pin bit reserves a separate branch for the unit summand.
-/

def pair (a b : State s) (j : Fin s.n) : Bool :=
  if hj : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_, hj⟩)
  else if hj : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_, hj⟩)
  else false

theorem pair_rev (a b : State s) (j : Fin s.n) : pair a b j = pair b a j.rev := by
  -- The two end blocks do not overlap. Reversal exchanges them.
  have disjoint (h : j.val < (stateCodec s).len) : ¬ j.rev.val < (stateCodec s).len := by
    have hl := length_ok s
    rw [two_mul] at hl
    rw [Fin.val_rev]
    exact Nat.not_lt.mpr (Nat.le_sub_of_add_le ((Nat.add_le_add le_rfl h).trans hl.le))
  simp only [pair, Fin.rev_rev]
  exact dite_dite_comm _ _ disjoint

def index (k : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos k).val, ((stateCodec s).pos k).isLt.trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt (length_ok s))⟩

theorem pair_index (a b : State s) (k) : pair a b (index k) = (stateCodec s).val a k := by
  simp only [pair, index, dite_eq_left (Fin.isLt _), Fin.eta, Equiv.symm_apply_apply]

theorem pair_rev_index (a b : State s) (k) : pair a b (index k).rev = (stateCodec s).val b k := by
  rw [← pair_rev, pair_index]

def pack (z : Star s) : s.Cables := fun d => pair (z none) (z (some d))

def encode (a : Site s) : s.Invoc := (a.1, pack a.2)

theorem easy_encode (s : Scale) (w : ℕ) : s.invocCodec.Easy w (siteCodec s).src 0 encode := by
  have ha := Easy.id (siteCodec s) (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr fun d j => ?_⟩
  change Fin s.n at j
  change Bit _ _ _ (fun a : Site s => pair (a.2 none) (a.2 (some d)) j)
  unfold pair
  split_ifs
  · exact ha.snd.apply none _
  · exact ha.snd.apply (some d) _
  · exact .const _

theorem easy_decode (s : Scale) (w : ℕ) : (siteCodec s).Easy w (s.invocCodec.ofFn encode) 0 id := by
  have ha := Easy.from_input s.invocCodec encode (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr ?_⟩
  rintro (_|d) k
  · exact (ha.snd.apply ⟨0, s.L_pos⟩ (index k)).congr fun _ => pair_index ..
  · exact (ha.snd.apply d (index k).rev).congr fun _ => pair_rev_index ..

def emptyWire (s : Scale) : s.Wiring := ⟨fun _ _ _ => false, fun _ _ _ => rfl⟩

def normal : s.Invoc → ℤ := Function.extend encode sign (fun _ => 0)

open Classical in
def verifier (s : Scale) : Host s :=
  fun p b i c => if i.2 then
    if i.1 = 0 ∧ c = (emptyWire s).val p then 1 else 0
  else normal ((p, b, i), c)

theorem verifier_fast (s : Scale) : (verifier s).Fast := by
  classical
  constructor
  · intro p b i c
    unfold verifier normal Function.extend
    unfold sign
    split_ifs <;> first | exact weight_abs _ | simp
  have h := Easy.id s.invocCodec (w := s.B 50) (k := 0)
  have hp := h.fst.snd.snd
  have hs := (hp.fst.eq_const 0).and (h.snd.eq_const (fun _ _ => false))
  have hn := (fast_site s _).digits_extend (easy_encode s _) (easy_decode s _)
    (digits_sign s (s.B 50))
  exact (Digits.ite (hp.snd.eq_const true)
    (Digits.ite hs (.const (k := 0) 1) (.const (k := 0) 0)) hn).mono (by
      rw [Nat.mul_zero]
      simp only [len_bool]
      have hlen := s.pin_len
      rw [Scale.pinCodec, len_prod, len_bool, Nat.succ_le_succ_iff] at hlen
      diag_bound s [hlen, s.cables_len.le, (s.fast_invocCodec (w := 0)).len_le])

/-! ## Global cable compatibility  -/

def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p), by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor]
  exact pair_rev ..⟩

theorem normal_count (x : s.Input) (i : s.Pin) :
    ∑ᶠ c : s.Wiring, ∏ p, normal (header x i p, c.val p) = score x i := by
  have inj := (easy_decode s 0).injective
  unfold score
  refine transport (fun v => wire (certify x i v.val)) ?_ ?_ ?_
  · intro v w e
    refine Subtype.ext (funext fun p => ?_)
    have a := congrFun (congrArg Subtype.val e) p
    have b : (header x i p, star (certify x i v.val) p) =
        (header x i p, star (certify x i w.val) p) := inj (Prod.ext rfl a)
    exact congrArg (fun a => (a.2 none).1) b
  · intro v
    have h := (passed_iff x i (certify x i v.val)).mpr ⟨v.property, rfl⟩
    exact Finset.prod_congr rfl fun p _ =>
      (inj.extend_apply sign (fun _ => 0) (header x i p, star (certify x i v.val) p)).trans
        (ite_eq_left (h p))
  intro c hc
  have h (p : s.pid) : ∃ y, pack y = c.val p ∧ Check (header x i p) y := by
    have hn := Finset.prod_ne_zero_iff.mp hc p (Finset.mem_univ _)
    by_cases he : (header x i p, c.val p) ∈ Set.range encode
    · obtain ⟨⟨h,y⟩,e⟩ := he
      obtain ⟨rfl,hy⟩ := Prod.mk.inj e
      refine ⟨y,hy,by_contra fun bad => hn ?_⟩
      rw [← e, normal, inj.extend_apply]
      exact ite_eq_right bad
    · exact (hn (Function.extend_apply' sign (fun _ => 0) _ he)).elim
  choose y ey hy using h
  let z p := y p none
  have he (p) : star z p = y p := by
    funext r
    cases r with
    | none => rfl
    | some d =>
      apply (stateCodec s).inj
      funext k
      have h := c.property p d (index k).rev
      rw [Fin.rev_rev, ← ey, ← ey, pack, pack, pair_rev_index, pair_index] at h
      exact h.symm
  obtain ⟨ha, eq⟩ := (passed_iff x i z).mp fun p => (he p).symm ▸ hy p
  refine ⟨⟨_,ha⟩, (congrArg wire eq.symm).trans ?_⟩
  exact Subtype.ext (funext fun p => (congrArg pack (he p)).trans (ey p))

theorem verifier_count (x : s.Input) (i : Fin (s.D+1)) :
    (verifier s).pinCounts x (i, true) + (verifier s).pinCounts x (i, false) =
    (if i.val = 0 then 1 else 0) + score x (i, false) := by
  classical
  refine congrArg₂ (· + ·) ?_ (normal_count x (i, false))
  rw [pinCounts, finsum_eq_sum_of_fintype, Finset.sum_eq_single_of_mem (emptyWire s)
    (Finset.mem_univ _)]
  · by_cases h : i = 0 <;> simp [verifier, h]
  · intro c _ hc
    obtain ⟨p, hp⟩ := Function.ne_iff.mp (mt Subtype.ext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [verifier, hp])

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
  data : A.FastData (arityGate s) (arity s)

namespace Sim
variable {A : Soup s} (S : Sim A)

/-! ## Soup charges in notes  -/

abbrev publicCodec := S.data.coord.sum Codec.bool.option

theorem public_len : S.publicCodec.len ≤ span s :=
  (S.data.coord_fast.sum fast_bool.option).len_le.trans (by diag_bound s)

def box (c : A.Public) : Box s :=
  (A.publicThreshold c, S.publicCodec.patch (S.publicCodec.intoFin S.public_len) c)

section

variable {σ : Type} {D : Signals σ} {q : σ → A.Public → ℤ}
  (r : S.publicCodec.Emissions (arityGate s) D (noteSlots s) q (Fin (noteSlots s)))

def notes (a : σ) : Notes s :=
  fun j => (S.box (r.dst j a), ⟨r.amount j a, (r.small j a).trans
    (Nat.pow_le_pow_right (by decide) (by diag_bound s))⟩)

theorem notes_box (a : σ) (c : A.Public) : notesAmt (S.notes r a) (S.box c) = q a c := by
  have inj : Function.Injective S.box := fun _ _ h => patch_injective _ (congrArg Prod.snd h)
  rw [r.apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
    inj.eq_iff rfl rfl

theorem notes_outside (a : σ) {b} (hb : b ∉ Set.range S.box) : notesAmt (S.notes r a) b = 0 :=
  Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hb ⟨_, h.symm⟩)

theorem easy_notes : (notesCodec s).Easy (arityGate s) D (s.B (10^615)) (S.notes r) := by
  refine easy_pi_iff.mpr fun j => easy_prod_iff.mpr ⟨?_, easy_signed_iff.mpr ?_⟩
  · refine easy_prod_iff.mpr ⟨easy_bool_iff.mpr ?_, ?_⟩
    · have ht : Bit (arityGate s) S.publicCodec.src (arity s + 0 + 1) A.publicThreshold :=
        S.data.threshold_easy.sumElim (b := Codec.bool.option) (.const (k := 0) false)
      exact (ht.comp (r.dst_easy j)).mono (by diag_bound s [S.public_len])
    · exact ((r.dst_easy j).patch _).mono (by diag_bound s)
  · exact (r.amount_easy j).mono (by diag_bound s)

end

def fromHeader (h : s.Header) : A.Public → ℤ :=
  let i : ℤ := h.2.2.1.val
  Sum.elim (A.extCharge h.1 h.2.1) (once s (extra (-A.cap) i (-i)) h.1)

def rowEm : S.publicCodec.Emissions (arityGate s) S.data.row.src (noteSlots s)
    A.publicRow (Fin (noteSlots s)) := by
  have e := emits_extra 1 Nat.one_le_two_pow S.data.exp_easy S.data.exp_small
  exact Classical.choice ((S.data.charge_emits.sumElim e).mono (by diag_bound s)).pad

def extEm : S.publicCodec.Emissions (arityGate s) s.headerCodec.src (noteSlots s)
    (fromHeader (A := A)) (Fin (noteSlots s)) := by
  have h := Easy.id s.headerCodec (w := arityGate s) (k := 0)
  have u : (-(A.cap : ℤ)).natAbs ≤ 2^arity s := by
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using S.small.trans (by diag_bound s)
  have e := emits_extra _ u (h.snd.snd.fst.fin_val.cast.mono (Nat.zero_le _)) (by
    intro a; rw [Int.natAbs_natCast]; exact a.2.2.1.isLt.le.trans (by diag_bound s))
  have ext := Emits.comp (d := Soup.inputCodec s) S.data.ext_emits (h.fst.prod h.snd.fst)
  have bonus := Emits.ite (h.fst.eq_const (fun _ => false)) e (.zero (k := 0))
  exact Classical.choice
    ((ext.sumElim bonus).mono (by rw [Nat.mul_zero]; diag_bound s [s.pid_len.le])).pad

/-! ## Legal payloads  -/

def unit : Weight := ⟨1, le_rfl⟩

def blank (s : Scale) : Payload s :=
  (fun _ => false, unit, fun _ => ((false, fun _ => false), zeroAmt))

theorem blank_notes (b : Box s) : notesAmt (blank s).notes b = 0 := by
  simp [notesAmt, blank, zeroAmt, Payload.notes]

def row (r : A.Row) : Payload s :=
  (S.data.row.patch (S.data.row.intoFin (S.data.row_fast.len_le.trans (by diag_bound s))) r,
    ⟨A.weight r, by simpa [← Int.ofNat_le] using A.weight_bound r⟩, S.notes S.rowEm r)

def padded (a : Option A.Row) : Payload s := a.elim (blank s) S.row

def exterior (h : s.Header) : Payload s := (fun _ => false, unit, S.notes S.extEm h)

def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b

/-! ## Complexity  -/

theorem test_legal : Test (arityGate s) (dataCodec s).src (testBudget s) S.Legal := by
  let f (r : A.Row) : Data s := (none, S.row r)
  let g (h : s.Header) : Data s := (some h, S.exterior h)
  have he (a : Data s) : (a = (none, blank s) ∨ a ∈ Set.range f ∨ a ∈ Set.range g) ↔ S.Legal a := by
    rcases a with ⟨_|h, b⟩ <;> simp [Legal, Set.mem_range, f, g, Option.exists, padded, eq_comm]
  have hb := (Easy.id (dataCodec s) (w := arityGate s) (k := 0)).eq_const (none, blank s)
  have hf : S.data.row.Easy (arityGate s) ((dataCodec s).ofFn f) 0 id :=
    Easy.of_patch (Easy.from_input (dataCodec s) f).snd.fst
  have hg : s.headerCodec.Easy (arityGate s) ((dataCodec s).ofFn g) 0 id :=
    Easy.of_some (Easy.from_input (dataCodec s) g).fst
  have hu := S.data.row_fast.test_image (p := s.B (10^620)) (f := f) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨.const _, easy_prod_iff.mpr ⟨(Easy.id S.data.row).patch _,
      easy_prod_iff.mpr ⟨easy_signed_iff.mpr (S.data.weight_easy.mono (by diag_bound s)),
      (S.easy_notes S.rowEm).mono (by diag_bound s)⟩⟩⟩) hf
  have hv := s.fast_headerCodec.test_image (p := s.B (10^630)) (f := g) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨(Easy.id _).some, easy_prod_iff.mpr
      ⟨.const _, easy_prod_iff.mpr ⟨.const _,
        (S.easy_notes S.extEm).mono (by diag_bound s)⟩⟩⟩) hg
  exact ((hb.or (hu.or hv)).congr he).mono (by
    simp only [Nat.mul_zero]
    diag_bound s [(fast_data s 0).len_le])

/-! ## Input and packet correspondence  -/

structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok (t : Option s.Header) (u : Packet s) :
    Allowed input t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script

namespace Session

variable {S} (J : S.Session)

def ord (a : Option A.Row) : Packet s := ⟨S.padded a, J.scripts (none, S.padded a)⟩

def ext (h : s.Header) : Packet s := ⟨S.exterior h, J.scripts (some h, S.exterior h)⟩

theorem allowed_none (u) : Allowed J.input none u ↔ ∃ a, J.ord a = u := by
  rw [J.ok]
  rcases u with ⟨b, y⟩
  change (b ∈ Set.range S.padded ∧ J.scripts (none, b) = y) ↔
    ∃ a, (S.padded a, J.scripts (none, S.padded a)) = (b, y)
  simp only [Set.mem_range, Prod.mk.injEq, ← exists_and_right]
  exact exists_congr fun a => and_congr_right fun e => by rw [e]

theorem allowed_some (h u) : Allowed J.input (some h) u ↔ J.ext h = u := by
  rw [J.ok]
  rcases u with ⟨b, y⟩
  change (S.exterior h = b ∧ J.scripts (some h, b) = y) ↔
    (S.exterior h, J.scripts (some h, S.exterior h)) = (b, y)
  simp only [Prod.mk.injEq]
  exact and_congr_right fun e => by rw [e]

theorem ord_injective : Function.Injective J.ord := by
  have row_ne (r) : S.row r ≠ blank s := by
    intro h
    have e := congrArg (fun a => notesAmt a.notes (S.box (.inr none))) h
    change notesAmt (S.notes S.rowEm r) _ = _ at e
    rw [notes_box, blank_notes] at e
    exact one_ne_zero e
  intro a b h
  have e : S.padded a = S.padded b := congrArg Packet.body h
  cases a <;> cases b
  · rfl
  · exact (row_ne _ e.symm).elim
  · exact (row_ne _ e).elim
  · exact congrArg some (patch_injective _ (congrArg Payload.label e))

abbrev Tape (A : Soup s) := Block (s.L + qh s) (Option A.Row)

def plans (i : s.Pin) (a : Tape A) : Plans s :=
  fun p => fun
    | none => J.ext (header J.input i p)
    | some j => J.ord (a (slot s _ (p, j)))

variable (i : s.Pin)

theorem queue_plans (a) : queue (J.plans i a) = J.ord ∘ a := by
  funext k
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective k
  rw [queue, flatten_slot]
  rfl

/-! ## Checking the count  -/

variable (a : Tape A)

theorem prod_plans {M : Type} [CommMonoid M] (f : Payload s → M) (h : f (blank s) = 1) :
    (∏ p, ∏ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).prod *
        ∏ p, f (S.exterior (header J.input i p)) := by
  simp only [Fintype.prod_option, Finset.prod_mul_distrib]
  rw [mul_comm, prod_contents,
    ← (slot s (qh s)).prod_comp (fun k => Option.elim (a k) 1 (f ∘ S.row)),
    Fintype.prod_prod_type]
  refine congrArg₂ _ ?_ rfl
  refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun j _ => ?_
  change f (S.padded (a (slot s _ (p, j)))) = _
  cases a _
  · exact h
  · rfl

theorem box_plans (c : A.Public) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes (S.box c)) =
      A.publicSum (contents a) c + ∑ p, fromHeader (A := A) (header J.input i p) c := by
  refine (J.prod_plans (M := Multiplicative ℤ) i a
    (fun y => notesAmt y.notes (S.box c)) (blank_notes _)).trans ?_
  change ((contents a).map _).sum + ∑ p,
    notesAmt (S.exterior (header J.input i p)).notes (S.box c) = _
  congr 1
  · let ev := Pi.evalAddMonoidHom (fun _ : A.Public => ℤ) c
    refine Eq.trans ?_ (map_multiset_sum ev ((contents a).map A.publicRow)).symm
    rw [Multiset.map_map]
    exact congrArg (fun f => ((contents a).map f).sum) (funext fun r => S.notes_box S.rowEm r c)
  · exact Finset.sum_congr rfl fun p _ => S.notes_box S.extEm _ c

def Pinned (m : Multiset A.Row) : Prop := A.Valid J.input m ∧ A.exponent m = -(i.1.val : ℤ)

theorem admissible_plans :
    Admissible J.input i (J.plans i a) ↔
      Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a) := by
  rw [← J.queue_plans i]
  have ok : (∀ c, (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes (S.box c)) ≤
      (S.box c).1.toNat) ↔ J.Pinned i (contents a) := by
    simp only [box_plans]
    simp only [Soup.publicSum_eq, box, Soup.publicThreshold, Sum.forall,
      Sum.elim_inl, Sum.elim_inr, fromHeader, header, sum_once, Option.forall,
      Bool.forall_bool, extra, Bool.toNat_false, Nat.cast_zero]
    constructor
    · rintro ⟨hc, hs, hl, hu⟩
      rw [← sub_eq_add_neg, sub_nonpos, Int.ofNat_le] at hs
      have e : A.exponent (contents a) + (i.1.val : ℤ) = 0 :=
        le_antisymm hu (neg_nonpos.mp (by rwa [neg_add]))
      have he := eq_neg_of_add_eq_zero_left e
      have le : (i.1.val : ℤ) ≤ s.D := Int.ofNat_le.mpr (Nat.le_of_lt_succ i.1.isLt)
      exact ⟨⟨hs, (neg_le_neg le).trans_eq he.symm,
        he.trans_le (neg_nonpos.mpr (Int.natCast_nonneg _)), hc⟩, he⟩
    · rintro ⟨⟨hs, _, _, hc⟩, he⟩
      refine ⟨hc, ?_, ?_, ?_⟩
      · rw [← sub_eq_add_neg, sub_nonpos, Int.ofNat_le]
        exact hs
      · simp [he]
      · simp [he]
  rw [← ok]
  refine ⟨fun h => ⟨h.sorted, fun _ => h.box _⟩, fun ⟨hs, h⟩ =>
    ⟨?_, hs, fun b => ?_⟩⟩
  · rintro p (_|j)
    · exact (J.allowed_some ..).mpr rfl
    · exact (J.allowed_none ..).mpr ⟨_, rfl⟩
  by_cases hb : b ∈ Set.range S.box
  · obtain ⟨c, rfl⟩ := hb; exact h c
  · refine le_trans (b := 0) (le_of_eq ?_) (Int.natCast_nonneg _)
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_
    cases k with
    | none => exact S.notes_outside S.extEm _ hb
    | some j =>
      change notesAmt (S.padded (a (slot s _ (p, j)))).notes b = 0
      cases a _
      · exact blank_notes b
      · exact S.notes_outside S.rowEm _ hb

/-! ## Matching counts  -/

abbrev Good := {a : Tape A // Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a)}

theorem score_eq : score J.input i = ∑ᶠ a : J.Good i, A.weights (contents a.val) := by
  unfold score
  refine transport (fun a => ⟨J.plans i a.val, (J.admissible_plans ..).mpr a.property⟩) ?_ ?_ ?_
  · intro a b e
    have he := congrArg queue (congrArg Subtype.val e)
    rw [queue_plans, queue_plans] at he
    exact Subtype.ext (funext fun k => J.ord_injective (congrFun he k))
  · intro a
    have he := J.prod_plans i a.val (fun y => y.wt.val) rfl
    change weights _ = A.weights _ * ∏ _ : s.pid, (1 : ℤ) at he
    rwa [Finset.prod_const_one, mul_one] at he
  · rintro ⟨v, hv⟩ -
    choose u hu using fun p j => (J.allowed_none ..).mp (hv.permitted p (some j))
    have e : J.plans i (flatten s _ u) = v := by
      refine funext fun p => funext ?_
      rintro (_|j)
      · exact (J.allowed_some ..).mp (hv.permitted p none)
      · rw [plans, flatten_slot]
        exact hu p j
    subst v
    exact ⟨⟨_, (J.admissible_plans ..).mp hv⟩, rfl⟩

theorem score_pinCounts : score J.input i = A.pinCounts J.input i.1.val := by
  let : LinearOrder (Option A.Row) := LinearOrder.lift' J.ord J.ord_injective
  rw [score_eq, Soup.pinCounts]
  symm
  refine transport (fun a => ⟨contents a.val, a.property.2.1⟩) ?_ ?_ ?_
  · intro a b e
    apply Subtype.ext
    exact contents_inj (v := a.val) (w := b.val) a.property.1 b.property.1 (congrArg Subtype.val e)
  · exact fun a => ite_eq_left a.property.2.2
  · rintro ⟨m, hm⟩ hn
    have he : A.exponent m = -(i.1.val : ℤ) := of_not_not (fun h => hn (ite_eq_right h))
    have h : m.card ≤ Fintype.card (Pos (s.L + qh s)) := by
      rw [Fintype.card_fin, pow_add, pow_qh]
      exact hm.size.trans S.small
    obtain ⟨a, ha, rfl⟩ := exists_contents_eq m h
    exact ⟨⟨a, ha, hm, he⟩, rfl⟩

end Session
end Sim

theorem assemblyStep : HostDiagonal := by
  intro s
  refine ⟨verifier s, verifier_fast s, fun A h ⟨d⟩ => ?_⟩
  let S : Sim A := ⟨h, d⟩
  have hg : 4 ≤ arityGate s := by diag_bound s
  obtain ⟨x, y, hy⟩ := JointPairs.realize (width_le s) (max_le hg le_rfl) (s.B_pos _) S.test_legal
  let J : S.Session := ⟨x, y, fun t u => hy (t, u.body) u.script⟩
  refine ⟨J.input, val_eq_one_add _ _ _ ?_⟩
  simp [verifier_count, J.score_pinCounts]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
