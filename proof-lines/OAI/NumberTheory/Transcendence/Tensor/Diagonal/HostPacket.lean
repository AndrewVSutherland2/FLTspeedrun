module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCargo
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLift
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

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

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
set_option exponentiation.threshold 6000
open Codec
variable (s : Scale)
/-- Weight in -1, 0, 1. -/
abbrev Weight := Signed 0

/-- Fixed arity of charge contributions per packet. -/
abbrev arity := s.B (10^600)
abbrev noteSlots := s.B (10^605)
abbrev Notes := Fin (noteSlots s) → Box s × Amt s
abbrev notesCodec : Codec (Notes s) := pi fun _ => (boxCodec s).prod (amtCodec s)
abbrev Payload := Label s × Weight × Notes s
abbrev Payload.label {s} (p : Payload s) := p.1
abbrev Payload.wt {s} (p : Payload s) := p.2.1
abbrev Payload.notes {s} (p : Payload s) := p.2.2
abbrev payloadCodec : Codec (Payload s) := (labelCodec s).prod ((signed 0).prod (notesCodec s))

/-- Data to be tested by permissions. -/
abbrev Data := Option s.Header × Payload s
abbrev dataCodec : Codec (Data s) := s.headerCodec.option.prod (payloadCodec s)

/-- Test cost (also length of script). -/
abbrev testBudget := s.B (10^700)

/-- Width for the permission test. -/
abbrev arityGate := s.B 30000
abbrev Script := JointPairs.Script (testBudget s) (arityGate s)
abbrev scriptCodec : Codec (Script s) := JointPairs.scriptCodec _ _

/-- Keep the codec order separate from the product order. -/
def Packet := Payload s × Script s
abbrev Packet.body {s} (u : Packet s) := u.1
abbrev Packet.script {s} (u : Packet s) := u.2
abbrev packetCodec : Codec (Packet s) := (payloadCodec s).prod (scriptCodec s)
instance : Finite (Packet s) := (packetCodec s).finite_dom
instance : LinearOrder (Packet s) := (packetCodec s).order
theorem fast_payload (w : ℕ) : (payloadCodec s).Fast w (s.B (10^615)) :=
  let hn := fast_pi_fin (noteSlots s) ((fast_box s w).prod (fast_amt s w))
  let hh := (fast_label s w).prod ((fast_signed 0).prod hn)
  hh.mono (diag_bound s rfl)

theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (10^710)) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  ((fast_payload s w).prod hs).mono (diag_bound s rfl)

theorem fast_data (w : ℕ) : (dataCodec s).Fast w (s.B (10^620)) :=
  (s.fast_headerCodec.option.prod (fast_payload s w)).mono (diag_bound s rfl)
def requests := JointPairs.count (dataCodec s) (testBudget s)
theorem requests_le : requests s ≤ s.B (10^710) := by
  rw [requests, JointPairs.count_eq]
  haveI := diag_hint s ((fast_data s 0).len_le); exact diag_bound s rfl

theorem width_le : JointPairs.width (dataCodec s) (testBudget s) (arityGate s) ≤ s.L := by
  change Nat.clog 2 (requests s) + _ ≤ _
  have h : Nat.clog 2 (requests s) ≤ s.B 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    haveI := diag_hint s (requests_le s); exact diag_bound s rfl
  haveI := diag_hint s h; exact diag_bound s rfl

/-- Log ordinary packets per site. -/
def qh := (peak-gap/10) * s.T
instance : BoundCore.Unfold (qh s) ((peak-gap/10) * s.T) := ⟨rfl⟩
theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm

/-- One exterior (+ many ordinary) slots per site. -/
abbrev Seat := Option (Pos (qh s))
theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by simp [Seat, Pos, pow_qh]
abbrev Plan := Seat s → Packet s
abbrev Plans := s.pid → Plan s
abbrev planCodec : Codec (Plan s) := pi fun _ => packetCodec s
theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    exact diag_bound s rfl)

variable {s}
def request (h : Option s.Header) (u : Packet s) (i : Fin (requests s)) : s.pid :=
  JointPairs.request (width_le s) (h, u.body) u.script i
def Allowed (x : s.Input) (h : Option s.Header) (u : Packet s) : Prop :=
  ∀ i, x (request h u i) = true
def notesAmt (t : Notes s) (b : Box s) : ℤ := ∑ j, postAt (t j).1 (t j).2.val b
def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header := (p, x p, i)
def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none

/-- The ordinary packets. -/
def ordinary (u : Plan s) : Block (qh s) (Packet s) := fun j => u (some j)
def queue (v : Plans s) := flatten s _ (ordinary ∘ v)
def weight (u : Plan s) : ℤ := ∏ a, (u a).body.wt.val
def weights (v : Plans s) : ℤ := ∏ p, weight (v p)
def Permitted (x : s.Input) (i : s.Pin) (v : Plans s) : Prop :=
  ∀ p a, Allowed x (tag (header x i p) a) (v p a)
structure Admissible (x : s.Input) (i : s.Pin) (v : Plans s) : Prop where
  permitted : Permitted x i v
  sorted : Monotone (queue v)
  box (b) : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat

/-- Our universal signed count. -/
def score (x : s.Input) (i : s.Pin) : ℤ := ∑ᶠ v : {v // Admissible x i v}, weights v.val
theorem weight_abs (u : Plan s) : |weight u| ≤ 1 := by
  refine (map_prod absHom (fun a => (u a).body.wt.val) Finset.univ).le.trans ?_
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ => by
    change |(u a).body.wt.val| ≤ 1
    grind

/-! ## Casting admissibility (except sorting) as cargo -/

def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
def oneAmt : Amt s := ⟨1, Nat.one_le_two_pow⟩
def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
abbrev Posts (s : Scale) := Fin (noteSlots s) ⊕ Fin (requests s)

/-- Notes and requests. -/
def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr j => ⟨.inr (request t u j), oneAmt⟩

/-- If our input bit is true, credit it enough to pay for any requests. -/
def give (h : s.Header) : Letter s := ⟨.inr h.1, if h.2.1 then credit else zeroAmt⟩
abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)
def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post (tag h a) (u a) j

def allot (s : Scale) : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, seat_card, Fintype.card_sum]
    simp only [Pos, Fintype.card_fin, pow_ch]
    haveI := diag_hint s (requests_le s); exact diag_bound s rfl))

/-- The letters at one site. -/
def letters (h : s.Header) (u : Plan s) : Cargo.CargoBlock s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (fun _ => false), zeroAmt⟩)
def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) := letters (header x i p) (v p)
def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) : ℤ :=
  ∑ p, ∑ k, charge (cargo x i v p k) d
theorem sum_letters (h : s.Header) (u : Plan s) (d : Addr s) :
    ∑ k, charge (letters h u k) d =
      charge (give h) d + ∑ a, ∑ j, charge (post (tag h a) (u a) j) d := by
  trans ∑ j, charge (raw h u j) d
  · symm
    apply Fintype.sum_of_injective (allot s) (allot s).injective
    · intro k hk
      simp [letters, Function.extend_apply' _ _ k hk, charge, zeroAmt]
    · intro j
      rw [letters, (allot s).injective.extend_apply]
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    rfl

section
variable (x : s.Input) (i : s.Pin) (v : Plans s)
theorem balance_box (b) : balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply, notesAmt, -Fintype.sum_option]
  grind

abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)
def req (r : Reqs s) : s.pid := request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2
def hits (q : s.pid) : Finset (Reqs s) := Finset.univ.filter (fun r => q = req x i v r)
theorem balance_pid (q : s.pid) :
    balance x i v (.inr q) =
      (if x q then -((2 ^ span s : ℕ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [give, header, charge, postAt_apply]
    split_ifs with h <;> simp [h, credit, zeroAmt]
  · rw [show ((hits x i v q).card : ℤ) = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp]
    rw [hits, Finset.sum_filter]
    simp [Fintype.sum_prod_type, post, charge, postAt_apply, oneAmt,
      -Fintype.sum_option, -Finset.sum_boole]
    rfl

theorem permitted_iff : Permitted x i v ↔ ∀ q, balance x i v (.inr q) ≤ 0 := by
  have eq (q : s.pid) : balance x i v (.inr q) ≤ 0 ↔ ∀ r, q = req x i v r → x q = true := by
    rw [balance_pid]
    by_cases hx : x q = true
    · simp only [hx, ite_true, implies_true, iff_true]
      have h : (hits x i v q).card ≤ 2 ^ span s := by
        apply (hits x i v q).card_le_univ.trans
        rw [Fintype.card_prod, Fintype.card_prod, seat_card, Fintype.card_fin]
        haveI := diag_hint s (show Fintype.card s.pid ≤ s.N by simp [Scale.pid, Scale.N])
        haveI := diag_hint s (requests_le s)
        exact diag_bound s (by decide +kernel)
      omega
    · simp [hx, hits, Finset.filter_eq_empty_iff]
  simp [eq, Permitted, Allowed, req, Prod.forall, forall_comm (α := s.pid)]

theorem admissible_iff : Admissible x i v ↔ Monotone (queue v) ∧ Fits (cargo x i v) := by
  change _ ↔ _ ∧ ∀ d, balance x i v d ≤ limit d
  simp only [Sum.forall, balance_box]
  exact ⟨fun h => ⟨h.sorted, h.box, (permitted_iff ..).mp h.permitted⟩,
    fun ⟨hs, hb, hq⟩ => ⟨(permitted_iff ..).mpr hq, hs, hb⟩⟩
end

/-! ## Complexity -/

variable {σ : Type} {w k : ℕ} {S : Signals σ}
variable {h : σ → s.Header} {u : σ → Plan s}
theorem easy_letters (hh : s.headerCodec.Easy w S k h) (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (letterCodec s)).Easy w S (k+1) (fun a => letters (h a) (u a)) := by
  refine easy_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ Set.range (allot s)
  swap
  · simp only [letters, Function.extend_apply' _ _ i hi]
    exact .const _
  obtain ⟨j, rfl⟩ := hi
  simp only [letters, (allot s).injective.extend_apply]
  rcases j with (_ | ⟨a, j⟩)
  · exact easy_letter_iff.mpr
      ⟨(hh.fst.mono (Nat.le_succ _)).inr, Easy.ite (hh.snd.fst ()).test
        (.const (k := 0) credit) (.const (k := 0) zeroAmt)⟩
  refine Easy.mono ?_ (Nat.le_succ k)
  have ht : s.headerCodec.option.Easy w S k (fun p => tag (h p) a) := by
    cases a
    · exact hh.some
    · exact .const _
  rw [easy_letter_iff]
  rcases j with (j|j)
  · have e := (hu.apply a).fst.snd.snd.apply j
    exact ⟨e.fst.inl, e.snd⟩
  · exact ⟨(JointPairs.easy_request (width_le s) (ht.prod (hu.apply a).fst)
      (hu.apply a).snd j).inr, .const _⟩

theorem easy_ordinary (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (packetCodec s)).Easy w S k (fun a => ordinary (u a)) :=
  easy_pi_iff.mpr (fun j => hu.apply (some j))

theorem digits_weight (hu : (planCodec s).Easy w S 0 u) :
    Digits w S (s.B (10^1020)) (fun a => weight (u a)) := by
  have hw (j) := (hu.apply j).fst.snd.fst.signed_val
  exact (Digits.prod_sign Finset.univ (fun j _ => hw j)
    (fun j _ a => ((u a) j).body.wt.property)).mono (by
      rw [Finset.card_univ, seat_card]
      exact diag_bound s rfl)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
