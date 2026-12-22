-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCargo
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLift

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

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
set_option exponentiation.threshold 6000
open Codec
variable (s : Scale)
/-- Weight in -1, 0, 1. -/
abbrev Weight := Signed 0

/-- Fixed arity of charge contributions per packet. -/
abbrev arity := s.B <| 10^600
abbrev noteSlots := s.B <| 10^605
abbrev Notes := Fin (noteSlots s) → Box s × Amt s
abbrev notesCodec : Codec <| Notes s := pi fun _ => (boxCodec s).prod <| amtCodec s
abbrev Payload := Label s × Weight × Notes s
abbrev Payload.label {s} (p : Payload s) := p.1
abbrev Payload.wt {s} (p : Payload s) := p.2.1
abbrev Payload.notes {s} (p : Payload s) := p.2.2
abbrev payloadCodec : Codec <| Payload s := (labelCodec s).prod <| (signed 0).prod <| notesCodec s

/-- Data to be tested by permissions. -/
abbrev Data := Option s.Header × Payload s
abbrev dataCodec : Codec <| Data s := s.headerCodec.option.prod <| payloadCodec s

/-- Test cost (also length of script). -/
abbrev testBudget := s.B <| 10^700

/-- Width for the permission test. -/
abbrev arityGate := s.B 30000
abbrev Script := JointPairs.Script (testBudget s) <| arityGate s
abbrev scriptCodec : Codec <| Script s := JointPairs.scriptCodec ..

/-- Keep the codec order separate from the product order. -/
def Packet := Payload s × Script s
abbrev Packet.body {s} (u : Packet s) := u.1
abbrev Packet.script {s} (u : Packet s) := u.2
abbrev packetCodec : Codec <| Packet s := (payloadCodec s).prod <| scriptCodec s
instance : Finite <| Packet s := (packetCodec s).finite_dom
instance : LinearOrder <| Packet s := (packetCodec s).order
theorem fast_payload w : (payloadCodec s).Fast w <| s.B <| 10^615 :=
  let hn := fast_pi_fin _ <| (fast_box ..).prod <| fast_amt ..
  let hh := (fast_label ..).prod <| (fast_signed 0).prod hn
  hh.mono <| by diag_bound s

theorem fast_packet w : (packetCodec s).Fast w <| s.B <| 10^710 :=
  let hs := fast_pi_fin _ <| fast_word_fin ..
  ((fast_payload ..).prod hs).mono <| by diag_bound s

theorem fast_data w : (dataCodec s).Fast w <| s.B <| 10^620 :=
  by
  apply (s.fast_headerCodec.option.prod <| fast_payload ..).mono
  diag_bound s
def requests := JointPairs.count (dataCodec s) <| testBudget s
theorem requests_le : requests s ≤ s.B (10^710) := by
  rw [requests, JointPairs.count_eq]
  diag_bound s [(fast_data s 0).len_le]

theorem width_le : JointPairs.width (dataCodec s) (testBudget s) (arityGate s) ≤ s.L := by
  change Nat.clog 2 (requests s) + _ ≤ _
  diag_bound s [(by
    rw [Nat.clog_le_iff_le_pow <| by decide]
    diag_bound s [requests_le s] : Nat.clog 2 (requests s) ≤ s.B 1)]

/-- Log ordinary packets per site. -/
def qh := (peak-gap/10) * s.T
theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm

/-- One exterior (+ many ordinary) slots per site. -/
abbrev Seat := Option <| Pos <| qh s
theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by simp [Seat, Pos, pow_qh]
abbrev Plan := Seat s → Packet s
abbrev Plans := s.pid → Plan s
abbrev planCodec : Codec <| Plan s := pi fun _ => packetCodec s
theorem fast_plan w : (planCodec s).Fast w <| s.B <| peak-gap/15 :=
  by
  apply (Fast.pi fun _ => fast_packet ..).mono
  rw [Nat.card_eq_fintype_card, seat_card]
  diag_bound s

variable {s}
def request (h : Option s.Header) (u : Packet s) (i : Fin <| requests s) : s.pid :=
  JointPairs.request (width_le s) (h, u.body) u.script i
def Allowed (x : s.Input) (h : Option s.Header) (u : Packet s)  :=
  ∀ i, x (request h u i) = true
def notesAmt (t : Notes s) (b : Box s)  := ∑ j, postAt (t j).1 (t j).2.val b
def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header := (p, x p, i)
def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none

/-- The ordinary packets. -/
def ordinary (u : Plan s) : Block (qh s) <| Packet s := fun j => u <| some j
def queue (v : Plans s) := flatten s _ <| ordinary ∘ v
def weight (u : Plan s)  := ∏ a, (u a).body.wt.val
def weights (v : Plans s)  := ∏ p, weight (v p)
def Permitted (x : s.Input) (i : s.Pin) (v : Plans s)  :=
  ∀ p a, Allowed x (tag (header x i p) a) <| v p a
structure Admissible x i (v : Plans s)  where
  permitted : Permitted x i v
  sorted : Monotone <| queue v
  box b : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat

/-- Our universal signed count. -/
def score (x : s.Input) (i : s.Pin)  := ∑ᶠ v : {v // Admissible x i v}, weights v.val
theorem weight_abs (u : Plan s) : |weight u| ≤ 1 := by
  apply (map_prod absHom (fun a => (u a).body.wt.val) Finset.univ).le.trans
  apply Finset.prod_le_one₀ fun _ _ => abs_nonneg _
  intro a _
  change |(u a).body.wt.val| ≤ 1
  grind

/-! ## Casting admissibility (except sorting) as cargo -/

def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
def oneAmt : Amt s := .mk 1 Nat.one_le_two_pow
def credit : Amt s := by
  use -(2 ^ span s : )
  simp
abbrev Posts s := Fin (noteSlots s) ⊕ Fin (requests s)

/-- Notes and requests. -/
def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr j => ⟨.inr <| request t u j, oneAmt⟩

/-- If our input bit is true, credit it enough to pay for any requests. -/
def give (h : s.Header) : Letter s := ⟨.inr h.1, if h.2.1 then credit else zeroAmt⟩
abbrev AllPosts s := Option <| Seat s × Posts s
def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post (tag h a) (u a) j

def allot s : AllPosts s ↪ Pos (ch s) :=
  Classical.choice <| Function.Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_option, Fintype.card_prod, seat_card, Fintype.card_sum]
    simp
    diag_bound s [requests_le s]

/-- The letters at one site. -/
def letters (h : s.Header) (u : Plan s) : Cargo.CargoBlock s :=
  Function.extend (allot s) (raw h u) fun _ => ⟨.inr fun _ => false, zeroAmt⟩
def cargo x i (v : Plans s) p := letters (header x i p) <| v p
def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s)  :=
  ∑ p, ∑ k, charge (cargo x i v p k) d
theorem sum_letters h u (d : Addr s) :
    ∑ k, charge (letters h u k) d =
      charge (give h) d + ∑ a, ∑ j, charge (post (tag h a) (u a) j) d := by
  trans 
  symm
  apply Fintype.sum_of_injective _ (allot s).injective
  intro k hk
  simp [letters, Function.extend_apply' _ _ k hk, charge, zeroAmt]
  intro 
  rw [letters, (allot s).injective.extend_apply]
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  rfl

section
variable (x : s.Input) (i : s.Pin) (v : Plans s)
theorem balance_box b : balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply, notesAmt, -Fintype.sum_option]
  grind

abbrev Reqs s := s.pid × Seat s × Fin (requests s)
def req (r : Reqs s)  := request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2
def hits (q : s.pid)  := Finset.univ.filter fun r => q = req x i v r
theorem balance_pid q :
    balance x i v (.inr q) =
      (if x q then -((2 ^ span s : ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  congr 
  simp [give, header, charge, postAt_apply]
  split_ifs with h <;> simp [h, credit, zeroAmt]
  rw [show (hits ..).card = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp, hits, Finset.sum_filter]
  simp [Fintype.sum_prod_type, post, charge, postAt_apply, oneAmt,
    -Fintype.sum_option, -Finset.sum_boole]
  rfl

theorem permitted_iff : Permitted x i v ↔ ∀ q, balance x i v (.inr q) ≤ 0 := by
  have eq q : balance x i v (.inr q) ≤ 0 ↔ ∀ r, q = req x i v r → x q = true
  rw [balance_pid]
  by_cases hx : x q = true
  simp only [hx, ite_true, implies_true, iff_true]
  have h : (hits x i v q).card ≤ 2 ^ span s
  apply (hits ..).card_le_univ.trans
  rw [Fintype.card_prod, Fintype.card_prod, seat_card, Fintype.card_fin]
  diag_bound s [requests_le s, show Fintype.card s.pid ≤ s.N by simp [Scale.pid, Scale.N]]
  omega
  simp [hx, hits, Finset.filter_eq_empty_iff]
  simp [eq, Permitted, Allowed, req, Prod.forall, forall_comm (α := s.pid)]

theorem admissible_iff : Admissible x i v ↔ Monotone (queue v) ∧ Fits (cargo x i v) := by
  change _ ↔ _ ∧ ∀ d, balance .. ≤ limit d
  simp only [Sum.forall, balance_box]
  use fun h => ⟨h.sorted, h.box, (permitted_iff ..).mp h.permitted⟩, fun ⟨hs, hb, hq⟩ => .mk
    ((permitted_iff ..).mpr hq) hs hb
end

/-! ## Complexity -/

variable {σ : Type} {w k : ℕ} {S : Signals σ}
variable {h : σ → s.Header} {u : σ → Plan s}
theorem easy_letters (hh : s.headerCodec.Easy w S k h) (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ <| letterCodec s).Easy w S (k+1) fun a => letters (h a) <| u a := by
  apply easy_pi_iff.mpr
  intro i
  by_cases hi : i ∈ Set.range (allot s)
  swap
  simp only [letters, Function.extend_apply' _ _ i hi]
  exact .const _
  obtain ⟨j, rfl⟩ := hi
  simp only [letters, (allot s).injective.extend_apply]
  rcases j with (_ | ⟨a, j⟩)
  exact easy_letter_iff.mpr
    ⟨(hh.fst.mono <| Nat.le_succ _).inr, Easy.ite (hh.snd.fst ()).test
      (.const (k := 0) credit) <| .const (k := 0) zeroAmt⟩
  apply Easy.mono _ <| Nat.le_succ k
  rw [easy_letter_iff]
  rcases j with (j|j)
  have e := (hu.apply a).fst.snd.snd.apply j
  use e.fst.inl, e.snd
  use (JointPairs.easy_request _ ((by
  cases a
  exact hh.some
  exact .const _ : s.headerCodec.option.Easy ..).prod (hu.apply a).fst)
    (hu.apply a).snd j).inr, .const _

theorem easy_ordinary (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ <| packetCodec s).Easy w S k fun a => ordinary <| u a :=
  easy_pi_iff.mpr fun j => hu.apply _

theorem digits_weight (hu : (planCodec s).Easy w S 0 u) :
    Digits w S (s.B <| 10^1020) fun a => weight <| u a := by
  have hw j := (hu.apply j).fst.snd.fst.signed_val
  apply (Digits.prod_sign Finset.univ (fun j _ => hw j)
    fun j _ a => (u ..).body.wt.property).mono
  simp
  diag_bound s
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
