-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBProfile
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLGrid
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SocketCharge
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
open Classical
set_option exponentiation.threshold 6000
variable {s : Scale}
namespace Starter
variable (A : Starter s)
/-! ## Slab inputs  -/

abbrev Field (n : Index s) := A.Key × (Slots n → A.Packet)
abbrev Guess n := A.Field n × A.Vec

variable (n : Index s)
abbrev codec : Codec <| A.Guess n :=
  (A.data.key.prod <| .pi fun _ => A.packetCodec).prod <| .pi fun _ => A.data.row.option
def job (g : A.Guess n) : A.Job := ⟨g.1.1, n, g.1.2⟩
def lab (g : A.Guess n) : Terminals n → Bool := A.bits <| A.job n g
def wt (g : A.Guess n)  :=
  if A.Pass (A.job n g) g.2 then A.weights <| contents g.2 else 0
theorem slots_card : Nat.card (Slots n) ≤ packetLimit s := by
  rw [Nat.card_fin]; exact n.isLt

theorem codec_fast : (A.codec n).Fast (width s) <| s.B <| 10^1100 := by
  apply ((A.data.key_fast.prod <| .pi fun _ => A.packet_fast).prod
    <| .pi fun _ => A.data.row_fast.option).mono
  rw [Nat.card_fin <| block s]
  diag_bound s [slots_card n]

theorem guess_key : A.data.key.Easy (width s) (A.codec n).src 0 fun g => g.1.1 :=
  (Codec.Easy.id _).fst.fst
theorem guess_packet i :
    A.packetCodec.Easy (width s) (A.codec n).src 0 fun g => g.1.2 i :=
  (Codec.Easy.id <| A.codec n).fst.snd.apply i

theorem guess_row i :
    A.data.row.option.Easy (width s) (A.codec n).src 0 fun g => g.2 i :=
  (Codec.Easy.id <| A.codec n).snd.apply i

theorem lab_easy : (Codec.word _).Easy (width s) (A.codec n).src 0 <| A.lab n :=
  fun t => A.word_easy (A.guess_key n) (A.guess_packet n ((terminal n).symm t).1)
    ((terminal n).symm t).2

/-! ## Canonical formatting  -/

theorem test_sorted :
    Test (width s) (A.codec n).src (s.B <| 10^980)
      fun g => A.Sorted <| A.job n g := by
  let z : Signed <| amountFuel s := ⟨0, Nat.zero_le _⟩
  refine (((Test.all fun i => ((A.guess_packet n i).snd.eq_const z).not).and <| Test.all fun i =>
    Test.all fun j =>
    (Test.const (k := 0) <| i < j).imp
      <| (A.guess_packet n i).fst.order_lt (A.guess_packet n j).fst).mono ?_).congr fun g => ?_
  rw [Codec.len_signed]
  diag_bound s [slots_card n, A.public_fast.len_le]
  simp only [z, Subtype.ext_iff]; rfl

theorem test_ordered :
    Test (width s) (A.codec n).src (s.B <| 10^980) fun g => A.Ordered g.2 := by
  apply (Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) _).imp
      <| (A.guess_row n i).order_le <| A.guess_row n j).mono
  simp
  diag_bound s [A.data.row_fast.len_le]

theorem test_pure :
    Test (width s) (A.codec n).src (s.B <| 10^980) fun g => A.Pure g.1.1 g.2 := by
  refine ((Test.all fun i =>
    (A.guess_row n i).isSome.test.imp
      <| (A.data.key_easy.optionMap.comp <| A.guess_row n i).eq
        (A.guess_key n).some).mono ?_).congr fun g => ?_
  simp
  diag_bound s [A.data.row_fast.len_le, A.data.key_fast.len_le]
  constructor
  intro h r hr
  obtain ⟨i, hi⟩ := (mem_contents ..).mp hr
  simpa [hi] using h i
  intro h i
  cases hi : g.2 i with
  | none 
  | some r => simpa using h r <| (mem_contents ..).mpr ⟨i, hi⟩

/-! ## Summary check

A zero test on one big collection of sparse emissions:
those from all rows minus those from all packets.
-/

theorem emissions_guessed :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B <| 10^980)
      fun g => A.publicSum <| contents g.2 := by
  simp_rw [total_contents]
  apply (Codec.Emits.sum fun i => ((A.data.charge_emits.sumElim <| emits_extra 1 Nat.one_le_two_pow
    A.data.exp_easy A.data.exp_small).mono <| by diag_bound s : A.publicCodec.Emits _ A.data.row.src
      (s.B <| 10^260) A.publicRow).optionElim.comp <| A.guess_row n i).mono
  simp
  diag_bound s

theorem posting {σ } {w } {S } {p : σ → A.Packet}
    (hp : A.packetCodec.Easy w S (amountFuel s) p) :
    A.publicCodec.Emits w S (amountFuel s)
      fun x => postAt (p x).1 (p x).2.val :=
  .single hp.fst hp.snd.signed_val (fun _ => (p _).2.property) <| s.B_pos _

theorem emissions_summary :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B <| 10^980)
      fun g => A.summary <| A.job n g := by
  apply (Codec.Emits.sum fun i => A.posting <| (A.guess_packet n i).mono <| Nat.zero_le _).mono
  rw [← Nat.card_eq_fintype_card]
  diag_bound s [slots_card n]

theorem test_pass :
    Test (width s) (A.codec n).src (s.B <| 10^1000)
      fun g => A.Pass (A.job n g) g.2 := by
  apply ((A.test_sorted n).and <| (A.test_ordered n).and <| (A.test_pure n).and
    <| (((A.emissions_guessed n).add (A.emissions_summary n).neg).mono
    (k' := s.B <| 10^990) <| by diag_bound s).test_zero.congr fun _ => sub_eq_zero).mono
  diag_bound s [A.public_fast.len_le]

/-! ## Grid compilation  -/

theorem wt_easy :
    Digits (width s) (A.codec n).src (s.B <| 10^1100) <| A.wt n := by
  unfold wt
  simp only [Soup.weights, prod_contents]
  refine (Digits.ite (A.test_pass n)
    (Digits.prod_sign _ (fun i _ => (A.data.weight_easy.optionElim 1).comp <| A.guess_row n i) ?_)
    <| Digits.const (k := 0) 0).mono ?_
  intro i _ g
  cases g.2 i with
  | none 
  | some r => simpa [← Int.ofNat_le] using A.weight_bound r
  simp
  diag_bound s

theorem wt_bound g : |A.wt n g| ≤ 1 := by
  have small m : |A.weights m| ≤ 1
  induction m using Multiset.induction_on with
  | empty => simp [Soup.weights]
  | cons r m ih =>
    rw [Soup.weights, Multiset.map_cons, Multiset.prod_cons, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) <| A.weight_bound r).trans ih
  grind [wt, small]

theorem sum_mask {I M : Type} [Fintype I] [AddCommMonoid M]
    p [DecidablePred p] (f : I → M) :
    ∑ i, (if p i then f i else 0) = ∑ᶠ i : {i // p i}, f i.val := by
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  apply Finset.sum_subtype
  simp

theorem slabs :
    ∃ S : (n : Index s) → Slab _,
      (∀ n, (S n).Small (s.B <| 10^1400) <| s.B 10000) ∧
      ∀ j , (S j.index).value (A.bits j) = A.factor j := by
  choose S small value using fun n => (A.codec_fast n).slab
    ((A.lab_easy n).mono <| Nat.zero_le _) (A.wt_easy n) <| A.wt_bound n
  use S, fun n => (small n).mono ?_ <| by diag_bound s, fun j => (value ..).trans ?_
  diag_bound s [n.isLt]
  let := Fintype.ofFinite <| A.Field j.index
  let := Fintype.ofFinite A.Vec
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem (j.key, j.packets) <| Finset.mem_univ _]
  simp only [lab, job, wt, ite_true]
  exact sum_mask ..
  rintro ⟨k, f⟩ _ h
  refine Finset.sum_eq_zero fun v _ => ite_eq_right fun e => ?_
  obtain ⟨h₁, h₂⟩ := A.bits_inj _     e
  exact h <| Prod.ext h₁ h₂
end Starter

/-! ## The compressed stage  -/

structure Stage (A : Starter s) where
  S : (n : Index s) → Slab _
  spec j : (S j.index).value (A.bits j) = A.factor j
  C : Grammar.Compression s recutIndex 10000 S

namespace Stage
theorem obtain_stage (h : HasCompression) :
    ∃ T, ∀ s, T ≤ s.T → ∀ A : Starter s, Nonempty <| Stage A := by
  obtain ⟨T, hT⟩ := h _ recutIndex 10000 <| by decide
  use T
  intro s hs A
  obtain ⟨S, small, spec⟩ := A.slabs
  obtain ⟨C⟩ := hT s hs S terminals_pos small
  exact .intro ⟨S, spec, C⟩

variable {A : Starter s} (E : Stage A)
abbrev kit n := E.C.kit n
abbrev gate := E.C.costGate
def bundle (p : A.Profile)  :=
  bundleValue (fun j : p => E.kit j.val.index) E.gate
    (fun j => A.bits j.val) <| A.temperature p

def value (x : s.Input)  := ∑ᶠ p : {p // A.Allowed x p}, E.bundle p.val

/-- The compressed kits approximate at each profile, including the
global temperature factor. -/
theorem value_near x : Near (1/4) (A.val x) <| E.value x := by
  let := Fintype.ofFinite A.Job
  rw [show 1/4 = err 2 by norm_num [err], A.val_eq, value,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Near.sum_budget (n := volume s * s.B 1) ?_
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact A.profile_card x)
    <| by diag_bound s
  intro p _
  simp_rw [← E.spec]
  exact E.C.near _ (A.sum_terminals p.property) _ _ <| A.temperature_le p.property

/-! ## Exposing the grammar executions inward of bundle value  -/

abbrev State j := (E.kit j.index).Cfg <| A.bits j
def cost (p : A.Profile) (v : Jobs.Choices E.State p) :=
  ∑ j : p, (E.kit j.val.index).cost (v j).rows
def Accept (p : A.Profile) v :=
  E.gate.Accept (A.temperature p) <| E.cost p v
def exponent (p : A.Profile) v :=
  E.gate.exponent (A.temperature p) <| E.cost p v
def term (p : A.Profile) (v : Jobs.Choices E.State p)  :=
  2 ^ E.exponent p v *
    ((∏ j : p, (E.kit j.val.index).weight (v j).rows : ) : ℝ)

theorem bounds {x } {p } (h : A.Allowed x p)
    {v } (hv : E.Accept p v) :
    ∑ j : p, (v j).rows.card ≤ volume s * s.B 1 ∧
    -s.D ≤ E.exponent p v ∧ E.exponent p v ≤ 0 :=
  E.C.bounds _ (A.sum_terminals h) _ _ (A.temperature_le h) v hv

theorem bundle_eq p : E.bundle p = ∑ᶠ v : {v // E.Accept p v}, E.term p v.val := by
  let : DecidableEq p := fun _ _ => propDecidable _
  simp only [bundle, bundleValue]
  rw [Starter.sum_mask]
  rfl
end Stage

/-!
## Encoding a compressed job execution by a multiset of rows

At a worker (given by the key and capsule length), we have a kit.
Rows are kit records, with one extra packet field. On a successful
kit execution, packets decorate designated terminal records, one
per slot (all other packet fields are blank). Each of these terminals
also acts as an **anchor**, enforcing consistency of *all* exposed
bits in its slot with the encoding of its key and packet.

Here we give additive charges for verifying an individual worker,
and prove faithful encoding and decoding (`Stage.emit`,
`Stage.faithful`, `Stage.decode`).

We keep the row structure flat so that the eventual variable-length
libraries, with a huge number of workers, will still have fast
*per-row* descriptions.
-/

/-- Anchor position in every slot. -/
def first s : Fin <| tape s := ⟨0, s.B_pos _⟩

namespace Starter
variable (A : Starter s)
abbrev Worker := A.Key × Index s
def worker (j : A.Job) : A.Worker := (j.key, j.index)
def blank : A.Packet := (A.hot, ⟨0, Nat.zero_le _⟩)
end Starter

namespace Stage
variable {A : Starter s} (E : Stage A)
abbrev Tile := Σ n, (E.kit n).R
abbrev ColorSpace := Σ n, (E.kit n).K
def tileBit (t : E.Tile) := (E.kit t.1).bit t.2
def label (t : E.Tile) := ((E.kit t.1).terminal t.2).map (terminal _).symm
def slot (t : E.Tile)  := (E.label t).elim 0 Prod.fst
def position t := (E.label t).map Prod.snd
theorem slot_position t i b :
    E.slot t = i ∧ E.position t = some b ↔
      (E.kit t.1).terminal t.2 = some (terminal _ (i, b)) := by
  obtain ht | ⟨a, ht⟩ := Option.eq_none_or_eq_some <| (E.kit t.1).terminal t.2
  simp [slot, position, label, ht]
  obtain ⟨⟨⟩, rfl⟩ := (terminal _).surjective a
  simp [slot, position, label, ht]

def Anchor t := E.position t = some (first s)

/-- Flattened row codec domain, before checking decoration off anchor. -/
abbrev Raw := (A.Key × E.Tile) × A.Packet
def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank
abbrev Row := {r // E.Allowed r}
def key (r : E.Row) := r.val.1.1
def tile (r : E.Row) := r.val.1.2
def packet (r : E.Row) := r.val.2
def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)
def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t  := .mk j.index r
  ⟨((j.key, t), if E.Anchor t then j.packets <| E.slot t else A.blank), fun h => ite_eq_right h⟩

def emit j (v : E.State j)  := v.rows.map <| E.decorate j
theorem emit_tagged j v : ∀ r ∈ E.emit j v, E.tag r = A.worker j := by
  intro r hr
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr
  rfl

theorem emit_ne j v : E.emit j v ≠ 0 := by
  intro e
  have := v.valid.roots
  simp [emit] at e
  simp [Knit.roots, e] at this

theorem tile_inj n : Function.Injective fun r => (.mk n r:E.Tile) := by
  intro x y h; cases h; rfl

theorem faithful : Jobs.Faithful A.worker E.tag E.emit where
  tagged := E.emit_tagged
  ne := E.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero <| E.emit_ne i v
    have he := (E.emit_tagged i v r hr).symm.trans <| E.emit_tagged j w r <| e ▸ hr
    rcases i with ⟨k, n, f⟩
    rcases j with ⟨k', m, g⟩
    cases he
    have hm := congrArg (Multiset.map E.tile) e
    rw [emit, emit, Multiset.map_map, Multiset.map_map] at hm
    exact congrArg _ (A.bits_inj n ((Knit.existsUnique_valid v.valid.bal v.valid.roots.le <| by
      simpa [emit] using E.emit_ne _ v).unique v.valid <| Multiset.map_injective (E.tile_inj n) hm ▸
        w.valid : )).2
  inj j v w e := Knit.Cfg.ext <| Multiset.map_injective (f := E.decorate j)
      (fun _ _ he => E.tile_inj j.index <| congrArg E.tile he) e

/-! ## Reading fields off terminal records  -/

variable {n : Index s}
theorem each {x : Terminals n → Bool} {V : Type} [Finite V] f
    (h : (E.kit n).Valid x <| Multiset.tab f) (i : Slots n) b :
    ∃! a : V, E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b := by
  obtain ⟨G, hm⟩ := h.exists_match rfl
  simp_rw [E.slot_position]
  exact (h.sound rfl hm).2.each _

/-- Sum restricted to one position, e.g. to anchors. -/
theorem position_sum {x : Terminals n → Bool} {m }
    (h : (E.kit n).Valid x m) {M : Type} [AddCommMonoid M]
    b (q : Slots n → Bool → M) :
    (m.map fun r =>
      if E.position ⟨n, r⟩ = some b then
        q (E.slot ⟨n, r⟩) <| (E.kit n).bit r else 0).sum =
      ∑ i, q i (x <| terminal n (i, b)) := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  rw [Multiset.map_tab, Multiset.sum_tab, ← Finset.sum_filter]
  apply Finset.sum_bij _ fun _ _ => Finset.mem_univ _
  intro a ha c hc e
  exact (E.each f h ..).unique ⟨e,(Finset.mem_filter.mp ha).2⟩ ⟨rfl,(Finset.mem_filter.mp hc).2⟩
  intro i _
  obtain ⟨a,⟨ea,eb⟩,-⟩ := E.each f h ..
  use a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,eb⟩
  intro a ha
  rw [Knit.exposes_tab.mp h.exposes a _
    <| (E.slot_position ..).mp ⟨rfl,(Finset.mem_filter.mp ha).2⟩]

/-- Read sums of anchor quantities, e.g., number of slots, hot exponent,
or net charge at any coordinate. -/
theorem anchor_sum j v {M : Type} [AddCommMonoid M] (g : A.Packet → M) :
    Jobs.total (fun r => if E.Anchor <| E.tile r then g <| E.packet r else 0) (E.emit j v) =
      ∑ i, g (j.packets i) := by
  apply Eq.trans _ <| E.position_sum v.valid (first s) fun i _ => g _
  change ((v.rows.map _).map _).sum = _
  simp
  congr 
  funext 
  simp  [Function.comp_apply, packet, tile, decorate, Anchor]
  split <;> simp_all

/-! ## Token check

A token coordinate asks for a slot, position and bit value.
Charge +1 at the terminal for that position if exposing that bit;
subtract 1 at the slot's anchor if that is the expected bit.
After knitting, this enforces equality of all exposed and expected bits.
-/

abbrev Query s := Fin (tape s) × Bool
abbrev Token s := Index s × Query s
def addressEmb (n : Index s) : Slots n ↪ Index s := Fin.castLEEmb n.isLt
def address t := addressEmb _ <| E.slot t
def vote (z a : Bool) : ℤ := if z = a then 1 else 0
def ballot (r : E.Row) (q : Query s)  :=
  (if E.position (E.tile r) = some q.1 then vote q.2 <| E.tileBit <| E.tile r else 0) -
  if E.Anchor <| E.tile r then vote q.2 <| A.word (E.key r) (E.packet r) q.1 else 0

def token (r : E.Row) (q : Token s)  :=
  if q.1 = E.address (E.tile r) then E.ballot r q.2 else 0
theorem token_jobs (j : A.Job)
    {x : Terminals j.index → Bool} {m } (h : (E.kit j.index).Valid x m)
    k b z :
    Jobs.total (fun r => E.token r (k, b, z)) (m.map <| E.decorate j) =
    ∑ i , if k = addressEmb _ i then
      vote z (x <| terminal _ (i, b)) -
      vote z (A.bits j <| terminal _ (i, b)) else 0 := by
  apply Eq.trans _ <| (congrArg₂ (· - ·) (E.position_sum h b fun i z' => if k = addressEmb _ i then
    vote z z' else 0) <| E.position_sum h (first s) fun i _ =>
    if k = addressEmb _ i then vote z <| A.bits j <| terminal _ (i, b) else 0).trans ..
  simp  [Jobs.total_apply, Multiset.map_map,
    ← Multiset.sum_map_sub]
  simp only [Function.comp_apply, token, ballot, decorate, packet, tile, key,
    tileBit, Anchor, A.bits_terminal]
  simp only [address]
  grind
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro 
  split <;> simp

def TokensPass m := ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0
theorem tokens_iff (j : A.Job) {x : Terminals j.index → Bool} {m }
    (h : (E.kit j.index).Valid x m) : E.TokensPass (m.map <| E.decorate j) ↔ x = A.bits j := by
  constructor
  intro hpass
  funext t
  obtain ⟨⟨i, b⟩, rfl⟩ := (terminal _).surjective t
  have := hpass (addressEmb _ i, b, x <| terminal _ (i, b))
  rw [E.token_jobs j h] at this
  by_contra hn
  simp [vote, hn] at this
  intro e
  rintro ⟨⟩
  simp [E.token_jobs j h, e]

/-! ## Checking the knitting, on padded colors  -/

def tint n (o : Socket (E.kit n).K) : Socket E.ColorSpace := (⟨n, o.1⟩, ⟨n, o.2⟩)

/-- Only colors on actual tiles need a code. -/
def paint (d : E.Tile × Port × Bool)  :=
  let c := E.tint _ <| (E.kit d.1.1).sock d.1.2 d.2.1
  if d.2.2 then c.1 else c.2

abbrev Color := Set.range E.paint
def socket (t : E.Tile) (p : Port) : Socket E.Color :=
  (Set.rangeFactorization E.paint (t,p,true), Set.rangeFactorization E.paint (t,p,false))
def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0
theorem root_nonneg t : 0 ≤ E.root t := by
  unfold root; split <;> decide

abbrev roots := Jobs.total fun r => E.root <| E.tile r
abbrev Balanced := Bal <| E.socket ∘ E.tile

variable {V : Type} [Fintype V]
theorem bal_iff g (f : V → (E.kit n).R) (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.Balanced (Multiset.tab g) ↔ Bal (E.kit n).sock (Multiset.tab f) := by
  rw [Balanced, Bal, Bal, sockets_tab, sockets_tab,
      ← inBal_map  (E.tint n) (fun _ => rfl) ..,
      ← inBal_map (Prod.map _ Subtype.val)
        (fun _ => rfl) <| Subtype.val_injective.prodMap Subtype.val_injective,
      Multiset.map_tab, Multiset.map_tab]
  simp  [onPorts, Function.comp_apply, he]
  rfl
  rintro ⟨⟩ ⟨⟩ e; cases e; rfl

theorem roots_eq g (f : V → (E.kit n).R) (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.roots (Multiset.tab g) = (E.kit n).roots (Multiset.tab f) := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ((Multiset.tab g).map _).sum = _
  rw [Multiset.map_tab, Multiset.sum_tab]
  simp  [he]
  simp_all [root]

theorem structural j v :
    E.Balanced (E.emit j v) ∧ E.roots (E.emit j v) = 1 := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp  [emit, Multiset.map_tab]
  rw [E.bal_iff _ f fun _ => rfl, E.roots_eq _ f fun _ => rfl, h.roots]
  use h.bal
  rfl

/-! ## Combining local checks  -/

abbrev Local := Socket E.Color ⊕ Token s
def check (r : E.Row) : E.Local → ℤ := Sum.elim (socketCharge (E.socket ∘ E.tile) r) <| E.token r
def Good m := ∀ c , Jobs.total (fun r => E.check r c) m ≤ 0
theorem good_iff m : E.Good m ↔ E.Balanced m ∧ E.TokensPass m := by
  rw [Balanced, ← socketCharge_le_iff]
  simp [Good, Sum.forall, check, TokensPass, Jobs.total_apply, Pi.multiset_sum_apply,
    Function.comp_def]

theorem good_emit j v : E.Good <| E.emit j v :=
  (E.good_iff _).mpr ⟨(E.structural ..).1, (E.tokens_iff j v.valid).mpr rfl⟩

/-- Decoding from the decorated rows.

1. Read the worker's records and use root count and socket balance to get a kit execution.
2. Each terminal is present once, so read a unique packet per slot.
3. The exposed bits agree with the packet encoding by the token inequalities.
-/
theorem decode w m (hne : m ≠ 0)
    (hp : ∀ r ∈ m, E.tag r = w) (hr : E.roots m ≤ 1) (hg : E.Good m) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = m := by
  rcases w with ⟨k, n⟩
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  obtain ⟨hb, ht⟩ := (E.good_iff _).mp hg
  have htag a := hp _ <| Multiset.mem_tab.mpr ⟨a, rfl⟩
  choose f hf using show ∀ a, ∃ r, E.tile (g a) = .mk n r from by
    intro a
    have he : (E.tile _).1 = n := congrArg Prod.snd <| htag a
    subst n; exact .intro _ rfl
  rw [E.roots_eq g f hf] at hr
  obtain ⟨x, hx⟩ := (Knit.existsUnique_valid ((E.bal_iff g f hf).mp hb)
    (by omega) <| by simpa [← Multiset.card_eq_zero] using hne).exists
  choose pick _ hpick using fun i => E.each f hx i _
  let j : A.Job := .mk k n fun i => E.packet <| g <| pick i
  have decorated : (Multiset.tab f).map (E.decorate j) = Multiset.tab g
  simp
  refine congrArg Multiset.tab <| funext fun a => Subtype.ext
    <| Prod.ext (Prod.ext (congrArg Prod.fst <| htag a).symm (hf a).symm) ?_
  change (if E.Anchor _ then E.packet _ else A.blank) = E.packet _
  split
  rename_i ha; rw [← hpick _ a ⟨rfl, ha⟩]
  refine ((g a).property ?_).symm
  change ¬ E.Anchor (E.tile _)
  rwa [hf]
  have bits := (E.tokens_iff j hx).mp <| by rwa [decorated]
  subst x
  use j, rfl, .mk _ hx, decorated
end Stage
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
