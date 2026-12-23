-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLift
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

/-!
# Second cut of the tensor diagonal: factoring a soup

For phase B in `Final`. Compare *Exponential approximate stabilizer
rank and Pauli tests for product states*, "Diagonal assembly" (map
packing into short programs). Here, the second spatial cut shrinks
a multiset of rows.

* Group configurations by a profile: distinct keys, each with
  **net** charges, serialized sparsely. This profile must have
  small volume by hypothesis and pass the public conditions on the input.
* At a fixed profile, the sum factors. Each factor will be a small
  slab with few terminals, exposing just that key and summary.
* Since the total profile description budget is well below host
  bandwidth, we'll use slab compression, then repackage the result
  as the value of a new smaller soup.

Important: We sum over profiles passing only **simple** public checks.
Thus profiles can represent impossible key groups or even noncanonical
serializations. Their contributions are exactly zero at this stage.
Compression later deals with all profiles (not necessarily preserving
these zeros).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
open Classical
set_option exponentiation.threshold 6000
/-! ## Canonical serialization of sparse vectors -/

namespace Sparse
variable {«C» : Type} {n b}
/-- Summary of a packet list. -/
def summary (f : Fin n → «C» × Signed b)  := S i postAt (f i).1 (f i).2.val

variable [LinearOrder «C»]
def Sorted (f : Fin n → «C» × Signed b)  :=
  (Q i (f i).2.val ≠ 0) ∧ StrictMono (f · |>.1)

namespace Sorted
variable {f : Fin n → «C» × Signed b}
section
variable (hf : Sorted f)
include hf
theorem read i : summary f (f i).1 = (f i).2.val := by
  simp [summary, Finset.sum_apply, postAt_apply, hf.2.injective.eq_iff]

/-- The coordinate sequence maps onto the nonzero support. -/
def index q (hq : summary f = q) : Fin n ≃o {a // q a ≠ 0} := by
  let g i : {a // q a ≠ 0}
  use f i |>.1
  rw [← hq, hf.read]; exact hf.1 i
  have hg : StrictMono g := names _ _ h hf.2 h
  apply hg.orderIsoOfSurjective
  intro a; by_contra hn
  apply a.property
  rw [← congrFun hq a.val]
  simp only [summary, Finset.sum_apply, postAt_apply]
  exact Finset.sum_eq_zero μ i _ ite_eq_right ν e hn mk i Subtype.ext e.symm
end

theorem unique {g } (hf : Sorted f) (hg : Sorted g)
    (he : summary f = summary g) : f = g := by
  funext i
  have e : (f i).1 = (g i).1 := congrArg (· i |>.val) (Subsingleton.elim .. : hf.index _ he
    = hg.index _ rfl)
  refine Prod.ext e <| Subtype.ext J
  rw [← hf.read, ← hg.read, he, e]
end Sorted

theorem exists_sorted [Finite «C»] q : load q = n → (Q a V q a natAbs ≤ eK b) → ∃ f : Fin n →
    «C» × Signed b, Sorted f ∧ summary f = q :=
  by
  intro hn hq
  let := Fintype.ofFinite «C»
  let e  :=
    Fintype.orderIsoFinOfCardEq _ <| Nat.card_eq_fintype_card.symm.trans hn
  let f i := (e i |>.val, T ⟨q <| e i, hq _⟩ F Signed b)
  have hf : Sorted f := ⟨(e · |>.property), names _ _ h e.strictMono h⟩
  use f, hf
  funext a
  by_cases ha : q a ≠ 0
  obtain ⟨i, hi⟩ := e.surjective mk a ha
  have : V e i val = a := congrArg Subtype.val hi
  simpa  [← this] using hf.read i
  simp only [summary, Finset.sum_apply, postAt_apply]
  grind [Finset.sum_eq_zero]
end Sparse

/-! ## Public summary coordinates -/

variable (s : Scale)
/-- Fan-in budget for local recognition before the recut. -/
abbrev width := s.B 1000
/-- Cost budget for local recognition before the recut. -/
abbrev fuel := s.B <| 10^200
structure Starter extends Soup s where
  small : toSoup.SmallA
  data : toSoup.FastData F width s <| fuel s

/-- Group row-count bound. -/
abbrev block := s.B <| 10^950
/-- Upper bound on packets per group. -/
abbrev packetLimit := s.B <| 10^960
/-- Bit length budget for packet amounts. -/
abbrev amountFuel := s.B <| 10^220
/-- Total volume (number of packets) budget. -/
def quota := 3 * M s.N F s.B C peak gap
abbrev Index := Fin <| packetLimit s
abbrev Slots {s } (n : Index s) := Fin <| u n.val

/-- Extra public coordinates: cardinality, exponent, negative exponent. -/
abbrev Extra := Option Bool
def extra (c e ne : ℤ) : Extra → ℤ
  | none => c
  | some true => e
  | some false => ne

/-- Expose a constant and a signed pair in three public coordinates. -/
theorem emits_extra {σ «w» «k» D } {f : σ → ℤ}
    «u»: u.natAbs ≤ eK «k» → Digits «w» D «k» f → (Q a V f a natAbs ≤ eK «k») →
        Codec.bool.option.Emits «w» D
        M B «k» 2 B «k» 3 ν a extra «u» F f a <| -f a :=
  by
  intro hu hf hb
  have h: «k» ≤ B «k» 2*B «k» 3:= Nat.le_add_right .. |>.trans <| Nat.le_mul_of_pos_right _
      <| by omega
  refine .dense J J J
  rintro (_|(_|_))
  exact .const _
  exact hf.neg _ hb
  exact hf.mono h
  rintro a (_|(_|_)) <;> apply le_trans _ <| Nat.pow_le_pow_right (by decide) h
  assumption
  rw [extra, Int.natAbs_neg]; exact hb a
  exact hb a
  exact Nat.le_add_left .. |>.trans <| Nat.le_mul_of_pos_left _ <| by omega

/-- Supply a fixed charge from one pid. -/
def once {«C» : Type} (v : «C» → ℤ) (p : s.pid)  :=
  if p = Function.const _ false then v else 0
theorem sum_once {«C» } v (c : «C») : S p once s v p c = v c := by
  simp [once, ite_apply]
end Recut

namespace Soup
open Recut
variable {s} (A : Soup s)
abbrev Public := A.Coord ⊕ Extra
def publicRow (r : A.Row) : A.Public → ℤ := Sum.elim F A.charge r <| extra 1 F A.exp r <| - A.exp r
def publicThreshold : A.Public → Bool := Sum.elim A.threshold k false
abbrev publicSum := Jobs.total A.publicRow
theorem publicSum_eq m :
    A.publicSum m =
    Sum.elim F A.charges m (extra m.card F A.exponent m <| - A.exponent m) := by
  change V m.map _ sum = _
  funext a
  rcases a with (_ | (_ | (_ | _))) <;>
    simp [Pi.multiset_sum_apply, Function.comp_def, publicRow,
      Soup.charges, extra, Soup.exponent, Multiset.sum_map_neg]
end Soup

namespace Recut
open Classical
set_option exponentiation.threshold 6000
namespace Starter
variable {s} (A : Starter s)
open Soup
def offsets  := extra (- A.cap) 0 <| - s.D
def publicExt : s.pid → Bool → A.Public → ℤ :=
  μ p b Sum.elim G A.extCharge p b <| once s A.offsets p
def hot : A.Public := .inr <| some true

/-- Test a public summary against the exterior data. -/
def Admits (x : s.Input) (q : A.Public → ℤ)  :=
  Q a q a + S p A.publicExt p F x p a ≤ V A.publicThreshold a toNat
theorem admits_iff x q :
    A.Admits x q ↔
      (Q c q F .inl c + S p A.extCharge p F x p c ≤ V A.threshold c toNat) ∧
      q F .inr none ≤ A.cap ∧
      q w .inr some false ≤ s.D ∧
      q A.hot ≤ 0 := by
  simp [Admits, Sum.forall, Option.forall, Bool.forall_bool, publicExt,
    sum_once, offsets, extra, publicThreshold, hot]

theorem valid_iff x m :
    A.Valid x m ↔ A.Admits x F A.publicSum m := by
  rw [admits_iff, publicSum_eq]
  simp only [Sum.elim_inl, Sum.elim_inr, extra, hot, Int.ofNat_le,
    show -A.exponent m ≤ s.D ↔ -s.D ≤ A.exponent m from by omega]
  use ν h ⟨h.charges, h.size, h.lo, h.hi⟩, fun ⟨c, s, l, h⟩ => .«mk» s l h c

theorem load_publicSum m : load F A.publicSum m ≤ load F A.charges m + 3 := by
  rw [publicSum_eq, load_sum_elim]
  exact Nat.add_le_add_left (load_le_card _ |>.trans <| by simp ) _

/-- One small group has a short sequence of packets. -/
theorem public_bounds m : m ≠ 0 → m.card ≤ block s → OVal load F A.publicSum m ∧
    load F A.publicSum m ≤ packetLimit s ∧
    Q a X A.publicSum m a natAbs ≤ 2 ^ amountFuel s := by
  intro hne hm
  refine ⟨load_pos_iff _ |>.mpr mk F .inr none J, A.load_publicSum m |>.trans J, J⟩
  simp [publicSum_eq, extra, hne]
  diag_bound s [A.data.load_charges m, hm]
  rw [publicSum_eq]
  have h : V A.exponent m natAbs ≤ 2 ^ amountFuel s
  diag_bound s [A.data.exponent_bound m, hm]
  rintro (a | (_ | (_ | _))) <;> simp only [Sum.elim_inl, Sum.elim_inr, extra]
  diag_bound s [A.data.charges_bound m a, hm]
  simp; diag_bound s [hm]
  simpa
  assumption

/-! ## Profiles -/

abbrev Packet := A.Public × Signed F amountFuel s
abbrev Job := Capsule A.Key A.Packet <| packetLimit s
abbrev Profile := Finset A.Job
def summary (j : A.Job)  := Sparse.summary j.packets
def net (p : A.Profile)  := ∑ j : p, A.summary j.val
def temperature p := A.net p A.hot
structure Allowed x (p : A.Profile)  where
  distinct : Jobs.Distinct Capsule.key p
  volume : Capsule.volume p ≤ quota s
  admits : A.Admits x <| A.net p

theorem temperature_le {x } {p } (h : A.Allowed x p) : A.temperature p ≤ 0 :=
  (A.admits_iff .. |>.mp h.admits).2.2.2
abbrev publicCodec : Codec A.Public := A.data.coord.sum Codec.bool.option
abbrev packetCodec : Codec A.Packet := A.publicCodec.prod <| Codec.signed _

/-! ## Executions

At each job, a sorted vector of rows with this key, presenting
exactly this job's summary. The job packets themselves must be canonically
sorted (and have nonzero amounts). These checks are private to one job.
-/

abbrev Vec := Fin F block s → Option A.Row
section
variable (j : A.Job)
def Sorted :=
  letI := A.publicCodec.order
  Sparse.Sorted j.packets

def Ordered (v : A.Vec)  :=
  letI := A.data.row.option.order
  Monotone v

def Pure («k» : A.Key) (v : A.Vec)  := Local r F contents v A.key r = «k»
def Pass (v : A.Vec)  :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum F contents v = A.summary j
end

abbrev State j := {v // A.Pass j v}
def emit j (v : A.State j) := contents v.val
theorem sorted_load {j } (h : A.Sorted j) : load F A.summary j = j.length :=
  letI := A.publicCodec.order
  V Nat.card_congr (Sparse.Sorted.index h _ rfl).symm.toEquiv trans <| Nat.card_fin _

theorem load_emit j v : load F A.publicSum G A.emit j v = j.length := by
  rw [emit, v.property.2.2.2]
  exact A.sorted_load v.property.1

theorem sorted_unique {i j } : A.Sorted i → A.Sorted j → i.key = j.key → A.summary i
    = A.summary j → i = j :=
  by
  intro hi hj hk he
  have hn  := Fin.ext <| Nat.succ.inj (by rw [← A.sorted_load hi, he, A.sorted_load hj] : i.length =
    j.length)
  rcases i
  cases hk; cases hn
  let := A.publicCodec.order
  exact congrArg _ <| Sparse.Sorted.unique hi hj he

theorem emit_ne j v : A.emit j v = 0 → False := by
  intro e
  have h := A.load_emit j v
  rw [e, map_zero, load_zero] at h
  exact Nat.succ_ne_zero _ h.symm

theorem faithful : Jobs.Faithful Capsule.key A.key A.emit where
  tagged _ v := v.property.2.2.1
  ne := A.emit_ne
  separates i j v «w» e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero <| A.emit_ne i v
    refine A.sorted_unique v.property.1 w.property.1
      (v.property.2.2.1 _ hr |>.symm.trans <| w.property.2.2.1 _ J) J
    rwa [e] at hr
    rw [← v.property.2.2.2, ← w.property.2.2.2]
    exact congrArg _ e
  inj j v «w» e :=
    letI := A.data.row.option.order
    Subtype.ext <| contents_inj v.property.2.1 w.property.2.1 e

theorem public_aggregate (p : A.Profile) v :
    A.publicSum W Jobs.aggregate A.emit p v = A.net p := by
  rw [Jobs.aggregate, map_sum]
  exact Finset.sum_congr rfl μ j _ (v j).property.2.2.2

/-! ## Factorization of the starting value -/

def factor (j : A.Job)  := ∑ᶠ v , A.weights G A.emit j v
theorem weights_sum («S» : Soup s) {I : Type} [Fintype I] (f : I → Multiset S.Row) :
    S.weights (S i f i) = ∏ i, S.weights F f i := by
  unfold Soup.weights
  rw [show (S i f i).map S.weight = S i V f i map S.weight from
    map_sum F Multiset.mapAddMonoidHom S.weight .., Multiset.prod_sum]

theorem val_eq x :
    A.val x =
      ∑ᶠ p : {p // A.Allowed x p},
        2 ^ A.temperature p.val * T (∏ j : p.val, A.factor j.val : ) ℝ := by
  have auxLemma x (p : A.Profile)
    (hd : Jobs.Distinct Capsule.key p) v :
    A.Valid x W Jobs.aggregate A.emit p v ↔ A.Allowed x p
  let m := Jobs.aggregate A.emit p v
  have hm : A.Valid x m ↔ A.Admits x F A.net p
  rw [valid_iff, A.public_aggregate]
  use ν h receipt hd J hm.mp h, ν h hm.mpr h.admits
  let := Fintype.ofFinite A.Key
  have hsum : ∑ᶠ «k», load F A.publicSum G A.group m «k» ≤ quota s
  suffices ∑ᶠ «k», load _ ≤ 3 * A.sparsity m from
    this.trans <| Nat.mul_le_mul_left _ <| A.small.sparse x m h
  let := Fintype.ofFinite A.Key
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro «k» _
  split
  rename_i e; rw [e, map_zero, load_zero]; exact Nat.zero_le _
  apply A.load_publicSum _ |>.trans
  grind [load]
  rw [finsum_eq_sum_of_fintype] at hsum
  let e : p ↪ A.Key := .«mk» _ hd
  have hle := V Finset.sum_le_sum_of_subset w Finset.subset_univ Finset.univ.map e trans hsum
  rw [Finset.sum_map] at hle
  have hread j : A.group m F e j = A.emit .. := A.faithful.read hd ..
  simpa only [hread, A.load_emit] using hle
  unfold Soup.val
  rw [A.faithful.tally A.term _ F A.Allowed x (μ _ _ True)
    (fun m h «k» hk => by
      let g := Jobs.fiber A.key m «k»
      have hg  := A.small.group x m h «k»
      obtain ⟨h1, h2, h3⟩ := A.public_bounds g hk hg
      let n : Index s
      use load F A.publicSum g - 1
      omega
      let := A.publicCodec.order
      obtain ⟨f, hf, e⟩ := Sparse.exists_sorted _  V Nat.sub_add_cancel h1 symm h3
      let := A.data.row.option.order
      obtain ⟨v, hv, ev⟩ := exists_contents_eq (I := Fin _) g <| by simpa
      use .«mk» «k» n f, rfl, ⟨v, hf, hv, μ r hr (Jobs.mem_fiber A.key |>.mp <| ev ▸ hr).2, ev ▸
        e.symm⟩, ev) (μ _ h h.distinct) <| by simpa using auxLemma x]
  apply finsum_congr
  intro p
  let (j : A.Job) := Fintype.ofFinite <| A.State j
  simp only [factor, finsum_eq_sum_of_fintype, Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  refine (Equiv.subtypeUnivEquiv k trivial).sum_comp
    (fun v : Jobs.Choices .. => 2 ^ A.temperature p.val *
      T (∏ j : p.val, A.weights G A.emit j.val F v j : ) ℝ) |>.symm ▸ J
  apply Finset.sum_congr rfl
  intro v _
  rw [Soup.term, temperature, ← A.public_aggregate .., publicSum_eq,
    Jobs.aggregate, weights_sum]
  rfl
end Starter

/-! ## Encoding budget and profile entropy -/

variable (s : Scale)
/-- Bits per packet slot. -/
abbrev tape := s.B <| 10^230
/-- Compression budget exponent. -/
def recutIndex := peak - gap / 2
/-- Total bits budget. -/
def volume := s.N * s.B recutIndex

variable {s}
section
variable (n : Index s)
/-- Terminals for a job of this length. -/
def terminals := u n.val * tape s
theorem terminals_pos : OVal terminals n := Nat.mul_pos F Nat.succ_pos _ <| s.B_pos _
abbrev Terminals := Fin <| terminals n
def terminal : Slots n × Fin F tape s ≃ Terminals n :=
  by
  apply Fintype.equivOfCardEq
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl
end

namespace Starter
variable (A : Starter s)
theorem sum_terminals {x p } : A.Allowed x p → ∑ j : p, terminals j.val.index ≤ volume s := by
  intro h
  simp only [terminals, ← Finset.sum_mul]
  change Capsule.volume p * tape s ≤ _
  diag_bound s [h.volume]

theorem public_fast : A.publicCodec.Fast F width s <| s.B <| 10^210 :=
  by
  apply A.data.coord_fast.sum Codec.fast_bool.option |>.mono
  diag_bound s
theorem packet_fast : A.packetCodec.Fast F width s <| s.B <| 10^225 :=
  by
  apply V A.public_fast.prod F Codec.fast_signed _ mono
  diag_bound s
theorem pair_fast : A.data.key.prod A.packetCodec |>.Fast F width s <| tape s :=
  by
  apply A.data.key_fast.prod A.packet_fast |>.mono
  diag_bound s

/-- Serialize the key again for each packet, padding with zeros. -/
def word («k» : A.Key) (p : A.Packet)  :=
  let c := A.data.key.prod A.packetCodec
  c.patch F c.intoFin A.pair_fast.len_le («k», p)

theorem word_easy {σ «w» r «S» «k» } {p : σ → A.Packet}
    (hk : A.data.key.Easy «w» «S» r «k») (hp : A.packetCodec.Easy «w» «S» r p) i :
    Bit «w» «S» r ν x A.word F «k» x F p x i := hk.prod hp |>.patch ..

def bits (j : A.Job) (t : Terminals j.index)  :=
  let sb := terminal _ |>.symm t
  A.word j.key F j.packets sb.1 sb.2

theorem bits_terminal j i b :
    A.bits j G terminal j.index (i, b) = A.word j.key F j.packets i b := by simp [bits]
theorem bits_inj n {«k» k' } {f f' : Slots n → A.Packet} : A.bits ⟨«k», n, f⟩ = A.bits ⟨k', n, f'⟩ →
    «k» = k' ∧ f = f' :=
  by
  intro e
  have read i  :=
    Codec.patch_injective _
      <| funext ν b by simpa [bits, word] using congrFun e <| terminal n (i, b)
  use congrArg Prod.fst <| read 0, funext (congrArg Prod.snd <| read ·)

/-- The compression error allows paying for all profiles. -/
theorem profile_card x : Nat.card {p // A.Allowed x p} ≤ 2 ^ volume s := by
  have auxLemma {«C» } {c : Codec «C»} {«w» «k» } (h : c.Fast «w» «k») :
    Nat.card «C» ≤ eK «k»
  have := Nat.card_le_card_of_injective _ c.encNat.injective
  simp at this
  exact this.trans <| Nat.pow_le_pow_right (by decide) h.len_le
  apply (Capsule.profile_bound _ _ (μ _ h h.distinct) μ _ h h.volume).trans
  diag_bound s [auxLemma A.data.key_fast, auxLemma A.packet_fast]
