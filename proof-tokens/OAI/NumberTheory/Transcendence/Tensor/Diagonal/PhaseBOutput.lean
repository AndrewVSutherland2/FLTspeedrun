-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBRows
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final

/-!
# Second cut of the tensor diagonal: assembling the smaller soup

The public coordinates, gate dimensions and volume check are
global. The root count check is local to a key. All remaining checks
are local to a worker, i.e. key and packet count.

This file constructs the output soup `Stage.output`, and proves
its value is exactly the sum of compressed bundle values. The
re-indexing lemma is `Jobs.Faithful.tally`: the heart here is the
iff for validity at each aggregate (`aggregate_valid`) and the
ability to read out a kit execution in each valid worker fiber
(`localize`, using `Rows`).

The second half checks fast local description of this smaller soup;
we finally deduce phase B.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
open Classical
set_option exponentiation.threshold 6000
/-! ### Row statistics -/

theorem total_at {«X» «C» : Type} (q : «X» → «C» → ℤ) m c :
    Jobs.total q m c = Jobs.total (q · c) m := by simp [Jobs.total_apply,
      Pi.multiset_sum_apply]

namespace Stage
variable {s} {A : Starter s} («E» : Stage A)
section
variable (r : E.Row)
def post :=
  if E.Anchor <| E.tile r then postAt (E.packet r).1 (E.packet r).2.val else 0
def unitCharge : ℤ :=
  if E.Anchor <| E.tile r then 1 else 0
end
section
variable (t : E.Tile)
def «fee» := E.kit t.1 |>.charge t.2
def score := E.kit t.1 |>.wt t.2
end
def mix r d a := E.fee F E.tile r d + a * E.post r A.hot
abbrev aggregate := Jobs.aggregate E.emit

variable (p v)
theorem total_post c :
    Jobs.total (E.post · c) G E.aggregate p v = A.net p c := by
  rw [← total_at, aggregate, Jobs.aggregate, map_sum]
  refine congrFun (Finset.sum_congr rfl μ j _ J) c
  exact E.anchor_sum _ _ ν a postAt a.1 a.2.val

theorem total_unit : Jobs.total E.unitCharge G E.aggregate p v = Capsule.volume p := by
  rw [aggregate, Jobs.aggregate, map_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  simpa  using! E.anchor_sum _ _ k T 1 ℤ

theorem total_blend d a :
    Jobs.total (E.mix · d a) G E.aggregate p v =
      E.cost p v d + a * A.temperature p := by
  unfold mix
  rw [Starter.temperature, ← E.total_post p v, ← (by
    rw [aggregate, Jobs.aggregate, map_sum]
    simp only [Jobs.total_apply, emit, Multiset.map_map]
    rfl : Jobs.total (E.fee <| E.tile ·) Res E.aggregate = E.cost p v), total_at]
  simp [Jobs.total_apply, Multiset.sum_map_add, Multiset.sum_map_mul_left]

/-! ### The soup -/

local instance colorFinite : Finite E.Color := Set.finite_range _
abbrev Small := Option E.C.D
abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ A.Worker × E.Local
def tax (r : E.Row) (d : E.Small)  :=
  d.elim F E.unitCharge r ν a E.mix r a <| E.gate.slope a
def offset (d : E.Small)  := - d.elim T F quota s ℤ E.gate.limit
def perKey r := postAt F E.key r <| E.root <| E.tile r
def perWorker r («u» : A.Worker × E.Local) :=
  if «u».1 = E.tag r then E.check r «u».2 else 0

/-- The output rows are the decorated kit records.

Charge components:
* packets posted into the original public coordinates;
* grammar acceptance plus one volume coordinate, with constant offsets supplied
  at the exterior;
* key uniqueness via root count (threshold 1);
* per-worker check charges from `Rows` (threshold zero).

The output exponent adds the packet contribution to the kit fee exponent. -/
abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  «cap» := volume s * s.B 1
  charge r := Sum.elim F E.post r
    <| Sum.elim F E.tax r <| Sum.elim F E.perKey r <| E.perWorker r
  extCharge a b := Sum.elim G A.publicExt a b <| Sum.elim W once s E.offset a 0
  threshold := Sum.elim A.publicThreshold <| Sum.elim (k false)
    <| Sum.elim (k true) k false
  exp r := E.mix r E.gate.τ 1
  weight r := E.score _
  weight_bound r := E.kit _ |>.cheap (E.tile r).2

def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  Q c E.output.charges m c + S a E.output.extCharge a F x a c ≤
    V E.output.threshold c toNat

theorem charges_iff x m :
    E.ChargesOK x m ↔
      (Q c Jobs.total (E.post · c) m + S a A.publicExt a F x a c ≤
        V A.publicThreshold c toNat) ∧
      (Q d Jobs.total (E.tax · d) m + E.offset d ≤ 0) ∧
      (Q «k» Jobs.total (E.perKey · «k») m ≤ 1) ∧
      Q «u» Jobs.total (E.perWorker · «u») m ≤ 0 := by
  change (Q c Jobs.total E.output.charge m c + _ ≤ _) ↔ _
  simp_rw [total_at]
  simp only [Coord, Sum.forall, Sum.elim_inl, Sum.elim_inr, sum_once, Pi.zero_apply,
    Finset.sum_const_zero, add_zero]
  rfl

theorem total_worker m «w» c :
    Jobs.total (E.perWorker · («w», c)) m =
      Jobs.total (E.check · c) W Jobs.fiber E.tag m «w» := by
  simp  [Jobs.total_apply, Jobs.fiber_apply, sum_filter_post, perWorker, eq_comm]

/-! ### Validity of an aggregate -/

theorem key_job «k» j t :
    Jobs.total (E.perKey · «k») G E.emit j t =
      if «k» = j.key then 1 else 0 := by
  rw [← E.structural j t |>.2]
  have key_eq a : E.key G E.decorate j a = j.key := rfl
  by_cases hk : «k» = j.key <;>
    simp [roots, Jobs.total_apply, perKey, postAt_apply, emit, key_eq, hk]

theorem key_checks :
    (Q «k» Jobs.total (E.perKey · «k») G E.aggregate p v ≤ 1) ↔
      Jobs.Distinct Capsule.key p := by
  simp only [aggregate, Jobs.aggregate, map_sum, key_job, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one,
    Finset.card_le_one_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  use names h _ _ h _ rfl, fun h _ _ _ e f => h <| e.symm.trans f

theorem aggregate_exponent : E.output.exponent G E.aggregate p v = E.exponent p v :=
  by
  apply E.total_blend .. |>.trans
  rw [one_mul, add_comm]; rfl

/-- Reassembly, exactly. -/
theorem value_eq x : E.output.val x = E.value x := by
  refine (E.faithful.tally _ _ _ E.Accept J
    (fun p h _ _ e => h.distinct <| congrArg Prod.fst e)
    names p hd v (by
      have auxLemma x (hd : Jobs.Distinct A.worker p) :
        E.ChargesOK x G E.aggregate p v ↔ A.Allowed x p ∧ E.Accept p v
      rw [charges_iff, key_checks]
      simp only [Small, Option.forall, tax, offset, Option.elim_none, Option.elim_some,
        total_unit, total_blend, ← sub_eq_add_neg, sub_nonpos, Int.ofNat_le]
      simp_rw [total_post]
      use fun ⟨a, .intro vol h, d, _⟩ => .intro ⟨d, vol, a⟩ h, fun mk hp h =>
        ⟨hp.admits, .intro hp.volume h, hp.distinct, by
          intro «u»
          rcases «u» with ⟨«w», c⟩
          rw [total_worker]
          by_cases h : ∃ j : p, A.worker j.val = «w»
          obtain ⟨j, rfl⟩ := h
          simpa [E.faithful.read hd] using E.good_emit ..
          rw [E.faithful.read_miss _ _ _ <| not_exists.mp h, map_zero]⟩
      use ν hv auxLemma x hd |>.mp hv.charges
      intro h
      obtain ⟨hs, hl, hu⟩ := E.bounds h.1 h.2
      constructor
      simpa [Jobs.aggregate, emit]
      exact hl.trans_eq (E.aggregate_exponent ..).symm
      exact E.aggregate_exponent .. |>.trans_le hu
      exact auxLemma x hd |>.mpr h : E.output.Valid x G E.aggregate p v ↔ A.Allowed x p
          ∧ E.Accept p v)).trans J
  intro m h «w» hne
  obtain ⟨_, _, hk, hw⟩ := E.charges_iff .. |>.mp h.charges
  have hLocal : E.roots W Jobs.fiber E.tag m «w» ≤ Jobs.total (E.perKey · «w».1) m
  simp  [roots, Jobs.total_apply, Jobs.fiber_apply, sum_filter_post, perKey, postAt_apply]
  apply Multiset.sum_map_le_sum_map
  intro r _
  split
  subst «w»; simp [tag]
  split
  exact E.root_nonneg _
  rfl
  exact E.decode «w» _ hne (μ _ hr Jobs.mem_fiber _ |>.mp hr |>.2)
    w hLocal.trans hk _
    ν c E.total_worker .. ▸ hw _
  apply finsum_congr
  intro p
  rw [bundle_eq]
  apply finsum_congr
  intro v
  change E.output.term Res E.aggregate = E.term ..
  rw [Soup.term, aggregate_exponent, aggregate, Jobs.aggregate, Starter.weights_sum]
  refine congrArg _ <| congrArg Int.cast <| Finset.prod_congr rfl μ j _ J
  rw [Soup.weights, emit, Multiset.map_map]
  rfl

/-! ## Output complexity

Index is *very numerous*, but has very-short encoding; the same
for tiles, colors and local token queries. The key and packet, on
the other hand, may use bit strings much longer than the fan-in
budget, but they interact simply with the local fields.
-/

open Codec
section
variable (s : Scale)
abbrev «w» := s.B 30000

end
abbrev rawCodec : Codec E.Raw := V A.data.key.prod F tiny E.Tile prod A.packetCodec
abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed
abbrev workerCodec (A : Starter s) := A.data.key.prod <| tiny <| Index s
abbrev localCodec : Codec E.Local :=
  V V tiny E.Color prod F tiny E.Color sum
    <| tiny _ |>.prod <| tiny _

abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum <| tiny E.Small |>.sum
    <| A.data.key.sum <| workerCodec A |>.prod E.localCodec

theorem short {«X» } [Finite «X»] (h : Nat.card «X» ≤ 2 ^ s.B 20000) :
    tiny «X» |>.Fast F «w» s <| s.B 21000 := by
  apply fast_tiny _ |>.mono
  diag_bound s [(Nat.clog_le_iff_le_pow <| by decide).mpr h]

theorem tile_card : Nat.card E.Tile ≤ 2 ^ s.B 19999 := by
  rw [Nat.card_sigma]
  apply (Finset.sum_le_sum μ n _ E.C.tiny n |>.records).trans
  simp
  diag_bound s

theorem tile_fast : tiny E.Tile |>.Fast F «w» s <| s.B 21000 :=
  by
  apply short
  diag_bound s [E.tile_card]
theorem tile_len : V tiny E.Tile len ≤ max 4 F «w» s := by diag_bound s [E.tile_fast.len_le]
theorem small_card : Nat.card E.Small ≤ s.B 2 := by
  let := Fintype.ofFinite E.C.D
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  diag_bound s [E.C.dim]

theorem query_card : Fintype.card F Query s ≤ s.B (10^240) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  diag_bound s

theorem widen : width s ≤ «w» s := by diag_bound s

theorem key_easy {«k»} : A.data.key.Easy F «w» s E.rowCodec.src «k» E.key :=
  Easy.id E.rowCodec |>.val.fst.fst
theorem packet_easy {«k»} : A.packetCodec.Easy F «w» s E.rowCodec.src «k» E.packet :=
  Easy.id E.rowCodec |>.val.snd
theorem tile_easy : tiny E.Tile |>.Easy F «w» s E.rowCodec.src 0 E.tile :=
  Easy.id E.rowCodec |>.val.fst.snd

theorem any_tile {«X» } {c : Codec «X»} (f : E.Tile → «X») :
    c.Easy F «w» s E.rowCodec.src 1 (f <| E.tile ·) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_easy  E.tile_len f

theorem any_amount (f : E.Tile → ℤ) :
    Digits F «w» s E.rowCodec.src 1 (f <| E.tile ·) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_digits E.tile_len f

/-! ### Gate fees -/

theorem post_emits : A.publicCodec.Emits F «w» s E.rowCodec.src (s.B <| 10^250) E.post :=
  by
  apply (Emits.ite (by
    simpa only [Nat.mul_zero] using E.tile_easy.gate_test E.tile_len E.Anchor)
        F A.posting E.packet_easy <| Emits.zero («k» := 0)).mono
  diag_bound s

theorem mix_fast d {a } : |a| ≤ 1 → Digits F «w» s E.rowCodec.src (s.B <| 10^300)
    (E.mix · d a) ∧
      Q r (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
  intro ha
  have hm r : (a * E.post r A.hot).natAbs ≤ 2 ^ s.B (10^260)
  rw [Int.natAbs_mul]
  diag_bound s [(by simpa [← Int.ofNat_le] : a.natAbs ≤ 1), E.post_emits.bound_two r A.hot]
  have hf t : X E.fee t d natAbs ≤ 2 ^ s.B 1
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  exact E.C.tiny _ |>.charge ..
  have h r : (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270)
  apply Int.natAbs_add_le .. |>.trans
  diag_bound s [hf <| E.tile r, hm r]
  use ((E.any_amount (E.fee · d)).add (Digits.const («k» := 0) a |>.mul (E.post_emits.eval <|
    Easy.const («k» := 0) A.hot) _ hm) _ h).mono J
  diag_bound s [A.public_fast.len_le]

theorem tax_emits : tiny E.Small |>.Emits F «w» s E.rowCodec.src (s.B <| 10^300) E.tax := by
  let := Fintype.ofFinite E.Small
  refine .dense J J J
  rintro (_ | d)
  exact (E.any_amount (if E.Anchor · then 1 else 0)).mono <| s.B_pos _
  exact (E.mix_fast d <| E.C.slope d).1
  rintro r (_ | d)
  change V E.unitCharge r natAbs ≤ _
  unfold unitCharge
  grind
  apply (E.mix_fast d <| E.C.slope d).2 r |>.trans
  diag_bound s
  rw [← Nat.card_eq_fintype_card]; diag_bound s [E.small_card]

/-! ### Local checks -/

theorem key_emits : A.data.key.Emits F «w» s E.rowCodec.src 1 E.perKey := by
  refine .single E.key_easy F E.any_amount E.root J le_rfl
  grind [root]

theorem ballot_emits :
    tiny _ |>.Emits F «w» s E.rowCodec.src (s.B <| 10^250) E.ballot := by
  refine .dense J J <| by diag_bound s [query_card (s := s)]
  intro q
  let f (p : E.Tile × Bool) :=
    (if E.position p.1 = some q.1 then vote q.2 <| E.tileBit p.1 else 0)
      - if E.Anchor p.1 then vote q.2 p.2 else 0
  refine V E.tile_easy.prod F easy_bool_iff.mpr W A.word_easy E.key_easy E.packet_easy q.1
      gate_digits J f |>.mono J
  rw [len_prod, len_bool]; diag_bound s [E.tile_fast.len_le]
  rw [Nat.mul_zero]; diag_bound s
  intro r q
  apply le_trans _ <| Nat.one_le_pow _ _ <| by decide
  unfold ballot vote
  split_ifs <;> decide

theorem check_emits : E.localCodec.Emits F «w» s E.rowCodec.src (s.B <| 10^260) E.check := by
  apply ((emits_socketCharge
    (ν p E.any_tile (E.socket · p)) le_rfl).sumElim <| by
      apply V E.ballot_emits.tag w V E.any_tile E.address mono s.B_pos _ congr
      simp_all [token]).mono
  diag_bound s

/-! ### Exterior charges -/

theorem once_emits {«X» } [Finite «X»] {c : Codec «X»} f : (Q x V f x natAbs ≤ 2 ^ s.B (10^200)) →
    Nat.card «X» ≤ s.B 2 → c.Emits F «w» s V Soup.inputCodec s src (s.B
    <| 10^220) ν p once s f p.1 :=
  by
  intro hf hc
  let := Fintype.ofFinite «X»
  apply (Emits.ite (Easy.id («k» := 0) _ |>.fst.eq_const _) (.dense (k .const _)
      G Function.const _ hf
    <| by rw [← Nat.card_eq_fintype_card]; diag_bound s [hc] : c.Emits _ _ _ k f) <|
      Emits.zero («k» := 0)).mono
  simp; diag_bound s

theorem fast : E.output.FastB := by
  let localVal' := «w» s
  have auxLemma :
    workerCodec A |>.prod E.localCodec |>.Emits localVal' E.rowCodec.src (s.B <| 10^260) E.perWorker
  apply (E.check_emits.tag («u» := E.tag)
    <| V E.key_easy.prod F E.any_tile Sigma.fst mono <| s.B_pos _).congr
  simp_all [perWorker]
  obtain ⟨he, hs⟩ := E.mix_fast E.gate.τ (a := 1) <| by decide
  exact ⟨E.rowCodec,
      A.data.key,
      E.coordCodec,
      by
        have h := Easy.id («w» := localVal') («k» := 0) E.rawCodec
        apply ((A.data.key_fast.widen widen |>.prod E.tile_fast |>.prod <| A.packet_fast.widen
          widen).subtype <| h.fst.snd.gate_test E.tile_len E.Anchor |>.not.imp
        <| h.snd.eq_const A.blank).mono
        rw [Nat.mul_zero]; diag_bound s [A.packet_fast.len_le],
      A.data.key_fast.widen widen |>.mono <| by diag_bound s,
      by
        have «C» : tiny E.Color |>.Fast localVal' <| s.B 21000
        refine short <| Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective |>.trans
            J
        rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by simp]
        diag_bound s [E.tile_card]
        have I : V tiny F Index s Fast _ <| s.B _ := short <| by simp; diag_bound s
        have K := A.data.key_fast.widen widen
        apply V V A.public_fast.widen widen sum w (short <| by diag_bound s
            [E.small_card]).sum K.sum w V K.prod I prod V C.prod «C» sum w I.prod short (by
            rw [Nat.card_eq_fintype_card]; diag_bound s [query_card (s := s)]) mono
        diag_bound s,
      E.key_easy,
      ((A.data.threshold_easy.widen widen |>.sumElim <| .const («k» := 0) _).sumElim
        <| Bit.const («k» := 0) _ |>.sumElim
        <| Bit.const («k» := 0) _ |>.sumElim <| .const («k» := 0) _).mono <| by diag_bound s,
      E.any_amount E.score |>.mono <| s.B_pos _,
      ν r by
    apply hs r |>.trans
    diag_bound s,
      he.mono <| by diag_bound s,
      V E.post_emits.sumElim w E.tax_emits.sumElim E.key_emits.sumElim auxLemma mono
          <| by diag_bound s,
      by
        let localVal := 2 ^ s.B (10^200)
        have hp x : V A.offsets x natAbs ≤ localVal
        rcases x with (_ | (_ | _))
        rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
        diag_bound s [A.small.cap]
        rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
        diag_bound s
        exact Nat.zero_le _
        have hd d : V E.offset d natAbs ≤ localVal
        rw [offset, Int.natAbs_neg]
        cases d with
        | none => simp; diag_bound s
        | some d =>
          apply (by
            rw [← Int.ofNat_le, Int.natCast_natAbs]; exact E.C.limit d : V E.gate.limit d natAbs ≤
              s.D).trans
          diag_bound s
        apply ((A.data.ext_emits.widen widen |>.sumElim <| once_emits _ hp <| by
          simp
          diag_bound s).sumElim
          <| once_emits _ hd E.small_card |>.sumElim <| Emits.zero («k» := 0)).mono
        diag_bound s⟩
end Stage

/-- Second cut completed. -/
theorem assemblyStep : CompressionImpliesPhaseB := by
  intro h
  obtain ⟨«T», hT⟩ := Stage.obtain_stage h
  use «T»
  rintro s hs A small ⟨f⟩
  obtain ⟨«E»⟩ := hT s hs receipt A small f
  refine ⟨E.output, J, E.fast, ν x J⟩
  change volume s * s.B 1 ≤ _
  diag_bound s
  simp only [E.value_eq, E.value_near]
