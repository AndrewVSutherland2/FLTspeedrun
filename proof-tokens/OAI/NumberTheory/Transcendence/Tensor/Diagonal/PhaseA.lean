-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseABus
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLGrid

/-!
# Local descriptions through mesoscopic certification

A fast loom with small vertex labels and a cheap local test gives a
locally describable soup. The only changes are the separator certificate,
the peer environment, and socket charges. This is a bit-level check of
the costs.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Codec
set_option exponentiation.threshold 6000
abbrev Scale.loomBudget (s : Scale) := s.B <| 10^20

namespace Loom
variable {s : Scale}
local notation "w" => s.mesoWidth
local notation "k" => s.loomBudget
local notation "cap" => s.B (10^200)
structure Fast (L : Loom s) (row : Codec L.R)  where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast w k
  test : Test w row.env.src k L.test
  mark : Bit w row.src k L.mark
  label : (Soup.inputCodec s).Easy w row.src k L.label
  weight : Digits w row.src k L.weight
  exp : Digits w row.src k L.exp
  exp_small r : (L.exp r).natAbs ≤ 2^k
  charge d : Digits w row.src k fun r => L.charge r d
  charge_small r d : (L.charge r d).natAbs ≤ 2^k

variable {L : Loom s} {row : Codec L.R}
local notation "receipt" => bool.prod (Soup.inputCodec s)
local notation "names" => Codec.fin s.mesoNames
theorem row_fast (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ } {S } {f : σ → L.R}, row.Easy w S 0 f →
      (names).Easy w S 0 fun i => P.name <| f i) :
    ((row.prod P.sep.codec).env.subtype P.good).Fast w cap := by
  let src := (row.prod P.sep.codec).env.src
  have self : (row.prod P.sep.codec).env.Easy w src 0 id := .id _
  apply ((h.row_fast.prod P.sep.fast).env.subtype <| (h.test.comp <| easy_env_iff.mpr
    ⟨self.self.fst, fun i => (self.nbr i).fst.fst.prod (self.nbr i).snd⟩).and <|
      P.sep.test_easy.comp (easy_env_iff.mpr ⟨(hn self.self.fst).prod self.self.snd, fun i =>
      ((hn (self.nbr i).fst.fst).prod (self.nbr i).fst.snd).prod (self.nbr i).snd⟩ : ((names).prod
        P.sep.codec).env.Easy w src 0
      fun e  => e.map fun p => (P.name p.1,p.2))).mono
  simp; diag_bound s

theorem ticket_easy {σ } {S } {b } {a : σ → s.pid × Bool}
    (hb : Bit w S k b) (ha : (Soup.inputCodec s).Easy w S k a)
    (v : Bool → ℤ) (hv : ∀ i, (v i).natAbs ≤ 1) :
    (receipt).Emits w S (k+1+(k+1)) fun x => ticket (v <| b x) <| a x := by
  have key p : (receipt).Easy w S _ fun x => (p,a x) :=
    Easy.prod (.const _) <| ha.mono <| Nat.le_succ _
  have bound i : (v i).natAbs ≤ 2^(k+1) := (hv i).trans <| Nat.one_le_pow _ _ <| by decide
  exact Emits.add
    (.single (key true) (fun i => hb.map fun j => (v j).testBit i)
      (fun x => bound _) <| Nat.zero_lt_succ _)
    <| .single (key false) (fun i => hb.map fun j => (-v j).testBit i)
      (fun x => by simpa using bound _) <| Nat.zero_lt_succ _

theorem tiny_fast (h : L.Fast row) : (tiny L.D).Fast w k := by
  have len : (tiny L.D).len ≤ s.B 1
  rw [len_tiny, Nat.clog_le_iff_le_pow <| by decide]
  exact h.dim.trans Nat.lt_two_pow_self.le
  apply (fast_short <| len.trans <| (show s.B 1 ≤ w by diag_bound s).trans
    <| le_max_right ..).mono
  diag_bound s [len]

theorem fastA (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ } {S } {f : σ → L.R}, row.Easy w S 0 f →
      (names).Easy w S 0 fun i => P.name <| f i) :
    P.soup.FastA := by
  let color := row.prod P.sep.codec
  let dart := color.prod port
  let rowC := color.env.subtype P.good
  have rk : row.len * 0 + k ≤ k
  simp
  have kc : k ≤ cap
  diag_bound s
  have self  := (.id _ : rowC.Easy w rowC.src 0 id).val
  have base  := self.self.fst
  refine ⟨rowC,
      names,
      (receipt).sum <| (tiny L.D).sum <| dart.prod dart,
      row_fast h P hn,
      ?_,
      ?_,
      (P.sep.key_easy.comp self.self.snd).mono <| by
        simp; diag_bound s,
      .const false,
      (h.weight.comp base).mono <| rk.trans kc,
      fun r => (h.exp_small _).trans <| Nat.pow_le_pow_right (by decide) kc,
      (h.exp.comp base).mono <| rk.trans kc,
      ?_,
      ?_⟩
  apply (fast_fin _).mono
  diag_bound s [((Nat.clog_le_iff_le_pow <| by decide).mpr le_rfl : Nat.clog 2 s.mesoNames ≤
    s.loomBudget)]
  have r : (receipt).Fast w k
  apply (fast_bool.prod <| (fast_word _).prod fast_bool).mono
  simp; diag_bound s
  have d := (h.row_fast.prod P.sep.fast).prod fast_port
  apply (r.sum <| (tiny_fast h).sum <| d.prod d).mono
  diag_bound s
  let := Fintype.ofFinite L.D
  have p i : (dart.prod dart).Easy w rowC.src 1 _ :=
    ((self.self.prod <| .const i).prod <| self.nbr i).mono <| by decide
  apply ((ticket_easy ((h.mark.comp base).mono rk) ((h.label.comp base).mono rk)
    (fun b => if b then 1 else 0) <| by decide).sumElim <| (Emits.dense (fun d => ((h.charge d).comp
      base).mono rk)
      (fun r d => h.charge_small ..) <| by rw [← Nat.card_eq_fintype_card]; diag_bound s
        [h.dim]).sumElim <| emits_socketCharge p le_rfl).mono
  diag_bound s
  apply ((ticket_easy (.const true) (.id _) (fun _ => -1) <| by decide).inl _).mono
  diag_bound s

theorem exists_soup [HasMeso] (h : L.Fast row) (hr : L.Regular) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, A.val x = L.val x := by
  have hm : 2^row.len ≤ s.mesoNames := Nat.pow_le_pow_right (by decide) h.row_fast.len_le
  obtain ⟨sep⟩ := HasMeso.scheme s
  let P : L.CutParams := ⟨sep, row.embedFin hm⟩
  use P.soup, P.smallA hr h.dim, fastA h P (easy_embedFin_iff hm).mpr, P.soup_val hr
end Loom

/-!
## Local descriptions after wiring the kits

Small kits give fast looms (no knowledge of the internal construction
of the kits needed). We check local operations on bits:

* Any function of O(1) tile records can be done by table lookup.
* Headers are longer; the preamble test is a conjunction over positions.
* For linkage across a cable we also check the correct neighboring pid.
  It's fine to try all *axes*, not all *slots*. The raw slot index doesn't
  actually have to be extracted.
* Arithmetic on clipping parameters only needs modest bit budgets.
-/

namespace Bus
variable {s : Scale}
/-- The required Kit size bounds. -/
structure Small (B : Bus s)  where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^ s.B 200
  charge r d : |B.kit.charge r d| ≤ 2^ s.B 1
  slope d : |B.gate.slope d| ≤ 1
  limit d : |B.gate.limit d| ≤ s.D

variable {B : Bus s}
abbrev recordCodec (B : Bus s) : Codec B.Record := s.headerCodec.prod <| tiny _

namespace Small
local notation "W" => s.mesoWidth
local notation "K" => s.loomBudget
local notation "Q" => s.B (10^9)
local notation "R" => s.B (10^10)
local notation "Z" => s.B (10^12)
theorem tile_len (h : B.Small) : (tiny B.kit.R).len ≤ s.B 200 := by
  rw [len_tiny, Nat.clog_le_iff_le_pow <| by decide]
  exact h.rows

theorem narrow (h : B.Small) : (tiny B.kit.R).len ≤ max 4 W :=
  le_trans (by diag_bound s [h.tile_len]) <| le_max_right ..

variable {σ : Type} {S : Signals σ}
theorem preamble (h : B.Small) {r } (hr : B.recordCodec.Easy W S 0 r) :
    Test W S Q fun x => B.Preamble <| r x := by
  have first a : Bit W S 0 fun x => s.headerBit _ a := hr.fst _
  let check a := (hr.snd.gate_test h.narrow fun t => B.kit.terminal t = some (s.early a)).imp
    <| (hr.snd.gate h.narrow B.kit.bit).eq <| first a
  apply (Test.all check).mono
  rw [Nat.card_fin, Nat.mul_zero]
  diag_bound s [s.header_len]

theorem link (h : B.Small) {d d' : σ → Dart B.Record} (hd : (B.recordCodec.prod port).Easy W S 0 d)
    (hd' : (B.recordCodec.prod port).Easy W S 0 d') :
    Test W S R fun x => B.Linked (d x) <| d' x := by
  have hr := hd.fst.fst
  have hr' := hd'.fst.fst
  have gate (p : Dart B.kit.R × Dart B.kit.R → Prop) :
      Test W S 1 _ :=
    (((hd.fst.snd.prod hd.snd).prod <| hd'.fst.snd.prod hd'.snd).gate_test (by
      apply le_trans _ <| le_max_right ..
      simp only [len_prod, len_port]
      change (tiny B.kit.R).len + 2 + (tiny B.kit.R).len + 2 ≤ W
      diag_bound s [h.tile_len]) p).mono <| by simp
  have outer i :=
    (gate fun a => B.Bridge a.1 a.2 i).and
      <| (hr'.fst.eq <| s.easy_neighbor hr.fst i).and <| hr'.snd.snd.eq hr.snd.snd
  apply (((gate fun a => B.Internal a.1 a.2).and <| hr'.eq hr).or <| Test.ex outer).mono
  rw [Nat.card_fin]
  diag_bound s [s.header_len, s.pin_len, s.pid_len.le]

theorem test (h : B.Small) : Test W B.recordCodec.env.src K B.loom.test := by
  have hr : B.recordCodec.env.Easy W B.recordCodec.env.src 0 id := .id _
  apply ((h.preamble hr.self).and
    <| Test.all fun i => h.link (hr.self.prod <| .const i) <| hr.nbr i).mono
  simp; diag_bound s

theorem pin_bound (i : s.Pin) : (i.1.val : ℤ).natAbs ≤ s.D := by
  simpa using Nat.le_of_lt_succ i.1.isLt

theorem step_bound (h : B.Small) i d :
    (B.gate.slope d * s.shift i).natAbs ≤ s.D := by
  rw [Int.natAbs_mul, Scale.shift, Int.natAbs_neg]
  exact (Nat.mul_le_mul (by
    apply Int.ofNat_le.mp; simpa using h.slope d) <| pin_bound i).trans_eq <| Nat.one_mul _

theorem offset_bound (h : B.Small) i d : (B.offset i d).natAbs ≤ s.D + s.D := (Int.natAbs_sub_le
  ..).trans <| Nat.add_le_add (h.step_bound ..) <| by
    apply Int.ofNat_le.mp; simpa using h.limit d

theorem charge_tile (h : B.Small) t d :
    (B.kit.charge t d).natAbs ≤ 2^ s.B 1 := by
  apply Int.ofNat_le.mp
  simpa using h.charge ..

theorem exp_bound (h : B.Small) (r : B.Record) : (B.loom.exp r).natAbs ≤ 2^Q := (Int.natAbs_add_le
  ..).trans
    <| (Nat.add_le_add (by
    rw [bonus]
    split
    grind [Scale.shift, Int.natAbs_neg, pin_bound]
    exact Nat.zero_le _ : (B.bonus s.shift r).natAbs ≤ s.D) <| h.charge_tile ..).trans <| by
      diag_bound s

theorem charge_bound (h : B.Small) (r : B.Record) (d : B.D) : (B.loom.charge r d).natAbs ≤ 2^Q :=
  (Int.natAbs_add_le ..).trans
    <| (Nat.add_le_add (h.charge_tile ..) (by
    rw [bonus]
    split
    exact h.offset_bound ..
    exact Nat.zero_le _ : (B.bonus B.offset ..).natAbs ≤ s.D+s.D)).trans <| by diag_bound s

theorem fast (h : B.Small) : B.loom.Fast B.recordCodec := by
  let src := B.recordCodec.src
  have r : B.recordCodec.Easy W src 0 id := .id _
  have mark  :=
    (r.snd.gate h.narrow B.marked).mono <| by rw [Nat.mul_zero]
  have anchor : Test W src Q fun t => B.marked t.2 ∧ t.1.1 = s.origin
  apply (mark.test.and <| r.fst.fst.eq_const s.origin).mono
  simp
  diag_bound s
  have shift : Digits W src R _ :=
    (r.fst.snd.snd.fst.fin_val.cast.neg Q
      fun _ => by
    apply (pin_bound _).trans
    diag_bound s).mono <| by diag_bound s
  have offset d : Digits W src Z fun t => B.offset t.1.2.2 d
  apply (((.const _ : Digits W src 0 _).mul shift Q fun _ => by
    apply (h.step_bound ..).trans
    diag_bound s).sub (.const _ : Digits W src 0 _) Q fun _ => by
    apply (h.offset_bound ..).trans
    diag_bound s).mono
  diag_bound s
  have zero : Digits W src 0 fun _ => 0 := .const _
  have tile d  :=
    (r.snd.gate_digits h.narrow fun v => B.kit.charge v d).mono <| by rw [Nat.mul_zero]
  have le : 2^Q ≤ 2^K
  diag_bound s
  refine ⟨h.dim,
      (s.fast_headerCodec.prod <| fast_short h.narrow).mono
        <| by diag_bound s [h.tile_len],
      h.test,
      mark.mono <| s.B_pos _,
      (r.fst.fst.prod r.fst.snd.fst).mono <| Nat.zero_le _,
      (r.snd.gate_digits h.narrow B.kit.wt).mono <| by simp; diag_bound s,
      ((Digits.ite anchor shift zero).add (tile B.gate.τ) Q h.exp_bound).mono <| by diag_bound s,
      fun t => (h.exp_bound t).trans le,
      fun d => ?_,
      fun t d => (h.charge_bound ..).trans le⟩
  apply ((tile d).add ((Digits.ite anchor (offset d) zero).congr <| by intro ; rw [Bus.bonus]; split
    <;> rfl) Q fun t => h.charge_bound t d).mono
  diag_bound s
end Small
end Bus

/-!
## First compression on the host

Combine the constructions of this folder to compress the local host
tensors, wire the kits at the specified inputs/cables/pins, and produce
a soup with mesoscopic grouping sparsity.
-/

namespace PhaseA
open Classical
variable {s : Scale}
abbrev p := 10^1300
abbrev z := peak + 10^10
theorem arity_bound (s : Scale) : s.arity ≤ s.B z := by diag_bound s [s.header_len]
theorem total (s : Scale) : ∑ _ : s.pid, s.arity ≤ s.N * s.B z := by
  simp
  exact Nat.mul_le_mul_left _ <| arity_bound s

theorem calls (s : Scale) : Fintype.card s.Call ≤ 2^(s.N * s.B z) := by
  have h := Fintype.card_le_of_injective _ <| s.query_inj fun _ => false
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul] at h
  rw [mul_comm s.arity] at h
  exact h.trans <| Nat.pow_le_pow_right (by decide) <| Nat.mul_le_mul_left _ <| arity_bound s

abbrev Comp (slab : Slab s.arity) := Grammar.Compression s z 100 fun _ : Unit => slab

variable {slab : Slab s.arity} (c : Comp slab)
abbrev bus : Bus s := .mk c.D (c.kit ()) c.costGate

theorem small : (bus c).Small :=
  .mk c.dim (c.tiny _).records (c.tiny _).charge c.slope c.limit
theorem bounded : (bus c).Bounded := by
  intro x t ht
  obtain ⟨size,lo,hi⟩ := c.bounds _ (total s) _ _ (s.shift_nonpos t.1.1) t.2 ht
  use size.trans <| by diag_bound s, lo, hi

def Works (slab : Slab s.arity) (F : Host s)  := ∀ u, slab.value (s.ask u) = F.run u
theorem sum_host {F } (h : Works slab F) x :
    F.val x = ∑ a , 2 ^ s.shift a.1 *
      ((∏ p, slab.value (s.query x a p) : ) : ℝ) := by
  unfold Works at h
  rw [Fintype.sum_prod_type]
  simp only [Host.val, Host.pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum,
    Scale.query, h]
  rfl

theorem near [SparseGenus] {F } (h : Works slab F) x :
    Near (1/4) (F.val x) <| (bus c).loom.val x := by
  rw [sum_host h x, (bus c).loom_val (bounded c) (bus c).correct,
    show 1/4 = err 2 by norm_num [err]]
  apply Near.sum_budget fun a _ => c.near _ (total s) _ _ <| s.shift_nonpos a.1
  exact calls s
  diag_bound s

theorem ask_easy w k : (Codec.word _).Easy w s.invocCodec.src k s.ask := by
  have hr : s.invocCodec.Easy w s.invocCodec.src k id := .id _
  intro t
  change Bit _ _ _ fun u => s.ask ..
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  simp_rw [s.ask_early]
  exact hr.fst _
  simp_rw [s.ask_cable]
  exact hr.snd.apply ..

theorem host_slab {F } (h : F.Fast) :
    ∃ a : Slab s.arity, a.Small (s.B p) (s.B 100) ∧ Works a F := by
  obtain ⟨a,hs,hv⟩ := (s.fast_invocCodec.mono <| by diag_bound s).slab
    (ask_easy _ _) h.digits fun _ => h.bound ..
  use a, hs.mono (by diag_bound s [arity_bound s]) <| by diag_bound s
  intro 
  simp [hv, finsum_eq_sum_of_fintype, s.ask_inj.eq_iff]
end PhaseA

open PhaseA in
theorem CompressionImpliesPhaseA.assemblyStep [SparseGenus] [HasMeso] :
    CompressionImpliesPhaseA := by
  intro compress
  obtain ⟨T,h⟩ := compress p z 100 le_rfl
  use T
  intro s hs F hf
  obtain ⟨a,small_a,ha⟩ := host_slab hf
  obtain ⟨c⟩  := h s hs _ (fun _ => (Nat.mul_pos s.L_pos s.n_pos).trans_le <| Nat.le_add_left ..)
    fun _ => small_a
  obtain ⟨A,sa,fa,v⟩ := Loom.exists_soup (small c).fast <| (bus c).regular (bus c).correct
  use A, sa, fa
  intro x
  rw [v]; exact near c ha x
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
