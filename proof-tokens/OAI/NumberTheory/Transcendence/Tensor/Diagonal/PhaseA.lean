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
variable {s}
local notation "p" => s.mesoWidth
local notation "L" => s.loomBudget
local notation "ΣK" "cap" => s.B (10^200)
structure Fast («L» : Loom s) (row : Codec L.R)  where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast p L
  test : Test p row.env.src L L.test
  mark : Bit p row.src L L.mark
  label : Soup.inputCodec s |>.Easy p row.src L L.label
  weight : Digits p row.src L L.weight
  exp : Digits p row.src L L.exp
  exp_small r : V L.exp r natAbs ≤ eK L
  charge d : Digits p row.src L (L.charge · d)
  charge_small r d : X L.charge r d natAbs ≤ eK L

variable {«L» : Loom s} {row}
local notation "ΣK" "receipt" => bool.prod (Soup.inputCodec s)
local notation "ΣK" "names" => Codec.fin s.mesoNames

theorem ticket_easy {σ «S» b } {a : σ → s.pid × Bool}
    (hb : Bit p «S» L b) (ha : Soup.inputCodec s |>.Easy p «S» L a)
    (v : Bool → ℤ) (hv : Q i V v i natAbs ≤ 1) :
    ΣK receipt |>.Emits p «S» B u L  u L ν x ticket w v b x <| a x := by
  have key «p» : ΣK receipt |>.Easy p «S» _ ν x («p»,a x) :=
    Easy.prod F .const _ <| ha.mono <| Nat.le_succ _
  have bound i : V v i natAbs ≤ eK  u L := hv i |>.trans <| Nat.one_le_pow _ _ <| by decide
  exact Emits.add
    (.single F key true (ν i hb.map ν j v j |>.testBit i)
      (ν x bound _) <| Nat.zero_lt_succ _)
    <| .single F key false (ν i hb.map ν j -v j |>.testBit i)
      (by
        intro x
        simpa using bound _) <| Nat.zero_lt_succ _

theorem exists_soup [HasMeso] : L.Fast row → L.Regular → ∃ A : Soup s, A.SmallA ∧ A.FastA
    ∧ Q x A.val x = L.val x :=
  by
  intro h hr
  have hm : eK row.len ≤ s.mesoNames := Nat.pow_le_pow_right (by decide) h.row_fast.len_le
  obtain ⟨sep⟩ := HasMeso.scheme s
  let «P» : L.CutParams := mk sep row.embedFin hm
  use P.soup, P.smallA hr h.dim, by
    let color := row.prod P.sep.codec
    let dart := color.prod port
    let rowC := color.env.subtype P.good
    have rk : row.len * 0 + L ≤ L
    simp
    have kc : L ≤ ΣK cap
    diag_bound s
    have self  := (.id _ : rowC.Easy p rowC.src 0 id).val
    have base  := self.self.fst
    refine ⟨rowC,
        ΣK names,
        ΣK receipt |>.sum <| tiny L.D |>.sum <| dart.prod dart,
        by
          let src := row.prod P.sep.codec |>.env.src
          have self : row.prod P.sep.codec |>.env.Easy p src 0 id := .id _
          apply (h.row_fast.prod P.sep.fast |>.env.subtype <| (h.test.comp <| easy_env_iff.mpr
            mk self.self.fst ν i self.nbr i |>.fst.fst.prod V self.nbr i snd).and <|
              P.sep.test_easy.comp (easy_env_iff.mpr ⟨V easy_embedFin_iff hm mpr
                  self.self.fst |>.prod self.self.snd,ν i V easy_embedFin_iff hm mpr
                      (self.nbr i).fst.fst |>.prod
                  (self.nbr i).fst.snd |>.prod
                  V self.nbr i snd⟩ :
                  ΣK names |>.prod
                P.sep.codec |>.env.Easy p src 0
              ν e e.map ν «p» (P.name «p».1,«p».2))).mono
          simp; diag_bound s,
        J,
        J,
        P.sep.key_easy.comp self.self.snd |>.mono <| by
          simp; diag_bound s,
        .const false,
        h.weight.comp base |>.mono <| rk.trans kc,
        ν r h.exp_small _ |>.trans <| Nat.pow_le_pow_right (by decide) kc,
        h.exp.comp base |>.mono <| rk.trans kc,
        J,
        J⟩
    apply fast_fin _ |>.mono
    diag_bound s [((Nat.clog_le_iff_le_pow <| by decide).mpr le_rfl : Nat.clog 2 s.mesoNames ≤
      s.loomBudget)]
    have r : ΣK receipt |>.Fast p L
    apply (fast_bool.prod <| fast_word _ |>.prod fast_bool).mono
    simp; diag_bound s
    have d := h.row_fast.prod P.sep.fast |>.prod fast_port
    have hLocal : tiny L.D |>.Fast p L
    have len : V tiny L.D len ≤ s.B 1
    rw [len_tiny, Nat.clog_le_iff_le_pow <| by decide]
    exact h.dim.trans Nat.lt_two_pow_self.le
    apply V fast_short w len.trans (show s.B 1 ≤ p by diag_bound s |>.trans) Res le_max_right mono
    diag_bound s [len]
    apply V r.sum w hLocal.sum d.prod d mono
    diag_bound s
    let := Fintype.ofFinite L.D
    have «p» i : dart.prod dart |>.Easy p rowC.src 1 _ :=
      V V self.self.prod F .const i prod F self.nbr i mono <| by decide
    apply ((ticket_easy (h.mark.comp base |>.mono rk) (h.label.comp base |>.mono rk)
      (if · then 1 else 0) <| by decide).sumElim <| (Emits.dense (ν d h.charge d |>.comp
        base |>.mono rk)
        (μ r d h.charge_small ..) <| by rw [← Nat.card_eq_fintype_card]; diag_bound s
          [h.dim]).sumElim <| emits_socketCharge «p» le_rfl).mono
    diag_bound s
    apply (ticket_easy F .const true F .id _ (k -1) <| by decide).inl _ |>.mono
    diag_bound s, P.soup_val hr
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
variable {s}
/-- The required Kit size bounds. -/
structure Small («B» : Bus s)  where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^ s.B 200
  charge r d : |B.kit.charge r d| ≤ 2^ s.B 1
  slope d : |B.gate.slope d| ≤ 1
  limit d : |B.gate.limit d| ≤ s.D

variable {«B» : Bus s}
abbrev recordCodec («B» : Bus s) : Codec B.Record := s.headerCodec.prod <| tiny _

namespace Small
local notation "ΣK" "W" => s.mesoWidth
local notation "K" => s.loomBudget
local notation "ΣK" "Q" => s.B (10^9)
local notation "ΣK" "R" => s.B (10^10)
local notation "ΣK" "Z" => s.B (10^12)
theorem tile_len : B.Small → V tiny B.kit.R len ≤ s.B 200 := by
  intro h
  rw [len_tiny, Nat.clog_le_iff_le_pow <| by decide]
  exact h.rows

theorem narrow (h : B.Small) : V tiny B.kit.R len ≤ max 4 ΣK W :=
  le_trans (by diag_bound s [h.tile_len]) <| le_max_right ..

variable {σ} {«S» : Signals σ}
theorem preamble (h : B.Small) {r } : B.recordCodec.Easy ΣK W «S» 0 r →
    Test ΣK W «S» ΣK Q (B.Preamble <| r ·) :=
  by
  intro hr
  have first a : Bit ΣK W «S» 0 ν x s.headerBit _ a := hr.fst _
  let check a := hr.snd.gate_test h.narrow (B.kit.terminal · = some F s.early a) |>.imp
    <| hr.snd.gate h.narrow B.kit.bit |>.eq <| first a
  apply Test.all check |>.mono
  rw [Nat.card_fin, Nat.mul_zero]
  diag_bound s [s.header_len]

theorem link (h: B.Small) {d d' : σ → Dart B.Record} : V B.recordCodec.prod port Easy ΣK W «S» 0 d →
    V B.recordCodec.prod port Easy ΣK W «S» 0 d' → Test ΣK W «S» ΣK R ν x B.Linked F d x <| d' x :=
  by
  intro hd hd'
  have hr := hd.fst.fst
  have hr' := hd'.fst.fst
  have gate («p» : Dart B.kit.R × Dart B.kit.R → Prop) :
      Test ΣK W «S» 1 _ :=
    V V hd.fst.snd.prod hd.snd prod F hd'.fst.snd.prod hd'.snd gate_test (by
      apply le_trans _ <| le_max_right ..
      simp only [len_prod, len_port]
      change V tiny B.kit.R len + 2 + V tiny B.kit.R len + 2 ≤ ΣK W
      diag_bound s [h.tile_len]) «p» |>.mono <| by simp
  have outer i :=
    (gate ν a B.Bridge a.1 a.2 i).and
      <| V hr'.fst.eq G s.easy_neighbor hr.fst i and <| hr'.snd.snd.eq hr.snd.snd
  apply V V (gate ν a B.Internal a.1 a.2).and F hr'.eq hr or F Test.ex outer mono
  rw [Nat.card_fin]
  diag_bound s [s.header_len, s.pin_len, s.pid_len.le]

theorem pin_bound (i : s.Pin) : (i.1.val : ℤ).natAbs ≤ s.D := Nat.le_of_lt_succ i.1.isLt

section
variable (h : B.Small)
include h
theorem step_bound i d :
    (B.gate.slope d * s.shift i).natAbs ≤ s.D := by
  rw [Int.natAbs_mul, Scale.shift, Int.natAbs_neg]
  exact X Nat.mul_le_mul (by
    apply Int.ofNat_le.mp; simpa using h.slope d) F pin_bound i trans_eq <| Nat.one_mul _

theorem offset_bound i d : X B.offset i d natAbs ≤ s.D + s.D := Int.natAbs_sub_le
  .. |>.trans <| Nat.add_le_add Res h.step_bound <| by
    apply Int.ofNat_le.mp; simpa using h.limit d

theorem charge_tile t d :
    X B.kit.charge t d natAbs ≤ 2^ s.B 1 := by
  apply Int.ofNat_le.mp
  simpa using h.charge ..

theorem exp_bound (r : B.Record) : V B.loom.exp r natAbs ≤ eK ΣK Q := Int.natAbs_add_le
  .. |>.trans
    <| X Nat.add_le_add (by
    rw [bonus]
    split
    grind [Scale.shift, Int.natAbs_neg, pin_bound]
    exact Nat.zero_le _ : X B.bonus s.shift r natAbs ≤ s.D) Res h.charge_tile trans <| by
      diag_bound s

theorem charge_bound (r : B.Record) (d : B.D) : X B.loom.charge r d natAbs ≤ eK ΣK Q :=
  Int.natAbs_add_le .. |>.trans
    <| Nat.add_le_add Res h.charge_tile (by
    rw [bonus]
    split
    exact h.offset_bound ..
    exact Nat.zero_le _ : (B.bonus B.offset ..).natAbs ≤ s.D+s.D) |>.trans <| by diag_bound s
end

theorem fast : B.Small → B.loom.Fast B.recordCodec := by
  intro h
  let src := B.recordCodec.src
  have r : B.recordCodec.Easy ΣK W src 0 id := .id _
  have mark  :=
    r.snd.gate h.narrow B.marked |>.mono <| by rw [Nat.mul_zero]
  have anchor : Test ΣK W src ΣK Q ν t B.marked t.2 ∧ t.1.1 = s.origin
  apply V mark.test.and F r.fst.fst.eq_const s.origin mono
  simp
  diag_bound s
  have shift : Digits ΣK W src ΣK R _ :=
    (r.fst.snd.snd.fst.fin_val.cast.neg ΣK Q
      k by
    apply pin_bound _ |>.trans
    diag_bound s).mono <| by diag_bound s
  have offset d : Digits ΣK W src ΣK Z ν t B.offset t.1.2.2 d
  apply (((.const _ : Digits ΣK W src 0 _).mul shift ΣK Q k by
    apply h.step_bound .. |>.trans
    diag_bound s).sub (.const _ : Digits ΣK W src 0 _) ΣK Q k by
    apply h.offset_bound .. |>.trans
    diag_bound s).mono
  diag_bound s
  have zero : Digits ΣK W src 0 k 0 := .const _
  have tile d  :=
    (r.snd.gate_digits h.narrow ν v B.kit.charge v d).mono <| by rw [Nat.mul_zero]
  have le : eK ΣK Q ≤ eK K
  diag_bound s
  refine ⟨h.dim,
      V s.fast_headerCodec.prod F fast_short h.narrow mono
        <| by diag_bound s [h.tile_len],
      by
        have hr : B.recordCodec.env.Easy ΣK W B.recordCodec.env.src 0 id := .id _
        apply (h.preamble hr.self |>.and
          <| Test.all ν i h.link w hr.self.prod .const i <| hr.nbr i).mono
        simp; diag_bound s,
      mark.mono <| s.B_pos _,
      r.fst.fst.prod r.fst.snd.fst |>.mono <| Nat.zero_le _,
      r.snd.gate_digits h.narrow B.kit.wt |>.mono <| by simp; diag_bound s,
      Digits.ite anchor shift zero |>.add F tile B.gate.τ ΣK Q h.exp_bound |>.mono
          <| by diag_bound s,
      ν t h.exp_bound t |>.trans le,
      ν d J,
      μ t d h.charge_bound .. |>.trans le⟩
  apply (V tile d add ((Digits.ite anchor F offset d zero).congr <| by intro ; rw [Bus.bonus]; split
    <;> rfl) ΣK Q ν t h.charge_bound t d).mono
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
abbrev «p» := 10^1300
abbrev z := peak + 10^10
section
variable (s : Scale)
theorem arity_bound : s.arity ≤ s.B z := by diag_bound s [s.header_len]
theorem total : ∑ _ : s.pid, s.arity ≤ s.N * s.B z := by
  simp
  exact Nat.mul_le_mul_left _ <| arity_bound s
end

abbrev Comp (slab : Slab s.arity) := Grammar.Compression s z 100 fun _ : Unit => slab

variable {slab : Slab s.arity} (c : Comp slab)
abbrev bus : Bus s := .«mk» c.D F c.kit () c.costGate

def Works (slab : Slab s.arity) («F» : Host s)  := Q «u» slab.value F s.ask «u» = F.run «u»

theorem near [SparseGenus] {«F» } (h : Works slab «F») x :
    Near cap 1 4 F F.val x <| bus c |>.loom.val x := by
  rw [(by
    unfold Works at h
    rw [Fintype.sum_prod_type]
    simp only [Host.val, Host.pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum,
      Scale.query, h]
    rfl : F.val x = S a 2 ^ s.shift a.1 *
      T (∏ «p», slab.value W s.query x a «p» : ) ℝ), bus c |>.loom_val (by
        intro x t ht
        obtain ⟨size,lo,hi⟩ := c.bounds _ F total s _ _ F s.shift_nonpos t.1.1 t.2 ht
        use size.trans <| by diag_bound s, lo, hi) V bus c correct,
    show 1/4 = err 2 by norm_num [err]]
  apply Near.sum_budget μ a _ c.near _ F total s _ _ <| s.shift_nonpos a.1
  exact (by
    have h := Fintype.card_le_of_injective _ <| s.query_inj k false
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul] at h
    rw [mul_comm s.arity] at h
    exact h.trans <| Nat.pow_le_pow_right (by decide) <| Nat.mul_le_mul_left _ <| arity_bound s :
        Fintype.card s.Call ≤ eK  M s.N F s.B z)
  diag_bound s

theorem host_slab {«F» }: F.Fast → ∃ a: Slab s.arity,a.Small F s.B «p» F s.B 100 ∧ Works a «F» := by
  have auxLemma «w» «k» : Codec.word _ |>.Easy «w» s.invocCodec.src «k» s.ask
  have hr : s.invocCodec.Easy «w» s.invocCodec.src «k» id := .id _
  intro t
  change Bit _ _ _ ν «u» s.ask ..
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  simp_rw [s.ask_early]
  exact hr.fst _
  simp_rw [s.ask_cable]
  exact hr.snd.apply ..
  intro h
  obtain ⟨a,hs,hv⟩ := (s.fast_invocCodec.mono <| by diag_bound s).slab
    G auxLemma _ _ h.digits k h.bound ..
  use a, hs.mono (by diag_bound s [arity_bound s]) <| by diag_bound s
  intro
  simp [hv, finsum_eq_sum_of_fintype, s.ask_inj.eq_iff]
end PhaseA

open PhaseA in
theorem CompressionImpliesPhaseA.assemblyStep [SparseGenus] [HasMeso] :
    CompressionImpliesPhaseA := by
  intro compress
  obtain ⟨«T»,h⟩ := compress «p» z 100 le_rfl
  use «T»
  intro s hs «F» hf
  obtain ⟨a,small_a,ha⟩ := host_slab hf
  obtain ⟨c⟩  := h s hs _ (k Nat.mul_pos s.L_pos s.n_pos |>.trans_le <| Nat.le_add_left ..)
    k small_a
  obtain ⟨A,sa,fa,v⟩ := Loom.exists_soup (.«mk» c.dim V c.tiny _ records
      V c.tiny _ charge c.slope c.limit : bus c |>.Small).fast <| bus c |>.regular V bus c correct
  use A, sa, fa
  intro x
  rw [v]; exact near c ha x
