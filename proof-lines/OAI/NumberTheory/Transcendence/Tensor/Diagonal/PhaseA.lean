module -- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseABus
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLGrid
import Mathlib.Tactic.NormNum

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
abbrev Scale.loomBudget (s : Scale) := s.B (10^20)

namespace Loom
variable {s : Scale}
structure Fast (L : Loom s) (row : Codec L.R) : Prop where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast s.mesoWidth s.loomBudget
  test : Test s.mesoWidth row.env.src s.loomBudget L.test
  mark : Bit s.mesoWidth row.src s.loomBudget L.mark
  label : (Soup.inputCodec s).Easy s.mesoWidth row.src s.loomBudget L.label
  weight : Digits s.mesoWidth row.src s.loomBudget L.weight
  exp : Digits s.mesoWidth row.src s.loomBudget L.exp
  exp_small (r) : (L.exp r).natAbs ≤ 2^s.loomBudget
  charge (d) : Digits s.mesoWidth row.src s.loomBudget (fun r => L.charge r d)
  charge_small (r d) : (L.charge r d).natAbs ≤ 2^s.loomBudget

variable {L : Loom s} {row : Codec L.R}
private theorem row_fast (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy s.mesoWidth S 0 f →
      (Codec.fin s.mesoNames).Easy s.mesoWidth S 0 (fun i => P.name (f i))) :
    (((row.prod P.sep.codec).env).subtype P.good).Fast s.mesoWidth (s.B (10^200)) := by
  let σ := Env P.Color
  let src := (row.prod P.sep.codec).env.src
  have self : (row.prod P.sep.codec).env.Easy s.mesoWidth src 0 id := .id _
  have first : row.env.Easy s.mesoWidth src 0 (fun e : σ => e.map Prod.fst) :=
    easy_env_iff.mpr ⟨self.self.fst, fun i => (self.nbr i).fst.fst.prod (self.nbr i).snd⟩
  have second : ((Codec.fin s.mesoNames).prod P.sep.codec).env.Easy s.mesoWidth src 0
      (fun e : σ => e.map fun p => (P.name p.1,p.2)) :=
    easy_env_iff.mpr ⟨(hn self.self.fst).prod self.self.snd, fun i =>
      ((hn (self.nbr i).fst.fst).prod (self.nbr i).fst.snd).prod (self.nbr i).snd⟩
  have t := (h.test.comp first).and (P.sep.test_easy.comp second)
  exact (((h.row_fast.prod P.sep.fast).env).subtype t).mono (by
    simp only [Nat.mul_zero, Nat.zero_add]; exact diag_bound s rfl)

private theorem ticket_easy {σ : Type} {S : Signals σ} {b : σ → Bool} {a : σ → s.pid × Bool}
    (hb : Bit s.mesoWidth S s.loomBudget b) (ha : (Soup.inputCodec s).Easy s.mesoWidth S
      s.loomBudget a)
    (v : Bool → ℤ) (hv : ∀ i, (v i).natAbs ≤ 1) :
    (bool.prod (Soup.inputCodec s)).Emits s.mesoWidth S (s.loomBudget+1+(s.loomBudget+1)) (fun x =>
      ticket (v (b x)) (a x)) := by
  have key (p : Bool) : (bool.prod (Soup.inputCodec s)).Easy s.mesoWidth S (s.loomBudget+1)
      (fun x => (p,a x)) :=
    Easy.prod (.const _) (ha.mono (Nat.le_succ _))
  have bound (i) : (v i).natAbs ≤
      2^(s.loomBudget+1) := (hv i).trans (Nat.one_le_pow _ _ (by decide))
  exact Emits.add
    (.single (key true) (fun i => hb.map (fun j => (v j).testBit i))
      (fun x => bound _) (Nat.zero_lt_succ _))
    (.single (key false) (fun i => hb.map (fun j => (-v j).testBit i))
      (fun x => by simpa using bound (b x)) (Nat.zero_lt_succ _))

private theorem tiny_fast (h : L.Fast row) : (tiny L.D).Fast s.mesoWidth s.loomBudget := by
  have len : (tiny L.D).len ≤ s.B 1 := by
    rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
    exact h.dim.trans Nat.lt_two_pow_self.le
  exact (fast_short (len.trans ((show s.B 1 ≤ s.mesoWidth from diag_bound s rfl).trans
    (le_max_right ..)))).mono (by haveI := diag_hint s len; exact diag_bound s rfl)

private theorem fastA (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy s.mesoWidth S 0 f →
      (Codec.fin s.mesoNames).Easy s.mesoWidth S 0 (fun i => P.name (f i))) :
    P.soup.FastA := by
  let color := row.prod P.sep.codec
  let dart := color.prod port
  let rowC := color.env.subtype P.good
  let coord := (bool.prod (Soup.inputCodec s)).sum ((tiny L.D).sum (dart.prod dart))
  have rk : row.len * 0 + s.loomBudget ≤ s.loomBudget := by rw [Nat.mul_zero, Nat.zero_add]
  have kc : s.loomBudget ≤ s.B (10^200) := diag_bound s rfl
  have input : rowC.Easy s.mesoWidth rowC.src 0 id := .id _
  have self : color.env.Easy s.mesoWidth rowC.src 0 (fun r : P.Row => r.val) := input.val
  have base : row.Easy s.mesoWidth rowC.src 0 P.base := self.self.fst
  refine ⟨{
    row := rowC
    key := Codec.fin s.mesoNames
    coord := coord
    row_fast := row_fast h P hn
    key_fast := ?_
    coord_fast := ?_
    key_easy := (P.sep.key_easy.comp self.self.snd).mono (by
      rw [Nat.mul_zero, Nat.zero_add]; exact diag_bound s rfl)
    threshold_easy := .const false
    weight_easy := (h.weight.comp base).mono (rk.trans kc)
    exp_small := fun r => (h.exp_small _).trans (Nat.pow_le_pow_right (by decide) kc)
    exp_easy := (h.exp.comp base).mono (rk.trans kc)
    charge_emits := ?_
    ext_emits := ?_
  }⟩
  · have clog : Nat.clog 2 s.mesoNames ≤ s.loomBudget :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl
    exact (fast_fin _).mono (by haveI := diag_hint s clog; exact diag_bound s rfl)
  · have r : (bool.prod (Soup.inputCodec s)).Fast s.mesoWidth s.loomBudget :=
      (fast_bool.prod ((fast_word _).prod fast_bool)).mono (by
        rw [Nat.card_fin]
        exact diag_bound s rfl)
    have d := (h.row_fast.prod P.sep.fast).prod fast_port
    exact (r.sum ((tiny_fast h).sum (d.prod d))).mono (diag_bound s rfl)
  · let := Fintype.ofFinite L.D
    have m := ticket_easy ((h.mark.comp base).mono rk) ((h.label.comp base).mono rk)
      (fun b => if b then 1 else 0) (by decide)
    have c : (tiny L.D).Emits s.mesoWidth rowC.src s.loomBudget (fun r => L.charge (P.base r)) :=
      Emits.dense (fun d => ((h.charge d).comp base).mono rk)
        (fun r d => h.charge_small _ _) (by
          rw [← Nat.card_eq_fintype_card]
          haveI := diag_hint s h.dim
          exact diag_bound s rfl)
    have p (i) : (dart.prod dart).Easy s.mesoWidth rowC.src 1 (fun r => P.sock r i) :=
      ((self.self.prod (.const i)).prod (self.nbr i)).mono (by decide)
    exact (m.sumElim (c.sumElim (emits_socketCharge p le_rfl))).mono (diag_bound s rfl)
  · exact ((ticket_easy (.const true) (.id _) (fun _ => -1) (by decide)).inl _).mono
      (diag_bound s rfl)

theorem exists_soup [HasMeso] (h : L.Fast row) (hr : L.Regular) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, A.val x = L.val x := by
  have hm : 2^row.len ≤ s.mesoNames := Nat.pow_le_pow_right (by decide) h.row_fast.len_le
  obtain ⟨sep⟩ := HasMeso.scheme s
  let P : L.CutParams := ⟨sep, row.embedFin hm⟩
  exact ⟨P.soup, P.smallA hr h.dim, fastA h P ((easy_embedFin_iff hm).mpr), P.soup_val hr⟩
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
structure Small (B : Bus s) : Prop where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^(s.B 200)
  charge (r : B.kit.R) (d : B.D) : |B.kit.charge r d| ≤ 2^(s.B 1)
  slope (d : B.D) : |B.gate.slope d| ≤ 1
  limit (d : B.D) : |B.gate.limit d| ≤ s.D

variable {B : Bus s}
abbrev recordCodec (B : Bus s) : Codec B.Record := s.headerCodec.prod (tiny _)

namespace Small
theorem tile_len (h : B.Small) : (tiny B.kit.R).len ≤ s.B 200 := by
  rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
  exact h.rows

theorem narrow (h : B.Small) : (tiny B.kit.R).len ≤ max 4 s.mesoWidth :=
  le_trans (by haveI := diag_hint s h.tile_len; exact diag_bound s rfl) (le_max_right _ s.mesoWidth)

variable {σ : Type} {S : Signals σ}
theorem preamble (h : B.Small) {r : σ → B.Record} (hr : B.recordCodec.Easy s.mesoWidth S 0 r) :
    Test s.mesoWidth S (s.B (10^9)) (fun x => B.Preamble (r x)) := by
  have first (a) : Bit s.mesoWidth S 0 (fun x => s.headerBit (r x).1 a) := hr.fst _
  let check (a) := (hr.snd.gate_test h.narrow (fun t => B.kit.terminal t = some (s.early a))).imp
    ((hr.snd.gate h.narrow B.kit.bit).eq (first a))
  have hl : s.headerLen ≤ 3*s.L+3 := s.header_len
  exact (Test.all check).mono (by
    rw [Nat.card_fin, Nat.mul_zero]
    haveI := diag_hint s hl; exact diag_bound s rfl)

theorem link (h : B.Small) {d d' : σ → Dart B.Record}
    (hd : (B.recordCodec.prod port).Easy s.mesoWidth S 0 d)
    (hd' : (B.recordCodec.prod port).Easy s.mesoWidth S 0 d') :
    Test s.mesoWidth S (s.B (10^10)) (fun x => B.Linked (d x) (d' x)) := by
  have tiles := (hd.fst.snd.prod hd.snd).prod (hd'.fst.snd.prod hd'.snd)
  have hr := hd.fst.fst
  have hr' := hd'.fst.fst
  have gate (p : Dart B.kit.R × Dart B.kit.R → Prop) :
      Test s.mesoWidth S 1 (fun x => p (B.forget (d x), B.forget (d' x))) :=
    (tiles.gate_test (by
      apply le_trans _ (le_max_right _ _)
      simp only [len_prod, len_port]
      change (tiny B.kit.R).len + 2 + ((tiny B.kit.R).len + 2) ≤ s.mesoWidth
      haveI := diag_hint s h.tile_len; exact diag_bound s rfl) p).mono (by simp)
  have outer (i) :=
    (gate (fun a => B.Bridge a.1 a.2 i)).and
      ((hr'.fst.eq (s.easy_neighbor hr.fst i)).and (hr'.snd.snd.eq hr.snd.snd))
  have inner := (gate (fun a => B.Internal a.1 a.2)).and (hr'.eq hr)
  exact (inner.or (Test.ex outer)).mono (by
    rw [Nat.card_fin]
    haveI := diag_hint s s.pid_len.le
    haveI := diag_hint s s.pin_len
    haveI := diag_hint s s.header_len
    exact diag_bound s rfl)

theorem test (h : B.Small) : Test s.mesoWidth B.recordCodec.env.src s.loomBudget B.loom.test := by
  have hr : B.recordCodec.env.Easy s.mesoWidth B.recordCodec.env.src 0 id := .id _
  exact ((h.preamble hr.self).and
    (Test.all fun i => h.link (hr.self.prod (.const i)) (hr.nbr i))).mono (by
      rw [Nat.card_fin]; exact diag_bound s rfl)

theorem pin_bound (i : s.Pin) : (i.1.val : ℤ).natAbs ≤ s.D := by
  simpa using Nat.le_of_lt_succ i.1.isLt

theorem step_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.gate.slope d * s.shift i).natAbs ≤ s.D := by
  rw [Int.natAbs_mul, Scale.shift, Int.natAbs_neg]
  have h₁ : (B.gate.slope d).natAbs ≤ 1 := by
    apply Int.ofNat_le.mp; simpa using h.slope d
  exact (Nat.mul_le_mul h₁ (pin_bound i)).trans_eq (Nat.one_mul _)

theorem offset_bound (h : B.Small) (i : s.Pin) (d : B.D) : (B.offset i d).natAbs ≤ s.D + s.D := by
  have h₂ : (B.gate.limit d).natAbs ≤ s.D := by
    apply Int.ofNat_le.mp; simpa using h.limit d
  exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (h.step_bound i d) h₂)

theorem charge_tile (h : B.Small) (t : B.kit.R) (d : B.D) :
    (B.kit.charge t d).natAbs ≤ 2^(s.B 1) := by
  have : ((B.kit.charge t d).natAbs : ℤ) ≤ ((2^(s.B 1) : ℕ) : ℤ) := by simpa using h.charge t d
  exact Int.ofNat_le.mp this

theorem exp_bound (h : B.Small) (r : B.Record) : (B.loom.exp r).natAbs ≤ 2^s.B (10^9) := by
  have hs : (B.bonus s.shift r).natAbs ≤ s.D := by
    rw [bonus]
    split
    · grind [Scale.shift, Int.natAbs_neg, pin_bound]
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add hs (h.charge_tile ..)).trans (diag_bound s rfl))

theorem charge_bound (h : B.Small) (r : B.Record) (d : B.D) :
    (B.loom.charge r d).natAbs ≤ 2^s.B (10^9) := by
  have hs : (B.bonus B.offset r d).natAbs ≤ s.D+s.D := by
    rw [bonus]
    split
    · exact h.offset_bound ..
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add (h.charge_tile ..) hs).trans (diag_bound s rfl))

theorem fast (h : B.Small) : B.loom.Fast B.recordCodec := by
  let src := B.recordCodec.src
  have r : B.recordCodec.Easy s.mesoWidth src 0 id := .id _
  have mark : Bit s.mesoWidth src 1 (fun t => B.marked t.2) :=
    (r.snd.gate h.narrow B.marked).mono (by rw [Nat.mul_zero])
  have anchor : Test s.mesoWidth src (s.B (10^9)) (fun t => B.marked t.2 ∧ t.1.1 = s.origin) :=
    (mark.test.and (r.fst.fst.eq_const s.origin)).mono (by
      rw [s.pid_len]
      exact diag_bound s rfl)
  have shift : Digits s.mesoWidth src (s.B (10^10)) (fun t => s.shift t.1.2.2) :=
    (r.fst.snd.snd.fst.fin_val.cast.neg (s.B (10^9))
      (fun _ => (pin_bound _).trans (diag_bound s rfl))).mono (diag_bound s rfl)
  have offset (d : B.D) : Digits s.mesoWidth src (s.B (10^12)) (fun t => B.offset t.1.2.2 d) := by
    have a : Digits s.mesoWidth src 0 (fun _ => B.gate.slope d) := .const _
    have b : Digits s.mesoWidth src 0 (fun _ => B.gate.limit d) := .const _
    have c := a.mul shift (s.B (10^9)) (fun _ => (h.step_bound _ d).trans (diag_bound s rfl))
    exact (c.sub b (s.B (10^9)) (fun _ => (h.offset_bound _ d).trans (diag_bound s rfl))).mono (by
      exact diag_bound s rfl)
  have zero : Digits s.mesoWidth src 0 (fun _ => 0) := .const _
  have tile (d : B.D) : Digits s.mesoWidth src 1 (fun t => B.kit.charge t.2 d) :=
    (r.snd.gate_digits h.narrow (fun v => B.kit.charge v d)).mono (by rw [Nat.mul_zero])
  have le : 2^s.B (10^9) ≤ 2^s.loomBudget := diag_bound s rfl
  refine {
    dim := h.dim
    row_fast := (s.fast_headerCodec.prod (fast_short h.narrow)).mono
      (by haveI := diag_hint s h.tile_len; exact diag_bound s rfl)
    test := h.test
    mark := mark.mono (s.B_pos _)
    label := (r.fst.fst.prod r.fst.snd.fst).mono (Nat.zero_le _)
    weight := (r.snd.gate_digits h.narrow B.kit.wt).mono (by
      rw [Nat.mul_zero]; exact diag_bound s rfl)
    exp := ((Digits.ite anchor shift zero).add (tile B.gate.τ) (s.B (10^9)) h.exp_bound).mono (by
      exact diag_bound s rfl)
    exp_small := fun t => (h.exp_bound t).trans le
    charge := fun d => ?_
    charge_small := fun t d => (h.charge_bound t d).trans le
  }
  have bonus : Digits s.mesoWidth src (s.B (10^9)+s.B (10^12)+0+1) (fun t =>
      B.bonus B.offset t d) :=
    (Digits.ite anchor (offset d) zero).congr (by intro t; rw [Bus.bonus]; split <;> rfl)
  exact ((tile d).add bonus (s.B (10^9)) (fun t => h.charge_bound t d)).mono (diag_bound s rfl)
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
abbrev p := (10:ℕ)^1300
abbrev z := peak + 10^10
theorem arity_bound (s : Scale) : s.arity ≤ s.B z := by
  haveI := diag_hint s s.header_len
  exact diag_bound s rfl
theorem total (s : Scale) : ∑ _ : s.pid, s.arity ≤ s.N * s.B z := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    show Fintype.card s.pid = s.N by simp [Scale.pid, Scale.N]]
  exact Nat.mul_le_mul_left _ (arity_bound s)

theorem calls (s : Scale) : Fintype.card s.Call ≤ 2^(s.N * s.B z) := by
  have h := Fintype.card_le_of_injective _ (s.query_inj (fun _ => false))
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul] at h
  rw [mul_comm s.arity] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (arity_bound s)))

abbrev Comp (slab : Slab s.arity) := Grammar.Compression s z 100 (fun _ : Unit => slab)

variable {slab : Slab s.arity} (c : Comp slab)
abbrev bus : Bus s where
  D := c.D
  kit := c.kit ()
  gate := c.costGate

theorem small : (bus c).Small :=
  ⟨c.dim, (c.tiny _).records, (c.tiny _).charge, c.slope, c.limit⟩
theorem bounded : (bus c).Bounded := by
  intro x t ht
  obtain ⟨size,lo,hi⟩ := c.bounds _ (total s) _ _ (s.shift_nonpos t.1.1) t.2 ht
  exact ⟨size.trans (diag_bound s rfl), lo, hi⟩

def Works (slab : Slab s.arity) (F : Host s) : Prop := ∀ u, slab.value (s.ask u) = F.run u
theorem sum_host {F : Host s} (h : Works slab F) (x : s.Input) :
    F.val x = ∑ a : s.Call, (2 : ℝ) ^ s.shift a.1 *
      ((∏ p, slab.value (s.query x a p) : ℤ) : ℝ) := by
  unfold Works at h
  rw [Fintype.sum_prod_type]
  simp only [Host.val, Host.pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum,
    Scale.query, h]
  rfl

theorem near [SparseGenus] {F : Host s} (h : Works slab F) (x : s.Input) :
    Near (1/4) (F.val x) ((bus c).loom.val x) := by
  rw [sum_host h x, (bus c).loom_val (bounded c) (bus c).correct,
    show (1/4 : ℝ) = err 2 by norm_num [err]]
  exact Near.sum_budget
    (fun a _ => c.near _ (total s) (s.query x a) _ (s.shift_nonpos a.1))
    (by rw [Finset.card_univ]; exact calls s)
    (by exact diag_bound s rfl)

theorem ask_easy (w k : ℕ) : (Codec.word (Fin s.arity)).Easy w s.invocCodec.src k s.ask := by
  have hr : s.invocCodec.Easy w s.invocCodec.src k id := .id _
  intro t
  change Bit _ _ _ (fun u => s.ask u t)
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  · simp_rw [s.ask_early]
    exact hr.fst _
  · simp_rw [s.ask_cable]
    exact hr.snd.apply i j

theorem host_slab {F : Host s} (h : F.Fast) :
    ∃ a : Slab s.arity, a.Small (s.B p) (s.B 100) ∧ Works a F := by
  obtain ⟨a,hs,hv⟩ := (s.fast_invocCodec.mono (diag_bound s rfl)).slab
    (ask_easy _ _) h.digits (fun _ => h.bound ..)
  refine ⟨a, hs.mono (by
    haveI := diag_hint s (arity_bound s)
    exact diag_bound s rfl) (diag_bound s rfl), fun u => ?_⟩
  simp [hv, finsum_eq_sum_of_fintype, s.ask_inj.eq_iff]
end PhaseA

open PhaseA in
public theorem CompressionImpliesPhaseA.assemblyStep [SparseGenus] [HasMeso] :
    CompressionImpliesPhaseA := by
  intro compress
  obtain ⟨T,h⟩ := compress p z 100 le_rfl
  use T
  intro s hs F hf
  obtain ⟨a,small_a,ha⟩ := host_slab hf
  have pos : 0 < s.arity := (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)
  obtain ⟨c⟩ : Nonempty (Comp a) := h s hs _ (fun _ => pos) (fun _ => small_a)
  obtain ⟨A,sa,fa,v⟩ := Loom.exists_soup ((small c).fast) ((bus c).regular (bus c).correct)
  exact ⟨A,sa,fa,fun x => by rw [v]; exact near c ha x⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
