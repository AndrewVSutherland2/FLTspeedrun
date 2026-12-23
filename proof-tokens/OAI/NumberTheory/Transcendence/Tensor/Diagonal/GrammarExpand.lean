-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarReset

/-!
# The catalog for a compression round

Let the width parameter be `w`, and write `W = 2*w` for the patch width.

* Parts touching a terminal or having any positive temperature are left
  geometrically alone. They cool by one degree, with zero exponent increment.
* All others use the patch expansion. Deposit heat on the alternatives
  near either extreme of the exponent window. The logarithmic state
  count at temperature `h` stays within a bound linear in `(h+1)*w`.
* Introduce four new charges: volume before replacement, negative previous
  exponent coordinate, scaled low count, and new exponent. On accepted inputs
  of bounded volume the new gate then implements exactly the `Clip` filter.
* The volume accounting ensures shrinkage, to be applied when the high and
  low tails are sparse.

Here we set this up and check all the local bounds. Global (bundle) estimates
are handled separately.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
open CutDeck
/-- Fixed parameters across all rounds. `K` is both part cap
and maximal temperature. `a` is the targeted volume shrink factor.
`M` comes from the patch rule. -/
structure Params where
  a : ℕ
  K : ℕ
  «M» : ℕ
  apos : OVal a
  kpos : OVal K

/-- Patch width. -/
def patchBits «w» := 2*«w»

namespace Params
variable (p : Params)
/-- Cut parameter. -/
def rate := 12*p.a

/-- Volume contribution of a record will be `q` to the power of its temperature. -/
def q := 4*p.a*p.K

/-- Damage allowance for a high or low alternative. -/
def damage := 48*p.a*p.K * p.q^p.K

/-- Density denominator for each exceptional tail. -/
def «B» := 2*p.damage

/-- Wide state-count and message budget multiplier. -/
def «F» := 1000*u p.K

/-- Factor cost multiplier including slack for unions over configurations
and boundary data. -/
def «C» := p.F*M 12 p.K + p.F + 4

/-- Low patch window. -/
def L := max M M 8 p.B  B p.C 2 <| u M 2 p.M

/-- High patch window. -/
def H := 2*p.B*p.L

/-- Common wide bit bound. -/
def bits «w» := p.F * patchBits «w»
theorem qpos : OVal p.q := Nat.mul_pos G Nat.mul_pos (by decide) p.apos p.kpos
theorem bpos : OVal p.B :=
  Nat.mul_pos (by decide) <| Nat.mul_pos
    G Nat.mul_pos G Nat.mul_pos (by decide) p.apos p.kpos
    <| Nat.pow_pos p.qpos

theorem rate_pos : OVal p.rate := Nat.mul_pos (by decide) p.apos
theorem ML : 2*p.M < p.L := Nat.lt_of_succ_le <| le_max_right ..
theorem lpos : OVal p.L := Nat.zero_le _ |>.trans_lt p.ML
theorem LH : p.L ≤ p.H := Nat.le_mul_of_pos_left _ <| Nat.mul_pos (by decide) p.bpos
variable («w» : ℕ) (e : ℤ)
def low :=
  if 2*e ≤ -p.L * patchBits «w» then 1 else 0
def high :=
  if 2*p.B*p.L*patchBits «w» ≤ e then 1 else 0

end Params

/-! ## Gate extension -/

variable {D}
/-- Limits and slopes bounded; exponent coordinate always clips positive exponents. -/
structure GateOK («G» : CostGate D) («S» : ℕ)  where
  slope d : |G.slope d| ≤ 1
  limit d : |G.limit d| ≤ «S»
  top : G.slope G.τ = 1
  zero : G.limit G.τ = 0

theorem GateOK.nonpos {«G» «S» } (h: GateOK «G» «S») {j } {q: D → ℤ} : G.Accept j q → G.exponent j q
    ≤ 0 :=
  by
  intro ha
  rw [CostGate.exponent, add_comm]
  simpa [h.top, h.zero] using ha G.τ

/-- New coordinates in order are volume, negated old exponent,
low-tail charge and current exponent. -/
abbrev Extended (D : Type) := D ⊕ Fin 4
theorem extended_card [Finite D] : Nat.card F Extended D = Nat.card D + 4 := by
  simp

def four (old : D → ℤ) (v n l e : ℤ) : Extended D → ℤ := Sum.elim old ![v,n,l,e]
theorem four_bound {A } {old : D → ℤ} {v n l e } : (Q d |old d| ≤ A) → |v| ≤ A → |n| ≤ A → |l|
    ≤ A → |e| ≤ A → Q d |four old v n l e d| ≤ A :=
  by
  intro h hv hn hl he
  simp [four, Sum.forall, Fin.forall_fin_succ, h, hv, hn, hl, he]

namespace Params
variable (p : Params)
def gate («w» N : ℕ) («G» : CostGate D) : CostGate <| Extended D := ⟨four G.slope 0 (-1) 0 1,
    four G.limit N M M p.L F patchBits «w» N N 0,
    .inr 3⟩

def tariff «w» («G» : CostGate D) old (m : ℕ) e :=
  four old m (-old G.τ) M p.B G p.low «w» e <| old G.τ + e

/-- Budget paid for exponent depth in this round. -/
def depth «w» N := 2*p.L * patchBits «w» * N
theorem gate_ok {«w» N «S»} {«G»: CostGate D}: GateOK «G» «S» → OVal «w» → p.depth «w» N ≤ «S» →
    GateOK
    W p.gate «w» N «G» «S» :=
  by
  intro h hw hd
  have hL  :=
    le_trans (Nat.mul_le_mul_right _ <| Nat.mul_le_mul_right _
      <| Nat.le_mul_of_pos_left _ <| by decide) hd
  have hN  :=
    X Nat.le_mul_of_pos_left _ G Nat.mul_pos p.lpos G Nat.mul_pos (by decide) hw trans hL
  refine ⟨four_bound h.slope (by simp) (by simp) (by simp) <| by simp,
    four_bound h.limit (by simpa) J (by simpa) <| by simp, rfl, rfl⟩
  grind

section
variable {I : Type} [Fintype I] («w» N «G» j)
  (old : I → D → ℤ) (m : I → ℕ) (e : I → ℤ)

theorem exponent_sum :
    (p.gate «w» N «G»).exponent j (S i p.tariff «w» «G» F old i F m i F e i) =
      G.exponent j (S i old i) + S i e i := by
  simp [CostGate.exponent, gate, tariff, four, Finset.sum_add_distrib, add_assoc]

theorem sum_low : S i p.low «w» F e i =
    Finset.card {i | 2*e i ≤ -p.L * patchBits «w»} := by simp [low]
theorem sum_high : S i p.high «w» F e i =
    Finset.card {i | 2*p.B*p.L*patchBits «w» ≤ e i} := by simp [high]
theorem accept_sum :
    (p.gate «w» N «G»).Accept j (S i p.tariff «w» «G» F old i F m i F e i) ↔
    G.Accept j (S i old i) ∧ S i m i ≤ N ∧
      Clip p.B p.L F patchBits «w» N (G.exponent j <| S i old i) e := by
  rw [CostGate.Accept, Sum.forall]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Finset.sum_apply, gate, tariff,
    four, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_succ, zero_mul, add_zero, one_mul,
    Finset.sum_neg_distrib, Finset.sum_add_distrib,  Finset.mul_sum,
    CostGate.Accept, Clip, CostGate.exponent, ← sum_low]
  simp only [neg_mul, one_mul, ← Nat.cast_sum, ← Nat.cast_mul, Int.ofNat_le]
  grind
end

/-! ## Single-window bounds -/

variable {b} {U : CutDeck b D p.rate p.K} {«w» «Z» n}
section
variable (d : U.Desc)
/-- Estimate on the volume coming from one part. -/
def allowance («w» : ℕ) (e : ℤ)  :=
  d.mass p.q + 4*p.a*p.K*d.terms + p.rate*d.k +
    p.damage * (p.low «w» e + p.high «w» e)

structure AltBounds «w» {d : U.Desc} (a : Alt d)  where
  lower : -p.L * patchBits «w» ≤ a.e
  upper : a.e ≤ B p.H p.M * patchBits «w»
  size : a.size ≤ 12 * d.size
  heat v : a.heat v ≤ p.K
  small v : a.rule v |>.Small <| p.bits «w»
  states v :
    Nat.card V a.rule v state ≤ eK  M M 1000 u F a.heat v F patchBits «w»
  shrink : 4*p.a * a.mass p.q ≤ p.allowance d «w» a.e

theorem wide (h : Ready U «w» «Z» n) r : U.rule r |>.Small <| p.bits «w» :=
  h.small r |>.mono <| Nat.mul_le_mul_right _
    <| Nat.le_mul_of_pos_left _ <| by decide

def cooled (d : U.Desc) : Alt d where
  «W» := d.W
  subs := .refl
  bit v := U.bit _
  roots := by rw [Knit.roots, ← d.tab_row, Multiset.map_tab, funext d.layout.term]
  exposes x := by rw [← d.tab_row, Knit.exposes_tab, funext d.layout.term]
  heat v := U.heat F d.row v - 1
  rule := d.rule
  cheap v := U.cheap _
  e := 0

theorem mass_le (g : d.W.V → ℕ) {«k» } (h : Q v g v ≤ «k») :
    (Multiset.tab (p.q ^ g ·)).sum ≤ p.K * p.q^«k» := by
  let := Fintype.ofFinite d.W.V
  apply (Finset.sum_le_sum μ v _ Nat.pow_le_pow_right p.qpos <| h v).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, d.card]
  exact Nat.mul_le_mul_right _ d.small
end

theorem cooled_bounds (h : Ready U «w» «Z» n) d
    (hf : OVal d.terms ∨ E v OVal U.heat F d.row v) :
    p.AltBounds «w» <| cooled p d where
  lower := by simp; exact neg_nonpos.mpr <| by positivity
  upper := by positivity
  size := d.card.trans_le <| Nat.le_mul_of_pos_left _ <| by decide
  heat v := Nat.sub_le .. |>.trans <| h.heat _
  small v := p.wide h _
  states v := by
    refine h.states _ |>.trans <| Nat.pow_le_pow_right (by decide)
      <| Nat.mul_le_mul J <| Nat.le_mul_of_pos_left _ <| by decide
    change U.heat _ + 1 ≤ 1000 * u C F U.heat _ 1
    omega
  shrink := (by
    let := Fintype.ofFinite d.W.V
    let g v := U.heat <| d.row v
    obtain ⟨v,hv,hmax⟩ := Finset.univ.exists_max_image g Finset.univ_nonempty
    apply (Nat.mul_le_mul_left _ <| mass_le p d _
      ν «u» Nat.sub_le_sub_right G hmax «u» F Finset.mem_univ _ 1).trans
    rw [← mul_assoc]
    by_cases h : g v = 0
    rw [h, pow_zero, mul_one]
    exact (Nat.le_mul_of_pos_right _ <| hf.resolve_right <| by
      rintro ⟨«u»,hu⟩
      exact V hu.trans_le G hmax «u» F Finset.mem_univ _ ne h.symm).trans <| Nat.le_add_left ..
    change p.q * _ ≤ _
    rw [← pow_succ', Nat.sub_add_cancel <| Nat.pos_of_ne_zero h]
    apply le_trans _ <| Nat.le_add_right ..
    rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab]
    exact Finset.single_le_sum (f := (p.q ^ g ·)) (μ _ _ Nat.zero_le _) hv : 4*p.a *
        X cooled p d mass p.q ≤ d.mass p.q + 4*p.a*p.K*d.terms).trans <| by unfold allowance; omega

section
variable (d : U.Desc) (hd)
  (t : Patch.Piece d.k) (ht : t.Bounds p.K p.M p.L p.H F patchBits «w»)

def fresh : Alt d where
  «W»:= .«mk» t.V inferInstance ⟨t.leg ⟨0,d.k_pos hd⟩ |>.1⟩ t.G t.preconn t.leg t.inj t.fixed
      (k none) (by simp) <| by simp
  subs := .replace _ F d.terms_zero.mp hd (k rfl) d.layout.lift t.disk
  bit _ := false
  roots := by
    rw [Knit.roots, ← d.tab_row, Multiset.map_tab, ← funext d.layout.term,
      funext <| d.terms_zero.mp hd]
    simp
  exposes x := by simp [← d.tab_row, Knit.exposes_tab, ← d.layout.term, d.terms_zero.mp hd]
  heat _ := if p.low «w» t.e + p.high «w» t.e = 0 then 0 else p.K
  rule := t.rule
  cheap v := ht.wide v |>.wt
  e := t.e

theorem mild {e } : p.low «w» e + p.high «w» e = 0 → (-p.L+p.M) * patchBits «w» < e ∧ e < p.H
    * patchBits «w» :=
  by
  intro h
  simp [low, high] at h
  have hL  := by
    exact_mod_cast Nat.mul_le_mul_right F patchBits «w» p.ML.le
  simp_all [H]
  linarith

theorem fresh_size : Nat.card t.V ≤ 12 * d.size := by
  have := t.size
  have := d.k_le
  omega

theorem fresh_bounds : p.AltBounds «w» <| fresh p d hd t ht where
  lower := ht.lower
  upper := ht.upper
  size := fresh_size ..
  heat v := by dsimp  [fresh]; split <;> omega
  small v := ht.wide v
  states v := by
    change Nat.card _ ≤ eK  M M 1000 u (if _ then _ else _) F patchBits «w»
    split
    rename_i h
    let localVal := p.mild h
    exact ht.narrow localVal.1 localVal.2 v |>.card
    exact ht.wide v |>.card
  shrink := by
    unfold allowance Alt.mass
    dsimp  [fresh]
    let := Fintype.ofFinite t.V
    rw [Multiset.sum_tab, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, smul_eq_mul]
    split
    rw [pow_zero, mul_one]
    apply le_trans <| Nat.mul_le_mul_left _ t.size
    unfold rate; ring
    omega
    rename_i he
    apply le_trans _ <| Nat.le_add_left ..
    apply le_trans _ <| Nat.le_mul_of_pos_right p.damage <| Nat.pos_of_ne_zero he
    apply (Nat.mul_le_mul_left _ <| Nat.mul_le_mul_right _ <| fresh_size .. |>.trans <|
      Nat.mul_le_mul_left _ d.small).trans
    apply le_of_eq
    unfold damage; ring
end

/-! ## Catalog assembly -/

def CanPatch «w» := Patch.CanExpand p.K p.M p.L p.H <| patchBits «w»

/-- Conditions relating an old deck, its catalog, and the gate. -/
structure Correct «w» «Z» n «G» (A : U.Catalog _)  where
  ready : Ready U «w» «Z» n
  count d : A.count d ≤ eK  M 2 F patchBits «w»
  alt d (i : A.J d) : p.AltBounds «w» <| A.alt d i
  exact_expansion d y :
    d.value y = ∑ i : A.J d, T 2 ℝ ^ X A.alt d i e * X A.alt d i value y
  charge d (i : A.J d) :
    A.charge d i = p.tariff «w» «G» d.cost F d.mass p.q X A.alt d i e

theorem catalog (h : Ready U «w» «Z» n) (patch : p.CanPatch «w») «G» :
    ∃ A : U.Catalog _, p.Correct «w» «Z» n «G» A := by
  have auxLemma (h : Ready U «w» «Z» n) (patch : p.CanPatch «w») (d : U.Desc) :
    ∃ (c : ℕ) (a : Fin c → Alt d), c ≤ eK  M 2 F patchBits «w» ∧
      (Q i p.AltBounds «w» <| a i) ∧
      Q y d.value y = S i T 2 ℝ ^ V a i e * V a i value y
  by_cases hf : OVal d.terms ∨ E v OVal U.heat F d.row v
  use 1, k cooled .., Nat.one_le_pow _ _ <| by decide, k cooled_bounds p h d hf
  intro y
  change _ = S _i T 2 ℝ ^ 0 * d.value y
  simp
  push Not at hf
  have hd : d.terms = 0
  omega
  have hc v  :=
    h.clean F d.row v <| by have := hf.2 v; omega
  obtain ⟨c,t,hc,ht,he⟩ := patch F d.card.trans_le d.small
    d.W.G d.rule hc F d.k_pos hd d.W.stub d.W.inj d.W.fixed
  use c, (fresh p d hd _ <| ht ·), hc, ν i fresh_bounds .., he
  choose c a hc ha he using auxLemma h patch
  use .«mk» c a μ d i p.tariff «w» «G» d.cost F d.mass p.q X a d i e, h, hc, ha, he, μ _ _ rfl

/-! ## Updating local invariants -/

/-- Enough charge headroom on the old side to cleanly state the update. -/
def buffer «w» := p.K*p.q^p.K + p.B + B p.H p.M*patchBits «w»

namespace Correct
variable {p «G»} {A : U.Catalog F Extended D}
    (h : p.Correct «w» «Z» n «G» A)
include h

omit h in
theorem full_records {«E» } {L : Deck b «E»} {t m «k» } : Nat.card L.R ≤ m → (Q r L.heat r ≤ t →
    Nat.card V L.rule r state ≤ «k») → Nat.card {r // L.full.heat r ≤ t} ≤ m*«k» :=
  by
  intro hc hs
  let localVal := (r : {r // L.heat r ≤ t}) × V L.rule r.1 state
  let f (r : {r // L.full.heat r ≤ t}) :
      localVal := ⟨mk r.1.1 r.2,r.1.2⟩
  let g (s : localVal) : L.full.R := mk s.1.1 s.2
  apply (Nat.card_le_card_of_injective f names _ _ h Subtype.ext <| congrArg g h).trans
  exact card_semidirect
    (Nat.card_le_card_of_injective _ Subtype.val_injective |>.trans hc)
    ν r hs _ r.2

theorem charge_bound (hz : p.buffer «w» ≤ «Z») d (i : A.J d) f :
    |A.charge d i f| ≤ B p.K 2*«Z» := by
  have auxLemma (d : U.Desc) f : |d.cost f| ≤ p.K*«Z»
  let := Fintype.ofFinite d.W.V
  rw [Desc.cost, Knit.cost, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  apply Finset.abs_sum_le_sum_abs .. |>.trans
  calc
    _ ≤ S _v T «Z» ℤ := Finset.sum_le_sum μ _ _ h.ready.charge ..
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, d.card]
      exact_mod_cast Nat.mul_le_mul_right «Z» d.small
  unfold buffer at hz
  rw [h.charge, add_mul]
  have hn : Z p.K * «Z»
  positivity
  apply four_bound ν f by
    apply auxLemma .. |>.trans
    omega
  simp
  have : d.mass p.q ≤ p.K * p.q^p.K
  rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab]
  exact mass_le p d _ k h.ready.heat _
  omega
  simpa  using auxLemma .. |>.trans <| by omega
  simp
  have  := by
    exact_mod_cast Nat.mul_le_mul_left p.B (by unfold low; split <;> simp : p.low «w»
        X A.alt d i e ≤ 1) |>.trans
      V Nat.mul_one _ le
  omega
  exact abs_add_le .. |>.trans <| add_le_add Res auxLemma <| (by
  have hZ : B p.H p.M*patchBits «w» ≤ «Z»
  omega
  refine abs_le.mpr mk G le_trans J (h.alt ..).lower h.alt .. |>.upper.trans J
  simp
  exact_mod_cast X Nat.mul_le_mul_right _ F p.LH.trans Res Nat.le_add_right trans hZ
  exact_mod_cast hZ : |(A.alt ..).e| ≤ «Z»).trans <| by omega

theorem well [HasOpenLift] (hw : 12*p.K ≤ «w») (hz : p.buffer «w» ≤ «Z») :
    Well A.output.full p.K M 4096 «w» M B p.K 2 «Z» <| 12*n where
  size c := by simpa using (by
    obtain ⟨«P»⟩ := exhibit _
    obtain ⟨j,hj⟩ := A.surj «P» F A.output.proj.cfg c rfl
    calc
      _ = S i (A.alt ..).size :=
        congrArg (·.rows.card) hj.symm |>.trans <| A.size ..
      _ ≤ S i 12 * V P.d i size := Finset.sum_le_sum μ i _ h.alt .. |>.size
      _ ≤ _ := by simpa only [← Finset.mul_sum, P.size] using Nat.mul_le_mul_left _
          <| h.ready.size _ : (A.output.proj.cfg c).rows.card ≤ 12 * n)
  heat r := h.alt .. |>.heat r.1.2
  charge r f := by
    change |A.output.charge ⟨r.1.1,r.1.2⟩ f| ≤ _
    rcases A.charge_cases .. with e|e
    exact e ▸ h.charge_bound hz ..
    rw [e]
    positivity
  records := ν t by
    have hs r hr :
        Nat.card V A.output.rule r state ≤ eK  M M 1000 u t   F patchBits «w» :=
      h.alt .. |>.states r.2 |>.trans <| Nat.pow_le_pow_right (by decide)
        <| Nat.mul_le_mul_right _ <| Nat.mul_le_mul_left _ <| Nat.succ_le_succ hr
    apply full_records (by
      have hv t : Nat.card V A.win t «V» ≤ eK «w» :=
        h.alt .. |>.size.trans <| Nat.mul_le_mul_left _ t.1.small |>.trans
          <| hw.trans Nat.lt_two_pow_self.le
      apply card_semidirect (card_semidirect (card_desc U |>.trans <| Nat.pow_le_pow_left
          (by omega)
        _ |>.trans h.ready.vocabulary) ν d Nat.card_fin _ |>.trans_le <| h.count d) hv |>.trans
      rw [← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right
      decide
      unfold patchBits; omega : Nat.card A.output.R ≤ eK  M 6 «w») hs |>.trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right
    decide
    unfold patchBits; ring_nf; omega

/-! ## Factor bounds for clipping -/

omit h in
theorem factor_bound {s } («W» : Window b s) r
    (hs : Q v r v |>.Small <| p.bits «w») (hc : Nat.card W.V ≤ 12*p.K) y :
    |W.part r y| ≤ eK  M p.C F patchBits «w» := by
  apply Map.abs_partition_le _ _ _ _ hs |>.trans
  apply pow_le_pow_right₀ <| by decide
  rw [bits, mul_right_comm]
  exact Nat.mul_le_mul_right _ <| Nat.mul_le_mul_left p.F hc |>.trans <| by unfold «C»; omega

theorem factor_old (d : U.Desc) y : |d.value y| ≤ eK  M p.C F patchBits «w» :=
  factor_bound  d.W d.rule (k p.wide h.ready _)
    (d.card.trans_le d.small |>.trans <| by omega) y

theorem factor_alt d (i : A.J d) y : |(A.alt d i).value y| ≤ eK  M p.C F patchBits «w» :=
  factor_bound _ _ (h.alt ..).small (h.alt .. |>.size.trans <| Nat.mul_le_mul_left _ d.small) y
theorem factor_count d : Fintype.card F A.J d ≤ eK  M p.C F patchBits «w» := by
  simp
  exact h.count d |>.trans <| Nat.pow_le_pow_right (by decide)
    <| Nat.mul_le_mul_right _ <| by unfold «C»; omega
