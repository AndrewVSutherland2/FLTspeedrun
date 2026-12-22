module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Data.Fin.VecNotation
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarReset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Basic
import OAI.Arithmetic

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

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open CutDeck

/-- Fixed parameters across all rounds. `K` is both part cap
and maximal temperature. `a` is the targeted volume shrink factor.
`M` comes from the patch rule. -/
structure Params where
  a : ℕ
  K : ℕ
  M : ℕ
  apos : 0 < a
  kpos : 0 < K

/-- Patch width. -/
def patchBits (w : ℕ) := 2*w

namespace Params

variable (p : Params)

/-- Cut parameter. -/
def rate := 12*p.a

/-- Volume contribution of a record will be `q` to the power of its temperature. -/
def q := 4*p.a*p.K

/-- Damage allowance for a high or low alternative. -/
def damage := 48*p.a*p.K * p.q^p.K

/-- Density denominator for each exceptional tail. -/
def B := 2*p.damage

/-- Wide state-count and message budget multiplier. -/
def F := 1000*(p.K+1)

/-- Factor cost multiplier including slack for unions over configurations
and boundary data. -/
def C := p.F*(12*p.K) + p.F + 4

/-- Low patch window. -/
def L := max (8*p.B*(p.C+2)) (2*p.M+1)

/-- High patch window. -/
def H := 2*p.B*p.L

/-- Common wide bit bound. -/
def bits (w : ℕ) := p.F * patchBits w

theorem qpos : 0 < p.q := Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos

theorem bpos : 0 < p.B :=
  Nat.mul_pos (by decide) (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)
    (Nat.pow_pos p.qpos))

theorem rate_pos : 0 < p.rate := Nat.mul_pos (by decide) p.apos

theorem ML : 2*p.M < p.L := Nat.lt_of_succ_le (le_max_right ..)

theorem lpos : 0 < p.L := (Nat.zero_le _).trans_lt p.ML

theorem LH : p.L ≤ p.H := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) p.bpos)

def low (w : ℕ) (e : ℤ) : ℕ :=
  if 2*e ≤ -(p.L:ℤ) * patchBits w then 1 else 0

def high (w : ℕ) (e : ℤ) : ℕ :=
  if 2*(p.B:ℤ)*p.L*patchBits w ≤ e then 1 else 0

theorem low_le_one (w : ℕ) (e : ℤ) : p.low w e ≤ 1 := by unfold low; split <;> simp

end Params

/-! ## Gate extension -/

variable {D : Type}

/-- Limits and slopes bounded; exponent coordinate always clips positive exponents. -/
structure GateOK (G : CostGate D) (S : ℕ) : Prop where
  slope (d : D) : |G.slope d| ≤ 1
  limit (d : D) : |G.limit d| ≤ S
  top : G.slope G.τ = 1
  zero : G.limit G.τ = 0

theorem GateOK.nonpos {G : CostGate D} {S : ℕ} (h : GateOK G S) {j : ℤ} {q : D → ℤ}
    (ha : G.Accept j q) : G.exponent j q ≤ 0 := by
  rw [CostGate.exponent, add_comm]
  simpa [h.top, h.zero] using ha G.τ

/-- New coordinates in order are volume, negated old exponent,
low-tail charge and current exponent. -/
abbrev Extended (D : Type) := D ⊕ Fin 4

theorem extended_card [Finite D] : Nat.card (Extended D) = Nat.card D + 4 := by
  rw [Nat.card_sum, Nat.card_fin]

def four (old : D → ℤ) (v n l e : ℤ) : Extended D → ℤ := Sum.elim old (![v,n,l,e])

theorem four_bound {A : ℤ} {old : D → ℤ} {v n l e : ℤ}
    (h : ∀ d, |old d| ≤ A) (hv : |v| ≤ A) (hn : |n| ≤ A) (hl : |l| ≤ A) (he : |e| ≤ A) :
    ∀ d, |four old v n l e d| ≤ A := by
  simp [four, Sum.forall, Fin.forall_fin_succ, h, hv, hn, hl, he]

namespace Params

variable (p : Params)

def gate (w N : ℕ) (G : CostGate D) : CostGate (Extended D) where
  slope := four G.slope 0 (-1) 0 1
  limit := four G.limit N (p.L * patchBits w * N) N 0
  τ := .inr 3

def tariff (w : ℕ) (G : CostGate D) (old : D → ℤ) (m : ℕ) (e : ℤ) :=
  four old m (-old G.τ) (p.B * p.low w e) (old G.τ + e)

/-- Budget paid for exponent depth in this round. -/
def depth (w N : ℕ) := 2*p.L * patchBits w * N

theorem gate_ok {w N S : ℕ} {G : CostGate D} (h : GateOK G S) (hw : 0 < w) (hd : p.depth w N ≤ S) :
    GateOK (p.gate w N G) S := by
  have hL : p.L * patchBits w * N ≤ S :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))) hd
  have hN : N ≤ S :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos p.lpos (Nat.mul_pos (by decide) hw))).trans hL
  refine ⟨four_bound h.slope (by simp) (by simp) (by simp) (by simp),
    four_bound h.limit (by simpa) ?_ (by simpa) (by simp), rfl, rfl⟩
  simpa only [← Nat.cast_mul, Nat.abs_cast, Int.ofNat_le] using hL

section
variable {I : Type} [Fintype I] (w N : ℕ) (G : CostGate D) (j : ℤ)
  (old : I → D → ℤ) (m : I → ℕ) (e : I → ℤ)

theorem exponent_sum :
    (p.gate w N G).exponent j (∑ i, p.tariff w G (old i) (m i) (e i)) =
      G.exponent j (∑ i, old i) + ∑ i, e i := by
  simp [CostGate.exponent, gate, tariff, four, Finset.sum_add_distrib, add_assoc]

theorem sum_low : ∑ i, p.low w (e i) =
    Finset.card {i | 2*e i ≤ -(p.L:ℤ) * patchBits w} := by simp [low]

theorem sum_high : ∑ i, p.high w (e i) =
    Finset.card {i | 2*(p.B:ℤ)*p.L*patchBits w ≤ e i} := by simp [high]

theorem accept_sum :
    (p.gate w N G).Accept j (∑ i, p.tariff w G (old i) (m i) (e i)) ↔
    G.Accept j (∑ i, old i) ∧ (∑ i, m i) ≤ N ∧
      Clip p.B p.L (patchBits w) N (G.exponent j (∑ i, old i)) e := by
  rw [CostGate.Accept, Sum.forall]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  simp only [Finset.sum_apply, gate, tariff, four, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_succ, zero_mul, add_zero, one_mul,
    Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    CostGate.Accept, Clip, CostGate.exponent, ← sum_low]
  simp only [neg_mul, one_mul, ← Nat.cast_sum, ← Nat.cast_mul, Int.ofNat_le]
  grind

end

/-! ## Single-window bounds -/

variable {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

/-- Estimate on the volume coming from one part. -/
def allowance (d : U.Desc) (w : ℕ) (e : ℤ) : ℕ :=
  d.mass p.q + 4*p.a*p.K*d.terms + p.rate*d.k +
    p.damage * (p.low w e + p.high w e)

structure AltBounds (w : ℕ) {d : U.Desc} (a : Alt d) : Prop where
  lower : -(p.L:ℤ) * patchBits w ≤ a.e
  upper : a.e ≤ ((p.H:ℤ)+p.M) * patchBits w
  size : a.size ≤ 12 * d.size
  heat (v : a.W.V) : a.heat v ≤ p.K
  small (v : a.W.V) : (a.rule v).Small (p.bits w)
  states (v : a.W.V) :
    Nat.card (a.rule v).state ≤ 2^(1000 * (a.heat v + 1) * patchBits w)
  shrink : 4*p.a * a.mass p.q ≤ p.allowance d w a.e

theorem wide (h : Ready U w Z n) (r : U.R) : (U.rule r).Small (p.bits w) :=
  (h.small r).mono (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000)))

private def cooled (d : U.Desc) : Alt d where
  W := d.W
  subs := .refl
  bit v := U.bit (d.row v)
  roots := by rw [Knit.roots, ← d.tab_row, Multiset.map_tab, funext d.layout.term]
  exposes x := by rw [← d.tab_row, Knit.exposes_tab, funext d.layout.term]
  heat v := U.heat (d.row v) - 1
  rule := d.rule
  cheap v := U.cheap (d.row v)
  e := 0

private theorem mass_le (d : U.Desc) (g : d.W.V → ℕ) {k : ℕ} (h : ∀ v, g v ≤ k) :
    (Multiset.tab fun v => p.q ^ g v).sum ≤ p.K * p.q^k := by
  let := Fintype.ofFinite d.W.V
  rw [Multiset.sum_tab]
  refine (Finset.sum_le_sum (fun v _ => Nat.pow_le_pow_right p.qpos (h v))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card, d.card]
  exact Nat.mul_le_mul_right _ d.small

/-- The hottest old vertex alone pays for the entire cooled part.
When all vertices are cold there must be a terminal to pay for it. -/
private theorem cooled_shrink (d : U.Desc) (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    4*p.a * (cooled p d).mass p.q ≤ d.mass p.q + 4*p.a*p.K*d.terms := by
  let := Fintype.ofFinite d.W.V
  let g (v : d.W.V) := U.heat (d.row v)
  obtain ⟨v,hv,hmax⟩ := Finset.univ.exists_max_image g Finset.univ_nonempty
  refine (Nat.mul_le_mul_left _ (mass_le p d (fun u => g u - 1)
    (fun u => Nat.sub_le_sub_right (hmax u (Finset.mem_univ _)) 1))).trans ?_
  rw [← mul_assoc]
  by_cases h : g v = 0
  · have ht := hf.resolve_right (by
      rintro ⟨u,hu⟩
      exact (hu.trans_le (hmax u (Finset.mem_univ _))).ne h.symm)
    rw [h, Nat.zero_sub, pow_zero, mul_one]
    exact (Nat.le_mul_of_pos_right _ ht).trans (Nat.le_add_left ..)
  · change p.q * _ ≤ _
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
    refine le_trans ?_ (Nat.le_add_right ..)
    rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab]
    exact Finset.single_le_sum (f := fun u => p.q ^ g u) (fun _ _ => Nat.zero_le _) hv

private theorem cooled_bounds (h : Ready U w Z n) (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    p.AltBounds w (cooled p d) where
  lower := by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)
  upper := by change (0:ℤ) ≤ _; positivity
  size := d.card.trans_le (Nat.le_mul_of_pos_left _ (by decide))
  heat v := (Nat.sub_le _ _).trans (h.heat _)
  small v := p.wide h _
  states v := by
    refine (h.states (d.row v)).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
    change U.heat (d.row v) + 1 ≤ 1000 * (U.heat (d.row v) - 1 + 1)
    cases U.heat (d.row v) with
    | zero => decide
    | succ n =>
      refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 1000))
      rw [Nat.two_mul]
      exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _
  shrink := (cooled_shrink p d hf).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

section

variable (d : U.Desc) (hd : d.terms = 0)
  (t : Patch.Piece d.k) (ht : t.Bounds p.K p.M p.L p.H (patchBits w))

private def fresh : Alt d where
  W := {
    V := t.V
    finite := inferInstance
    nonempty := ⟨(t.leg ⟨0,d.k_pos hd⟩).1⟩
    G := t.G
    conn := t.preconn
    stub := t.leg
    inj := t.inj
    fixed := t.fixed
    terminal _ := none
    term_fixed := by simp
    sep := by simp
  }
  subs := .replace _ (d.terms_zero.mp hd) (fun _ => rfl) d.layout.lift t.disk
  bit _ := false
  roots := by
    rw [Knit.roots, ← d.tab_row, Multiset.map_tab, ← funext d.layout.term,
      funext (d.terms_zero.mp hd)]
    simp
  exposes x := by simp [← d.tab_row, Knit.exposes_tab, ← d.layout.term, d.terms_zero.mp hd]
  heat _ := if p.low w t.e + p.high w t.e = 0 then 0 else p.K
  rule := t.rule
  cheap v := (ht.wide v).wt
  e := t.e

private theorem mild {e : ℤ} (h : p.low w e + p.high w e = 0) :
    (-(p.L:ℤ)+p.M) * patchBits w < e ∧ e < (p.H:ℤ) * patchBits w := by
  simp [low, high] at h
  have hL : 2*(p.M:ℤ) * patchBits w ≤ (p.L:ℤ)*patchBits w := by
    exact_mod_cast Nat.mul_le_mul_right (patchBits w) p.ML.le
  simp_all [H]
  linarith_grobner

private theorem fresh_size : Nat.card t.V ≤ 12 * d.size := by
  exact t.size.trans ((Nat.mul_le_mul_left 3 d.k_le).trans_eq (Nat.mul_assoc 3 4 _).symm)

private theorem fresh_bounds : p.AltBounds w (fresh p d hd t ht) where
  lower := ht.lower
  upper := ht.upper
  size := fresh_size p d t
  heat v := by dsimp only [fresh]; split <;> simp
  small v := ht.wide v
  states v := by
    change Nat.card (t.rule v).state ≤ 2^(1000*((if _ then _ else _) + 1) * patchBits w)
    split
    · rename_i h
      exact (ht.narrow (p.mild h).1 (p.mild h).2 v).card
    · exact (ht.wide v).card
  shrink := by
    unfold allowance Alt.mass
    dsimp only [fresh]
    let := Fintype.ofFinite t.V
    rw [Multiset.sum_tab, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, smul_eq_mul]
    split
    · rw [pow_zero, mul_one]
      refine le_trans (Nat.mul_le_mul_left _ t.size) ?_
      rw [← Nat.mul_assoc, Nat.mul_right_comm 4 p.a]
      exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    · rename_i he
      have := (fresh_size p d t).trans (Nat.mul_le_mul_left _ d.small)
      refine le_trans ?_ (Nat.le_add_left ..)
      refine le_trans ?_ (Nat.le_mul_of_pos_right p.damage (Nat.pos_of_ne_zero he))
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)).trans ?_
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm 4 p.a]
      exact le_rfl

end

/-! ## Catalog assembly -/

def CanPatch (w : ℕ) := Patch.CanExpand p.K p.M p.L p.H (patchBits w)

private theorem alternatives (h : Ready U w Z n) (patch : p.CanPatch w) (d : U.Desc) :
    ∃ (c : ℕ) (a : Fin c → Alt d), c ≤ 2^(2 * patchBits w) ∧
      (∀ i, p.AltBounds w (a i)) ∧
      ∀ y, (d.value y : ℝ) = ∑ i, (2:ℝ) ^ (a i).e * (a i).value y := by
  by_cases hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)
  · refine ⟨1, fun _ => cooled p d, Nat.one_le_pow _ _ (by decide),
      fun _ => cooled_bounds p h d hf, fun y => ?_⟩
    change _ = ∑ _i : Fin 1, (2:ℝ) ^ (0:ℤ) * d.value y
    simp
  push Not at hf
  have hd : d.terms = 0 := Nat.eq_zero_of_le_zero hf.1
  have hc (v : d.W.V) : (d.rule v).Small (patchBits w) :=
    h.clean (d.row v) (Nat.eq_zero_of_le_zero (hf.2 v))
  obtain ⟨c,t,hc,ht,he⟩ := patch (d.card.trans_le d.small)
    d.W.G d.rule hc (d.k_pos hd) d.W.stub d.W.inj d.W.fixed
  exact ⟨c, fun i => fresh p d hd (t i) (ht i), hc, fun i => fresh_bounds p d hd (t i) (ht i), he⟩

/-- Conditions relating an old deck, its catalog, and the gate. -/
structure Correct (w Z n : ℕ) (G : CostGate D) (A : U.Catalog (Extended D)) : Prop where
  ready : Ready U w Z n
  count (d : U.Desc) : A.count d ≤ 2^(2 * patchBits w)
  alt (d : U.Desc) (i : A.J d) : p.AltBounds w (A.alt d i)
  exact_expansion (d : U.Desc) (y : Fin d.k → Socket ℕ) :
    (d.value y : ℝ) = ∑ i : A.J d, (2:ℝ) ^ (A.alt d i).e * (A.alt d i).value y
  charge (d : U.Desc) (i : A.J d) :
    A.charge d i = p.tariff w G d.cost (d.mass p.q) (A.alt d i).e

theorem catalog (h : Ready U w Z n) (patch : p.CanPatch w) (G : CostGate D) :
    ∃ A : U.Catalog (Extended D), p.Correct w Z n G A := by
  choose c a hc ha he using alternatives p h patch
  exact ⟨⟨c,a, fun d i => p.tariff w G d.cost (d.mass p.q) (a d i).e⟩, h,hc,ha,he,fun _ _ => rfl⟩

/-! ## Updating local invariants -/

/-- Enough charge headroom on the old side to cleanly state the update. -/
def buffer (w : ℕ) := p.K*p.q^p.K + p.B + (p.H+p.M)*patchBits w

namespace Correct

variable {p} {G : CostGate D} {A : U.Catalog (Extended D)}
    (h : p.Correct w Z n G A)
include h

theorem size [HasOpenLift] {x : Fin b → Bool} (c : A.output.Cfg x) : c.rows.card ≤ 12 * n := by
  obtain ⟨P⟩ := exhibit (A.back c)
  obtain ⟨j,hj⟩ := A.surj P c rfl
  calc
    _ = ∑ i, (A.alt (P.d i) (j i)).size :=
      (congrArg (fun u => u.rows.card) hj.symm).trans (A.size P j)
    _ ≤ ∑ i, 12 * (P.d i).size := Finset.sum_le_sum fun i _ => (h.alt _ _).size
    _ ≤ _ := by simpa only [← Finset.mul_sum, P.size] using Nat.mul_le_mul_left _ (h.ready.size _)

theorem tiles (hw : 12*p.K ≤ w) : Nat.card A.output.R ≤ 2^(6*w) := by
  have hd : Nat.card U.Desc ≤ 2^w :=
    (card_desc U).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans h.ready.vocabulary)
  have ht : Nat.card A.Tag ≤ 2^w * 2^(2 * patchBits w) :=
    card_semidirect hd fun d => (Nat.card_fin _).trans_le (h.count d)
  have hv (t : A.Tag) : Nat.card (A.win t).V ≤ 2^w :=
    (h.alt t.1 t.2).size.trans ((Nat.mul_le_mul_left _ t.1.small).trans
      (hw.trans Nat.lt_two_pow_self.le))
  refine (card_semidirect ht hv).trans ?_
  rw [← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  -- The tag and the vertex together use 1 + 4 + 1 copies of the width.
  rw [patchBits, ← Nat.mul_assoc, Nat.add_comm w, Nat.add_assoc, ← Nat.two_mul, ← Nat.add_mul]

omit h in
private theorem full_records {E : Type} {L : Deck b E} {t m k : ℕ} (hc : Nat.card L.R ≤ m)
    (hs : ∀ r, L.heat r ≤ t → Nat.card (L.rule r).state ≤ k) :
    Nat.card {r // L.full.heat r ≤ t} ≤ m*k := by
  let f (r : {r // L.full.heat r ≤ t}) :
      (r : {r // L.heat r ≤ t}) × (L.rule r.1).state := ⟨⟨r.1.1,r.2⟩,r.1.2⟩
  let g (s : (r : {r // L.heat r ≤ t}) × (L.rule r.1).state) : L.full.R := ⟨s.1.1,s.2⟩
  refine (Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (congrArg g h))).trans ?_
  exact card_semidirect
    ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hc)
    (fun r => hs _ r.2)

theorem records (hw : 12*p.K ≤ w) (t : ℕ) :
    Nat.card {r // A.output.full.heat r ≤ t} ≤ 2^((t+1)*(4096*w)) := by
  have hs (r : A.output.R) (hr : A.output.heat r ≤ t) :
      Nat.card (A.output.rule r).state ≤ 2^(1000*(t+1)*patchBits w) :=
    ((h.alt r.1.1 r.1.2).states r.2).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hr))))
  refine (full_records (h.tiles hw) hs).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  -- Reserve 6 units for the tile and 2000 for the state at each level.
  rw [patchBits, ← Nat.mul_assoc, Nat.mul_right_comm 1000]
  rw [Nat.mul_left_comm (t+1) 4096, ← Nat.mul_assoc 4096]
  refine (Nat.add_le_add_right (Nat.mul_le_mul_right w
    (Nat.le_mul_of_pos_right 6 (Nat.succ_pos t))) _).trans ?_
  rw [← Nat.add_mul, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem desc_cost (d : U.Desc) (f : D) : |d.cost f| ≤ (p.K:ℤ)*Z := by
  let := Fintype.ofFinite d.W.V
  rw [Desc.cost, Knit.cost, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _v : d.W.V, (Z:ℤ) := Finset.sum_le_sum fun _ _ => h.ready.charge _ _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, d.card]
      exact_mod_cast Nat.mul_le_mul_right Z d.small

theorem charge_bound (hz : p.buffer w ≤ Z) (d : U.Desc) (i : A.J d) (f : Extended D) :
    |A.charge d i f| ≤ ((p.K:ℤ)+2)*Z := by
  unfold buffer at hz
  have he : |(A.alt d i).e| ≤ Z := by
    have hL := Nat.mul_le_mul_right (patchBits w) (p.LH.trans (Nat.le_add_right _ p.M))
    have hZ := (Nat.le_add_left ((p.H+p.M)*patchBits w) _).trans hz
    refine abs_le.mpr ⟨le_trans ?_ (h.alt d i).lower, (h.alt d i).upper.trans ?_⟩
    · rw [neg_mul, neg_le_neg_iff]
      exact_mod_cast hL.trans hZ
    · exact_mod_cast hZ
  rw [h.charge, tariff, add_mul]
  have hn : (0:ℤ) ≤ p.K * Z := by positivity
  -- The first K copies of Z pay for the old charge. Each other
  -- coordinate uses at most one of the two remaining copies.
  have base : p.K * (Z:ℤ) ≤ p.K * (Z:ℤ) + 2*Z := le_add_of_nonneg_right (by positivity)
  have one : (Z:ℤ) ≤ 2*Z := (le_add_of_nonneg_right (Int.natCast_nonneg _)).trans_eq
    (two_mul _).symm
  have extra := one.trans (le_add_of_nonneg_left hn)
  have budget := (Nat.le_add_right (p.K*p.q^p.K + p.B) _).trans hz
  refine four_bound (fun f => (h.desc_cost d f).trans base) ?_ ?_ ?_ ?_ _
  · rw [abs_of_nonneg (by positivity)]
    have : d.mass p.q ≤ p.K * p.q^p.K := by
      rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab]
      exact mass_le p d (fun v => U.heat (d.row v)) (fun _ => h.ready.heat _)
    exact (Int.ofNat_le.mpr (this.trans ((Nat.le_add_right ..).trans budget))).trans extra
  · simpa [abs_neg] using (h.desc_cost ..).trans base
  · rw [abs_of_nonneg (by positivity)]
    have : (p.B:ℤ) * p.low w (A.alt d i).e ≤ p.B := by
      exact_mod_cast Nat.mul_le_mul_left p.B (p.low_le_one w (A.alt d i).e) |>.trans
        (Nat.mul_one _).le
    exact this.trans ((Int.ofNat_le.mpr ((Nat.le_add_left ..).trans budget)).trans extra)
  · exact (abs_add_le ..).trans (add_le_add (h.desc_cost ..) (he.trans one))

theorem well [HasOpenLift] (hw : 12*p.K ≤ w) (hz : p.buffer w ≤ Z) :
    Well A.output.full p.K (4096*w) ((p.K+2)*Z) (12*n) where
  size c := by simpa using h.size (A.output.proj.cfg c)
  heat r := (h.alt r.1.1.1 r.1.1.2).heat r.1.2
  charge r f := by
    change |A.output.charge ⟨r.1.1,r.1.2⟩ f| ≤ _
    rcases A.charge_cases r.1.1 r.1.2 with e|e
    · rw [e]
      push_cast
      exact h.charge_bound hz _ _ _
    · rw [e, Pi.zero_apply, abs_zero]
      positivity
  records := h.records hw

/-! ## Factor bounds for clipping -/

omit h in
private theorem factor_bound {s : ℕ} (W : Window b s) (r : W.V → LocalRule)
    (hs : ∀ v, (r v).Small (p.bits w)) (hc : Nat.card W.V ≤ 12*p.K) (y) :
    |W.part r y| ≤ 2^(p.C * patchBits w) := by
  refine (Map.abs_partition_le _ _ _ _ hs).trans ?_
  apply pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
  rw [bits, mul_right_comm]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left p.F hc).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

theorem factor_old (d : U.Desc) (y) : |d.value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound (p := p) d.W d.rule (fun _ => p.wide h.ready _)
    ((d.card.trans_le d.small).trans (Nat.le_mul_of_pos_left _ (by decide))) y

theorem factor_alt (d : U.Desc) (i : A.J d) (y) : |(A.alt d i).value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound _ _ (h.alt d i).small ((h.alt d i).size.trans (Nat.mul_le_mul_left _ d.small)) y

theorem factor_count (d : U.Desc) : Fintype.card (A.J d) ≤ 2^(p.C * patchBits w) := by
  rw [Fintype.card_fin]
  exact (h.count d).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_add_left _ _))))

end Correct

end Params

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
