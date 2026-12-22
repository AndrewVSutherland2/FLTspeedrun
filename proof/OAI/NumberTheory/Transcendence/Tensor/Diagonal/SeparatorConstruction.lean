module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorProgress
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A bounded-arity decision rule

To find a heavy candidate among the neighbors of a block—to decide to
which other block to attach it—we need not record the entire histogram of
neighbor names. Any candidate whose edge weight is more than 1/1024 of
degree appears among just 1024 quantiles. A quantile claim needs just two
additive stats. We'll also count edges to the candidate *that meet the
eligibility condition* (earlier survivor).

The round's decisions are unique by priority-order triangularity.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function Finset

section

abbrev Trial := Fin 1024

variable {M : ℕ}

def Hit (fallback : Fin M) (k : Trial) (d : ℕ) (x : Fin M) (below mass : ℕ) : Prop :=
  (d = 0 → x = fallback) ∧
  (d ≠ 0 → 1024 * below ≤ k.val * d ∧ k.val * d < 1024 * (below + mass))

section histogram
variable (w : Fin M → ℕ)

def below (x : Fin M) : ℕ := ∑ j, if j < x then w j else 0

theorem below_plus (x : Fin M) : below w x + w x = ∑ j, if j ≤ x then w j else 0 := by
  rw [below, show w x = ∑ j, if j = x then w j else 0 by simp, ←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j x with lt|eq|gt
  · rw [ite_eq_left lt, ite_eq_right lt.ne, ite_eq_left lt.le, add_zero]
  · simp [eq]
  · rw [ite_eq_right gt.asymm, ite_eq_right gt.ne', ite_eq_right gt.not_ge, zero_add]

theorem below_lt {x y : Fin M} (h : x < y) : below w x + w x ≤ below w y := by
  rw [below_plus]
  refine sum_le_sum fun j _ => ?_
  split
  · next le => exact (ite_eq_left (lt_of_le_of_lt le h)).symm.le
  · exact Nat.zero_le _

theorem hit (i : Fin M) (k : Trial) : ∃! x, Hit i k (∑ j, w j) x (below w x) (w x) := by
  by_cases hd : (∑ j, w j) = 0
  · simp [Hit, hd]
  obtain ⟨x, hx, hx'⟩ := Parent.window (fun j => 1024 * w j) (k.val * ∑ j, w j) (by
    rw [← mul_sum]
    exact Nat.mul_lt_mul_of_pos_right k.isLt (Nat.pos_of_ne_zero hd))
  simp only [← mul_ite_zero, ← mul_sum, ← mul_add, ← below.eq_def] at hx hx'
  refine ⟨x, ⟨fun e => (hd e).elim, fun _ => ⟨hx, hx'⟩⟩, fun y hy => ?_⟩
  obtain ⟨hy, hy'⟩ := hy.2 hd
  rcases lt_trichotomy y x with lt|eq|gt
  · exact (hy'.not_ge ((Nat.mul_le_mul_left _ (below_lt w lt)).trans hx)).elim
  · exact eq
  · exact (hx'.not_ge ((Nat.mul_le_mul_left _ (below_lt w gt)).trans hy)).elim

def quantile (i : Fin M) (k : Trial) : Fin M := (hit w i k).exists.choose

theorem hit_iff (i : Fin M) (k : Trial) (x) :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun h => (hit w i k).unique h (hit w i k).exists.choose_spec,
   fun e => e.symm ▸ (hit w i k).exists.choose_spec⟩

theorem heavy_quantile (i x : Fin M) (h : ∑ j, w j < 1024 * w x) : ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  change d < _ at h
  let t := below w x + w x
  have ht : t ≤ d := by
    rw [show t = _ from below_plus w x]
    exact sum_le_sum fun _ _ => by
      split
      · exact le_rfl
      · exact Nat.zero_le _
  have hx := Nat.pos_of_mul_pos_left (Nat.zero_le d |>.trans_lt h)
  have ht' : 0 < t := hx.trans_le (Nat.le_add_left ..)
  have hd := ht'.trans_le ht
  -- Use the last multiple of d strictly below the upper endpoint.
  let k := (1024*t-1)/d
  have top : 1024*t-1 < 1024*t := Nat.sub_lt (Nat.mul_pos (by decide) ht') Nat.one_pos
  have hk : k < 1024 := (Nat.div_lt_iff_lt_mul hd).mpr
    (top.trans_le (Nat.mul_le_mul_left _ ht))
  refine ⟨⟨k, hk⟩, (hit_iff ..).mp ⟨fun e => (hd.ne' e).elim, fun _ => ?_⟩⟩
  change 1024 * below w x ≤ k*d ∧ k*d < 1024*t

  have k1 : k*d ≤ 1024*t-1 := Nat.div_mul_le_self ..
  have k2 : 1024*t-1 < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  refine ⟨?_, k1.trans_lt top⟩
  -- The interval is wider than d, so that multiple lies above the lower endpoint.
  rw [Nat.succ_mul k d] at k2
  have full : 1024 * t ≤ k * d + d := (Nat.sub_lt_iff_lt_add (Nat.succ_le_iff.mpr
    (Nat.mul_pos (by decide) ht'))).mp k2 |> Nat.lt_succ_iff.mp
  rw [show t = below w x + w x from rfl, Nat.mul_add] at full
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left h.le _).trans full)

end histogram

def Pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) (x : Fin M) : Prop :=
  ((∀ k, ¬P k) ∧ x = i) ∨
  ∃ k, P k ∧ x = q k ∧ ∀ l, P l → k ≤ l

theorem pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) : ∃! x, Pick i q P x := by
  by_cases h : ∃ k, P k
  · obtain ⟨k, hk, min⟩ := wellFounded_lt.has_min {k | P k} h
    refine ⟨q k, .inr ⟨k, hk, rfl, fun l hl => not_lt.mp (min l hl)⟩, ?_⟩
    rintro y (⟨no, _⟩ | ⟨l, hl, rfl, min'⟩)
    · exact (no k hk).elim
    · rw [le_antisymm (min' k hk) (not_lt.mp (min l hl))]
  · simp_all [Pick]

/-- Greater load, then lower name first. -/
abbrev Before (i j : Fin M) (h h' : ℕ) := h' < h ∨ (h = h' ∧ i < j)

theorem before_wf (h : Fin M → ℕ) : WellFounded (fun i j => Before i j (h i) (h j)) := by
  let r i j := Before i j (h i) (h j)
  have : IsTrans _ r := by
    constructor
    intro i j k ij jk
    rcases ij with a|⟨a,b⟩ <;> rcases jk with c|⟨c,d⟩
    · exact .inl (c.trans a)
    · exact .inl (c.ge.trans_lt a)
    · exact .inl (c.trans_le a.ge)
    · exact .inr ⟨a.trans c, b.trans d⟩
  have : Std.Irrefl r := ⟨fun i hi => hi.elim (lt_irrefl _) (fun h => lt_irrefl _ h.2)⟩
  exact Finite.wellFounded_of_trans_of_irrefl r

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)

def targets (i : Fin M) : Trial → Fin M := quantile (wt G p i) i

def Ok (f : Fin M → Fin M) (i j : Fin M) : Prop :=
  Before j i (load G p Q j) (load G p Q i) ∧ f j = j ∧
  load G p Q i < 1024 * Q * wt G p i j

def Rule (f : Fin M → Fin M) : Prop :=
  ∀ i, Pick i (targets G p i) (fun k => Ok G p Q f i (targets G p i k)) (f i)

theorem rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty (Fin M)
  · exact ⟨id, fun i => isEmptyElim i, fun _ _ => funext fun i => isEmptyElim i⟩
  let q := targets G p
  let P f i k := Ok G p Q f i (q i k)
  let F f i := (pick i (q i) (P f i)).exists.choose
  have hF f i : Pick i (q i) (P f i) (F f i) := (pick ..).exists.choose_spec

  have fix : ∃! f, ∀ i, f i = F f i := by
    refine triangular (before_wf (load G p Q)) F fun i f g h => ?_
    refine (pick i (q i) (P f i)).unique (hF f i) ?_
    -- Eligibility reads the chosen image only at an earlier block.
    have eq : P f i = P g i := funext fun k => by
      dsimp only [P, Ok]
      exact propext (and_congr_right fun before => by rw [h _ before])
    rw [eq]
    exact hF g i
  obtain ⟨f, hf, uniq⟩ := fix
  refine ⟨f, fun i => ?_, fun g hg => uniq g fun i => ?_⟩
  · rw [hf i]; exact hF f i
  · exact (pick ..).unique (hg i) (hF g i)

theorem targeted (i j) (h : load G p Q i < 1024 * Q * wt G p i j) : ∃ k, j = targets G p i k := by
  apply heavy_quantile
  change degree G p i < _
  refine lt_of_not_ge fun le => ?_
  apply h.not_ge
  rw [mul_comm 1024 Q, mul_assoc]
  exact (Nat.mul_le_mul_left Q le).trans (Nat.le_add_right ..)

variable {G p Q} {f : Fin M → Fin M}

theorem Rule.light (h : Rule G p Q f) (i j) (hi : f i = i) (hj : f j = j)
    (first : Before j i (load G p Q j) (load G p Q i)) : 1024 * Q * wt G p i j ≤ load G p Q i := by
  by_contra! gt
  obtain ⟨k, rfl⟩ := targeted G p Q i j gt
  rcases h i with ⟨no, _⟩ | ⟨l, ok, e, _⟩
  · exact no k ⟨first,hj,gt⟩
  · rw [e.symm.trans hi] at ok
    exact (ok.1.elim (lt_irrefl _) (fun b => (lt_irrefl _ b.2))).elim

theorem Rule.step (h : Rule G p Q f) : Step G p Q f := by
  have ok (i) (hi : f i ≠ i) : Ok G p Q f i (f i) := by
    rcases h i with ⟨_, e⟩ | ⟨_, ok, e, _⟩
    · exact (hi e).elim
    · rwa [e]
  refine ⟨fun i => ?_, fun i e => (ok i e).2.2, ?_⟩
  · by_cases e : f i = i
    · rw [e, e]
    · exact (ok i e).2.1
  · intro i j hi hj
    by_cases he : i = j
    · simp [wt, he]
    by_cases first : Before j i (load G p Q j) (load G p Q i)
    · exact h.light i j hi hj first
    · rw [wt_symm]
      -- The later of the two loads is smaller, with ties broken by index.
      have le := le_of_not_gt fun gt => first (.inl gt)
      refine (h.light j i hj hi ?_).trans le
      exact le.eq_or_lt.elim (fun e => .inr ⟨e.symm, lt_of_not_ge
        (fun ji => first (.inr ⟨e,ji.lt_of_ne (Ne.symm he)⟩))⟩) Or.inl

end

/-!
## Compiling block rules with aggregates to local tests

At a given connected partition, we wish to assign a header to each block
uniquely determined by equations involving certain totals in the block. A
vertex's contribution may depend on block names and headers at itself and
neighbors.

We compile the system into local constraints on auxiliary vertex-level
labels. Replicate headers on blocks, and use sum certificates via the
leaders in the induced maps of the blocks.

Even absent blocks have equations in the semantics; this doesn't entail
cost as there the aggregates are zero.
-/

namespace Block

variable {M : ℕ} {V A : Type}

/-- Restrict to one's block: ignore external edges (replace by stubs). -/
def mask (e : Env (Fin M × A)) : Env A :=
  ⟨e.self.2, fun t => if (e.nbr t).1.1 = e.self.1 then
    ((e.nbr t).1.2, (e.nbr t).2) else (e.self.2, t)⟩

theorem masked (G : Map V) (p : V → Fin M) (L : V → A) (i : Fin M) (x : {v // p v = i}) :
    mask (G.env (fun v => (p v, L v)) x) =
      (G.induce (p · = i)).env (fun v => L v.val) x := by
  refine Env.ext rfl ?_
  funext t
  simp only [mask, Map.env_self, Map.env_nbr, x.property]
  split
  · next h => rw [G.induce_flip_of_pos (p · = i) (x, t) h]
  · next h => rw [G.induce_flip_of_neg (p · = i) (x, t) h]

variable {G : Map V} {n p : V → Fin M}

theorem fiberRoot (hn : Injective n) (hp : Led G n p) (i) (x : {v // p v = i}) :
    ∃! y : {v // p v = i}, decide (n y = p y) = true := by
  simp only [decide_eq_true_eq, show ∀ y : {v // p v = i}, p y = i from Subtype.property]
  obtain ⟨y, hy, hy'⟩ := hp.leader x
  exact ⟨⟨y, hy.trans x.property⟩, hy'.trans x.property,
    fun _ h => Subtype.ext (hn (h.trans (hy'.trans x.property).symm))⟩

section aggregate
variable {B : ℕ} (S : SumScheme M B)

def Checks (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a : V → S.alphabet) : Prop :=
  ∀ v, S.test (mask (G.env (fun v => (p v, a v)) v)) (decide (n v = p v)) (w v)

def onFiber (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (i) (b : {v // p v = i} → S.alphabet) : Prop :=
  ∀ x, S.test ((G.induce (p · = i)).env b x) (decide (n x = p x)) (w x)

theorem checks_iff (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a) :
    Checks S G n p w a ↔ ∀ i, onFiber S G n p w i (fun v => a v.val) := by
  simp_rw [onFiber, ← masked]
  exact ⟨fun h _ v => h v, fun h v => h (p v) ⟨v, rfl⟩⟩

variable [Fintype V]

theorem chk (hn : Injective n) (hp : Led G n p) (w : V → ℕ) (hw : ∀ v, w v ≤ B) :
    ∃! a, Checks S G n p w a := by
  have each (i) : ∃! b, onFiber S G n p w i b := by
    cases isEmpty_or_nonempty {v // p v = i} with
    | inl h => exact ⟨isEmptyElim, fun x => isEmptyElim x, fun _ _ => Subsingleton.elim ..⟩
    | inr h =>
      obtain ⟨x⟩ := h
      exact S.valid _ _
        (by
          simpa using Nat.card_le_card_of_injective (fun y : {v // p v = i} => n y)
            (hn.comp Subtype.val_injective))
        (fiberRoot hn hp i x) (hp.part i) _ (fun y => hw y)
  choose b hb uniq using each
  let a v := b (p v) ⟨v, rfl⟩
  simp_rw [checks_iff]
  refine ⟨a, fun i => ?_, fun a' h => funext fun v => congrFun (uniq _ _ (h (p v))) ⟨v, rfl⟩⟩
  have eq : (fun x => a x.val) = b i := by
    funext ⟨v,hv⟩
    subst i
    rfl
  rw [eq]
  exact hb i

theorem total (hn : Injective n) (hp : Led G n p) (w : V → ℕ) {a} (ha : Checks S G n p w a) (v) :
    S.total (a v) = ∑ u, if p u = p v then w u else 0 := by
  let x : {u // p u = p v} := ⟨v, rfl⟩
  refine (S.sound _ _ (fiberRoot hn hp _ x) (fun y => w y)
    (fun y => a y) ((checks_iff ..).mp ha (p v)) x).trans ?_
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm

end aggregate

/-- A system of equations for the headers. -/
structure System (M B : ℕ) (A St : Type) where
  weight : Env (Fin M × A) → St → ℕ
  bound : ∀ e s, weight e s ≤ B
  check : Fin M → A → (St → ℕ) → Prop

variable {B : ℕ} {St : Type} (S : SumScheme M B) (R : System M B A St)

def pay (G : Map V) (p : V → Fin M) (a : V → A) (s : St) (v : V) : ℕ :=
  R.weight (G.env (fun u => (p u, a u)) v) s

def tot [Fintype V] (G : Map V) (p : V → Fin M) (a : V → A) (i : Fin M) (s : St) : ℕ :=
  ∑ v, if p v = i then pay R G p a s v else 0

def Solution [Fintype V] (G : Map V) (p : V → Fin M) (h : Fin M → A) : Prop :=
  ∀ i, R.check i (h i) (tot R G p (h ∘ p) i)

abbrev Label (A St : Type) := A × (St → S.alphabet)

def Test (e : Env (Fin M × Fin M × Label S A St)) : Prop :=
  let head := e.map fun r => (r.2.1, r.2.2.1)
  (∀ t, (head.nbr t).1.1 = head.self.1 → head.self.2 = (head.nbr t).1.2) ∧
  (∀ s, S.test (mask (e.map fun r => (r.2.1, r.2.2.2 s)))
    (decide (e.self.1 = head.self.1)) (R.weight head s)) ∧
  R.check head.self.1 head.self.2 (fun s => S.total (e.self.2.2.2 s))

def Valid (G : Map V) (n p : V → Fin M) (c : V → Label S A St) : Prop :=
  ∀ v, Test S R (G.env (fun u => (n u, p u, c u)) v)

variable {S R} {c : V → Label S A St}

theorem Valid.agree (hc : Valid S R G n p c) (hp : Led G n p) (x y : V) (eq : p x = p y) :
    (c x).1 = (c y).1 := by
  apply (hp.part (p y) ⟨x, eq⟩ ⟨y, rfl⟩).const (fun v => (c v).1)
  intro d
  by_cases e : p (G.flip (d.1.val, d.2)).1 = p y
  · rw [G.induce_flip_of_pos _ d e]
    exact (hc d.1).1 d.2 (e.trans d.1.property.symm)
  · rw [G.induce_flip_of_neg _ d e]

theorem Valid.chk (hc : Valid S R G n p c) (s) :
    Checks S G n p (pay R G p (fun v => (c v).1) s) (fun v => (c v).2 s) := fun v => (hc v).2.1 s

variable [Fintype V]

theorem Valid.solution (hc : Valid S R G n p c)
    (hn : Injective n) (hp : Led G n p) (exists_sol : ∃ h, Solution R G p h) :
    ∃ h, Solution R G p h ∧ (fun v => (c v).1) = h ∘ p := by
  classical
  obtain ⟨h₀, h₀ok⟩ := exists_sol
  let h (i) := if e : ∃ v, p v = i then (c e.choose).1 else h₀ i
  have eq (v) : (c v).1 = h (p v) := by
    have e : ∃ u, p u = p v := ⟨v, rfl⟩
    simpa [show h _ = _ from dite_eq_left e] using hc.agree hp v _ e.choose_spec.symm
  have eq' : (fun v => (c v).1) = h ∘ p := funext eq
  refine ⟨h, fun i => ?_, eq'⟩
  by_cases e : ∃ v, p v = i
  · obtain ⟨v, rfl⟩ := e
    rw [← eq v, ← eq']
    have totals : (fun s => S.total ((c v).2 s)) = tot R G p (fun v => (c v).1) (p v) :=
      funext fun s => total S hn hp _ (hc.chk s) v
    rw [← totals]
    exact (hc v).2.2
  · -- Absent blocks contribute zero, independently of their headers.
    have totals : tot R G p (h ∘ p) i = tot R G p (h₀ ∘ p) i := by
      funext s
      exact sum_congr rfl fun u _ => by simp only [ite_eq_right (fun h => e ⟨u,h⟩)]
    simpa only [totals, show h i = _ from dite_eq_right e] using h₀ok i

variable (S)

theorem compile (hn : Injective n) (hp : Led G n p) (ok : ∃! h, Solution R G p h) :
    ∃! c, Valid S R G n p c := by
  obtain ⟨h, hh⟩ := ok.exists
  choose payCert pass uniq using fun s =>
    chk S hn hp (pay R G p (h ∘ p) s) (fun _ => R.bound ..)
  let c v := (h (p v), fun s => payCert s v)
  refine ⟨c, fun v => ⟨fun _ e => congrArg h e.symm, fun s => pass s v, ?_⟩, ?_⟩
  · have totals : (fun s => S.total (payCert s v)) = tot R G p (h ∘ p) (p v) :=
      funext fun s => total S hn hp _ (pass s) v
    exact totals.symm ▸ hh (p v)
  · intro d hd
    obtain ⟨h', hh', eq⟩ := hd.solution hn hp ok.exists
    obtain rfl := ok.unique hh hh'
    funext v
    exact Prod.ext (congrFun eq v) (funext fun s => (congrFun (uniq s _ (eq ▸ hd.chk s)) v))

end Block
/-!
## Local certificate for a separator round

We instantiate the block-aggregate compiler for the bounded-arity decision
rule.
-/

namespace Round

variable {M : ℕ}

/-- Next key, volume, degree and quantiles. -/
abbrev Header (M : ℕ) := Fin M × Fin (M+1) × Fin (4*M+1) × (Trial → Fin M)

def volOf (a : Header M) : ℕ := a.2.1.val
def degOf (a : Header M) : ℕ := a.2.2.1.val
def targetsOf (a : Header M) := a.2.2.2
def loadOf (Q : ℕ) (a : Header M) := Q * degOf a + volOf a

/-- None: degree. Others respectively: strictly below the quantile; equal;
equal and eligible. -/
abbrev DartStat := Option (Trial ⊕ Trial ⊕ Trial)

/-- None: volume. -/
abbrev Stat := Option DartStat

abbrev less (k : Trial) : DartStat := some (.inl k)
abbrev mass (k : Trial) : DartStat := some (.inr (.inl k))
abbrev eligible (k : Trial) : DartStat := some (.inr (.inr k))

def counts (Q : ℕ) (i : Fin M) (a : Header M) (j : Fin M) (b : Header M) :
    DartStat → Prop
  | none => True
  | some (.inl k) => j < targetsOf a k
  | some (.inr (.inl k)) => j = targetsOf a k
  | some (.inr (.inr k)) => j = targetsOf a k ∧
      Before j i (loadOf Q b) (loadOf Q a) ∧ b.1 = j

instance (Q : ℕ) (i j : Fin M) (a b : Header M) (s : DartStat) :
    Decidable (counts Q i a j b s) := by
  rcases s with _ | (k | (k | k)) <;> unfold counts <;> infer_instance

def weight (Q : ℕ) (e : Env (Fin M × Header M)) : Stat → ℕ
  | none => 1
  | some s => ∑ t : Port, if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0

def Check (Q : ℕ) (i : Fin M) (a : Header M) (z : Stat → ℕ) : Prop :=
  volOf a = z none ∧ degOf a = z (some none) ∧
  (∀ k, Hit i k (degOf a) (targetsOf a k)
    (z (some (less k))) (z (some (mass k)))) ∧
  Pick i (targetsOf a) (fun k => loadOf Q a < 1024 * Q * z (some (eligible k))) a.1

def system (M Q : ℕ) : Block.System M 4 (Header M) Stat where
  weight := weight Q
  bound e s := by
    cases s with
    | none => exact (by decide : 1 ≤ 4)
    | some s =>
      conv_rhs => rw [show 4 = ∑ _t : Port, (1:ℕ) by simp [Port]]
      exact sum_le_sum fun t _ => by split <;> decide
  check := Check Q

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)

abbrev total := Block.tot (system M Q) G p (h ∘ p)

theorem totalVol (i) : total G p Q h i none = vol p i := rfl

theorem census (i) (s : DartStat) :
    total G p Q h i (some s) =
      ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist G p i (fun j => counts Q i (h i) j (h j) s)]
  refine sum_congr rfl fun v _ => ?_
  split
  · next e =>
      rw [←e]
      rfl
  · rfl

theorem solution_iff :
    Block.Solution (system M Q) G p h ↔
    (∀ i, volOf (h i) = vol p i) ∧
    (∀ i, degOf (h i) = degree G p i) ∧
    (∀ i, targetsOf (h i) = targets G p i) ∧
    Rule G p Q (fun i => (h i).1) := by
  change (∀ i, Check Q i (h i) (total G p Q h i)) ↔ _
  simp only [Check, totalVol, census, counts, less, mass, eligible, ite_and, sum_ite_eq',
    mem_univ, ↓reduceIte, forall_and]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  simp only [hd, ← below.eq_def, hit_iff, ←funext_iff]
  refine and_congr_right fun ht => ?_
  have ht (i) : targetsOf (h i) = targets G p i := congrFun ht i
  have hl (i) : loadOf Q (h i) = load G p Q i := by rw [loadOf, hv, hd]; rfl
  have ok (i j : Fin M) : loadOf Q (h i) < 1024 * Q *
      (if Before j i (loadOf Q (h j)) (loadOf Q (h i)) then
        if (h j).1 = j then wt G p i j else 0 else 0) ↔
      Ok G p Q (fun j => (h j).1) i j := by
    rw [←ite_and, hl, hl, Ok, ← and_assoc]
    split
    · next e => simp [e]
    · next e => simp [e]
  simp only [ok, ht]
  rfl

theorem solved {n : V → Fin M} (hn : Injective n) : ∃! a, Block.Solution (system M Q) G p a := by
  have small (i) : vol p i ≤ M := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  obtain ⟨f, hf, uniq⟩ := rule G p Q
  let a (i) : Header M := (f i, ⟨vol p i, Nat.lt_succ_of_le (small i)⟩,
    ⟨degree G p i, Nat.lt_succ_of_le ((degree_le ..).trans (Nat.mul_le_mul_left _ (small i)))⟩,
    targets G p i)
  simp_rw [solution_iff]
  refine ⟨a, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩, fun b ⟨v, d, t, r⟩ => ?_⟩
  exact funext fun i => Prod.ext (congrFun (uniq _ r) i)
    (Prod.ext (Fin.ext (v i)) (Prod.ext (Fin.ext (d i)) (t i)))

/-! ## Local certificate  -/

abbrev sums (M : ℕ) := Parent.sumScheme M 4
abbrev Label (M : ℕ) := Block.Label (sums M) (Header M) Stat

def merge (r : Label M) : Fin M := r.1.1

def Test : Env (Fin M × Fin M × Label M) → Prop := Block.Test (sums M) (system M Q)

theorem stat_card : Nat.card Stat = 3074 := by
  simp [Nat.card_eq_fintype_card, Stat, DartStat, Trial]

def expn := 1028 + 30 * 3074

theorem card (M : ℕ) : Nat.card (Label M) ≤ (M+2)^expn := by
  rw [Nat.card_prod, Nat.card_fun, stat_card, expn, pow_add, pow_mul]
  apply Nat.mul_le_mul
  · simp only [Header, Nat.card_prod, Nat.card_fin, Nat.card_fun, Trial]
    rw [show 1028 = 1 + (1 + (2 + 1024)) from rfl, pow_add, pow_add, pow_add, pow_one]
    generalize 1024 = z
    exact Nat.mul_le_mul (Nat.le_add_right M 2) (Nat.mul_le_mul (Nat.le_succ _)
      (Nat.mul_le_mul (by rw [pow_two, mul_add, add_mul]; lia)
        (Nat.pow_le_pow_left (Nat.le_add_right M 2) z)))
  · generalize 3074 = z
    refine Nat.pow_le_pow_left ((sums M).card.trans ?_) _
    -- A statistic needs at most (M+6)^10 symbols. Bound M+6 by (M+2)^3.
    rw [show 30 = 3 * 10 from rfl, pow_mul]
    apply Nat.pow_le_pow_left
    calc
      M + 4 + 2 ≤ (M + 2) * 4 := by lia
      _ ≤ (M + 2) ^ 3 := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left 2 M) 2)

end Round

/-! ## Composing the rounds into a single certificate  -/

abbrev Label (M t : ℕ) := (Fin (t+1) → Fin M) × (Fin t → Round.Label M)

variable {M t : ℕ}

def Test (Q : ℕ) (e : Env (Fin M × Label M t)) : Prop :=
  e.self.2.1 0 = e.self.1 ∧
  ∀ i : Fin t,
    Round.Test Q (e.map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) ∧
    e.self.2.1 i.succ = Round.merge (e.self.2.2 i)

def key (r : Label M t) := r.1 (Fin.last t)

variable {V : Type} [Fintype V]

def Valid (G : Map V) (n : V → Fin M) (Q : ℕ) (s : V → Label M t) :=
  ∀ v, Test Q (G.env (fun v => (n v, s v)) v)

variable (G : Map V) (n : V → Fin M)

theorem certificate (hn : Injective n) (Q b : ℕ) {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    (∃! s : V → Label M (4096*b), Valid G n Q s) ∧
    ∀ s : V → Label M (4096*b), Valid G n Q s → Cut G n (key ∘ s) a K := by
  let P := {p // Led G n p}
  have solve (p : P) := Round.solved G p.val Q hn
  choose c ok uniq using fun p : P =>
    Block.compile (Round.sums M) hn p.property (solve p)
  choose h valid eq using fun p : P =>
    Block.Valid.solution (ok p) hn p.property (solve p).exists
  let f (p : P) i := (h p i).1
  have step (p : P) : Step G p.val Q (f p) := ((Round.solution_iff ..).mp (valid p)).2.2.2.step
  let init : P := ⟨n, .base _ _ hn⟩
  let go (p : P) : P := ⟨fun v => f p (p.val v), (step p).led p.property⟩
  let p : ℕ → P := Nat.rec init (fun _ => go)
  have peq (i) (v) : (p (i+1)).val v = Round.merge (c (p i) v) :=
    congrArg Prod.fst (congrFun (eq (p i)).symm v)
  let t := 4096*b
  let s (v) : Label M t := (fun i => (p i.val).val v, fun i => c (p i.val) v)
  have hs : Valid G n Q s := fun v => ⟨rfl, fun i => ⟨ok (p i.val) v, peq i.val v⟩⟩
  have only (w : V → Label M t) (hw : Valid G n Q w) : w = s := by

    let correct (i : Fin (t+1)) := (fun v => (w v).1 i) = (p i.val).val
    have rd (i : Fin t) (hi : correct i.castSucc) : (fun v => (w v).2 i) = c (p i.val) := by
      apply uniq (p i.val)
      have hi : (fun v => (w v).1 i.castSucc) = (p i.val).val := hi
      rw [←hi]
      exact fun v => ((hw v).2 i).1
    have all (i : Fin (t+1)) : correct i := by
      induction i using Fin.induction with
      | zero => exact funext fun v => (hw v).1
      | succ i ih =>
          refine funext fun v => (((hw v).2 i).2.trans ?_).trans (peq i.val v).symm
          exact congrArg Round.merge (congrFun (rd i ih) v)
    funext v
    exact Prod.ext (funext fun i => congrFun (all i) v) (funext fun i => congrFun (rd i (all _)) v)
  refine ⟨⟨s, hs, only⟩, fun w hw => ?_⟩
  rw [only w hw]
  exact iterates G n hn (fun i => (p i).val) rfl (fun i _ => ⟨_, step (p i), rfl⟩) ha hb hK

def scheme (M Q b : ℕ) {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) : SepScheme M a K where
  alphabet := Label M (4096*b)
  finite := inferInstance
  test := Test Q
  key := key
  valid {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).1
  cut {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).2

theorem card (M t : ℕ) : Nat.card (Label M t) ≤ (M+2)^(t+1 + Round.expn * t) := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_fin, pow_add (M+2), pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right M 2) _)
    (Nat.pow_le_pow_left (Round.card M) _)

end Separator

open Separator in
theorem HasSeparator.assemblyStep : HasSeparator where
  scheme a := by
    let Q := 2*a
    let b := 4*Q
    have hb : 4 * Q ≤ 2^b := (Nat.lt_two_pow_self).le
    refine ⟨1025^(4096*b) * (Q*4+1), _, ?_, fun M =>
      ⟨Separator.scheme M Q b le_rfl hb le_rfl, Separator.card M (4096*b)⟩⟩
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
