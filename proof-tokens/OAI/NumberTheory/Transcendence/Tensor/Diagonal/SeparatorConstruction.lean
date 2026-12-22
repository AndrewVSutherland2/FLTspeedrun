-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorProgress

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

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function Finset
section
abbrev Trial := Fin 1024

variable {M : ℕ}
def Hit (fallback : Fin M) (k : Trial) (d : ℕ) (x : Fin M) (below mass : ℕ)  :=
  (d = 0 → x = fallback) ∧
  (d ≠ 0 → 1024 * below ≤ k.val * d ∧ k.val * d < 1024 * (below + mass))

section histogram
variable (w : Fin M → ℕ)
def below (x : Fin M)  := ∑ j, if j < x then w j else 0
theorem below_plus x : below w x + w x = ∑ j, if j ≤ x then w j else 0 := by
  rw [below, show w x = ∑ j, if j = x then w j else 0 by simp, ←sum_add_distrib]
  apply sum_congr rfl
  intro 
  split_ifs <;> omega

theorem below_lt {x y } (h : x < y) : below w x + w x ≤ below w y := by
  rw [below_plus]
  apply sum_le_sum
  intro 
  split_ifs <;> omega

theorem hit i k : ∃! x, Hit i k (∑ j, w j) x (below w x) <| w x := by
  by_cases hd : ∑ j, w j = 0
  simp [Hit, hd]
  obtain ⟨x, hx, hx'⟩ := Parent.window _ _ <| by
    rw [← mul_sum]
    exact Nat.mul_lt_mul_of_pos_right k.isLt <| Nat.pos_of_ne_zero hd
  simp only [← mul_ite_zero, ← mul_sum, ← mul_add, ← below.eq_def] at hx hx'
  use x, ⟨fun e => (hd e).elim, fun _ => .intro hx hx'⟩
  intro y hy
  obtain  := hy.2 hd
  rcases lt_trichotomy y x with lt|eq|gt
  have := below_lt w lt; omega
  assumption
  have := below_lt w gt; omega

def quantile (i : Fin M) (k : Trial)  := (hit w i k).exists.choose
theorem hit_iff i k x :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun h => (hit ..).unique h (hit ..).exists.choose_spec,
   fun e => e.symm ▸ (hit ..).exists.choose_spec⟩

theorem heavy_quantile i x (h : ∑ j, w j < 1024 * w x) : ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  let t := below w x + w x
  have ht : t ≤ d
  rw [show t = _ from below_plus ..]
  apply sum_le_sum
  intro 
  split <;> omega
  have hd : 0 < d
  omega
  let k := (1024*t-1)/d
  use ⟨k, (Nat.div_lt_iff_lt_mul hd).mpr <| by omega⟩, (hit_iff ..).mp ⟨fun e => (hd.ne' e).elim,
    fun _ => ?_⟩
  have k1 : k*d ≤ 1024*t-1 := Nat.div_mul_le_self ..
  have k2  := (Nat.div_lt_iff_lt_mul hd).mp <| Nat.lt_succ_self k
  grind 
end histogram

def Pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) (x : Fin M)  :=
  (∀ k, ¬P k) ∧ x = i ∨
  ∃ k, P k ∧ x = q k ∧ ∀ l, P l → k ≤ l

theorem pick i (q : Trial → Fin M) P : ∃! x, Pick i q P x := by
  by_cases h : ∃ k, P k
  obtain ⟨k, hk, min⟩ := wellFounded_lt.has_min _ h
  use q k, .inr ⟨k, hk, rfl, fun l hl => not_lt.mp <| min l hl⟩
  rintro y (⟨no, _⟩ | ⟨l, hl, rfl, min'⟩)
  exact (no k hk).elim
  rw [le_antisymm (min' k hk) <| not_lt.mp <| min l hl]
  simp_all [Pick]

/-- Greater load, then lower name first. -/
abbrev Before (i j : Fin M) (h h' : ℕ) := h' < h ∨ h = h' ∧ i < j
theorem before_wf (h : Fin M → ℕ) : WellFounded fun i j => Before i j (h i) <| h j := by
  let r i j := Before i j (h i) <| h j
  have : IsTrans _ r := ⟨by omega⟩
  have : Std.Irrefl r := ⟨by omega⟩
  exact Finite.wellFounded_of_trans_of_irrefl r

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
def targets (i : Fin M) : Trial → Fin M := quantile (wt G p i) i
def Ok (f : Fin M → Fin M) (i j : Fin M)  :=
  Before j i (load G p Q j) (load G p Q i) ∧ f j = j ∧
  load G p Q i < 1024 * Q * wt G p i j

def Rule (f : Fin M → Fin M)  :=
  ∀ i, Pick i (targets G p i) (fun k => Ok G p Q f i <| targets G p i k) <| f i
theorem rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty <| Fin M
  use id, isEmptyElim, fun _ _ => funext isEmptyElim
  let q := targets G p
  let P f i k := Ok G p Q f i <| q i k
  let F f i := (pick i (q i) <| P f i).exists.choose
  have hF f i : Pick i _ _ <| F f i := (pick ..).exists.choose_spec

  obtain ⟨f, hf, uniq⟩ := by
    apply triangular (before_wf <| load G p Q) F
    intro i f g h
    apply (pick ..).unique <| hF ..
    have : P f i = P g i := funext fun k => by
      dsimp [P, Ok]
      grind
    grind
  refine ⟨f, fun i => ?_, fun g hg => uniq g fun i => ?_⟩
  grind
  exact (pick ..).unique (hg i) <| hF ..

theorem targeted i j (h : load G p Q i < 1024 * Q * wt G p i j) : ∃ k, j = targets G p i k := by
  apply heavy_quantile
  apply lt_of_not_ge
  intro le
  apply h.not_ge
  rw [mul_comm 1024 Q, mul_assoc]
  exact (Nat.mul_le_mul_left Q le).trans <| Nat.le_add_right ..

variable {G p Q} {f : Fin M → Fin M}
theorem Rule.light (h : Rule G p Q f) i j (hi : f i = i) (hj : f j = j)
    (first : Before j i (load G p Q j) <| load G p Q i) : 1024 * Q * wt G p i j ≤ load G p Q i := by
  by_contra! gt
  obtain ⟨k, rfl⟩ := targeted G p Q i j gt
  rcases h i with ⟨no, _⟩ | ⟨l, ok, e, _⟩
  exact no k ⟨first,hj,gt⟩
  have := ok.1
  grind

theorem Rule.step (h : Rule G p Q f) : Step G p Q f := by
  have ok i (hi : f i ≠ i) : Ok G p Q f i <| f i
  rcases h i with ⟨_, e⟩ | ⟨_, ok, e, _⟩
  exact (hi e).elim
  rwa [e]
  refine ⟨fun i => ?_, fun i e => (ok i e).2.2, ?_⟩
  by_cases e : f i = i
  rw [e, e]
  exact (ok i e).2.1
  intro i j hi hj
  by_cases he : i = j
  simp [wt, he]
  by_cases first : Before j i (load G p Q j) <| load G p Q i
  exact h.light i j hi hj first
  rw [wt_symm]
  apply (h.light j i hj hi <| by omega).trans
  omega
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
def mask (e : Env <| Fin M × A) : Env A :=
  ⟨e.self.2, fun t => if (e.nbr t).1.1 = e.self.1 then
    ((e.nbr t).1.2, (e.nbr t).2) else (e.self.2, t)⟩

theorem masked (G : Map V) (p : V → Fin M) (L : V → A) i (x : {v // p v = i}) :
    mask (G.env (fun v => (p v, L v)) x) =
      (G.induce _).env (fun v => L v.val) x := by
  refine Env.ext rfl ?_
  funext t
  simp  [mask, Map.env_self, Map.env_nbr, x.property]
  split
  next h => rw [G.induce_flip_of_pos _ _ h]
  next h => rw [G.induce_flip_of_neg _ _ h]

variable {G : Map V} {n p : V → Fin M}
theorem fiberRoot (hn : Injective n) (hp : Led G n p) i (x : {v // p v = i}) :
    ∃! y : {v // p v = i}, decide (n y = p y) = true := by
  simp  [decide_eq_true_eq, show ∀ y : {v // p v = i}, p y = i from Subtype.property]
  obtain ⟨y, hy, hy'⟩ := hp.leader x
  use ⟨y, hy.trans x.property⟩, hy'.trans x.property, fun _ h => Subtype.ext <| hn <| h.trans
    (hy'.trans x.property).symm

section aggregate
variable {B : ℕ} (S : SumScheme M B)
def Checks (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a : V → S.alphabet)  :=
  ∀ v, S.test (mask <| G.env (fun v => (p v, a v)) v) (decide <| n v = p v) <| w v
def onFiber (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    i (b : {v // p v = i} → S.alphabet)  :=
  ∀ x, S.test ((G.induce _).env b x) (decide <| n x = p x) <| w x

theorem checks_iff G n p (w : V → ℕ) a :
    Checks S G n p w a ↔ ∀ i, onFiber S G n p w i fun v => a v.val := by
  simp_rw [onFiber, ← masked]
  use fun h _ v => h v, fun h v => h _ ⟨v, rfl⟩

variable [Fintype V]
theorem chk (hn : Injective n) (hp : Led G n p) w (hw : ∀ v, w v ≤ B) :
    ∃! a, Checks S G n p w a := by
  have each i : ∃! b, onFiber S G n p w i b
  cases isEmpty_or_nonempty {v // p v = i} with
  | inl  => use isEmptyElim, isEmptyElim, fun _ _ => Subsingleton.elim ..
  | inr h =>
    obtain ⟨x⟩ := h
    apply S.valid _ _ _ (fiberRoot hn hp i x) (hp.part i) _ fun y => hw y
    simpa using Nat.card_le_card_of_injective (fun y : {v // p v = i} => n y)
      <| hn.comp Subtype.val_injective
  choose b hb uniq using each
  let a v := b _ ⟨v, rfl⟩
  simp_rw [checks_iff]
  refine ⟨a, fun i => ?_, fun a' h => funext fun v => congrFun (uniq _ _ <| h _) ⟨v, rfl⟩⟩
  have : (fun x => a x.val) = b i
  funext 
  grind
  grind

theorem total (hn : Injective n) (hp : Led G n p) w {a} (ha : Checks S G n p w a) v :
    S.total (a v) = ∑ u, if p u = p v then w u else 0 := by
  let x : {u // p u = p v} := .mk v rfl
  apply (S.sound _ _ (fiberRoot hn hp _ x) _
    _ ((checks_iff ..).mp ha _) x).trans
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm
end aggregate

/-- A system of equations for the headers. -/
structure System M B (A St : Type) where
  weight : Env (Fin M × A) → St → ℕ
  bound : ∀ e s, weight e s ≤ B
  check : Fin M → A → (St → ℕ) → Prop

variable {B : ℕ} {St : Type} (S : SumScheme M B) (R : System M B A St)
def pay (G : Map V) (p : V → Fin M) (a : V → A) (s : St) (v : V)  :=
  R.weight (G.env (fun u => (p u, a u)) v) s
def tot [Fintype V] (G : Map V) (p : V → Fin M) (a : V → A) (i : Fin M) (s : St)  :=
  ∑ v, if p v = i then pay R G p a s v else 0
def Solution [Fintype V] (G : Map V) (p : V → Fin M) (h : Fin M → A)  :=
  ∀ i, R.check i (h i) <| tot R G p (h ∘ p) i
abbrev Label (A St : Type) := A × (St → S.alphabet)
def Test (e : Env <| Fin M × Fin M × Label S A St)  :=
  let head := e.map fun r => (r.2.1, r.2.2.1)
  (∀ t, (head.nbr t).1.1 = head.self.1 → head.self.2 = (head.nbr t).1.2) ∧
  (∀ s, S.test (mask <| e.map fun r => (r.2.1, r.2.2.2 s))
    (decide <| e.self.1 = head.self.1) <| R.weight head s) ∧
  R.check head.self.1 head.self.2 fun s => S.total <| e.self.2.2.2 s

def Valid (G : Map V) (n p : V → Fin M) (c : V → Label S A St)  :=
  ∀ v, Test S R <| G.env (fun u => (n u, p u, c u)) v

variable {S R} {c : V → Label S A St}
theorem Valid.agree (hc : Valid S R G n p c) (hp : Led G n p) x y (eq : p x = p y) :
    (c x).1 = (c y).1 := by
  apply (hp.part _ ⟨x, eq⟩ ⟨y, rfl⟩).const fun v => (c v).1
  intro d
  by_cases e : p (G.flip (d.1.val, d.2)).1 = p y
  exact G.induce_flip_of_pos _ d e ▸ (hc d.1).1 d.2 (e.trans d.1.property.symm)
  rw [G.induce_flip_of_neg _ d e]

theorem Valid.chk (hc : Valid S R G n p c) s :
    Checks S G n p (pay R G p (fun v => (c v).1) s) fun v => (c v).2 s := fun v => (hc v).2.1 s

variable [Fintype V]
theorem Valid.solution (hc : Valid S R G n p c)
    (hn : Injective n) (hp : Led G n p) (exists_sol : ∃ h, Solution R G p h) :
    ∃ h, Solution R G p h ∧ (fun v => (c v).1) = h ∘ p := by
  classical
  obtain ⟨h₀, h₀ok⟩ := exists_sol
  let h i := if e : ∃ v, p v = i then (c e.choose).1 else h₀ i
  have eq v : (c v).1 = h (p v)
  have e : ∃ u, p u = p v := .intro v rfl
  simpa [show h _ = _ from dite_eq_left e] using hc.agree hp v _ e.choose_spec.symm
  have eq' : (fun v => (c v).1) = h ∘ p := funext eq
  refine ⟨h, fun i => ?_, eq'⟩
  by_cases e : ∃ v, p v = i
  obtain ⟨v, rfl⟩ := e
  rw [← eq v, ← eq']
  have totals : (fun s => S.total _) = tot R G p _ _ :=
    funext fun s => total S hn hp _ (hc.chk s) v
  exact totals ▸ (hc v).2.2
  have totals : tot R G p (h ∘ p) i = tot R G p (h₀ ∘ p) i
  grind [tot]
  simpa  [totals, show h i = _ from dite_eq_right e] using h₀ok i

variable (S)
theorem compile (hn : Injective n) (hp : Led G n p) (ok : ∃! h, Solution R G p h) :
    ∃! c, Valid S R G n p c := by
  obtain ⟨h, hh⟩ := ok.exists
  choose payCert pass uniq using fun s =>
    chk S hn hp (pay R G p _ s) fun _ => R.bound ..
  let c v := (h <| p v, fun s => payCert s v)
  refine ⟨c, fun v => ⟨fun _ e => congrArg h e.symm, fun s => pass .., ?_⟩, ?_⟩
  exact (funext fun s => total S hn hp _ (pass s) v).symm ▸ hh _
  intro d hd
  obtain ⟨h', hh', eq⟩ := hd.solution hn hp ok.exists
  obtain rfl := ok.unique hh hh'
  funext v
  exact Prod.ext (congrFun eq v) <| funext fun s => congrFun (uniq s _ <| eq ▸ hd.chk s) v
end Block
/-!
## Local certificate for a separator round

We instantiate the block-aggregate compiler for the bounded-arity decision
rule.
-/

namespace Round
variable {M : ℕ}
/-- Next key, volume, degree and quantiles. -/
abbrev Header M := Fin M × Fin (M+1) × Fin (4*M+1) × (Trial → Fin M)
def volOf (a : Header M)  := a.2.1.val
def degOf (a : Header M)  := a.2.2.1.val
def targetsOf (a : Header M) := a.2.2.2
def loadOf Q (a : Header M) := Q * degOf a + volOf a

/-- None: degree. Others respectively: strictly below the quantile; equal;
equal and eligible. -/
abbrev DartStat := Option <| Trial ⊕ Trial ⊕ Trial

/-- None: volume. -/
abbrev Stat := Option DartStat
abbrev less (k : Trial) : DartStat := some <| .inl k
abbrev mass (k : Trial) : DartStat := some <| .inr <| .inl k
abbrev eligible (k : Trial) : DartStat := some <| .inr <| .inr k
def counts (Q : ℕ) (i : Fin M) (a : Header M) (j : Fin M) (b : Header M) :
    DartStat → Prop
  | none => True
  | some <| .inl k => j < targetsOf a k
  | some <| .inr <| .inl k => j = targetsOf a k
  | some <| .inr <| .inr k => j = targetsOf a k ∧
      Before j i (loadOf Q b) (loadOf Q a) ∧ b.1 = j

instance (Q ) i j (a b : Header M) s :
    Decidable <| counts Q i a j b s := by
  rcases s with _ | (k | (k | k)) <;> unfold counts <;> infer_instance

def weight (Q : ℕ) (e : Env <| Fin M × Header M) : Stat → ℕ
  | none => 1
  | some s => ∑ t , if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0

def Check (Q : ℕ) (i : Fin M) (a : Header M) (z : Stat → ℕ)  :=
  volOf a = z none ∧ degOf a = z (some none) ∧
  (∀ k, Hit i k (degOf a) (targetsOf a k)
    (z <| some <| less k) <| z <| some <| mass k) ∧
  Pick i (targetsOf a) (fun k => loadOf Q a < 1024 * Q * z (some <| eligible k)) a.1

def system (M Q : ℕ) : Block.System M 4 (Header M) Stat where
  weight := weight Q
  bound e s := by
    cases s with
    | none => exact (by decide : 1 ≤ 4)
    | some  =>
      exact show 4 = ∑ _t : Port, 1 by simp  ▸ sum_le_sum fun t _ => by split <;> omega
  check := Check Q

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)

abbrev total := Block.tot (system M Q) G p <| h ∘ p
theorem totalVol i : total G p Q h i none = vol p i := rfl
theorem census i s :
    total G p Q h i (some s) =
      ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist ..]
  apply sum_congr rfl
  intro v _
  split
  next e =>
    rw [←e]
    rfl
  rfl

theorem solution_iff :
    Block.Solution (system M Q) G p h ↔
    (∀ i, volOf (h i) = vol p i) ∧
    (∀ i, degOf (h i) = degree G p i) ∧
    (∀ i, targetsOf (h i) = targets G p i) ∧
    Rule G p Q fun i => (h i).1 := by
  change (∀ i, Check ..) ↔ _
  simp only [Check, totalVol, census, counts, less, mass, eligible, ite_and, sum_ite_eq',
    mem_univ, reduceIte, forall_and]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  simp only [hd, ← below.eq_def, hit_iff, ←funext_iff]
  apply and_congr_right
  intro ht
  have ht i  := congrFun ht i
  have hl i : loadOf Q (h i) = load G p Q i
  rw [loadOf, hv, hd]; rfl
  have ok i j : loadOf Q (h i) < 1024 * Q *
      (if Before j i (loadOf Q <| h j) <| loadOf Q <| h i then
        if (h j).1 = j then wt G p i j else 0 else 0) ↔
      Ok G p Q (fun j => (h j).1) i j
  rw [Ok]
  grind
  simp only [ok, ht]
  rfl

theorem solved {n : V → Fin M} (hn : Injective n) : ∃! a, Block.Solution (system M Q) G p a := by
  have small i : vol p i ≤ M
  rw [vol_card]
  simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
    <| hn.comp Subtype.val_injective
  obtain ⟨f, hf, uniq⟩ := rule G ..
  let a i : Header M := (f i, ⟨_, Nat.lt_succ_of_le <| small i⟩,
    ⟨degree G .., Nat.lt_succ_of_le <| (degree_le ..).trans <| Nat.mul_le_mul_left _ <| small i⟩,
    targets G p i)
  simp_rw [solution_iff]
  use a, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩
  rintro b ⟨v, d, t, r⟩
  exact funext fun i => Prod.ext (congrFun (uniq _ r) i)
    <| Prod.ext (Fin.ext <| v i) <| Prod.ext (Fin.ext <| d i) <| t i

/-! ## Local certificate  -/

abbrev sums M := Parent.sumScheme M 4
abbrev Label M := Block.Label (sums M) (Header M) Stat
def merge (r : Label M)  := r.1.1
def Test : Env (Fin M × Fin M × Label M) → Prop := Block.Test _ <| system M Q
theorem stat_card : Nat.card Stat = 3074 := by
  simp 

def expn := 1028 + 30 * 3074
theorem card M : Nat.card (Label M) ≤ (M+2)^expn := by
  rw [Nat.card_prod, Nat.card_fun, stat_card, expn, pow_add, pow_mul]
  apply Nat.mul_le_mul
  simp only [Header, Nat.card_prod, Nat.card_fin, Nat.card_fun, Trial]
  rw [show 1028 = 1 + (1 + (2 + 1024)) from rfl, pow_add, pow_add, pow_add, pow_one]
  generalize 1024 = z
  apply Nat.mul_le_mul _ <| Nat.mul_le_mul (by omega)
    <| Nat.mul_le_mul (by rw [pow_two, mul_add, add_mul]; omega)
      <| Nat.pow_le_pow_left (by omega) z
  omega
  refine Nat.pow_le_pow_left ((sums M).card.trans ?_) _
  grind 
end Round

/-! ## Composing the rounds into a single certificate  -/

abbrev Label M t := (Fin (t+1) → Fin M) × (Fin t → Round.Label M)

variable {M t : ℕ}
def Test (Q : ℕ) (e : Env <| Fin M × Label M t)  :=
  e.self.2.1 0 = e.self.1 ∧
  ∀ i ,
    Round.Test Q (e.map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) ∧
    e.self.2.1 i.succ = Round.merge (e.self.2.2 i)

def key (r : Label M t) := r.1 <| Fin.last t

variable {V : Type} [Fintype V]
def Valid (G : Map V) (n : V → Fin M) Q (s : V → Label M t) :=
  ∀ v, Test Q <| G.env (fun v => (n v, s v)) v

variable (G : Map V) (n : V → Fin M)
theorem certificate (hn : Injective n) Q b {a K } (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    (∃! s : V → Label M (4096*b), Valid G n Q s) ∧
    ∀ s : V → Label M (4096*b), Valid G n Q s → Cut G n (key ∘ s) a K := by
  let P := {p // Led G n p}
  have solve (p : P) := Round.solved G p.val Q hn
  choose c ok uniq using fun p  =>
    Block.compile _ hn p.property <| solve p
  choose h valid eq using fun p  =>
    Block.Valid.solution (ok p) hn p.property (solve p).exists
  have step p  := ((Round.solution_iff ..).mp <| valid p).2.2.2.step
  let go p : P := ⟨_, (step p).led p.property⟩
  let p : ℕ → P := Nat.rec ⟨n, .base _ _ hn⟩ fun _ => go
  have peq i v  :=
    congrArg Prod.fst <| congrFun (eq <| p i).symm v
  let s v : Label M <| 4096*b := (fun i => (p i.val).val v, fun i => c (p i.val) v)
  have only w (hw : Valid G n Q w) : w = s
  let correct i := (fun v => (w v).1 i) = (p i.val).val
  have rd i (hi : correct i.castSucc) : (fun v => (w v).2 i) = c (p i.val)
  apply uniq _
  exact hi ▸ fun v => ((hw v).2 i).1
  have all i : correct i
  induction i using Fin.induction with
  | zero => exact funext fun v => (hw v).1
  | succ i ih =>
      refine funext fun v => (((hw v).2 i).2.trans ?_).trans (peq ..).symm
      exact congrArg Round.merge <| congrFun (rd i ih) v
  funext v
  exact Prod.ext (funext fun i => congrFun (all i) v) <| funext fun i => congrFun (rd i <| all _) v
  use .intro s (fun v => ⟨rfl, fun i => ⟨ok .., peq ..⟩⟩) only
  intro w hw
  exact only w hw ▸ iterates G n hn _ rfl (fun i _ => ⟨_, step _, rfl⟩) ha hb hK

def scheme M Q b {a K } (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) : SepScheme M a K := .mk _ inferInstance _ key (fun {V} _ G n
      hn => by
        let := Fintype.ofFinite V
        exact (certificate G n hn Q b ha hb hK).1) fun {V} _ G n hn => by
        let := Fintype.ofFinite V
        exact (certificate G n hn Q b ha hb hK).2

theorem card M t : Nat.card (Label M t) ≤ (M+2)^(t+1 + Round.expn * t) := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_fin, pow_add <| M+2, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) <| Nat.pow_le_pow_left (Round.card M) _
end Separator

open Separator in
theorem HasSeparator.assemblyStep : HasSeparator where
  scheme a := by
    refine ⟨_, _, ?_, fun M =>
      ⟨Separator.scheme M _ _ le_rfl Nat.lt_two_pow_self.le le_rfl, Separator.card ..⟩⟩
    exact Nat.mul_pos (Nat.pow_pos <| by decide) <| Nat.succ_pos _
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
