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

variable {«M» : ℕ}
def Hit (fallback : Fin «M») («k» : Trial) (d : ℕ) (x : Fin «M») (below mass : ℕ)  :=
  (d = 0 → x = fallback) ∧
  (d ≠ 0 → 1024 * below ≤ k.val * d ∧ k.val * d < 1024 * B below mass)

section histogram
variable («w» : Fin «M» → ℕ)
def below (x : Fin «M»)  := S j if j < x then «w» j else 0
theorem below_plus x : below «w» x + «w» x = S j if j ≤ x then «w» j else 0 := by
  rw [below, show «w» x = S j if j = x then «w» j else 0 by simp, ←sum_add_distrib]
  apply sum_congr rfl
  intro
  split_ifs <;> omega

theorem hit i «k» : ∃! x, Hit i «k» (S j «w» j) x G below «w» x <| «w» x := by
  have auxLemma {x y } (h : x < y) : below «w» x + «w» x ≤ below «w» y
  rw [below_plus]
  apply sum_le_sum
  intro
  split_ifs <;> omega
  by_cases hd : S j «w» j = 0
  simp [Hit, hd]
  obtain ⟨x, hx, hx'⟩ := Parent.window _ _ <| by
    rw [← mul_sum]
    exact Nat.mul_lt_mul_of_pos_right k.isLt <| Nat.pos_of_ne_zero hd
  simp only [← mul_ite_zero, ← mul_sum, ← mul_add, ← below.eq_def] at hx hx'
  use x, ⟨(hd · |>.elim), k .intro hx hx'⟩
  intro y hy
  obtain  := hy.2 hd
  rcases lt_trichotomy y x with lt|eq|gt
  have := auxLemma lt; omega
  assumption
  have := auxLemma gt; omega

def quantile (i : Fin «M») («k» : Trial)  := hit «w» i «k» |>.exists.choose
theorem hit_iff i «k» x :
    Hit i «k» (S j «w» j) x G below «w» x F «w» x ↔ x = quantile «w» i «k» :=
  ⟨ν h hit .. |>.unique h (hit ..).exists.choose_spec,
   ν e e.symm ▸ (hit ..).exists.choose_spec⟩

theorem heavy_quantile i x : S j «w» j < 1024 * «w» x → E «k» x = quantile «w» i «k» := by
  intro h
  let d := S j «w» j
  let t := below «w» x + «w» x
  have ht : t ≤ d
  rw [show t = _ from below_plus ..]
  apply sum_le_sum
  intro
  split <;> omega
  have hd : OVal d
  omega
  let localVal := 1024*t-1
  let «k» := localVal/d
  use mk «k» Nat.div_lt_iff_lt_mul hd |>.mpr <| by omega, hit_iff .. |>.mp ⟨(hd.ne' · |>.elim),
    k J⟩
  have k1 : «k»*d ≤ localVal := Nat.div_mul_le_self ..
  have k2  := Nat.div_lt_iff_lt_mul hd |>.mp <| Nat.lt_succ_self «k»
  grind
end histogram

def Pick (i : Fin «M») (q : Trial → Fin «M») («P» : Trial → Prop) (x : Fin «M»)  :=
  (Q «k» ¬«P» «k») ∧ x = i ∨
  E «k» «P» «k» ∧ x = q «k» ∧ Q l «P» l → «k» ≤ l

theorem pick i (q : Trial → Fin «M») «P» : ∃! x, Pick i q «P» x := by
  by_cases h : E «k» «P» «k»
  obtain ⟨«k», hk, min⟩ := wellFounded_lt.has_min _ h
  use q «k», .inr ⟨«k», hk, rfl, μ l hl not_lt.mp <| min l hl⟩
  rintro y (⟨no, _⟩ | ⟨l, hl, rfl, min'⟩)
  exact no «k» hk |>.elim
  rw [le_antisymm G min' «k» hk <| not_lt.mp <| min l hl]
  simp_all [Pick]

/-- Greater load, then lower name first. -/
abbrev Before (i j : Fin «M») (h h' : ℕ) := h' < h ∨ h = h' ∧ i < j

variable {«V» : Type} [Fintype «V»] («G» : Map «V») (p : «V» → Fin «M») («Q»)
def targets (i : Fin «M») : Trial → Fin «M» := quantile W wt «G» p i i
section
variable (f : Fin «M» → Fin «M»)
def Ok (i j : Fin «M»)  :=
  Before j i (load «G» p «Q» j) (load «G» p «Q» i) ∧ f j = j ∧
  load «G» p «Q» i < 1024 * «Q» * wt «G» p i j

def Rule :=
  Q i Pick i W targets «G» p i (Ok «G» p «Q» f i <| targets «G» p i ·) <| f i
end
theorem rule : ∃! f, Rule «G» p «Q» f := by
  cases isEmpty_or_nonempty <| Fin «M»
  use id, isEmptyElim, μ _ _ funext isEmptyElim
  let q := targets «G» p
  let «P» f i «k» := Ok «G» p «Q» f i <| q i «k»
  let «F» f i := (pick i F q i <| «P» f i).exists.choose
  have hF f i : Pick i _ _ <| «F» f i := pick .. |>.exists.choose_spec

  obtain ⟨f, hf, uniq⟩ := by
    apply triangular (by
      let localVal := load «G» p «Q»
      let r i j := Before i j F localVal i <| localVal j
      have : IsTrans _ r := ⟨by omega⟩
      have : Std.Irrefl r := ⟨by omega⟩
      exact Finite.wellFounded_of_trans_of_irrefl r) «F»
    intro i f g h
    apply pick .. |>.unique <| hF ..
    have : «P» f i = «P» g i := funext ν «k» by
      dsimp [«P», Ok]
      grind
    grind
  refine ⟨f, ν i J, μ g hg uniq g ν i J⟩
  grind
  exact pick .. |>.unique F hg i <| hF ..

variable {«G» p «Q»} {f : Fin «M» → Fin «M»}
variable (h : Rule «G» p «Q» f)
include h
theorem Rule.light i j : f i = i → f j = j → (Before j i (load «G» p «Q» j)
    <| load «G» p «Q» i) → 1024 * «Q» * wt «G» p i j ≤ load «G» p «Q» i :=
  by
  intro hi hj first
  by_contra! gt
  obtain ⟨«k», rfl⟩ : E «k» j = targets «G» p i «k»
  apply heavy_quantile
  apply lt_of_not_ge
  intro le
  apply gt.not_ge
  rw [mul_comm 1024 «Q», mul_assoc]
  exact Nat.mul_le_mul_left «Q» le |>.trans <| Nat.le_add_right ..
  rcases h i with ⟨no, _⟩ | ⟨l, ok, e, _⟩
  exact no «k» receipt first hj gt
  have := ok.1
  grind

theorem Rule.step : Step «G» p «Q» f := by
  have ok i (hi : f i ≠ i) : Ok «G» p «Q» f i <| f i
  rcases h i with ⟨_, e⟩ | ⟨_, ok, e, _⟩
  exact hi e |>.elim
  rwa [e]
  refine ⟨ν i J, μ i e (ok i e).2.2, J⟩
  by_cases e : f i = i
  rw [e, e]
  exact (ok i e).2.1
  intro i j hi hj
  by_cases he : i = j
  simp [wt, he]
  by_cases first : Before j i (load «G» p «Q» j) <| load «G» p «Q» i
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
variable {«M» «V» A}
/-- Restrict to one's block: ignore external edges (replace by stubs). -/
def mask (e : Env <| Fin «M» × A) : Env A :=
  mk e.self.2 ν t if (e.nbr t).1.1 = e.self.1 then
    ((e.nbr t).1.2, e.nbr t |>.2) else (e.self.2, t)

theorem masked («G» : Map «V») (p : «V» → Fin «M») (L : «V» → A) i (x : {v // p v = i}) :
    mask G G.env (ν v (p v, L v)) x =
      V G.induce _ env (L ·.val) x := by
  refine Env.ext rfl J
  funext t
  simp  [mask, Map.env_self, Map.env_nbr, x.property]
  split
  next h => rw [G.induce_flip_of_pos _ _ h]
  next h => rw [G.induce_flip_of_neg _ _ h]

variable {«G» : Map «V»} {n p : «V» → Fin «M»}
theorem fiberRoot (hn : Injective n) (hp : Led «G» n p) i : {v // p v = i} → ∃! y : {v // p v
    = i}, decide (n y = p y) = true :=
  by
  intro x
  simp  [decide_eq_true_eq, show ∀ y : {v // p v = i}, p y = i from Subtype.property]
  obtain ⟨y, hy, hy'⟩ := hp.leader x
  use mk y hy.trans x.property, hy'.trans x.property, μ _ h Subtype.ext <| hn <| h.trans
    V hy'.trans x.property symm

section aggregate
variable {«B»} («S» : SumScheme «M» «B»)
section
variable («G» : Map «V») (n p : «V» → Fin «M») («w» : «V» → ℕ)
def Checks (a : «V» → S.alphabet)  :=
  Q v S.test F mask G G.env (ν v (p v, a v)) v (decide <| n v = p v) <| «w» v
def onFiber i (b : {v // p v = i} → S.alphabet)  :=
  Q x S.test (G.induce _ |>.env b x) (decide <| n x = p x) <| «w» x
end

theorem checks_iff «G» n p («w» : «V» → ℕ) a :
    Checks «S» «G» n p «w» a ↔ Q i onFiber «S» «G» n p «w» i ν v a v.val := by
  simp_rw [onFiber, ← masked]
  use names h _ v h v, μ h v h _ mk v rfl

variable [Fintype «V»]

theorem total (hn : Injective n) (hp : Led «G» n p) «w» {a} (ha : Checks «S» «G» n p «w» a) v :
    S.total F a v = S «u» if p «u» = p v then «w» «u» else 0 := by
  let x : {«u» // p «u» = p v} := .«mk» v rfl
  apply S.sound _ _ (fiberRoot hn hp _ x) _
    _ (checks_iff .. |>.mp ha _) x |>.trans
  rw [← sum_filter]
  exact sum_subtype _ (by simp) «w» |>.symm
end aggregate

/-- A system of equations for the headers. -/
structure System «M» «B» (A St : Type) where
  weight : Env (Fin «M» × A) → St → ℕ
  bound : R e s weight e s ≤ «B»
  check : Fin «M» → A → (St → ℕ) → Prop

variable {«B» St} («S» : SumScheme «M» «B») («R» : System «M» «B» A St)
def pay («G» : Map «V») (p : «V» → Fin «M») (a : «V» → A) (s : St) (v : «V»)  :=
  R.weight G G.env (ν «u» (p «u», a «u»)) v s
section
variable [Fintype «V»] («G» : Map «V») (p : «V» → Fin «M»)
def tot (a : «V» → A) (i : Fin «M») (s : St)  :=
  S v if p v = i then pay «R» «G» p a s v else 0
def Solution (h : Fin «M» → A)  :=
  Q i R.check i F h i <| tot «R» «G» p (h ∘ p) i
end
abbrev Label (A St : Type) := A × (St → S.alphabet)
def Test (e : Env <| Fin «M» × Fin «M» × Label «S» A St)  :=
  let head := e.map ν r (r.2.1, r.2.2.1)
  (Q t (head.nbr t).1.1 = head.self.1 → head.self.2 = (head.nbr t).1.2) ∧
  (Q s S.test (mask <| e.map ν r (r.2.1, r.2.2.2 s))
    (decide <| e.self.1 = head.self.1) <| R.weight head s) ∧
  R.check head.self.1 head.self.2 (S.total <| e.self.2.2.2 ·)

def Valid («G» : Map «V») (n p : «V» → Fin «M») (c : «V» → Label «S» A St)  :=
  Q v Test «S» «R» <| G.env (ν «u» (n «u», p «u», c «u»)) v

variable {«S» «R» c}

theorem Valid.chk (hc : Valid «S» «R» «G» n p c) s :
    Checks «S» «G» n p (pay «R» «G» p (c · |>.1) s) ν v c v |>.2 s := ν v (hc v).2.1 s

variable [Fintype «V»]
theorem Valid.solution (hc : Valid «S» «R» «G» n p c)
    (hn : Injective n) (hp : Led «G» n p) (exists_sol : E h Solution «R» «G» p h) :
    E h Solution «R» «G» p h ∧ (c · |>.1) = h ∘ p := by
  classical
  obtain ⟨h₀, h₀ok⟩ := exists_sol
  let h i := if e : E v p v = i then (c e.choose).1 else h₀ i
  have eq v : (c v).1 = h F p v
  have e : E «u» p «u» = p v := .intro v rfl
  simpa [show h _ = _ from dite_eq_left e] using by
    apply hp.part _ ⟨v, e.choose_spec.symm⟩ ⟨e.choose, rfl⟩ |>.const (c · |>.1)
    intro d
    by_cases e : p (G.flip (d.1.val, d.2)).1 = p e.choose
    exact G.induce_flip_of_pos _ d e ▸ (hc d.1).1 d.2 F e.trans d.1.property.symm
    rw [G.induce_flip_of_neg _ d e]
  have eq' : (c · |>.1) = h ∘ p := funext eq
  refine ⟨h, ν i J, eq'⟩
  by_cases e : E v p v = i
  obtain ⟨v, rfl⟩ := e
  rw [← eq v, ← eq']
  have totals : (ν s S.total _) = tot «R» «G» p _ _ :=
    funext ν s total «S» hn hp _ F hc.chk s v
  exact totals ▸ (hc v).2.2
  have totals : tot «R» «G» p (h ∘ p) i = tot «R» «G» p (h₀ ∘ p) i
  grind [tot]
  simpa  [totals, show h i = _ from dite_eq_right e] using h₀ok i

variable («S»)
theorem compile: Injective n → Led «G» n p → (∃! h,Solution «R» «G» p h) →
    ∃! c,Valid «S» «R» «G» n p c:= by
  have auxLemma (hn : Injective n) (hp : Led «G» n p) «w» (hw : Q v «w» v ≤ «B») :
    ∃! a, Checks «S» «G» n p «w» a
  have each i : ∃! b, onFiber «S» «G» n p «w» i b
  let localVal := {v // p v = i}
  cases isEmpty_or_nonempty localVal with
  | inl  => use isEmptyElim, isEmptyElim, μ _ _ Subsingleton.elim ..
  | inr h =>
    obtain ⟨x⟩ := h
    apply S.valid _ _ _ (fiberRoot hn hp i x) F hp.part i _ (hw ·)
    simpa using Nat.card_le_card_of_injective (fun y : localVal => n y)
      <| hn.comp Subtype.val_injective
  choose b hb uniq using each
  let a v := b _ mk v rfl
  simp_rw [checks_iff]
  refine ⟨a, ν i J, μ a' h funext (congrFun W uniq _ _ F h _ ⟨·, rfl⟩)⟩
  have : (a ·.val) = b i
  funext
  grind
  grind
  intro hn hp ok
  obtain ⟨h, hh⟩ := ok.exists
  choose payCert pass uniq using ν s auxLemma hn hp (pay «R» «G» p _ s) k R.bound ..
  let c v := (h <| p v, (payCert · v))
  refine ⟨c, ν v ⟨μ _ e congrArg h e.symm, ν s pass .., J⟩, J⟩
  exact (funext ν s total «S» hn hp _ F pass s v).symm ▸ hh _
  intro d hd
  obtain ⟨h', hh', eq⟩ := hd.solution hn hp ok.exists
  obtain rfl := ok.unique hh hh'
  funext v
  exact Prod.ext G congrFun eq v <| funext ν s congrFun (uniq s _ <| eq ▸ hd.chk s) v
end Block
/-!
## Local certificate for a separator round

We instantiate the block-aggregate compiler for the bounded-arity decision
rule.
-/

namespace Round
variable {«M» : ℕ}
/-- Next key, volume, degree and quantiles. -/
abbrev Header «M» := Fin «M» × Fin u «M» × Fin u M 4 «M» × (Trial → Fin «M»)
section
variable (a : Header «M»)
def volOf := a.2.1.val
def degOf := a.2.2.1.val
def targetsOf := a.2.2.2
end
def loadOf «Q» (a : Header «M») := «Q» * degOf a + volOf a

/-- None: degree. Others respectively: strictly below the quantile; equal;
equal and eligible. -/
abbrev DartStat := Option <| Trial ⊕ Trial ⊕ Trial

/-- None: volume. -/
abbrev Stat := Option DartStat
section
variable («k» : Trial)
abbrev less : DartStat := some <| .inl «k»
abbrev mass : DartStat := some <| .inr <| .inl «k»
abbrev eligible : DartStat := some <| .inr <| .inr «k»
end
def counts («Q» : ℕ) (i : Fin «M») (a : Header «M») (j : Fin «M») (b : Header «M») :
    DartStat → Prop
  | none => True
  | some <| .inl «k» => j < targetsOf a «k»
  | some <| .inr <| .inl «k» => j = targetsOf a «k»
  | some <| .inr <| .inr «k» => j = targetsOf a «k» ∧
      Before j i G loadOf «Q» b G loadOf «Q» a ∧ b.1 = j

instance («Q» ) i j (a b : Header «M») s :
    Decidable <| counts «Q» i a j b s := by
  rcases s with _ | («k» | («k» | «k»)) <;> unfold counts <;> infer_instance

def weight («Q» : ℕ) (e : Env <| Fin «M» × Header «M») : Stat → ℕ
  | none => 1
  | some s => S t if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts «Q» e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0

def Check («Q» : ℕ) (i : Fin «M») (a : Header «M») (z : Stat → ℕ)  :=
  volOf a = z none ∧ degOf a = z F some none ∧
  (Q «k» Hit i «k» F degOf a G targetsOf a «k»
    w z some F less «k» <| z <| some <| mass «k») ∧
  Pick i F targetsOf a (ν «k» loadOf «Q» a < 1024 * «Q» * z w some eligible «k») a.1

def system («M» «Q» : ℕ) : Block.System «M» 4 F Header «M» Stat where
  weight := weight «Q»
  bound e s := by
    cases s with
    | none => exact (by decide : 1 ≤ 4)
    | some  =>
      exact show 4 = ∑ _t : Port, 1 by simp  ▸ sum_le_sum μ t _ by split <;> omega
  check := Check «Q»

variable {«V» : Type} [Fintype «V»] («G» : Map «V») (p : «V» → Fin «M») («Q» : ℕ)
  (h : Fin «M» → Header «M»)

abbrev total := Block.tot G system «M» «Q» «G» p <| h ∘ p
theorem totalVol i : total «G» p «Q» h i none = vol p i := rfl
theorem census i s :
    total «G» p «Q» h i F some s =
      S j if counts «Q» i F h i j F h j s then wt «G» p i j else 0 := by
  rw [hist ..]
  apply sum_congr rfl
  intro v _
  split
  next e =>
    rw [←e]
    rfl
  rfl

theorem solution_iff :
    Block.Solution G system «M» «Q» «G» p h ↔
    (Q i volOf F h i = vol p i) ∧
    (Q i degOf F h i = degree «G» p i) ∧
    (Q i targetsOf F h i = targets «G» p i) ∧
    Rule «G» p «Q» (h · |>.1) := by
  change (Q i Check ..) ↔ _
  simp only [Check, totalVol, census, counts, less, mass, eligible, ite_and, sum_ite_eq',
    mem_univ, reduceIte, forall_and]
  refine and_congr_right ν hv and_congr_right ν hd J
  simp only [hd, ← below.eq_def, hit_iff, ←funext_iff]
  apply and_congr_right
  intro ht
  have ht i  := congrFun ht i
  have hl i : loadOf «Q» F h i = load «G» p «Q» i
  rw [loadOf, hv, hd]; rfl
  have ok i j : loadOf «Q» F h i < 1024 * «Q» *
      (if Before j i G loadOf «Q» F h j <| loadOf «Q» <| h i then
        if (h j).1 = j then wt «G» p i j else 0 else 0) ↔
      Ok «G» p «Q» (h · |>.1) i j
  rw [Ok]
  grind
  simp only [ok, ht]
  rfl

theorem solved {n: «V» → Fin «M»} : Injective n → ∃! a,Block.Solution G system «M» «Q» «G» p a := by
  intro hn
  have small i : vol p i ≤ «M»
  rw [vol_card]
  simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
    <| hn.comp Subtype.val_injective
  obtain ⟨f, hf, uniq⟩ := rule «G» ..
  let a i : Header «M» := (f i, mk _ Nat.lt_succ_of_le <| small i,
    ⟨degree «G» .., Nat.lt_succ_of_le <| degree_le .. |>.trans <| Nat.mul_le_mul_left _ <| small i⟩,
    targets «G» p i)
  simp_rw [solution_iff]
  use a, ⟨k rfl, k rfl, k rfl, hf⟩
  rintro b ⟨v, d, t, r⟩
  exact funext ν i Prod.ext G congrFun G uniq _ r i
    <| Prod.ext w Fin.ext v i <| Prod.ext w Fin.ext d i <| t i

/-! ## Local certificate  -/

abbrev sums «M» := Parent.sumScheme «M» 4
abbrev Label «M» := Block.Label F sums «M» F Header «M» Stat
def merge (r : Label «M»)  := r.1.1
def Test : Env (Fin «M» × Fin «M» × Label «M») → Prop := Block.Test _ <| system «M» «Q»

def expn := 1028 + 30 * 3074
theorem card «M» : Nat.card F Label «M» ≤ B «M» 2^expn := by
  rw [Nat.card_prod, Nat.card_fun, (by
    simp : Nat.card Stat = 3074), expn, pow_add, pow_mul]
  apply Nat.mul_le_mul
  simp only [Header, Nat.card_prod, Nat.card_fin, Nat.card_fun, Trial]
  rw [show 1028 = 1 + B 1 B 2 1024 from rfl, pow_add, pow_add, pow_add, pow_one]
  generalize 1024 = z
  apply Nat.mul_le_mul _ <| Nat.mul_le_mul (by omega)
    <| Nat.mul_le_mul (by rw [pow_two, mul_add, add_mul]; omega)
      <| Nat.pow_le_pow_left (by omega) z
  omega
  refine Nat.pow_le_pow_left (sums «M» |>.card.trans J) _
  grind
end Round

/-! ## Composing the rounds into a single certificate  -/

abbrev Label «M» t := (Fin u t → Fin «M») × (Fin t → Round.Label «M»)

variable {«M» t}
def Test («Q» : ℕ) (e : Env <| Fin «M» × Label «M» t)  :=
  e.self.2.1 0 = e.self.1 ∧
  Q i Round.Test «Q» (e.map ν r (r.1, r.2.1 i.castSucc, r.2.2 i)) ∧
    e.self.2.1 i.succ = Round.merge F e.self.2.2 i

def key (r : Label «M» t) := r.1 <| Fin.last t

variable {«V»} [Fintype «V»]
def Valid («G» : Map «V») (n : «V» → Fin «M») «Q» (s : «V» → Label «M» t) :=
  Q v Test «Q» <| G.env (ν v (n v, s v)) v

variable («G» n)
theorem certificate (hn : Injective n) «Q» b {a K } : 2*a ≤ «Q» → 4 * «Q» ≤ eK b → 1025^ M 4096 b *
    u M «Q» 4 ≤ K → (∃! s : «V» → Label «M» M 4096 b, Valid «G» n «Q» s) ∧
    ∀ s : «V» → Label «M» M 4096 b, Valid «G» n «Q» s → Cut «G» n (key ∘ s) a K := by
  intro ha hb hK
  let «P» := {p // Led «G» n p}
  have solve (p : «P») := Round.solved «G» p.val «Q» hn
  choose c ok uniq using ν p Block.compile _ hn p.property <| solve p
  choose h valid eq using ν p Block.Valid.solution F ok p hn p.property (solve p).exists
  have step p  := (Round.solution_iff .. |>.mp <| valid p).2.2.2.step
  let go p : «P» := mk _ step p |>.led p.property
  let p : ℕ → «P» := Nat.rec ⟨n, .base _ _ hn⟩ k go
  have peq i v  :=
    congrArg Prod.fst <| congrFun V eq F p i symm v
  let s v : Label «M» <| 4096*b := (ν i p i.val |>.val v, ν i c F p i.val v)
  have only «w» (hw : Valid «G» n «Q» «w») : «w» = s
  let correct i := (ν v «w» v |>.1 i) = V p i.val val
  have rd i (hi : correct i.castSucc) : (ν v «w» v |>.2 i) = c F p i.val
  apply uniq _
  exact hi ▸ ν v hw v |>.2 i |>.1
  have all i : correct i
  induction i using Fin.induction with
  | zero => exact funext (hw · |>.1)
  | succ i ih =>
      refine funext ν v (hw v |>.2 i).2.trans J |>.trans (peq ..).symm
      exact congrArg Round.merge <| congrFun G rd i ih v
  funext v
  exact Prod.ext (funext ν i congrFun F all i v) <| funext ν i congrFun G rd i F all _ v
  use .intro s (ν v mk rfl ν i mk Res ok peq ..) only
  intro «w» hw
  exact only «w» hw ▸ iterates «G» n hn _ rfl (μ i _ receipt _ F step _ rfl) ha hb hK

def scheme «M» «Q» b {a K}: 2*a ≤ «Q» → 4 * «Q» ≤ eK b → 1025^ M 4096 b * u M «Q» 4 ≤ K →
    SepScheme «M» a K :=
  names ha hb hK .«mk» _ inferInstance _ key (fun {«V»} _ «G» n
      hn => by
        let := Fintype.ofFinite «V»
        exact certificate «G» n hn «Q» b ha hb hK |>.1) fun {«V»} _ «G» n hn => by
        let := Fintype.ofFinite «V»
        exact certificate «G» n hn «Q» b ha hb hK |>.2

theorem card «M» t : Nat.card G Label «M» t ≤ B «M» 2^ B u t M Round.expn t := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_fin, pow_add <| «M»+2, pow_mul]
  exact Nat.mul_le_mul G Nat.pow_le_pow_left (by omega) _ <| Nat.pow_le_pow_left F Round.card «M» _
end Separator

open Separator in
theorem HasSeparator.assemblyStep : HasSeparator where
  scheme a := by
    refine ⟨_, _, J, (⟨Separator.scheme · _ _ le_rfl Nat.lt_two_pow_self.le le_rfl,
        Separator.card ..⟩)⟩
    exact Nat.mul_pos (Nat.pow_pos <| by decide) <| Nat.succ_pos _
