-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-!
# Local parent trees and aggregation

Certify a directed tree by breadth-first distances with port-number
tie-breaking. Certify sums with subtree totals. Tools for local separator labels.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function
variable {I «V»}
/-- Unique solution of a triangular recursion. -/
theorem triangular {I A : Type} [Nonempty A] {r } (h : WellFounded r)
    (Φ : (I → A) → I → A) (tri : ∀ i f g, (Q j r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, Q i f i = Φ f i := by
  classical
  let Ψ : Q i (Q j r .. → A) → A :=
    μ i g Φ (ν j if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix  Ψ
  have hf  := ν i h.fix_eq Ψ i |>.trans <| tri _ _ _ μ j hj dite_eq_left hj
  use f, hf, μ g hg funext ν i J
  induction i using h.induction with
  | h i ih => exact hg i |>.trans <| tri i g f ih |>.trans V hf i symm

namespace Parent
variable {«M»}
/-- Distance and uphill port. -/
abbrev Label «M» := Fin «M» × Port
def depth (c : Label «M»)  := c.1.val
def Test (e : Env <| Label «M») (root : Bool)  :=
  (Q i depth e.self ≤ depth (e.nbr i).1 + 1) ∧
  (root = true → depth e.self = 0 ∧ e.self.2 = 0) ∧
  (root = false → depth e.self = depth (e.nbr e.self.2).1 + 1 ∧
    Q i depth e.self = depth (e.nbr i).1 + 1 → e.self.2 ≤ i)

def Valid («G»: Map «V») (root : «V» → Bool) (p : «V» → Label «M») := Q v Test G G.env p v <| root v

variable {«G» : Map «V»} {root : «V» → Bool} {p : «V» → Label «M»}
inductive Path («G» : Map «V») (root : «V» → Bool) : «V» → ℕ → Prop
  | nil x : root x = true → Path «G» root x 0
  | step {x y n } : G.Adj x y → Path «G» root y n → Path «G» root x u n

theorem Valid.root_iff (h : Valid «G» root p) v : root v = true ↔ depth F p v = 0 := by
  use ((h v).2.1 · |>.1)
  intro e
  cases hr : root v
  simpa [e] using (h v).2.2 hr |>.1
  rfl

/-- Uphill along port `i`. -/
abbrev sends (p : Label «M») i := depth p ≠ 0 ∧ i = p.2
def child («G» : Map «V») (p : «V» → Label «M») v i :=
  sends F p (G.flip (v, i)).1 (G.flip (v, i)).2
instance {v i } : Decidable <| child «G» p v i := by unfold child; infer_instance

section
variable (h : Valid «G» root p)
include h
theorem Valid.send_eq d : sends F p d.1 d.2 → u w depth p (G.flip d).1
    = depth F p d.1 :=
  by
  intro hs
  rcases d with ⟨v, i⟩
  change sends F p v i at hs
  obtain ⟨hn, rfl ⟩ := hs
  exact ((h v).2.2 <| Bool.eq_false_iff.mpr <| mt V h.root_iff v mp hn).1.symm

theorem Valid.child_eq v i : child «G» p v i → u w depth p v = depth F p (G.flip (v, i)).1 :=
  by
  intro hc
  simpa using h.send_eq _ hc

/-- Induct from root(s) toward leaves. -/
theorem Valid.topDown {«P» : «V» → Prop} (base : Q v root v = true → «P» v)
    (step : R v i child «G» p v i → «P» v → «P» (G.flip (v, i)).1) v : «P» v := by
  have auxLemma «G» (p : «V» → Label «M») d :
    child «G» p (G.flip d).1 (G.flip d).2 ↔ sends F p d.1 d.2
  simp [child]
  induction v using measure (depth <| p ·) |>.wf.induction with
  | h v ih =>
    by_cases hr : root v = true
    exact base v hr
    have hs : sends .. := mk G mt V h.root_iff v mpr hr rfl
    simpa using step _ _ (auxLemma .. |>.mpr hs)
      <| ih _ <| Nat.lt_of_succ_le X h.send_eq (v, p v |>.2) hs le

theorem Valid.reached v : E x root x = true ∧ G.Reach v x :=
  h.topDown («P» := ν v E x root x = true ∧ G.Reach v x)
    (μ x e receipt x e .refl _)
    (fun v i _ receipt x e h => receipt x e G.reach_flip _ |>.symm.trans h) v

theorem Valid.preconn (hr : ∃! x, root x = true) : G.Preconn := by
  intro x y
  obtain ⟨_, e, hx⟩ := h.reached x
  obtain ⟨_, e', hy⟩ := h.reached y
  obtain rfl := hr.unique e e'
  exact hx.trans hy.symm

theorem Valid.depth_le {q : «V» → Label «M»} (hq : Valid «G» root q) v :
    depth F p v ≤ depth F q v := by
  apply hq.topDown  _ _ v
  intro x e
  exact V h.root_iff x mp e ▸ Nat.zero_le _
  intro x i hc ih
  exact hq.child_eq x i hc ▸ (h _ |>.1 _).trans (by simpa  :
    u w depth p (G.flip <| G.flip _).1 ≤ _)

theorem Valid.le {q } (hq : Valid «G» root q) : p ≤ q := by
  have d x := h.depth_le hq x
  intro v
  use d v
  cases e : root v
  apply (h v).2.2 e |>.2
  simp
  rw [le_antisymm F d _ <| hq.depth_le h _, le_antisymm F d _ <| hq.depth_le h _]
  exact (hq v).2.2 e |>.1
  exact le_of_eq <| ((h v).2.1 e).2.trans ((hq v).2.1 e).2.symm

theorem Valid.unique {q } (hq : Valid «G» root q) :
    p = q := le_antisymm F h.le hq <| hq.le h
end
theorem exists_valid [Finite «V»] (hm : Nat.card «V» ≤ «M») (hg : G.Preconn)
    (hr : ∃! x, root x = true) : ∃ p : «V» → Label «M», Valid «G» root p := by
  classical
  obtain ⟨r, er, _⟩ := hr
  have hex v  := by
    apply hg r v |>.induct («P» := ν v E n Path «G» root v n) mk _ .nil _ er
    exact fun x i mk n h => mk _ .step V G.adj_flip _ symm h
  let d v := Nat.find <| hex v
  have path v : Path «G» root v <| d v := Nat.find_spec _
  have zero v e : d v = 0 := Nat.eq_zero_of_le_zero <| Nat.find_min' _ <| .nil _ e

  have lip v i : d v ≤ d _ + 1 :=
    Nat.find_min' _ <| .step F G.adj_flip (v, i) <| path _
  have down v (e : root v = false) : E i d v = d (G.flip (v, i)).1 + 1
  have h := path v
  generalize hv : d v = n at h
  cases h with
  | nil _ ee => simp [e] at ee
  | step a h =>
    obtain ⟨i, rfl⟩ := a
    use i, le_antisymm (hv ▸ lip ..) <| Nat.succ_le_succ <| Nat.find_min' _ h
  have bound v : d v < «M»
  have surj «k» z (hk : «k» ≤ d z) : E x d x = «k»
  induction z using measure d |>.wf.induction with
  | h z ih =>
    rcases hk.eq_or_lt with he | h
    use z, he.symm
    obtain ⟨i, hi⟩ := down z <| Bool.eq_false_iff.mpr ν t by have := zero z t; omega
    apply ih _ <| Nat.lt_of_succ_le hi.symm.le
    omega
  choose f hf using fun «k» : Fin _ => surj «k» v <| Nat.le_of_lt_succ k.isLt
  have h := Nat.card_le_card_of_injective f
    names i j e Fin.ext <| hf i |>.symm.trans <| congrArg d e |>.trans <| hf j
  simp at h
  exact lt_of_lt_of_le h hm
  have slot v : E i (root v = true → i = 0) ∧
      (root v = false → d v = d (G.flip (v, i)).1 + 1 ∧
        Q j d v = d (G.flip (v, j)).1 + 1 → i ≤ j)
  cases e : root v
  obtain ⟨i,hi,hmin⟩ := wellFounded_lt.has_min _ <| down v e
  use i
  constructor
  simp
  exact Function.const _ mk hi μ j hj not_lt.mp <| hmin j hj
  simp
  choose slot hs using slot
  use ν v (mk _ bound v, slot v), ν v ⟨lip v, ν e mk G zero v e hs v |>.1 e, hs v |>.2⟩

section
variable («G» : Map «V») (p : «V» → Label «M»)
def subpay (s : «V» → ℕ) (v : «V») (i : Port)  :=
  if child «G» p v i then s (G.flip (v, i)).1 else 0
def Totals (wt s : «V» → ℕ)  :=
  Q v s v = wt v + S i subpay «G» p s v i
end

variable {s wt : «V» → ℕ}
theorem totals (h : Valid «G» root p) wt : ∃! s, Totals «G» p wt s := by
  apply triangular (measure («M» - depth <| p ·)).wf _
  intro v a b hab
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold subpay
  split
  next hc =>
    have eq := h.child_eq v i hc
    have bound : depth F p (G.flip (v, i)).1 < «M» := (p _).1.isLt
    apply hab
    change «M» - depth _ < «M» - depth _
    omega
  rfl

section
variable [Fintype «V»] (ht : Totals «G» p wt s) (hp : Valid «G» root p) (hr : ∃! x, root x = true)
include ht hp hr
theorem Totals.root_val r : root r = true → s r = S v wt v := by
  intro er
  classical
  have full : S v s v = _ := Finset.sum_congr rfl μ v _ ht v
  rw [Finset.sum_add_distrib, (calc
    _ = S d subpay .. := Fintype.sum_prod_type .. |>.symm
    _ = S d if sends F p d.1 d.2 then s d.1 else 0 :=
      Fintype.sum_equiv G.involutive.toPerm _ _ k rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = r
      subst v
      simp [sends, hp.root_iff r |>.mp er]
      have hd : depth _ ≠ 0 := ν h hv <| hr.unique (hp.root_iff v |>.mpr h) er
      simp [sends, hd, hv] : S v S i subpay .. = S v if v = r then 0 else s v)] at full
  apply Nat.add_right_cancel
  rw [←full]
  conv_lhs => lhs; rw [show s r = S v if v = r then s v else 0 by simp]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro
  split <;> simp

theorem Totals.bound v : s v ≤ S «u» wt «u» := by
  apply hp.topDown  (μ v e ht.root_val hp hr v e |>.le) ..
  intro v i hc ih
  rw [ht v] at ih
  have single : subpay .. ≤ S j subpay «G» p s v j :=
    Finset.single_le_sum (μ _ _ Nat.zero_le _) <| Finset.mem_univ i
  grind [subpay]
end

/-! ## Names by intervals -/

section
variable («G» : Map «V»)
def start (p : «V» → Label «M») (s : «V» → ℕ) (v : «V») (i : Port)  :=
  1 + S j if j < i then subpay «G» p s v j else 0
def Prefix (root : «V» → Bool) (p : «V» → Label «M») (s n : «V» → ℕ)  :=
  Q v (root v = true → n v = 0) ∧
    Q i child «G» p v i → n (G.flip (v, i)).1 = n v + start «G» p s v i
end

variable {n}
section
variable (hn : Prefix «G» root p s n)
include hn in
theorem Prefix.unique (hp : Valid «G» root p)
    {n' } (hn' : Prefix «G» root p s n') : n = n' := by
  funext v
  apply hp.topDown  _ _ v
  intro v e
  rw [hn v |>.1 e, hn' v |>.1 e]
  intro v i hc ih
  rw [hn v |>.2 i hc, hn' v |>.2 i hc, ih]

/-- Select a point of a weighted finite sequence by its cumulative mass. -/
theorem window («w» : Fin «M» → ℕ) x : x < S i «w» i → E i (S j if j < i then «w» j else 0) ≤ x ∧
         x < (S j if j < i then «w» j else 0) + «w» i := by
  intro h
  induction «M» generalizing x with
  | zero => simp at h
  | succ m ih =>
    rw [Fin.sum_univ_succ] at h
    by_cases hx : x < «w» 0
    use 0
    simp [hx]
    obtain ⟨i, lo, hi⟩ := ih («w» ·.succ) C x F «w» 0 <| by omega
    use i.succ
    simp only [Fin.sum_univ_succ, Fin.succ_pos, reduceIte, Fin.succ_lt_succ_iff]
    omega

include hn in
theorem Prefix.window (ht : Totals «G» p (k 1) s)
    x v : n v ≤ x → x < n v + s v → E y n y = x := by
  intro lo hi
  induction v using measure (x - n ·) |>.wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with e | h
    use v
    rw [ht v] at hi
    obtain ⟨i, hlo, hhi⟩ := Parent.window _ _
      <| show x - n v - 1 < S i subpay «G» p s v i by dsimp  at hi; omega
    have hc : child «G» p v i
    grind [subpay]
    rw [subpay, ite_eq_left hc] at hhi
    change (∑ j : Port, if j < i then subpay .. else 0) ≤ _ at hlo
    change _ < (∑ j : Port, if j < i then subpay .. else 0) + _ at hhi
    apply ih _
    change x - n _ < x - n v
    rw [hn v |>.2 i hc, start]
    omega
    all_goals rw [hn v |>.2 i hc, start]; omega
end

theorem Prefix.numbering [Fintype «V»] (hn : Prefix «G» root p s n)
    (hp : Valid «G» root p) (ht : Totals «G» p (k 1) s) (hr : ∃! x, root x = true) :
    Injective n ∧ Q v n v < Nat.card «V» := by
  obtain ⟨r, er, _⟩ := id hr
  have lower := hn r |>.1 er
  choose f hf using fun i : Fin <| Nat.card «V» =>
    by
    apply hn.window ht i.val r
    simp [lower]
    simpa [lower, by simpa  using ht.root_val hp hr r er] using i.isLt
  let e := Equiv.ofBijective f <| Fintype.bijective_iff_injective_and_card f |>.mpr
      ⟨names i j e Fin.ext <| hf i |>.symm.trans <| congrArg n e |>.trans <| hf j, by simp ⟩
  exact (by
    funext v
    obtain ⟨i, rfl⟩ := e.surjective v
    simpa using show n F e i = i.val from hf i : n = Fin.val ∘ e.symm) ▸ ⟨Fin.val_injective.comp
      e.symm.injective, (e.symm · |>.isLt)⟩

/-! ## Packaging the local certificates -/

abbrev Row «M» t «u» := Label «M» × Fin u t × Fin «u»
theorem row_card «M» t «u» «X» (hX: 2 ≤ «X») (h : «M» ≤ «X») (ht : u t ≤ «X»^2) (hu : «u» ≤ «X»^2) :
    Nat.card W Row «M» t «u» ≤ «X»^10 := by
  simp only [Row, Label, Port, Nat.card_prod, Nat.card_fin]
  calc
    _ ≤ «X» * «X»^2 * («X»^2 * «X»^2):= Nat.mul_le_mul G Nat.mul_le_mul h G Nat.pow_le_pow_left hX
        2 <|
      Nat.mul_le_mul ht hu
    _ = «X»^7 := by simp  [← pow_add]; rw
      [show «X» * «X»^2 = «X»^ u 2 by rw [pow_succ «X» 2, mul_comm], ←pow_add]
    _ ≤ «X»^10 := Nat.pow_le_pow_right (by omega) <| by decide

variable {t «u»}
def read (e : Env <| Row «M» t «u») (i : Port)  :=
  if sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0
section
variable (e : Env <| Row «M» t «u») (r : Bool)
def Check («w» : ℕ)  :=
  Test F e.map Prod.fst r ∧ e.self.2.1.val = «w» + S i read e i
def CountCheck («w» : ℕ)  :=
  Check e r «w» ∧
  (r = true → e.self.2.2.val = e.self.2.1.val) ∧
  Q i e.self.2.2 = (e.nbr i).1.2.2

def NameCheck :=
  Check e r 1 ∧
  (r = true → e.self.2.2.val = 0) ∧
  Q i sends (e.nbr i).1.1 (e.nbr i).2 →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1 + S j if j < i then read e j else 0)
end

section
variable (c : «V» → Row «M» t «u»)
theorem checked (h : Q v Check G G.env c v F root v <| wt v) :
    Valid «G» root (c · |>.1) ∧
    Totals «G» (c · |>.1) wt ν v (c v).2.1.val := ⟨(h · |>.1), (h · |>.2)⟩

theorem checkedPrefix (h : Q v NameCheck G G.env c v <| root v) :
    Prefix «G» root (c · |>.1) (ν v (c v).2.1.val) ν v (c v).2.2.val :=
  (h · |>.2)
end

theorem count [Fintype «V»] (c : «V» → Row «M» t «u») (hr : ∃! x, root x = true)
    (h : Q v CountCheck G G.env c v F root v <| wt v) v : (c v).2.2.val = S «u» wt «u» := by
  obtain ⟨hp, ht⟩ := checked  c (h · |>.1)
  obtain ⟨r, er, _⟩ := id hr
  exact (congrArg Fin.val <| hp.preconn hr .. |>.const (ν x (c x).2.2) ν d (h d.1).2.2
    d.2).trans <| (h r).2.1 er |>.trans <| ht.root_val hp hr r er

/-- Local certificate for sums. -/
def sumScheme «M» «B» : SumScheme «M» «B» where
  alphabet := Row «M» ..
  finite := inferInstance
  card := by
    have ht : u M «M» «B» ≤ B B «M» «B»  2^2
    rw
      [pow_two, mul_add, mul_add, add_mul, add_mul, add_mul, add_mul]; omega
    apply row_card _ _ _ _ _ _ ht ht
    omega
    omega
  test := CountCheck
  total r := r.2.2.val
  valid {«V»} _ «G» root hm hr hg wt hw := by
    let := Fintype.ofFinite «V»
    have hb  := calc
      _ ≤ S _u «B» := Finset.sum_le_sum μ «u» _ hw «u»
      _ ≤ _ := by simpa  using Nat.mul_le_mul_right «B» hm
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp wt
    let c v : Row .. :=
      (p v, mk _ Nat.lt_succ_of_le <| ht.bound hp hr v |>.trans hb, mk _ Nat.lt_succ_of_le hb)
    use c, ν v ⟨mk F hp v ht v, (ht.root_val hp hr v · |>.symm), k rfl⟩
    intro b hb'
    obtain ⟨hp', ht'⟩ := checked  b (hb' · |>.1)
    have p_eq := hp'.unique hp

    rw [p_eq] at ht'
    exact funext ν v Prod.ext G congrFun p_eq v
      <| Prod.ext F Fin.ext G congrFun G uniq _ ht' v <| Fin.ext <| count b hr hb' v
  sound _ _ hr _ b hb' v := count b hr hb' v

/-- Number-and-connect certificate. -/
def nameScheme «M» : NameScheme «M» where
  alphabet := Row «M» ..
  finite := inferInstance
  card := by
    have ht : u «M» ≤ B «M» 2^2
    rw [pow_two, mul_add]; omega
    apply row_card _ _ _ _ _ _ ht
    omega
    omega
    omega
  test := NameCheck
  name r := r.2.2
  valid {«V»} _ «G» root hm hr hg := by
    let := Fintype.ofFinite «V»
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp k 1
    obtain ⟨n, hn⟩ : E n Prefix «G» root p s n
    let up v := G.flip (v, p v |>.2)
    let Φ (n : «V» → ℕ) v := if root v then 0 else n (up v).1 + start «G» p s (up v).1 (up v).2
    obtain ⟨n, hn, _⟩ := triangular (measure ν v depth _).wf Φ <| by
      intro v a b hab
      dsimp  [Φ]
      split
      rfl
      next hr =>
        rw [hab _ <| Nat.lt_of_succ_le (hp.send_eq _ mk G mt V hp.root_iff v mpr hr rfl).le]
    use n, ν v ⟨ν e hn v |>.trans <| ite_eq_left e, μ i hc J⟩
    apply hn _ |>.trans
    simp [Φ, mt V hp.root_iff _ mp hc.1, (by simp [up, ← hc.2] : up (G.flip (v, i)).1 = (v, i))]
    have rangeS v  := Nat.lt_succ_of_le <| le_trans
      (by simpa  using ht.bound hp hr v) hm
    let c v : Row .. := (p v, mk _ rangeS v,
      mk _ lt_of_lt_of_le (hn.numbering hp ht hr |>.2 v) hm)
    use c, ν v mk ⟨hp v, ht v⟩ hn v
    intro b hb
    obtain ⟨hp', ht'⟩ := checked  b (hb · |>.1)
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    have s_eq := uniq _ ht'
    have hn' := checkedPrefix b hb
    rw [p_eq, s_eq] at hn'

    exact funext ν v Prod.ext G congrFun p_eq v
      <| Prod.ext F Fin.ext G congrFun s_eq v <| Fin.ext <| congrFun G hn'.unique hp hn v
  sound {«V»} _ «G» root hr c hc := by
    let := Fintype.ofFinite «V»
    obtain ⟨hp, ht⟩ := checked  c (hc · |>.1)
    have inj : Injective _ :=
      names _ _ e checkedPrefix c hc |>.numbering hp ht hr |>.1 <| congrArg Fin.val e
    use hp.preconn hr, inj
    simpa using Nat.card_le_card_of_injective _ inj
  rooted «G» root c hc v := by
    obtain ⟨r, er, _⟩ := (checked  c (hc · |>.1)).1.reached v
    use r
end Parent
end Separator

theorem HasNames.assemblyStep : HasNames :=
  ⟨(⟨Separator.Parent.nameScheme ·⟩), μ «M» «B» ⟨Separator.Parent.sumScheme ..⟩⟩
