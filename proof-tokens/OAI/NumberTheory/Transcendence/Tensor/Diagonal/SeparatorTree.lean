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
variable {I V : Type}
/-- Unique solution of a triangular recursion. -/
theorem triangular {I A : Type} [Nonempty A] {r } (h : WellFounded r)
    (Φ : (I → A) → I → A) (tri : ∀ i f g, (∀ j, r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, ∀ i, f i = Φ f i := by
  classical
  let Ψ : ∀ i, (∀ j, r .. → A) → A :=
    fun i g => Φ (fun j => if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix  Ψ
  have hf  := fun i => (h.fix_eq Ψ i).trans <| tri _ _ _ fun j hj => dite_eq_left hj
  use f, hf, fun g hg => funext fun i => ?_
  induction i using h.induction with
  | h i ih => exact (hg i).trans <| (tri i g f ih).trans (hf i).symm

namespace Parent
variable {M : ℕ}
/-- Distance and uphill port. -/
abbrev Label M := Fin M × Port
def depth (c : Label M)  := c.1.val
def Test (e : Env <| Label M) (root : Bool)  :=
  (∀ i, depth e.self ≤ depth (e.nbr i).1 + 1) ∧
  (root = true → depth e.self = 0 ∧ e.self.2 = 0) ∧
  (root = false → depth e.self = depth (e.nbr e.self.2).1 + 1 ∧
    ∀ i, depth e.self = depth (e.nbr i).1 + 1 → e.self.2 ≤ i)

def Valid (G : Map V) (root : V → Bool) (p : V → Label M) := ∀ v, Test (G.env p v) <| root v

variable {G : Map V} {root : V → Bool} {p : V → Label M}
inductive Path (G : Map V) (root : V → Bool) : V → ℕ → Prop
  | nil x : root x = true → Path G root x 0
  | step {x y } {n } : G.Adj x y → Path G root y n → Path G root x (n+1)

theorem Valid.root_iff (h : Valid G root p) v : root v = true ↔ depth (p v) = 0 := by
  use fun e => ((h v).2.1 e).1
  intro e
  cases hr : root v
  simpa [e] using ((h v).2.2 hr).1
  rfl

/-- Uphill along port `i`. -/
abbrev sends (p : Label M) i := depth p ≠ 0 ∧ i = p.2
def child (G : Map V) (p : V → Label M) v i :=
  sends (p (G.flip (v, i)).1) (G.flip (v, i)).2
instance {v } {i } : Decidable <| child G p v i := by unfold child; infer_instance
theorem child_flip G (p : V → Label M) d :
    child G p (G.flip d).1 (G.flip d).2 ↔ sends (p d.1) d.2 := by simp [child]
theorem Valid.send_eq (h : Valid G root p) d (hs : sends (p d.1) d.2) :
    depth (p (G.flip d).1) + 1 = depth (p d.1) := by
  rcases d with ⟨v, i⟩
  change sends (p v) i at hs
  obtain ⟨hn, rfl ⟩ := hs
  exact ((h v).2.2 <| Bool.eq_false_iff.mpr <| mt (h.root_iff v).mp hn).1.symm

theorem Valid.child_eq (h : Valid G root p) v i (hc : child G p v i) :
    depth (p v) + 1 = depth (p (G.flip (v, i)).1) := by simpa using h.send_eq _ hc

/-- Induct from root(s) toward leaves. -/
theorem Valid.topDown (h : Valid G root p) {P : V → Prop} (base : ∀ v, root v = true → P v)
    (step : ∀ v i, child G p v i → P v → P (G.flip (v, i)).1) v : P v := by
  induction v using (measure fun v => depth <| p v).wf.induction with
  | h v ih =>
    by_cases hr : root v = true
    exact base v hr
    have hs : sends .. := ⟨mt (h.root_iff v).mpr hr, rfl⟩
    simpa using step _ _ ((child_flip ..).mpr hs)
      <| ih _ <| Nat.lt_of_succ_le (h.send_eq (v, (p v).2) hs).le

theorem Valid.reached (h : Valid G root p) v : ∃ x, root x = true ∧ G.Reach v x :=
  h.topDown (P := fun v => ∃ x, root x = true ∧ G.Reach v x)
    (fun x e => ⟨x, e, .refl _⟩)
    (fun v i _ ⟨x, e, h⟩ => ⟨x, e, (G.reach_flip _).symm.trans h⟩) v

theorem Valid.preconn (h : Valid G root p) (hr : ∃! x, root x = true) : G.Preconn := by
  intro x y
  obtain ⟨_, e, hx⟩ := h.reached x
  obtain ⟨_, e', hy⟩ := h.reached y
  obtain rfl := hr.unique e e'
  exact hx.trans hy.symm

theorem Valid.depth_le (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) v :
    depth (p v) ≤ depth (q v) := by
  apply hq.topDown  _ _ v
  intro x e
  exact (h.root_iff x).mp e ▸ Nat.zero_le _
  intro x i hc ih
  exact hq.child_eq x i hc ▸ ((h _).1 _).trans (by simpa  :
    depth (p (G.flip <| G.flip _).1) + 1 ≤ _)

theorem Valid.le (h : Valid G root p) {q } (hq : Valid G root q) : p ≤ q := by
  have d x := h.depth_le hq x
  intro v
  use d v
  cases e : root v
  apply ((h v).2.2 e).2
  simp
  rw [le_antisymm (d _) <| hq.depth_le h _, le_antisymm (d _) <| hq.depth_le h _]
  exact ((hq v).2.2 e).1
  exact le_of_eq <| ((h v).2.1 e).2.trans ((hq v).2.1 e).2.symm

theorem Valid.unique (h : Valid G root p) {q } (hq : Valid G root q) :
    p = q := le_antisymm (h.le hq) <| hq.le h
theorem exists_valid [Finite V] (hm : Nat.card V ≤ M) (hg : G.Preconn)
    (hr : ∃! x, root x = true) : ∃ p : V → Label M, Valid G root p := by
  classical
  obtain ⟨r, er, _⟩ := hr
  have hex v  := by
    apply (hg r v).induct (P := fun v => ∃ n, Path G root v n) ⟨_, .nil _ er⟩
    exact fun x i ⟨n, h⟩ => ⟨_, .step (G.adj_flip _).symm h⟩
  let d v := Nat.find <| hex v
  have path v : Path G root v <| d v := Nat.find_spec _
  have zero v e : d v = 0 := Nat.eq_zero_of_le_zero <| Nat.find_min' _ <| .nil _ e

  have lip v i : d v ≤ d _ + 1 :=
    Nat.find_min' _ <| .step (G.adj_flip (v, i)) <| path _
  have down v (e : root v = false) : ∃ i, d v = d (G.flip (v, i)).1 + 1
  have h := path v
  generalize hv : d v = n at h 
  cases h with
  | nil _ ee => simp [e] at ee
  | step a h =>
    obtain ⟨i, rfl⟩ := a
    use i, le_antisymm (hv ▸ lip ..) <| Nat.succ_le_succ <| Nat.find_min' _ h
  have bound v : d v < M
  have surj k z (hk : k ≤ d z) : ∃ x, d x = k
  induction z using (measure d).wf.induction with
  | h z ih =>
    rcases hk.eq_or_lt with he | h
    use z, he.symm
    obtain ⟨i, hi⟩ := down z <| Bool.eq_false_iff.mpr fun t => by have := zero z t; omega
    apply ih _ <| Nat.lt_of_succ_le hi.symm.le
    omega
  choose f hf using fun k : Fin _ => surj k v <| Nat.le_of_lt_succ k.isLt
  have h := Nat.card_le_card_of_injective f
    fun i j e => Fin.ext <| (hf i).symm.trans <| (congrArg d e).trans <| hf j
  simp at h
  exact lt_of_lt_of_le h hm
  have slot v : ∃ i ,
      (root v = true → i = 0) ∧
      (root v = false → d v = d (G.flip (v, i)).1 + 1 ∧
        ∀ j, d v = d (G.flip (v, j)).1 + 1 → i ≤ j)
  cases e : root v
  obtain ⟨i,hi,hmin⟩ := wellFounded_lt.has_min _ <| down v e
  use i
  constructor
  simp
  exact fun _ => ⟨hi,fun j hj => not_lt.mp <| hmin j hj⟩
  simp
  choose slot hs using slot
  use fun v => (⟨_, bound v⟩, slot v), fun v =>
    ⟨lip v, fun e => ⟨zero v e, (hs v).1 e⟩, (hs v).2⟩

def subpay (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port)  :=
  if child G p v i then s (G.flip (v, i)).1 else 0
def Totals (G : Map V) (p : V → Label M) (wt s : V → ℕ)  :=
  ∀ v, s v = wt v + ∑ i, subpay G p s v i

variable {s wt : V → ℕ}
theorem totals (h : Valid G root p) wt : ∃! s, Totals G p wt s := by
  apply triangular (measure fun v => M - depth <| p v).wf _
  intro v a b hab
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold subpay
  split
  next hc =>
    have eq := h.child_eq v i hc
    have bound : depth (p (G.flip (v, i)).1) < M := (p _).1.isLt
    apply hab
    change M - depth _ < M - depth _
    omega
  rfl

theorem Totals.root_val [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) r (er : root r = true) : s r = ∑ v, wt v := by
  classical
  have full : ∑ v, s v = _ := Finset.sum_congr rfl fun v _ => ht v
  rw [Finset.sum_add_distrib, (calc
    _ = ∑ d , subpay .. := (Fintype.sum_prod_type ..).symm
    _ = ∑ d , if sends (p d.1) d.2 then s d.1 else 0 :=
      Fintype.sum_equiv G.involutive.toPerm _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = r
      subst v
      simp [sends, (hp.root_iff r).mp er]
      have hd : depth _ ≠ 0 := fun h => hv <| hr.unique ((hp.root_iff v).mpr h) er
      simp [sends, hd, hv] : ∑ v, ∑ i, subpay .. = ∑ v, if v = r then 0 else s v)] at full
  apply Nat.add_right_cancel 
  rw [←full]
  conv_lhs => lhs; rw [show s r = ∑ v, if v = r then s v else 0 by simp]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro 
  split <;> simp

theorem Totals.bound [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) v : s v ≤ ∑ u, wt u := by
  apply hp.topDown  (fun v e => (ht.root_val hp hr v e).le) ..
  intro v i hc ih
  rw [ht v] at ih
  have single : subpay .. ≤ ∑ j, subpay G p s v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) <| Finset.mem_univ i
  grind [subpay]

/-! ## Names by intervals -/

def start (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port)  :=
  1 + ∑ j, if j < i then subpay G p s v j else 0
def Prefix (G : Map V) (root : V → Bool) (p : V → Label M) (s n : V → ℕ)  :=
  ∀ v, (root v = true → n v = 0) ∧
    ∀ i, child G p v i → n (G.flip (v, i)).1 = n v + start G p s v i

theorem prefix_exists (hp : Valid G root p) s : ∃ n, Prefix G root p s n := by
  let up v := G.flip (v, (p v).2)
  let Φ (n : V → ℕ) v := if root v then 0 else n (up v).1 + start G p s (up v).1 (up v).2
  obtain ⟨n, hn, _⟩ := triangular (measure fun v => depth _).wf Φ <| by
    intro v a b hab
    dsimp  [Φ]
    split
    rfl
    next hr =>
      rw [hab _ <| Nat.lt_of_succ_le (hp.send_eq _ ⟨mt (hp.root_iff v).mpr hr, rfl⟩).le]
  use n, fun v => ⟨fun e => (hn v).trans <| ite_eq_left e, fun i hc => ?_⟩
  apply hn _ |>.trans
  simp [Φ, mt (hp.root_iff _).mp hc.1, (by simp [up, ← hc.2] : up (G.flip (v, i)).1 = (v, i))]

variable {n : V → ℕ}
theorem Prefix.unique (hn : Prefix G root p s n) (hp : Valid G root p)
    {n' } (hn' : Prefix G root p s n') : n = n' := by
  funext v
  apply hp.topDown  _ _ v
  intro v e
  rw [(hn v).1 e, (hn' v).1 e]
  intro v i hc ih
  rw [(hn v).2 i hc, (hn' v).2 i hc, ih]

/-- Select a point of a weighted finite sequence by its cumulative mass. -/
theorem window (w : Fin M → ℕ) x (h : x < ∑ i, w i) :
    ∃ i, (∑ j, if j < i then w j else 0) ≤ x ∧
         x < (∑ j, if j < i then w j else 0) + w i := by
  induction M generalizing x with
  | zero => simp at h
  | succ m ih =>
    rw [Fin.sum_univ_succ] at h
    by_cases hx : x < w 0
    use 0
    simp [hx]
    obtain ⟨i, lo, hi⟩ := ih (fun j => w j.succ) (x - w 0) <| by omega
    use i.succ
    simp only [Fin.sum_univ_succ, Fin.succ_pos, reduceIte, Fin.succ_lt_succ_iff]
    omega

theorem Prefix.window (hn : Prefix G root p s n) (ht : Totals G p (fun _ => 1) s)
    x v (lo : n v ≤ x) (hi : x < n v + s v) : ∃ y, n y = x := by
  induction v using (measure fun v => x - n v).wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with e | h
    use v
    rw [ht v] at hi
    obtain ⟨i, hlo, hhi⟩ := Parent.window _ _
      <| show x - n v - 1 < ∑ i, subpay G p s v i by dsimp  at hi; omega
    have hc : child G p v i
    grind [subpay]
    rw [subpay, ite_eq_left hc] at hhi
    change (∑ j : Port, if j < i then subpay .. else 0) ≤ _ at hlo
    change _ < (∑ j : Port, if j < i then subpay .. else 0) + _ at hhi
    apply ih _
    change x - n _ < x - n v
    rw [(hn v).2 i hc, start]
    omega
    all_goals rw [(hn v).2 i hc, start]; omega

theorem Prefix.numbering [Fintype V] (hn : Prefix G root p s n)
    (hp : Valid G root p) (ht : Totals G p (fun _ => 1) s) (hr : ∃! x, root x = true) :
    Injective n ∧ ∀ v, n v < Nat.card V := by
  obtain ⟨r, er, _⟩ := id hr
  have lower := (hn r).1 er
  choose f hf using fun i : Fin <| Nat.card V =>
    by
    apply hn.window ht i.val r
    simp [lower]
    simpa [lower, by simpa  using ht.root_val hp hr r er] using i.isLt
  let e := Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun i j e => Fin.ext <| (hf i).symm.trans <| (congrArg n e).trans <| hf j, by simp ⟩
  exact (by
    funext v
    obtain ⟨i, rfl⟩ := e.surjective v
    simpa using show n (e i) = i.val from hf i : n = Fin.val ∘ e.symm) ▸ ⟨Fin.val_injective.comp
      e.symm.injective, fun v => (e.symm v).isLt⟩

/-! ## Packaging the local certificates -/

abbrev Row M t u := Label M × Fin (t+1) × Fin u
theorem row_card M t u X (hX : 2 ≤ X) (h : M ≤ X) (ht : t + 1 ≤ X^2) (hu : u ≤ X^2) :
    Nat.card (Row M t u) ≤ X^10 := by
  simp only [Row, Label, Port, Nat.card_prod, Nat.card_fin]
  calc
    _ ≤ X * X^2 * (X^2 * X^2) := Nat.mul_le_mul (Nat.mul_le_mul h <| Nat.pow_le_pow_left hX 2) <|
      Nat.mul_le_mul ht hu
    _ = X^7 := by simp  [← pow_add]; rw
      [show X * X^2 = X^(2+1) by rw [pow_succ X 2, mul_comm], ←pow_add]
    _ ≤ X^10 := Nat.pow_le_pow_right (by omega) <| by decide

variable {t u : ℕ}
def read (e : Env <| Row M t u) (i : Port)  :=
  if sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0
def Check (e : Env <| Row M t u) (r : Bool) (w : ℕ)  :=
  Test (e.map Prod.fst) r ∧ e.self.2.1.val = w + ∑ i, read e i
def CountCheck (e : Env <| Row M t u) (r : Bool) (w : ℕ)  :=
  Check e r w ∧
  (r = true → e.self.2.2.val = e.self.2.1.val) ∧
  ∀ i, e.self.2.2 = (e.nbr i).1.2.2

def NameCheck (e : Env <| Row M t u) (r : Bool)  :=
  Check e r 1 ∧
  (r = true → e.self.2.2.val = 0) ∧
  ∀ i, sends (e.nbr i).1.1 (e.nbr i).2 →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1 + ∑ j, if j < i then read e j else 0)

theorem checked (c : V → Row M t u) (h : ∀ v, Check (G.env c v) (root v) <| wt v) :
    Valid G root (fun v => (c v).1) ∧
    Totals G (fun v => (c v).1) wt fun v => (c v).2.1.val := ⟨fun v => (h v).1, fun v => (h v).2⟩

theorem checkedPrefix (c : V → Row M t u) (h : ∀ v, NameCheck (G.env c v) <| root v) :
    Prefix G root (fun v => (c v).1) (fun v => (c v).2.1.val) fun v => (c v).2.2.val :=
  fun v => (h v).2

theorem count [Fintype V] (c : V → Row M t u) (hr : ∃! x, root x = true)
    (h : ∀ v, CountCheck (G.env c v) (root v) <| wt v) v : (c v).2.2.val = ∑ u, wt u := by
  obtain ⟨hp, ht⟩ := checked  c fun v => (h v).1
  obtain ⟨r, er, _⟩ := id hr
  exact (congrArg Fin.val <| (hp.preconn hr ..).const (fun x => (c x).2.2) fun d => (h d.1).2.2
    d.2).trans <| ((h r).2.1 er).trans <| ht.root_val hp hr r er

/-- Local certificate for sums. -/
def sumScheme M B : SumScheme M B where
  alphabet := Row M ..
  finite := inferInstance
  card := by
    have ht : M*B + 1 ≤ (M+B+2)^2
    rw
      [pow_two, mul_add, mul_add, add_mul, add_mul, add_mul, add_mul]; omega
    apply row_card _ _ _ _ _ _ ht ht
    omega
    omega
  test := CountCheck
  total r := r.2.2.val
  valid {V} _ G root hm hr hg wt hw := by
    let := Fintype.ofFinite V
    have hb  := calc
      _ ≤ ∑ _u , B := Finset.sum_le_sum fun u _ => hw u
      _ ≤ _ := by simpa  using Nat.mul_le_mul_right B hm
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp wt
    let c v : Row .. :=
      (p v, ⟨_, Nat.lt_succ_of_le <| (ht.bound hp hr v).trans hb⟩, ⟨_, Nat.lt_succ_of_le hb⟩)
    use c, fun v => ⟨⟨hp v, ht v⟩, fun e => (ht.root_val hp hr v e).symm, fun _ => rfl⟩
    intro b hb'
    obtain ⟨hp', ht'⟩ := checked  b fun v => (hb' v).1
    have p_eq := hp'.unique hp

    rw [p_eq] at ht'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      <| Prod.ext (Fin.ext <| congrFun (uniq _ ht') v) <| Fin.ext <| count b hr hb' v
  sound _ _ hr _ b hb' v := count b hr hb' v

/-- Number-and-connect certificate. -/
def nameScheme M : NameScheme M where
  alphabet := Row M ..
  finite := inferInstance
  card := by
    have ht : M+1 ≤ (M+2)^2
    rw [pow_two, mul_add]; omega
    apply row_card _ _ _ _ _ _ ht
    omega
    omega
    omega
  test := NameCheck
  name r := r.2.2
  valid {V} _ G root hm hr hg := by
    let := Fintype.ofFinite V
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp fun _ => 1
    obtain ⟨n, hn⟩ := prefix_exists hp s
    have rangeS v  := Nat.lt_succ_of_le <| le_trans
      (by simpa  using ht.bound hp hr v) hm
    let c v : Row .. := (p v, ⟨_, rangeS v⟩,
      ⟨_, lt_of_lt_of_le ((hn.numbering hp ht hr).2 v) hm⟩)
    use c, fun v => ⟨⟨hp v, ht v⟩, hn v⟩
    intro b hb
    obtain ⟨hp', ht'⟩ := checked  b fun v => (hb v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    have s_eq := uniq _ ht'
    have hn' := checkedPrefix b hb
    rw [p_eq, s_eq] at hn'

    exact funext fun v => Prod.ext (congrFun p_eq v)
      <| Prod.ext (Fin.ext <| congrFun s_eq v) <| Fin.ext <| congrFun (hn'.unique hp hn) v
  sound {V} _ G root hr c hc := by
    let := Fintype.ofFinite V
    obtain ⟨hp, ht⟩ := checked  c fun v => (hc v).1
    have inj : Injective _ :=
      fun _ _ e => ((checkedPrefix c hc).numbering hp ht hr).1 <| congrArg Fin.val e
    use hp.preconn hr, inj
    simpa using Nat.card_le_card_of_injective _ inj
  rooted G root c hc v := by
    obtain ⟨r, er, _⟩ := (checked  c fun v => (hc v).1).1.reached v
    use r
end Parent
end Separator

theorem HasNames.assemblyStep : HasNames :=
  ⟨fun M => ⟨Separator.Parent.nameScheme M⟩, fun M B => ⟨Separator.Parent.sumScheme ..⟩⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
