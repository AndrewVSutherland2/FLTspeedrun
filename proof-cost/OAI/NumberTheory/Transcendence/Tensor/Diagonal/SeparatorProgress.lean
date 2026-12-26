module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Merging parts by heavy arcs

Given a connected partition p (i.e., each part is connected), merge according
to a star forest on the quotient, via an idempotent f on part names. Each
merger must use an arc whose weight (number of parallel edges) is "heavy" for
the source: at least a constant fraction of its load, where

    load = boundary degree + size / Q.

This ensures the loads are controlled (hence sizes are, too). Choose the stars
greedily, in descending load order, each part becoming a center just if no
earlier center has enough parallel edges to it. Then all arcs between distinct
centers are light for *both* endpoints. A layer-cake argument exploits sparsity
of simple minors to bound the total weight of these arcs by a small fraction of
all crossing darts plus error. The incident weight at non-centers is controlled
by progress: charging it to the heavy merging arcs. Thus the cross-edge count
decreases geometrically to a floor.

Here we prove the requisite estimates for one round. To keep everything
integral the `load` definition is scaled by Q throughout.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator

open Finset

variable {V I : Type}
structure Led (G : Map V) (n p : V → I) : Prop where
  part : G.Part p
  leader : ∀ v, ∃ w, p w = p v ∧ n w = p v

theorem Led.base (G : Map V) (n : V → I) (hn : Function.Injective n) : Led G n n := by
  refine ⟨fun i x y => ?_, fun _ => ⟨_, rfl, rfl⟩⟩
  have : x = y := Subtype.ext (hn (x.property.trans y.property.symm))
  subst y
  exact .refl _

theorem flood {G : Map V} {s t : V → Prop} (hs : (G.induce s).Preconn) (h : ∀ v, s v → t v)
    {x y : Subtype t} (hx : s x) (hy : s y) : (G.induce t).Reach x y := by
  let f : Subtype s → Subtype t := fun v => ⟨v, h _ v.property⟩
  refine (hs ⟨x, hx⟩ ⟨y, hy⟩).map f fun d => ?_
  by_cases ha : s (G.flip (d.1.val, d.2)).1
  · rw [G.induce_flip_of_pos s d ha]
    have hr := (G.induce t).reach_flip (f d.1, d.2)
    simpa only [G.induce_flip_of_pos t (f d.1, d.2) (h _ ha)] using hr
  · rw [G.induce_flip_of_neg s d ha]

variable [DecidableEq I] [Fintype V]

def vol (p : V → I) (i : I) : ℕ := ∑ v, if p v = i then 1 else 0

def wt (G : Map V) (p : V → I) (i j : I) : ℕ :=
  ∑ d : Dart V, if p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j then 1 else 0

variable {G : Map V} {n p : V → I}

theorem vol_card (p : V → I) (i) : vol p i = Nat.card {v // p v = i} := by
  simp [vol, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem wt_symm (G : Map V) (p : V → I) (i j) : wt G p i j = wt G p j i :=
  Fintype.sum_equiv G.involutive.toPerm _ _ fun d => by
    change _ = if p (G.flip d).1 = j ∧ j ≠ i ∧ p (G.flip (G.flip d)).1 = i then _ else _
    rw [G.flip_flip]
    congr 1
    exact propext ⟨fun h => ⟨h.2.2,h.2.1.symm,h.1⟩, fun h => ⟨h.2.2,h.2.1.symm,h.1⟩⟩

theorem dart_of_pos {i j} (h : 0 < wt G p i j) : ∃ d, p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j := by
  simpa [wt, ← sum_filter, Finset.card_pos, Finset.Nonempty] using h

variable [Fintype I]

def degree (G : Map V) (p : V → I) (i) := ∑ j, wt G p i j

def load (G : Map V) (p : V → I) (Q : ℕ) (i) := Q * degree G p i + vol p i

/-- Predicate isolating the sufficient properties of a round. -/
structure Step (G : Map V) (p : V → I) (Q : ℕ) (f : I → I) : Prop where
  idem : ∀ i, f (f i) = f i
  heavy : ∀ i, f i ≠ i → load G p Q i < (1024 * Q) * wt G p i (f i)
  light : ∀ i j, f i = i → f j = j → (1024 * Q) * wt G p i j ≤ load G p Q i

variable {f : I → I} {Q : ℕ}

theorem Step.led (h : Step G p Q f) (hp : Led G n p) : Led G n (fun v => f (p v)) := by
  have toCenter (i) (x : {v // f (p v) = i}) : ∃ y : {v // f (p v) = i},
      (G.induce (fun v => f (p v) = i)).Reach x y ∧ p y = i := by
    by_cases hx : f (p x) = p x
    · exact ⟨x, .refl _, hx.symm.trans x.property⟩
    have ht := h.heavy _ hx
    obtain ⟨d, hd, _, hd'⟩ := dart_of_pos
      (show 0 < wt G p (p x) (f (p x)) from Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt ht))
    let z : {v // f (p v) = i} := ⟨d.1, (congrArg f hd).trans x.property⟩
    have rz := (G.induce (fun v => f (p v) = i)).reach_flip (z, d.2)
    rw [G.induce_flip_of_pos _ (z, d.2)
      (((congrArg f hd').trans (h.idem _)).trans x.property)] at rz
    exact ⟨_, (flood (hp.part (p x)) (fun _ e => (congrArg f e).trans x.property)
      (x := x) (y := z) rfl hd).trans rz, hd'.trans x.property⟩
  constructor
  · intro i x y
    obtain ⟨x', r, he⟩ := toCenter i x
    obtain ⟨y', r', he'⟩ := toCenter i y

    have hsub : ∀ v, p v = i → f (p v) = i := fun _ e =>
      (congrArg f (e.trans he.symm)).trans x'.property
    exact r.trans ((flood (hp.part i) hsub he he').trans r'.symm)
  · intro v
    obtain ⟨x, _, hx⟩ := toCenter (f (p v)) ⟨v, rfl⟩
    obtain ⟨w, hw, hw'⟩ := hp.leader x
    exact ⟨w, (congrArg f (hw.trans hx)).trans (h.idem _), hw'.trans hx⟩

theorem hist (G : Map V) (p : V → I) (i) (P : I → Prop) [DecidablePred P] :
    ∑ j, (if P j then wt G p i j else 0) =
      ∑ v, if p v = i then
        ∑ t : Port, if i ≠ p (G.flip (v, t)).1 ∧ P (p (G.flip (v, t)).1) then 1 else 0
      else 0 := by
  simp only [wt, Fintype.sum_prod_type]
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  by_cases hv : p v = i
  · simp only [hv, true_and, ↓reduceIte]
    refine sum_congr rfl fun t _ => ?_
    simp only [@and_comm (i ≠ _) _, ite_and, sum_ite_eq, mem_filter, mem_univ, true_and]
  · simp [hv]

theorem degree_eq (G : Map V) (p : V → I) (i) :
    degree G p i = ∑ v, if p v = i then
        ∑ t : Port, if p v ≠ p (G.flip (v, t)).1 then 1 else 0
      else 0 := by simpa +contextual [degree] using hist G p i (fun _ => True)

theorem degree_le (G : Map V) (p : V → I) (i) : degree G p i ≤ 4 * vol p i := by
  rw [degree_eq, vol, mul_sum]
  refine sum_le_sum fun v _ => ?_
  split
  · rw [← sum_filter]
    simpa [Port] using (card_filter_le univ (fun t : Port => p v ≠ p (G.flip (v,t)).1))
  · simp

theorem sum_degree (G : Map V) (p : V → I) : ∑ i, degree G p i = G.cross p := by
  simp_rw [degree_eq]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Map.cross, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]

theorem sum_load (G : Map V) (p : V → I) (Q : ℕ) :
    ∑ i, load G p Q i = Q * G.cross p + Nat.card V := by
  simp only [load, sum_add_distrib, ←mul_sum, sum_degree, vol]
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]

theorem degree_coarsen (G : Map V) (p : V → I) (f : I → I) (i) :
    degree G (fun v => f (p v)) i =
      ∑ j, if f j = i then ∑ l, if f l ≠ i then wt G p j l else 0 else 0 := by
  simp_rw [hist]
  rw [degree_eq, eq_comm, ←sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]
  split
  · next e =>
      refine sum_congr rfl fun t _ => ?_
      rw [e]
      simp only [and_iff_right_of_imp
        (show f (p (G.flip (v, t)).1) ≠ i → p v ≠ p (G.flip (v, t)).1 from
          fun h hp => h ((congrArg f hp).symm.trans e))]
      simp only [ne_comm]
  · rfl

theorem load_coarsen_le (G : Map V) (p : V → I) (f : I → I) (Q : ℕ) (i) :
    load G (fun v => f (p v)) Q i ≤ ∑ j, if f j = i then load G p Q j else 0 := by
  simp only [load]
  rw [← sum_filter, sum_add_distrib, ← mul_sum]
  apply Nat.add_le_add

  · rw [degree_coarsen, ← sum_filter]
    exact Nat.mul_le_mul_left Q (sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => by
        split
        · exact le_rfl
        · exact Nat.zero_le _)
  · simp only [vol]
    conv_rhs => rw [sum_comm]
    simp

theorem Step.load_le (h : Step G p Q f) (i) :
    load G (fun v => f (p v)) Q i ≤ 1025 * load G p Q i := calc
  _ ≤ _ := load_coarsen_le ..
  _ ≤ ∑ j, ((if j = i then load G p Q j else 0) + 1024 * Q * wt G p i j) := by
    refine sum_le_sum fun j _ => ?_
    split
    · next e =>
        subst i
        by_cases hj : j = f j
        · rw [ite_eq_left hj]; exact Nat.le_add_right _ _
        · rw [wt_symm]
          exact (h.heavy j (Ne.symm hj)).le.trans (Nat.le_add_left _ _)
    · exact Nat.zero_le _
  _ ≤ _ := by
    rw [sum_add_distrib, ←mul_sum, sum_ite_eq' univ]
    simp only [mem_univ, ↓reduceIte]
    rw [mul_assoc, ←degree]
    rw [Nat.succ_mul 1024, Nat.add_comm]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _

omit [DecidableEq I] in
private theorem layer (m : ℕ) (a : I → ℕ) (ha : ∀ i, a i ≤ m) :
    ∑ i, a i = ∑ t ∈ range m, (univ.filter fun i => t < a i).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←card_filter, show (range m).filter (· < a i) = range (a i) by
    ext; simp only [mem_filter, mem_range]; exact and_iff_right_of_imp (fun e => e.trans_le (ha i)),
    card_range]

theorem Step.centers (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
  let a (ij : I × I) := if f ij.1 = ij.1 ∧ f ij.2 = ij.2 then 1024 * Q * wt G p ij.1 ij.2 else 0
  let b := load G p Q
  have ha (ij) : a ij ≤ m := by
    unfold a
    split
    · next e => exact (h.light ij.1 ij.2 e.1 e.2).trans (hm ij.1)
    · exact Nat.zero_le _
  rw [← Fintype.sum_prod_type a, layer m _ ha]
  have hb (t) : (univ.filter fun ij => t < a ij).card ≤
      200 * ((univ.filter fun i => t < b i).card + k) := by
    refine (card_le_card ?_).trans (hs p hp _)
    rintro ⟨i, j⟩ hij
    have hij := (mem_filter.mp hij).2
    dsimp [a] at hij
    split at hij
    · next e =>
        obtain ⟨d, hi, ne, hj⟩ := dart_of_pos (Nat.pos_of_ne_zero (fun hx => by
          simp [hx] at hij) : 0 < wt G p i j)
        simp only [Map.mem_arcs, mem_filter, mem_univ, true_and]
        refine ⟨hij.trans_le (h.light i j e.1 e.2), ?_, ne, d, hi, hj⟩
        rw [wt_symm] at hij
        exact hij.trans_le (h.light j i e.2 e.1)
    · exact (Nat.not_lt_zero _ hij).elim
  rw [←sum_load, layer m b hm]
  simpa only [←mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] using
    sum_le_sum (s := range m) (fun t _ => hb t)

theorem Step.cross_le (h : Step G p Q f) :
    G.cross (fun v => f (p v)) + (∑ i, wt G p i (f i)) ≤ G.cross p := by
  simp_rw [←sum_degree, degree_coarsen]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, ←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [show wt G p i (f i) = ∑ j, if j = f i then wt G p i j else 0 by simp, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = f i
  · simp [e, h.idem]
  · rw [ite_eq_right e, Nat.add_zero]
    split <;> simp

/-- Twice the center weight is covered by the total weight and the error.
The discarded edges pay for the remaining weight at both endpoints. -/
private theorem progress_aux {x y c s d n t : ℕ} (full : x ≤ c+s+s)
    (leaf : s ≤ 1024*d) (center : 1024*c ≤ 200*((x+n)+t)) (rem : y+d ≤ x) :
    x + 4096*y ≤ 4096*x + n + t := by
  have hc : 2*c ≤ x+n+t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 512 by decide)
    rw [← Nat.mul_assoc]
    exact center.trans (Nat.mul_le_mul_right _ (by decide))
  have hs : 2*(s+s) ≤ 4096*d := by
    rw [← Nat.two_mul, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 4 leaf).trans_eq (Nat.mul_assoc 4 1024 d).symm
  rw [Nat.add_assoc] at full
  have le := Nat.mul_le_mul_left 2 full
  rw [Nat.mul_add, Nat.two_mul x] at le
  have pay := le.trans (Nat.add_le_add hc hs)
  rw [Nat.add_assoc x n, Nat.add_assoc x, Nat.add_comm (n+t)] at pay
  have total := Nat.mul_le_mul_left 4096 rem
  rw [Nat.mul_add, Nat.add_comm] at total
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_right (Nat.le_of_add_le_add_left pay) _).trans (by
    rw [Nat.add_right_comm]
    exact Nat.add_le_add_right total _)

theorem Step.progress (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    let N := Nat.card V
    let x := Q * G.cross p
    let y := Q * G.cross (fun v => f (p v))
    x + 4096 * y ≤ 4096 * x + N + m * k := by
  let c (i j) := if f i = i ∧ f j = j then Q * wt G p i j else 0
  let s (i j) := if f i = i then 0 else Q * wt G p i j
  have full : Q * G.cross p ≤ (∑ i, ∑ j, c i j) + (∑ i, ∑ j, s i j) + ∑ i, ∑ j, s i j := by
    conv_rhs => rhs; rw [sum_comm]
    rw [←sum_degree]
    simp only [degree, mul_sum, ←sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    dsimp [c,s]
    rw [wt_symm G p j]
    by_cases hi : f i = i <;> by_cases hj : f j = j <;> simp [hi,hj]
  have leaf : ∑ i, ∑ j, s i j ≤ 1024 * (Q * ∑ i, wt G p i (f i)) := by
    rw [←mul_assoc, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : f i = i
    · simp [s, hi]
    · simp only [s, ite_eq_right hi, ←mul_sum]
      exact le_trans (Nat.le_add_right _ _) (h.heavy i hi).le

  have center : 1024 * (∑ i, ∑ j, c i j) ≤ 200 * ((Q * G.cross p + Nat.card V) + m * k) := by
    simpa only [mul_sum, c, mul_ite, mul_zero, mul_assoc] using h.centers hp hm hs
  have rem := Nat.mul_le_mul_left Q h.cross_le
  rw [Nat.mul_add] at rem
  exact progress_aux full leaf center rem

/-! ## Iterating -/

private theorem decay (x : ℕ → ℕ) (F b : ℕ)
    (h : ∀ i < 4096 * b, x i + 4096 * x (i+1) ≤ 4096 * x i + F) :
    2^b * (x (4096 * b) - F) ≤ x 0 := by
  let y := fun i => x i - F
  have hy (i) (hi : i < 4096 * b) : y i + 4096 * y (i+1) ≤ 4096 * y i := by
    -- Once the next value falls below the floor, its excess is zero.
    by_cases done : x (i+1) ≤ F
    · rw [show y (i+1) = 0 from Nat.sub_eq_zero_of_le done, mul_zero, add_zero]
      exact Nat.le_mul_of_pos_left _ (by decide)
    have tail := Nat.mul_le_mul_left 4096 (not_le.mp done).le
    have step := h i hi
    unfold y
    rw [Nat.mul_sub, Nat.mul_sub, ← Nat.add_sub_assoc tail]
    rcases le_total F (x i) with large|small
    · refine Nat.sub_le_sub_right ?_ _
      rw [Nat.add_comm (x i - F), ← Nat.add_sub_assoc large, Nat.add_comm]
      exact Nat.sub_le_iff_le_add.mpr step
    · rw [Nat.sub_eq_zero_of_le small, Nat.zero_add]
      have le : 4096*x i + F ≤ x i + 4096*F := by
        rw [show 4096 = 4095+1 from rfl, Nat.succ_mul 4095, Nat.succ_mul 4095 F,
          Nat.add_right_comm, Nat.add_comm (x i)]
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ small) _) _
      rw [Nat.sub_eq_zero_of_le (Nat.add_le_add_iff_left.mp (step.trans le))]
      exact Nat.zero_le _
  have iter (j i) (hij : j + i ≤ 4096 * b) : i * y (j+i) + 4096 * y (j+i) ≤ 4096 * y j := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := hy (j+i) hij
      have mono := Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans step)
        (show 0 < 4096 by decide)
      rw [Nat.succ_mul, Nat.add_assoc]
      exact (Nat.add_le_add (Nat.mul_le_mul_left i mono)
        ((Nat.add_le_add_right mono _).trans step)).trans
        (ih (Nat.le_of_succ_le hij))
  suffices ∀ b' ≤ b, 2^b' * y (4096*b') ≤ x 0 from this b le_rfl
  intro b' hb'
  induction b' with
  | zero => simp [y]
  | succ b' ih =>
    rw [pow_succ, mul_assoc, Nat.mul_succ]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (ih (Nat.le_of_succ_le hb'))
    have e := iter (4096*b') 4096 (by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hb')
    rw [← Nat.mul_add, ← Nat.two_mul] at e
    exact Nat.le_of_mul_le_mul_left e (by decide)

theorem iterates (G : Map V) (n : V → I) (hn : Function.Injective n)
    (p : ℕ → V → I) (p0 : p 0 = n) {b Q}
    (hs : ∀ t < 4096*b, ∃ f, Step G (p t) Q f ∧ p (t+1) = fun v => f (p t v))
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b) (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    Cut G n (p (4096*b)) a K := by
  have good (t) (ht : t ≤ 4096*b) : Led G n (p t) ∧ ∀ i, load G (p t) Q i ≤ 1025^t * (Q*4+1) := by
    induction t with
    | zero =>
      rw [p0, pow_zero, one_mul]
      refine ⟨.base _ _ hn, fun i => ?_⟩
      have h : vol n i ≤ 1 := by
        simp only [vol, ← sum_filter, sum_const, smul_eq_mul, mul_one, card_le_one_iff]
        exact fun hx hy => hn ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      have d := (degree_le G n i).trans (Nat.mul_le_mul_left 4 h)
      exact Nat.add_le_add (Nat.mul_le_mul_left Q d) h
    | succ t ih =>
      obtain ⟨ihg, ih⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨f, hf, e⟩ := hs t ht
      rw [e, pow_succ', mul_assoc]
      exact ⟨hf.led ihg, fun i => le_trans (hf.load_le i) (Nat.mul_le_mul_left _ (ih i))⟩
  have reach (t) (ht : t ≤ 4096*b) (i) : load G (p t) Q i ≤ K :=
    ((good t ht).2 i).trans ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) ht)).trans hK)
  have led := (good _ le_rfl).1
  refine ⟨led.part, led.leader, fun i => ?_, ?_⟩
  · rw [←vol_card]
    exact le_trans (Nat.le_add_left ..) (reach _ le_rfl i)

  · intro k hk
    have raw (t) (ht : t < 4096*b) :
        Q * G.cross (p t) + 4096 * (Q * G.cross (p (t+1))) ≤
          4096 * (Q * G.cross (p t)) + (Nat.card V + K * k) := by
      obtain ⟨f, hf, e⟩ := hs t ht
      rw [e, ←add_assoc (4096 * (Q * G.cross (p t)))]
      exact hf.progress (good t ht.le).1.part (reach t ht.le) hk
    have bound : Q * G.cross (p (4096*b)) - (Nat.card V + K * k) ≤ Nat.card V := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
      exact (decay (fun t => Q * G.cross (p t)) _ b raw).trans (calc
        Q * G.cross (p 0) ≤ Q * Nat.card (Dart V) :=
          Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective)
        _ = 4*Q * Nat.card V := by
          rw [Nat.card_prod, Nat.card_fin, mul_comm _ 4, ← mul_assoc, mul_comm Q 4]
        _ ≤ 2^b * Nat.card V := Nat.mul_le_mul_right _ hb)
    have q := Nat.mul_le_mul_right (G.cross (p (4096*b))) ha
    rw [Nat.mul_assoc] at q
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    rw [Nat.two_mul (Nat.card V + _)]
    exact (q.trans (Nat.sub_le_iff_le_add.mp bound)).trans
      (Nat.add_le_add_right (Nat.le_add_right _ _) _)

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
