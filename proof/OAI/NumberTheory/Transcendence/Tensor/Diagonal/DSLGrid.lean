module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSL
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLift
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLogic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic

/-!
A grid can use the very same helper columns as the short-address challenge.
Both directions carry copies of one transcript. The diagonal cells equate
the two copies, and each other cell tests a two-column projection.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

structure RealizationLoom {α : Type} {b : ℕ} (lab : α → Fin b → Bool) (wt : α → ℤ) (n m : ℕ) where
  le : b ≤ m+1
  Word : Type
  [finite : Finite Word]
  ok : Fin (n+1) → Fin (m+1) → Word → Word → Prop
  bit : Word → Bool
  score : Word → ℤ
  small : ∀ v, (score v).natAbs ≤ 1
  row : α → Fin (n+1) → Word
  col : α → Fin (m+1) → Word
  inj : Function.Injective row
  valid : ∀ a i j, ok i j (row a i) (col a j)
  onto : ∀ u v, (∀ i j, ok i j (u i) (v j)) → ∃ a, row a = u ∧ col a = v
  score_col : ∀ a j, score (col a j) = wt a
  bit_col : ∀ a j, bit (col a (Fin.castLE le j)) = lab a j

attribute [instance] RealizationLoom.finite

private abbrev Cell (w : ℕ) := (Fin (max 4 w) → Bool) × Bool × Bool × Signed 0

private theorem card_cell (w : ℕ) : Nat.card (Cell w) ≤ 2^(max 4 w + 4) := by
  have h : Nat.card (Signed 0) ≤ 4 := by
    refine (Nat.card_le_card_of_injective _ (Codec.signed 0).inj).trans ?_
    change Nat.card (Fin 2 → Bool) ≤ 4
    simp [Nat.card_eq_fintype_card]
  rw [Cell, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    show Nat.card Bool = 2 from by simp, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 h))

open Codec in
theorem Codec.Fast.loom {α : Type} {c : Codec α} {w k b m : ℕ} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, (wt a).natAbs ≤ 1)
    (hb : b ≤ m+1) (hm : k + (2+b)*k ≤ m+1) :
    ∃ L : RealizationLoom lab wt m m, Nat.card L.Word ≤ 2^(max 4 w + 4) := by
  let J := Fin (m+1)
  let e := c.intoFin (h.len_le.trans ((Nat.le_add_right ..).trans hm))
  let f := Fin.castLEEmb hb
  let z (a : α) : Signed 0 := ⟨wt a, hs a⟩
  let out (a : α) : Fin 2 ⊕ Fin b → Bool := Sum.elim ((signed 0).val (z a)) (lab a)
  have bits (i) : Bit w c.src k (out · i) := by
    cases i with
    | inl i => exact hw i.val
    | inr i => exact hl i
  obtain ⟨D,hD,sub⟩ := (Makes.range bits).extend (coords_pull_val c).symm.subset
  have hcost : k + Nat.card (Fin 2 ⊕ Fin b)*k ≤ m+1 := by simpa [Nat.card_sum] using hm
  obtain ⟨H,force⟩ := JointPairs.helpers le_rfl ((h.test.bit.union hD).mono hcost) J
  let r (a : α) (i : J) : Cell w := (H (c.val a) i, c.patch e a i, (word _).patch f (lab a) i, z a)
  have input (a) (i) : (r a (e i)).2.1 = c.val a i := patch_apply ..
  refine ⟨{
    le := hb
    Word := Cell w
    ok := fun i j u v => ∃ a, r a i = u ∧ r a j = v
    bit := fun v => v.2.2.1
    score := fun v => v.2.2.2.val
    small := fun v => v.2.2.2.property
    row := r
    col := r
    inj := fun a b he => c.inj (funext fun i => by rw [← input, he, input])
    valid := fun a _ _ => ⟨a,rfl,rfl⟩
    onto := ?_
    score_col := fun _ _ => rfl
    bit_col := fun _ _ => patch_apply ..
  },card_cell _⟩
  intro u v huv
  have eq : u = v := funext fun i => by
    obtain ⟨a,h₁,h₂⟩ := huv i i
    exact h₁.symm.trans h₂
  subst v
  let E (i : J) := {x | ∃ a, c.val a = x ∧ r a i = u i}
  have inter (i j) : (E i ∩ E j).Nonempty := by
    obtain ⟨a,h₁,h₂⟩ := huv i j
    exact ⟨_, ⟨a,rfl,h₁⟩, ⟨a,rfl,h₂⟩⟩
  let x := fun i => (u (e i)).2.1
  obtain ⟨trace, determined⟩ := force E inter x (by
    rintro _ (⟨i,rfl⟩|⟨b,rfl⟩)
    · refine ⟨e i, ?_⟩
      rintro _ ⟨a,rfl,ha⟩
      exact (input a i).symm.trans (congrArg (fun t => t.2.1) ha)
    · exact ⟨0, fun _ _ => rfl⟩) (fun i => (u i).1) (by
    intro i
    refine ⟨i, ?_⟩
    rintro _ ⟨a,rfl,ha⟩
    exact congrArg Prod.fst ha)
  have valid : x ∈ Set.range c.val := by
    obtain ⟨i,hi⟩ := determined _ (.inl rfl)
    obtain ⟨_,ht,⟨a,rfl,_⟩⟩ := inter i i
    exact (decide_eq_decide.mp (hi _ ht)).mp ⟨a,rfl⟩
  obtain ⟨a,ha⟩ := valid
  have agrees (j : J) (i) : ∃ t, r t j = u j ∧ out t i = out a i := by
    obtain ⟨d,hd,he⟩ := sub (Set.mem_range_self i)
    obtain ⟨l,hl⟩ := determined _ (.inr hd)
    obtain ⟨_,ht,⟨t,rfl,ht'⟩⟩ := inter l j
    exact ⟨t, ht', (congrFun he t).symm.trans
      ((hl _ ht).trans ((congrArg d ha.symm).trans (congrFun he a)))⟩
  suffices r a = u from ⟨a,this,this⟩
  funext j
  refine Prod.ext (by change H (c.val a) j = _; rw [ha]; exact congrFun trace j)
    (Prod.ext ?_ (Prod.ext ?_ ?_))
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      rw [input,ha]
    · obtain ⟨t,ht,_⟩ := huv j j
      simpa only [← ht] using (patch_outside e a hj).trans (patch_outside e t hj).symm
  · by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      obtain ⟨t,ht,hout⟩ := agrees (f i) (.inr i)
      rw [← ht]
      exact (patch_apply (c := word _) f (lab a) i).trans
        (hout.symm.trans (patch_apply (c := word _) f (lab t) i).symm)
    · obtain ⟨t,ht,_⟩ := huv j j
      rw [← ht]
      exact (patch_outside (c := word _) f (lab a) hj).trans
        (patch_outside (c := word _) f (lab t) hj).symm
  · apply (signed 0).inj
    funext i
    obtain ⟨t,ht,hout⟩ := agrees j (.inl i)
    rw [← ht]
    exact hout.symm

/-! ## Realizing the pairwise checks on a rectangular grid  -/

namespace LoomGrid

variable {n m b : ℕ}

abbrev V (n m : ℕ) := Fin (n+1) × Fin (m+1)

/-- Horizontal and vertical edges. -/
def turn : Dart (V n m) → Dart (V n m)
  | ((i,j),0) => Fin.cases ((0,j),0) (fun i => ((i.castSucc,j),2)) i
  | ((i,j),1) => Fin.lastCases ((i,Fin.last m),1) (fun j => ((i,j.succ),3)) j
  | ((i,j),2) => Fin.lastCases ((Fin.last n,j),2) (fun i => ((i.succ,j),0)) i
  | ((i,j),3) => Fin.cases ((i,0),3) (fun j => ((i,j.castSucc),1)) j

attribute [local simp] turn

/-- `turn` fixes a dart or crosses one edge of the grid. -/
theorem turn_ind (Q : Dart (V n m) → Dart (V n m) → Prop) (h : ∀ d, Q d d)
    (h₁ : ∀ i j, Q ((Fin.succ i,j),0) ((i.castSucc,j),2) ∧ Q ((i.castSucc,j),2) ((Fin.succ i,j),0))
    (h₂ : ∀ i j, Q ((i,Fin.castSucc j),1) ((i,j.succ),3) ∧ Q ((i,j.succ),3) ((i,j.castSucc),1)) :
    ∀ d, Q d (turn d) := by
  rintro ⟨⟨i,j⟩,p⟩
  fin_cases p
  · exact Fin.cases (h _) (fun i => (h₁ i j).1) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using h _
    · simpa using (h₂ i j).1
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using h _
    · simpa using (h₁ i j).2
  · exact Fin.cases (h _) (fun j => (h₂ i j).2) j

def grid (n m : ℕ) : Map (V n m) where
  flip := turn
  involutive := by
    have h := turn_ind (n := n) (m := m) (fun d e => turn d = e → turn e = d)
      (fun _ h => h) (fun i j => ⟨fun _ => ?_, fun _ => rfl⟩)
      (fun i j => ⟨fun _ => rfl, fun _ => ?_⟩)
    · exact fun d => h d rfl
    · simp
    · simp

@[simp] theorem flip : (grid n m).flip = turn := rfl

theorem connected : (grid n m).Preconn := by
  have h (i j) : (grid n m).Reach (0,0) (i,j) := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        apply ih.trans
        simpa using (grid n m).reach_flip ((0,j.castSucc),1)
    | succ i ih =>
      apply ih.trans
      simpa using (grid n m).reach_flip ((i.castSucc,j),2)
  exact fun (i,j) (i',j') => (h i j).symm.trans (h i' j')

/-! ### Disk calculation by sweeping rows  -/

section

open Map

theorem cell_glue (u r d l : Plane) (closed : u + r + d + l = 0) (X : List Plane) (h : X.sum = r) :
    (u :: (X ++ [d])).sum + l = 0 ∧
    area [u,r,d,l] + area X = area (u :: (X ++ [d])) := by
  refine ⟨by simpa [h, ← add_assoc], ?_⟩
  change area ([u,r,d] ++ [l]) + _ = _
  rw [area_append_closed _ _ (by simpa [← add_assoc])]
  simp [area_cons, area_append, h, add_comm, add_left_comm]

theorem row_sweep (u r d l : Fin (m+1) → Plane) (closed : ∀ j, u j + r j + d j + l j = 0)
    (adjacent : ∀ j : Fin m, l j.succ = - r j.castSucc) (right : r (Fin.last m) = 0) :
    (List.ofFn u ++ (List.ofFn d).reverse).sum + l 0 = 0 ∧
    ∑ j, area [u j,r j,d j,l j] = area (List.ofFn u ++ (List.ofFn d).reverse) := by
  induction m with
  | zero => simpa [List.ofFn_succ] using cell_glue _ _ _ _ (closed 0) [] right.symm
  | succ m ih =>
    obtain ⟨hs,ha⟩ := ih (u <| Fin.succ ·) (r <| Fin.succ ·) (d <| Fin.succ ·) (l <| Fin.succ ·)
      (fun j => closed _) (fun j => adjacent j.succ) right
    rw [adjacent, Fin.castSucc_zero, ← sub_eq_add_neg, sub_eq_zero] at hs
    rw [List.ofFn_succ, List.ofFn_succ (f:=d), List.reverse_cons, List.cons_append,
      ← List.append_assoc, Fin.sum_univ_succ, ha]
    exact cell_glue _ _ _ _ (closed 0) _ hs

theorem area_prefix {t : ℕ} (f : Fin t → Plane) (hb : b ≤ t) (h : ∀ j, b ≤ j.val → f j = 0) :
    area (List.ofFn f) = area (List.ofFn (fun j => f (Fin.castLE hb j))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  have he : List.ofFn (fun j => f (Fin.natAdd b j)) = List.replicate k 0 := by simp_all
  simp [List.ofFn_add, he, area_append]

def start (hb : b ≤ m+1) (k : Fin b) : V n m := (0, Fin.castLE hb k)

theorem disk (hb : b ≤ m+1) : (grid n m).Disk (List.ofFn fun k : Fin b => (start hb k,0)) := by
  intro u hu
  let A (i) (p) := area (List.ofFn fun j => u ((i,j),p))
  have off (i j) {p : Port} (hp : p ≠ 0) :
      ((i,j),p) ∉ List.ofFn (fun k => (start (n:=n) hb k,0)) := by simp [Ne.symm hp]
  have hrow (i) : ∑ j, vertexArea u (i,j) = A i 0 - A i 2 := by
    have left := hu.zero ((i,0),3) (off _ _ (by decide)) (by simp)
    have right := hu.zero ((i,Fin.last m),1) (off _ _ (by decide)) (by simp)
    obtain ⟨hs,ha⟩ := row_sweep
      (fun j => u ((i,j),0)) (fun j => u ((i,j),1))
      (fun j => u ((i,j),2)) (fun j => u ((i,j),3))
      (fun j => by simpa [Fin.sum_univ_four] using hu.sum (i,j))
      (fun j => by simpa using hu.neg ((i,j.castSucc),1) (off _ _ (by decide))) right
    rw [left, add_zero, List.sum_append] at hs
    rw [area_append_closed _ _ hs, area_reverse] at ha
    rwa [sub_eq_add_neg]
  have hstep (i : Fin n) : A i.succ 0 = A i.castSucc 2 := by
    unfold A
    rw [← area_map_neg (List.ofFn fun j => u ((i.castSucc,j),2)), List.map_ofFn]
    exact congrArg (area ∘ List.ofFn) (funext (fun j => by
      simpa using hu.neg ((i.castSucc,j),2) (off _ _ (by decide))))
  have hlast : A (Fin.last n) 2 = 0 := by
    unfold A
    rw [area_prefix _ (Nat.zero_le _) (fun j _ =>
      hu.zero _ (off _ _ (by decide)) (by simp))]
    simp
  rw [totalArea_eq, Fintype.sum_prod_type, List.map_ofFn]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => A i 2), hlast, add_zero]
  simp_rw [hstep]
  rw [add_sub_cancel_right]
  apply area_prefix _ hb
  intro j hj
  apply hu.zero _ _ (by simp)
  intro he
  obtain ⟨k,he⟩ := List.mem_ofFn.mp he
  have hj' : Fin.castLE hb k = j := congrArg (fun x => x.1.2) he
  exact (Nat.not_lt.mpr hj) (hj' ▸ k.isLt)

end

def terminal (b : ℕ) (v : V n m) : Option (Fin b) :=
  if h : v.1 = 0 ∧ v.2.val < b then some ⟨v.2,h.2⟩ else none

theorem terminal_iff (hb : b ≤ m+1) (v : V n m) (k : Fin b) :
    terminal b v = some k ↔ v = start hb k := by
  constructor
  · intro h
    unfold terminal at h
    split at h
    · rename_i hv
      exact Prod.ext hv.1 (Fin.ext (congrArg (@Fin.val b) (Option.some.inj h)))
    · contradiction
  · rintro rfl
    simp [terminal, start]

theorem panel (hb : b ≤ m+1) : (grid n m).Panel (terminal b) where
  preconn := connected
  each k := by simp [terminal_iff hb]
  stub := by
    rintro ⟨i,j⟩ h
    simp [terminal] at h
    simp [h.1]
  disk_of r hr := by
    simpa [show r = start hb from funext (fun k => (terminal_iff hb _ _).mp (hr k))] using disk hb

/-! ### Installing a loom  -/

variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)

abbrev State (v : V n m) := {q : L.Word × L.Word // L.ok v.1 v.2 q.1 q.2}

def name {X : Type} [Finite X] : X ↪ ℕ :=
  (Finite.equivFin X).toEmbedding.trans Fin.valEmbedding

/-- Carry column word on vertical edges, row word on horizontal edges. -/
def label {v : V n m} (s : State L v) (p : Port) : ℕ :=
  if p = 0 ∨ p = 2 then name s.val.2 else name s.val.1

def rule (v : V n m) : LocalRule where
  state := State L v
  msg := fun s p => (label L s p, label L s p)
  wt := fun s => if v = (0,0) then L.score s.val.2 else 1

def slab : Slab b where
  V := V n m
  G := grid n m
  terminal := terminal b
  panel := panel L.le
  rule := rule L
  bit := fun _ s => L.bit s.val.2

def run (a : α) : ∀ v, State L v := fun v => ⟨(L.row a v.1, L.col a v.2), L.valid a _ _⟩

def valid (u : ∀ v, State L v) : Prop := (grid n m).Match (LocalRule.messages (rule L) u)

theorem valid_run (a : α) : valid L (run L a) := fun d => by
  rw [flip]
  exact turn_ind (fun d e => LocalRule.messages (rule L) (run L a) e =
    LocalRule.messages (rule L) (run L a) d) (fun _ => rfl)
    (fun _ _ => ⟨rfl,rfl⟩) (fun _ _ => ⟨rfl,rfl⟩) d

theorem range_of_valid {u : ∀ v, State L v} (h : valid L u) : u ∈ Set.range (run L) := by
  let x i := (u (i,0)).val.1
  let y j := (u (0,j)).val.2
  have flat {k} (f : Fin (k+1) → L.Word)
      (step : ∀ i : Fin k, name (f i.succ) = name (f i.castSucc)) (i) : f i = f 0 :=
    Fin.induction rfl (fun i h => (name.injective (step i)).trans h) i
  have hx (i j) : (u (i,j)).val.1 = x i :=
    flat (fun t => (u (i,t)).val.1) (fun t => by
      have e := h ((i,t.castSucc),1)
      simp at e
      exact congrArg Prod.fst e) j
  have hy (i j) : (u (i,j)).val.2 = y j :=
    flat (fun t => (u (t,j)).val.2) (fun t => by
      have e := h ((t.castSucc,j),2)
      simp at e
      exact congrArg Prod.fst e) i
  obtain ⟨a,hx',hy'⟩ := L.onto x y (by
    intro i j
    rw [← hx i j, ← hy i j]
    exact (u (i,j)).property)
  exact ⟨a, funext (fun (i,j) => Subtype.ext (Prod.ext
    ((congrFun hx' i).trans (hx i j).symm)
    ((congrFun hy' j).trans (hy i j).symm)))⟩

theorem push_sum {X Y : Type} {f : X → ℤ} {g : Y → ℤ} {e : Y → X} (he : Function.Injective e)
    (hz : ∀ x, x ∉ Set.range e → f x = 0) (hv : ∀ y, f (e y) = g y) : ∑ᶠ x, f x = ∑ᶠ y, g y := by
  rw [← funext hv, ← finsum_mem_range he, finsum_mem_def]
  refine finsum_congr (fun x => ?_)
  by_cases h : x ∈ Set.range e <;> simp [h, hz]

theorem value (x : Fin b → Bool) : (slab L).value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  rw [Slab.value]
  refine push_sum (e := run L) (fun a b h => L.inj (funext fun i =>
    congrArg (fun s => s.val.1) (congrFun h (i,0))))
    (fun u hu => ite_eq_right (fun h => hu (range_of_valid L h.1))) ?_
  intro a
  simp only [show (slab L).G.Match
    (LocalRule.messages (slab L).rule (run L a)) from valid_run L a, true_and]
  change @ite ℤ (∀ v : V n m, ∀ k, terminal b v = some k → L.bit (L.col a v.2) = x k)
    (Classical.propDecidable _)
    (∏ᶠ v : V n m, if v = (0,0) then L.score (L.col a v.2) else 1) 0 = _
  rw [finprod_eq_single _ (0,0) (fun _ hv => ite_eq_right hv), ite_eq_left rfl]
  simp_rw [terminal_iff L.le]
  refine if_congr ?_ (L.score_col a _) rfl
  exact ⟨fun h => funext (fun k => (L.bit_col a k).symm.trans (h _ k rfl)),
    by rintro rfl v k rfl; exact L.bit_col a k⟩

theorem small {w : ℕ} (h : Nat.card L.Word ≤ 2^w) : (slab L).Small ((n+1)*(m+1)) (w+w) where
  size := by
    change Nat.card (V n m) ≤ _
    simp [V]
  small (v : V n m) := by
    have hl (s : State L v) (p : Port) : label L s p < 2^(w+w) := by
      unfold label
      have lt (x : L.Word) := ((Finite.equivFin _ x).isLt).trans_le
        (h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right w w)))
      split <;> exact lt _
    refine ⟨?_, hl, hl, ?_⟩
    · refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans ?_
      rw [Nat.card_prod, pow_add]
      exact Nat.mul_le_mul h h
    · intro (s : State L v)
      change |if v = (0,0) then L.score s.val.2 else 1| ≤ 1
      split
      · simpa [← Int.ofNat_le] using L.small s.val.2
      · simp

end LoomGrid

open LoomGrid in
/-- The slab for a fast weighted enumeration. Width tracks bit locality,
not total derivation size. -/
public theorem Codec.Fast.slab {α : Type} {c : Codec α} {w k b : ℕ} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (Codec.word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, |wt a| ≤ 1) :
    ∃ s : Slab b, s.Small ((b+k+6)^4) (2*w+16) ∧
      ∀ x, s.value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  have hs' (a) : (wt a).natAbs ≤ 1 := by simpa [← Int.ofNat_le] using hs a
  let m := (2+b+1)*(k+1)
  have hb : b ≤ m+1 :=
    calc
      _ ≤ 2+b+1 := (Nat.le_add_left ..).trans (Nat.le_succ _)
      _ ≤ m := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      _ ≤ _ := Nat.le_succ _
  have hm : k + (2+b)*k ≤ m+1 := by
    rw [Nat.add_comm, ← Nat.succ_mul]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.le_succ _)
  obtain ⟨L,hL⟩ := h.loom hl hw hs' hb hm
  refine ⟨_, (small L hL).mono ?_ (by lia), value L⟩
  have hn : m+1 ≤ (b+k+6)^2 :=
    calc
      _ ≤ (2+b+2)*(k+2) := by
        unfold m
        rw [Nat.mul_succ _ (k+1), Nat.succ_mul (2+b+1)]
        exact (Nat.add_le_add_left (Nat.succ_pos _) _).trans (Nat.le_add_right ..)
      _ ≤ _ := by
        rw [pow_two, Nat.add_comm 2 b, Nat.add_assoc b 2 2]
        exact Nat.mul_le_mul (Nat.add_le_add (Nat.le_add_right ..) (by decide : 4 ≤ 6))
          (Nat.add_le_add (Nat.le_add_left ..) (by decide : 2 ≤ 6))
  rw [show 4 = 2+2 from rfl, pow_add]
  exact Nat.mul_le_mul hn hn

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
