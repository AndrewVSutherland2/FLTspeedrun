-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLift
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic

/-!
A grid can use the very same helper columns as the short-address challenge.
Both directions carry copies of one transcript. The diagonal cells equate
the two copies, and each other cell tests a two-column projection.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
structure RealizationLoom {α : Type} {b } (lab : α → Fin b → Bool) (wt : α → ℤ) n m where
  le : b ≤ m+1
  Word : Type
  [finite : Finite Word]
  ok : Fin _ → Fin _ → Word → Word → Prop
  bit : Word → Bool
  score : Word → ℤ
  small : ∀ v, (score v).natAbs ≤ 1
  row : α → Fin (n+1) → Word
  col : α → Fin _ → Word
  inj : Function.Injective row
  valid : ∀ a i j, ok i j (row a i) <| col a j
  onto : ∀ u v, (∀ i j, ok i j (u i) <| v j) → ∃ a, row a = u ∧ col a = v
  score_col : ∀ a j, score (col a j) = wt a
  bit_col : ∀ a j, bit (col a <| Fin.castLE le j) = lab a j
attribute [instance] RealizationLoom.finite
abbrev Cell w := (Fin (max 4 w) → Bool) × Bool × Bool × Signed 0
theorem card_cell w : Nat.card (Cell w) ≤ 2^(max 4 w + 4) := by
  have h : Nat.card (Signed 0) ≤ 4
  apply (Nat.card_le_card_of_injective _ (Codec.signed 0).inj).trans
  change Nat.card (Fin 2 → Bool) ≤ 4
  simp 
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    show Nat.card Bool = 2 from by simp, pow_add]
  apply Nat.mul_le_mul_left
  omega

open Codec in
theorem Codec.Fast.loom {α } {c : Codec α} {w k b m } (h : c.Fast w k)
    {lab } (hl : (word <| Fin b).Easy w c.src k lab)
    {wt } (hw : Digits w c.src k wt) (hs : ∀ a, (wt a).natAbs ≤ 1)
    (hb : b ≤ m+1) (hm : k + (2+b)*k ≤ m+1) :
    ∃ L : RealizationLoom lab wt m m, Nat.card L.Word ≤ 2^(max 4 w + 4) := by
  let e := c.intoFin <| show c.len ≤ m+1 by have := h.len_le; omega
  let f := Fin.castLEEmb hb
  let z a : Signed 0 := ⟨_, hs a⟩
  let out a  := Sum.elim ((signed 0).val <| z a) <| lab a
  have bits i : Bit w c.src k (out · i)
  cases i with
  | inl i => exact hw i.val
  | inr i => exact hl i
  obtain ⟨D,hD,sub⟩ := (Makes.range bits).extend (coords_pull_val c).symm.subset
  obtain ⟨H,force⟩ := JointPairs.helpers le_rfl ((h.test.bit.union hD).mono (by simpa   : k +
    Nat.card (Fin 2 ⊕ Fin b)*k ≤ m+1)) _
  let r a i  := (H (c.val a) i, c.patch e a i, (word _).patch f (lab a) i, z a)
  have input a i : (r ..).2.1 = c.val a i := patch_apply ..
  use ⟨hb,
      _,
      fun i j u v => ∃ a, r a i = u ∧ r a j = v,
      fun v => v.2.2.1,
      _,
      fun v => v.2.2.2.property,
      r,
      r,
      fun a b he => c.inj <| funext fun i => by rw [← input, he, input],
      fun a _ _ => ⟨a,rfl,rfl⟩,
      ?_,
      fun _ _ => rfl,
      fun _ _ => patch_apply ..⟩, card_cell _
  intro u v huv
  have eq  := funext fun i => by
    obtain ⟨a,h₁,h₂⟩ := huv i i
    exact h₁.symm.trans h₂
  subst v
  let E i := {x | ∃ a, c.val a = x ∧ r a i = u i}
  have inter i j : (E i ∩ E j).Nonempty
  obtain ⟨a,h₁,h₂⟩ := huv ..
  exact ⟨_, ⟨a,rfl,h₁⟩, a,rfl,h₂⟩
  let x := fun i => (u <| e i).2.1
  obtain ⟨trace, determined⟩ := force E inter x (by
    rintro _ (⟨i,rfl⟩|⟨b,rfl⟩)
    use e i
    rintro _ ⟨a,rfl,ha⟩
    exact (input ..).symm.trans <| congrArg (fun t => t.2.1) ha
    use 0, fun _ _ => rfl) _ <| by
    intro i
    use i
    rintro _ ⟨a,rfl,ha⟩
    exact congrArg Prod.fst ha
  obtain ⟨a,ha⟩ := (by
    obtain ⟨i,hi⟩ := determined _ <| .inl rfl
    obtain ⟨_,ht,⟨a,rfl,_⟩⟩ := inter i i
    exact (decide_eq_decide.mp <| hi _ ht).mp ⟨a,rfl⟩ : x ∈ Set.range c.val)
  have agrees j i : ∃ t, r t j = u j ∧ out t i = out a i
  obtain ⟨d,hd,he⟩ := sub <| Set.mem_range_self i
  obtain ⟨l,hl⟩ := determined _ <| .inr hd
  obtain ⟨_,ht,⟨t,rfl,ht'⟩⟩ := inter ..
  use t, ht', (congrFun he t).symm.trans
    <| (hl _ ht).trans <| (congrArg d ha.symm).trans <| congrFun he a
  suffices r a = u from ⟨a,this,this⟩
  funext j
  apply Prod.ext _ <| Prod.ext ?_ <| Prod.ext ..
  change H _ j = _; exact ha ▸ congrFun trace j
  by_cases hj : j ∈ Set.range e
  obtain ⟨i,rfl⟩ := hj
  rw [input,ha]
  obtain ⟨t,ht,_⟩ := huv j j
  simpa  [← ht] using (patch_outside e a hj).trans (patch_outside e t hj).symm
  by_cases hj : j ∈ Set.range f
  obtain ⟨i,rfl⟩ := hj
  obtain ⟨t,ht,hout⟩ := agrees _ <| .inr i
  exact ht ▸ (patch_apply ..).trans
    (hout.symm.trans (patch_apply (c := word _) ..).symm)
  obtain ⟨t,ht,_⟩ := huv j j
  exact ht ▸ (patch_outside (c := word _) f _ hj).trans
    (patch_outside (c := word _) f _ hj).symm
  apply (signed 0).inj
  funext i
  obtain ⟨t,ht,hout⟩ := agrees j <| .inl i
  exact ht ▸ hout.symm

/-! ## Realizing the pairwise checks on a rectangular grid  -/

namespace LoomGrid
variable {n m b : ℕ}
abbrev V n m := Fin (n+1) × Fin (m+1)

/-- Horizontal and vertical edges. -/
def turn : Dart (V n m) → Dart (V n m)
  | ((i,j),0) => Fin.cases ((0,j),0) (fun i => ((i.castSucc,j),2)) i
  | ((i,j),1) => Fin.lastCases ((i,Fin.last m),1) (fun j => ((i,j.succ),3)) j
  | ((i,j),2) => Fin.lastCases ((Fin.last n,j),2) (fun i => ((i.succ,j),0)) i
  | ((i,j),3) => Fin.cases ((i,0),3) (fun j => ((i,j.castSucc),1)) j
attribute [local simp] turn
def grid n m : Map <| V n m := by
  use turn
  rintro ⟨⟨i,j⟩,p⟩
  fin_cases p
  cases i using Fin.cases <;> simp
  cases j using Fin.lastCases <;> simp
  cases i using Fin.lastCases <;> simp
  cases j using Fin.cases <;> simp

@[simp] theorem flip : (grid n m).flip = turn := rfl
theorem connected : (grid n m).Preconn := by
  have h i j : (grid n m).Reach (0,0) (i,j)
  induction i using Fin.induction with
  | zero =>
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      apply ih.trans
      simpa using (grid ..).reach_flip ((0,j.castSucc),1)
  | succ i ih =>
    apply ih.trans
    simpa using (grid ..).reach_flip ((i.castSucc,j),2)
  exact fun (i,j) (i',j') => (h ..).symm.trans <| h ..

/-! ### Disk calculation by sweeping rows  -/

section
open Map
theorem cell_glue u r d l (closed : u + r + d + l = 0) X (h : X.sum = r) :
    (u :: (X ++ [d])).sum + l = 0 ∧
    area [u,r,d,l] + area X = area (u :: (X ++ [d])) := by
  constructor
  simpa [h, ← add_assoc]
  change area ([u,r,d] ++ [l]) + _ = _
  rw [area_append_closed _ _ <| by simpa [← add_assoc]]
  simp [area_cons, area_append, h, add_comm, add_left_comm]

theorem row_sweep (u r d l : Fin _ → Plane) (closed : ∀ j, u j + r j + d j + l j = 0)
    (adjacent : ∀ j : Fin m, l j.succ = - r j.castSucc) (right : r (Fin.last m) = 0) :
    (List.ofFn u ++ (List.ofFn d).reverse).sum + l 0 = 0 ∧
    ∑ j, area [u j,r j,d j,l j] = area (List.ofFn u ++ (List.ofFn d).reverse) := by
  induction m with
  | zero => simpa  using cell_glue _ _ _ _ (closed 0) [] right.symm
  | succ m ih =>
    obtain ⟨hs,ha⟩ := ih _ _ _ _
      (fun j => closed _) (fun j => adjacent j.succ) right
    rw [adjacent, ← sub_eq_add_neg, sub_eq_zero] at hs
    rw [List.ofFn_succ, List.ofFn_succ (f:=d), List.reverse_cons, ← List.append_assoc,
      Fin.sum_univ_succ, ha]
    exact cell_glue _ _ _ _ (closed 0) _ hs

theorem area_prefix {t } f (hb : b ≤ t) (h : ∀ j, b ≤ j.val → f j = 0) :
    area (List.ofFn f) = area (List.ofFn fun j => f <| Fin.castLE hb j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  simp [List.ofFn_add, (by simp_all : List.ofFn (fun j => f <| Fin.natAdd b j) = List.replicate k
    0), area_append]

def start (hb : b ≤ m+1) (k : Fin b) : V n m := (0, Fin.castLE hb k)
theorem disk hb : (grid n m).Disk <| List.ofFn fun k : Fin b => (start hb k,0) := by
  intro u hu
  let A i p := area <| List.ofFn fun j => u ((i,j),p)
  have off i j {p : Port} (hp : p ≠ 0) :
      ((i,j),p) ∉ List.ofFn fun k => (start (n:=n) hb k,0)
  simp [Ne.symm hp]
  have hrow i : ∑ j, vertexArea u (i,j) = A i 0 - A i 2
  obtain ⟨hs,ha⟩ := row_sweep
    _ _
    _ _
    fun j => by simpa [Fin.sum_univ_four] using hu.sum (i,j)
    (fun j => by simpa using hu.neg ((i,j.castSucc),1) <| off _ _ <| by decide) <| hu.zero
      ((i,Fin.last m),1) (off _ _ <| by decide) <| by simp
  rw [hu.zero _ (off _ _ <| by decide) <| by simp, add_zero, List.sum_append] at hs
  rw [area_append_closed _ _ hs, area_reverse] at ha
  rwa [sub_eq_add_neg]
  have hstep (i : Fin n) : A i.succ 0 = A i.castSucc 2
  unfold A
  rw [← area_map_neg <| List.ofFn fun j => u ((i.castSucc,j),2), List.map_ofFn]
  exact congrArg (area ∘ List.ofFn) <| funext fun j => by
    simpa using hu.neg ((i.castSucc,j),2) <| off _ _ <| by decide
  rw [totalArea_eq, Fintype.sum_prod_type, List.map_ofFn]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc _, (by
    unfold A
    rw [area_prefix _ (Nat.zero_le _) fun j _ =>
      by
      apply hu.zero _ <| off _ _ <| by decide
      simp]
    simp : A _ 2 = 0), add_zero]
  simp_rw [hstep]
  simp
  apply area_prefix ..
  intro j hj
  apply hu.zero _ _ <| by simp
  intro he
  obtain ⟨k,he⟩ := List.mem_ofFn.mp he
  have hj' : Fin.castLE hb k = j := congrArg (fun x => x.1.2) he
  grind
end

def terminal b (v : V n m) : Option <| Fin b :=
  if h : v.1 = 0 ∧ v.2.val < b then some ⟨v.2,h.2⟩ else none
theorem terminal_iff hb (v : V n m) k :
    terminal b v = some k ↔ v = start hb k := by grind [terminal, start, Prod.ext]
theorem panel (hb : b ≤ m+1) : (grid n m).Panel <| terminal b where
  preconn := connected
  each k := by simp [terminal_iff hb]
  stub := by
    rintro ⟨⟩ h
    simp [terminal] at h
    simp [h.1]
  disk_of r hr := by
    simpa [funext fun k => (terminal_iff hb ..).mp <| hr k] using disk hb

/-! ### Installing a loom  -/

variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)

abbrev State (v : V ..) := {q : L.Word × L.Word // L.ok v.1 v.2 q.1 q.2}
def name {X : Type} [Finite X]  :=
  (Finite.equivFin X).toEmbedding.trans Fin.valEmbedding

/-- Carry column word on vertical edges, row word on horizontal edges. -/
def label {v } (s : State L v) (p : Port)  :=
  if p = 0 ∨ p = 2 then name s.val.2 else name s.val.1
def rule (v : V n m) : LocalRule := ⟨State L v,
    fun s p => (label L s p, label L s p),
    fun s => if v = (0,0) then L.score s.val.2 else 1⟩

def slab : Slab b := ⟨_,
    _,
    _,
    panel L.le,
    rule L,
    fun _ s => L.bit s.val.2⟩

def run (a : α) : ∀ v, State L v := fun v => ⟨(L.row .., L.col ..), L.valid a ..⟩
def valid (u : ∀ v, State L v)  := (grid ..).Match <| LocalRule.messages (rule L) u
theorem valid_run a : valid L <| run L a := by
  rintro ⟨⟨i,j⟩,p⟩
  fin_cases p
  cases i using Fin.cases <;> rfl
  cases j using Fin.lastCases <;> simp <;> rfl
  cases i using Fin.lastCases <;> simp <;> rfl
  cases j using Fin.cases <;> rfl

theorem range_of_valid {u } (h : valid L u) : u ∈ Set.range (run L) := by
  let x i := (u (i,0)).val.1
  let y j := (u (0,j)).val.2
  have flat {k} (f : Fin _ → L.Word)
      (step : ∀ i : Fin k, name _ = name _) i : f i = f 0 :=
    Fin.induction rfl (fun i => (name.injective <| step i).trans) i
  have hx i j : (u _).val.1 = x i :=
    flat (fun t => (u _).val.1) (fun t => by
      have e := h ((i,t.castSucc),1)
      simp at e
      exact congrArg Prod.fst e) j
  have hy i j : (u _).val.2 = y j :=
    flat (fun t => (u (t,j)).val.2) (fun t => by
      have e := h ((t.castSucc,j),2)
      simp at e
      exact congrArg Prod.fst e) i
  obtain ⟨a,hx',hy'⟩ := L.onto x y <| by
    intro i j
    rw [← hx .., ← hy ..]
    exact (u (i,j)).property
  use a, funext fun (i,j) => Subtype.ext <| Prod.ext
    ((congrFun hx' i).trans (hx ..).symm)
    <| (congrFun hy' j).trans (hy ..).symm

theorem push_sum {X Y : Type} {f : X → ℤ} {g : Y → ℤ} {e } (he : Function.Injective e)
    (hz : ∀ x ∉ Set.range e , f x = 0) (hv : ∀ y, f (e y) = g y) : ∑ᶠ x, f x = ∑ᶠ y, g y := by
  rw [← funext hv, ← finsum_mem_range he]
  apply finsum_congr
  intro x
  by_cases h : x ∈ Set.range e <;> simp [h, hz]

theorem value x : (slab L).value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  apply push_sum  (fun a b h => L.inj <| funext fun i =>
    congrArg (fun s => s.val.1) <| congrFun h (i,0)) fun u hu => ite_eq_right fun h => hu <|
      range_of_valid L h.1
  intro a
  simp only [show (slab L).G.Match
    <| LocalRule.messages (slab L).rule _ from valid_run L a, true_and]
  change @ite ℤ (∀ v , ∀ k, terminal b v = some k → L.bit _ = x k)
    (Classical.propDecidable _)
    (∏ᶠ v , if v = (0,0) then L.score _ else 1) 0 = _
  rw [finprod_eq_single _ _ fun _ hv => ite_eq_right hv]
  simp_rw [terminal_iff L.le]
  apply if_congr _ (L.score_col ..) rfl
  use fun h => funext fun k => (L.bit_col ..).symm.trans <| h _ k rfl
  rintro rfl v k rfl; exact L.bit_col ..

theorem small {w } (h : Nat.card L.Word ≤ 2^w) : (slab L).Small ((n+1)*(m+1)) <| w+w where
  size := by
    change Nat.card (V ..) ≤ _
    simp 
  small (v : V ..) := by
    have hl (s : State L v) p : label L s p < 2^(w+w)
    unfold label
    have lt x := (Finite.equivFin _ x).isLt.trans_le
      <| h.trans <| Nat.pow_le_pow_right (by decide) <| Nat.le_add_right w w
    split <;> exact lt _
    refine ⟨?_, hl, hl, ?_⟩
    apply (Nat.card_le_card_of_injective _ Subtype.val_injective).trans
    rw [Nat.card_prod, pow_add]
    exact Nat.mul_le_mul h h
    intro s
    change |if v = (0,0) then L.score s.val.2 else 1| ≤ 1
    have := L.small s.val.2
    grind
end LoomGrid

open LoomGrid in
/-- The slab for a fast weighted enumeration. Width tracks bit locality,
not total derivation size. -/
theorem Codec.Fast.slab {α } {c : Codec α} {w k b } (h : c.Fast w k)
    {lab } (hl : (Codec.word _).Easy w c.src k lab)
    {wt } (hw : Digits w c.src k wt) (hs : ∀ a, |wt a| ≤ 1) :
    ∃ s : Slab b, s.Small ((b+k+6)^4) (2*w+16) ∧
      ∀ x, s.value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  have hs' a : (wt a).natAbs ≤ 1
  grind
  let m := (2+b+1)*(k+1)
  obtain ⟨L,hL⟩ := h.loom hl hw hs' (by unfold m; rw [Nat.mul_succ]; omega) (by
    unfold m; rw [Nat.mul_succ, Nat.succ_mul _]; omega : k + (2+b)*k ≤ m+1)
  refine ⟨_, (small L hL).mono ?_ <| by omega, value L⟩
  have hn : m+1 ≤ (b+k+6)^2 :=
    calc
      _ ≤ (2+b+2)*(k+2) := by
        rw [Nat.mul_succ .., Nat.succ_mul _]
        omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (by omega) <| by omega
  rw [show 4 = 2+2 from rfl, pow_add]
  exact Nat.mul_le_mul hn hn
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
