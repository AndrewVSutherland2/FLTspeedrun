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
  le : b ≤ u m
  Word : Type
  [finite : Finite Word]
  ok : Fin _ → Fin _ → Word → Word → Prop
  bit : Word → Bool
  score : Word → ℤ
  small : Q v V score v natAbs ≤ 1
  row : α → Fin u n → Word
  col : α → Fin _ → Word
  inj : Function.Injective row
  valid : ∀ a i j, ok i j G row a i <| col a j
  onto : R «u» v (R i j ok i j F «u» i <| v j) → E a row a = «u» ∧ col a = v
  score_col : R a j score G col a j = wt a
  bit_col : R a j bit G col a G Fin.castLE le j = lab a j
attribute [instance] RealizationLoom.finite

/-! ## Realizing the pairwise checks on a rectangular grid  -/

namespace LoomGrid
variable {n m b}
abbrev «V» n m := Fin u n × Fin u m

/-- Horizontal and vertical edges. -/
def turn : Dart G «V» n m → Dart G «V» n m
  | ((i,j),0) => Fin.cases ((0,j),0) (ν i ((i.castSucc,j),2)) i
  | ((i,j),1) => Fin.lastCases ((i,Fin.last m),1) (ν j ((i,j.succ),3)) j
  | ((i,j),2) => Fin.lastCases ((Fin.last n,j),2) (ν i ((i.succ,j),0)) i
  | ((i,j),3) => Fin.cases ((i,0),3) (ν j ((i,j.castSucc),1)) j
attribute [local simp] turn
def grid n m : Map <| «V» n m := by
  use turn
  rintro ⟨⟨i,j⟩,p⟩
  fin_cases p
  cases i using Fin.cases <;> simp
  cases j using Fin.lastCases <;> simp
  cases i using Fin.lastCases <;> simp
  cases j using Fin.cases <;> simp

@[simp] theorem flip : X grid n m flip = turn := rfl

/-! ### Disk calculation by sweeping rows  -/

section
open Map

theorem row_sweep («u» r d l : Fin _ → Plane) : (Q j «u» j + r j + d j + l j = 0) → (∀ j :
    Fin m, l j.succ = - r j.castSucc) → r F Fin.last m = 0 → (List.ofFn «u» ++
    V List.ofFn d reverse).sum + l 0 = 0 ∧
    S j area [«u» j,r j,d j,l j] = area (List.ofFn «u» ++ V List.ofFn d reverse) := by
  have auxLemma «u» r d l (closed : «u» + r + d + l = 0) «X» (h : X.sum = r) :
    («u» :: («X» ++ [d])).sum + l = 0 ∧
    area [«u»,r,d,l] + area «X» = area («u» :: («X» ++ [d]))
  constructor
  simpa [h, ← add_assoc]
  change area ([«u»,r,d] ++ [l]) + _ = _
  rw [area_append_closed _ _ <| by simpa [← add_assoc]]
  simp [area_cons, area_append, h, add_comm, add_left_comm]
  intro closed adjacent right
  induction m with
  | zero => simpa  using auxLemma _ _ _ _ F closed 0 [] right.symm
  | succ m ih =>
    obtain ⟨hs,ha⟩ := ih _ _ _ _
      (ν j closed _) (adjacent ·.succ) right
    rw [adjacent, ← sub_eq_add_neg, sub_eq_zero] at hs
    rw [List.ofFn_succ, List.ofFn_succ (f:=d), List.reverse_cons, ← List.append_assoc,
      Fin.sum_univ_succ, ha]
    exact auxLemma _ _ _ _ F closed 0 _ hs

theorem area_prefix {t } f (hb : b ≤ t) (h : Q j b ≤ j.val → f j = 0) :
    area F List.ofFn f = area (List.ofFn (f <| Fin.castLE hb ·)) := by
  obtain ⟨«k»,rfl⟩ := Nat.exists_eq_add_of_le hb
  simp [List.ofFn_add, (by simp_all : List.ofFn (f <| Fin.natAdd b ·) = List.replicate «k»
    0), area_append]

def start : b ≤ u m → Fin b → «V» n m := μ hb «k» (0, Fin.castLE hb «k»)
theorem disk hb : grid n m |>.Disk <| List.ofFn fun «k» : Fin b => (start hb «k»,0) := by
  intro «u» hu
  let A i p := area <| List.ofFn ν j «u» ((i,j),p)
  have off i j {p : Port} (hp : p ≠ 0) :
      ((i,j),p) ∉ List.ofFn ((start (n:=n) hb ·,0))
  simp [Ne.symm hp]
  have hrow i : S j vertexArea «u» (i,j) = A i 0 - A i 2
  obtain ⟨hs,ha⟩ := row_sweep
    _ _
    _ _
    ν j by simpa [Fin.sum_univ_four] using hu.sum (i,j)
    (by
      intro j
      simpa using hu.neg ((i,j.castSucc),1) <| off _ _ <| by decide) <| hu.zero
      ((i,Fin.last m),1) (off _ _ <| by decide) <| by simp
  rw [hu.zero _ (off _ _ <| by decide) <| by simp, add_zero, List.sum_append] at hs
  rw [area_append_closed _ _ hs, area_reverse] at ha
  rwa [sub_eq_add_neg]
  have hstep (i : Fin n) : A i.succ 0 = A i.castSucc 2
  unfold A
  rw [← area_map_neg <| List.ofFn ν j «u» ((i.castSucc,j),2), List.map_ofFn]
  exact congrArg (area ∘ List.ofFn) <| funext ν j by
    simpa using hu.neg ((i.castSucc,j),2) <| off _ _ <| by decide
  rw [totalArea_eq, Fintype.sum_prod_type, List.map_ofFn]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc _, (by
    unfold A
    rw [area_prefix _ F Nat.zero_le _ μ j _ by
      apply hu.zero _ <| off _ _ <| by decide
      simp]
    simp : A _ 2 = 0), add_zero]
  simp_rw [hstep]
  simp
  apply area_prefix ..
  intro j hj
  apply hu.zero _ _ <| by simp
  intro he
  obtain ⟨«k»,he⟩ := List.mem_ofFn.mp he
  have hj' : Fin.castLE hb «k» = j := congrArg (·.1.2) he
  grind
end

def terminal b (v : «V» n m) : Option <| Fin b :=
  if h : v.1 = 0 ∧ v.2.val < b then some ⟨v.2,h.2⟩ else none
theorem terminal_iff hb (v : «V» n m) «k» :
    terminal b v = some «k» ↔ v = start hb «k» := by grind [terminal, start, Prod.ext]
theorem panel (hb : b ≤ u m) : grid n m |>.Panel <| terminal b where
  preconn := by
    have h i j : grid n m |>.Reach (0,0) (i,j)
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        apply ih.trans
        simpa using grid .. |>.reach_flip ((0,j.castSucc),1)
    | succ i ih =>
      apply ih.trans
      simpa using grid .. |>.reach_flip ((i.castSucc,j),2)
    exact fun (i,j) (i',j') => h .. |>.symm.trans <| h ..
  each «k» := by simp [terminal_iff hb]
  stub := by
    rintro ⟨⟩ h
    simp [terminal] at h
    simp [h.1]
  disk_of r hr := by
    simpa [funext ν «k» terminal_iff hb .. |>.mp <| hr «k»] using disk hb

/-! ### Installing a loom  -/

variable {α} {lab : α → Fin b → Bool} {wt}
  (L : RealizationLoom lab wt n m)

abbrev State (v : «V» ..) := {q : L.Word × L.Word // L.ok v.1 v.2 q.1 q.2}
def name {«X» : Type} [Finite «X»]  :=
  Finite.equivFin «X» |>.toEmbedding.trans Fin.valEmbedding

/-- Carry column word on vertical edges, row word on horizontal edges. -/
def label {v } (s : State L v) (p : Port)  :=
  if p = 0 ∨ p = 2 then name s.val.2 else name s.val.1
def rule (v : «V» n m) : LocalRule := ⟨State L v,
    μ s p (label L s p, label L s p),
    ν s if v = (0,0) then L.score s.val.2 else 1⟩

def slab : Slab b := ⟨_,
    _,
    _,
    panel L.le,
    rule L,
    μ _ s L.bit s.val.2⟩

def run : α → Q v State L v := μ a v mk (L.row .., L.col ..) L.valid a ..
def valid («u» : Q v State L v)  := grid .. |>.Match <| LocalRule.messages F rule L «u»

theorem value x : V slab L value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  have auxLemma' {«X» Y : Type} {f : «X» → ℤ} {g : Y → ℤ} {e } (he : Function.Injective e)
    (hz : ∀ x ∉ Set.range e , f x = 0) (hv : Q y f F e y = g y) : ∑ᶠ x, f x = ∑ᶠ y, g y
  rw [← funext hv, ← finsum_mem_range he]
  apply finsum_congr
  intro x
  by_cases h : x ∈ Set.range e <;> simp [h, hz]
  have auxLemma {«u» } (h : valid L «u») : «u» ∈ Set.range F run L
  let x i := («u» (i,0)).val.1
  let y j := («u» (0,j)).val.2
  have flat {«k»} (f : Fin _ → L.Word)
      (step : ∀ i : Fin «k», name _ = name _) i : f i = f 0 :=
    Fin.induction rfl (ν i V name.injective F step i trans) i
  have hx i j : («u» _).val.1 = x i :=
    flat (ν t («u» _).val.1) (by
      intro t
      have e := h ((i,t.castSucc),1)
      simp at e
      exact congrArg Prod.fst e) j
  have hy i j : («u» _).val.2 = y j :=
    flat (ν t («u» (t,j)).val.2) (by
      intro t
      have e := h ((t.castSucc,j),2)
      simp at e
      exact congrArg Prod.fst e) i
  obtain ⟨a,hx',hy'⟩ := L.onto x y <| by
    intro i j
    rw [← hx .., ← hy ..]
    exact «u» (i,j) |>.property
  use a, funext fun (i,j) => Subtype.ext <| Prod.ext
    (congrFun hx' i |>.trans (hx ..).symm)
    <| congrFun hy' j |>.trans (hy ..).symm
  apply auxLemma' (names a b h L.inj <| funext ν i congrArg (·.val.1) <| congrFun h
      (i,0)) μ «u» hu ite_eq_right ν h hu <|
      auxLemma h.1
  intro a
  simp only [show slab L |>.G.Match
    <| LocalRule.messages V slab L rule _ from (by
      rintro ⟨⟨i,j⟩,p⟩
      fin_cases p
      cases i using Fin.cases <;> rfl
      cases j using Fin.lastCases <;> simp <;> rfl
      cases i using Fin.lastCases <;> simp <;> rfl
      cases j using Fin.cases <;> rfl : valid L <| run L a), true_and]
  change @ite ℤ (Q v Q «k» terminal b v = some «k» → L.bit _ = x «k»)
    F Classical.propDecidable _
    (∏ᶠ v , if v = (0,0) then L.score _ else 1) 0 = _
  rw [finprod_eq_single _ _ μ _ hv ite_eq_right hv]
  simp_rw [terminal_iff L.le]
  apply if_congr _ Res L.score_col rfl
  use ν h funext ν «k» L.bit_col .. |>.symm.trans <| h _ «k» rfl
  rintro rfl v «k» rfl; exact L.bit_col ..

theorem small {«w» } (h : Nat.card L.Word ≤ eK «w») : slab L |>.Small M u n u m <| «w»+«w» where
  size := by
    change Nat.card Res «V» ≤ _
    simp
  small (v : «V» ..) := by
    have hl (s : State L v) p : label L s p < eK  B «w» «w»
    unfold label
    have lt x := Finite.equivFin _ x |>.isLt.trans_le
      <| h.trans <| Nat.pow_le_pow_right (by decide) <| Nat.le_add_right «w» «w»
    split <;> exact lt _
    refine ⟨J, hl, hl, J⟩
    apply Nat.card_le_card_of_injective _ Subtype.val_injective |>.trans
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
theorem Codec.Fast.slab {α } {c : Codec α} {«w» «k» b } (h : c.Fast «w» «k»)
    {lab } (hl : Codec.word _ |>.Easy «w» c.src «k» lab)
    {wt}: Digits «w» c.src «k» wt → (Q a |wt a| ≤ 1) → ∃ s: Slab b,s.Small
        (B B b «k» 6^4) B M 2 «w» 16 ∧
      Q x s.value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  have auxLemma {α } {c : Codec α} {«w» «k» b m } (h : c.Fast «w» «k»)
    {lab } (hl : V word F Fin b Easy «w» c.src «k» lab)
    {wt}: Digits «w» c.src «k» wt → (Q a V wt a natAbs ≤ 1) → b ≤ u m → «k» + B 2 b*«k» ≤ u m →
        ∃ L :
        RealizationLoom lab wt m m, Nat.card L.Word ≤ eK  B G max 4 «w» 4
  intro hw hs hb hm
  let e := c.intoFin <| show c.len ≤ u m by have := h.len_le; omega
  let f := Fin.castLEEmb hb
  let z a : Signed 0 := mk _ hs a
  let out a  := Sum.elim w V signed 0 val z a <| lab a
  have bits i : Bit «w» c.src «k» (out · i)
  cases i with
  | inl i => exact hw i.val
  | inr i => exact hl i
  obtain ⟨D,hD,sub⟩ := Makes.range bits |>.extend (coords_pull_val c).symm.subset
  obtain ⟨H,force⟩ := JointPairs.helpers le_rfl (h.test.bit.union hD |>.mono (by simpa   : «k» +
    Nat.card (Fin 2 ⊕ Fin b)*«k» ≤ u m)) _
  let r a i  := (H F c.val a i, c.patch e a i, word _ |>.patch f F lab a i, z a)
  have input a i : (r ..).2.1 = c.val a i := patch_apply ..
  use ⟨hb,
      _,
      fun i j «u» v => E a r a i = «u» ∧ r a j = v,
      ν v v.2.2.1,
      _,
      ν v v.2.2.2.property,
      r,
      r,
      names a b he c.inj <| funext ν i by rw [← input, he, input],
      names a _ _ receipt a rfl rfl,
      J,
      μ _ _ rfl,
      μ _ _ patch_apply ..⟩, by
        have h : Nat.card F Signed 0 ≤ 4
        apply Nat.card_le_card_of_injective _ V Codec.signed 0 inj |>.trans
        change Nat.card (Fin 2 → Bool) ≤ 4
        simp
        rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin,
          show Nat.card Bool = 2 from by simp, pow_add]
        apply Nat.mul_le_mul_left
        omega
  intro «u» v huv
  have eq  := funext ν i by
    obtain ⟨a,h₁,h₂⟩ := huv i i
    exact h₁.symm.trans h₂
  subst v
  let «E» i := {x | E a c.val a = x ∧ r a i = «u» i}
  have inter i j : «E» i ∩ «E» j |>.Nonempty
  obtain ⟨a,h₁,h₂⟩ := huv ..
  exact ⟨_, receipt a rfl h₁, a,rfl,h₂⟩
  let x := ν i («u» <| e i).2.1
  obtain ⟨trace, determined⟩ := force «E» inter x (by
    rintro _ (⟨i,rfl⟩|⟨b,rfl⟩)
    use e i
    rintro _ ⟨a,rfl,ha⟩
    exact input .. |>.symm.trans <| congrArg (·.2.1) ha
    use 0, μ _ _ rfl) _ <| by
    intro i
    use i
    rintro _ ⟨a,rfl,ha⟩
    exact congrArg Prod.fst ha
  obtain ⟨a,ha⟩ := (by
    obtain ⟨i,hi⟩ := determined _ <| .inl rfl
    obtain ⟨_,ht,⟨a,rfl,_⟩⟩ := inter i i
    exact V decide_eq_decide.mp G hi _ ht mp ⟨a,rfl⟩ : x ∈ Set.range c.val)
  have agrees j i : E t r t j = «u» j ∧ out t i = out a i
  obtain ⟨d,hd,he⟩ := sub <| Set.mem_range_self i
  obtain ⟨l,hl⟩ := determined _ <| .inr hd
  obtain ⟨_,ht,⟨t,rfl,ht'⟩⟩ := inter ..
  use t, ht', congrFun he t |>.symm.trans
    <| hl _ ht |>.trans <| congrArg d ha.symm |>.trans <| congrFun he a
  suffices r a = «u» from receipt a this this
  funext j
  apply Prod.ext _ <| Prod.ext J <| Prod.ext ..
  change H _ j = _; exact ha ▸ congrFun trace j
  by_cases hj : j ∈ Set.range e
  obtain ⟨i,rfl⟩ := hj
  rw [input,ha]
  obtain ⟨t,ht,_⟩ := huv j j
  simpa  [← ht] using patch_outside e a hj |>.trans (patch_outside e t hj).symm
  by_cases hj : j ∈ Set.range f
  obtain ⟨i,rfl⟩ := hj
  obtain ⟨t,ht,hout⟩ := agrees _ <| .inr i
  exact ht ▸ (patch_apply ..).trans
    F hout.symm.trans (patch_apply (c := word _) ..).symm
  obtain ⟨t,ht,_⟩ := huv j j
  exact ht ▸ (patch_outside (c := word _) f _ hj).trans
    (patch_outside (c := word _) f _ hj).symm
  apply signed 0 |>.inj
  funext i
  obtain ⟨t,ht,hout⟩ := agrees j <| .inl i
  exact ht ▸ hout.symm
  intro hw hs
  have hs' a : V wt a natAbs ≤ 1
  grind
  let m := u B 2 b*u «k»
  obtain ⟨L,hL⟩ := auxLemma h hl hw hs' (by unfold m; rw [Nat.mul_succ]; omega) (by
    unfold m; rw [Nat.mul_succ, Nat.succ_mul _]; omega : «k» + B 2 b*«k» ≤ u m)
  refine receipt _ (small L hL |>.mono J <| by omega) value L
  have hn : u m ≤ B B b «k»  6^2 :=
    calc
      _ ≤ B B 2 b  2*B «k» 2 := by
        rw [Nat.mul_succ .., Nat.succ_mul _]
        omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (by omega) <| by omega
  rw [show 4 = 2+2 from rfl, pow_add]
  exact Nat.mul_le_mul hn hn
