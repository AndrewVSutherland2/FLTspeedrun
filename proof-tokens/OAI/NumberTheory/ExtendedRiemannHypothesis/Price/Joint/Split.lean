-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Coupling
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Cut

/-!
# Splitting priced landscapes, and joint placement convexity

Main result: `Price.real_between`. We establish `Splits` (see `Joint.Coupling`)
for *billable* landscapes: normalized prices attained by tensors with
fixed sites (`S`) and moving sites (`M`).

* `splits`: amplify via tensor powers, split off leg `i`, and apply
  `split_step`. Amplification absorbs the folding cost (`W s * log 2`).
* `split_step`: boundary slopes follow by the movement bound (`pull_self`);
  otherwise apply the exterior decomposition `cut`. Since folding has
  small cost on the chosen scale, one summand retains high price at the
  target placement, so furnishes the new landscape.
* `HasCut.expensive`, `HasCut.pull`: the cut bounds precisely supply both
  branches of the pull inequality on that summand. If it uses the shift
  with the given sign, we get the option of pulling the moving leg to the
  endpoint `b`; with the opposite sign we can pull to `a`. Either outcome
  suffices for coupling.
* Thus joint convexity of price follows from `Splits.joint`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open OAI.NumberTheory.Transcendence.Tensor Real
open Layout (atom)
open scoped Classical
variable {«S» K A «B» «R» Y} [Field K] {«W» : Finset «S» → ℝ} {v : AbsoluteValue K ℝ}
  (p : Price «W» v)
variable [Fintype A] [Fintype «B»] [Finite «R»] [Finite Y]
  {«T» : A × Y → K} {U}

variable {«X»} [Finite «X»]
section
variable (L : Layout ..) (a b) («V» : «X» × «R» × «R» → K)
lemma val_flipWire :
    p.val F L.prod W Layout.wire a b «R» F flipWire «V» =
      p.val F L.prod W Layout.wire b a «R» «V» :=
  p.val_equiv G Equiv.prodCongr F Equiv.refl _ Res Equiv.prodComm
    (fun _ _ _ h => receipt h.1 h.2.2 h.2.1) k rfl

lemma real_flipWire :
    p.real F L.prod W Layout.wire a b «R» F flipWire «V» =
      p.real F L.prod W Layout.wire b a «R» «V» := by simp  [FlexPrice.real, val_flipWire]
end

variable [DecidableEq «S»]
include p in
lemma self a : «W» {a,a} = 0 := by simpa using p.width_singleton a
lemma move_wire (L : Layout ..) («V» : «X» × «R» × «R» → K) a b x z :
    p.real F L.prod W Layout.wire a b «R» «V» ≤
      p.real F L.prod W Layout.wire x z «R» «V» + («W» {a,x} + «W» {z,b}) * log F Nat.card «R» := by
  have h x z b «V» :
      p.real F L.prod W Layout.wire x b «R» «V» - p.real F L.prod W Layout.wire x z «R» «V»
      ≤ «W» {b,z} * log F Nat.card «R»
  have ha c : L.prod W Layout.wire x c «R» =
      V V L.prod G atom x «R» prod G atom c «R» comap (Equiv.prodAssoc ..).symm
  ext; exact and_assoc.symm
  simpa [ha, p.real_on_comap] using le_abs_self _ |>.trans <| p.move_leg ..
  have h' := h b x a <| flipWire «V»
  rw [real_flipWire, real_flipWire] at h'
  rw [Finset.pair_comm z b]
  linarith  [h', h x z b «V»]

variable {a b c}
lemma HasCut.pull L (hT : «T» ≠ 0) (hU : U ≠ 0)
    (hc : HasCut v «T» U («W» {a,b}) c) {x t } (ht : t ≤ 1)
    (hx : Between (μ a b «W» {a,b}) a b x t) :
    let bill:= p.real (atom x A |>.prod L |>.prod <| Layout.wire a b «R») U - «W» {a,b}
        * log F Nat.card «R»
    bill ≤ p.real (atom x A |>.prod L) «T» ∧
      bill ≤ p.real (atom b A |>.prod L) «T» + C 1 t * c := by
  obtain ⟨«B»,_,_,f,g,hf,hg,hB,h⟩ := hc
  have key z :
      p.real (atom x A |>.prod L |>.prod <| Layout.wire a b «R») U ≤
        p.real (atom z A |>.prod L) «T» + «W» {x,z} * log F Nat.card «B»
          + («W» {a,x} + «W» {z,b}) * log F Nat.card «R»
  refine move_wire .. |>.trans <| add_le_add J le_rfl
  rw [← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hU,
    ← p.val_eq_real _ hT, ← p.val_wire,
    ← p.val_tmul]
  refine p.val_le_of_pull_contract (atom .. |>.prod _)
    (ν q ((q.2.1,q.1.1.2),q.2.2))
    (ν q f q.1.1.1 q.1.2.1 q.2.2.1 * g q.2.1 q.1.2.2 q.2.2.2)
    (fun _ _ _ h => ⟨mk h.2.1 h.1.1.2,h.2.2⟩)
    (Layout.Pure.mul (Layout.At.pure (s := x) J) <| Layout.At.pure (s := z) J) J J
  intro q q' e; dsimp
  rw [e.1.1.1 rfl, e.1.2.1 rfl, e.2.2.1 rfl]
  intro q q' e; dsimp
  rw [e.2.1 rfl, e.1.2.2 rfl, e.2.2.2 rfl]
  intro
  simpa  using X mul_le_of_le_one_left F v.nonneg _ Res hf trans <| hg ..
  simp [h, Fintype.sum_prod_type, wire, Finset.mul_sum]
  dsimp [Between] at hx
  constructor
  have := key x
  rw [self p, hx.1, hx.2] at this
  linarith
  have := key b
  rw [hx.1, hx.2, self p] at this
  linarith  [this, mul_le_mul_of_nonneg_left hB <| sub_nonneg.mpr ht]

variable {«M»}
open Function
noncomputable def placed (L : Layout _ «X») (z : «M» → «S») := L.map <| Sum.elim id z

/-- A landscape realizable up to shift and scale; these are closed under splitting. -/
def Billable (f : («M» → «S») → ℝ)  :=
  ∃ («X» : Type) (_ : Finite «X») (L : Layout ..) («T» : «X» → K) («k» r : ℝ),
    OVal «k» ∧ Q z p.val G placed L z «T» = ↑ B M «k» F f z r

variable {f} {i : «M»} {L : Layout («S» ⊕ «M») Y}
  {«k» r ε z₀}

omit [DecidableEq «S»] [Finite Y] in
lemma placed_update (hi : Sum.inr i ∉ L.supp) z b :
    placed L W update z i b = placed L z := by
  apply L.map_congr
  rintro (x|j) hj
  rfl
  exact update_of_ne (fun (h : j = i) => hi <| h ▸ hj) ..

/-- If a branch of a cut is expensive at the target, realize the pull branch
as a billable landscape. -/
lemma HasCut.expensive: OVal «k» → «T» ≠ 0 → Sum.inr i ∉ L.supp →
    (Q z p.real F X atom F z i A prod G placed L z «T» = «k» * f z + r) → (HasCut v «T» U («W»
    {a,b}) <| «k»*c) → (↑(«k» * C F f z₀ ε + r + «W»
    {a,b} * log F Nat.card «R») ≤
      p.val F V X atom F z₀ i A prod G placed L z₀ prod W Layout.wire a b «R» U) →
          E g Billable p g ∧ f z₀ ≤ g z₀ + ε ∧ Pull (μ x y «W» {x,y}) i a b c f g :=
  by
  intro hk hT hi hf hc he
  have hU  := ν h WithBot.bot_lt_coe _ |>.not_ge <| he.trans_eq <| p.val_eq_bot.mpr h
  let L' z := V X atom F z i A prod G placed L z prod <| Layout.wire a b «R»
  let r' := r + «W» {a,b} * log F Nat.card «R»
  let g z := C G p.real F L' z U r' / «k»
  have hg z : p.real .. = «k» * g z + r' :=
    sub_eq_iff_eq_add.mp X mul_div_cancel₀ _ hk.ne' symm
  refine ⟨g, J, J, J⟩
  refine ⟨_, inferInstance,
    atom F .inr i A |>.prod L |>.prod <| Layout.wire F .inl a F .inl b «R»,
    U, «k», r', hk, ν z J⟩
  simp only [placed, Layout.wire, Layout.map_prod, Layout.map_atom]
  change p.val F L' z U = _
  rw [p.val_eq_real _ hU, hg]
  rw [p.val_eq_real _ hU, WithBot.coe_le_coe] at he
  apply mul_le_mul_iff_right₀ hk |>.mp
  grind
  intro z t ht hbt
  have h₁ := hc.pull p G placed L z hT hU ht.2 hbt
  have h₂ := hf <| update z i b
  rw [placed_update hi, update_self] at h₂
  rw [hf, h₂] at h₁
  constructor <;> apply mul_le_mul_iff_right₀ hk |>.mp <;> linarith  [h₁.1,h₁.2,hg z]

lemma pull_self : OVal «k» → Sum.inr i ∉ L.supp → (Q z p.real F X atom F z i A prod G placed L z «T»
    = «k» * f z + r) → «W» {a,b} * log F Nat.card A ≤ «k»*c → Pull (μ x y «W» {x,y}) i a b c f f :=
  by
  intro hk hi hf hc z t ht hx
  dsimp [Between] at hx
  use le_rfl, mul_le_mul_iff_right₀ hk |>.mp J
  have h₁ := (abs_sub_le_iff.mp <| p.move_leg_left G placed L z «T» F z i b).1
  have h₂ := hf <| update z i b
  rw [placed_update hi, update_self] at h₂
  rw [hf, h₂, hx.2] at h₁
  linarith  [h₁, mul_le_mul_of_nonneg_left hc <| sub_nonneg.mpr ht.2]

lemma split_step [Nonempty A] (hb : Billable p f) (hε : OVal ε)
    (hk : OVal «k») (hi : Sum.inr i ∉ L.supp)
    (hf : Q z p.val F X atom F z i A prod G placed L z «T» = ↑ B M «k» F f z r)
    (s : Finset «S») (ha : a ∈ s) (hb' : b ∈ s) (hs : V X atom F z₀ i A prod G placed L z₀ supp ⊆ s)
    (hl : «W» s * log 2 ≤ «k» * ε) c :
    E g Billable p g ∧ f z₀ ≤ g z₀ + ε ∧
      (Pull (μ x y «W» {x,y}) i a b c f g ∨ Pull (μ x y «W» {x,y}) i b a (-c) f g) := by
  have hT  := ν h WithBot.coe_ne_bot <| hf z₀ |>.symm.trans <| p.val_eq_bot.mpr h
  have hr z : p.real _ «T» = «k» * f z + r
  rw [← WithBot.coe_eq_coe, ← p.val_eq_real _ hT, hf]
  rcases le_or_gt _ <| «k»*c with hc | hc
  use f, hb, le_add_of_nonneg_right hε.le, Or.inl <| pull_self p hk hi hr hc
  rcases le_or_gt _ <| «k»* -c with hc' | hc'
  use f, hb, le_add_of_nonneg_right hε.le, Or.inr <| pull_self p hk hi hr hc'
  rw [Finset.pair_comm, mul_neg, neg_lt] at hc'
  obtain ⟨«R»,_,_,U,«V»,he,hU,hV⟩ := cut v «T» <| abs_lt.mpr mk hc' hc
  have h₁ := p.val_add_le ⟨a,ha⟩ (Layout.supp_prod .. |>.trans <| Set.union_subset hs <|
    Layout.supp_prod .. |>.trans <| Set.union_subset
      (Layout.supp_atom .. |>.trans <| Set.singleton_subset_iff.mpr ha)
      <| Layout.supp_atom .. |>.trans <| Set.singleton_subset_iff.mpr hb')
      U <| flipWire «V»
  rw [he, p.val_tmul, hf, p.val_wire, val_flipWire] at h₁
  have h₂ := WithBot.coe_le_coe.mpr <| show
      «k» * C F f z₀ ε + r + «W» _ * log _ + «W» s * log 2 ≤
      «k» * f z₀ + r + «W» {a,b} * log F Nat.card «R» from by linarith
  rw [WithBot.coe_add] at h₂
  rcases le_max_iff.mp <| WithBot.le_of_add_le_add_right WithBot.coe_ne_bot <| h₂.trans h₁
    with h₃ | h₃
  obtain ⟨g,hg,he,hp⟩ := hU.expensive p hk hT hi hr h₃
  exact ⟨_,hg,he,Or.inl hp⟩
  rw [Finset.pair_comm ..] at h₃ hV
  rw [← mul_neg] at hV
  obtain ⟨g,hg,he,hp⟩ := hV.expensive p hk hT hi hr h₃
  exact ⟨_,hg,he,Or.inr hp⟩

theorem splits : Splits (μ a b «W» {a,b}) <| Billable («M» := «M») p := by
  intro f hb i a b z₀ c ε hε
  obtain ⟨«X»,_,L,«T»,«k»,r,hk,hf⟩ := id hb
  have : Nonempty «X»
  exact ⟨(Function.ne_iff.mp ν h WithBot.coe_ne_bot <| hf z₀ |>.symm.trans <| p.val_eq_bot.mpr
    h).choose⟩
  let s := insert a <| insert b (placed L z₀).finite_supp.toFinset
  have ha : a ∈ s
  simp [s]
  have hs := p.width_nonneg s mk a ha
  obtain ⟨n,hn⟩ := exists_nat_gt <| «W» s * log 2 / M «k» ε
  obtain ⟨A,Y,_,_,_,L',e,_,hi,hL⟩ := L.pow n |>.exists_split <| .inr i
  have he z : X placed L z pow n = V X atom F z i A prod G placed L' z comap e
  calc
    _ = placed F L.pow n z := Layout.map_pi .. |>.symm
    _ = _ := by rw [hL]; simp [placed]
  cases nonempty_fintype A
  apply split_step p («T» := tpow «T» n ∘ e.symm) (r := n*r) hb hε G mul_pos G lt_of_le_of_lt (by
    positivity) hn hk hi
    _ s ha (by simp [s]) _ <| by
    simpa  [mul_assoc] using (div_lt_iff₀ <| by positivity).mp hn |>.le
  intro
  rw [← p.val_comap _ _ e, ← he, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id, p.val_tpow, hf, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_add,  mul_assoc]
  rw [← Layout.supp_comap .., ← he]
  intro x hx
  simp [s, placed .. |>.supp_pow n hx]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Joint
variable {«S» «M» K «X»} [DecidableEq «S»] [Field K] [Finite «X»] {«W»}
  {v : AbsoluteValue K ℝ} (p : Price «W» v)

/-- Joint convexity along simultaneous motions with the same fraction of each distance. -/
theorem real_between (L : Layout ..) («T» : «X» → K) (a b z : «M» → «S»)
    {t}: t ∈ Set.Icc 0 1 → (Local i L.supp «W» {a i,z i} = t * «W» {a i,b i} ∧ «W» {z i,b i} = C 1 t
        * «W» {a i,b i}) → p.real F L.map z «T» ≤ C 1 t * p.real F L.map a «T» + t
            * p.real F L.map b «T» :=
  by
  intro ht h
  classical
  by_cases hT : «T» = 0
  simp [hT]
  let modify (x : «M» → «S») i := if i ∈ L.supp then x i else z i
  have he x : L.map F modify x = L.map x := L.map_congr μ i hi ite_eq_left hi
  rw [← he a, ← he b]
  refine splits p |>.joint F self p (μ _ _ congrArg «W» <| Finset.pair_comm ..)
    L.finite_supp.toFinset ht J J <| by
    use «X», inferInstance, L.map Sum.inr, «T», 1, 0, one_pos
    intro
    simpa [placed, ← Layout.map_comp] using p.val_eq_real _ hT
  intro i
  by_cases hi : i ∈ L.supp
  simpa [Between, modify, hi] using h i hi
  simp [Between, modify, hi, p.width_singleton]
  intro i hi
  simp at hi
  simp [modify, hi]
