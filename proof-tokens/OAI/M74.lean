import OAI.NumberTheory.Beal.Cone.PriceModel
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Exterior.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Cut.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# The two-crossing decomposition, with bounds on both slopes

The tensor identity in the paper at `r:jointplacement`, packaged in the form needed
for both separate convexity and coupling. The two terms of the decomposition
have a cut bound (`HasCut`), one with slope `c`, the other (flipped) with slope
`-c`. See also `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing` for similar
arguments with charged cuts.
-/
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Coupling.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Coupling motions

An abstract bootstrapping lemma used to prove simultaneous convexity of price.
For a family of cost landscapes (functions of the placements of the moving legs),
we postulate the *splitting property* (`Splits`). In one leg, with endpoints
`a` and `b`, we can pass to a new landscape `g`; it is bounded above in two ways:
by the old landscape, and by “pulling” the leg to an endpoint and paying a
fraction of a shift `c` (if endpoint `b`) or `-c` (if endpoint `a`). Either
endpoint alone suffices; the shift can be prescribed, the endpoint need not be.
Importantly, `g` is as favorable as the old landscape (up to arbitrarily small
loss) at a prescribed target point.

Coupling follows the paper at `r:jointplacement` in its general-`t` form (not only
midpoints); cf. also the two-leg proof in `Crossing`. Balance the two branches
at the target to get separate convexity. To add a moving leg to the induction,
first combine separately to get a four-corner bound. Iterate: splitting (at the
same target) halves each off-diagonal coefficient of any such universal bound,
redistributing to the diagonal. Thus the bound with synchronized endpoints follows.
-/
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Split.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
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
noncomputable section
-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Exterior powers

Restrict the fermion identity to the subspace of a prescribed degree.
Each creation raises the degree by one. Thus only one level can occur
in the middle of either matrix product.
-/
section
open Finset
section
abbrev _root_.Nat.Level «Q» b := {«S» : Nat.FockState «Q» // S.val.card = b}

theorem _root_.Function.Price.Joint.card_level «Q» b : Fintype.card G Nat.Level «Q» b = Q.choose b
    := by
  rw [Fintype.card_congr (X Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ «Q».range.powerset) (·.card =
    b) trans F Equiv.subtypeEquivRight ν x by simp : Nat.Level .. ≃ ↥F «Q».range.powersetCard b),
        Fintype.card_coe, card_powersetCard, card_range]
variable («K») [CommRing «K»] {«Q» b}

def _root_.Fin.create : «Q».Fin → Matrix F «Q».Level u b G Nat.Level «Q» b «K» :=
  names i U «S» i.creation «K» U.val S.val

def _root_.Fin.jointContract : «Q».Fin → Matrix F «Q».Level b G Nat.Level «Q» u b «K» :=
  names j «R» «S» j.annihilation «K» R.val S.val

lemma _root_.LE.le.nonempty_Level : b ≤ «Q» → Nonempty G Nat.Level «Q» b := by
  intro h
  apply Fintype.card_pos_iff.mp
  rw [Function.Price.Joint.card_level]; exact Nat.choose_pos h

end

section
variable {A Y «R» «K» : Type} [Field «K»] [Fintype A]

/-- Relative to input tensor `T`, the output `U` has the following diagram.
Its legs `i` and `s` attach to one vertex, and leg `t` to another. Also at
this second vertex: the `j` leg of tensor `T`. The wire connecting the two
vertices has alphabet `B`; the vertices apply integral maps.

Additionally we have the size bound `d * log (#B / #R) ≤ c` (the shift). -/
def _root_.AbsoluteValue.HasCut (v : AbsoluteValue «K» ℝ) («T» : A × Y → «K»)
    (U : _ × «R» × «R» → «K»)
    (d c : ℝ)  :=
  ∃ («B» : Type) (_ : Fintype «B») (_ : Nonempty «B») (f g : A → «R» → «B» → «K»),
    (∀ i s «k», v W f i s «k» ≤ 1) ∧ (∀ j t «k», v W g j t «k» ≤ 1) ∧
    d * C w Real.log Nat.card «B» w Real.log Nat.card «R» ≤ c ∧
    ∀ i y s t, U (fee i y,s,t) = S j «T» fee j y * S «k» f i s «k» * g j t «k»

/-- Swap the legs of the additional wire. -/
def _root_.Function.flipWire {«X» : Type} (U : «X» × «R» × «R» → «K») : «X» × «R» × «R» → «K» :=
    ν z U
    fee z.1 z.2.swap
variable (v : AbsoluteValue «K» ℝ)

end
open Classical
section
variable {«S» «M» : Type} {d : «S» → «S» → ℝ} {a b x t}

/-- Between-ness at fraction `t`. -/
def _root_.Real.jointBetween (d : «S» → FnR «S») a b x t := d a x = t * d a b ∧ d x b = C 1 t * d a
    b

/-- Upper bounds on the branch pulling leg `i` to `b` with shift `c`. -/
def _root_.Real.Pull d i a b c (f g : FnR («M» → «S»)) :=
  Q z Q t t ∈ Set.Icc 0 1 → t.jointBetween d a b F z i →
    g z ≤ f z ∧ g z ≤ f W Function.update z i b + C 1 t * c

/-- Can split any leg, prescribing the shift and (up to ε) preserving the
price at the target placement. -/
def _root_.Function.Splits d («F» : FnP (FnR («M» → «S»))) :=
  ∀ ⦃f⦄, «F» f → ∀ i a b z c ⦃ε ⦄, OVal ε →
    E g «F» g ∧ f z ≤ g z + ε ∧ (c.Pull d i a b f g ∨ Real.Pull d i b a J M c f g)

variable {«F» f g i} {z : «M» → «S»}
  (splitter : d.Splits «F») (dself : Q x d x x = 0) (dsymm : Q x Q y d x y = d y x)

section
variable {c } (h : Real.Pull d i a b c f g)
include h

include dself in
def _root_.Real.Pull.stop (hz : z i = b) :=
  (h z 1 F Set.right_mem_Icc.mpr zero_le_one <| by simp [Real.jointBetween, hz, dself]).1
end
include splitter dself dsymm

/-- Joint convexity along simultaneous motion of any finite set of legs. -/
theorem _root_.Function.Splits.joint (s : Finset «M») (ht : t ∈ Set.Icc 0 1) {«p» q z } : (Q i
    t.jointBetween d F «p» i
    F q i F z i) → (∀ i ∉ s, «p» i = z i ∧ q i = z i) → «F» f → f z ≤ C 1 t * f «p» + t * f q :=
  by
  intro hz hstatic hf
  induction s using Finset.induction_on generalizing «p» q z f
  simp [← funext_iff,forall_and] at hstatic
  grind
  rename_i i _ _ ih
  let := 1 - t
  let «u» := (this * t * J C 1 2 ^ ·)
  let localVal := Function.update q i <| «p» i
  let localVal' := Function.update «p» i <| q i
  let avg := μ r (f : FnR _)
    C this r * f «p» + C t r * f q + r * (f localVal + f localVal')
  suffices h : Q n f z ≤ avg .. by
    simpa [avg] using ge_of_tendsto F (by fun_prop : Continuous ν r avg (this * t *
        r) f).continuousAt.tendsto.comp (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : T J C 1 2 ℝ < 1)) <| Filter.Eventually.of_forall h
  have ht' := sub_nonneg.mpr ht.2
  have ht₀ := ht.1
  intro n
  induction n generalizing f <;> apply le_of_forall_pos_le_add <;> intro ε hε
  ·
    have rest a : f W Function.update z i a ≤ this * f W Function.update «p» i a + t * f W
        Function.update q i a
    apply P ih hf <;> grind [Real.jointBetween]
    have rp := rest F «p» i
    have := rest F q i
    simp at rp this
    have := add_le_add F rp.mul_le_mul_of_nonneg_left ht' F this.mul_le_mul_of_nonneg_left ht₀
    obtain ⟨g, _, h, hp|hp⟩ := splitter hf i F «p» i F q i z (f W Function.update z i F «p» i - f W
        Function.update z i
        F q i) hε
    linarith [hp z t ht F hz i]
    linarith [(hp z _ ⟨ht', ht.1.sub_le_self _⟩ <| by simp_all [Real.jointBetween])]
  · rename_i n hn
    have : «u» n ≤ this * t := mul_le_of_le_one_right (by positivity) <| pow_le_one₀ (by
        norm_num) <| by norm_num
    obtain ⟨g,hg,h,hp⟩ := splitter hf i F «p» i F q i z
      J C (f «p» - f localVal' + f localVal - f q) 2 hε
    suffices hh : g «p» ≤ f «p» ∧ g q ≤ f q ∧ g localVal + g localVal' ≤
        (f «p» + f q + f localVal + f localVal') / 2 by
      let receipt hp hq hc := hh
      simp only [avg,«u»,pow_succ]
      linarith  [ hn hg, hp.mul_le_mul_of_nonneg_left F sub_nonneg.mpr w this.trans
          ht'.mul_le_of_le_one_right ht.2, hq.mul_le_mul_of_nonneg_left (by
          linarith  [ sq_nonneg t] : Z t - «u» n),
        hc.mul_le_mul_of_nonneg_left (by positivity : Z «u» n)]
    have start {a b c} (h : Real.Pull d i a b c f g) z (hz : z i =
        a) := h z 0 (by simp) <| by simp [Real.jointBetween,hz,dself]
    rcases hp with hp|hp <;> have := start hp <;> have h₁ z := hp.stop (z :=
        z) dself <;> grind [Function.update_idem,Function.update_eq_self,Function.update_self]
end

variable {«S» «K» A «B» «R» Y} [Field «K»] {«W» : Finset «S» → ℝ} {v : AbsoluteValue «K» ℝ}
  («p» : «W».Price v)
  [Fintype A]  [Finite «R»] [Finite Y]
  {«T» : A × Y → «K»} {U «X»} [Finite «X»]
section
variable (L : Layout ..) (a b) («V» : «X» × «R» × «R» → «K»)

lemma _root_.Function.Price.Joint.val_flipWire :
    p.val F L.prod W Layout.wire a b «R» «V».flipWire =
      p.val F L.prod W Layout.wire b a «R» «V» :=
  p.val_equiv G Equiv.prodCongr eK Equiv.refl Res Equiv.prodComm (k by simp_all) k rfl

end
variable [DecidableEq «S»]

lemma _root_.Function.Price.move_wire (L : Layout ..) («V» : «X»
    × «R» × «R» → «K») a b x z :
    p.real F L.prod W Layout.wire a b «R» «V» ≤
      p.real F L.prod W Layout.wire x z «R» «V» + («W» {a, x} + «W» {z, b}) * Real.log F Nat.card
          «R» := by
  have h x z b «V» :
      p.real F L.prod W Layout.wire x b «R» «V» - p.real F L.prod W Layout.wire x z «R» «V»
      ≤ «W» .. * Real.log ..
  have hc c : L.prod W Layout.wire x c «R» = V X Layout.atom c «R» prod F L.prod G Layout.atom x
      «R» comap F (Equiv.prodAssoc ..).symm.trans Res Equiv.prodComm
  ext
  exact and_assoc.symm.trans and_comm
  simpa [hc, p.real_on_comap] using V le_abs_self _ trans Res p.move_leg_left
  have := h b x a «V».flipWire
  have h := h x z b «V»
  simp only [AbsoluteValue.FlexPrice.real,Function.Price.Joint.val_flipWire] at this h ⊢
  rw [Finset.pair_comm z b]
  linarith
variable {a b c}

lemma _root_.AbsoluteValue.HasCut.pull L (hT : «T» ≠ 0) (hU : U ≠ 0)
    (hc : AbsoluteValue.HasCut v «T» U («W» {a, b}) c) {x t } : t ≤ 1 → t.jointBetween (μ a b «W»
        {a, b}) a b x →
        let bill:= p.real F V X Layout.atom x A prod L prod W Layout.wire a b «R» U - «W» {a,b}
        * Real.log F Nat.card «R»
    bill ≤ p.real F X Layout.atom x A prod L «T» ∧
      bill ≤ p.real F X Layout.atom b A prod L «T» + C 1 t * c := by
  intro ht hx
  let receipt «B» _ receipt _ f receipt g hf receipt hg hB h := hc
  have key z :
      p.real F V (Layout.atom ..).prod L prod Res Layout.wire U ≤
        p.real (Layout.atom .. |>.prod L) «T» + «W» .. * Real.log F Nat.card «B»
          + («W» {a,x} + «W» {z,b}) * Real.log ..
  refine Function.Price.move_wire .. R add_le_add J le_rfl
  rw [← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hU,
    ← p.val_eq_real _ hT, ← p.val_wire,
    ← p.val_tmul]
  refine p.val_le_of_pull_contract F (Layout.atom ..).prod _ (ν q fee fee q.2.1 q.1.1.2 q.2.2) (ν q
      f q.1.1.1 q.1.2.1 q.2.2.1 * g q.2.1 q.1.2.2 q.2.2.2) (k cap ν h ⟨mk h.2.1 h.1.1.2, h.2.2⟩) G
      Layout.Pure.mul (Layout.At.pure (s := x) J) (Layout.At.pure (s := z) J) J J
  intro q q' e
  dsimp
  rw [e.1.1.1 rfl, e.1.2.1 rfl, e.2.2.1 rfl]
  intro q q' e
  dsimp
  rw [e.2.1 rfl, e.1.2.2 rfl, e.2.2.2 rfl]
  intro
  simpa using X mul_le_of_le_one_left eK v.nonneg Res hf trans Res hg
  simp [h, Fintype.sum_prod_type, wire, Finset.mul_sum]
  dsimp [Real.jointBetween] at hx
  have h := key x
  have := key b
  rw [Finset.pair_eq_singleton,p.width_singleton, hx.1, hx.2] at h this
  constructor <;> linarith [hB.mul_le_mul_of_nonneg_left F sub_nonneg.mpr ht]
variable {«M»}
noncomputable def _root_.Layout.jointPlaced (L : Layout _ «X») (z : «M» → «S») := L.map <| Sum.elim
    id z

/-- A landscape realizable up to shift and scale; these are closed under splitting. -/
def _root_.Function.Price.Billable (f : FnR («M» → «S»))  :=
  ∃ («X» : Type) (_ : Finite «X») (L : Layout ..) («T» : «X» → «K») («k» r : ℝ),
    OVal «k» ∧ Q z p.val F L.jointPlaced z «T» = ↑ B M «k» F f z r

variable {f} {i : «M»} {L : Layout («S» ⊕ «M») Y}
  {«k» r ε z₀}

theorem _root_.Function.Price.splits : Function.Splits (μ a b «W» {a,b})
    <| p.Billable («M» := «M») := by
  intro f hb i a b z₀ c ε hε
  let receipt «X» _ receipt L «T» mk «k» receipt r hk hf := hb
  have : Nonempty «X»
  exact ⟨(Function.ne_iff.mp ν h WithBot.coe_ne_bot <| hf z₀ |>.symm.trans <| p.val_eq_bot.mpr
    h).choose⟩
  let s := Insert.insert a G Insert.insert b V L.jointPlaced z₀ finite_supp.toFinset
  have ha : a ∈ s
  grind
  have := p.width_nonneg s mk a ha
  let mk n hn := exists_nat_gt <| «W» s * Real.log 2 / M «k» ε
  let receipt A Y receipt _ _ receipt _ L' mk e receipt _ hi hL := L.pow n |>.exists_split <| .inr i
  let BB z := X Layout.atom F z i A prod <| L'.jointPlaced z
  have he z : V L.jointPlaced z pow n = V BB z comap e
  simp [BB, Layout.jointPlaced, ← Layout.map_pi, hL]
  cases nonempty_fintype A
  have hb' : b ∈ s
  grind
  have hk := mul_pos F hn.lt_of_le_of_lt (by positivity) hk
  rw [div_lt_iff₀ <| by positivity, ← mul_assoc] at hn
  let «T» := n.tpow «T» ∘ e.symm
  let «k» := n*«k»
  let r := n*r
  have hf z : p.val F BB z «T» = ↑ B M «k» F f z r
  rw [← P p.val_comap e, ← he, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id, p.val_tpow, hf, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_add,  mul_assoc]
  have hs : V BB z₀ supp ⊆ s
  rw [← Layout.supp_comap .., ← he]
  intro x hx
  simp [s, Layout.jointPlaced .. |>.supp_pow n hx]
  unfold BB at hf hs
  have hT  := ν h WithBot.coe_ne_bot <| hf z₀ |>.symm.trans <| p.val_eq_bot.mpr h
  have hr z : p.real _ «T» = «k» * f z + r
  rw [← WithBot.coe_eq_coe, ← p.val_eq_real _ hT, hf]
  have heq z b : L'.jointPlaced W Function.update z i b = L'.jointPlaced z
  apply L'.map_congr
  rintro (x|j) hj
  rfl
  grind
  have hu z b := hr W Function.update z i b
  simp only [heq, Function.update_self] at hu
  have aux {a b c} (hc : «W» {a, b} * Real.log F Nat.card A ≤ «k» * c) : c.Pull (μ x y «W» {x, y})
      i a b f f
      := by
    intro z t ht hx
    dsimp [Real.jointBetween] at hx
    use le_rfl, hk.mul_le_mul_iff_right₀.mp J
    have h₁ := abs_sub_le_iff.mp <| p.move_leg_left F L'.jointPlaced z «T» F z i b
    have := hu z b
    rw [hr,  hx.2] at h₁
    linarith  [ hc.mul_le_mul_of_nonneg_left F sub_nonneg.mpr ht.2]
  rcases le_or_gt _ <| «k»*c with hc | hc
  use f, hb, hε.le.le_add_of_nonneg_right, Or.inl <| aux hc
  rcases le_or_gt _ <| «k»* -c with hc' | hc'
  use f, hb, hε.le.le_add_of_nonneg_right, Or.inr <| aux hc'
  rw [Finset.pair_comm, mul_neg, neg_lt] at hc'
  rw [Nat.card_eq_fintype_card] at hc hc'
  let «Q» := Fintype.card A
  let e := Fintype.equivFin A
  have hq : OVal «Q» := Fintype.card_pos
  let receipt j hj hm := Finset.exists_max_image F Finset.range u «Q»
    (ν j «W» {a,b} * Real.log F Q.choose j - («k»*c) * j) <| by simp
  simp at hj
  have : j ≠ «Q»
  rintro rfl
  have := hm C «Q» 1 <| by simp
  simp [Nat.choose_symm hq, Nat.cast_sub hq] at this
  grind
  cases j
  · exfalso
    apply hc.not_ge
    simpa using hm 1 <| by simp_all
  rename_i d
  have «u» := hm B d 2 <| by grind
  have hlower := hm d <| by grind
  push_cast at «u» hlower
  have hb : d + 2 ≤ «Q»
  omega
  let U  := fun (fee i y,s,t) =>
    S j «T» fee j y * (Fin.jointContract (b:= u d) «K» F e j * Fin.create (b:= u d) «K» F e i) t s
  let «V» := fun (fee i y,s,t) =>
    S j «T» fee j y * (Fin.create (b:=d) «K» F e i * Fin.jointContract (b:=d) «K» F e j) s t
  let «R» := «Q».Level u d
  have : Nonempty «R» := LE.le.nonempty_Level <| by omega
  have he : U + «V».flipWire = «T».tensorTmul G wire «R» «K» := by
    funext receipt G .«mk» i y s t
    simp [Function.flipWire, U, «V», ← Finset.sum_add_distrib, ← mul_add]
    have aux i j :
        j.jointContract «K» * i.create «K» + i.create «K» * Fin.jointContract «K» j =
          (if i = j then 1 else 0 : Matrix «R» «R» «K») := by
      have auxLemma  {x y } (h : i.creation «K» x y ≠ 0) :
        x.val.card = u y.val.card
      rw [SpectralBooks.Fermion.creation_apply] at h
      split_ifs at h with hi <;> try contradiction
      subst y
      exact card_erase_add_one hi |>.symm
      ext «R» «S»
      have := congrArg (· R.val S.val) G j.annihilation_mul_creation «K» i
      erw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at this ⊢
      refine Eq.trans W congrArg₂ _ J (J) F this.trans J
      exact Subtype.val_injective.sum_of_injective Subtype.val _ _ (μ x hx mul_eq_zero_of_right _ F
          Classical.byContradiction ν he hx ⟨mk x auxLemma he R congrArg _ S.property,rfl⟩) k rfl
      exact Subtype.val_injective.sum_of_injective Subtype.val _ _ (μ x hx mul_eq_zero_of_left
          (Classical.byContradiction ν he hx ⟨mk x Nat.succ.inj
            <| auxLemma he |>.symm.trans R.property,rfl⟩) _) k rfl
      by_cases he : i = j <;> simp [he, Ne.symm, Matrix.one_apply, Subtype.val_inj]
    rw [Finset.sum_eq_single i]
    erw [← Matrix.add_apply, aux]
    simp [Matrix.one_apply, wire, eq_comm]
    intro j _ hj
    erw [← Matrix.add_apply, aux]
    simp [hj.symm]
    simp
  have hv {d} i «u» (s : «Q».Level d) : v (Fin.create «K» F e i «u» s) ≤ 1
  simp [Fin.create, SpectralBooks.Fermion.creation_apply]
  split_ifs <;> simp [Finset.wedgeSign]
  have hU : AbsoluteValue.HasCut v «T» U («W» {a,b}) («k»*c) := by
    use «Q».Level <| d+2, inferInstance, hb.nonempty_Level, Fin.jointContract «K» ∘
        e, Fin.jointContract «K» ∘ e, (by tauto), (by tauto)
    constructor
    simp [Function.Price.Joint.card_level]
    grind
    intro i y s t
    refine rfl.sum_congr Local j congrArg _ J
    erw [Matrix.mul_apply]
    exact rfl.sum_congr Local «k» mul_comm ..
  have hV : AbsoluteValue.HasCut v «T» «V» («W» {a,b}) J M («k»*c) := by
    use «Q».Level d,inferInstance, LE.le.nonempty_Level <|
        by omega, Fin.create «K» ∘ e, Fin.create «K»
        ∘ e,hv,hv
    constructor
    simp [Function.Price.Joint.card_level]
    grind
    intros
    rfl
  have h₁ := p.val_add_le (by tauto) (Layout.supp_prod .. R hs.union_subset <| Layout.supp_prod .. R
      Set.union_subset (Layout.supp_atom .. R Set.singleton_subset_iff.mpr ha) <| Layout.supp_atom
      .. R Set.singleton_subset_iff.mpr hb') U «V».flipWire
  rw [he, p.val_tmul, hf, p.val_wire, Function.Price.Joint.val_flipWire] at h₁
  let D a b z := V BB z prod W Layout.wire a b «R»
  let l a b := «k» * C F f z₀ ε + r + «W» {a,b} * Real.log F Nat.card «R»
  have hmax := WithBot.le_of_add_le_add_right WithBot.coe_ne_bot <| LE.le.trans (a := (l a b :
      WithBot ℝ) + ↑(«W» s * Real.log 2)) (by
    simp only [← WithBot.coe_add, WithBot.coe_le_coe, l]
    linarith) h₁
  have aux {a b c U} (hc : AbsoluteValue.HasCut v «T» U («W» {a,b}) <| «k»*c)
      (he : ↑G l a b ≤ p.val W D a b z₀ U) :
      E g p.Billable g ∧ f z₀ ≤ g z₀ + ε ∧ c.Pull (μ x y «W» {x,y}) i a b f g := by
    have hU := ν h V WithBot.bot_lt_coe _ not_ge w he.trans_eq p.val_eq_bot.mpr h
    let := r + «W» {a,b} * Real.log F Nat.card «R»
    let g z := C G p.real W D a b z U this / «k»
    have hg z : p.real .. = «k» * g z + this :=
      sub_eq_iff_eq_add.mp V hk.ne'.mul_div_cancel₀ _ symm
    refine receipt g (J) mk J J
    refine receipt _ inferInstance receipt (Layout.atom F .inr i A |>.prod L' |>.prod <|
        Layout.wire F .inl a F .inl b «R») U receipt «k» this mk hk ν z J
    simp only [Layout.jointPlaced,  Layout.map_prod, Layout.map_atom]
    exact p.val_eq_real _ hU ▸ congrArg _ F hg z
    simp only [p.val_eq_real _ hU, WithBot.coe_le_coe, l] at he
    apply hk.mul_le_mul_iff_right₀.mp
    linarith [hg z₀]
    intro z t ht hbt
    have h₁ := hc.pull «p» F L'.jointPlaced z hT hU ht.2 hbt
    have := hu z b
    rw [hr] at h₁
    constructor <;> apply hk.mul_le_mul_iff_right₀.mp <;> linarith [hg z,h₁.1,h₁.2]
  have := le_max_iff.mp hmax
  rw [Finset.pair_comm, ← mul_neg] at hV
  grind [Finset.pair_comm]
end

variable {«S» «M» «K» «X»} [DecidableEq «S»] [Field «K»] [Finite «X»] {«W»}
  {v : AbsoluteValue «K» ℝ} («p» : Function.Price «W» v)

/-- Joint convexity along simultaneous motions with the same fraction of each distance. -/
theorem _root_.Function.Price.real_between (L : Layout ..) («T» : «X» → «K») (a b z : «M» → «S»)
    {t}: t ∈ Set.Icc 0 1 → (J Local i L.supp «W» {a i,z i} = t * «W» {a i,b i} ∧ «W» {z i,b i} =
        C 1 t
        * «W» {a i,b i}) → p.real F L.map z «T» ≤ C 1 t * p.real F L.map a «T» + t
            * p.real F L.map b «T» :=
  by
  intro ht h
  classical
  by_cases hT : «T» = 0
  simp_all
  let modify (x : «M» → «S») i := if i ∈ L.supp then x i else z i
  have he x : L.map F modify x = L.map x := L.map_congr μ i hi ite_eq_left hi
  rw [← he a, ← he b]
  refine p.splits.joint (by simp [p.width_singleton]) (cap congrArg «W» Res
      Finset.pair_comm) L.finite_supp.toFinset ht J J <| by
    use «X», inferInstance, L.map Sum.inr, «T», 1, 0, one_pos
    intro
    simpa [Layout.jointPlaced, ← Layout.map_comp] using p.val_eq_real _ hT
  intro i
  by_cases hi : i ∈ L.supp <;> simp_all [modify,Real.jointBetween,p.width_singleton]
  simp [modify]
  grind
