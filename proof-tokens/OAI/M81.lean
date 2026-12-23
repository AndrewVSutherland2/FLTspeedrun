import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick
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
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion Finset
section
abbrev Level «Q» b := {«S» : FockState «Q» // S.val.card = b}

theorem card_level «Q» b : Fintype.card G Level «Q» b = Q.choose b := by
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ V range «Q» powerset)
      (·.card =
    b)K trans Equiv.subtypeEquivRight ν x by simp : Level .. ≃ ↥(range «Q» |>.powersetCard b)),
        Fintype.card_coe, card_powersetCard, card_range]
variable («K») [CommRing «K»] {«Q» b}

def create : Fin «Q» → Matrix G Level «Q» u b G Level «Q» b «K» :=
  names i U «S» creation «K» i U.val S.val

def contract : Fin «Q» → Matrix G Level «Q» b G Level «Q» u b «K» :=
  names j «R» «S» annihilation «K» j R.val S.val

theorem anticommutator i j :
    contract «K» j * create «K» i + create «K» i * contract «K» j =
      (if i = j then 1 else 0 : Matrix Res Level G Level «Q» u b «K») := by
  have auxLemma  {x y } (h : creation «K» i x y ≠ 0) :
    x.val.card = u y.val.card
  rw [creation_apply] at h
  split at h <;> try contradiction
  rename_i hi
  split at h <;> try contradiction
  subst y
  exact card_erase_add_one hi |>.symm
  ext «R» «S»
  have := congrArg (· R.val S.val)
    <| annihilation_mul_creation «K» j i
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at this
  erw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine Eq.trans (b := S z annihilation «K» j R.val z * creation «K» i z S.val +
      S z creation «K» i R.val z * annihilation «K» j z S.val) W congrArg₂ _ J J J
  exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (μ x hx mul_eq_zero_of_right _ <|
        Classical.byContradiction ν he hx ⟨mk x auxLemma he K trans congrArg _ S.property,rfl⟩) k
        rfl
  exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (μ x hx mul_eq_zero_of_left (Classical.byContradiction ν he hx ⟨mk x Nat.succ.inj
        <| auxLemma he |>.symm.trans R.property,rfl⟩) _) k rfl
  by_cases he : i = j
  rw [ite_eq_left he, Matrix.one_apply]
  rw [ite_eq_left he.symm, Matrix.one_apply] at this
  simpa only [Subtype.val_inj] using this
  rw [ite_eq_right he]; rwa [ite_eq_right <| Ne.symm he] at this

lemma nonempty_Level (h : b ≤ «Q») : Nonempty <| Level «Q» b :=
  by
  apply Fintype.card_pos_iff.mp
  rw [card_level]; exact Nat.choose_pos h

open Real in
/-- Maximizing the tilted log dimension gives both adjacent bounds.
The slope hypothesis rules out either endpoint as the maximizer. -/
lemma exists_level («Q» : ℕ) (hq : OVal «Q») {d c } : |c| < d * log «Q» → E b b + 2 ≤ «Q» ∧
      d * C w log Nat.card G Level «Q» B b 2 w log Nat.card G Level «Q» u b ≤ c ∧
      d * C w log Nat.card G Level «Q» b w log Nat.card G Level «Q» u b ≤ -c := by
  intro h
  obtain ⟨«k», hk, hm⟩ := Finset.exists_max_image F Finset.range u «Q»
    (ν «k» d * log F Q.choose «k» - c * «k») <| by simp
  simp at hk
  have : «k» ≠ «Q»
  intro ; subst «k»
  have := hm C «Q» 1 <| by rw [Finset.mem_range]; omega
  rw [Nat.choose_symm <| by omega, Nat.choose_one_right, Nat.choose_self,
    Nat.cast_sub <| by omega, Nat.cast_one, log_one] at this
  linarith  [ abs_lt.mp h |>.1]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    apply (abs_lt.mp h).2.not_ge
    simpa  using hm 1 <| by simp [hq] : «k» ≠ 0)
  have «u» := hm B b 2 <| by simp; omega
  have := hm b <| by simp; omega
  push_cast at «u» this
  simp only [Nat.card_eq_fintype_card, card_level]
  exact ⟨b, by omega, by linarith  , by linarith  ⟩
end
open OAI.NumberTheory.Transcendence.Tensor Real
section
variable {A Y «R» «K» : Type} [Field «K»] [Fintype A]

/-- Relative to input tensor `T`, the output `U` has the following diagram.
Its legs `i` and `s` attach to one vertex, and leg `t` to another. Also at
this second vertex: the `j` leg of tensor `T`. The wire connecting the two
vertices has alphabet `B`; the vertices apply integral maps.

Additionally we have the size bound `d * log (#B / #R) ≤ c` (the shift). -/
def HasCut (v : AbsoluteValue «K» ℝ) («T» : A × Y → «K») (U : _ × «R» × «R» → «K») d c   :=
  ∃ («B» : Type) (_ : Fintype «B») (_ : Nonempty «B») (f g : A → «R» → «B» → «K»),
    (∀ i s «k», v W f i s «k» ≤ 1) ∧ (∀ j t «k», v W g j t «k» ≤ 1) ∧
    d * C w log Nat.card «B» w log Nat.card «R» ≤ c ∧
    ∀ i y s t, U ((i,y),s,t) = S j «T» (j,y) * S «k» f i s «k» * g j t «k»

/-- Swap the legs of the additional wire. -/
def flipWire {«X» : Type} (U : «X» × «R» × «R» → «K») : «X» × «R» × «R» → «K» :=
    ν z U (z.1,z.2.swap)
variable (v : AbsoluteValue «K» ℝ)

lemma v_create {«Q» b } i «u» (s : Level «Q» b) :
    v (create «K» i «u» s) ≤ 1 := by
  simp  [create, creation_apply]
  split_ifs <;> simp [wedgeSign]

/-- The two terms sum to `T` times an extra wire. Each term has
an integral cut diagram; in one, the two legs of the extra wire are
swapped. -/
theorem cut [Nonempty A] «T» {d c}: |c| < d * log F Nat.card A → ∃ («R»: Type) (_: Fintype «R») (_ :
    Nonempty «R»)
      (U «V» : (A × Y) × «R» × «R» → «K»),
      U + flipWire «V» = tmul «T» G wire «R» «K» ∧
      HasCut v «T» U d c ∧ HasCut v «T» «V» d (-c) := by
  intro h
  simp at h
  let «Q» := Fintype.card A
  let e := Fintype.equivFin A
  obtain ⟨b, hb, h₁, h₂⟩ := exists_level «Q» Fintype.card_pos h
  let U  := fun ((i,y),s,t) =>
    S j «T» (j,y) * (contract (b:= u b) «K» F e j * create (b:= u b) «K» F e i) t s
  let  := fun ((i,y),s,t) =>
    S j «T» (j,y) * (create (b:=b) «K» F e i * contract (b:=b) «K» F e j) s t
  refine ⟨_, inferInstance, nonempty_Level <| by omega, U, this, J, J, J⟩
  funext receipt G .«mk» i y s t
  dsimp [flipWire, U, this]
  simp  [← Finset.sum_add_distrib, ← mul_add]
  rw [Finset.sum_eq_single i]
  erw [← Matrix.add_apply, anticommutator]
  simp [Matrix.one_apply, wire, eq_comm]
  intro j _ hj
  erw [← Matrix.add_apply, anticommutator]
  simp [Ne.symm hj]
  simp
  use Level «Q» <| b+2, inferInstance, nonempty_Level hb, names i s «k» create «K» F e i «k» s,
      (contract «K» <| e ·), k k k v_create .., k k k Res v_create, h₁
  intro i y s t
  refine Finset.sum_congr rfl μ j _ congrArg _ J
  simpa [Matrix.mul_apply] using Finset.sum_congr rfl μ «k» _ mul_comm ..
  use Level «Q» b,inferInstance,nonempty_Level <| by omega,(create «K»
      <| e ·),names j t «k» contract «K» F e j «k» t,k k k v_create ..,k k k Res
      v_create,h₂,k k k k
      rfl
end
open Function Filter Topology Classical
section
variable {«S» «M» : Type} {d : «S» → «S» → ℝ} {a b x t}

/-- Between-ness at fraction `t`. -/
def Between (d : «S» → «S» → ℝ) a b x t := d a x = t * d a b ∧ d x b = C 1 t * d a b

/-- Upper bounds on the branch pulling leg `i` to `b` with shift `c`. -/
def Pull d i a b c (f g : («M» → «S») → ℝ) :=
  R z t t ∈ Set.Icc 0 1 → Between d a b F z i t →
    g z ≤ f z ∧ g z ≤ f W update z i b + C 1 t * c

/-- Can split any leg, prescribing the shift and (up to ε) preserving the
price at the target placement. -/
def Splits d («F» : ((«M» → «S») → ℝ) → Prop) :=
  ∀ ⦃f⦄, «F» f → ∀ i a b z c ⦃ε ⦄, OVal ε →
    E g «F» g ∧ f z ≤ g z + ε ∧ (Pull d i a b c f g ∨ Pull d i b a (-c) f g)

variable {«F» f g i} {z : «M» → «S»}
  (splitter : Splits d «F») (dself : Q x d x x = 0) (dsymm : R x y d x y = d y x)

include splitter dsymm in
lemma single : «F» f → t ∈ Set.Icc 0 1 → Between d a b F z i t → f z ≤ C 1 t * f W update z i a
    + t * f W update z i b :=
  by
  intro hf ht hz
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g, _, h, hp|hp⟩ := splitter hf i a b z (f W update z i a - f ..) hε
  linarith  [ hp z t ht hz |>.2]
  linarith  [ (hp z _ ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩ <| by simp_all
      [Between]).2]
section
variable {c } (h : Pull d i a b c f g)
include h

include dself in
lemma Pull.start (hz : z i = a) :
    g z ≤ f z ∧ g z ≤ f W update z i b + c := by
  simpa   using
    h z 0 F Set.left_mem_Icc.mpr zero_le_one <| by simp [Between, hz, dself]

include dself in
def Pull.stop (hz : z i = b) :=
  (h z 1 F Set.right_mem_Icc.mpr zero_le_one <| by simp [Between, hz, dself]).1
end
include splitter dself dsymm

/-- Joint convexity along simultaneous motion of any finite set of legs. -/
theorem Splits.joint (s : Finset «M») (ht : t ∈ Set.Icc 0 1) {«p» q z } :
    (Q i Between d F «p» i F q i
    F z i t) → (∀ i ∉ s, «p» i = z i ∧ q i = z i) → «F» f → f z ≤ C 1 t * f «p» + t * f q :=
  by
  intro hz hstatic hf
  induction s using Finset.induction_on generalizing «p» q z f with
  | empty =>
    have hp  := funext ν i (hstatic i <| by simp).1
    have hq  := funext ν i (hstatic i <| by simp).2
    grind
  | insert i s _ ih =>
    let := 1 - t
    let «u» := (this * t * cap 1 2 ^ ·)
    let localVal := update q i <| «p» i
    let localVal' := update «p» i <| q i
    let avg := μ r (f : _ → ℝ) 
      C this r * f «p» + C t r * f q + r * (f localVal + f localVal')
    suffices h : Q n f z ≤ avg .. by
      simpa [avg] using ge_of_tendsto F (by fun_prop : Continuous ν r avg r
        f).continuousAt.tendsto.comp (by
        simpa  using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num) <| by norm_num).const_mul <| this * t : Tendsto «u» atTop <| 𝓝 0) <|
            Eventually.of_forall h
    have ht' := sub_nonneg.mpr ht.2
    intro n
    induction n generalizing f with
    | zero =>
      have rest a : f W update z i a ≤ this * f W update «p» i a + t * f W update q i a
      apply P ih hf
      intro j
      by_cases h : j = i
      simp [Between, h, dself]
      simpa  [update_of_ne h] using hz j
      grind
      have rp := rest <| «p» i
      have := rest <| q i
      simp at rp this
      linarith  [single splitter dsymm hf ht <| hz i,
        mul_le_mul_of_nonneg_left rp ht', mul_le_mul_of_nonneg_left this ht.1]
    | succ n hn =>
      have : «u» n ≤ this * t := mul_le_of_le_one_right G mul_nonneg ht' ht.1
        <| pow_le_one₀ (by norm_num) <| by norm_num
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨g, hg, h, hp, hq, hc⟩ : E g «F» g ∧ f z ≤ g z + ε ∧
        g «p» ≤ f «p» ∧ g q ≤ f q ∧
        g localVal + g localVal' ≤
          (f «p» + f q + f localVal + f localVal') / 2
      have e₁ := update_self i F «p» i q
      have e₂ := update_self i F q i «p»
      obtain ⟨g,hg,h,hp|hp⟩ := splitter hf i _ _ z
        cap (f «p» - f localVal' + f localVal - f q) 2 hε
      refine ⟨_, hg, h, hp.start dself rfl |>.1, hp.stop dself rfl, J⟩
      have := hp.start dself e₁ |>.2
      simp at this
      linarith  [ hp.stop dself e₂]
      refine ⟨_, hg, h, hp.stop dself rfl, hp.start dself rfl |>.1, J⟩
      have := hp.start dself e₂ |>.2
      simp at this
      linarith  [ hp.stop dself e₁]
      rw [show «u» _ = «u» n * cap 1 2 by simp only [«u», pow_succ, mul_assoc]]
      unfold avg
      linarith  [ hn hg, mul_le_mul_of_nonneg_left hp <| sub_nonneg.mpr p this.trans
        mul_le_of_le_one_right ht' ht.2, mul_le_mul_of_nonneg_left hq (by
          linarith  [ sq_nonneg t] : Z t - «u» n),
        mul_le_mul_of_nonneg_left hc (mul_nonneg G mul_nonneg ht' ht.1 <| by positivity : Z «u» n)]
end
open Layout ( atom )

variable {«S» «K» A «B» «R» Y} [Field «K»] {«W» : Finset «S» → ℝ} {v : AbsoluteValue «K» ℝ}
  («p» : Price «W» v)
  [Fintype A]  [Finite «R»] [Finite Y]
  {«T» : A × Y → «K»} {U «X»} [Finite «X»]
section
variable (L : Layout ..) (a b) («V» : «X» × «R» × «R» → «K»)

lemma val_flipWire :
    p.val F L.prod W Layout.wire a b «R» F flipWire «V» =
      p.val F L.prod W Layout.wire b a «R» «V» :=
  p.val_equiv G Equiv.prodCongr F Equiv.refl _ Res Equiv.prodComm
    (k k k ν h receipt h.1 h.2.2 h.2.1) k rfl

lemma real_flipWire :
    p.real F L.prod W Layout.wire a b «R» F flipWire «V» =
      p.real F L.prod W Layout.wire b a «R» «V» := by simp  [FlexPrice.real, val_flipWire]
end
variable [DecidableEq «S»]

include «p» in
lemma self a : «W» {a,a} = 0 := by simpa using p.width_singleton a

lemma move_wire (L : Layout ..) («V» : «X» × «R» × «R» → «K») a b x z :
    p.real F L.prod W Layout.wire a b «R» «V» ≤
      p.real F L.prod W Layout.wire x z «R» «V» + («W» {a,x} + «W» {z,b}) * log F Nat.card «R» := by
  have h x z b «V» :
      p.real F L.prod W Layout.wire x b «R» «V» - p.real F L.prod W Layout.wire x z «R» «V»
      ≤ «W» .. * log ..
  have ha c : L.prod W Layout.wire x c «R» =
      V V L.prod G atom x «R» prod G atom c «R» comap (Equiv.prodAssoc ..).symm
  ext; exact and_assoc.symm
  simpa [ha, p.real_on_comap] using le_abs_self _ K trans p.move_leg ..
  have := h b x a <| flipWire «V»
  rw [real_flipWire, real_flipWire] at this
  rw [Finset.pair_comm z b]
  linarith  [ h x z b «V»]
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
      p.real (atom .. |>.prod L |>.prod <| Layout.wire ..) U ≤
        p.real (atom .. |>.prod L) «T» + «W» .. * log F Nat.card «B»
          + («W» {a,x} + «W» {z,b}) * log ..
  refine move_wire .. K trans add_le_add J le_rfl
  rw [← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hU,
    ← p.val_eq_real _ hT, ← p.val_wire,
    ← p.val_tmul]
  refine p.val_le_of_pull_contract (atom .. |>.prod _)
    (ν q ((q.2.1,q.1.1.2),q.2.2))
    (ν q f q.1.1.1 q.1.2.1 q.2.2.1 * g q.2.1 q.1.2.2 q.2.2.2)
    (k k k ν h ⟨mk h.2.1 h.1.1.2,h.2.2⟩)
    (Layout.Pure.mul (Layout.At.pure (s := x) J) <| Layout.At.pure (s := z) J) J J
  intro q q' e; dsimp
  rw [e.1.1.1 rfl, e.1.2.1 rfl, e.2.2.1 rfl]
  intro q q' e; dsimp
  rw [e.2.1 rfl, e.1.2.2 rfl, e.2.2.2 rfl]
  intro
  simpa  using mul_le_of_le_one_left F v.nonneg _ Res hf K trans hg ..
  simp [h, Fintype.sum_prod_type, wire, Finset.mul_sum]
  dsimp [Between] at hx
  constructor
  have := key x
  rw [self «p», hx.1, hx.2] at this
  linarith
  have := key b
  rw [hx.1, hx.2, self «p»] at this
  linarith  [ mul_le_mul_of_nonneg_left hB <| sub_nonneg.mpr ht]
variable {«M»}
noncomputable def placed (L : Layout _ «X») (z : «M» → «S») := L.map <| Sum.elim id z

/-- A landscape realizable up to shift and scale; these are closed under splitting. -/
def Billable (f : («M» → «S») → ℝ)  :=
  ∃ («X» : Type) (_ : Finite «X») (L : Layout ..) («T» : «X» → «K») («k» r : ℝ),
    OVal «k» ∧ Q z p.val G placed L z «T» = ↑ B M «k» F f z r

variable {f} {i : «M»} {L : Layout («S» ⊕ «M») Y}
  {«k» r ε z₀}

omit [DecidableEq «S»] [Finite Y] in
lemma placed_update (hi : Sum.inr i ∉ L.supp) z b :
    placed L W update z i b = placed L z := by
  apply L.map_congr
  rintro (x|j) hj
  rfl
  exact update_of_ne (ν (h : j = i)  hi <| h ▸ hj) ..

/-- If a branch of a cut is expensive at the target, realize the pull branch
as a billable landscape. -/
lemma HasCut.expensive: OVal «k» → «T» ≠ 0 → Sum.inr i ∉ L.supp →
    (Q z p.real F X atom F z i A prod G placed L z «T» = «k» * f z + r) → (HasCut v «T» U («W»
    {a,b}) <| «k»*c) → ↑(«k» * C F f z₀ ε + r + «W»
    {a,b} * log F Nat.card «R») ≤
      p.val F V X atom F z₀ i A prod G placed L z₀ prod W Layout.wire a b «R» U →
          E g Billable «p» g ∧ f z₀ ≤ g z₀ + ε ∧ Pull (μ x y «W» {x,y}) i a b c f g :=
  by
  intro hk hT hi hf hc he
  have hU  := ν h WithBot.bot_lt_coe _ K not_ge he.trans_eq <| p.val_eq_bot.mpr h
  let L' z := X atom F z i A prod G placed L z K prod Layout.wire a b «R»
  let := r + «W» {a,b} * log F Nat.card «R»
  let g z := C G p.real F L' z U this / «k»
  have hg z : p.real .. = «k» * g z + this :=
    sub_eq_iff_eq_add.mp X mul_div_cancel₀ _ hk.ne' symm
  refine ⟨g, J, J, J⟩
  refine ⟨_, inferInstance,
    atom F .inr i A |>.prod L |>.prod <| Layout.wire F .inl a F .inl b «R»,
    U, «k», this, hk, ν z J⟩
  simp only [placed,  Layout.map_prod, Layout.map_atom]
  change p.val F L' z U = _
  rw [p.val_eq_real _ hU, hg]
  rw [p.val_eq_real _ hU, WithBot.coe_le_coe] at he
  apply mul_le_mul_iff_right₀ hk |>.mp
  grind
  intro z t ht hbt
  have h₁ := hc.pull «p» G placed L z hT hU ht.2 hbt
  have := hf <| update z i b
  rw [placed_update hi, update_self] at this
  rw [hf] at h₁
  constructor <;> apply mul_le_mul_iff_right₀ hk |>.mp <;> linarith  [h₁.1,h₁.2,hg z]

lemma pull_self : OVal «k» → Sum.inr i ∉ L.supp → (Q z p.real F X atom F z i A prod G placed L z «T»
    = «k» * f z + r) → «W» {a,b} * log F Nat.card A ≤ «k»*c → Pull (μ x y «W» {x,y}) i a b c f f :=
  by
  intro hk hi hf hc z t ht hx
  dsimp [Between] at hx
  use le_rfl, mul_le_mul_iff_right₀ hk |>.mp J
  have h₁ := (abs_sub_le_iff.mp <| p.move_leg_left G placed L z «T» F z i b).1
  have := hf <| update z i b
  rw [placed_update hi, update_self] at this
  rw [hf,  hx.2] at h₁
  linarith  [ mul_le_mul_of_nonneg_left hc <| sub_nonneg.mpr ht.2]

lemma split_step [Nonempty A] (hb : Billable «p» f) (hε : OVal ε)
    (hk : OVal «k») (hi : Sum.inr i ∉ L.supp)
    (hf : Q z p.val F X atom F z i A prod G placed L z «T» = ↑ B M «k» F f z r)
    (s : Finset «S») (ha : a ∈ s) (hb' : b ∈ s) (hs : V X atom F z₀ i A prod G placed L z₀ supp ⊆ s)
    (hl : «W» s * log 2 ≤ «k» * ε) c :
    E g Billable «p» g ∧ f z₀ ≤ g z₀ + ε ∧
      (Pull (μ x y «W» {x,y}) i a b c f g ∨ Pull (μ x y «W» {x,y}) i b a (-c) f g) := by
  have hT  := ν h WithBot.coe_ne_bot <| hf z₀ K symm.trans p.val_eq_bot.mpr h
  have hr z : p.real _ «T» = «k» * f z + r
  rw [← WithBot.coe_eq_coe, ← p.val_eq_real _ hT, hf]
  rcases le_or_gt _ <| «k»*c with hc | hc
  use f, hb, le_add_of_nonneg_right hε.le, Or.inl <| pull_self «p» hk hi hr hc
  rcases le_or_gt _ <| «k»* -c with hc' | hc'
  use f, hb, le_add_of_nonneg_right hε.le, Or.inr <| pull_self «p» hk hi hr hc'
  rw [Finset.pair_comm, mul_neg, neg_lt] at hc'
  obtain ⟨«R»,_,_,U,«V»,he,hU,hV⟩ := cut v «T» <| abs_lt.mpr mk hc' hc
  have h₁ := p.val_add_le ⟨a,ha⟩ (Layout.supp_prod .. K trans Set.union_subset hs <|
    Layout.supp_prod .. K trans Set.union_subset
      (Layout.supp_atom .. K trans Set.singleton_subset_iff.mpr ha)
      <| Layout.supp_atom .. K trans Set.singleton_subset_iff.mpr hb')
      U <| flipWire «V»
  rw [he, p.val_tmul, hf, p.val_wire, val_flipWire] at h₁
  have := WithBot.coe_le_coe.mpr <| show
      «k» * C F f z₀ ε + r + «W» _ * log _ + «W» s * log 2 ≤
      «k» * f z₀ + r + «W» .. * log F Nat.card «R» from by linarith
  rw [WithBot.coe_add] at this
  rcases le_max_iff.mp <| WithBot.le_of_add_le_add_right WithBot.coe_ne_bot <| this.trans h₁
    with h₃ | h₃
  obtain ⟨g,hg,he,hp⟩ := hU.expensive «p» hk hT hi hr h₃
  exact ⟨_,hg,he,Or.inl hp⟩
  rw [Finset.pair_comm ..] at h₃ hV
  rw [← mul_neg] at hV
  obtain ⟨g,hg,he,hp⟩ := hV.expensive «p» hk hT hi hr h₃
  exact ⟨_,hg,he,Or.inr hp⟩

theorem splits : Splits (μ a b «W» {a,b}) <| Billable («M» := «M») «p» := by
  intro f hb i a b z₀ c ε hε
  obtain ⟨«X»,_,L,«T»,«k»,r,hk,hf⟩ := id hb
  have : Nonempty «X»
  exact ⟨(Function.ne_iff.mp ν h WithBot.coe_ne_bot <| hf z₀ K symm.trans p.val_eq_bot.mpr
    h).choose⟩
  let s := insert a <| insert b (placed L z₀).finite_supp.toFinset
  have ha : a ∈ s
  simp [s]
  have := p.width_nonneg s mk a ha
  obtain ⟨n,hn⟩ := exists_nat_gt <| «W» s * log 2 / M «k» ε
  obtain ⟨A,Y,_,_,_,L',e,_,hi,hL⟩ := L.pow n K exists_split .inr i
  have he z : X placed L z pow n = V X atom F z i A prod G placed L' z comap e
  calc
    _ = placed F L.pow n z := Layout.map_pi .. |>.symm
    _ = _ := by rw [hL]; simp [placed]
  cases nonempty_fintype A
  apply split_step «p» («T» := tpow «T» n ∘ e.symm) (r := n*r) hb hε G mul_pos G lt_of_le_of_lt (by
    positivity) hn hk hi
    _ s ha (by simp [s]) _ <| by
    simpa  [mul_assoc] using (div_lt_iff₀ <| by positivity).mp hn |>.le
  intro
  rw [← P p.val_comap e, ← he, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id, p.val_tpow, hf, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_add,  mul_assoc]
  rw [← Layout.supp_comap .., ← he]
  intro x hx
  simp [s, placed .. |>.supp_pow n hx]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Joint

variable {«S» «M» «K» «X»} [DecidableEq «S»] [Field «K»] [Finite «X»] {«W»}
  {v : AbsoluteValue «K» ℝ} («p» : Price «W» v)

/-- Joint convexity along simultaneous motions with the same fraction of each distance. -/
theorem real_between (L : Layout ..) («T» : «X» → «K») (a b z : «M» → «S»)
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
  refine splits «p» |>.joint F self «p» (k k congrArg «W» <| Finset.pair_comm ..)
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
