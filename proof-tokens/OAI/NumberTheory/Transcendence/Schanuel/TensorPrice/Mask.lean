-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Direct
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
section
variable {K «S» S' I «X» : Type} [Field K]
variable {Y «J» : Type}
section
variable [Finite I] [Finite «J»] [Finite «X»] [Finite Y]
namespace Raw
variable (K)
/-- Forgetting sites; as in Price.Width. -/
lemma label_drop {f : I → «S»} {g : «J» → «S»} (hs : Set.range g ⊆ Set.range f) [Nonempty «X»] :
    label K f «X» |>.obj.Res (label K g «X»).obj := by
  rcases isEmpty_or_nonempty «J»
  refine Obj.Res.pure W label_ne _ _ _ <| Layout.shared .. |>.pure_const 1 |>.congr J
  simp [shared]
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite I
  choose j hj using (hs <| Set.mem_range_self  ·)
  let := Fintype.ofFinite «J»
  have  := Nonempty.map j inferInstance
  have hf : (Layout.shared .. |>.prod <| Layout.shared g «X»).«Local» G Layout.shared g «X»
      _ := fun _ _ _ e «k» t => e.1 F j «k» <| t.trans V hj «k» symm
  change Layout.shared .. |>.«Res» ..
  rw [Layout.res_iff]
  refine receipt _ G Layout.pure_eq hf G Layout.local_snd _ _ ν y J
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul (if · = y then T 1 K else 0)

lemma label_le_bits (f : I → «S») [Nonempty «X»] [Nonempty Y] : bits «X» ≤ bits Y →
    (label K f Y).obj.Res (label K f «X»).obj :=
  by
  intro h
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  have hf : Layout.shared .. |>.«Local» G Layout.shared f Y μ a i e _ :=
    fun _ _ _ g i t => congrArg _ <| g i t
  change Layout.shared .. |>.«Res» ..
  convert Layout.res_pull _ hf using 1
  ext; simp [shared]

variable (a b : «S»)
lemma edge_label :
    (edge K a b «X»).obj = (label K (fun i : Bool => if i then b else a) «X»).obj := by
  refine (obj_eq.mpr <| .inl receipt F Equiv.boolArrowEquivProd «X» J J).symm
  exact fun _ _ _ h => mk F h false h true
  simp [shared, wire, eq_comm]

lemma edge_symm : (edge K a b «X»).obj = (edge K b a «X»).obj := by
  refine obj_eq.mpr <| .inl receipt Res Equiv.prodComm (fun _ _ _ h => mk h.2 h.1) J
  simp_all [wire, eq_comm]
end Raw
end

lemma bits_two : bits F Fin 2 = 1 := by norm_num [bits]

namespace Price
variable [Finite I] [Finite «J»] [Finite «X»] (p : Price K «S»)
lemma width_mono {f: I → «S»} {g: «J» → «S»} (h: Set.range f ⊆ Set.range g): p.width f
    ≤ p.width g :=
  p.res <| Raw.label_drop _ h
lemma d_width g (i j : I) : p.d F g i F g j ≤ p.width g := by
  rw [d,Raw.edge_label]
  apply p.width_mono
  grind

/-- Width is the price per bit for an arbitrary shared label. -/
lemma label [Nonempty «X»] (g : I → «S») : p (Raw.label K g «X»).obj = p.width g * bits «X» := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt <| p.width g / |p _ - p.width g * bits «X»|
  rw [div_lt_iff₀ <| abs_pos.mpr <| sub_ne_zero.mpr hx, ← abs_of_nonneg <| Nat.cast_nonneg (α := ℝ)
    n, ← abs_mul] at hn
  let m := ⌊n * bits «X»⌋₊
  have lo : m ≤ n * bits «X» := Nat.floor_le <| mul_nonneg F Nat.cast_nonneg _ <| bits_nonneg _
  have hi : n * bits «X» ≤ u m := Nat.lt_floor_add_one _ |>.le
  let localVal := p (Raw.label K g «X»).obj
  have h1 : m * p.width g ≤ n * localVal
  rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
  apply p.res
  simp_all [bits_fun, bits_two, Raw.label_le_bits]
  have h2 : n * localVal ≤ ↑ u m * p.width g
  rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
  apply p.res
  simp_all [bits_fun, bits_two, Raw.label_le_bits]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith  [h1, h2, mul_le_mul_of_nonneg_right lo <| p.width_nonneg g,
    mul_le_mul_of_nonneg_right hi <| p.width_nonneg g]

end Price

/-! ### Shared selection -/

section
variable [Finite I]
/-- Supply a sum by a common source and a shared label. -/
lemma Raw.select [Finite «X»] [Fintype «J»] [Nonempty «J»]
    (g : I → «S») (r : Raw ..) (hr : r.lay.supp ⊆ Set.range g)
    L (hL : L.supp ⊆ Set.range g)
    («u» : «J» → «X» → K) (hu : Q j r.obj.Res X Raw.of L F «u» j obj) :
    r.obj * (Raw.label K g «J»).obj |>.«Res» (Raw.of L <| S j «u» j).obj := by
  let s := Set.finite_range g |>.toFinset
  have e : s = Set.range g := Set.Finite.coe_toFinset _
  apply V V Obj.Res.refl _ mul G Raw.label_drop _ (by simp [e] : Set.range (fun i : s => T i «S») ⊆
    Set.range g) trans
  rw [← Raw.prod_obj, show S j «u» j = (S j «u» j ·) by ext; simp]
  exact Layout.res_sum_shared s w hr.trans le_of_eq e.symm w hL.trans le_of_eq e.symm
    (Obj.res_obj.mp <| hu ·)

lemma Raw.format (g : I → «S») (r : Raw ..) [Nonempty r.X] : r.lay.supp ⊆ Set.range g →
    (label K g r.X).obj.Res r.obj :=
  by
  intro hr
  let := Fintype.ofFinite r.X
  let «u» x y := (if y = x then 1 else 0) * r.val x
  have h x : Raw.one .. |>.obj.Res X Raw.of r.lay F «u» x obj :=
    Obj.Res.pure one_ne_zero <| X Layout.pure_eq r.lay.local_id G r.lay.local_const _ x mul
        <| r.lay.pure_const _
  simpa  [(by ext; simp [«u»] : S x «u» x = r.val)] using Raw.select g _ (by
      rintro _ ⟨x,y,n⟩
      exact n trivial |>.elim) r.lay hr «u» h

lemma Price.cost (p : Price ..) (r : Raw K «S») (g : I → «S») : r.lay.supp ⊆ Set.range g →
    p r.obj ≤ p.width g * bits r.X :=
  by
  intro hr
  by_cases z : r.obj = 0
  rw [z,p.zero]; exact mul_nonneg F p.width_nonneg g <| bits_nonneg _
  obtain ⟨x,_⟩ := r.exists_ne z
  have : Nonempty r.X := .intro x
  rw [← p.label]
  exact p.res <| r.format g hr
end

/-! ### The power unit and comparison -/

def coin K «S» [Field K] [Finite «S»] : Obj K «S» := (Raw.label K id <| Fin 2).obj

section Compare
variable [Finite «S»]
lemma coin_ne : coin K «S» ≠ 0 := Raw.label_ne _ _ _

lemma coin_unit : Tropical.IsPowerUnit Menu.R <| Menu.single G coin K «S» coin_ne := by
  have auxLemma x : tail n atTop (coin K «S»^n).«Res» x
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  apply Eventually.of_forall
  intro
  exact z ▸ Obj.Res.zero _
  obtain ⟨i,_⟩ := r.exists_ne z
  have : Nonempty r.X := .intro i
  filter_upwards [tendsto_natCast_atTop_atTop.eventually <| eventually_ge_atTop <| bits r.X]
    with n hn
  rw [coin,Raw.label_pow]
  apply Obj.Res.trans _ <| r.format id <| by simp
  simp_all [bits_fun, bits_two, Raw.label_le_bits]
  intro m
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun x : m => auxLemma T x G Obj K «S»).exists
  use n, Dominated.tx μ x hx receipt _ w Set.pow_mem_pow Set.mem_singleton _ hn mk x hx

lemma AsymptoticOrder.of_prices U «V» : U.Finite → Live U → V.Finite → Live «V» → (∀ (p :
    Price K «S») x, x ∈ U → ∃ y ∈ «V», p x ≤ p y) → AsymptoticOrder U «V» :=
  fun hu hu' hv hv' h => Menu.compare_of_unit coin_ne coin_unit (m := .«mk» U hu hu') (n :=
      .«mk» «V» hv hv')
    ν p p.pay_le_pay.mpr <| h p

/-- Tropical comparison for a single purchase. -/
lemma buy_of_prices [Nonempty «S»] x «V»: V.Finite → Live «V» → (∀ p: Price K «S»,∃ y ∈ «V»,p x
    ≤ p y) →
    AsymptoticSpan x «V» :=
  by
  intro hV hl h
  by_cases hx : x = 0
  exact hx.symm ▸ AsymptoticSpan.zero _
  exact (AsymptoticOrder.of_prices _ «V» F Set.finite_singleton _ F .singleton hx hV hl
    <| by rintro p _ rfl; exact h p).buy rfl
end Compare

/-! ### Sharp shared-label summation -/

section Sum
variable [Finite I] [Finite «X»] [Fintype «J»] [Nonempty «J»]

namespace Price
variable (p : Price K «S»)
section
variable (L) (t : «J» → «X» → K) (g : I → «S»)
lemma sum_hit : L.supp ⊆ Set.range g → ((Raw.of L
    <| S j t j).obj ≠ 0) → E j X Raw.of L F t j obj ≠ 0 ∧
      p (Raw.of L <| S j t j).obj ≤ p X Raw.of L F t j obj + p.width g * bits «J» := by
  intro h z
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero <| Raw.obj_ne.mp z
  let y j := X Raw.of L F t j obj * (Raw.label K g «J»).obj
  let «V» : Menu .. := ⟨_, Set.finite_range _,
    y i, Set.mem_range_self _, mul_ne_zero F Raw.obj_ne.mpr hi <| Raw.label_ne _ _ _⟩
  obtain ⟨_,⟨j,rfl⟩,hz,e⟩ := p.pay_achieve «V»
  obtain ⟨_,hx,«k»⟩ := p.tx V.finite V.live <| by
    apply tx_of_exact V.live
    intro ε he
    obtain ⟨n,hn,hcard⟩ := (eventually_gt_atTop 0 |>.and <| eventually_bits_types «J» he).exists
    let «w» (f : Fin n → «J») := tpi (t <| f ·)
    have eq f : X Raw.of _ F «w» f obj = ∏ i, (Raw.of ..).obj :=
      Raw.pi_obj ν i Raw.of L _
    use n, hn, (Raw.of L <| S j t j).power n, Raw.power_obj .., «J» → Fin u n, inferInstance,
      inferInstance, hcard, (S f if wordType f = · then «w» f else 0)
    constructor
    simp [Fintype.prod_sum, Finset.sum_apply, Finset.sum_comm, «w», ite_apply]
    intro a
    obtain ⟨f,hf⟩ : E f Q b wordType b = a → wordType f = a
    by_cases «k» : E f wordType f = a
    exact mk _ μ _ _ k.choose_spec
    use Classical.ofNonempty, μ _ q «k» ⟨_,q⟩ |>.elim
    have hs := L.supp_pow n |>.trans h
    refine receipt _ J Raw.select g G Raw.of F L.pow n F «w» f hs _ hs _ ν b J
    rw [eq, ← Raw.label_pow]
    exact Set.mem_pow_iff_prod.mpr
      ⟨ν i X Raw.of L w t f i obj * (Raw.label ..).obj, ν i (k Set.mem_range_self _) _,
        by simp [Finset.prod_mul_distrib]⟩
    split
    next hb =>
      obtain ⟨e,he⟩ := perm_of_wordType_eq <| hf b hb |>.trans hb.symm
      rw [eq,eq,Fintype.prod_equiv e _ (ν i X Raw.of L w t b i obj)
        ν i by simp  [he]]
    next =>
      rw [Raw.obj_zero (r := Raw.of _ 0).mpr rfl]
      exact Obj.Res.zero _
  rw [← p.label]
  use j, mul_ne_zero_iff.mp hz |>.1, k.trans <| w V p.le_pay hx trans e.le.trans Res p.mul_le

lemma summation : L.supp ⊆ Set.range g → E j p (Raw.of L
    <| S j t j).obj ≤ p X Raw.of L F t j obj + p.width g * bits «J» :=
  by
  intro h
  by_cases z : (Raw.of L <| S j t j).obj = 0
  rw [z,p.zero]
  use Classical.ofNonempty, add_nonneg F p.nonneg _ <| mul_nonneg F p.width_nonneg _ <| bits_nonneg
    _
  obtain ⟨_,_,b⟩ := p.sum_hit L t g h z
  exact .intro _ b
end

lemma add_le L (t «u»: «X» → K) (g: I → «S») : L.supp ⊆ Set.range g → p X Raw.of L B t «u» obj ≤ max
    F p X Raw.of L t obj F p X Raw.of L «u» obj + p.width g :=
  by
  intro h
  obtain ⟨j,b⟩ := p.summation L (fun b : Bool => if b then t else «u») g h
  simp at b
  grind
end Price
end Sum

/-! ### Log prices over arbitrary fields

Arithmetic tensor prices induce prices for the trivial absolute value.
Shared labels determine the width, and the general direct-sum theorem
upgrades the bound on the cost of summation to an equality on blocks.
-/

namespace Price
open OAI.NumberTheory.ExtendedRiemannHypothesis hiding Price
open WireGeometry
variable (p : Price K «S»)
/-- Convert from bits to natural logarithms, pricing the zero tensor at bottom. -/
def logVal (x : Obj K «S») : WithBot ℝ :=
  if x = 0 then ⊥ else ↑(p x * Real.log 2)
lemma logVal_res {x y } : x.Res y → p.logVal y ≤ p.logVal x := by
  intro h
  by_cases z : y = 0
  simp [logVal, z]
  rw [logVal, logVal, ite_eq_right z, ite_eq_right <| h.ne z, WithBot.coe_le_coe]
  apply mul_le_mul_of_nonneg_right <| p.res h
  positivity

def flex : FlexPrice «S» <| trivAV K := ⟨μ L «T» p.logVal X Raw.of L «T» obj,
    trivAV_ultra _,
    by
        intro «X» _ L «T»
        simp only [logVal, Raw.obj_zero]
        split <;> simp_all only [WithBot.coe_ne_bot, iff_self],
    by
        intro «X» Y _ _ L «M» «T» U
        rw [Raw.prod_obj Res Raw.of <| Raw.of ..]
        generalize X Raw.of L «T» obj = x, X Raw.of «M» U obj = y
        rcases eq_or_ne x 0  <;> rcases eq_or_ne y 0
        all_goals simp [logVal, *, mul_eq_zero, p.mul, add_mul],
    by
        intro «X» _ L c «T»
        rcases eq_or_ne c 0 with rfl | h
        rw [zero_smul, Raw.obj_zero.mpr rfl]
        simp [logVal]
        have le U (a : K) : p.logVal (Raw.of L <| a • U).obj ≤ p.logVal X Raw.of L U obj
        rw [show a • U = (U · * a) from funext ν x mul_comm ..]
        exact p.logVal_res <| Obj.res_obj.mpr <| Layout.res_mul U <| L.pure_const a
        rw [trivAV_eq_one h, logBot_one, zero_add]
        apply le .. |>.antisymm
        simpa [inv_smul_smul₀ h] using le (c • «T») c⁻¹,
    by
        intro «X» Y _ _ L «M» «T» U f hf _ h
        exact p.logVal_res <| Obj.res_obj.mpr <| L.res_iff «M» .. |>.mpr receipt f hf h⟩

lemma pure_cost (r : Raw ..) (h : r.lay.Pure r.val) : p r.obj = 0 :=
  le_antisymm F V p.res G Obj.Res.pure one_ne_zero h trans p.one.le <| p.nonneg _
lemma colocate (x : Obj K S') a : p G Obj.map (k a) x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact p.pure_cost _ <| Layout.At.pure
    names _ _ e congrArg r.val <| r.lay.separate (e · rfl)

def overhead (s : Finset «S») := p.width (Subtype.val : s → «S»)
lemma overhead_pair [DecidableEq «S»] a b : p.overhead {a,b} = p.d a b := by
  rw [d, Raw.edge_label]
  apply le_antisymm <;> apply p.width_mono <;> simp [Set.subset_def, eq_comm]

lemma val_of_ne [Finite «X»] L («T» : «X» → K)
    (nz : X Raw.of L «T» obj ≠ 0) :
    p.flex.val L «T» = ↑(p X Raw.of L «T» obj * Real.log 2) := ite_eq_right nz

/-- The general price associated to an arithmetic tensor price. -/
def asPrice : ExtendedRiemannHypothesis.Price p.overhead <| trivAV K where
  toFlexPrice := p.flex
  width_nonneg s _ := p.width_nonneg _
  width_singleton a := by
    apply p.pure_cost
    apply Layout.At.pure
    intro x y h
    rw [funext ν i h i V Finset.mem_singleton.mp i.property symm]
  direct := by
    intro «X» I _ _ s L «T» hs hL h
    have shval «J» [Fintype «J»] [Nonempty «J»] :
        p.flex.val _ W shared s «J» K =
          ↑ M F p.overhead s w Real.log Fintype.card «J»
    rw [p.val_of_ne _ _ <| Raw.label_ne K _ «J», p.label, bits_eq, Real.logb, mul_assoc,
      div_mul_cancel₀ _ (Real.log_pos <| by norm_num).ne']
    rfl
    have hLocal : p.flex.Crude s
    use p.overhead s, p.width_nonneg _
    intro Y «J» _ _ L hL t b h
    rcases isEmpty_or_nonempty «J»
    simp
    by_cases z : (Raw.of L <| S j t j).obj = 0
    rw [show S j t j = 0 from Raw.obj_zero.mp z, p.flex.val_zero]
    exact bot_le
    obtain ⟨j,hj,«k»⟩ := p.sum_hit L t Subtype.val (μ _ hx .intro ⟨_,hL hx⟩ rfl) z
    apply le_trans _ <| add_le_add_left F h j _
    rw [p.val_of_ne _ _ z, p.val_of_ne _ _ hj, ← WithBot.coe_add, WithBot.coe_le_coe]
    have hb := mul_le_mul_of_nonneg_right «k» (by positivity : Z Real.log 2)
    rwa [add_mul, mul_assoc, bits_eq, Real.logb,
      div_mul_cancel₀ _ (Real.log_pos <| by norm_num).ne'] at hb
    exact le_antisymm
      (hLocal.fold_of_shared hs F p.width_nonneg _ (names «J» _ _ shval «J» |>.le) hL «T»)
      <| p.flex.le_block_of_shared hs F p.width_nonneg _ (names «J» _ _ shval «J» |>.ge) hL h

/-- Integral crossing identities work in every characteristic. -/
lemma wirelaws : WireLaws p.d := by
  simpa  [p.overhead_pair] using price_laws p.asPrice

/-! ### Motion and compactness -/

lemma real_map (r : Raw ..) (f : S' → «S») :
    p.asPrice.real F r.lay.map f r.val = p G Obj.map f r.obj * Real.log 2 := by
  by_cases h : r.val = 0
  rw [h, p.asPrice.real_zero, Raw.obj_zero.mpr h, map_zero, p.zero, zero_mul]
  rw [← WithBot.coe_eq_coe, ← p.asPrice.val_eq_real _ h]
  exact p.val_of_ne _ _ <| Raw.obj_ne.mpr h

/-- The general movement bound in bits, with a common bound on leg size. -/
lemma ship (r : Raw ..) (s : Finset S') (hs : r.lay.supp ⊆ s) f g
    A (ha : Local i s Nat.card F r.lay.Leg i ≤ Nat.card A) :
    p G Obj.map f r.obj ≤ p G Obj.map g r.obj + (∑ i ∈ s, p.d F f i F g i) * bits A := by
  have h := (abs_sub_le_iff.mp <| p.asPrice.move_on r.lay r.val f g s
    names i hi hn V hn F hs hi elim).1
  rw [p.real_map, p.real_map] at h
  have hp : OVal Real.log 2
  apply Real.log_pos
  norm_num
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, add_comm, ← sub_le_iff_le_add, mul_assoc _,
    bits, Real.logb, div_mul_cancel₀ _ hp.ne', Finset.sum_mul]
  refine h.trans <| Finset.sum_le_sum μ i hi J
  rw [p.overhead_pair]
  apply mul_le_mul_of_nonneg_left _ <| p.d_nonneg ..
  rcases isEmpty_or_nonempty <| r.lay.Leg i
  simp
  exact Real.log_natCast_nonneg _
  apply Real.log_le_log <| Nat.cast_pos.mpr Nat.card_pos
  exact_mod_cast ha i hi

lemma move (r : Raw ..) (s : Finset S') (hs : r.lay.supp ⊆ s) f g :
    p G Obj.map f r.obj ≤ p G Obj.map g r.obj + (∑ i ∈ s, p.d F f i F g i) * bits r.X :=
  p.ship r s hs f g r.X μ i _ Nat.card_le_card_of_surjective _ <| r.lay.coord_surjective i

lemma width_star [Fintype I] (g : I → «S») a : p.width g ≤ S i p.d a F g i := by
  let r := Raw.label K (@id I) <| Fin 2
  have b i (_ : i ∈ Finset.univ)  := by
    apply Nat.card_le_card_of_surjective ν x r.lay.coord i k x
    intro y
    obtain ⟨z, rfl⟩ := r.lay.coord_surjective i y
    use z i, r.lay.coord_eq_iff .. |>.mpr ν j congrArg z
  have h := p.ship r _ (by simp) g (k a) _ b
  rw [p.colocate, zero_add, bits_two, mul_one, ← Raw.map_obj, Raw.map_label] at h
  exact h.trans_eq <| Finset.sum_congr rfl μ _ _ by rw [d,d,Raw.edge_symm]

section
variable (D : «S» → «S» → ℝ)
lemma bound x :
    ∃ («M» : ℝ) (s : Finset «S»), ∀ p : Price K «S»,
      (Local a s Local b s p.d a b ≤ D a b) → p x ≤ «M» := by
  rcases isEmpty_or_nonempty «S» with e | ⟨⟨a⟩⟩
  use 0, ∅, μ p _ (by
    obtain ⟨r,rfl⟩ := x.exists_rep
    by_cases z : r.obj = 0
    rw [z,p.zero]
    obtain ⟨i,_⟩ := r.exists_ne z
    exact p.pure_cost r <| V r.lay.pure_const F r.val i congr k congrArg r.val <| r.lay.separate
        <| by simp: p x = 0).le
  obtain ⟨r,rfl⟩ := x.exists_rep
  let s := r.lay.finite_supp.toFinset
  use (∑ i ∈ s, D i a) * bits r.X, insert a s
  intro p h
  have «k» := p.move r s (by simp [s]) id k a
  rw [Obj.map_id,p.colocate,zero_add] at «k»
  exact k.trans <| mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum μ _ hi by
    apply h _ <| Finset.mem_insert_of_mem hi
    simp)
    <| bits_nonneg _

lemma compact : IsCompact {p : Price K «S» | R a b p.d a b ≤ D a b} := by
  apply compact_of
  simp only [Set.ofPred_forall]
  exact isClosed_iInter ν a isClosed_iInter ν b isClosed_le Res continuous_d continuous_const
  intro x
  obtain ⟨_,_,h⟩ := bound D x
  exact mk _ μ p hp h p fun a _ b _ => hp ..
end

lemma ultralimit {A : Type*} (D : «S» → «S» → ℝ) (f : A → Price K «S») (l : Ultrafilter A)
    (h : R a b tail i T l F Filter A V f i d a b ≤ D a b) :
    E p Tendsto f T l F Filter A <| 𝓝 p := by
  let localVal := T l F Filter A
  have lim (x) : E v Tendsto (f · x) localVal <| 𝓝 v := by
    obtain ⟨«M»,s,hM⟩ := bound D x
    have ev : tail i localVal Local a s Local b s V f i d a b ≤ D a b :=
      eventually_all_finset _ |>.mpr μ a _ eventually_all_finset _ |>.mpr μ b _ h a b
    obtain ⟨v,_,«k»⟩ := isCompact_Icc.ultrafilter_le_nhds
      (s := Set.Icc 0 «M») (l.map (f · x))
      <| le_principal_iff.mpr <| ev.mono μ i hi ⟨f i |>.nonneg _,hM _ hi⟩
    exact mk _ «k»
  choose v hv using lim
  have t : Tendsto (ν i (f i : Obj K «S» → ℝ)) localVal <| 𝓝 v := tendsto_pi_nhds.mpr hv
  exact ⟨⟨v,closed.mem_of_tendsto t <| Eventually.of_forall (f · |>.spec)⟩,
    tendsto_subtype_rng.mpr t⟩
end Price

lemma obj_motion [Fintype «S»] x :
    E «C» Z «C» ∧ ∀ {«T»} (p : Price K «T») (f g : «S» → «T»),
      p G Obj.map f x ≤ p G Obj.map g x + (S i p.d F f i F g i) * «C» := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  use bits r.X, bits_nonneg _, ν p by
    apply Price.move _ r
    simp
end

/-!
# Tensor restrictions by masks

In packet ticketing, the primitive restriction kernels may be required
to be zero-one masks. This makes each square packet an integer contraction.
-/

variable {K «S» «X»} [Field K]
/-- Mask restriction, given by a pure integer 0/1 kernel. -/
def Mask (r s : Raw K «S»)  :=
  ∃ «k» : r.X × s.X → ℤ, V r.lay.prod s.lay Pure «k» ∧
    (Q p «k» p = 0 ∨ «k» p = 1) ∧
    Q j s.val j = ∑ᶠ i, r.val i * «k» (i,j)

/-- All contractions of words in `V` by zero-one masks. -/
def MaskedPackets («V» : Set <| Obj K «S») : Alpha K «S» :=
  {p | ∃ a b , a.obj ∈ «V» ^ p.1 ∧ b.obj = p.2 ∧ Mask a b}

variable {«V» : Set G Obj K «S»}
lemma masked_word {n x } : x ∈ Words F MaskedPackets «V» n → (n, x) ∈ MaskedPackets «V» := by
  intro h
  refine word_induction h J (fun _ _ _ e => e) J
  refine ⟨.one ..,_,by simp,rfl,_,Layout.pure_const .., k .inr rfl, J⟩
  simp [Raw.one,Raw.of,finsum_eq_sum_of_fintype]
  rintro m _ n _ ⟨a,b,ha,rfl,hb⟩ ⟨c,d,hc,rfl,hd⟩
  refine ⟨_,_, J,rfl,(by
    let := Fintype.ofFinite a.X
    let := Fintype.ofFinite c.X
    obtain ⟨i, hi, zi, ei⟩ := hb
    obtain ⟨j, hj, zj, ej⟩ := hd
    use ν x i (x.1.1, x.2.1) * j (x.1.2, x.2.2), hi.tmul hj |>.pull («M» := a.prod c |>.lay.prod
      V b.prod d lay)
        (f := ν x ((x.1.1,x.2.1),(x.1.2,x.2.2))) fun _ _ _ hb => .intro ⟨hb.1.1,hb.2.1⟩
          mk hb.1.2 hb.2.2
    constructor
    rintro ⟨⟨«u»,v⟩,x,y⟩
    rcases zi («u»,x) with hb|hb <;> rcases zj (v,y) with «k»|«k» <;> simp [hb,«k»]
    rintro ⟨x,y⟩
    change b.val x * d.val y = ∑ᶠ «u» : a.X × c.X, a.val «u».1 * c.val «u».2 *
      (i _ * j _ : )
    rw [ei, ej, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro «u» _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp; ring : Mask F a.prod c <| b.prod d)⟩
  simpa [pow_add] using Set.mul_mem_mul ha hc

variable [Finite «S»]

/-- Mask normal form. -/
lemma AsymptoticSpan.mask {x}: AsymptoticSpan x «V» → Live «V» → Rate F MaskedPackets «V» 1 x 0:= by
  intro buy hl
  have hc : Complete <| MaskedPackets «V»
  apply complete_of_basis
  intro m _ «X» _ L i
  obtain ⟨x,hx,z⟩ := hl.pow m
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨d,hd,«k»⟩ : ∃ d : K, d ≠ 0 ∧ Mask r (Raw.of L (if · = i then d else 0))
  let := Fintype.ofFinite r.X
  obtain ⟨x,z⟩ := r.exists_ne z
  refine ⟨_,z,_,Layout.pure_eq V r.lay.prod L local_id
    <| r.lay.prod L |>.local_const _ (x,i),J,J⟩
  intro; split <;> simp
  simp [finsum_eq_sum_of_fintype, ite_and]
  exact ⟨d,hd,r,_,hx,rfl,«k»⟩
  apply buy_iff.mp buy |>.substitute hc Nat.one_pos
  rintro m z ⟨y,hy,«k»⟩ hm
  obtain ⟨r,rfl⟩ := y.exists_rep
  obtain ⟨s,rfl⟩ := z.exists_rep
  let := Fintype.ofFinite «S»
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨«k»,hk,e⟩ := Layout.res_iff .. |>.mp <| Obj.res_obj.mp «k»
  apply rate_of_exact hc hm
  intro ε he
  obtain ⟨n,hn,np⟩ := (eventually_gt_atTop 0 |>.and
    <| eventually_poly_le _
      <| show OVal ε*m by positivity).exists
  obtain ⟨«B»,_,hB,c,k',sync,pure,zeroone⟩ := TensorHeight.mask_pow hk n
  let mask b (z : (Fin n → r.X) × (Fin n → s.X)) := k' b ν i (z.1 i,z.2 i)
  have sync' x y : ∏ i, «k» _ = S b c b * mask b (x,y) :=
    sync _
  let t b y := S x tpow r.val n x * mask b (x,y)
  have sum y : tpow s.val n y = S b c b * t b y
  simp_rw [tpi_apply,e,Fintype.prod_sum, Finset.prod_mul_distrib, sync', Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [t, Finset.mul_sum,mul_left_comm]
  have masks b : (m*n, X Raw.of F s.lay.pow n F t b obj) ∈ MaskedPackets «V»
  refine ⟨r.power n,_,J,rfl,mask b,pure b |>.pull fun _ _ _ «k» i => mk F «k».1 i «k».2 i,
    k zeroone ..,J⟩
  simpa only [Raw.power_obj, pow_mul] using Set.pow_mem_pow hy
  intro
  rw [finsum_eq_sum_of_fintype]
  use n, hn
  rw [← Raw.power_obj]
  apply (Single.of_sum _ _ t c sum
    ν b by
    apply Single.atom <| masks b
    positivity).mono Set.Subset.rfl
  rw [add_zero,Nat.cast_mul,← mul_assoc]
  rcases isEmpty_or_nonempty «B»
  rw [bits_subsingleton]; positivity
  simpa [bits_le_iff] using le_trans (by exact_mod_cast hB) np
