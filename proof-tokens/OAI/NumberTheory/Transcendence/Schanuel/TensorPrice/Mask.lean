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
variable {K S S' I X : Type} [Field K]
variable {Y J : Type}
section
variable [Finite I] [Finite J] [Finite X] [Finite Y]
namespace Raw
variable (K)
/-- Forgetting sites; as in Price.Width. -/
lemma label_drop {f : I → S} {g : J → S} (hs : Set.range g ⊆ Set.range f) [Nonempty X] :
    (label K f X).obj.Res (label K g X).obj := by
  rcases isEmpty_or_nonempty J 
  refine Obj.Res.pure (label_ne _ _ _) <| ((Layout.shared ..).pure_const 1).congr ?_
  simp [shared]
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs <| Set.mem_range_self  k
  let := Fintype.ofFinite J
  have  := Nonempty.map j inferInstance
  have hf : ((Layout.shared ..).prod <| Layout.shared g X).Local (Layout.shared g X)
      _ := fun _ _ _ e k t => e.1 (j k) <| t.trans (hj k).symm
  change (Layout.shared ..).Res ..
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf <| Layout.local_snd _ _, fun y => ?_⟩
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul fun z  => if z = y then (1 : K) else 0

lemma label_le_bits (f : I → S) [Nonempty X] [Nonempty Y] (h : bits X ≤ bits Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  have hf : (Layout.shared ..).Local (Layout.shared f Y) fun a i => e _ :=
    fun _ _ _ g i t => congrArg _ <| g i t
  change (Layout.shared ..).Res ..
  convert Layout.res_pull _ hf using 1
  ext; simp [shared]

lemma edge_label (a b : S) :
    (edge K a b X).obj = (label K (fun i : Bool => if i then b else a) X).obj := by
  refine (obj_eq.mpr <| .inl ⟨Equiv.boolArrowEquivProd X, ?_, ?_⟩).symm
  exact fun _ _ _ h => ⟨h false,h true⟩
  simp [shared, wire, eq_comm]

lemma edge_symm (a b : S) : (edge K a b X).obj = (edge K b a X).obj := by
  refine obj_eq.mpr <| .inl ⟨Equiv.prodComm .., fun _ _ _ h => ⟨h.2,h.1⟩, ?_⟩
  simp_all [wire, eq_comm]
end Raw
end

lemma bits_two : bits (Fin 2) = 1 := by norm_num [bits]

namespace Price
variable [Finite I] [Finite J] [Finite X] (p : Price K S)
lemma width_mono {f : I → S} {g : J → S} (h : Set.range f ⊆ Set.range g) : p.width f ≤ p.width g :=
  p.res <| Raw.label_drop _ h
lemma d_width g (i j : I) : p.d (g i) (g j) ≤ p.width g := by
  rw [d,Raw.edge_label]
  apply p.width_mono
  grind

lemma d_symm a b : p.d a b = p.d b a := by rw [d,d,Raw.edge_symm]

/-- Width is the price per bit for an arbitrary shared label. -/
lemma label [Nonempty X] (g : I → S) : p (Raw.label K g X).obj = p.width g * bits X := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt <| p.width g / |p _ - p.width g * bits X|
  rw [div_lt_iff₀ <| abs_pos.mpr <| sub_ne_zero.mpr hx, ← abs_of_nonneg <| Nat.cast_nonneg (α := ℝ)
    n, ← abs_mul] at hn
  let m := ⌊n * bits X⌋₊
  have lo : m ≤ n * bits X := Nat.floor_le <| mul_nonneg (Nat.cast_nonneg _) <| bits_nonneg _
  have hi : n * bits X ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * p.width g ≤ n * p (Raw.label K g X).obj
  rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
  apply p.res
  simp_all [bits_fun, bits_two, Raw.label_le_bits]
  have h2 : n * p (Raw.label K g X).obj ≤ ↑(m + 1) * p.width g
  rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
  apply p.res
  simp_all [bits_fun, bits_two, Raw.label_le_bits]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith  [h1, h2, mul_le_mul_of_nonneg_right lo <| p.width_nonneg g,
    mul_le_mul_of_nonneg_right hi <| p.width_nonneg g]

lemma edge [Nonempty X] a b : p (Raw.edge K a b X).obj = p.d a b * bits X := by
  rw [d,Raw.edge_label,Raw.edge_label,p.label]
  rfl
end Price

/-! ### Shared selection -/

/-- Supply a sum by a common source and a shared label. -/
lemma Raw.select [Finite I] [Finite X] [Fintype J] [Nonempty J]
    (g : I → S) (r : Raw ..) (hr : r.lay.supp ⊆ Set.range g)
    L (hL : L.supp ⊆ Set.range g)
    (u : J → X → K) (hu : ∀ j, r.obj.Res (Raw.of L <| u j).obj) :
    (r.obj * (Raw.label K g J).obj).Res (Raw.of L <| ∑ j, u j).obj := by
  let s := (Set.finite_range g).toFinset
  have e : s = Set.range g := Set.Finite.coe_toFinset _
  apply ((Obj.Res.refl _).mul <| Raw.label_drop _ (by simp [e] : Set.range (fun i : s => (i : S)) ⊆
    Set.range g)).trans
  rw [← Raw.prod_obj, show ∑ j, u j = fun x => ∑ j, u j x by ext; simp]
  exact Layout.res_sum_shared s (hr.trans <| le_of_eq e.symm) (hL.trans <| le_of_eq e.symm)
    fun j => Obj.res_obj.mp <| hu j

lemma Raw.format [Finite I] (g : I → S) (r : Raw ..) [Nonempty r.X]
    (hr : r.lay.supp ⊆ Set.range g) : (label K g r.X).obj.Res r.obj := by
  let := Fintype.ofFinite r.X
  let u x y := (if y = x then 1 else 0) * r.val x
  have h x : (Raw.one ..).obj.Res (Raw.of r.lay <| u x).obj :=
    Obj.Res.pure one_ne_zero <| (Layout.pure_eq r.lay.local_id
      <| r.lay.local_const _ x).mul <| r.lay.pure_const _
  simpa  [(by ext; simp [u] : ∑ x, u x = r.val)] using Raw.select g _ (by
      rintro _ ⟨x,y,n⟩
      exact (n trivial).elim) r.lay hr u h

lemma Price.cost [Finite I] (p : Price ..) (r : Raw K S) (g : I → S)
    (hr : r.lay.supp ⊆ Set.range g) : p r.obj ≤ p.width g * bits r.X := by
  by_cases z : r.obj = 0
  rw [z,p.zero]; exact mul_nonneg (p.width_nonneg g) <| bits_nonneg _
  obtain ⟨x,_⟩ := r.exists_ne z
  have : Nonempty r.X := .intro x
  rw [← p.label]
  exact p.res <| r.format g hr

/-! ### The power unit and comparison -/

def coin K S [Field K] [Finite S] : Obj K S := (Raw.label K id <| Fin 2).obj

section Compare
variable [Finite S]
lemma coin_ne : coin K S ≠ 0 := Raw.label_ne _ _ _
lemma coin_large x : ∀ᶠ n in atTop, (coin K S^n).Res x := by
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

lemma coin_unit : Tropical.IsPowerUnit Menu.R <| Menu.single (coin K S) coin_ne := by
  intro m
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun x : m => coin_large (x : Obj K S)).exists
  use n, Dominated.tx fun x hx => ⟨_,Set.pow_mem_pow <| Set.mem_singleton _,hn ⟨x,hx⟩⟩

lemma AsymptoticOrder.of_prices U V (hu : U.Finite) (hu' : Live U)
    (hv : V.Finite) (hv' : Live V) (h : ∀ (p : Price K S) x, x ∈ U → ∃ y ∈ V, p x ≤ p y) :
    AsymptoticOrder U V :=
  Menu.compare_of_unit coin_ne coin_unit (m := .mk U hu hu') (n := .mk V hv hv')
    fun p => p.pay_le_pay.mpr <| h p

/-- Tropical comparison for a single purchase. -/
lemma buy_of_prices [Nonempty S] x V
    (hV : V.Finite) (hl : Live V) (h : ∀ p : Price K S, ∃ y ∈ V, p x ≤ p y) :
    AsymptoticSpan x V := by
  by_cases hx : x = 0
  exact hx.symm ▸ AsymptoticSpan.zero _
  exact (AsymptoticOrder.of_prices _ V (Set.finite_singleton _) (.singleton hx) hV hl
    <| by rintro p _ rfl; exact h p).buy rfl
end Compare

/-! ### Sharp shared-label summation -/

section Sum
variable [Finite I] [Finite X] [Fintype J] [Nonempty J]
/-- A sum is transactionally attainable, paying a shared label. -/
lemma tx_sum L (t : J → X → K) (g : I → S) (h : L.supp ⊆ Set.range g)
    V (hl : Live V) (hV : ∀ j, (Raw.of L <| t j).obj * (Raw.label K g J).obj ∈ V) :
    AsymptoticOrder {(Raw.of L <| ∑ j, t j).obj} V := by
  apply tx_of_exact hl
  intro ε he
  obtain ⟨n,hn,hcard⟩ := ((eventually_gt_atTop 0).and <| eventually_bits_types J he).exists
  let w (f : Fin n → J) := tpi fun i => t <| f i
  have eq f : (Raw.of _ <| w f).obj = ∏ i, (Raw.of ..).obj :=
    Raw.pi_obj fun i => Raw.of L _
  use n, hn, (Raw.of L <| ∑ j, t j).power n, Raw.power_obj .., J → Fin (n+1), inferInstance,
    inferInstance, hcard, fun a => ∑ f, if wordType f = a then w f else 0
  constructor
  simp [Fintype.prod_sum, Finset.sum_apply, Finset.sum_comm, w, ite_apply]
  intro a
  obtain ⟨f,hf⟩ : ∃ f , ∀ b, wordType b = a → wordType f = a
  by_cases k : ∃ f , wordType f = a
  exact ⟨_,fun _ _ => k.choose_spec⟩
  use Classical.ofNonempty, fun _ q => (k ⟨_,q⟩).elim
  have hs := (L.supp_pow n).trans h
  refine ⟨_,?_,Raw.select g (Raw.of (L.pow n) <| w f) hs _ hs _ fun b => ?_⟩
  rw [eq, ← Raw.label_pow]
  exact Set.mem_pow_iff_prod.mpr
    ⟨fun i => (Raw.of L <| t <| f i).obj * (Raw.label ..).obj, fun i => hV _,
      by simp [Finset.prod_mul_distrib]⟩
  split
  next hb =>
    obtain ⟨e,he⟩ := perm_of_wordType_eq <| (hf b hb).trans hb.symm
    rw [eq,eq,Fintype.prod_equiv e _ (fun i => (Raw.of L <| t <| b i).obj)
      fun i => by simp  [he]]
  next =>
    rw [Raw.obj_zero (r := Raw.of _ 0).mpr rfl]
    exact Obj.Res.zero _

namespace Price
variable (p : Price K S)
lemma sum_hit L (t : J → X → K) (g : I → S) (h : L.supp ⊆ Set.range g)
    (z : (Raw.of L <| ∑ j, t j).obj ≠ 0) :
    ∃ j, (Raw.of L <| t j).obj ≠ 0 ∧
      p (Raw.of L <| ∑ j, t j).obj ≤ p (Raw.of L <| t j).obj + p.width g * bits J := by
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero <| Raw.obj_ne.mp z
  let y j := (Raw.of L <| t j).obj * (Raw.label K g J).obj
  let V : Menu .. := ⟨_, Set.finite_range _,
    y i, Set.mem_range_self _, mul_ne_zero (Raw.obj_ne.mpr hi) <| Raw.label_ne _ _ _⟩
  obtain ⟨_,⟨j,rfl⟩,hz,e⟩ := p.pay_achieve V
  obtain ⟨_,hx,k⟩ := p.tx V.finite V.live <| tx_sum L t g h _ V.live fun _ => Set.mem_range_self _
  rw [← p.label]
  use j, (mul_ne_zero_iff.mp hz).1, k.trans <| (p.le_pay hx).trans <| e.le.trans <| p.mul_le ..

lemma summation L (t : J → X → K) (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p (Raw.of L <| ∑ j, t j).obj ≤ p (Raw.of L <| t j).obj + p.width g * bits J := by
  by_cases z : (Raw.of L <| ∑ j, t j).obj = 0
  rw [z,p.zero]
  use Classical.ofNonempty, add_nonneg (p.nonneg _) <| mul_nonneg (p.width_nonneg _) <| bits_nonneg
    _
  obtain ⟨_,_,b⟩ := p.sum_hit L t g h z
  exact .intro _ b

lemma add_le L (t u : X → K) (g : I → S) (h : L.supp ⊆ Set.range g) :
    p (Raw.of L <| t + u).obj ≤ max (p (Raw.of L t).obj) (p (Raw.of L u).obj) + p.width g := by
  obtain ⟨j,b⟩ := p.summation L (fun b : Bool => if b then t else u) g h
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
variable (p : Price K S)
/-- Convert from bits to natural logarithms, pricing the zero tensor at bottom. -/
def logVal (x : Obj K S) : WithBot ℝ :=
  if x = 0 then ⊥ else ↑(p x * Real.log 2)
lemma logVal_res {x y } (h : x.Res y) : p.logVal y ≤ p.logVal x := by
  by_cases z : y = 0
  simp [logVal, z]
  rw [logVal, logVal, ite_eq_right z, ite_eq_right <| h.ne z, WithBot.coe_le_coe]
  apply mul_le_mul_of_nonneg_right <| p.res h
  positivity

def flex : FlexPrice S <| trivAV K := ⟨fun L T => p.logVal (Raw.of L T).obj,
    trivAV_ultra _,
    by
        intro X _ L T
        simp only [logVal, Raw.obj_zero]
        split <;> simp_all only [WithBot.coe_ne_bot, iff_self],
    by
        intro X Y _ _ L M T U
        rw [Raw.prod_obj (Raw.of ..) <| Raw.of ..]
        generalize (Raw.of L T).obj = x, (Raw.of M U).obj = y
        rcases eq_or_ne x 0  <;> rcases eq_or_ne y 0 
        all_goals simp [logVal, *, mul_eq_zero, p.mul, add_mul],
    by
        intro X _ L c T
        rcases eq_or_ne c 0 with rfl | h
        rw [zero_smul, Raw.obj_zero.mpr rfl]
        simp [logVal]
        have le U (a : K) : p.logVal (Raw.of L <| a • U).obj ≤ p.logVal (Raw.of L U).obj
        rw [show a • U = fun x => U x * a from funext fun x => mul_comm ..]
        exact p.logVal_res <| Obj.res_obj.mpr <| Layout.res_mul U <| L.pure_const a
        rw [trivAV_eq_one h, logBot_one, zero_add]
        apply (le ..).antisymm
        simpa [inv_smul_smul₀ h] using le (c • T) c⁻¹,
    by
        intro X Y _ _ L M T U f hf _ h
        exact p.logVal_res <| Obj.res_obj.mpr <| (L.res_iff M ..).mpr ⟨f,hf,h⟩⟩

lemma pure_cost (r : Raw ..) (h : r.lay.Pure r.val) : p r.obj = 0 :=
  le_antisymm ((p.res <| Obj.Res.pure one_ne_zero h).trans p.one.le) <| p.nonneg _
lemma colocate (x : Obj K S') a : p (Obj.map (fun _ => a) x) = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact p.pure_cost _ <| Layout.At.pure 
    fun _ _ e => congrArg r.val <| r.lay.separate fun i => e i rfl

def overhead (s : Finset S) := p.width (Subtype.val : s → S)
lemma overhead_pair [DecidableEq S] a b : p.overhead {a,b} = p.d a b := by
  rw [d, Raw.edge_label]
  apply le_antisymm <;> apply p.width_mono <;> simp [Set.subset_def, eq_comm]

lemma val_of_ne [Finite X] L (T : X → K)
    (nz : (Raw.of L T).obj ≠ 0) :
    p.flex.val L T = ↑(p (Raw.of L T).obj * Real.log 2) := ite_eq_right nz

lemma crude s : p.flex.Crude s := by
  use p.overhead s, p.width_nonneg _
  intro Y J _ _ L hL t b h
  rcases isEmpty_or_nonempty J 
  simp
  by_cases z : (Raw.of L <| ∑ j, t j).obj = 0
  rw [show ∑ j, t j = 0 from Raw.obj_zero.mp z, p.flex.val_zero]
  exact bot_le
  obtain ⟨j,hj,k⟩ := p.sum_hit L t Subtype.val (fun _ hx => .intro ⟨_,hL hx⟩ rfl) z
  apply le_trans _ <| add_le_add_left (h j) _
  rw [p.val_of_ne _ _ z, p.val_of_ne _ _ hj, ← WithBot.coe_add, WithBot.coe_le_coe]
  have hb := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ Real.log 2)
  rwa [add_mul, mul_assoc, bits_eq, Real.logb,
    div_mul_cancel₀ _ (Real.log_pos <| by norm_num).ne'] at hb

/-- The general price associated to an arithmetic tensor price. -/
def asPrice : ExtendedRiemannHypothesis.Price p.overhead <| trivAV K where
  toFlexPrice := p.flex
  width_nonneg s _ := p.width_nonneg _
  width_singleton a := by
    apply p.pure_cost
    apply Layout.At.pure 
    intro x y h
    rw [funext fun i => h i (Finset.mem_singleton.mp i.property).symm]
  direct := by
    intro X I _ _ s L T hs hL h
    have shval J [Fintype J] [Nonempty J] :
        p.flex.val _ (shared s J K) =
          ↑(p.overhead s * Real.log (Fintype.card J))
    rw [p.val_of_ne _ _ <| Raw.label_ne K _ J, p.label, bits_eq, Real.logb, mul_assoc,
      div_mul_cancel₀ _ (Real.log_pos <| by norm_num).ne']
    rfl
    exact le_antisymm
      ((p.crude s).fold_of_shared hs (p.width_nonneg _) (fun J _ _ => (shval J).le) hL T)
      <| p.flex.le_block_of_shared hs (p.width_nonneg _) (fun J _ _ => (shval J).ge) hL h

/-- Integral crossing identities work in every characteristic. -/
lemma wirelaws : WireLaws p.d := by
  simpa  [p.overhead_pair] using price_laws p.asPrice

/-! ### Motion and compactness -/

lemma real_map (r : Raw ..) (f : S' → S) :
    p.asPrice.real (r.lay.map f) r.val = p (Obj.map f r.obj) * Real.log 2 := by
  by_cases h : r.val = 0
  rw [h, p.asPrice.real_zero, Raw.obj_zero.mpr h, map_zero, p.zero, zero_mul]
  rw [← WithBot.coe_eq_coe, ← p.asPrice.val_eq_real _ h]
  exact p.val_of_ne _ _ <| Raw.obj_ne.mpr h

/-- The general movement bound in bits, with a common bound on leg size. -/
lemma ship (r : Raw ..) (s : Finset S') (hs : r.lay.supp ⊆ s) f g
    A (ha : ∀ i ∈ s, Nat.card (r.lay.Leg i) ≤ Nat.card A) :
    p (Obj.map f r.obj) ≤ p (Obj.map g r.obj) + (∑ i ∈ s, p.d (f i) (g i)) * bits A := by
  have h := (abs_sub_le_iff.mp <| p.asPrice.move_on r.lay r.val f g s
    fun i hi hn => (hn <| hs hi).elim).1
  rw [p.real_map, p.real_map] at h
  have hp : 0 < Real.log 2
  apply Real.log_pos
  norm_num
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, add_comm, ← sub_le_iff_le_add, mul_assoc _,
    bits, Real.logb, div_mul_cancel₀ _ hp.ne', Finset.sum_mul]
  refine h.trans <| Finset.sum_le_sum fun i hi => ?_
  rw [p.overhead_pair]
  apply mul_le_mul_of_nonneg_left _ <| p.d_nonneg ..
  rcases isEmpty_or_nonempty <| r.lay.Leg i 
  simp
  exact Real.log_natCast_nonneg _
  apply Real.log_le_log <| Nat.cast_pos.mpr Nat.card_pos
  exact_mod_cast ha i hi

lemma move (r : Raw ..) (s : Finset S') (hs : r.lay.supp ⊆ s) f g :
    p (Obj.map f r.obj) ≤ p (Obj.map g r.obj) + (∑ i ∈ s, p.d (f i) (g i)) * bits r.X :=
  p.ship r s hs f g r.X fun i _ => Nat.card_le_card_of_surjective _ <| r.lay.coord_surjective i

lemma width_star [Fintype I] (g : I → S) a : p.width g ≤ ∑ i, p.d a (g i) := by
  let r := Raw.label K (@id I) <| Fin 2
  have b i (_ : i ∈ Finset.univ)  := by
    apply Nat.card_le_card_of_surjective fun x  => r.lay.coord i fun _ => x
    intro y
    obtain ⟨z, rfl⟩ := r.lay.coord_surjective i y
    use z i, (r.lay.coord_eq_iff ..).mpr fun j => congrArg z
  have h := p.ship r _ (by simp) g (fun _ => a) _ b
  rw [p.colocate, zero_add, bits_two, mul_one, ← Raw.map_obj, Raw.map_label] at h
  exact h.trans_eq <| Finset.sum_congr rfl fun _ _ => p.d_symm ..

lemma empty_sites [IsEmpty S] x : p x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  rw [z,p.zero]
  obtain ⟨i,_⟩ := r.exists_ne z
  exact p.pure_cost r <| (r.lay.pure_const <| r.val i).congr fun _ =>
    congrArg r.val <| r.lay.separate <| by simp

lemma bound (D : S → S → ℝ) x :
    ∃ (M : ℝ) (s : Finset S), ∀ p : Price K S,
      (∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ D a b) → p x ≤ M := by
  rcases isEmpty_or_nonempty S with e | ⟨⟨a⟩⟩
  use 0, ∅, fun p _ => (p.empty_sites _).le
  obtain ⟨r,rfl⟩ := x.exists_rep
  let s := r.lay.finite_supp.toFinset
  use (∑ i ∈ s, D i a) * bits r.X, insert a s
  intro p h
  have k := p.move r s (by simp [s]) id fun _ => a
  rw [Obj.map_id,p.colocate,zero_add] at k
  exact k.trans <| mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun _ hi => by
    apply h _ <| Finset.mem_insert_of_mem hi
    simp)
    <| bits_nonneg _

lemma compact (D : S → S → ℝ) : IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b} := by
  apply compact_of
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a =>
    isClosed_iInter fun b => isClosed_le (continuous_d ..) continuous_const
  intro x
  obtain ⟨_,_,h⟩ := bound D x
  exact ⟨_,fun p hp => h p fun a _ b _ => hp ..⟩

lemma ultralimit {A : Type*} (D : S → S → ℝ) (f : A → Price K S) (l : Ultrafilter A)
    (h : ∀ a b, ∀ᶠ i in (l : Filter A), (f i).d a b ≤ D a b) :
    ∃ p, Tendsto f (l : Filter A) (𝓝 p) := by
  have lim (x) : ∃ v, Tendsto (fun i => f i x) (l : Filter A) (𝓝 v) := by
    obtain ⟨M,s,hM⟩ := bound D x
    have ev : ∀ᶠ i in (l : Filter A), ∀ a ∈ s, ∀ b ∈ s, (f i).d a b ≤ D a b :=
      (eventually_all_finset _).mpr (fun a _ =>
        (eventually_all_finset _).mpr (fun b _ => h a b))
    obtain ⟨v,_,k⟩ := isCompact_Icc.ultrafilter_le_nhds
      (s := Set.Icc 0 M) (l.map (fun i => f i x))
      (le_principal_iff.mpr (ev.mono (fun i hi => ⟨(f i).nonneg _,hM _ hi⟩)))
    exact ⟨_,k⟩
  choose v hv using lim
  have t : Tendsto (fun i => (f i : Obj K S → ℝ)) (l : Filter A) (𝓝 v) := tendsto_pi_nhds.mpr hv
  exact ⟨⟨v,closed.mem_of_tendsto t (Eventually.of_forall (fun i => (f i).spec))⟩,
    tendsto_subtype_rng.mpr t⟩
end Price

lemma obj_motion [Fintype S] x :
    ∃ C , 0 ≤ C ∧ ∀ {T} (p : Price K T) (f g : S → T),
      p (Obj.map f x) ≤ p (Obj.map g x) + (∑ i, p.d (f i) (g i)) * C := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  use bits r.X, bits_nonneg _, fun p => by
    apply Price.move _ r
    simp
end

/-!
# Tensor restrictions by masks

In packet ticketing, the primitive restriction kernels may be required
to be zero-one masks. This makes each square packet an integer contraction.
-/

variable {K S X : Type} [Field K]
/-- Mask restriction, given by a pure integer 0/1 kernel. -/
def Mask (r s : Raw K S)  :=
  ∃ k : r.X × s.X → ℤ, (r.lay.prod s.lay).Pure k ∧
    (∀ p, k p = 0 ∨ k p = 1) ∧
    ∀ j, s.val j = ∑ᶠ i, r.val i * k (i,j)

lemma mask_basis r (hz : r.obj ≠ 0) [Finite X] (L : Layout S X) i :
    ∃ d : K, d ≠ 0 ∧ Mask r (Raw.of L fun j => if j = i then d else 0) := by
  let := Fintype.ofFinite r.X
  obtain ⟨x,z⟩ := r.exists_ne hz
  refine ⟨_,z,_,Layout.pure_eq (r.lay.prod L).local_id
    <| (r.lay.prod L).local_const _ (x,i),?_,?_⟩
  intro; split <;> simp
  simp [finsum_eq_sum_of_fintype, ite_and]

/-- A product of masked packets is itself a masked packet. -/
lemma mask_mul {a b r s : Raw K S} (h : Mask a r) (g : Mask b s) :
    Mask (a.prod b) <| r.prod s := by
  let := Fintype.ofFinite a.X
  let := Fintype.ofFinite b.X
  obtain ⟨i, hi, zi, ei⟩ := h
  obtain ⟨j, hj, zj, ej⟩ := g
  use fun x => i (x.1.1, x.2.1) * j (x.1.2, x.2.2), (hi.tmul hj).pull (M := (a.prod b).lay.prod
    (r.prod s).lay)
      (f := fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2))) fun _ _ _ h => .intro ⟨h.1.1,h.2.1⟩
        ⟨h.1.2,h.2.2⟩
  constructor
  rintro ⟨⟨u,v⟩,x,y⟩
  rcases zi (u,x) with h|h <;> rcases zj (v,y) with k|k <;> simp [h,k]
  rintro ⟨x,y⟩
  change r.val x * s.val y = ∑ᶠ u : a.X × b.X, a.val u.1 * b.val u.2 *
    (i _ * j _ : )
  rw [ei, ej, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp; ring

/-- All contractions of words in `V` by zero-one masks. -/
def MaskedPackets (V : Set <| Obj K S) : Alpha K S :=
  {p | ∃ a b , a.obj ∈ V ^ p.1 ∧ b.obj = p.2 ∧ Mask a b}

variable {V : Set (Obj K S)}
lemma masked_word {n } {x } (h : x ∈ Words (MaskedPackets V) n) :
    (n, x) ∈ MaskedPackets V := by
  refine word_induction h ?_ (fun _ _ _ e => e) ?_
  refine ⟨.one ..,_,by simp,rfl,_,Layout.pure_const .., fun _ => .inr rfl, ?_⟩
  simp [Raw.one,Raw.of,finsum_eq_sum_of_fintype]
  rintro m _ n _ ⟨a,b,ha,rfl,hb⟩ ⟨c,d,hc,rfl,hd⟩
  refine ⟨_,_, ?_,rfl,mask_mul hb hd⟩
  simpa [pow_add] using Set.mul_mem_mul ha hc

lemma masked_complete (hl : Live V) : Complete <| MaskedPackets V := by
  apply complete_of_basis
  intro m _ X _ L i
  obtain ⟨x,hx,z⟩ := hl.pow m
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨d,hd,k⟩ := mask_basis r z L i
  exact ⟨d,hd,r,_,hx,rfl,k⟩

variable [Finite S]
lemma rate_mask (hc : Complete <| MaskedPackets V) {m } (hm : 0 < m)
    (r s : Raw ..) (h : r.obj.Res s.obj) (hr : r.obj ∈ V ^ m) :
    Rate (MaskedPackets V) m s.obj 0 := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨k,hk,e⟩ := (Layout.res_iff ..).mp <| Obj.res_obj.mp h
  apply rate_of_exact hc hm
  intro ε he
  obtain ⟨n,hn,np⟩ := ((eventually_gt_atTop 0).and
    <| eventually_poly_le _
      <| show 0 < ε*m by positivity).exists
  obtain ⟨B,_,hB,c,k',sync,pure,zeroone⟩ := TensorHeight.mask_pow hk n
  let mask b (z : (Fin n → r.X) × (Fin n → s.X)) := k' b fun i => (z.1 i,z.2 i)
  have sync' x y : ∏ i, k _ = ∑ b, c b * mask b (x,y) :=
    sync _
  let t b y := ∑ x, tpow r.val n x * mask b (x,y)
  have sum y : tpow s.val n y = ∑ b, c b * t b y
  simp_rw [tpow_apply,e,Fintype.prod_sum, Finset.prod_mul_distrib, sync', Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [t, Finset.mul_sum,mul_left_comm]
  have masks b : (m*n, (Raw.of (s.lay.pow n) <| t b).obj) ∈ MaskedPackets V
  refine ⟨r.power n,_,?_,rfl,mask b,(pure b).pull fun _ _ _ h i => ⟨h.1 i,h.2 i⟩,
    fun _ => zeroone ..,?_⟩
  simpa only [Raw.power_obj, pow_mul] using Set.pow_mem_pow hr
  intro 
  rw [finsum_eq_sum_of_fintype]
  use n, hn
  rw [← Raw.power_obj]
  apply (Single.of_sum _ _ t c sum
    fun b => by
    apply Single.atom <| masks b
    positivity).mono Set.Subset.rfl
  rw [add_zero,Nat.cast_mul,← mul_assoc]
  rcases isEmpty_or_nonempty B 
  rw [bits_subsingleton]; positivity
  simpa [bits_le_iff] using le_trans (by exact_mod_cast hB) np

/-- Mask normal form. -/
lemma AsymptoticSpan.mask {x } (buy : AsymptoticSpan x V) (hl : Live V) :
    Rate (MaskedPackets V) 1 x 0 := by
  have hc := masked_complete hl
  apply (buy_iff.mp buy).substitute hc Nat.one_pos
  rintro m z ⟨y,hy,k⟩ hm
  obtain ⟨r,rfl⟩ := y.exists_rep
  obtain ⟨s,rfl⟩ := z.exists_rep
  exact rate_mask hc hm _ _ k hy
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
