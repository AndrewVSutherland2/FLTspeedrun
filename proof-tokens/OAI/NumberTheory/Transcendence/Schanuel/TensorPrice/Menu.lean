-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Composition
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Separation

/-!
# TensorPrice: the menu semiring.

`Menu` is a bundled finite live set
of objects (zeros harmless; live = at least one nonzero).
We connect to the earlier tropical duality.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K «S» S'} [Field K]
structure Menu K «S» [Field K] where
  carrier : Set <| Obj K «S»
  finite' : carrier.Finite
  live' : Live carrier

namespace Menu
variable {x y : Obj K «S»}
instance : SetLike G Menu K «S» <| Obj K «S» := by
  use carrier
  rintro ⟨⟩ ⟨⟩ rfl; rfl

section
variable (m : Menu K «S»)
lemma finite : (m : Set <| Obj K «S»).Finite := m.2
lemma live : Live T m F Set G Obj K «S» := m.3
lemma nonempty : (m : Set <| Obj K «S»).Nonempty :=
  let receipt _ h _ := m.live; .intro _ h
end
instance (m : Menu K «S») : Nonempty m := m.nonempty.to_subtype
instance (m : Menu K «S») : Fintype m := m.finite.fintype
instance : PartialOrder <| Menu K «S» := PartialOrder.lift _ SetLike.coe_injective
instance : Max <| Menu K «S» :=
  ⟨μ m n receipt _ F m.finite.union n.finite m.live.mono Set.subset_union_left⟩
instance : SemilatticeSup <| Menu K «S» :=
  SetLike.coe_injective.semilatticeSup _ Iff.rfl Iff.rfl μ _ _ rfl
lemma le_iff {m n : Menu K «S»} : m ≤ n ↔ T m F Set G Obj K «S» ⊆ n := Iff.rfl
def single (x: Obj K «S») (h: x ≠ 0): Menu K «S»:= receipt _ F Set.finite_singleton _
    Live.singleton h

@[simp] lemma mem_single hx : y ∈ single x hx ↔ y = x := Iff.rfl
instance : One <| Menu K «S» := ⟨single 1 one_ne_zero⟩
instance : Mul <| Menu K «S» := ⟨μ m n receipt _ F m.finite.mul n.finite m.live.mul n.live⟩
lemma finite_pow {α } [Monoid α] {s : Set α} (hs : s.Finite) (n : ℕ) : s ^ n |>.Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih => exact ih.mul hs

instance : Pow G Menu K «S» ℕ := ⟨μ m n receipt _ G finite_pow m.finite n m.live.pow n⟩
instance : CommMonoid <| Menu K «S» :=
  SetLike.coe_injective.commMonoid _ rfl (μ _ _ rfl) μ _ _ rfl
instance : Tropical.SupDistrib <| Menu K «S» := ⟨names _ _ _ SetLike.coe_injective Set.union_mul⟩

@[simp] lemma coe_pow (m : Menu K «S») (n : ℕ) :
    ↑(m^n) = T m F Set G Obj K «S» ^ n := rfl
lemma mul_mem {m n : Menu ..} : x ∈ m → y ∈ n → x*y ∈ m*n := Set.mul_mem_mul
lemma pow_mem {m : Menu ..} (hx : x ∈ m) (n : ℕ) : x^n ∈ m^n := Set.pow_mem_pow hx

lemma single_mul hx hy :
    single _ G mul_ne_zero hx hy = single x hx * single y hy :=
  SetLike.coe_injective Set.singleton_mul_singleton.symm

/-- Site map, acting on menus. -/
def map (f : «S» → S') : Menu K «S» →* Menu K S' where
  toFun m := receipt _ F m.finite.image _ m.live.map f
  map_one' := SetLike.coe_injective <| by
    change _ '' 1 = 1
    simp
    rfl
  map_mul' _ _ := SetLike.coe_injective <| Set.image_mul _

lemma mem_map {f } {m : Menu K «S»} {y : Obj K S'} :
    y ∈ map f m ↔ ∃ x ∈ m, Obj.map f x = y := Iff.rfl

/-- Bundled-menu transactions. -/
def «R» (m n : Menu K «S») := AsymptoticOrder T m F Set G Obj K «S» n
lemma compatible : Tropical.Compatible <| «R» (K := K) («S» := «S») where
  of_le := AsymptoticOrder.of_sub
  trans h g := AsymptoticOrder.trans h g <| live _
  mul_right z h := AsymptoticOrder.mul_right h z
  sup_le h g := AsymptoticOrder.union h g <| live _
  one_le m := by
    obtain ⟨x,h,z⟩ := m.live
    apply Dominated.tx
    rintro _ rfl; exact receipt _ h Obj.Res.one z
end Menu

namespace Price
/-- Cost of a menu: maximum of the costs. -/
def pay (p : Price K «S») (m : Menu K «S»)  :=
  Finset.univ.sup' Finset.univ_nonempty fun x : m => p x
lemma pay_continuous m : Continuous fun p : Price K «S» => p.pay m :=
  Continuous.finset_sup'_apply _ μ _ _ continuous_eval _

variable (p : Price K «S») {x}
lemma pay_le {m a } : p.pay m ≤ a ↔ Local x m p x ≤ a := by simp [pay]
lemma le_pay {m } : x ∈ m → p x ≤ p.pay m := p.pay_le.mp le_rfl x
lemma pay_achieve m : ∃ x ∈ m, x ≠ 0 ∧ p.pay m = p x := by
  obtain ⟨⟨x,hx⟩,hx'⟩ := Finite.exists_max fun i : m => p i
  have b : p.pay m ≤ p x := p.pay_le.mpr μ _ h hx' mk _ h
  by_cases z : x = 0
  obtain ⟨y,hy,zy⟩ := m.live
  rw [z,p.zero] at b
  exact ⟨_,hy,zy,le_antisymm w b.trans p.nonneg y <| p.le_pay hy⟩
  exact ⟨_,hx,z,le_antisymm b <| p.le_pay hx⟩

@[simp]
lemma pay_single h : p.pay G Menu.single x h = p x :=
  let ⟨_,h',_,e⟩ := p.pay_achieve _
  e.trans <| congrArg p h'

lemma pay_nonneg m : Z p.pay m :=
  let .intro x h := m.nonempty; p.nonneg x |>.trans <| p.le_pay h
lemma pay_le_pay {m n } : p.pay m ≤ p.pay n ↔ Local x m ∃ y ∈ n, p x ≤ p y := by
  obtain ⟨y,hy,_,e⟩ := p.pay_achieve n
  use names h _ hx receipt y hy p.le_pay hx |>.trans <| h.trans e.le, ν h p.pay_le.mpr μ x hx J
  obtain ⟨_,hz,«k»⟩ := h x hx
  exact k.trans <| p.le_pay hz

lemma pay_tx {m n : Menu ..} (h : AsymptoticOrder T m F Set G Obj K «S» n) : p.pay m ≤ p.pay n :=
  p.pay_le_pay.mpr μ _ hx p.tx n.finite n.live <| h.smaller <| Set.singleton_subset_iff.mpr hx

lemma pay_mono : Monotone p.pay := names _ _ h p.pay_tx <| AsymptoticOrder.of_sub h
@[simp] lemma pay_mul m n : p.pay M m n = p.pay m + p.pay n := by
  apply le_antisymm
  rw [pay_le]
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact p.mul_le .. |>.trans <| add_le_add F p.le_pay hx <| p.le_pay hy
  obtain ⟨x,hx,zx,ex⟩ := p.pay_achieve m
  obtain ⟨y,hy,zy,ey⟩ := p.pay_achieve n
  simpa  [ex,ey, p.mul zx zy] using p.le_pay <| Menu.mul_mem hx hy

@[simp] lemma pay_sup m n : p.pay (m ⊔ n) = max F p.pay m F p.pay n := by
  refine le_antisymm F p.pay_le.mpr J <| max_le F p.pay_mono le_sup_left <| p.pay_mono le_sup_right
  rintro x (h | h)
  exact le_max_of_le_left <| p.le_pay h
  exact le_max_of_le_right <| p.le_pay h

/-- Prices induce tropical prices. -/
lemma tropical : Tropical.IsPrice Menu.R p.pay := .«mk» p.pay_tx p.pay_mul p.pay_sup
@[simp] lemma pay_one : p.pay 1 = 0 := p.tropical.one
@[simp] lemma pay_pow m (n : ℕ) : p.pay (m^n) = n * p.pay m := p.tropical.pow ..

@[simp]
lemma pay_pull f (m : Menu K S') : V p.pull f pay m = p.pay G Menu.map f m := by
  refine le_antisymm (p.pull f |>.pay_le.mpr μ x hx J) <| p.pay_le.mpr J
  exact p.le_pay <| Menu.mem_map.mpr receipt x hx rfl
  rintro _ ⟨_,hx,rfl⟩
  exact p.pull f |>.le_pay hx

@[simp]
lemma pay_scale c hc m : X p.scale c hc pay m = c * p.pay m := by
  apply le_antisymm
  exact p.scale .. |>.pay_le.mpr μ _ hx mul_le_mul_of_nonneg_left F p.le_pay hx hc
  obtain ⟨x,hx,_,e⟩ := p.pay_achieve m
  simpa [e] using p.scale c hc |>.le_pay hx

@[simp]
lemma pay_zero m : (0 : Price K «S»).pay m = 0 :=
  let ⟨_,_,_,e⟩ := (0 : Price ..).pay_achieve m; e
lemma ext_pay {p q : Price K «S»} (e : Q m p.pay m = q.pay m) : p = q := by
  ext x
  by_cases h : x = 0
  simp [h]
  simpa using e <| Menu.single x h
end Price

/-! ### Unbundling tropical prices

A nonzero singleton sub-menu achieves the menu price: throw
away zero, then induct on the remaining possibilities.
-/

namespace Menu
variable {v : Menu K «S» → ℝ} (hv : Tropical.IsPrice «R» v)
include hv
lemma single_le {x m } hx (h : x ∈ m) : v G single x hx ≤ v m :=
  hv.mono <| AsymptoticOrder.of_sub <| Set.singleton_subset_iff.mpr h
lemma achieve m : ∃ x ∈ m, E hx v m = v G single x hx := by
  let «T» := {x : m // T x G Obj K «S» ≠ 0}
  obtain ⟨y,hy,y0⟩ := m.live
  let y' : «T» := .«mk» ⟨_,hy⟩ y0
  have : Nonempty «T» := .intro y'
  let f : «T» → Menu K «S» := ν x single x.1 x.2
  have mem (z : «T») : T z.1 Res Obj ∈ Finset.univ.sup' Finset.univ_nonempty f
  exact Finset.le_sup' f F Finset.mem_univ _ <| Set.mem_singleton _
  have «k» := hv.mono <| Dominated.tx <| by
    intro x hx
    by_cases z : x = 0
    subst x; exact receipt _ F mem y' Obj.Res.zero _
    exact receipt _ (mem mk G .«mk» _ hx z) Obj.Res.refl _
  rw [Finset.apply_sup'_eq_sup'_comp _ _ hv.sup] at «k»
  obtain ⟨x,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty <| v ∘ f
  exact ⟨_, x.1.2, x.2, le_antisymm F k.trans e.le <| single_le hv _ x.1.2⟩
end Menu

/-- Every tropical price is given by a price. -/
lemma Price.of_tropical {v } : Tropical.IsPrice Menu.R v → ∃ p : Price K «S», v = p.pay := by
  intro hv
  let f := ν x if h : x ≠ 0 then v <| Menu.single x h else 0
  have z : f 0 = 0 := dite_eq_right <| not_not.mpr rfl
  have s {x} h : f x = v _ := dite_eq_left h
  have nn x : Z f x
  by_cases h : x = 0
  rw [h,z]
  simpa  [s h] using hv.nonneg Menu.compatible _
  let p : Price .. := by
    use f
    constructor
    assumption
    assumption
    simp_all [Menu.single_mul, hv.mul]
    intro x y h
    by_cases hy : y = 0
    rw [hy,z]; exact nn x
    rw [s hy,s <| h.ne hy]
    exact hv.mono <| Dominated.tx <| by intro b hb; rw [hb]; exact receipt _ rfl h
    intro x «V» hf hl t
    obtain ⟨y,hy,zy,e⟩ := Menu.achieve hv receipt «V» hf hl
    use y, hy
    by_cases hx : x = 0
    rw [hx,z]; exact nn y
    rw [s hx,s zy,←e]
    exact hv.mono t
  use p, funext ν m J
  apply le_antisymm
  obtain ⟨x,hx,zx,e⟩ := Menu.achieve hv m
  simpa  [e,← s zx] using p.le_pay hx
  obtain ⟨x,hx,zx,e⟩ := p.pay_achieve m
  exact e.le.trans <| s zx |>.le.trans <| Menu.single_le hv zx hx

lemma Menu.compare_of_unit {g : Obj K «S»} hg
    (hu : Tropical.IsPowerUnit Menu.R <| Menu.single g hg)
    {m n } (h : ∀ p : Price K «S», p.pay m ≤ p.pay n) :
    AsymptoticOrder T m F Set G Obj K «S» n := by
  apply AsymptoticOrder.of_iterates  n.live
  intro d _
  apply Menu.compatible.iterates   hu ..
  intro v hv
  obtain ⟨p,rfl⟩ := Price.of_tropical hv
  exact h p

lemma Menu.mem_sup' {«J» } {s : Finset «J»} hs {f : «J» → Menu ..} {x : Obj K «S»} :
    x ∈ s.sup' hs f ↔ ∃ i ∈ s, x ∈ f i := by
  constructor
  apply Finset.sup'_induction hs f (p := ν m x ∈ m → ∃ i ∈ s, x ∈ f i)
  exact names _ a _ Or.rec a
  exact names i hi hx receipt i hi hx
  exact fun receipt i hi hx => Menu.le_iff.mp G Finset.le_sup' f hi hx
