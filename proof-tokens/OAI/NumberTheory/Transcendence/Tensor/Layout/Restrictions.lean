-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Price
noncomputable section
/-! # Layout operations, locality and product decomposition -/

namespace OAI.NumberTheory.Transcendence.Tensor.Layout
section
variable {«S» S' S'' «X» Y «Z» I K : Type}
variable {A : I → Type}
variable (L : Layout «S» «X») («M» : Layout «S» Y) (N : Layout «S» «Z») (D : Q i Layout «S» F A i)
/-! ## Supports -/

theorem supp_atom (s : «S») «X» : X atom s «X» supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  exact (Classical.not_imp.mp <| mt (rel_atom ..).mpr h).1

theorem supp_prod : V L.prod «M» supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1 : L.rel s x.1 y.1
  exact Or.inr ⟨x.2, y.2, (h ⟨h1,·⟩)⟩
  exact Or.inl receipt x.1 y.1 h1

theorem supp_pi : V pi D supp ⊆ ⋃ i, V D i supp := by
  rintro s ⟨x,y,h⟩
  obtain ⟨i,hi⟩ := not_forall.mp <| mt (rel_pi ..).mpr h
  exact Set.mem_iUnion.mpr ⟨i, _, _, hi⟩

theorem supp_pow n : V L.pow n supp ⊆ L.supp :=
  supp_pi _ |>.trans <| Set.iUnion_subset k Set.Subset.rfl

@[simp]
theorem supp_comap (e : Y ≃ «X») : V L.comap e supp = L.supp := by
  ext
  use fun receipt x y h => receipt _ _ h, fun receipt x y h => by
    use e.symm x, e.symm y
    simpa

section
variable (f : «S» → S')
@[simp]
theorem supp_map : V L.map f supp = f '' L.supp := by
  ext
  simp only [supp, Set.mem_ofPred_eq, rel_map, not_forall, Set.mem_image]
  grind

theorem finite_supp [Finite «X»] : L.supp.Finite :=
  Set.finite_univ.of_injOn (μ _ _ Set.mem_univ _) (by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x (if · = s then x else y)
  exact h <| L.trans (L.symm <| by simpa using hz s) <| by rw [e]; simpa [Ne.symm hne] using hz t :
      Set.InjOn L.rel L.supp)

/-! ## Map identities -/

@[simp] theorem map_id : L.map id = L := by
  ext
  simp

theorem map_comp f (g : S' → S'') : L.map (g ∘ f) = V L.map f map g := by
  ext
  use fun h t ht «u» hu => h «u» <| congrArg g hu |>.trans ht, names h «u» hu h _ hu «u» rfl

@[simp]
theorem map_atom s «X» (f : «S» → S') : X atom s «X» map f = atom F f s «X» := by
  ext
  use μ h e h s e.symm rfl, fun h «u» e e' => h <| e.symm.trans <| congrArg f e'

@[simp]
theorem map_prod : V L.prod «M» map f = V L.map f prod F M.map f := by
  ext
  use ν h ⟨μ t e h t e |>.1, μ t e h t e |>.2⟩, names h t e mk G h.1 t e h.2 t e

@[simp]
theorem map_pi : V pi D map f = pi ν i D i |>.map f := by
  ext
  use fun h i t e => h t e i, fun h t e i => h i t e

@[simp]
theorem map_comap (e : Y ≃ «X») : V L.comap e map f = V L.map f comap e := by
  ext; exact Iff.rfl
end

theorem map_congr {f g : «S» → S'} : Set.EqOn f g L.supp → L.map f = L.map g := by
  intro h
  ext
  apply forall_congr'
  intro t
  by_cases ht : t ∈ L.supp
  rw [h ht]
  simp [L.rel_of_notMem ht]

/-! ## Local maps -/

theorem local_id : L.Local L id := names _ _ _ id
theorem local_const y : L.Local «M» k y := fun s _ _ _ => M.refl ..
theorem local_fst : L.prod «M» |>.«Local» L Prod.fst := fun _ _ _ h => h.1
theorem local_snd : L.prod «M» |>.«Local» «M» Prod.snd := fun _ _ _ h => h.2

theorem local_comap (e : Y ≃ «X») : L.comap e |>.«Local» L e := names _ _ _ id

theorem at_atom (s : «S») (f : «X» → Y) : atom s «X» |>.At s f := names _ _ e congrArg f <| e rfl

section
variable {L «M» N D}
section
variable {s } {f }
theorem At.local_atom (h : L.At s f) : L.Local G atom s Y f :=
  (by
    constructor
    exact fun h x y e => h s e rfl
    rintro h _ _ _ e rfl
    exact h _ _ e : L.Local G atom s Y f ↔ L.At s f).mpr h
theorem Local.comp {g f } : M.Local N g → L.Local «M» f → L.Local N (g <| f ·) :=
  fun hg hf s _ _ e => hg s <| hf s e

theorem At.then_apply (hf : L.At s f) (g : Y → «Z») :
    L.At s (g <| f ·) := names _ _ e congrArg g <| hf _ _ e
end
theorem Local.prod {f g } : L.Local «M» f → L.Local N g → L.Local F M.prod N ν x (f x, g x) :=
  fun hf hg s _ _ e => mk G hf s e hg s e
section
variable {f }
theorem local_pi (h : Q i L.Local F D i (f · i)) : L.Local F pi D f :=
  fun s _ _ e i => h i s e
theorem Local.map (h : L.Local «M» f) (g : «S» → S') :
    L.map g |>.«Local» F M.map g f := fun _ _ _ e s es => h s <| e s es
theorem At.map {s } {f : «X» → K} (h : L.At s f) (g : «S» → S') :
    L.map g |>.At F g s f := names _ _ e h _ _ <| e s rfl

/-- An injective local function also reflects agreement at each site. -/
theorem Local.rel_iff (h : L.Local «M» f) (hf : Function.Injective f) s x y :
    M.rel s F f x F f y ↔ L.rel s x y := by
  refine ⟨J, (h s ·)⟩
  intro e
  classical
  obtain ⟨z,hz⟩ := L.glue x (if · = s then x else y)
  have he : f z = f y
  apply M.separate
  intro t
  by_cases et : t = s
  subst t
  exact M.trans (h s <| by simpa using hz s) e
  apply h t
  simpa [et] using hz t
  grind [L.symm]
end

theorem Local.symm {e : «X» ≃ Y} : L.Local «M» e → M.Local L e.symm := by
  intro h
  intro
  simpa [← h.rel_iff e.injective]

theorem local_equiv_iff (e : «X» ≃ Y) : L.Local «M» e ↔ L = M.comap e := by
  constructor
  intro h
  ext s x y
  exact h.rel_iff e.injective .. |>.symm
  simp_all [M.local_comap]
end

/-! ## Decomposition into site indices -/

def setoid (s : «S») : Setoid «X» := mk _ L.equivalence s

/-- The actual index at one site: quotient by agreement there. -/
abbrev Leg s := Quotient <| L.setoid s
def coord s (x : «X») : L.Leg s := Quotient.mk _ x

@[simp]
theorem coord_eq_iff s x y : L.coord s x = L.coord s y ↔ L.rel s x y :=
  mk Quotient.exact @Quotient.sound _ F L.setoid s x y
theorem coord_surjective s : Function.Surjective <| L.coord s := Quotient.mk_surjective
theorem at_coord s : L.At s <| L.coord s := μ x y L.coord_eq_iff .. |>.mpr

theorem coord_out s x : L.coord s x.out = x := Quotient.out_eq _
instance [Nonempty «X»] s : Nonempty <| L.Leg s := ⟨L.coord s <| Classical.arbitrary «X»⟩

variable [Nonempty «X»]
/-- Product decomposition, explicit when the format is nonempty. -/
def legEquiv :=
  by
  apply Equiv.ofBijective _
  constructor
  exact names x y e L.separate ν s L.coord_eq_iff .. |>.mp <| congrFun e s
  intro f
  obtain ⟨x,hx⟩ := L.glue F Classical.arbitrary «X» _
  use x, funext ν s (L.coord_eq_iff s .. |>.mpr <| hx s).trans <| L.coord_out ..

@[simp] theorem legEquiv_apply x s : L.legEquiv x s = L.coord s x := rfl

/-- Decomposition over a site subset containing the support. -/
def legEquivOn «B» (hB : L.supp ⊆ «B») : «X» ≃ ∀ s : «B», L.Leg s :=
  Equiv.ofBijective (μ x s L.coord ..) <| by
    classical
    constructor
    intro x y e
    apply L.separate
    intro s
    by_cases hs : s ∈ L.supp
    exact L.coord_eq_iff .. |>.mp <| congrFun e mk s hB hs
    exact L.rel_of_notMem hs ..
    intro f
    let g s  := if hs : s ∈ «B» then f ⟨s,hs⟩ else Classical.arbitrary _
    obtain ⟨x,e⟩ := L.legEquiv.surjective g
    use x, funext ν s by simpa [g] using congrFun e s.val

theorem local_legEquiv : L.Local (pi (atom · _)) L.legEquiv :=
  local_pi (L.at_coord · |>.local_atom)
end

/-!
# Restrictions

Pure tensors are closed under local pullback, pointwise multiplication, and
contraction (summing out variables of a product layout). These give a
calculus of restrictions on finite formats.
-/

variable {«S» S' «X» Y «Z» X' Y' I K K' : Type}
variable {L : Layout «S» «X»} {«M» : Layout «S» Y} {N : Layout «S» «Z»}
variable {«T» T' : «X» → K} {U : Y → K} {«V» : «Z» → K}
section Monoid
variable [CommMonoid K]
theorem Pure.congr (h : L.Pure «T») (e : Q x «T» x = T' x) : L.Pure T' := funext e ▸ h
theorem pure_const (L : Layout «S» «X») (c : K) : L.Pure k c :=
  by
  use ∅, c, μ _ _ 1, fun _ _ _ _ => rfl
  simp
theorem At.pure {s } : L.At s «T» → L.Pure «T» := by
  intro h
  classical
  refine ⟨{s}, 1, μ i x if i = s then «T» x else 1, J, by simp⟩
  grind [At]

theorem Pure.mul : L.Pure «T» → L.Pure T' → L.Pure ν x «T» x * T' x := by
  intro h «k»
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := «k»
  use s ∪ t, c * d, μ i x (if i ∈ s then f i x else 1) * if i ∈ t then g i x else 1
  constructor
  intro i x y e
  dsimp
  rw [hf i x y e, hg i x y e]
  intro
  dsimp
  rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib]
  simp

theorem pure_prod {«J» s } {«T» : «J» → «X» → K}
    (h : Local i s L.Pure <| «T» i) : L.Pure (∏ i ∈ s, «T» i ·) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const 1
  | insert i s his ih =>
    simp  [Finset.prod_insert his]
    exact (h i <| by simp).mul <| ih μ j hj h j <| Finset.mem_insert_of_mem hj

theorem Pure.pull {f } : L.Pure «T» → M.Local L f → M.Pure («T» <| f ·) := by
  rintro ⟨s,c,g,hg,e⟩ hf
  use s, c, μ i y g i <| f y, fun i _ _ e => F hg i _ _ <| hf i e, ν y e _

section
variable (h : L.Pure «T»)
include h
theorem Pure.tmul («k» : M.Pure U) : L.prod «M» |>.Pure <| tmul «T» U :=
  V h.pull F L.local_fst «M» mul <| k.pull <| L.local_snd «M»

theorem Pure.map (f : «S» → S') : L.map f |>.Pure «T» := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact funext e ▸ (pure_const ..).mul <| pure_prod μ i _ hg i |>.map f |>.pure
end

theorem Pure.hom [CommMonoid K'] {«F» } [FunLike «F» ..] [MonoidHomClass «F» K K']
    (h : L.Pure «T») (f : «F») : L.Pure (f <| «T» ·) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  use s, f c, μ i x f <| g i x, ν i hg i |>.then_apply f
  simp  [e, map_mul, _root_.map_prod]

section
variable (h : L.Pure «T») (s : Finset «S»)
include h
/-- Factor over any finite site set containing the support. -/
theorem Pure.factor : L.supp ⊆ s → ∃ (c : K) (f : «S» → «X» → K),
      (Q i L.At i <| f i) ∧ Q x «T» x = c * ∏ i ∈ s, f i x := by
  intro hs
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty «X» with hem | ⟨⟨a⟩⟩
  use c, f, hf, isEmptyElim
  let v := t \ (s ∩ t)
  use c * ∏ i ∈ v, f i a, μ i x if i ∈ t then f i x else 1
  constructor
  intro i x y he
  dsimp
  rw [hf i x y he]
  intro x
  rw [e, (by
    apply Finset.prod_congr rfl
    intro i hi
    obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
    exact hf i _ _ <| L.rel_of_notMem (his <| Finset.mem_inter.mpr ⟨hs ·, hi⟩) .. : ∏ i ∈
      v, f .. = ∏ i ∈ v, f i x), Finset.prod_ite_mem, mul_assoc, Finset.prod_sdiff
        Finset.inter_subset_right]

theorem Pure.factor_nonempty : s.Nonempty → L.supp ⊆ s → ∃ f : «S» →
    «X» → K, (Q i L.At i <| f i) ∧ Q x «T» x = ∏ i ∈ s, f i x :=
  by
  intro hne hs
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  use μ i x (if i = a then c else 1) * f i x
  constructor
  intro i x y he
  dsimp
  rw [hf i x y he]
  simp only [e, Finset.prod_mul_distrib]
  simp [ha]
end

theorem Pure.factor_all [Fintype «S»] [Nonempty «S»] : L.Pure «T» → ∃ f : «S» → «X» → K, (Q i L.At i
    <| f i) ∧ Q x «T» x = ∏ i, f i x :=
  by
  intro h
  apply h.factor_nonempty _ Finset.univ_nonempty
  simp
end Monoid

/-- Equality tests between indices computed locally are themselves pure. -/
theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g } : L.Local «M» f → L.Local «M» g → L.Pure ν x if f x = g x then T 1 K else 0 := by
  intro hf hg
  classical
  let s := M.finite_supp.toFinset
  use s, 1, μ i x if M.coord i F f x = M.coord i F g x then 1 else 0
  constructor
  intro i x y e
  dsimp
  rw [M.coord_eq_iff i .. |>.mpr <| hf i e, M.coord_eq_iff i .. |>.mpr <| hg i e]
  intro x
  simp only [one_mul, Finset.prod_boole, (by
    constructor
    intro h
    apply M.separate
    intro i
    by_cases hi : i ∈ M.supp
    exact M.coord_eq_iff i .. |>.mp <| h i <| by simpa [s]
    exact M.rel_of_notMem hi ..
    grind : (Local i s M.coord .. = M.coord ..) ↔ f x = g x)]

variable [CommSemiring K]
/-- Sum over a finite tensor index factors into sums over leg indices. -/
theorem sum_factor [Fintype «X»] [Nonempty «X»] (s : Finset «S») (hs : L.supp ⊆ s)
    (f : «S» → «X» → K) (hf : Q i L.At i <| f i) :
    S x ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  simp  [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s  k Iff.rfl, Fintype.prod_sum]
  apply Fintype.sum_equiv <| L.legEquivOn s hs
  intro
  rw [Finset.prod_subtype s  k Iff.rfl]
  apply Finset.prod_congr rfl
  exact μ i _ hf i _ _ <| L.coord_eq_iff i .. |>.mp (L.coord_out ..).symm

/-- Pure tensors remain pure when we sum out an index. -/
theorem Pure.contract [Fintype Y] {«T» : «X» × Y → K} : V L.prod «M» Pure «T» → L.Pure ν x S y «T»
    (x,y) :=
  by
  intro h
  classical
  rcases isEmpty_or_nonempty Y
  simpa using L.pure_const 0
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g x i y := if i ∈ s then f i (x,y) else 1
  use s', c, μ i x ∑ᶠ z : M.Leg i, g x i z.out
  constructor
  intro i x x' he
  apply finsum_congr
  intro z
  simp  [g, hf i (x,z.out) (x',z.out) mk he _]
  intro x
  rw [← M.sum_factor s' μ i hi by
    apply Finset.mem_union_right
    simpa _ <| by
    intro i y y' he
    simp  [g, hf i (x,y) (x,y') mk _ he], Finset.mul_sum]
  simp [g, e, Finset.prod_ite_mem, s']

/-! ## Restriction calculus -/

theorem res_kernel [Fintype «X»] «T» {f : «X» × Y → K} (hf : L.prod «M» |>.Pure f) :
    L.Res «T» «M» ν y S x «T» x * f (x,y) := L.res_iff «M» .. |>.mpr receipt f hf k rfl
theorem Res.trans [Finite «X»] [Finite Y] : L.Res «T» «M» U → M.Res U N «V» → L.Res «T» N «V» := by
  intro h «k»
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite Y
  rw [res_iff] at h «k» ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := «k»
  let localVal := («X» × «Z») × Y
  let a (p : localVal) := (p.1.1, p.2)
  let b (p : localVal) := (p.2, p.1.2)
  refine receipt _ V V hf.pull (fun _ _ _ h => ⟨h.1.1,h.2⟩ : L.prod N |>.prod «M» |>.«Local»
      F L.prod «M» a) mul F hg.pull (fun _ _ _ h => ⟨h.2,h.1.2⟩: L.prod N |>.prod «M» |>.«Local» F
          M.prod N b) contract ν z J
  simp only [e', e, a, b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem res_pull_mul [Finite «X»] «T» {f} {g: Y → K}: M.Local L f → M.Pure g → L.Res «T» «M» ν y «T»
    F f y * g y :=
  by
  intro hf hg
  let localVal' := subsingle «S» Unit
  have h := M.local_fst <| localVal'
  simpa using by
    classical
    let := Fintype.ofFinite «X»
    rw [res_iff]
    let localVal := («X» × Y) × Unit
    let a (p : localVal) := p.1.1
    let b (p : localVal) := (p.1.2, p.2)
    have hb : L.prod «M» |>.prod localVal' |>.«Local» F M.prod localVal' b :=
        fun _ _ _ h => mk h.1.2 h.2
    refine receipt _ (hg.pull h |>.pull hb |>.mul <| pure_eq (fun _ _ _ h => h.1.1) <|
        hf.comp h |>.comp hb).contract ν y J
    simp only [a, b, Finset.mul_sum]
    rw [Finset.sum_comm ]
    simp

theorem res_pull [Finite «X»] («T» : «X» → K) {f } : M.Local L f → L.Res «T» «M» («T» <| f ·) := by
  intro hf
  simpa using res_pull_mul «T» hf <| M.pure_const 1
theorem res_refl [Finite «X»] (L: Layout «S» «X») («T»: «X» →
    K): L.Res «T» L «T»:= res_pull «T» L.local_id
theorem res_mul [Finite «X»] «T» (h : L.Pure T') : L.Res «T» L ν x «T» x * T' x :=
  res_pull_mul «T» L.local_id h
theorem Res.map (h : L.Res «T» «M» U) (f : «S» → S') : L.map f |>.«Res» «T» F M.map f U := by
  obtain ⟨g,hg,e⟩ := h
  use g
  constructor
  rw [← map_prod]; exact hg.map f
  assumption

theorem Res.tmul [Finite «X»] [Finite X']
    {L' M' } {T' : X' → K} {U' : Y' → K} : L.Res «T» «M» U → L'.Res T' M' U' → V L.prod L' «Res»
        G tmul «T» T' F M.prod M' G tmul U U' :=
  by
  intro h h'
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := h'
  let D := L.prod L' |>.prod <| M.prod M'
  let localVal := («X» × X') × Y × Y'
  let a (p : localVal) := (p.1.1, p.2.1)
  let b (p : localVal) := (p.1.2, p.2.2)
  refine receipt _ w V hf.pull (fun _ _ _ h => ⟨h.1.1,h.2.1⟩: D.Local F L.prod «M» a) mul hg.pull
      (fun _ _
    _ h => ⟨h.1.2,h.2.2⟩ : D.Local F L'.prod M' b) ν y J
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, tmul_apply, a, b]
  grind

/-! ## Multiplexing restrictions -/

/-- Eliminating a shared label. -/
theorem sum_shared_mul [Nonempty I] [Fintype «X»] [Fintype <| I → «X»] (g : (I → «X») → K) :
    S x Tensor.shared I «X» K x * g x = S a g k a := by
  classical
  simp  [Tensor.shared, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_bij' (μ x _ x <| Classical.arbitrary I) (names a _ _ a)
      (μ _ _ Finset.mem_univ _)
    (by simp) J (μ _ _ rfl) J
  exact μ x hx funext ν j Finset.mem_filter.mp hx |>.2 ..
  exact μ x hx congrArg g <| funext ν j Finset.mem_filter.mp hx |>.2 ..

variable [Finite «X»] [Fintype I]
/--
If every `U i` is a restriction of the same resource `T`, we can restrict
`T` tensored with a shared control index to the sum.
The control is only needed on the supports of the two layouts.
-/
theorem sum_shared_kernel [CommSemiring K'] (φ : K' →+* K)
    {U : I → Y → K} (s : Finset «S») : L.supp ⊆ s → M.supp ⊆ s → (Q i E f V L.prod «M» Pure f
        ∧ Q y U i y = ∑ᶠ x,«T» x * φ F f (x,y)) →
            E f V V L.prod G shared Subtype.val I prod «M» Pure f ∧
      Q y S i U i y = ∑ᶠ x, tmul «T» W Tensor.shared s I K x * φ F f (x,y) := by
  intro hL hM h
  classical
  let := Fintype.ofFinite «X»
  simp only [finsum_eq_sum_of_fintype] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hs  := L.supp_prod «M» |>.trans <| Set.union_subset hL hM
  rcases s.eq_empty_or_nonempty with rfl | hne
  have hc i : E c Q p f i p = c
  obtain ⟨c,g,_,e⟩ := (hf i).1.factor ∅ hs
  use c
  simpa using e
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice hc
  refine receipt _ (pure_const _ <| S i c i) ν y J
  simp [Fintype.sum_prod_type, (hf · |>.2), hc, Tensor.shared, Finset.mul_sum]
  rw [Finset.sum_comm]
  have  := hne.to_subtype
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice ν i (hf i).1.factor_nonempty s hne hs
  let «k» a (p : («X» × (s → I)) × Y) := g F p.1.2 a a (p.1.1,p.2)
  refine ⟨(∏ a, «k» a ·), pure_prod μ a _ At.pure (s := a.val) J, J⟩
  intro p q e
  dsimp  [«k»]
  simpa  [e.1.2 ..] using hg _ |>.1 _ _ _ mk e.1.1 e.2
  intro
  simp only [Fintype.sum_prod_type, tmul_apply, (hf · |>.2),
    mul_assoc, ← Finset.mul_sum, sum_shared_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hg i |>.2, ← Finset.prod_attach]
  rfl

theorem res_sum_shared {U : I → Y → K} (s : Finset «S»)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s) (h : Q i L.Res «T» «M» <| U i) :
    V L.prod G shared (fun a : s => T a «S») I «Res» G tmul «T» W Tensor.shared s I K «M»
      (S i U i ·) := sum_shared_kernel F RingHom.id K s hL hM h
