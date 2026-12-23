import OAI.NumberTheory.Beal.ProbeCalculus.RawProbes
-- From OAI/NumberTheory/Beal/ProbeCalculus/Constructors.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/ProbeCalculus/Decoupling.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/ProbeCalculus/SaturationWorld.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/ProbeCalculus/SaturationSupplies.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
section

variable {ι «u»} {L : Series «u»}
  {«X» Y «Z» : ι → Type}
section
variable {b c  b' c' : Q i Body F L.lab i F «X» i}

/-- Frame upper bound with vanishing error. -/
def FLE (L : Series «u») (b c : Q i Body F L.lab i <| «X» i)  :=
  Q ε OVal ε → tail i «u» V b i FrameLE F c i ε

theorem fle_eq (h : tail i «u» b i = c i) : FLE L b c := by
  intro ε hε
  filter_upwards [h] with i hi
  exact hi ▸ fun _ _ _ _ _ _ => le_add_of_nonneg_right hε.le
section
variable (h : FLE L b c)
include h

theorem FLE.add («k» : FLE L b' c') :
    FLE L (ν i b i + b' i) ν i c i + c' i := by
  intro ε hε
  filter_upwards [h _ <| half_pos hε, «k» _ <| half_pos hε] with i hi ki
  simpa   using hi.add ki

theorem FLE.comap (f : Q i Y i → «X» i) :
    FLE L (ν i b i |>.comap <| f i) ν i c i |>.comap <| f i :=
  μ ε hε h ε hε |>.mono μ _ hi hi.comap _

theorem FLE.add_left (d : Q i Body ..) :
    FLE L (ν i d i + b i) ν i d i + c i :=
  (fle_eq <| Eventually.of_forall k rfl).add h
end

theorem Ctx.price_le_of_fle [Q i Finite <| «X» i] [Q i Nonempty <| «X» i] {Γ Δ : Ctx L «X»} : Γ.A
    = Δ.A → FLE L Γ.b Δ.b → Γ.price ≤ Δ.price :=
  by
  intro he h
  apply Asymptotic.mk_le.mpr
  intro ε hε
  filter_upwards [h ε hε, Γ.sep, Δ.sep] with i hi hg hd
  exact he ▸ hi.cost _ hg hd

/-! ### Weak validity -/

variable [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]

/-- Validity sans separation. -/
structure Weak (L : Series «u») (b : Q i Body _ <| «X» i)  where
  taps : tail i «u» E s b i ≤ Body.taps _ s id
  shear :
    FLE L (ν i V b i comap Prod.fst + V b i comap ν p p.1 - p.2)
      ν i V b i comap Prod.fst + V b i comap Prod.snd

theorem weak (h : Valid L b) : Weak L b where
  taps := h 1 one_pos |>.mono μ _ hi hi.taps
  shear ε hε := h ε hε |>.mono μ _ hi hi.shear

theorem Weak.valid : Weak L b → (tail i «u» V b i Sep) → Valid L b := by
  intro h hs ε hε
  filter_upwards [hs, h.taps, h.shear ε hε] with i hs ht he
  use hs

theorem Weak.diff (h : Weak L b) (x y : Q i Y i → «X» i) :
    FLE L (ν i V b i comap F x i + V b i comap ν c x i c - y i c)
      ν i V b i comap F x i + V b i comap F y i := by
  simpa  [Function.comp_def] using
    h.shear.comap μ i c (x .., y ..)

theorem taps_const {K «X» Y } [Finite «X»] s (y : Y) :
    Body.taps K s (fun _ : «X» => y) = 0 := by
  rw [← Body.view_bot]
  exact congrArg _ <| OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext names _ _ _ by simp
section
variable (h : Weak L b)
include h

theorem Weak.const [Q i Finite <| Y i] (x : Q i «X» i) :
    tail i «u» V b i comap (fun _ : Y i => x i) = 0 := by
  filter_upwards [h.taps] with i hi
  obtain ⟨s,hs⟩ := hi
  refine le_antisymm (Body.comap_mono hs _ |>.trans J) <| Body.nonneg _
  rw [Body.comap_taps, Function.id_comp, taps_const]

theorem Weak.idem : FLE L (ν i b i + b i) b := by
  intro ε hε
  filter_upwards [h.diff (k id) (μ _ _ 0) ε hε,
    h.const (Y := «X») k 0] with i hi h₀
  simpa only [sub_zero, Body.comap_id, h₀, add_zero] using hi

/-! ### Construction -/

theorem Weak.comap [Q i Finite <| Y i] [Q i AddCommGroup <| Y i]
    {f : Q i Y i → «X» i} (hf : ∀ i x y, f i B x y = f i x + f i y) :
    Weak L ν i b i |>.comap <| f i := by
  constructor
  filter_upwards [h.taps] with i hi
  obtain ⟨s,hs⟩ := hi
  use s, Body.comap_mono hs _ |>.trans J
  simp
  exact Body.taps_mono _ (by rfl) names x y (e : x = y)  by rw [e]
  have hs i x y : f .. = f .. - f .. := map_sub G AddMonoidHom.mk' _ F hf i x y
  simpa  [Function.comp_def, hs] using h.diff _ _

theorem Weak.add («k» : Weak L c) : Weak L ν i b i + c i := by
  constructor
  filter_upwards [h.taps, k.taps] with i hi ki
  obtain ⟨s,hs⟩ := hi
  obtain ⟨t,ht⟩ := ki
  use s ∪ t
  simp_all [Body.taps_union, add_le_add]
  simp
  convert h.shear.add k.shear using 1 <;> exact add_add_add_comm ..
end

theorem weak_sum {κ } p {b : κ → Q i Body _ <| «X» i}
    (h : Q j Weak L <| b j) : Weak L (fee j  p b j ·) := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction _ _ (μ _ _ Weak.add) ⟨Eventually.of_forall k ⟨∅,
    Body.nonneg _⟩,
      fle_eq <| Eventually.of_forall k by simp⟩ μ j _ h j
end
/-! ### Building valid probes -/
section
variable {«X» Y : Type} [AddCommGroup «X»] [AddCommGroup Y] {A : Env «X»} {«B» : Env Y}

theorem AdditiveEnv.prod (ha: AdditiveEnv A) (hb: AdditiveEnv «B») : AdditiveEnv <| A.prod «B» where
  add _ _ _ _ _ hx hy := mk G ha.add hx.1 hy.1 hb.add hx.2 hy.2
  neg _ _ _ hx := mk F ha.neg hx.1 hb.neg hx.2

theorem additiveEnv_atom I : AdditiveEnv <| Env.atom I «X» where
  add _ _ _ _ _ hx hy h := congrArg₂ _ F hx h <| hy h
  neg _ _ _ hx h := congrArg _ <| hx h
end

variable [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
  [Q i Finite F Y i] [Q i AddCommGroup F Y i]
  [Q i Finite F «Z» i] [Q i AddCommGroup F «Z» i]
  {b : Q i Body F L.lab i F «X» i}

theorem valid_comap (hb : Valid L b) {f : Q i «Z» i → «X» i}
    (add : ∀ i x y, f i B x y = f i x + f i y) (inj : Q i Function.Injective <| f i) :
    Valid L ν i b i |>.comap <| f i :=
  weak hb |>.comap add |>.valid <| valid_sep hb |>.mono μ _ hs hs.comap <| inj _

theorem valid_tap (s : ι → Plane) :
    Valid L ν i Body.tap _ F s i (id : «X» i → «X» i) := by
  intro ε hε
  refine Eventually.of_forall ν i receipt F Body.sep_tap _ ⟨{s i}, by simp⟩ J
  simp  [ ← Body.tap_pair]
  exact (by
    apply le_antisymm <;> apply Body.tap_mono
    exact names x y (h : x = y)  by rw [h]
    intro x y h
    obtain ⟨h,«k»⟩ := Prod.mk.inj h
    rw [h] at «k»
    exact Prod.ext h <| sub_right_inj.mp «k»: Body.tap _ _ (fun p: «X» i × «X» i =>
        (p.1,p.1 - p.2)) =
      Body.tap ..) ▸ fun _ _ _ _ _ _ => le_add_of_nonneg_right hε.le

theorem valid_shift (hb : Valid L b) (s : ι → Plane) : Valid L ν i b i |>.shift <| s i := by
  intro ε hε
  filter_upwards [hb ε hε] with i hi
  obtain ⟨t, ht⟩ := hi.taps
  have «k» := Body.shift_mono ht <| s i
  simp at «k»
  use hi.sep.shift _, .intro _ «k»
  simpa   using hi.shear.shift _

abbrev Raw.ofBody (hb : Valid L b) : Raw L «X» where
  Y _ := Unit
  «B» _ := Env.atom default Unit
  addB _ := additiveEnv_atom _
  b i := b i |>.comap Prod.fst
  valid := valid_comap hb (names _ _ _ rfl)
    fun _ _ _ e => Prod.ext e <| Subsingleton.elim ..
abbrev Raw.tap (s : ι → Plane) : Raw L «X» := ofBody <| valid_tap s

abbrev Raw.shift («P» : Raw L «X») s   :=
  { «P» with b := ν i P.b i |>.shift _, valid := valid_shift P.valid s }

abbrev Raw.prod («P» : Raw L «X») («Q» : Raw L Y) : Raw L ν i «X» i × Y i where
  Y i := P.Y i × Q.Y i
  «B» i := P.B i |>.prod _
  addB i := P.addB i |>.prod <| Q.addB i
  b i := V P.b i comap _ + V Q.b i comap _
  valid := by
    let f i (p : («X» i × Y i) × P.Y i × Q.Y i) := (p.1.1, p.2.1)
    let g i (p : («X» i × Y i) × P.Y i × Q.Y i) := (p.1.2, p.2.2)
    apply ((weak P.valid |>.comap (f := f) names _ _ _ rfl).add
      <| weak Q.valid |>.comap (f := g) names _ _ _ rfl).valid
    filter_upwards [P.sep, Q.sep] with i hp hq
    apply (hp.encodes_comap _ |>.add_right _ |>.pair <| hq.encodes_comap _ |>.add_left _).mono
    grind

abbrev Raw.pi {κ } [Fintype κ] {«X» : κ → ι → Type}
    [R j i Finite <| «X» j i] [R j i AddCommGroup <| «X» j i] («P» : Q j Raw L <| «X» j) :
    Raw L ν i Q j «X» j i where
  Y i := Q j «P» j |>.Y i
  «B» i := Env.pi _
  addB i := ⟨fun _ _ _ _ _ hx hy j => «P» j |>.addB i |>.add F hx j <| hy j,
    fun _ _ _ hx j => «P» j |>.addB i |>.neg <| hx j⟩
  b i := S j («P» j |>.b i).comap ν p (p.1 j, p.2 j)
  valid := by
    apply (weak_sum _ ν j weak V «P» j valid |>.comap
       names _ _ _ rfl).valid
    filter_upwards [eventually_all.mpr («P» · |>.sep)] with i hi
    simpa  [ Function.comp_def]
      using Body.sep_pi hi |>.comap names x y e Prod.ext (funext ν j (Prod.mk.inj
          <| congrFun e j).1)
        <| funext ν j (Prod.mk.inj <| congrFun e j).2
end
section

variable {ι «u»} {L : Series «u»}
  {«X» Y : ι → Type}
  {«C» : ι → Type} [Q i Finite F «C» i] [Q i Nonempty F «C» i]
  {D : ι → Type} [Q i Finite F D i] [Q i Nonempty F D i]
section
variable {Γ : Ctx L «C»} {Δ : Ctx L D}
  {s t f e}
  {x x' : Q i «C» i → «X» i} {y}

/-- Swap the last two factors. -/
def swap3 (A «B» «C» : Type) : (A × «B») × «C» ≃ (A × «C») × «B» where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun y := ((y.1.1,y.2),y.1.2)

 

variable [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
  [Q i Finite F Y i] [Q i AddCommGroup F Y i]
  {«P» : Raw L «X»} {«Q» : Raw L Y}
section
variable («P» )
theorem Raw.shift_zero : P.shift 0 = «P» := by simp [shift]

theorem Raw.shift_shift s t : V P.shift s shift t = P.shift B s t := by
  simp

theorem Raw.seed_shift s : V P.shift s seed = P.seed.shift s :=
  Ctx.ext rfl <| funext k Body.comap_shift ..
end
namespace Ctx
theorem att_ext (Γ : Ctx ..) («P» : Raw L «X») (x : Q i «C» i → «X» i) :
    Γ.Ext G Γ.att «P» x k Prod.fst :=
  ⟨Eventually.of_forall k Env.local_fst,
    Eventually.of_forall k .intro _ rfl⟩

theorem Iso.att (h : Γ.Iso Δ e) «P» (x : Q i «C» i → «X» i) :
    Γ.att «P» x |>.Iso (Δ.att «P» μ i d x i <| e i d)
      ν i e i |>.prodCongr <| Equiv.refl _ := ⟨h.env.mono fun _ hi _ _ _ => and_congr Res hi
        Iff.rfl,
    h.body.mono μ _ hi by
        simp  [hi]
        rfl⟩

theorem att_swap (Γ : Ctx ..)
    «P» («Q» : Raw L Y) (x : Q i «C» i → «X» i) y :
    (Γ.att «P» x |>.att «Q» μ i p y i p.1).Iso
      (Γ.att «Q» y |>.att «P» μ i p x i p.1)
      k swap3 .. := ⟨Eventually.of_forall fun _ _ _ _ => and_right_comm,
    Eventually.of_forall k by
        simp
        exact add_right_comm ..⟩

theorem inc_congr (Γ : Ctx ..) («P» : Raw L «X») («k» : tail i «u» x i = x' i) :
    Γ.inc «P» x = Γ.inc «P» x' := by
  unfold inc
  rw [(price_congr rfl <| k.mono μ _ hi by simp [hi]: X Γ.att «P» x price
      = X Γ.att «P» x' price)]
section
variable (h : Γ.Supplies «P» x)
include h
theorem Supplies.inc : Γ.inc «P» x = 0 := h <| ext_refl Γ

theorem Supplies.ext («k» : Γ.Ext Δ f) : Δ.Supplies «P» μ i d x i <| f i d :=
  fun _ _ _ _ _ e => h <| k.trans e

theorem Supplies.congr («k» : tail i «u» x i = x' i) : Γ.Supplies «P» x' := fun D _
  _ Δ f he => (inc_congr _ _ <| k.mono μ _ hi by simp  [hi]).trans <| h he
end

theorem Iso.supplies (h : Γ.Iso Δ e) : Δ.Supplies «P» (μ i d x i <| e i d) ↔ Γ.Supplies «P» x := by
  refine ⟨ν «k» J, ν «k» k.ext h.ext⟩
  simpa using k.ext h.symm.ext

theorem prod_att_right (Γ : Ctx L «C») Δ «P» (x : Q i D i → «X» i) :
    V Γ.prod G Δ.att «P» x Iso (Γ.prod Δ |>.att «P» μ i p x i p.2)
      k Equiv.prodAssoc .. := ⟨Eventually.of_forall fun _ _ _ _ => and_assoc,
    Eventually.of_forall k by
        simp
        exact add_assoc ..⟩

theorem inc_shift (Γ : Ctx ..) («P» : Raw L «X») (x : Q i «C» i → «X» i) s :
    V Γ.shift s inc F P.shift s x = Γ.inc «P» x := by
  have auxLemma  :
    X Γ.att «P» x shift s = V Γ.shift s att F P.shift s x
  refine Ctx.ext rfl J
  funext
  simp
  unfold inc
  rw [← auxLemma,Raw.seed_shift,price_shift,price_shift,price_shift,(funext ν i drift_prod F L.lab
      i .. :
      ν i Γ.att .. |>.A i |>.drift _ =
      ν i V Γ.A i drift _ + V P.seed.A i drift _), Asymptotic.mk_add]
  abel

theorem supplies_shift : V Γ.shift s Supplies F P.shift s x ↔ Γ.Supplies «P» x := by
  constructor
  intro h D _ _ Δ f he
  rw [← inc_shift ..]
  exact h <| he.shift s
  intro h D _ _ Δ f he
  rw [← inc_shift .., Raw.shift_shift, add_neg_cancel, Raw.shift_zero]
  apply h
  simpa [shift_shift] using he.shift <| -s

theorem occurs_shift : V Γ.shift s Occurs F P.shift s x ↔ Γ.Occurs «P» x := by
  refine exists_congr ν y and_congr Iff.rfl J
  simp [free_shift]

theorem Iso.inc (h : Γ.Iso Δ e) «P» (x : Q i «C» i → «X» i) :
    Δ.inc «P» (μ i d x i <| e i d) = Γ.inc «P» x := by
  unfold Ctx.inc
  rw [h.att .. |>.price,h.price]
section
variable (Γ : Ctx L «C»)

theorem inc_prod_right Δ «P»
    (x : Q i D i → «X» i) :
    V Γ.prod Δ inc «P» (μ i p x i p.2) = Δ.inc «P» x := by
  unfold inc
  rw [Γ.prod_att_right .. |>.price, price_prod, price_prod]
  abel

theorem inc_prod_left  (Δ : Ctx L D) «P» (x : Q i «C» i → «X» i) :
    V Γ.prod Δ inc «P» (μ i p x i p.1) = Γ.inc «P» x :=
  (Δ.iso_swap Γ |>.inc «P» μ i p x i p.2).trans <| inc_prod_right ..

theorem inc_zero («P» : Raw L «X») : Γ.inc «P» 0 = 0 := by
  have auxLemma   : Γ.att «P» 0 = Γ.prod P.seed
  refine Ctx.ext rfl J
  funext
  simp
  rfl
  simp [inc, auxLemma, price_prod]
end

theorem inc_swap (Γ : Ctx ..)
    «P» («Q» : Raw L Y) (x : Q i «C» i → «X» i) y :
    Γ.inc «P» x + X Γ.att «P» x inc «Q» (μ i p y i p.1) =
      Γ.inc «Q» y + X Γ.att «Q» y inc «P» μ i p x i p.1 := by
  unfold inc
  rw [Γ.att_swap .. |>.price]
  abel
variable (h : Γ.Supplies «P» x)
include h

theorem Supplies.inc_att «Q» (y : Q i «C» i → Y i) :
    X Γ.att «P» x inc «Q» (μ i p y i p.1) = Γ.inc «Q» y := by
  have e := Γ.inc_swap «P» «Q» x y
  rwa [h.inc,zero_add,V h.ext Res Γ.att_ext inc,add_zero] at e

theorem Supplies.att :
    X Γ.att «P» x Supplies «Q» (μ i p y i p.1) ↔ Γ.Supplies «Q» y := by
  refine mk J ν «k» k.ext <| Γ.att_ext ..
  intro «k» D _ _ Δ f he
  have hh := «k» <| (by
    use he.local'.mono fun _ hi _ _ _ e => mk F hi e.1 e.2
    filter_upwards [he.more] with i hi
    obtain ⟨b,hb⟩ := hi
    use b.comap Prod.fst
    simp  [hb]
    exact add_right_comm .. : Γ.att .. |>.Ext (Δ.att «P» μ i d x i <| f i d)
      μ i p (f ..,p.2))
  exact h.ext he |>.inc_att .. |>.symm.trans hh
end Ctx

/-! ### Occurrence and supply -/

def shearEquiv {U «V» : Type} [AddCommGroup «V»] (f : U → «V») : U × «V» ≃ U × «V» where
  toFun p := (p.1, f p.1 - p.2)
  invFun p := (p.1, f p.1 - p.2)
  left_inv _ := Prod.ext rfl <| sub_sub_cancel ..
  right_inv _ := Prod.ext rfl <| sub_sub_cancel ..
namespace Ctx
/-- A valid body is free once present. -/
theorem free_valid {b } : Valid L b → (tail i «u» E d Γ.b i = d + V b i comap F x i) →
    Γ.Free ν i b i |>.comap <| x i :=
  by
  intro hv h D _ _ Δ f e
  refine le_antisymm G price_le_of_fle rfl J <| price_le_more _ _
  have hid := weak hv |>.idem.comap x |>.comap f
  intro ε hε
  filter_upwards [h, e.more, hid ε hε] with i hi he hid
  obtain ⟨c,hc⟩ := hi
  obtain ⟨d,hd⟩ := he
  rw [more_b, hd, hc, Body.comap_add, add_right_comm _ _ d, add_assoc]
  simp only [Body.comap_add] at hid
  exact hid.add_left _

theorem occurs_att (Γ : Ctx ..) («P» : Raw L «X») (x : Q i «C» i → «X» i) :
    Γ.att «P» x |>.Occurs «P» μ i p x i p.1 := by
  use k Prod.snd, Eventually.of_forall k Env.local_snd
  exact free_valid P.valid <| Eventually.of_forall k .intro _ rfl

theorem price_le_on {b c } (h : FLE L b c) (e : Q i D i ≃ «C» i)
    (he : tail i «u» V Δ.A i IsIso F Γ.A i <| e i) (hb : Q i V Γ.b i comap F e i = b i)
    (hc : Q i Δ.b i = c i) : Γ.price ≤ Δ.price := by
  let Θ : Ctx .. := .«mk» Δ.A _ <| Γ.sep.mono μ i hi hi.comap V e i injective
  rw [← (⟨he, .of_forall ν i rfl⟩ : Γ.Iso Θ e).price]
  exact price_le_of_fle rfl <| by simpa  [Θ, hb, funext hc]
section
variable (h : Γ.Occurs «P» x)
include h

theorem Occurs.inc_sub_le x' :
    Γ.inc «P» C x x' ≤ Γ.inc «P» x' := by
  refine sub_le_sub G sub_le_sub J le_rfl le_rfl
  obtain ⟨y, hy, hf⟩ := h
  -- Keep the occurring body on each side.
  rw [← V hf.ext Res Γ.att_ext price, ← V hf.ext Res Γ.att_ext price]
  let base i := Γ.b i |>.comap (Prod.fst : «C» i × P.Y i → «C» i)
  let a i (p : «C» i × P.Y i) := (x i p.1, y i p.1)
  let b i (p : «C» i × P.Y i) := (x' i p.1, p.2)
  -- Reindex the seed: shear by the occurring seed.
  apply price_le_on (weak P.valid |>.diff a b |>.add_left base) _ <| hy.mono μ i hf by
    have «k» : Γ.A i |>.prod .. |>.«Local» w V Γ.A i prod P.B i <| shearEquiv <| y i
    intro _ _ _ e
    use e.1
    simpa [shearEquiv, sub_eq_add_neg] using P.addB i |>.add F hf e.1 <| P.addB i |>.neg e.2
    exact Env.isIso_iff.mpr mk «k» «k»
  intro i
  simp
  rw [add_assoc, add_comm _ <| P.b i |>.comap _]
  rfl
  intro i
  simp
  rw [add_assoc, add_comm _ <| P.b i |>.comap _]
  rfl

theorem Occurs.inc_sub x' : Γ.inc «P» C x x' = Γ.inc «P» x' :=
  by
  apply le_antisymm <| h.inc_sub_le x'
  simpa   using h.inc_sub_le <| x-x'
end

theorem Occurs.supplies : Γ.Occurs «P» x → Γ.Supplies «P» x := by
  intro h D _ _ Δ f e
  have hLocal : Δ.Occurs «P» μ i d x i <| f i d
  obtain ⟨y,hy,hf⟩ := h
  refine receipt _ F hy.ext e J
  simpa  [Function.comp_def] using hf.ext e
  simpa  [inc_zero] using hLocal.inc_sub 0

theorem supplies_att (Γ : Ctx ..) («P» : Raw L «X») (x : Q i «C» i → «X» i) :
    Γ.att «P» x |>.Supplies «P» μ i p x i p.1 := Γ.occurs_att .. |>.supplies

theorem Supplies.inc_sub (h : Γ.Supplies «P» x) x' :
    Γ.inc «P» C x x' = Γ.inc «P» x' := by
  rw [← h.inc_att .., ← h.inc_att ..]
  exact Γ.occurs_att .. |>.inc_sub _

theorem supplies_const (Γ : Ctx L «C») «P» (x : Q i «X» i) :
    Γ.Supplies «P» μ i _ x i := by
  refine Occurs.supplies receipt _ (Γ.local_const P.B k 0) J
  exact free_zero Γ |>.congr <| weak P.valid |>.const _ |>.mono μ _ hi hi.symm
variable (h : Γ.Supplies «P» x)
include h

theorem Supplies.inc_add x' :
    Γ.inc «P» B x x' = Γ.inc «P» x' := by
  simpa   using V h.inc_sub C 0 x' trans <| Γ.supplies_const «P» 0 |>.inc_sub x'

theorem Supplies.add (h' : Γ.Supplies «P» x') : Γ.Supplies «P» <| x+x' := fun D _ _
  Δ f e => h.ext e |>.inc_add _ |>.trans V h'.ext e inc

theorem Supplies.neg : Γ.Supplies «P» <| -x := by
  intro D _ _ Δ f e
  have eq := h.ext e |>.inc_add <| - μ i d x i <| f i d
  rw [add_neg_cancel,inc_zero] at eq
  exact eq.symm
end Ctx
end

variable {Γ : Ctx L «C»}
  {s}
  {x : Q i «C» i → «X» i} {y : Q i «C» i → Y i}

theorem ray_growth (g : ℝ → ℝ) (h : Q t Z t → 2 * g t ≤ g B t t) (hz : g 0 ≤ 0)
    {c } («k» : tail t atTop g t ≤ c) {t } : Z t → g t ≤ 0 := by
  intro ht
  rcases ht.eq_or_lt with rfl|ht
  assumption
  by_contra! hg
  obtain ⟨n,hn,hn'⟩ := (((tendsto_pow_atTop_atTop_of_one_lt <| by norm_num).atTop_mul_const ht :
    Tendsto (2^· * t) ..).eventually «k» |>.and <| (tendsto_atTop_of_geom_le (by simpa ) (show
      1 < 2 by norm_num)
      ν n by
        simpa  [pow_succ', two_mul, add_mul] using h _ <| by positivity : Tendsto (ν n g <|
          eK n * t) ..).eventually <| eventually_gt_atTop c).exists
  exact hn'.not_ge hn

/-- Doubling argument on rays. Uniformize the inequality and bound
for the pointwise representative (allowing ε slack), so as to use
Archimedeanity. -/
theorem ray_bound {«F» : (ι → ℝ) → Asymptotic «u»}
    (rep : ∃ f : ι → ℝ → ℝ, Q t «F» t = Asymptotic.mk «u» ν i f i <| t i)
    (mid : Q t Z t → «F» t + «F» t ≤ «F» 0 + «F» B t t) (bd : E c tail t atTop «F» t ≤ c)
    {t} : Z t → «F» t ≤ «F» 0 := by
  have auxLemma s (p : ι → ℝ → Prop)
    (h : ∀ t : ι → ℝ, s ≤ t → tail i «u» p i <| t i) : tail i «u» Q t s i ≤ t → p ..
  choose t hst ht using (by
    intro i
    by_cases «k» : Q t s i ≤ t → p i t
    use s i, le_rfl, Function.const _ «k»
    grind : Q i E t s i ≤ t ∧ (p i t → Q t s i ≤ t → p i t))
  exact h t hst |>.mono ht
  intro ht
  obtain ⟨f,hf⟩ := rep
  obtain ⟨c,hc⟩ := bd
  obtain ⟨c,rfl⟩ := Asymptotic.mk_surjective _ c
  obtain ⟨s,hs⟩ := eventually_atTop.1 hc
  simp  [hf, ← Asymptotic.mk_add, Asymptotic.mk_le] at mid hs ⊢
  intro ε hε
  filter_upwards [
    auxLemma 0 (μ i t f i t + f i t ≤ f .. + f i B t t + ε) μ t ht mid t ht ε hε,
    auxLemma s (μ i t f i t ≤ c i + ε) μ t ht hs t ht ε hε] with i h «k»
  rw [← sub_nonpos]
  refine ray_growth (f i · - B G f i 0 ε) J (by linarith) (c := c i - f i 0) J <| ht i
  intro t ht; linarith [h t ht]
  filter_upwards [eventually_ge_atTop _] with t ht; linarith [«k» t ht]

variable [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
  [Q i Finite F Y i] [Q i AddCommGroup F Y i]

theorem Ctx.price_mid (Γ₀ Γ₁ Γm : Ctx L «C») : Γ₀.A = Γm.A → Γ₁.A = Γm.A → (tail i «u» Body.Slide
    cap 1 2 F Γ₀.b i F Γ₁.b i <| Γm.b i) → Γm.price + Γm.price ≤ Γ₀.price + Γ₁.price :=
  by
  intro e₀ e₁ h
  simp  [price,e₀,e₁,← Asymptotic.mk_add]
  apply Asymptotic.mk_mono
  filter_upwards [Γ₀.sep, Γ₁.sep, Γm.sep, h] with i h₀ h₁ hm hi
  linarith [Costs.cost_slide F Γm.A i hi ⟨by norm_num, by norm_num⟩ h₀ h₁ hm]

theorem slide_mid_shift {K «X» } (b : Body K «X») s :
    Body.Slide cap 1 2 b F b.shift B s s <| b.shift s := by
  simpa [← two_smul ℝ] using Body.Slide.refl (t := 1/2) b |>.shift 0 <| s+s

theorem Ctx.price_shift_double (Γ : Ctx L «C») s :
    V Γ.shift s price + V Γ.shift s price =
      Γ.price + V Γ.shift B s s price := by
  rw [← shift_shift, price_shift <| Γ.shift s, price_shift]
  simp
  abel

/-! ### Saturation high up -/

theorem Raw.exists_high_var «P» (I : ι → Sector) :
    ∃ t : ι → ℝ, ∀ ⦃«C» ⦄ [Q i Finite <| «C» i] [Q i Nonempty <| «C» i]
      ⦃Γ : Ctx L «C»⦄ ⦃x : Q i «C» i → «X» i ⦄, (tail i «u» V Γ.A i Typed F I i <| x i) →
      Γ.At (up <| t ·) x → Γ.Supplies «P» x := by
  have auxLemma (I : Sector) («S» : Finset Plane) :
    E t Local r I Local a «S» temp .. ≤ t
  obtain ⟨t,ht⟩ := isCompact_Icc  (b := I.hi).bddAbove_image
    V continuous_topTemp «S» continuousOn
  use t, fun r hr _ ha => le_topTemp ha r |>.trans <| ht receipt r hr rfl
  obtain ⟨«S»,hS⟩ := Eventually.choice V weak P.valid taps
  choose t ht using ν i auxLemma ..
  use t, fun _ _ _ Γ x hx ha => Ctx.Occurs.supplies receipt _ (Γ.local_const P.B k 0) J
  apply (Ctx.free_taps_of_at ha hx
    <| Eventually.of_forall ν i by simpa using ht i).mono
  filter_upwards [hS] with i hi
  apply Body.comap_mono hi _ |>.trans
  simp
  exact Body.taps_mono _ (by rfl) names _ _ e Prod.ext e rfl
namespace Ctx
theorem at_shift_up (Γ : Ctx L «C») (s : ι → ℝ) :
    ∀ᶠ t : ι → ℝ in atTop,
      Γ.shift (up <| t ·)|>.At (up <| s ·) k id := by
  obtain ⟨r,hr⟩ := Γ.exists_at
  filter_upwards [eventually_ge_atTop _] with t ht
  exact at_shift.mpr <| hr.cool <| Eventually.of_forall μ i _ by
    simpa using sub_le_comm.mp ht i

theorem supplies_shift_up (Γ : Ctx ..) («P» : Raw L «X») (x : Q i «C» i → «X» i) :
    ∀ᶠ t : ι → ℝ in atTop, Γ.shift (up <| t ·)|>.Supplies «P» x := by
  obtain ⟨I,hI⟩ := env_i_exists Γ.A
  obtain ⟨s,hs⟩ := P.exists_high_var I
  filter_upwards [Γ.at_shift_up s] with t ht
  exact hs (Eventually.of_forall ν i hI i |>.post _) <| ht.map x

/-! ### Decoupling

Translate upward the second of two independent contexts. We claim that
the increment on any value, involving both assignments, cannot increase.
-/

theorem inc_prod_shift_le (Γ : Ctx ..) Δ («P» : Raw L «X») (z : Q i «C» i × D i → «X» i)
    {t : ι → ℝ} : Z t → (Γ.prod <| Δ.shift (up <| t ·)).inc «P» z ≤ V Γ.prod Δ inc «P» z := by
  have auxLemma _ Δ
    («P» ) _ s :
    V Γ.prod F Δ.shift s inc «P» z + V Γ.prod F Δ.shift s inc «P» z ≤
      V Γ.prod Δ inc «P» z + V Γ.prod F Δ.shift B s s inc «P» z
  simp only [inc, price_prod, sub_add_sub_comm]
  apply sub_le_sub _ le_rfl
  apply sub_le_sub
  apply price_mid
  funext; simp
  funext; simp
  exact Eventually.of_forall ν i (Body.Slide.refl _ |>.add
      <| slide_mid_shift .. |>.comap _).comap _ |>.add
      <| Body.Slide.refl _
  simp [add_add_add_comm, price_shift_double]
  intro ht
  let «G» (s : ι → ℝ) := Γ.prod <| Δ.shift (up <| s ·)
  have hz : «G» 0 = Γ.prod Δ
  simp [«G», ← Pi.zero_def]
  rw [← hz]
  apply ray_bound («F» := ν s «G» s |>.inc ..) _ _ (by
    obtain ⟨I,hI⟩ := env_i_exists V Γ.prod Δ A
    obtain ⟨s,hs⟩ := P.exists_high_var I
    let Γ' := Γ.more ν i Body.tap _ w up s i id
    use Γ'.price - Γ.price
    filter_upwards [Δ.at_shift_up s] with t ht
    let Δ' := Δ.shift (up <| t ·)
    apply sub_le_sub G sub_le_sub (price_mono rfl
        <| Eventually.of_forall k add_le_add G Body.comap_mono G add_le_add G Body.comap_mono Res
        Body.le_add _ le_rfl _
          le_rfl : (Γ.prod Δ' |>.att ..).price ≤
              (Γ'.prod Δ' |>.att «P» z).price) le_rfl le_rfl |>.trans
    rw [← zero_add <| Γ'.price - _, ← (hs (Eventually.of_forall ν i hI i |>.post _)
        <| V V (at_body <| Eventually.of_forall k by simp
            [Γ',add_assoc]: Γ'.At _ k id).ext F Γ'.prod_ext_left Δ' pair w ht.ext
            Γ'.prod_ext_right Δ' map z :
              Γ'.prod Δ' |>.Supplies «P» z).inc, inc, price_prod,
            price_prod]
    apply le_of_eq
    abel) ht
  let cost {«E» } [Q i Finite <| «E» i] [Q i Nonempty <| «E» i]
      (Θ : Ctx L «E») i := Θ.b i |>.cost <| Θ.A i
  use μ i r cost G («G» k r).att «P» z i -
    cost («G» k r) i - cost P.seed i
  intro
  rfl
  intro s _
  rw [hz]
  simp  [«G», up_add]
  exact auxLemma Γ Δ «P» z _

theorem inc_nonneg (Γ : Ctx ..) («P» : Raw L «X») (x : Q i «C» i → «X» i) : Z Γ.inc «P» x := by
  obtain ⟨t,ht,«k»⟩ := (eventually_ge_atTop 0 |>.and <| Γ.supplies_shift_up «P» x).exists
  have h := Γ.inc_prod_shift_le Γ «P» (μ i p x i p.2) ht
  rwa [inc_prod_right .., inc_prod_right .., k.inc] at h

theorem inc_le_inc_add (Γ : Ctx ..) Δ
    («P» : Raw L «X») (x : Q i «C» i → «X» i) (y : Q i D i → «X» i) :
    Γ.inc «P» x ≤ V Γ.prod Δ inc «P» μ i p x i p.1 + y i p.2 := by
  obtain ⟨t,ht,«k»⟩ := (eventually_ge_atTop 0 |>.and <| Δ.supplies_shift_up «P» y).exists
  apply le_trans _ <| Γ.inc_prod_shift_le Δ «P» _ ht
  rw [← inc_prod_left Γ F Δ.shift _ ..]
  have e := V k.ext F Γ.prod_ext_right _ inc_add μ i p x i p.1
  rw [add_comm] at e
  exact le_of_eq e.symm

/-! ### Products of raw probes -/

@[simps]

def pi {κ} [Fintype κ] {«C»: κ → ι → Type} [R j i Finite <| «C» j i] [R j i Nonempty
    <| «C» j i]
    (Γ : Q j Ctx L <| «C» j) : Ctx L ν i Q j «C» j i where
  A i := Env.pi ν j Γ j |>.A i
  b i := S j (Γ j |>.b i).comap _
  sep := by
    have h : tail i «u» Q j Γ j |>.b i |>.Sep := eventually_all.mpr (Γ · |>.sep)
    exact h.mono μ _ h Body.sep_pi h
end Ctx

theorem Ctx.price_pi {κ } [Fintype κ] {«C» : κ → ι → Type}
    [R j i Finite <| «C» j i] [R j i Nonempty <| «C» j i]
    (Γ : Q j Ctx L <| «C» j) : V Ctx.pi Γ price = S j V Γ j price := by
  unfold price
  rw [← Asymptotic.mk_sum]
  have h : tail i «u» Q j Γ j |>.b i |>.Sep :=
    eventually_all.mpr (Γ · |>.sep)
  exact Asymptotic.mk_congr <| h.mono k Costs.cost_pi _

variable {b : Q i Body F L.lab i F «X» i}
  (h : Valid L b)

theorem Raw.seed_price_ofBody : (Raw.ofBody h).seed.price = 0 := by
  apply Asymptotic.mk_congr
  filter_upwards [weak h |>.const (Y := k Unit) 0] with i hi
  rw [(by
    simp
    assumption : (Raw.ofBody h).seed.b i = 0), ← Body.tap_const  (y := ())]
  exact Costs.cost_tap_zero ..

theorem Ctx.inc_ofBody (Γ : Ctx ..) (h : Valid L b) (x : Q i «C» i → «X» i) :
    Γ.inc F Raw.ofBody h x =
      (Γ.more ν i b i |>.comap <| x i).price - Γ.price := by
  rw [inc, (⟨Eventually.of_forall fun _ _ _ _ => ⟨And.left, (.intro · Env.rel_refl)⟩,
     Eventually.of_forall k by
       simp
       rfl⟩ : (Γ.more ν i b i |>.comap _).Iso G Γ.att F Raw.ofBody h x
      k Equiv.prodPUnit _).price, Raw.seed_price_ofBody, sub_zero]

theorem Ctx.supplies_ofBody :
    Γ.Supplies F Raw.ofBody h x ↔ Γ.Free ν i b i |>.comap <| x i := by
  simp only [Supplies, inc_ofBody, Free, sub_eq_zero, Body.comap_comap, Function.comp_def]

theorem Ctx.inc_tap (Γ : Ctx ..) s (x : Q i «C» i → «X» i) :
    Γ.inc F Raw.tap s x =
      (Γ.more ν i Body.tap F L.lab i F s i <| x i).price - Γ.price := by
  simp [ inc_ofBody]

theorem Ctx.supplies_tap : Γ.Supplies F Raw.tap s x ↔ Γ.At s x := by
  simp [ supplies_ofBody, At]

theorem Raw.seed_price_prod («P» : Raw L «X») («Q» : Raw L Y) :
    (P.prod «Q»).seed.price = P.seed.price + Q.seed.price := by
  rw [(by
    refine Ctx.ext rfl J
    funext
    simp
    rfl : V P.prod «Q» seed = P.seed.prod Q.seed), Ctx.price_prod]

theorem Ctx.inc_prod (Γ : Ctx ..) «P» («Q» : Raw L Y)
    (x : Q i «C» i → «X» i) (y : Q i «C» i → Y i) :
    Γ.inc F P.prod «Q» (μ i c (x i c,y i c)) =
      Γ.inc «P» x + X Γ.att «P» x inc «Q» μ i p y i p.1 := by
  unfold inc
  rw [(⟨Eventually.of_forall fun _ _ _ _ => and_assoc,
     Eventually.of_forall k by
       simp
       exact add_assoc ..⟩ : (Γ.att F P.prod «Q» μ i c (x i c, y i c)).Iso
      _
      k Equiv.prodAssoc ..).price, Raw.seed_price_prod]
  abel

theorem Ctx.supplies_prod {«P» «Q» } :
    Γ.Supplies F P.prod «Q» (μ i c (x i c,y i c)) ↔
      Γ.Supplies «P» x ∧ Γ.Supplies «Q» y := by
  have both (h : Γ.Supplies F P.prod «Q» μ i c (x ..,y i c))
      {D } [Q i Finite <| D i] [Q i Nonempty <| D i]
      {Δ : Ctx L D} {f } (e : Γ.Ext Δ f) :
      Δ.inc «P» _ = 0 ∧ Δ.inc «Q» _ = 0
  have he := h e
  rw [inc_prod ..] at he
  use X add_eq_zero_iff_of_nonneg W inc_nonneg _ _ _ W inc_nonneg _ _ _ mp he |>.1
  rw [inc_swap _ _ _ _ μ i d y ..] at he
  exact X add_eq_zero_iff_of_nonneg W inc_nonneg _ _ _ W inc_nonneg _ _ _ mp he |>.1
  use ν h ⟨fun _ _ _ _ _ e => both h e |>.1, fun _ _ _ _ _ e => both h e |>.2⟩
  intro h D _ _ Δ f e
  rw [inc_prod ..,
      h.1.ext e |>.inc, h.1.ext e |>.inc_att _ μ i d y .., h.2.ext e |>.inc, add_zero]

variable {κ} [Fintype κ] {«X» : κ → ι → Type}
    [R j i Finite G «X» j i] [R j i AddCommGroup G «X» j i]

theorem Raw.seed_price_pi («P» : Q j Raw L <| «X» j) :
    (Raw.pi «P»).seed.price = S j («P» j).seed.price := by
  rw [(by
    refine Ctx.ext rfl J
    funext
    simp
    rfl : V Raw.pi «P» seed = Ctx.pi («P» · |>.seed)), Ctx.price_pi]

theorem Ctx.inc_pi {«C» : κ → ι → Type} [R j i Finite <| «C» j i] [R j i Nonempty <| «C» j i]
    Γ («P» : Q j Raw L _) (x : R j i «C» j i → «X» j i) :
    V Ctx.pi Γ inc F Raw.pi «P» (names i z j x j i <| z j) =
      S j V Γ j inc F «P» j F x j := by
  unfold inc
  rw [← (⟨Eventually.of_forall fun _ _ _ _ => forall_and,
     Eventually.of_forall k by
       simp  [ Finset.sum_add_distrib]
       rfl⟩ : Ctx.pi Γ |>.att F Raw.pi «P» _ |>.Iso
      (Ctx.pi ν j Γ j |>.att ..)
      k Equiv.arrowProdEquivProdArrow ..).price, price_pi, price_pi, Raw.seed_price_pi,
        Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
end
open Classical
section

variable {ι } {«u» : Ultrafilter ι} {L : Series «u»}
  {«X» «C» : ι → Type} [Q i Finite F «C» i] [Q i Nonempty F «C» i]
namespace Saturation
variable  {Tag : Type 1}

inductive Address (Args : Tag → ι → Type)
  | root
  | fresh (r : ℕ) tag n (f : Q i (Fin n → ℕ) → Args tag i)
      (children : Fin n → Address Args)
abbrev Sample (Args : Tag → ι → Type) := Address Args → ℕ
variable {Args : Tag → ι → Type}

def Address.nonce : Address Args → ℕ
  | .root => 0
  | .fresh r .. => r

def Address.request : Address Args → Option (Σ tag, Q i Sample Args → Args tag i)
  | .root => none
  | .fresh _ tag _ f children => some mk tag μ i ω f i <| ω ∘ children

/-- Projection of the sample space onto one chart. -/
structure Projection (Args : Tag → ι → Type) («C» : ι → Type) where
  map : Q i Sample Args → «C» i
  surj : Q i Function.Surjective <| map i
  supp : Finset <| Address Args
  dep : ∀ i ⦃ω ω'⦄, Set.EqOn ω ω' supp → map i ω = map i ω'
variable {«C» : ι → Type} (p : Projection Args «C»)

/-- Coordinates request `(tag,x)` at some fresh address. -/
theorem Projection.exists_address tag (x : Q i «C» i → Args ..) :
    ∃ a ∉ p.supp, a.request = some mk tag μ i ω x i <| p.map i ω := by
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset <| p.supp.image Address.nonce
  let e  := Fintype.equivFin p.supp |>.symm
  let c := Subtype.val ∘ e
  use Address.fresh r tag _ (μ i y x i <| p.map i <| Function.extend c y 0) c, hr ∘
      F Finset.mem_image_of_mem _
  rw [Address.request]
  congr
  funext 
  apply congrArg _
  apply p.dep
  intro a ha
  obtain ⟨«k»,rfl⟩ : E «k» c «k» = a := ⟨e.symm mk a ha, by simp [c]⟩
  exact Subtype.val_injective.comp e.injective |>.extend_apply ..
variable (Y : ι → Type) [Q i Finite F Y i] [Q i Nonempty F Y i]

/-- Use an address as a variable (via a surjection from ℕ). -/
def letter a  i (ω : Sample Args)  :=
  V exists_surjective_nat F Y i choose <| ω a

/-- The root projection. -/
def Projection.root : Projection Args Y where
  map := letter Y .root
  surj i y := by
    obtain ⟨r,hr⟩ := exists_surjective_nat _ |>.choose_spec y
    use k r, hr
  supp := {.root}
  dep i _ _ e := congrArg V exists_surjective_nat _ choose <| e <| Finset.mem_singleton_self _

/-- Add a fresh variable to the chart projection. -/
def Projection.fresh a (ha : a ∉ p.supp) :
    Projection Args ν i «C» i × Y i where
  map i ω := (p.map i ω, letter ..)
  surj i z := by
    obtain ⟨ω,hω⟩ := p.surj ..
    obtain ⟨r,hr⟩ := exists_surjective_nat _ |>.choose_spec z.2
    use Function.update ω a r, Prod.ext (p.dep i J |>.trans hω) J
    intro _ hk
    apply Function.update_of_ne
    rintro rfl; contradiction
    simpa  [letter]
  supp := insert a p.supp
  dep i _ _ e := Prod.ext (p.dep i μ _ h e <| Finset.mem_insert_of_mem h)
    <| congrArg V exists_surjective_nat _ choose <| e <| Finset.mem_insert_self ..
end Saturation
/-! ### Charts and one-step extensions -/
namespace Saturation
/-- Tag of a witness request: a raw probe. -/
structure Tag (L : Series «u») where
  «X» : ι → Type
  [fin : Q i Finite <| «X» i] [grp : Q i AddCommGroup <| «X» i]
  probe : Raw L «X»
attribute [instance] Tag.fin Tag.grp
abbrev Args (L : Series «u») : Tag L → ι → Type := Tag.X
end Saturation
abbrev Samples (L : Series «u») := Saturation.Sample <| Saturation.Args L
namespace Saturation
/-- Chart: context plus projection of the samples. -/
structure Chart (L : Series «u») where
  «C» : ι → Type
  [fin : Q i Finite <| «C» i] [ne : Q i Nonempty <| «C» i]
  ctx : Ctx L «C»
  proj : Projection F Args L «C»
attribute [instance] Chart.fin Chart.ne

structure Edge (c : Chart L) where
  tag : Tag L
  x : Q i c.C i → tag.X i
  supplies : c.ctx.Supplies tag.probe x
  addr : Address _
  fresh : addr ∉ c.proj.supp
  request : addr.request = some mk tag μ i ω x i <| c.proj.map i ω
variable {c   : Chart L}

theorem Edge.addr_injective : Function.Injective <| Edge.addr (c := c) := by
  rintro ⟨t,x,_,a,_,hx⟩ ⟨t',x',_,a',_,hx'⟩ h
  obtain rfl : a = a' := h
  obtain rfl : t = t' := congrArg Sigma.fst <| Option.some.inj <| hx.symm.trans hx'

  obtain rfl : x = x' := by
    funext i b
    obtain ⟨ω,rfl⟩ := c.proj.surj i b
    exact congrFun G congrFun F eq_of_heq (Sigma.mk.inj w Option.some.inj hx.symm.trans hx').2 i ω
  rfl

def Edge.target (f : Edge c) : Chart L where
  «C» i := c.C i × f.tag.probe.Y i
  ctx := c.ctx.att f.tag.probe f.x
  proj := c.proj.fresh f.tag.probe.Y f.addr f.fresh

structure Iso (c d : Chart L) where
  e : Q i d.C i ≃ c.C i
  ctx : c.ctx.Iso d.ctx e
  map : R i ω e i G d.proj.map i ω = c.proj.map i ω
  supp : c.proj.supp = d.proj.supp

inductive Step c : Chart L → Prop
  | iso {d : Chart L} : Iso c d → Step c d
  | edge (f : Edge c) : Step c f.target

instance : Preorder <| Chart L where
  le := Relation.ReflTransGen Step
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
end Saturation

/-! ### Values in saturated worlds -/
open Saturation
namespace Saturation.Chart
variable (c : Chart L)
def sectionMap i (t : c.C i) : Samples L := c.proj.surj i t |>.choose

@[simp] theorem map_sectionMap i t :
    c.proj.map i G c.sectionMap i t = t := c.proj.surj .. |>.choose_spec

/-- Evaluate a world value in chart coordinates. -/
def eval (x : Q i Samples L → «X» i) i t   :=
  x i <| c.sectionMap i t

/-- Evaluation specializes back to the original value (eventually). -/
def Recovers (x : Q i Samples L → «X» i)  :=
  tail i «u» Q ω c.eval x i G c.proj.map i ω = x i ω

/-- Lift a chart value to the sample space. -/
def lift (x : Q i c.C i → «X» i) i (ω : Samples L)  := x i <| c.proj.map i ω
end Saturation.Chart

/-- A chart determines a saturated world. -/
structure World (L : Series «u») where
  root : Chart L
  offset : ι → Plane
namespace World
def ofCtx (Γ : Ctx L «C») : World L := .«mk» ⟨«C», Γ, Projection.root «C»⟩ 0
variable («W» : World L)
def shiftSeq (s : ι → Plane) : World L := mk W.root W.offset + s
def shift a   := W.shiftSeq k a
abbrev Ω (_W : World L) := Samples L
abbrev Val («X» : ι → Type) := Q i W.Ω → «X» i
def generic (Γ : Ctx L «C») : ofCtx Γ |>.Val «C» := ofCtx Γ |>.root.proj.map

/-- Filter of sufficiently large charts. -/
def charts := map (Subtype.val : Set.Ici W.root → _) atTop
def ctx (c : Chart L)  := c.ctx.shift W.offset
def Adm (x : W.Val «X»)  := tail c W.charts c.Recovers x

/-- Both the sector test and the temperature test are preserved by
deterministic postprocessing and finite tupling. -/
def Known («k» : Sector ⊕ _) (x : W.Val «X»)  :=
  W.Adm x ∧ tail c W.charts k.elim
    (ν I W.ctx c |>.Typed I <| c.eval x) ν s W.ctx c |>.At s <| c.eval x
abbrev Typed I  (x : W.Val «X»)  := W.Known F .inl I x

def «Local» A (x : W.Val «X»)  :=
  W.Adm x ∧ tail c W.charts V W.ctx c «Local» A <| c.eval x
abbrev AtSeq s  (x : W.Val «X»)  := W.Known F .inr s x
abbrev At a  (x : W.Val «X»)  := W.AtSeq (k a) x

def Assigns A (x : W.Val «X»)  :=
  W.Adm x ∧ tail c W.charts V W.ctx c Assigns A <| c.eval x

def Supplies [Q i Finite <| «X» i] [Q i AddCommGroup <| «X» i]
    («W» : World L) («P» : Raw L «X») x   :=
  W.Adm x ∧ tail c W.charts V W.ctx c Supplies «P» <| c.eval x

/-- A body is free on a given value (occurrence). -/
def Free (b : Q i Body F L.lab i <| «X» i) x   :=
  W.Adm x ∧ tail c W.charts V W.ctx c Free ν i b i |>.comap <| c.eval x i
end World
/-! ### Confluence -/
namespace Saturation
variable {c d e : Chart L}

/-- Edge following an isomorphism. -/
def Edge.transport : Edge c → Iso c d → Edge d := by
  intro f h
  use f.tag, μ i t f.x i <| h.e i t, f.supplies.ext h.ctx.ext, f.addr, h.supp ▸ f.fresh
  simpa  [h.map] using f.request

/-- Edge following a distinct edge. -/
def Edge.after (f g: Edge c) (h: f.addr ≠ g.addr): Edge g.target:= .«mk» f.tag _ F f.supplies.ext
    Res c.ctx.att_ext f.addr (ν m f.fresh <| Finset.mem_insert.mp m |>.resolve_left h)
    f.request

/-- Amalgamation: the free-attachment preorder is confluent. -/
theorem diamond : c ≤ d → c ≤ e → E «k» d ≤ «k» ∧ e ≤ «k» := by
  intro hd he
  apply Relation.church_rosser  _ hd he
  rintro c d e hd (h | g)
  use d, .refl, .«tail» w .single .iso ⟨_, h.ctx.symm,
    μ i ω h.e i |>.symm_apply_eq.mpr (h.map ..).symm, h.supp.symm⟩ hd
  rcases hd with h | f
  let iso : Iso g.target V g.transport h target :=
    ⟨_, h.ctx.att ..,
      μ i ω Prod.ext Res h.map rfl, congrArg F insert g.addr h.supp⟩
  exact receipt _ w .single .edge _ .single <| .iso iso
  by_cases h : f.addr = g.addr
  obtain rfl := Edge.addr_injective h
  exact receipt _ .refl .refl
  exact receipt _ w .single .edge G g.after f F Ne.symm h .«tail» w .single .edge G f.after g h
      <| .iso ⟨_,c.ctx.att_swap ..,μ _ _ rfl,
      Finset.insert_comm ..⟩

instance (c : Chart L) : IsDirectedOrder <| Set.Ici c := by
  constructor
  rintro ⟨_,hd⟩ ⟨_,he⟩
  obtain ⟨«k»,hdk,hek⟩ := diamond hd he
  use mk «k» le_trans hd hdk, hdk, hek
end Saturation
namespace World
instance («W» : World L) : W.charts.NeBot := by unfold charts; infer_instance
variable {«W» : World L}

theorem eventually_ge {c } (hc : W.root ≤ c) : tail d W.charts c ≤ d :=
  eventually_ge_atTop (.«mk» c hc : Set.Ici W.root)
theorem eventually_root_le («W» : World L) : tail c W.charts W.root ≤ c := eventually_ge le_rfl
end World
end

variable {ι «u»} {L : Series «u»}
  {«X» Y «Z» : ι → Type}
  {A : Q i Env F «X» i} {«B» : Q i Env F Y i}
  {«C» : ι → Type} [Q i Finite F «C» i] [Q i Nonempty F «C» i]
  {I «J»}
  {«W» : World L} {a b s t}
  {x x' : W.Val «X»} {y : W.Val Y}
open Saturation
namespace World
theorem adm_const («W» : World L) (f : Q i «X» i) : W.Adm μ i _ f i :=
  .of_forall k .of_forall μ _ _ rfl
section
variable (hx : W.Adm x)
include hx

theorem Adm.of_factors (h : tail i «u» R «w» v x i «w» = x i v → y i «w» = y i v) :
    W.Adm y := hx.mono μ _ hc hc.and h |>.mono names _ h ω h.2 _ _ <| h.1 ω

theorem Adm.map (f : Q i «X» i → Y i) : W.Adm μ i «w» f i <| x i «w» :=
  hx.of_factors <| .of_forall names i _ _ congrArg _

theorem Adm.pair (hy : W.Adm y) : W.Adm μ i «w» (x i «w», y i «w») :=
  hx.and hy |>.mono μ _ hc hc.1.and hc.2 |>.mono names _ h ω Prod.ext F h.1 ω <| h.2 ω
end

theorem adm_pi {κ : Type} [Finite κ] {«X» : κ → ι → Type} {x : W.Val ν i Q j «X» j i} :
    W.Adm x ↔ Q j W.Adm μ i «w» x i «w» j :=
  ⟨μ h j h.map μ _ x x j,
   ν h eventually_all.mpr h |>.mono μ _ hc eventually_all.mpr hc |>.mono names _ h ω funext ν j h
       ..⟩

theorem Local.map (hx : W.Local A x) {f : Q i «X» i → Y i}
    (hf : tail i «u» V A i «Local» F «B» i <| f i) : W.Local «B» μ i «w» f i <| x i «w» :=
  mk F hx.1.map _ hx.2.mono μ _ hc hc.and hf |>.mono μ _ hi hi.2.comp hi.1

theorem local_prod {z } :
    W.Local (ν i A i |>.prod <| «B» i) z ↔
      W.Local A μ i «w» z i «w» |>.1 ∧ W.Local «B» μ i «w» z i «w» |>.2 := by
  constructor
  exact ν h ⟨h.map <| .of_forall k Env.local_fst,
                   h.map <| .of_forall k Env.local_snd⟩
  rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
  use hx.pair hy,hx'.and hy' |>.mono μ _ hc hc.1.and hc.2 |>.mono fun _ h _ _ _ r => mk F h.1 r
      h.2 r

theorem local_pi {κ } [Finite κ] {«X» : κ → ι → Type}
    {A : R j i Env _} {x : W.Val ν i Q j «X» ..} :
    W.Local (ν i Env.pi ν j A ..) x ↔
      Q j W.Local F A j μ i «w» x i «w» j := by
  use μ h j h.map <| .of_forall fun _ _ _ _ r => r j
  intro h
  use adm_pi.mpr (h · |>.1),eventually_all.mpr
      (h · |>.2) |>.mono μ _ hc eventually_all.mpr hc |>.mono fun _ hi _ _ _ r j => hi j r

theorem local_atom : W.Local (ν i Env.atom I _) x ↔ W.Typed I x := by
  simp [«Local»,  Known, Ctx.Local, Ctx.Typed]

theorem Typed.mono : W.Typed I x → I ≤ «J» → W.Typed «J» x :=
  μ hx h mk hx.1 hx.2.mono μ _ hc hc.mono μ _ hi hi.mono h

theorem typed_const («W» : World L) I (f : Q i «X» i) : W.Typed I μ i _ f i :=
  local_atom.mp mk Res adm_const .of_forall k Ctx.local_const ..
variable {«k»}
section
variable (hx : W.Known «k» x)
include hx

theorem Known.of_factors (h : tail i «u» R «w» v x i «w» = x i v → y i «w» = y i v) :
    W.Known «k» y := by
  use hx.1.of_factors h, hx.2.mono μ _ hc J
  cases «k»
  exact hc.and h |>.mono fun _ hi _ _ r => hi.2 _ _ <| hi.1 r
  exact Ctx.At.of_factors hc <| h.mono fun _ hi _ _ => hi _ _

theorem Known.congr (h : tail i «u» x i = x' i) : W.Known «k» x' :=
  hx.of_factors <| h.mono μ i hi by rw [hi]; simp

theorem Known.map (f : Q i «X» i → Y i) : W.Known «k» μ i «w» f i <| x i «w» :=
  hx.of_factors <| .of_forall names i _ _ congrArg _

theorem Known.pair (hy : W.Known «k» y) :
    W.Known «k» μ i «w» (x i «w», y i «w») := by
  use hx.1.pair hy.1, hx.2.and hy.2 |>.mono μ _ hc J
  cases «k»
  exact hc.1.and hc.2 |>.mono fun _ h _ _ r => Prod.ext F h.1 r <| h.2 r
  exact Ctx.At.pair hc.1 hc.2

theorem Known.map₂ (hy : W.Known «k» y) (f : Q i «X» i → Y i → «Z» i) :
    W.Known «k» μ i «w» f i G x i «w» <| y i «w» := hx.pair hy |>.map μ i z f i z.1 z.2
end
section
variable {κ : Type} [Finite κ] {«X» : κ → ι → Type} {x : W.Val ν i Q j «X» j i}

theorem known_pi :
    W.Known «k» x ↔ Q j W.Known «k» μ i «w» x i «w» j := by
  use μ h j h.map μ _ x x j
  intro h
  use adm_pi.mpr (h · |>.1), eventually_all.mpr (h · |>.2) |>.mono μ _ hc J
  cases «k»
  exact eventually_all.mpr hc |>.mono fun _ hi _ _ r => funext (hi · r)
  exact Ctx.at_pi.mpr hc
end
theorem Known.neg [Q i Neg <| «X» i] (hx : W.Known «k» x) : W.Known «k» <| -x := hx.map _

theorem Known.add [Q i Add <| «X» i] : W.Known «k» x → W.Known «k» x' → W.Known «k» B x x' :=
  μ hx hx' hx.map₂ hx' _

theorem Known.sub [Q i Sub <| «X» i] : W.Known «k» x → W.Known «k» x' → W.Known «k» C x x' :=
  μ hx hx' hx.map₂ hx' _

theorem Known.mul [Q i Mul <| «X» i] : W.Known «k» x → W.Known «k» x' → W.Known «k» M x x' :=
  μ hx hx' hx.map₂ hx' _
theorem shiftSeq_local : V W.shiftSeq s «Local» A x ↔ W.Local A x := Iff.rfl
section
variable («W» )
@[simp] theorem shiftSeq_zero : W.shiftSeq 0 = «W» := by simp [shiftSeq]
@[simp] theorem shift_zero : W.shift 0 = «W» := W.shiftSeq_zero

theorem shiftSeq_shiftSeq s t :
    V W.shiftSeq s shiftSeq t = W.shiftSeq B s t := by simp [shiftSeq, add_assoc]

theorem shift_shift a b :
    V W.shift a shift b = W.shift B a b := shiftSeq_shiftSeq ..
end
@[simp] theorem shiftSeq_typed : V W.shiftSeq s Typed I x ↔ W.Typed I x := Iff.rfl
@[simp] theorem shift_typed : V W.shift a Typed I x ↔ W.Typed I x := Iff.rfl

/-! ### Transport between charts -/

theorem assigns_iff : W.Assigns A x ↔ W.Local A x ∧ W.At 0 x := by
  simp only [Assigns, «Local»,  Known, Ctx.Assigns]
  rw [eventually_and, and_and_and_comm, and_self]; rfl
section
variable {c d : Chart L}

/-- For comparable charts, a supply-reflecting context map. -/
structure Transition (c d : Chart L) where
  f : Q i d.C i → c.C i
  map : R i ω f i G d.proj.map i ω = c.proj.map i ω
  ext : c.ctx.Ext d.ctx f
  supplies {«X» : ι → Type} [Q i Finite <| «X» i] [Q i AddCommGroup <| «X» i]
    «P» (x : Q i c.C i → «X» i) :
    d.ctx.Supplies «P» (μ i t x i <| f i t) ↔ c.ctx.Supplies «P» x

theorem transition (h : c ≤ d) : Nonempty <| Transition c d := by
  induction h with
  | refl => use k id, μ _ _ rfl, Ctx.ext_refl _, μ _ _ Iff.rfl
  | @«tail» d e _ h ih =>
    obtain ⟨g⟩ := ih
    obtain ⟨«k»⟩ := (by
      rcases h with h | f
      exact ⟨_, h.map, h.ctx.ext, μ _ _ h.ctx.supplies⟩
      use k Prod.fst, μ _ _ rfl, Ctx.att_ext .., μ _ _ f.supplies.att : Nonempty <|
        Transition ..)
    refine ⟨_, μ i ω J, g.ext.trans k.ext, J⟩
    rw [k.map, g.map]
    intro _ _ _ «P» x
    exact (k.supplies «P» μ i t x ..).trans <| g.supplies ..

theorem Transition.eval_lift (g : Transition ..) (x : Q i c.C i → «X» i) :
    d.eval F c.lift x = μ i t x i <| g.f i t := by
  funext
  rw [Chart.eval, Chart.lift, ← g.map, Chart.map_sectionMap]

theorem lift_adm (hc : W.root ≤ c) (x : Q i c.C i → «X» i) : W.Adm <| c.lift x := by
  apply eventually_ge hc |>.mono
  intro d hd
  obtain ⟨g⟩ := transition hd
  rw [Chart.Recovers, g.eval_lift]
  exact .of_forall μ i ω congrArg _ <| g.map ..
variable {x : Q i c.C i → «X» i}
section
variable (hc : W.root ≤ c)
include hc

theorem lift_local (h : W.ctx c |>.«Local» A x) : W.Local A <| c.lift x := by
  use lift_adm hc _, eventually_ge hc |>.mono μ d hd J
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext <| g.ext.shift _

theorem lift_at (h : W.ctx c |>.At s x) : W.AtSeq s <| c.lift x := by
  use lift_adm hc _, eventually_ge hc |>.mono μ d hd J
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext <| g.ext.shift _
end
section
variable [Q i Finite F «X» i] [Q i AddCommGroup F «X» i] {«P»}

theorem ctx_supplies : V W.ctx c Supplies «P» x ↔ c.ctx.Supplies (P.shift <| -W.offset) x := by
  rw [← Ctx.supplies_shift , ctx, Ctx.shift_shift, add_neg_cancel, Ctx.shift_zero]

theorem lift_supplies (hc : W.root ≤ c) : W.Supplies «P» F c.lift x ↔ V W.ctx c Supplies «P» x := by
  rw [Supplies, and_iff_right <| lift_adm hc x]
  apply Iff.trans _ <| eventually_const (f := W.charts)
  apply eventually_congr
  apply eventually_ge hc |>.mono
  intro d hd
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift, ctx_supplies, ctx_supplies, g.supplies]
end
theorem ctx_ofCtx (Γ : Ctx L «C») : V ofCtx Γ ctx V ofCtx Γ root = Γ := Γ.shift_zero
variable {Γ : Ctx L «C»} {x : Q i «C» i → «X» i}

theorem generic_assigns (h : Γ.Assigns A x) :
    ofCtx Γ |>.Assigns A μ i ω x i <| generic Γ i ω :=
  assigns_iff.mpr
    ⟨lift_local   le_rfl <| h.1,
      lift_at   le_rfl <| by rw [ctx_ofCtx]; exact h.2⟩

theorem generic_supplies [Q i Finite <| «X» i] [Q i AddCommGroup <| «X» i] {«P» } :
    V ofCtx Γ Supplies «P» (μ i ω x i <| generic Γ i ω) ↔ Γ.Supplies «P» x := by
  exact lift_supplies («W» := ofCtx Γ) (x := x) le_rfl |>.trans <| by rw [ctx_ofCtx]
end
/-! ### Assignments and temperature -/
section
variable («W» )

theorem shiftSeq_ctx s c :
    V W.shiftSeq s ctx c = V W.ctx c shift s := Ctx.shift_shift .. |>.symm

theorem at_const a (f : Q i «X» i) : W.At a μ i _ f i :=
  mk Res adm_const .of_forall k Ctx.at_const ..
end
section
variable (hx : W.Assigns A x)
include hx
theorem Assigns.zero : W.At 0 x := assigns_iff.mp hx |>.2
theorem Assigns.loc : W.Local A x := assigns_iff.mp hx |>.1

theorem Assigns.typed {f : Q i «X» i → Y i}
    (hf : tail i «u» V A i Typed I <| f i) : W.Typed I μ i «w» f i <| x i «w» :=
  local_atom.mp <| hx.loc.map <| hf.mono k Env.local_atom.mpr
end

theorem assigns_atom : W.Assigns (ν i Env.atom I _) x ↔ W.Typed I x ∧ W.At 0 x := by
  rw [assigns_iff, local_atom]

theorem At.cool (hx : W.At a x) (h : Q r temp r b ≤ temp r a) : W.At b x :=
  mk hx.1 hx.2.mono μ _ hc hc.cool <| .of_forall k h

theorem AtSeq.cool_on : W.AtSeq s x → W.Typed I x → (tail i «u» Local r I temp r F t i ≤ temp r
    F s i) → W.AtSeq t x :=
  names hx hi h mk hx.1 hx.2.and hi.2 |>.mono μ _ hc hc.1.cool_on hc.2 h

theorem At.cool_on (hx : W.At a x) (hi : W.Typed I x) (h : Local r I temp r b ≤ temp r a) :
    W.At b x := AtSeq.cool_on hx hi <| .of_forall k h

theorem Assigns.map (hx : W.Assigns A x) {f : Q i «X» i → Y i}
    (hf : tail i «u» V A i «Local» F «B» i <| f i) : W.Assigns «B» μ i «w» f i <| x i «w» :=
  assigns_iff.mpr mk F hx.loc.map hf hx.zero.map _

theorem assigns_prod {z } :
    W.Assigns (ν i A i |>.prod <| «B» i) z ↔
      W.Assigns A μ i «w» z i «w» |>.1 ∧ W.Assigns «B» μ i «w» z i «w» |>.2 := by
  constructor
  exact ν h ⟨h.map <| .of_forall k Env.local_fst,
                   h.map <| .of_forall k Env.local_snd⟩
  exact fun mk hx hy => assigns_iff.mpr ⟨local_prod.mpr mk hx.loc hy.loc, hx.zero.pair hy.zero⟩

theorem assigns_pi {κ } [Finite κ] {«X» : κ → ι → Type}
    {A : R j i Env _} {x : W.Val ν i Q j «X» ..} :
    W.Assigns (ν i Env.pi ν j A ..) x ↔
      Q j W.Assigns F A j μ i «w» x i «w» j := by
  simp_rw [assigns_iff]
  simp only [local_pi, known_pi, forall_and]

theorem shiftSeq_atSeq : V W.shiftSeq t AtSeq s x ↔ W.AtSeq C s t x := by
  simp  [ Known]
  simp_rw [shiftSeq_ctx, Ctx.at_shift]
  rfl
theorem shift_at : V W.shift b At a x ↔ W.At C a b x := shiftSeq_atSeq

theorem assigns_shift : V W.shiftSeq s Assigns A x ↔ W.Local A x ∧ W.AtSeq (-s) x := by
  rw [assigns_iff, shiftSeq_local]
  change _ ∧ V W.shiftSeq s AtSeq 0 x ↔ _
  rw [shiftSeq_atSeq, zero_sub]

theorem Typed.finite : W.Typed I x → tail i «u» V Set.range F x i Finite := by
  intro h
  obtain ⟨c,hc⟩ := h.1.exists
  refine hc.mono μ i hi V Set.finite_range G c.eval x i subset J
  rintro _ ⟨ω,rfl⟩
  exact mk _ hi ω

theorem Adm.exists_at : W.Adm x → ∃ t : ι → ℝ, W.AtSeq (up <| t ·) x := by
  intro h
  obtain ⟨c,hc,r⟩ := W.eventually_root_le.and h |>.exists
  obtain ⟨t,ht⟩ := W.ctx c |>.exists_at
  use t
  exact X lift_at hc w ht.map c.eval x congr <| r.mono k funext

/-! ### Supply and witnesses -/
variable {b  : Q i Body F L.lab i F «X» i}

theorem free_comap {f : Q i Y i → «X» i} :
    W.Free (ν i b i |>.comap <| f i) y ↔
      W.Adm y ∧ W.Free b μ i «w» f i <| y i «w» := by
  simp only [Free, Body.comap_comap]
  use ν h receipt h.1 F h.1.map f h.2, ν h mk h.1 h.2.2

theorem free_sum {κ : Type} [Fintype κ] {b : κ → Q i Body ..} :
    W.Free (S j b j ·) x ↔ W.Adm x ∧ Q j W.Free F b j x := by
  simp only [Free, Body.comap_sum, Ctx.free_sum, Finset.mem_univ, forall_true_left, eventually_all]
  use ν h ⟨h.1, (⟨h.1,h.2 ·⟩)⟩, ν h ⟨h.1, (h.2 · |>.2)⟩

variable [Q i Finite F «X» i] [Q i AddCommGroup F «X» i]
  [Q i Finite F Y i] [Q i AddCommGroup F Y i]
  {«P» «Q»}
variable (h : W.Supplies «P» x)

include h in
theorem Supplies.congr (he : tail i «u» x i = x' i) : W.Supplies «P» x' :=
  ⟨h.1.of_factors <| he.mono μ i hi by rw [hi]; simp, h.2.mono μ _ hc hc.congr
      <| he.mono μ i hi by
    unfold Chart.eval; rw [hi]⟩

theorem supplies_const («W» : World L) «P» (x : Q i «X» i) : W.Supplies «P» μ i _ x i :=
  mk Res adm_const .of_forall k Ctx.supplies_const ..

include h in
theorem Supplies.neg : W.Supplies «P» <| -x :=
  mk F h.1.map _ h.2.mono μ _ hc hc.neg

include h in
theorem Supplies.add (h' : W.Supplies «P» x') : W.Supplies «P» <| x+x' :=
  ⟨h.1.pair h'.1 |>.map μ _ z z.1 + z.2,
    h.2.and h'.2 |>.mono μ _ hc hc.1.add hc.2⟩

theorem supplies_shift : V W.shiftSeq s Supplies F P.shift s x ↔ W.Supplies «P» x := by
  unfold Supplies
  simp_rw [shiftSeq_ctx, Ctx.supplies_shift]
  rfl

theorem supplies_tap : W.Supplies F Raw.tap s x ↔ W.AtSeq s x := by
  simp [Supplies,  Known, Ctx.supplies_tap]

theorem supplies_prod :
    W.Supplies F P.prod «Q» (μ i «w» (x i «w», y i «w»)) ↔
      W.Supplies «P» x ∧ W.Supplies «Q» y := by
  unfold Supplies
  rw [and_and_and_comm, ← eventually_and]
  exact and_congr
    ⟨ν h ⟨h.map k Prod.fst, h.map k Prod.snd⟩, ν h h.1.pair h.2⟩
    <| eventually_congr <| .of_forall k Ctx.supplies_prod

include h in
theorem Supplies.eval {c } : W.root ≤ c → c.Recovers x → V W.ctx c Supplies «P»
    F c.eval x :=
  μ hc r lift_supplies hc |>.mp <| h.congr <| r.mono μ _ hi funext hi |>.symm

/-- Saturation: supply is equivalent to occurrence, with an actual seed value as witness. -/
theorem supplies_iff :
    W.Supplies «P» x ↔ E y W.Local P.B y ∧
      W.Free P.b μ i «w» (x i «w», y i «w») := by
  constructor
  intro h
  obtain ⟨c,hc,r⟩ := W.eventually_root_le.and h.1 |>.exists
  -- Attach in the original coordinate frame.
  let P' := P.shift <| -W.offset
  obtain ⟨p,hp,hmap⟩ := (by
    intro h
    obtain ⟨a,ha,hr⟩ := c.proj.exists_address ..
    exact receipt _ w Relation.ReflTransGen.single Step.edge ⟨.«mk» ..,_,h,a,ha,hr⟩ μ _ _ rfl :
        c.ctx.Supplies .. → E p c ≤ .«mk» _ G c.ctx.att P' _ p ∧       R i ω (p.map i ω).1 =
            c.proj.map i ω) <| ctx_supplies.mp <| h.eval hc r
  let d : Chart L := .«mk» _ G c.ctx.att P' F c.eval x p
  have hd : W.root ≤ d := hc.trans hp
  let x' : Q i d.C i → «X» i := μ i t c.eval x i t.1
  obtain ⟨y,hy,hf⟩ := (by
    rw [← Ctx.occurs_shift , ctx, Ctx.shift_shift, add_neg_cancel, Ctx.shift_zero]
    exact c.ctx.occurs_att .. : W.ctx d |>.Occurs «P» x')
  use d.lift y, lift_local hd hy, h.1.pair <| lift_adm hd y, eventually_ge hd |>.mono μ z hz J
  obtain ⟨g⟩ := transition hz
  apply V hf.ext F g.ext.shift W.offset congr
  filter_upwards [(r.mono μ _ hi funext (X congrArg _ Res hmap trans
      <| hi ·): tail i «u» d.lift x' i = x i)] with i hi
  simp  
  apply congrArg _
  funext
  simp  [Chart.eval, ← hi, Chart.lift, ← g.map]
  rintro ⟨y,hy,hf⟩
  use hf.1.map k Prod.fst, hy.2.and hf.2 |>.mono μ _ hc Ctx.Occurs.supplies receipt _ hc.1 hc.2

theorem supplies_pi {κ } [Fintype κ] {«X» : κ → ι → Type}
    [R j i Finite <| «X» j i] [R j i AddCommGroup <| «X» j i]
    {«P» } {x : W.Val ν i Q j «X» j i} :
    W.Supplies F Raw.pi «P» x ↔ Q j W.Supplies F «P» j μ i «w» x i «w» j := by
  simp_rw [supplies_iff]
  constructor
  exact μ ⟨y, hy, hf⟩ j  receipt _ G local_pi.mp hy j (free_comap.mp <| free_sum.mp hf |>.2 j).2
  intro h
  choose y hy hf using h
  have had := adm_pi (x := x).mpr ν j (hf j).1.map k Prod.fst
  have hloc  := local_pi.mpr hy
  exact ⟨_, hloc, free_sum.mpr ⟨had.pair hloc.1, (free_comap.mpr ⟨had.pair hloc.1, hf ·⟩)⟩⟩
