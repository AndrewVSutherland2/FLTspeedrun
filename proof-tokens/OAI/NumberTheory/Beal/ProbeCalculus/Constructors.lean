-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.RawProbes
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
variable {ι «u»} {L : Series «u»}
  {«X» Y «Z» : ι → Type}
section
variable {b c d b' c' : Q i Body F L.lab i F «X» i}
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
  exact Body.taps_mono _ (by rfl) fun x y (e : x = y) => by rw [e]
  have hs i x y : f .. = f .. - f .. := map_sub G AddMonoidHom.mk' _ F hf i x y
  simpa  [Function.comp_def, hs] using h.diff _ _

theorem Weak.add («k» : Weak L c) : Weak L ν i b i + c i := by
  constructor
  classical
  filter_upwards [h.taps, k.taps] with i hi ki
  obtain ⟨s,hs⟩ := hi
  obtain ⟨t,ht⟩ := ki
  use s ∪ t
  simp_all [Body.taps_union, add_le_add]
  simp
  convert h.shear.add k.shear using 1 <;> exact add_add_add_comm ..
end

theorem weak_sum {κ } p {b : κ → Q i Body _ <| «X» i}
    (h : Q j Weak L <| b j) : Weak L (∑ j ∈ p, b j ·) := by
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
variable [Q i Finite F Y i] [Q i AddCommGroup F Y i]
variable [Q i Finite F «Z» i] [Q i AddCommGroup F «Z» i]
  {b : Q i Body F L.lab i F «X» i}
theorem good_mono {K «X» } [Finite «X»] [AddCommGroup «X»]
    {b : Body K «X»} {d e } : Good b d → d ≤ e → Good b e :=
  μ h «k» .«mk» h.sep h.taps <| h.shear.mono
      «k»
theorem valid_comap (hb : Valid L b) {f : Q i «Z» i → «X» i}
    (add : ∀ i x y, f i B x y = f i x + f i y) (inj : Q i Function.Injective <| f i) :
    Valid L ν i b i |>.comap <| f i :=
  weak hb |>.comap add |>.valid <| valid_sep hb |>.mono μ _ hs hs.comap <| inj _

theorem valid_tap (s : ι → Plane) :
    Valid L ν i Body.tap _ F s i (id : «X» i → «X» i) := by
  intro ε hε
  refine Eventually.of_forall ν i receipt F Body.sep_tap _ ⟨{s i}, by simp⟩ J
  simp  [Body.comap_tap, Function.id_comp, ← Body.tap_pair]
  exact (by
    apply le_antisymm <;> apply Body.tap_mono
    exact fun x y (h : x = y) => by rw [h]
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

namespace Raw
abbrev ofBody (hb : Valid L b) : Raw L «X» where
  Y _ := Unit
  «B» _ := Env.atom default Unit
  addB _ := additiveEnv_atom _
  b i := b i |>.comap Prod.fst
  valid := valid_comap hb (names _ _ _ rfl)
    fun _ _ _ e => Prod.ext e <| Subsingleton.elim ..

abbrev tap (s : ι → Plane) : Raw L «X» := ofBody <| valid_tap s
abbrev shift («P» : Raw L «X») (s : ι → Plane)  :=
  { «P» with b := ν i P.b i |>.shift _, valid := valid_shift P.valid s }
abbrev prod («P» : Raw L «X») («Q» : Raw L Y) : Raw L ν i «X» i × Y i where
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

abbrev pi {κ } [Fintype κ] {«X» : κ → ι → Type}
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
    simpa only [Body.comap_sum, Body.comap_comap, Function.comp_def]
      using Body.sep_pi hi |>.comap names x y e Prod.ext (funext ν j (Prod.mk.inj
          <| congrFun e j).1)
        <| funext ν j (Prod.mk.inj <| congrFun e j).2
