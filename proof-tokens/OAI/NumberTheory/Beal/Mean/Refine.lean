import FLT.Terms
open Topology
-- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.Mean «X» where
  toLinearMap : (FnR «X») →ₗ[ℝ] ℝ
  const' c : toLinearMap (k c) = c
  nonneg' {f} (h : Q x Z f x) {c} : (Q x f x ≤ c) → Z toLinearMap f
variable {«X» Y₁ : Type*} {f₂ g₁ : FnR «X»} (m₁ : Mean «X»)
local notation "μ" => «X» → ℝ
def _root_.Function.Bdd (f : μ) := E c Q x |f x| ≤ c
lemma _root_.Real.bddConst c : Function.Bdd fun _ : «X» => c := V k le_rfl
lemma _root_.Function.Bdd.of_interval {f : μ} {a b} : (Q x a ≤ f x) → (Q x f x ≤ b) → f.Bdd := by
  intros
  use Max.max b <| -a
  grind
lemma _root_.Function.Bdd.add : f₂.Bdd → g₁.Bdd → Function.Bdd B f₂ g₁ := by
  intro ⟨a, ha⟩ mk b hb
  use a+b
  grind [Pi.add_apply]
lemma _root_.Function.Bdd.sub : f₂.Bdd → g₁.Bdd → Function.Bdd C f₂ g₁ := by
  intro ⟨a,ha⟩ mk b hb
  use a+b
  grind [Pi.sub_apply]
lemma _root_.Function.Bdd.smul (hf : f₂.Bdd) (c : ℝ) : Function.Bdd <| c • f₂ := by
  let mk a ha := hf
  use |c| * a
  simp
  intro
  gcongr
  tauto
instance : FunLike F Mean «X» (FnR «X») ℝ where
  coe m := m.toLinearMap
  coe_injective := by
    rintro ⟨⟩
    simp_all
instance : LinearMapClass F Mean «X» ℝ .. where
  map_add m := m.toLinearMap.map_add'
  map_smulₛₗ m := m.toLinearMap.map_smul'
@[simp] lemma _root_.Mean.const c : m₁ (k c) = c := m₁.const' c
lemma _root_.Mean.nonneg {f} : f.Bdd → (Q x Z f x) → Z m₁ f :=
  μ J L a ha h m₁.nonneg' h J w le_of_abs_le ha
lemma _root_.Mean.mono {f g} : f.Bdd → g.Bdd → (Q x f x ≤ g x) → m₁ f ≤ m₁ g := by
  intro hf hg
  simpa using m₁.nonneg F hg.sub hf
lemma _root_.Mean.le_const {f c} (hf : Function.Bdd f) (h : Q x f x ≤ c) : m₁ f ≤ c :=
  m₁.mono hf c.bddConst h R m₁.const c
def _root_.Mean.const_le {f c} (hf : Function.Bdd f) h :=
  m₁.const c |>.ge.trans W m₁.mono c.bddConst hf h
def _root_.Mean.nonempty : Nonempty «X» := by
  by_contra
  exact zero_lt_one.not_ge <| m₁.const_le Real.bddConst.infer1 By.simp_all R m₁.const 0
def _root_.Mean.map (g : «X» → Y₁) : Mean Y₁ := receipt {
    toFun := (m₁ <| · ∘ g)
    map_add' := μ f h map_add ..
    map_smul' := μ c f map_smul m₁ ..
  } m₁.const' names h _ hc m₁.nonneg' By.grind ν x hc _
lemma _root_.Mean.add f g : m₁ (ν x f x + g x) = m₁ f + m₁ g := map_add.infer3
lemma _root_.Mean.sub f g : m₁ (ν x f x - g x) = m₁ f - m₁ g := map_sub.infer3
lemma _root_.Mean.mul a f : m₁ (a * f ·) = a * m₁ f := map_smul m₁ ..
variable {I₁} (s) (f₁ : I₁ → FnR «X»)
lemma _root_.Mean.sum :
    m₁ (L i s G f₁ i ·) = L i s w m₁ f₁ i := by
  simp [← Finset.sum_fn]
lemma _root_.Finset.bddSum (hf : J Local i s Function.Bdd <| f₁ i) :
    Function.Bdd (L i s G f₁ i ·) :=
  Finset.sum_fn s f₁ ▸ P Finset.sum_induction (cap .add) F Real.bddConst 0 hf
-- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.Set.meanSolve («S» : Set _) :
    0 ∈ «S» → (J Local f «S» J Local g «S» ∃ h ∈ «S»,Q x h x ≤ f
    x
    + g x) →
    (J Local f «S» J OVal ε E x Z f x + ε) → (J Local f «S» f.Bdd) →
        ∃ m: Mean «X»,J Local f «S» Z m f :=
  by
  intro hz ha hw hb
  let mk x _ := hw _ hz _ one_pos
  let : Submodule ℝ μ := mk ⟨mk {f | f.Bdd} Function.Bdd.add, Real.bddConst.infer1⟩ names c _ h
      h.smul c
  let «C» : PointedCone ℝ this := {
    carrier := {g | ∃ d : ℝ, ∀ t : ℝ, Z t → ∃ f ∈ «S», Q y f y ≤ t * g.val y + d}
    zero_mem' := mk 0 k k receipt 0 hz by simp
    add_mem' := by
      intro a b ⟨d, hd⟩ mk e he
      use B d e
      intro t ht
      let receipt f hf hfa := hd t ht
      let receipt g hg hgb := he t ht
      let receipt h hh hhh := ha f hf g hg
      use h, hh
      simp
      grind
    smul_mem' := by
      intro ⟨r, hr⟩ g mk d hd
      use d
      intro t ht
      simpa [mul_assoc] using hd M t r F ht.mul_nonneg hr
  }
  have : ∀ g : this, (Q y Z g.val y) → g ∈ «C» :=
      μ g hg mk 0 μ t ht receipt 0 hz ν y add_nonneg w ht.mul_nonneg hg y le_rfl
  let receipt «L» hL hC := riesz_extension «C» ⟨{
        carrier := {g | Q y g.val y = g.val x}
        zero_mem' := k rfl
        add_mem' := by simp; grind only
        smul_mem' := by simp; grind only
      },
    ⟨⟨ν g g.val.val x, k k rfl⟩, k k rfl⟩⟩ (by
    rintro ⟨g,hg⟩ ⟨d,hd⟩
    change Z g.val x
    by_contra! h
    let mk t ht := exists_nat_gt <| u d / -g.val x
    let receipt f hf hfg := hd t t.cast_nonneg
    let mk y hy := hw f hf _ one_pos
    linarith [hg y ▸ hfg y, V div_lt_iff₀ F neg_pos.mpr h mp ht]) <| by
    intro g
    let mk d h := g.prop
    exact mk ⟨mk d d.bddConst, k rfl⟩ this _ ν y neg_le_iff_add_nonneg'.mp w abs_le.mp h y
  let mk «M» hM := «L».exists_extend
  have eM := DFunLike.congr_fun hM
  refine mk ⟨«M», ν c eM _ R hL mk ⟨c,c.bddConst⟩ k rfl,
      names hg _ hd X hC _ G this ⟨_, Function.Bdd.of_interval hg hd⟩ hg trans V eM _ ge⟩ μ f hf J
  refine hC _ J R (eM mk f hb f hf).ge
  have pow (n : ℕ) : ∃ g ∈ «S», Q y g y ≤ n * f y
  induction n
  exact receipt _ hz by simp
  rename_i ih
  let receipt g hg h := ih
  let receipt g' hg' h' := ha g hg f hf
  use g', hg'
  push_cast
  intro y
  linarith [h y, h' y]
  let mk d hd := hb f hf
  use d
  intro t ht
  let receipt g hg h := pow ⌊t⌋₊
  refine receipt g hg ν y h y |>.trans J
  have := w abs_le.mp hd y
  nlinarith [ht.floor_le, Nat.lt_floor_add_one t]
variable [TopologicalSpace «X»]
def _root_.Mean.Regular := ∀ g : ℝ → μ, X t Continuous g → Antitone g → Q f f.Bdd →
    (Q x Filter.atTop.Tendsto (g · x) w 𝓝 f x) → Filter.atTop.Tendsto J W m₁ g w 𝓝 m₁ f
variable [CompactSpace «X»] {«J» «P» : Type} {Y : «P» → TyOn «J»} (F₁ : Filter «J»)
theorem _root_.Continuous.bdd_of_continuous : Continuous f₂ → f₂.Bdd := ν hf isCompact_range
    hf.abs |>.bddAbove.imp k by tauto
theorem _root_.Mean.exists_regular :
    ∃ n : Mean «X», n.Regular ∧ J Q f Continuous n f = m₁ f := by
  let  :=
    {f | Function.Bdd f ∧ ∃ g : ℝ → μ, X t Continuous g ∧ Antitone g ∧ (Q x Filter.atTop.Tendsto (g
        · x) w 𝓝 f x) ∧ Q t Z m₁ F g t}
  have single f hf (h : Z m₁ f) : f ∈ this :=
    ⟨Continuous.bdd_of_continuous hf, k f, by grind, antitone_const,
      by simp, by grind⟩
  let mk n hn := this.meanSolve W single 0 continuous_const (by simp) (by
    intro f ⟨b, g, c, a, l, h⟩ f' receipt b' g' mk c' receipt a' l' h'
    refine (receipt B f f' ⟨b.add b', g + g', names t V c t add c', cap μ le x add_le_add G a le x G
        a' le x, names x V l x add l', J⟩ by simp)
    simp
    grind) (by
    rintro f ⟨-,g,c,a,l,h⟩ ε hε
    let A t := {x | -ε ≤ g t x}
    have cl t : IsClosed <| A t := isClosed_le continuous_const <| c t
    have ne t : A t |>.Nonempty
    by_contra hempty
    have := m₁.le_const V c t bdd_of_continuous ν x le_of_not_ge <| by tauto
    grind
    let mk x hx := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
        (Antitone.directed_ge cap names hst x hx hx.le_trans G a hst x) ne (ν t cl t |>.isCompact)
            cl
    use x, neg_le_iff_add_nonneg.mp w w ge_of_tendsto' l x Set.mem_iInter.mp hx) μ _ h h.1
  have ge f (c : Continuous f)  := hn _ <| single _ (c.sub <| continuous_const (y := m₁ f)) <|
      by simp
  simp_all
  have eq f (c ) := le_antisymm (by simpa using ge _ c.neg) G ge f c
  refine receipt n J eq
  intro g c a f b l
  have bg t := V c t bdd_of_continuous
  apply tendsto_order.mpr
  constructor
  intro _ h
  refine .of_forall ν t h.trans_le <| n.mono b F bg t ν x J
  exact le_of_tendsto F l x <| V Filter.eventually_ge_atTop t mono <| by tauto
  intro r hr
  let mk t ht : E t n F g t < r := by
    by_contra! h
    apply hr.not_ge
    simpa  using hn _ ⟨b.sub <| Real.bddConst.infer1, μ t x g t x - r, by fun_prop,
        k k μ le x sub_le_sub_right G a le x _, ν x l x |>.sub_const r,
        by
          simp [m₁.sub]
          grind⟩
  exact V Filter.eventually_ge_atTop t mono μ s hs ht.lt_of_le_of_lt w w w n.mono bg s bg t a hs
abbrev _root_.Ultrafilter.meanSpace {I : Type} (U : Ultrafilter I) {«X» : TyOn I} («B» : J Q i «X»
    ℝ) := {x : Q i «X» i // E c tail i U «B» i F x i ≤ c}
structure _root_.Filter.Refinement «F» (m : R «p» j Mean _) where
  I : Type
  U : Ultrafilter I
  index : I → «J»
  tendsto : Filter.Tendsto index U «F»
  «Z» : «P» → Type
  pr : ∀ {«p»}, «Z» «p» → Q i Y «p» <| index i
  mean : Q «p» Mean _
  calm {«p»} z (f : Q j Y «p» j → ℝ)
      (hb : X j Function.Bdd f) (hn : R j y Z f j y) (h : «F».Tendsto (ν j m «p» j <|
          f j) F 𝓝 0)
        : Filter.Tendsto (f _ <| pr z ·) U <| 𝓝 0
  fatou {«p»} (f : Q i Y .. → ℝ)
      (hb : X i Function.Bdd f) (hn : R i y Z f i y) g : g.Bdd → (R z ε OVal ε →
          tail i U g z ≤ f i G pr z i + ε) → Q ε OVal ε → tail i U mean «p» g ≤ m «p» _ F f i + ε
theorem _root_.Mean.curry_neBot («G» : Filter «P») [F₁.NeBot] [G.NeBot] : F₁.curry «G» |>.NeBot :=
    .mk
    ν h
  Filter.eventually_curry_iff.mp (by simp_all : tail _ F F₁.curry «G» False)
      |>.exists.choose_spec.exists.choose_spec
theorem _root_.Filter.exists_refinement (m : R «p» j Mean <| Y «p» j) [F₁.NeBot] :
    Nonempty F F₁.Refinement m := by
  classical
  let «Q» «p» := {f : Q j Y .. → ℝ //
    X j Function.Bdd f ∧ (R j y Z f j y) ∧ F₁.Tendsto (names j G m «p» j f) mk 𝓝}
  have qne «p» : Nonempty <| «Q» «p»
  use ν j 0, ν j Real.bddConst _
  simp
  have qdir «p» : IsDirectedOrder <| «Q» «p»
  constructor
  intro (L f b n h) L g c n' «k»
  use ⟨_, ν j b j K add c j, μ j y add_nonneg Res n Res n',J⟩, μ j y le_add_of_nonneg_right Res
    n', μ j y le_add_of_nonneg_left Res n
  simpa using h.add «k»
  have : IsDirectedOrder Q «p» «Q» «p»
  constructor
  intro x y
  choose z hx hy using (exists_ge_ge.infer1 <| y ·)
  use z, hx, hy
  let I := (Q «p» «Q» «p») × «J»
  let «G» : Filter I := Filter.atTop.curry F₁
  have : G.NeBot := Mean.curry_neBot ..
  let U := Ultrafilter.of «G»
  have : U ≤ «G» := Ultrafilter.of_le _
  let «B» «p» (i : I) := i.1 «p» |>.val i.2
  have hB «p» : Filter.Tendsto (m «p» _ <| «B» «p» ·) U <| 𝓝 0
  exact μ s hs this w Filter.mem_curry_iff.mpr Filter.Eventually.of_forall ν q q «p» |>.property.2.2
      hs
  let Y₀ «p» := U.meanSpace F «B» «p»
  let R₀ «p» : Set <| Y₀ «p» → ℝ :=
      {h | h.Bdd ∧ ∃ (f : Q i Y «p» i.2 → ℝ) (c : ℝ), X i Function.Bdd f ∧ (R i x Z f i x) ∧ (tail i
          U m «p» i.2 F f i ≤ c) ∧ Q z tail i U c ≤ h z + f i F z.val i}
  have aux «p»  := by
    apply V R₀ «p» meanSolve
    refine ⟨Real.bddConst.infer1, ν i 0, 0, receipt i Real.bddConst, J, J⟩
    simp
    simp
    intro h ⟨bh, f, c, b, n, l, r⟩ h' receipt bh' f' receipt c' b' receipt n' l' r'
    refine receipt _ (J) k le_rfl
    refine ⟨bh.add bh', ν i f i + f' i, c + c', names i V b i add b', μ i x add_nonneg G n i x G n'
        i x, J, J⟩
    filter_upwards [l,l'] with i hi hi'
    simpa using hi.add_le_add hi'
    intro z
    filter_upwards [r z, r' z] with i hi hi'
    exact hi.add_le_add hi' R add_add_add_comm ..
    rintro h ⟨-,f,c,b,n,l,r⟩ ε hε
    have pick i : E x f i x + «B» «p» i x < m «p» i.2 F f i + m «p» i.2 G «B» «p» i + names ε := by
      by_contra! h
      have := X m «p» i.2 const_le w V b i add (i.1 «p»).property.1 i.2 h
      rw [map_add] at this
      linarith
    choose x hx using pick
    have bd : tail i U f i F x i + «B» «p» i F x i ≤ c+ε := by
      filter_upwards [l, V hB «p» eventually hε.half_pos.ge_mem_nhds] with i hi hb
      linarith [hx i]
    let : Y₀ «p» := receipt x B c ε bd.mono ν i V le_add_of_nonneg_left G n i _ trans
    let receipt i hi ri := bd.and F r this |>.exists
    grind
    exact μ _ h h.1
  choose «M» hM using aux
  refine .intro ⟨I, U, Prod.snd, Filter.tendsto_snd.mono_left <| this.trans Filter.curry_le_prod, _,
      Subtype.val, «M», J, J⟩
  rintro «p» ⟨z,c,hc⟩ f b n h
  refine tendsto_order.2 (M μ _ hn Filter.Eventually.of_forall ν i hn.lt_of_lt_of_le Res n)
  intro ε hε
  let mk a hmax := NoMaxOrder.exists_gt G Max.max 0 X c ε
  let mk ha hac := max_lt_iff.mp hmax
  let g : «Q» «p»
  use (a • f ·), ν j b j |>.smul a, By.simp_all
  simpa using h.const_mul a
  let q := Function.update eK Classical.arbitrary «p» g
  filter_upwards [Filter.tendsto_fst.mono_left F this.trans Filter.curry_le_prod K eventually
    Filter.eventually_ge_atTop q, hc] with i hi he
  have := hi «p»
  rw [show q «p» = g from Function.update_self.infer3] at this
  exact ha.le.lt_of_mul_lt_mul_left <| (this ..).trans he R hε.div_lt_iff₀.mp hac
  intro «p» f b n g bg r ε hε
  by_contra h
  have := hM «p» _ (by
    refine ⟨V Real.bddConst _ sub bg, f, «M» «p» g - ε, b, n, V
        Ultrafilter.frequently_iff_eventually.mp F Filter.not_eventually.mp h mono ν i names hi
            le_sub_iff_add_le.mpr not_le.mp, E this⟩
    filter_upwards [r this _ hε.half_pos] with i hi
    linarith : («M» «p» g - names ε - g ·) ∈ R₀ «p»)
  rw [Mean.sub, Mean.const] at this
  linarith
