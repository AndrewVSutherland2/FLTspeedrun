-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Mean.Basic
noncomputable section
namespace OAI.NumberTheory.Beal.Mean
section
variable {«X»}
/-- A mean can satisfy any additive family of bounded-cost inequalities
which is weakly feasible one inequality at a time. -/
theorem solve («S»: Set («X» → ℝ)): 0 ∈ «S» → (Local f «S» Local g «S» ∃ h ∈ «S»,Q x h x ≤ f x
    + g x) →
    (Local f «S» ∀ ε: ℝ,OVal ε → E x Z f x + ε) → (Local f «S» Bdd f) →
        ∃ m: Mean «X»,Local f «S» Z m f :=
  by
  intro hz ha hw hb
  obtain ⟨x, -⟩ := hw 0 hz 1 zero_lt_one
  let «V» : Submodule ℝ («X» → ℝ) := {
    carrier := {f | Bdd f}
    zero_mem' := Bdd.const _
    add_mem' := Bdd.add
    smul_mem' := names c _ h Bdd.smul h c
  }
  let «C» : PointedCone ℝ «V» := {
    carrier := {g | ∃ d : ℝ, ∀ t : ℝ, Z t → ∃ f ∈ «S», Q y f y ≤ t * g.val y + d}
    zero_mem' := mk 0 k k receipt 0 hz by simp
    add_mem' := by
      rintro a b ⟨d,hd⟩ ⟨e,he⟩
      refine mk B d e μ t ht J
      obtain ⟨f,hf,hfa⟩ := hd t ht
      obtain ⟨g,hg,hgb⟩ := he t ht
      obtain ⟨h,hh,hhh⟩ := ha f hf g hg
      refine receipt h hh ν y hhh y |>.trans J
      change _ ≤ t * (a.val y + b.val y) + _
      linarith only [hfa y, hgb y]
    smul_mem' := by
      rintro ⟨r,hr⟩ g ⟨d,hd⟩
      refine mk d μ t ht J
      obtain ⟨f,hf,hfg⟩ := hd M t r <| mul_nonneg ht hr
      refine receipt f hf ν y J
      change _ ≤ t * M r F g.val y + _
      grind only
  }
  let p : «V» →ₗ.[ℝ] ℝ := ⟨{
        carrier := {g | Q y g.val y = g.val x}
        zero_mem' := k rfl
        add_mem' := names h1 h2 y congrArg₂ (·+·) F h1 y F h2 y
        smul_mem' := fun c _ h y => congrArg (c * ·) F h y
      },
    {
        toFun := ν g g.val.val x
        map_add' := k k rfl
        map_smul' := k k rfl
      }⟩

  have hc : ∀ g : «V», (Q y Z g.val y) → g ∈ «C» :=
      μ g hg mk 0 μ t ht receipt 0 hz ν y add_nonneg G mul_nonneg ht F hg y le_rfl

  obtain ⟨L, hL, hC⟩ := riesz_extension «C» p (by
    rintro ⟨g,hg⟩ ⟨d,hd⟩
    change Z g.val x
    by_contra! h
    obtain ⟨t, ht⟩ := exists_nat_gt cap u d (-g.val x)
    obtain ⟨f,hf,hfg⟩ := hd t F Nat.cast_nonneg _
    obtain ⟨y,hy⟩ := hw f hf 1 zero_lt_one
    specialize hfg y
    rw [hg y] at hfg
    rw [div_lt_iff₀ (by simpa using h)] at ht
    linarith only [hy, ht, hfg]) (by
    intro g
    obtain ⟨d,h⟩ := g.prop
    refine ⟨mk ⟨k d,Bdd.const d⟩ k rfl,hc _ ν y J⟩
    change Z d + g.val y
    exact neg_le_iff_add_nonneg.mp <| V neg_le_abs F g.val y trans F h y)
  obtain ⟨«M»,hM⟩ := L.exists_extend
  have eM (g : «V») : «M» g.val = L g := DFunLike.congr_fun hM g

  refine mk {
      toLinearMap := «M»
      const' := ν c V eM _ trans (hL mk ⟨k c,Bdd.const c⟩ k rfl)
      nonneg' := names hg _ hd X hC _ G hc ⟨_, Bdd.of_interval hg hd⟩ hg trans V eM _ ge
    } μ f hf J
  refine hC _ J |>.trans (eM mk f hb f hf).ge
  have pow (n : ℕ) : ∃ g ∈ «S», Q y g y ≤ n * f y := by
    induction n with
    | zero => exact receipt 0 hz by simp
    | succ n ih =>
      obtain ⟨g,hg,h⟩ := ih
      obtain ⟨g',hg',h'⟩ := ha g hg f hf
      refine receipt g' hg' ν y h' y |>.trans J
      simpa only [Nat.cast_succ, add_mul, one_mul] using add_le_add_left F h y _
  obtain ⟨d, hd⟩ := hb f hf
  refine mk d μ t ht J
  obtain ⟨g,hg,h⟩ := pow ⌊t⌋₊
  refine receipt g hg ν y h y |>.trans J
  have h₁ :=
    mul_le_mul_of_nonneg_left w V neg_le_abs _ trans hd y
        w sub_nonneg.mpr Nat.floor_le ht |>.trans
      <| mul_le_of_le_one_left w V abs_nonneg _ trans hd y
        <| by linarith only [Nat.lt_floor_add_one t]
  linarith
end

open Filter Topology
/-!
## Regular means

We can arrange that means on compact spaces work like regular probabilities for
taking a descending limit of continuous functions. Used to do the monotone
convergence step with rear prices.
-/

section
variable {«X»} [TopologicalSpace «X»]
def Regular (m : Mean «X») :=
  ∀ g : ℝ → «X» → ℝ, (Q t Continuous <| g t) → Antitone g →
    Q f Bdd f → (Q x Tendsto (g · x) atTop <| 𝓝 <| f x) →
    Tendsto (m ∘ g) atTop w 𝓝 m f

variable [CompactSpace «X»]
theorem bdd_of_continuous {f : «X» → ℝ} : Continuous f → Bdd f := by
  intro hf
  obtain ⟨c,hc⟩ := isCompact_range hf.abs |>.bddAbove
  use c, by
    intro x
    apply hc
    simp

theorem exists_regular (m : Mean «X») :
    ∃ n : Mean «X», n.Regular ∧ Q f Continuous f → n f = m f := by
  let «S»  :=
    {f | Bdd f ∧ ∃ g : ℝ → «X» → ℝ, (Q t Continuous <| g t) ∧ Antitone g ∧
      (Q x Tendsto (g · x) atTop <| 𝓝 <| f x) ∧ Q t Z m F g t}
  have single f hf (h : Z m f) : f ∈ «S» :=
    ⟨bdd_of_continuous hf, Function.const _ f, by grind, antitone_const,
      by simp, by grind⟩
  obtain ⟨n,hn⟩ := solve «S» (single 0 continuous_const <| by simp)
    (fun _ h _ h' => receipt _ ((by
    rintro f ⟨b,g,c,a,l,h⟩ f' ⟨b',g',c',a',l',h'⟩
    use b.add b', g + g', ν t c t |>.add <| c' t, fun _ _ le x => add_le_add G a le x <| a' le
      x, ν x l x |>.add <| l' x
    intro
    simp; grind : Local f «S» Local g «S» f + g ∈ «S») _ h _ h') by simp) (by
    rintro f ⟨-,g,c,a,l,h⟩ ε hε
    let A t := {x | -ε ≤ g t x}
    have cl t : IsClosed <| A t := isClosed_le continuous_const <| c t
    have mono {s t} hst : A t ⊆ A s := μ x hx le_trans hx <| a hst x
    have ne t : A t |>.Nonempty
    by_contra hempty
    have low := m.le_const w bdd_of_continuous c t
      ν x le_of_not_ge (hempty ⟨x,·⟩)
    grind
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
      (μ s t ⟨max s t, mono <| by simp, mono <| by simp⟩)
      ne (ν t cl t |>.isCompact) cl
    use x, neg_le_iff_add_nonneg.mp <| ge_of_tendsto' F l x <| Set.mem_iInter.mp hx) μ _ h h.1
  have ge f (c : Continuous f) : m f ≤ n f
  have pos := hn _ <| single _ (c.sub <| continuous_const (y := m f)) <| by simp
  simp_all
  have eq f (c : Continuous f)  :=
    le_antisymm (by simpa   using ge _ c.neg) <| by grind
  refine receipt n J eq
  intro g c a f b l
  have bg t := bdd_of_continuous <| c t
  rw [tendsto_order]
  constructor
  intro _ h
  refine Eventually.of_forall ν t h.trans_le <| n.mono b F bg t ν x J
  exact le_of_tendsto F l x <| eventually_ge_atTop t |>.mono μ _ ht a ht x
  · intro r hr
    obtain ⟨t,ht⟩ : E t n F g t < r := by
      by_contra! h
      have mem : (f · - r) ∈ «S» :=
        ⟨b.sub <| .const _, μ t x g t x - r, by fun_prop,
          fun _ _ le x => sub_le_sub_right G a le x _, ν x l x |>.sub_const r,
          by
            intro t
            rw [m.sub,m.const, ← eq _ F c t]; grind⟩
      apply hr.not_ge
      simpa only [n.sub,n.const,sub_nonneg] using hn _ mem
    exact eventually_ge_atTop t |>.mono μ s hs lt_of_le_of_lt W n.mono F bg s F bg t F a hs ht
end

section -- Barrier
variable {I : Type} (U : Ultrafilter I) {«X» : I → Type}
abbrev Space («B» : Q i «X» i → ℝ) := {x : Q i «X» i // E c tail i U «B» i F x i ≤ c}
theorem barrier (m: Q i Mean <| «X» i) («B»: Q i «X» i → ℝ): (Q i Bdd <| «B» i) →
    (R i x Z «B» i x) →
    Tendsto (ν i m i <| «B» i) U F 𝓝 0 → ∃ «M» : Mean <| Space U «B»,
      ∀ (f : Q i «X» i → ℝ), (Q i Bdd F f i) → (R i x Z f i x) →
      ∀ g : Space U «B» → ℝ, Bdd g →
      (Q z ∀ ε : ℝ, OVal ε → tail i U g z ≤ f i F z.val i + ε) →
      ∀ ε : ℝ, OVal ε → tail i U «M» g ≤ m i F f i + ε := by
  intro hb hn h0
  let «S» : Set (Space U «B» → ℝ) :=
    {h | Bdd h ∧ ∃ (f : Q i «X» i → ℝ) (c : ℝ),
      (Q i Bdd F f i) ∧ (R i x Z f i x) ∧
      (tail i U m i F f i ≤ c) ∧
      (Q z tail i U c ≤ h z + f i F z.val i)}
  have hz : 0 ∈ «S» := by
    refine ⟨Bdd.const _, ν i 0, 0, ν i Bdd.const _, μ i x le_rfl, J, J⟩
    · exact Eventually.of_forall ν i map_zero _ |>.le
    · simp
  have ha : Local h «S» Local h' «S» h + h' ∈ «S» := by
    rintro h ⟨bh,f,c,b,n,l,r⟩ h' ⟨bh',f',c',b',n',l',r'⟩
    refine ⟨bh.add bh', ν i f i + f' i, c+c', ν i V b i add F b' i,
      μ i x add_nonneg G n i x G n' i x, J, J⟩
    · filter_upwards [l,l'] with i hi hi'
      simpa only [map_add] using add_le_add hi hi'
    · intro z
      filter_upwards [r z, r' z] with i hi hi'
      exact X add_le_add hi hi' trans (add_add_add_comm ..).le
  have hw : Local h «S» ∀ ε : ℝ, OVal ε → E z Z h z + ε := by
    rintro h ⟨-,f,c,b,n,l,r⟩ ε hε
    have pick (i) : E x f i x + «B» i x < m i F f i + m i F «B» i + ε/2 := by
      by_contra! h
      have hle := m i |>.const_le (b i |>.add F hb i) h
      rw [map_add] at hle
      linarith only [hle,hε]
    choose x hx using pick
    have bd : tail i U f i F x i + «B» i F x i ≤ c+ε := by
      filter_upwards [l, h0.eventually w ge_mem_nhds half_pos hε] with i hi hb
      linarith only [hx i, hi, show m i F «B» i ≤ ε/2 from hb]
    let z : Space U «B» := receipt x B c ε bd.mono ν i V le_add_of_nonneg_left G n i _ trans
    obtain ⟨i,hi,ri⟩ := bd.and F r z |>.exists
    grind
  obtain ⟨«M»,hM⟩ := solve «S» hz (fun _ h _ h' => receipt _ (ha _ h _ h') k le_rfl) hw μ _ h h.1
  refine mk «M» fun f b n g bg r ε hε => J
  by_contra h
  have freq := not_eventually.mp h

  have hh : (C F «M» g cap ε 2 - g ·) ∈ «S» := by
    refine ⟨Bdd.const _ |>.sub bg, f, «M» g - ε, b, n,
        V Ultrafilter.frequently_iff_eventually.mp freq mono μ i hi le_sub_iff_add_le.mpr V
            not_le.mp hi le,ν z J⟩
    filter_upwards [r z _ F half_pos hε] with i hi
    linarith only [hi]
  have hle := hM _ hh
  rw [M.sub, M.const] at hle
  linarith
end -- Barrier

variable {«J» «P» : Type} {Y : «P» → «J» → Type}
/-- A refinement of the index filter, sample sequences and means for a family of
mean spaces at each index. -/
structure Refinement «F» (m : R p j Mean _) where
  I : Type
  U : Ultrafilter I
  index : I → «J»
  tendsto : Tendsto index U «F»
  «Z» : «P» → Type
  pr : ∀ {p}, «Z» p → Q i Y p <| index i
  mean : Q p Mean _
  calm {p} z (f : Q j Y p j → ℝ)
      (hb : Q j Bdd <| f j) (hn : R j y Z f j y) (h : Tendsto (ν j m p j <| f j) «F» <| 𝓝 0)
        :
    Tendsto (f _ <| pr z ·) U <| 𝓝 0
  fatou {p} (f : Q i Y .. → ℝ)
      (hb : Q i Bdd <| f i) (hn : R i y Z f i y) g : Bdd g → (Q z Q ε OVal ε →
          tail i U g z ≤ f i G pr z i + ε) → Q ε OVal ε → tail i U mean p g ≤ m p _ F f i + ε

variable («F» : Filter «J»)
theorem curry_neBot («G» : Filter «P») [F.NeBot] [G.NeBot] :
    F.curry «G» |>.NeBot := by
  apply Filter.neBot_iff.mpr
  intro h
  obtain ⟨_,he⟩ := eventually_curry_iff.mp (by rw [h]; simp : tail _ F F.curry «G» False) |>.exists
  obtain ⟨⟩ := he.exists
  assumption

theorem exists_refinement (m : R p j Mean <| Y p j) [F.NeBot] :
    Nonempty <| Refinement «F» m := by
  classical
  let «Q» p := {f : Q j Y .. → ℝ //
    (Q j Bdd <| f j) ∧ (R j y Z f j y) ∧ Tendsto (ν j m p j <| f j) «F» F 𝓝 0}
  have qne p : Nonempty <| «Q» p
  use ν j 0, ν j Bdd.const _
  simp
  have qdir p : IsDirectedOrder <| «Q» p
  constructor
  rintro ⟨f,b,n,h⟩ ⟨g,c,n',«k»⟩
  use ⟨_, ν j b j |>.add <| c j,
    μ j y add_nonneg Res n <| n' ..,J⟩,μ j y le_add_of_nonneg_right
        <| n' ..,μ j y le_add_of_nonneg_left <| n ..
  simpa   using h.add «k»
  have qd : IsDirectedOrder <| Q p «Q» p
  constructor
  intro x y
  choose z hx hy using (exists_ge_ge _ <| y ·)
  use z, hx, hy
  let I := (Q p «Q» p) × «J»
  let «G» : Filter I := atTop.curry «F»
  have : G.NeBot := curry_neBot ..
  let U := Ultrafilter.of «G»
  have hu : U ≤ «G» := Ultrafilter.of_le _
  let «B» p (i : I) := i.1 p |>.val i.2
  have hB p : Tendsto (m p _ <| «B» p ·) U <| 𝓝 0
  exact μ s hs hu <| mem_curry_iff.mpr <| Eventually.of_forall ν q (q p).property.2.2 hs
  choose «M» hM using ν p barrier U _ _
    (ν i (i.1 p).property.1 i.2) (ν i (i.1 p).property.2.1 i.2) <| hB p
  refine .intro ⟨I,U, Prod.snd, tendsto_snd.mono_left <| hu.trans curry_le_prod, _, _, «M», J, hM _⟩
  rintro p ⟨z,c,hc⟩ f b n h
  refine tendsto_order.2 ⟨μ _ hn Eventually.of_forall ν i lt_of_lt_of_le hn <| n .., J⟩
  intro ε hε
  obtain ⟨a,ha,hac⟩ : E a OVal a ∧ c < a * ε
  obtain ⟨a,ha⟩ := exists_gt <| max 0 <| c/ε
  use a, max_lt_iff.mp ha |>.1, div_lt_iff₀ hε |>.mp (max_lt_iff.mp ha).2
  let g : «Q» p
  use (a • f ·), ν j b j |>.smul a, μ j y mul_nonneg ha.le <| n ..
  simpa   using h.const_mul a
  let q := Function.update F Classical.arbitrary _ p g
  filter_upwards [V tendsto_fst.mono_left F hu.trans curry_le_prod eventually <|
    eventually_ge_atTop q, hc] with i hi he
  have hgi := hi p
  rw [show q p = g from Function.update_self ..] at hgi
  exact lt_of_mul_lt_mul_left (hgi .. |>.trans he |>.trans_lt hac) ha.le
