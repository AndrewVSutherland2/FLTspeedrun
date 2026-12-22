module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import OAI.NumberTheory.Beal.Mean.Basic

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact

noncomputable section

namespace OAI.NumberTheory.Beal.Mean

section

variable {X : Type*}

/-- A mean can satisfy any additive family of bounded-cost inequalities
which is weakly feasible one inequality at a time. -/
public theorem solve (S : Set (X → ℝ)) (hz : 0 ∈ S)
    (ha : ∀ f ∈ S, ∀ g ∈ S, ∃ h ∈ S, ∀ x, h x ≤ f x + g x)
    (hw : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ x, 0 ≤ f x + ε) (hb : ∀ f ∈ S, Bdd f) :
    ∃ m : Mean X, ∀ f ∈ S, 0 ≤ m f := by
  obtain ⟨x, -⟩ := hw 0 hz 1 zero_lt_one
  let V : Submodule ℝ (X → ℝ) := {
    carrier := {f | Bdd f}
    zero_mem' := Bdd.const _
    add_mem' := Bdd.add
    smul_mem' := fun c _ h => Bdd.smul h c
  }
  -- Close the tests under positive real scaling, allowing one fixed error
  -- for all scales. Dividing by the scale will remove that error.
  let C : PointedCone ℝ V := {
    carrier := {g | ∃ d : ℝ, ∀ t : ℝ, 0 ≤ t → ∃ f ∈ S, ∀ y, f y ≤ t * g.val y + d}
    zero_mem' := ⟨0, fun _ _ => ⟨0, hz, by simp⟩⟩
    add_mem' := by
      rintro a b ⟨d,hd⟩ ⟨e,he⟩
      refine ⟨d+e, fun t ht => ?_⟩
      obtain ⟨f,hf,hfa⟩ := hd t ht
      obtain ⟨g,hg,hgb⟩ := he t ht
      obtain ⟨h,hh,hhh⟩ := ha f hf g hg
      refine ⟨h, hh, fun y => (hhh y).trans ?_⟩
      change _ ≤ t * (a.val y + b.val y) + _
      rw [mul_add, add_add_add_comm]
      exact add_le_add (hfa y) (hgb y)
    smul_mem' := by
      rintro ⟨r,hr⟩ g ⟨d,hd⟩
      refine ⟨d, fun t ht => ?_⟩
      obtain ⟨f,hf,hfg⟩ := hd (t*r) (mul_nonneg ht hr)
      refine ⟨f,hf,fun y => ?_⟩
      change _ ≤ t * (r * g.val y) + _
      rw [← mul_assoc]
      exact hfg y
  }
  let p : V →ₗ.[ℝ] ℝ := {
    domain := {
      carrier := {g | ∀ y, g.val y = g.val x}
      zero_mem' := fun _ => rfl
      add_mem' := fun h1 h2 y => congrArg₂ (·+·) (h1 y) (h2 y)
      smul_mem' := fun c _ h y => congrArg (c * ·) (h y)
    }
    toFun := {
      toFun := fun g => g.val.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
  }
  have hp : ∀ g : p.domain, g.val ∈ C → 0 ≤ p g := by
    rintro ⟨g,hg⟩ ⟨d,hd⟩
    change 0 ≤ g.val x
    by_contra! h
    obtain ⟨t, ht⟩ := exists_nat_gt ((d+1) / (-g.val x))
    obtain ⟨f,hf,hfg⟩ := hd t (Nat.cast_nonneg _)
    obtain ⟨y,hy⟩ := hw f hf 1 zero_lt_one
    specialize hfg y
    rw [hg y] at hfg
    rw [div_lt_iff₀ (by simpa using h)] at ht
    rw [mul_neg, lt_neg] at ht
    exact ht.not_ge (by
      rw [add_comm d, neg_add, ← sub_eq_add_neg, sub_le_iff_le_add]
      exact (neg_le_iff_add_nonneg.mpr hy).trans hfg)
  have hc : ∀ g : V, (∀ y, 0 ≤ g.val y) → g ∈ C := by
    exact fun g hg => ⟨0, fun t ht => ⟨0,hz, fun y => add_nonneg (mul_nonneg ht (hg y)) le_rfl⟩⟩
  have hdense : ∀ g : V, ∃ z : p.domain, z.val + g ∈ C := by
    intro g
    obtain ⟨d,h⟩ := g.prop
    refine ⟨⟨⟨fun _ => d,Bdd.const d⟩,fun _ => rfl⟩,hc _ fun y => ?_⟩
    change 0 ≤ d + g.val y
    exact neg_le_iff_add_nonneg.mp <| (neg_le_abs (g.val y)).trans (h y)
  obtain ⟨L, hL, hC⟩ := riesz_extension C p hp hdense
  obtain ⟨M,hM⟩ := L.exists_extend
  have eM (g : V) : M g.val = L g := DFunLike.congr_fun hM g
  let m : Mean X := {
    toLinearMap := M
    const' := fun c => (eM _).trans (hL ⟨⟨fun _ => c,Bdd.const c⟩,fun _ => rfl⟩)
    nonneg' := fun hg _ hd => (hC _ (hc ⟨_, Bdd.of_interval hg hd⟩ hg)).trans (eM _).ge
  }
  refine ⟨m, fun f hf => ?_⟩
  refine (hC _ ?_).trans (eM ⟨f,hb f hf⟩).ge
  -- Integer multiples follow by addition. For a real scale t, rounding down
  -- leaves less than one copy of f to absorb into the uniform error d.
  have pow (n : ℕ) : ∃ g ∈ S, ∀ y, g y ≤ n * f y := by
    induction n with
    | zero => exact ⟨0,hz,by simp⟩
    | succ n ih =>
      obtain ⟨g,hg,h⟩ := ih
      obtain ⟨g',hg',h'⟩ := ha g hg f hf
      refine ⟨g',hg',fun y => (h' y).trans ?_⟩
      simpa only [Nat.cast_succ, add_mul, one_mul] using add_le_add_left (h y) _
  obtain ⟨d, hd⟩ := hb f hf
  refine ⟨d, fun t ht => ?_⟩
  obtain ⟨g,hg,h⟩ := pow ⌊t⌋₊
  refine ⟨g,hg,fun y => (h y).trans ?_⟩
  have h₁ : (t-⌊t⌋₊) * (-f y) ≤ d :=
    (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hd y))
        (sub_nonneg.mpr (Nat.floor_le ht))).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans (hd y))
        ((sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t)).le))
  change _ ≤ t * f y + _
  rw [mul_neg, sub_mul, neg_sub] at h₁
  exact (sub_le_iff_le_add').mp h₁

end

open Filter Topology

/-!
## Regular means

We can arrange that means on compact spaces work like regular probabilities for
taking a descending limit of continuous functions. Used to do the monotone
convergence step with rear prices.
-/

section

variable {X : Type*} [TopologicalSpace X]

@[expose] public def Regular (m : Mean X) :=
  ∀ g : ℝ → X → ℝ, (∀ t, Continuous (g t)) → Antitone g →
    ∀ f : X → ℝ, Bdd f → (∀ x, Tendsto (fun t => g t x) atTop (𝓝 (f x))) →
    Tendsto (fun t => m (g t)) atTop (𝓝 (m f))

variable [CompactSpace X]

public theorem bdd_of_continuous {f : X → ℝ} (hf : Continuous f) : Bdd f := by
  obtain ⟨c,hc⟩ := (isCompact_range hf.abs).bddAbove
  exact ⟨c,fun x => hc ⟨x,rfl⟩⟩

public theorem exists_regular (m : Mean X) :
    ∃ n : Mean X, n.Regular ∧ ∀ f : X → ℝ, Continuous f → n f = m f := by
  let S : Set (X → ℝ) :=
    {f | Bdd f ∧ ∃ g : ℝ → X → ℝ, (∀ t, Continuous (g t)) ∧ Antitone g ∧
      (∀ x, Tendsto (fun t => g t x) atTop (𝓝 (f x))) ∧ ∀ t, 0 ≤ m (g t)}
  have single (f : X → ℝ) (hf : Continuous f) (h : 0 ≤ m f) : f ∈ S :=
    ⟨bdd_of_continuous hf, fun _ => f, fun _ => hf, antitone_const,
      fun _ => tendsto_const_nhds, fun _ => h⟩
  have addS : ∀ f ∈ S, ∀ g ∈ S, f + g ∈ S := by
    rintro f ⟨b,g,c,a,l,h⟩ f' ⟨b',g',c',a',l',h'⟩
    exact ⟨b.add b', g + g', fun t => (c t).add (c' t),
      fun _ _ le x => add_le_add (a le x) (a' le x),
      fun x => (l x).add (l' x),
      fun t => by rw [Pi.add_apply,map_add]; exact add_nonneg (h t) (h' t)⟩
  have wit : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ x, 0 ≤ f x + ε := by
    rintro f ⟨-,g,c,a,l,h⟩ ε hε
    let A t := {x | -ε ≤ g t x}
    have cl t : IsClosed (A t) := isClosed_le continuous_const (c t)
    have mono {s t} (hst : s ≤ t) : A t ⊆ A s := fun x hx => le_trans hx (a hst x)
    have ne t : (A t).Nonempty := by
      by_contra hempty
      have low := m.le_const (bdd_of_continuous (c t))
        (fun x => le_of_not_ge (fun hx => hempty ⟨x,hx⟩))
      exact (neg_lt_zero.mpr hε).not_ge ((h t).trans low)
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
      (fun s t => ⟨max s t, mono (le_max_left _ _), mono (le_max_right _ _)⟩)
      ne (fun t => (cl t).isCompact) cl
    exact ⟨x, neg_le_iff_add_nonneg.mp (ge_of_tendsto' (l x) (Set.mem_iInter.mp hx))⟩
  obtain ⟨n,hn⟩ := solve S (single 0 continuous_const (map_zero m).ge)
    (fun _ h _ h' => ⟨_,addS _ h _ h',fun _ => le_rfl⟩) wit (fun _ h => h.1)
  have ge (f : X → ℝ) (c : Continuous f) : m f ≤ n f := by
    have pos := hn _ (single _ (c.sub (continuous_const (y := m f))) (by simp))
    simpa only [map_sub,n.const,sub_nonneg] using pos
  have eq (f : X → ℝ) (c : Continuous f) : n f = m f :=
    le_antisymm (by simpa only [map_neg, neg_le_neg_iff] using ge (-f) c.neg) (ge f c)
  refine ⟨n, ?_, eq⟩
  intro g c a f b l
  have bg t := bdd_of_continuous (c t)
  rw [tendsto_order]
  constructor
  · intro _ h
    refine Eventually.of_forall fun t => h.trans_le (n.mono b (bg t) fun x => ?_)
    exact le_of_tendsto (l x) ((eventually_ge_atTop t).mono fun _ ht => a ht x)
  · intro r hr
    obtain ⟨t,ht⟩ : ∃ t, n (g t) < r := by
      by_contra! h
      have mem : (fun x => f x - r) ∈ S :=
        ⟨b.sub (.const _), fun t x => g t x - r, fun t => (c t).sub continuous_const,
          fun _ _ le x => sub_le_sub_right (a le x) _, fun x => (l x).sub_const r,
          fun t => by rw [m.sub,m.const, ← eq _ (c t)]; exact sub_nonneg.mpr (h t)⟩
      apply hr.not_ge
      simpa only [n.sub,n.const,sub_nonneg] using hn _ mem
    exact (eventually_ge_atTop t).mono fun s hs =>
      lt_of_le_of_lt (n.mono (bg s) (bg t) (a hs)) ht

end

/-- At each index one can sample within any positive error of the mean. -/
public theorem sample {X : Type*} (m : Mean X) {f : X → ℝ} (hf : Bdd f) {ε : ℝ} (he : 0 < ε) :
    ∃ x, f x < m f + ε := by
  by_contra! h
  exact (lt_add_of_pos_right _ he).not_ge (m.const_le hf h)

/-- Impose the Fatou inequalities directly on the product of the sample spaces.
For a single test we may choose each coordinate independently. -/
public theorem product {I : Type} (U : Ultrafilter I) {X : I → Type} (m : ∀ i, Mean (X i)) :
    ∃ M : Mean (∀ i, X i), ∀ (f : ∀ i, X i → ℝ), (∀ i, Bdd (f i)) →
      ∀ g : (∀ i, X i) → ℝ, Bdd g →
      (∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, g z ≤ f i (z i) + ε) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, M g ≤ m i (f i) + ε := by
  let S : Set ((∀ i, X i) → ℝ) :=
    {h | Bdd h ∧ ∃ f : ∀ i, X i → ℝ, (∀ i, Bdd (f i)) ∧
      ∀ z, ∀ᶠ i in U, m i (f i) ≤ h z + f i (z i)}
  have hz : 0 ∈ S := ⟨Bdd.const _, fun _ => 0, fun _ => Bdd.const _, by simp⟩
  have ha : ∀ h ∈ S, ∀ k ∈ S, h + k ∈ S := by
    rintro h ⟨bh,f,b,r⟩ k ⟨bk,g,c,s⟩
    refine ⟨bh.add bk, fun i => f i + g i, fun i => (b i).add (c i), fun z => ?_⟩
    filter_upwards [r z, s z] with i hi hj
    rw [map_add]
    exact (add_le_add hi hj).trans (add_add_add_comm ..).le
  have hw : ∀ h ∈ S, ∀ ε : ℝ, 0 < ε → ∃ z, 0 ≤ h z + ε := by
    rintro h ⟨-,f,b,r⟩ ε hε
    choose z hz using fun i => (m i).sample (b i) hε
    obtain ⟨i,hi⟩ := (r z).exists
    exact ⟨z, by linarith only [hi, hz i]⟩
  obtain ⟨M,hM⟩ := solve S hz (fun _ h _ k => ⟨_,ha _ h _ k,fun _ => le_rfl⟩) hw (fun _ h => h.1)
  refine ⟨M, fun f b g bg r ε hε => ?_⟩
  by_contra h
  have low := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)
  have hh : (fun z => (M g - ε/2) - g z) ∈ S := by
    refine ⟨(Bdd.const _).sub bg, f, b, fun z => ?_⟩
    filter_upwards [low, r z _ (half_pos hε)] with i hi hz
    linarith only [hi, hz]
  have hle := hM _ hh
  rw [M.sub, M.const] at hle
  exact (sub_lt_self _ (half_pos hε)).not_ge (sub_nonneg.mp hle)

variable {J P : Type} {Y : P → J → Type}

public theorem curry_neBot (F : Filter J) (G : Filter P) [F.NeBot] [G.NeBot] :
    (F.curry G).NeBot := by
  refine Filter.neBot_iff.mpr fun h => ?_
  have hf : ∀ᶠ _ in F.curry G, False := by rw [h]; simp
  obtain ⟨_,he⟩ := (eventually_curry_iff.mp hf).exists
  obtain ⟨_,hne⟩ := he.exists
  exact hne

/-- For cold samples, direct the choices by sums of the tests whose means vanish.
Sample near the mean of the sum so that every constituent test vanishes. -/
public theorem cold (F : Filter J) (m : ∀ p j, Mean (Y p j)) [F.NeBot]
    {e : J → ℝ} (he : ∀ j, 0 < e j) (ht : Tendsto e F (𝓝 0)) :
    ∃ (I : Type) (U : Ultrafilter I) (r : I → J), Tendsto r U F ∧
      ∃ x : ∀ p i, Y p (r i), ∀ p (f : ∀ j, Y p j → ℝ),
        (∀ j, Bdd (f j)) → (∀ j y, 0 ≤ f j y) → Tendsto (fun j => m p j (f j)) F (𝓝 0) →
        Tendsto (fun i => f _ (x p i)) U (𝓝 0) := by
  classical
  let Q (p) := {f : ∀ j, Y p j → ℝ //
    (∀ j, Bdd (f j)) ∧ (∀ j y, 0 ≤ f j y) ∧ Tendsto (fun j => m p j (f j)) F (𝓝 0)}
  have qne (p) : Nonempty (Q p) := ⟨fun j => 0, fun j => Bdd.const _, fun j y => le_rfl, by simp⟩
  have qdir (p) : IsDirectedOrder (Q p) := by
    constructor
    rintro ⟨f,b,n,h⟩ ⟨g,c,n',k⟩
    refine ⟨⟨f+g, fun j => (b j).add (c j),
      fun j y => add_nonneg (n j y) (n' j y), ?_⟩,
      fun j y => le_add_of_nonneg_right (n' j y), fun j y => le_add_of_nonneg_left (n j y)⟩
    simpa only [Pi.add_apply,map_add,add_zero] using h.add k
  have qd : IsDirectedOrder (∀ p, Q p) := by
    constructor
    intro x y
    choose z hx hy using fun p => exists_ge_ge (x p) (y p)
    exact ⟨z,hx,hy⟩
  let I := (∀ p, Q p) × J
  let G : Filter I := atTop.curry F
  have : G.NeBot := curry_neBot _ _
  let U := Ultrafilter.of G
  have hu : (U : Filter I) ≤ G := Ultrafilter.of_le _
  have t₁ : Tendsto Prod.fst (U : Filter ((∀ p, Q p) × J)) atTop :=
    tendsto_fst.mono_left (hu.trans curry_le_prod)
  have t₂ : Tendsto Prod.snd (U : Filter ((∀ p, Q p) × J)) F :=
    tendsto_snd.mono_left (hu.trans curry_le_prod)
  choose x hx using fun p (i : I) => (m p i.2).sample ((i.1 p).property.1 i.2) (he i.2)
  refine ⟨I, U, Prod.snd, t₂, x, fun p f b n h => ?_⟩
  let q := Function.update (Classical.arbitrary (∀ p, Q p)) p (⟨f,b,n,h⟩ : Q p)
  have lim : Tendsto (fun i : I => m p i.2 ((i.1 p).val i.2)) U (𝓝 0) :=
    fun s hs => hu (mem_curry_iff.mpr (Eventually.of_forall fun a => (a p).property.2.2 hs))
  have l := lim.add (ht.comp t₂)
  rw [zero_add] at l
  refine squeeze_zero' (.of_forall fun i => n _ _) ?_ l
  filter_upwards [t₁.eventually (eventually_ge_atTop q)] with i hi
  have hgi := hi p
  rw [show q p = _ from Function.update_self ..] at hgi
  exact (hgi i.2 (x p i)).trans (hx p i).le

end OAI.NumberTheory.Beal.Mean
