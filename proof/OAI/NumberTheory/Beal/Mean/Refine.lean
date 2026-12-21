module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Mean.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Curry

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

section Barrier

variable {I : Type} (U : Ultrafilter I) {X : I → Type}

private abbrev Space (B : ∀ i, X i → ℝ) := {x : ∀ i, X i // ∃ c, ∀ᶠ i in U, B i (x i) ≤ c}

private theorem barrier (m : ∀ i, Mean (X i)) (B : ∀ i, X i → ℝ) (hb : ∀ i, Bdd (B i))
    (hn : ∀ i x, 0 ≤ B i x) (h0 : Tendsto (fun i => m i (B i)) U (𝓝 0)) :
    ∃ M : Mean (Space U B),
      ∀ (f : ∀ i, X i → ℝ), (∀ i, Bdd (f i)) → (∀ i x, 0 ≤ f i x) →
      ∀ g : Space U B → ℝ, Bdd g →
      (∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, g z ≤ f i (z.val i) + ε) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, M g ≤ m i (f i) + ε := by
  let S : Set (Space U B → ℝ) :=
    {h | Bdd h ∧ ∃ (f : ∀ i, X i → ℝ) (c : ℝ),
      (∀ i, Bdd (f i)) ∧ (∀ i x, 0 ≤ f i x) ∧
      (∀ᶠ i in U, m i (f i) ≤ c) ∧
      (∀ z, ∀ᶠ i in U, c ≤ h z + f i (z.val i))}
  have hz : 0 ∈ S := by
    refine ⟨Bdd.const _, fun i => 0, 0, fun i => Bdd.const _, fun i x => le_rfl, ?_, ?_⟩
    · exact Eventually.of_forall (fun i => (map_zero _).le)
    · simp
  have ha : ∀ h ∈ S, ∀ h' ∈ S, h + h' ∈ S := by
    rintro h ⟨bh,f,c,b,n,l,r⟩ h' ⟨bh',f',c',b',n',l',r'⟩
    refine ⟨bh.add bh', fun i => f i + f' i, c+c', fun i => (b i).add (b' i),
      fun i x => add_nonneg (n i x) (n' i x), ?_, ?_⟩
    · filter_upwards [l,l'] with i hi hi'
      simpa only [map_add] using add_le_add hi hi'
    · intro z
      filter_upwards [r z, r' z] with i hi hi'
      exact (add_le_add hi hi').trans (add_add_add_comm ..).le
  have hw : ∀ h ∈ S, ∀ ε : ℝ, 0 < ε → ∃ z, 0 ≤ h z + ε := by
    rintro h ⟨-,f,c,b,n,l,r⟩ ε hε
    -- Choose a point costing less than the mean plus half the error.
    -- The barrier mean eventually fits in the other half.
    have pick (i) : ∃ x, f i x + B i x < m i (f i) + m i (B i) + ε/2 := by
      by_contra! h
      have hle := (m i).const_le ((b i).add (hb i)) h
      rw [map_add] at hle
      exact (lt_add_of_pos_right _ (half_pos hε)).not_ge hle
    choose x hx using pick
    have bd : ∀ᶠ i in U, f i (x i) + B i (x i) ≤ c+ε := by
      filter_upwards [l, h0.eventually (ge_mem_nhds (half_pos hε))] with i hi hb
      refine (hx i).le.trans ((add_le_add_left (add_le_add hi hb) _).trans_eq ?_)
      rw [add_assoc, add_halves]
    let z : Space U B := ⟨x,c+ε,bd.mono fun i h =>
      (le_add_of_nonneg_left (n i _)).trans h⟩
    obtain ⟨i,hi,ri⟩ := (bd.and (r z)).exists
    have hf : f i (z.val i) ≤ c + ε := (le_add_of_nonneg_right (hn i _)).trans hi
    have aux := ri.trans (add_le_add_right hf _)
    rw [add_left_comm] at aux
    exact ⟨z, by simpa using aux⟩
  obtain ⟨M,hM⟩ := solve S hz (fun _ h _ h' => ⟨_,ha _ h _ h',fun _ => le_rfl⟩) hw (fun _ h => h.1)
  refine ⟨M, fun f b n g bg r ε hε => ?_⟩
  by_contra h
  have freq : ∃ᶠ i in U, ¬ M g ≤ m i (f i) + ε := not_eventually.mp h
  have low : ∀ᶠ i in U, m i (f i) ≤ M g - ε :=
    (Ultrafilter.frequently_iff_eventually.mp freq).mono fun i hi =>
      le_sub_iff_add_le.mpr (not_le.mp hi).le
  have hh : (fun z => (M g - ε/2) - g z) ∈ S := by
    refine ⟨(Bdd.const _).sub bg, f, M g - ε, b, n, low, fun z => ?_⟩
    filter_upwards [r z _ (half_pos hε)] with i hi
    rw [sub_add, sub_sub, sub_le_sub_iff_left]
    grind_linarith
  have hle := hM _ hh
  rw [M.sub, M.const] at hle
  exact (sub_lt_self _ (half_pos hε)).not_ge (sub_nonneg.mp hle)

end Barrier

variable {J P : Type} {Y : P → J → Type}

/-- A refinement of the index filter, sample sequences and means for a family of
mean spaces at each index. -/
public structure Refinement (F : Filter J) (m : ∀ p j, Mean (Y p j)) where
  I : Type
  U : Ultrafilter I
  index : I → J
  tendsto : Tendsto index U F
  Z : P → Type
  pr : ∀ {p}, Z p → ∀ i, Y p (index i)
  mean : ∀ p, Mean (Z p)
  calm {p} (z : Z p) (f : ∀ j, Y p j → ℝ)
      (hb : ∀ j, Bdd (f j)) (hn : ∀ j y, 0 ≤ f j y) (h : Tendsto (fun j => m p j (f j)) F (𝓝 0)) :
    Tendsto (fun i => f _ (pr z i)) U (𝓝 0)
  fatou {p} (f : ∀ i, Y p (index i) → ℝ)
      (hb : ∀ i, Bdd (f i)) (hn : ∀ i y, 0 ≤ f i y) (g : Z p → ℝ) (hg : Bdd g)
      (h : ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, g z ≤ f i (pr z i) + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, mean p g ≤ m p _ (f i) + ε

public theorem curry_neBot (F : Filter J) (G : Filter P) [F.NeBot] [G.NeBot] :
    (F.curry G).NeBot := by
  refine Filter.neBot_iff.mpr fun h => ?_
  have hf : ∀ᶠ _ in F.curry G, False := by rw [h]; simp
  obtain ⟨_,he⟩ := (eventually_curry_iff.mp hf).exists
  obtain ⟨_,hne⟩ := he.exists
  exact hne

public theorem exists_refinement (F : Filter J) (m : ∀ p j, Mean (Y p j)) [F.NeBot] :
    Nonempty (Refinement F m) := by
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
  let B (p) (i : I) := (i.1 p).val i.2
  have hB (p) : Tendsto (fun i => m p _ (B p i)) U (𝓝 0) := by
    exact fun s hs => hu (mem_curry_iff.mpr (Eventually.of_forall fun q => (q p).property.2.2 hs))
  choose M hM using fun p => barrier U (fun i => m p _) (B p)
    (fun i => (i.1 p).property.1 i.2) (fun i => (i.1 p).property.2.1 i.2) (hB p)
  refine ⟨⟨I,U, Prod.snd, t₂, (fun p => Space U (B p)), (fun z => z.val), M, ?_, hM _⟩⟩
  rintro p ⟨z,c,hc⟩ f b n h
  change Tendsto (fun i => f _ (z i)) U (𝓝 0)
  refine tendsto_order.2 ⟨fun _ hn => Eventually.of_forall fun i => lt_of_lt_of_le hn (n _ _), ?_⟩
  intro ε hε
  obtain ⟨a,ha,hac⟩ := exists_pos_lt_mul hε c
  let g : Q p := ⟨fun j => a • f j, fun j => (b j).smul a,
    fun j y => mul_nonneg ha.le (n j y), by
      simpa only [map_smul,smul_eq_mul,mul_zero] using h.const_mul a⟩
  let q := Function.update (Classical.arbitrary (∀ p, Q p)) p g
  filter_upwards [t₁.eventually (eventually_ge_atTop q), hc] with i hi he
  have hgi := hi p
  rw [show q p = g from Function.update_self ..] at hgi
  exact lt_of_mul_lt_mul_left (((hgi i.2 (z i)).trans he).trans_lt hac) ha.le

end OAI.NumberTheory.Beal.Mean
