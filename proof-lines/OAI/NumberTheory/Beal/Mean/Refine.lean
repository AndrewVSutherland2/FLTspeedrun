-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import FLT.Terms
open Topology
  -- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.Mean X where
  toLinearMap : FnR X →ₗ[ℝ] ℝ
  const' c : toLinearMap (fun _ => c) = c
  nonneg' {f} (h : ∀ x, 0 ≤ f x) {c} : (∀ x, f x ≤ c) → 0 ≤ toLinearMap f
variable {X Y₁ : Type*} {f₂ g₁ : FnR X} (m₁ : Mean X)
def _root_.Function.Bdd (f : X → ℝ) :=
  ∃ c, ∀ x, |f x| ≤ c
lemma _root_.Real.bddConst c : Function.Bdd fun _ : X => c :=
  .intro _ fun _ => le_rfl
lemma _root_.Function.Bdd.of_interval {f : X → ℝ} {a b} :
    (∀ x, a ≤ f x) → (∀ x, f x ≤ b) → f.Bdd := by
  intros
  exact ⟨Max.max b <| -a, by grind⟩
lemma _root_.Function.Bdd.add : f₂.Bdd → g₁.Bdd → Function.Bdd (f₂ + g₁) :=
    fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by grind [Pi.add_apply]⟩
lemma _root_.Function.Bdd.sub : f₂.Bdd → g₁.Bdd → Function.Bdd (f₂ - g₁) :=
    fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by grind [Pi.sub_apply]⟩
lemma _root_.Function.Bdd.smul (hf : f₂.Bdd) (c : ℝ) : Function.Bdd <| c • f₂ := by
  let ⟨a, ha⟩ := hf
  exact ⟨|c| * a, fun x => (abs_mul c (f₂ x)).trans_le
    (mul_le_mul_of_nonneg_left (ha x) (abs_nonneg c))⟩
instance : FunLike (Mean X) (FnR X) ℝ
    where
  coe m := m.toLinearMap
  coe_injective := by
    rintro ⟨⟩
    simp_all
instance : LinearMapClass (Mean X) ℝ ..
    where
  map_add m := m.toLinearMap.map_add'
  map_smulₛₗ m := m.toLinearMap.map_smul'
@[simp]
lemma _root_.Mean.const c : m₁ (fun _ => c) = c :=
  m₁.const' c
lemma _root_.Mean.nonneg {f} : f.Bdd → (∀ x, 0 ≤ f x) → 0 ≤ m₁ f := fun ⟨a, ha⟩ h =>
  m₁.nonneg' h fun xc => le_of_abs_le (ha xc)
lemma _root_.Mean.mono {f g} : f.Bdd → g.Bdd → (∀ x, f x ≤ g x) → m₁ f ≤ m₁ g :=
    fun hf hg => by simpa using m₁.nonneg (hg.sub hf)
section
variable {f c} (hf : Function.Bdd f)
def _root_.Mean.le_const (h : ∀ x, f x ≤ c) := Trans.trans (m₁.mono hf c.bddConst h) (m₁.const c)
def _root_.Mean.const_le h :=
  m₁.const c |>.ge.trans (m₁.mono c.bddConst hf h)
end
def _root_.Mean.nonempty : Nonempty X := by
  by_contra
  exact
    zero_lt_one.not_ge <|
      Trans.trans (m₁.const_le Real.bddConst.infer1 (by simp_all)) (m₁.const 0)
def _root_.Mean.map (g : X → Y₁) : Mean Y₁ :=
  ⟨{  toFun := (m₁ <| · ∘ g)
      map_add' := fun f h => map_add ..
      map_smul' := fun c f => map_smul m₁ .. }, m₁.const', fun h _ hc =>
    m₁.nonneg' (by grind) fun x => by solve_by_elim⟩
lemma _root_.Mean.add f g : m₁ (fun x => f x + g x) = m₁ f + m₁ g :=
  map_add.infer3
lemma _root_.Mean.sub f g : m₁ (fun x => f x - g x) = m₁ f - m₁ g :=
  map_sub.infer3
lemma _root_.Mean.mul a f : m₁ (a * f ·) = a * m₁ f :=
  map_smul m₁ ..
variable {I₁} (s) (f₁ : I₁ → FnR X)
lemma _root_.Mean.sum : m₁ (∑ i ∈ s, f₁ i ·) = ∑ i ∈ s, m₁ (f₁ i) := by simp [← Finset.sum_fn]
lemma _root_.Finset.bddSum (hf : ∀ i ∈ s, Function.Bdd <| f₁ i) :
    Function.Bdd (∑ i ∈ s, f₁ i ·) :=
  Finset.sum_fn s f₁ ▸
    Finset.sum_induction _ _ (fun _ _ => .add) Real.bddConst.infer1
      hf
        -- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.Set.meanSolve (S : Set _) :
    0 ∈ S →
      (∀ f ∈ S, ∀ g ∈ S, ∃ h ∈ S, ∀ x, h x ≤ f x + g x) →
        (∀ f ∈ S, ∀ ε, 0 < ε → ∃ x, 0 ≤ f x + ε) →
          (∀ f ∈ S, f.Bdd) → ∃ m : Mean X, ∀ f ∈ S, 0 ≤ m f := by
  intro hz ha hw hb
  let ⟨x, _⟩ := hw _ hz _ one_pos
  let : Submodule ℝ (X → ℝ) :=
    ⟨⟨⟨{f | f.Bdd}, Function.Bdd.add⟩, Real.bddConst.infer1⟩, fun c _ h => h.smul c⟩
  let C : PointedCone ℝ this :=
    { carrier := {g | ∃ d : ℝ, ∀ t : ℝ, 0 ≤ t → ∃ f ∈ S, ∀ y, f y ≤ t * g.val y + d}
      zero_mem' := ⟨0, fun _ _ => ⟨0, hz, by simp⟩⟩
      add_mem' := by
        intro a b ⟨d, hd⟩ ⟨e, he⟩
        use d + e
        intro t ht
        let ⟨f, hf, hfa⟩ := hd t ht
        let ⟨g, hg, hgb⟩ := he t ht
        let ⟨h, hh, hhh⟩ := ha f hf g hg
        use h, hh
        simp
        grind only
      smul_mem' := by
        intro ⟨r, hr⟩ g ⟨d, hd⟩
        exact ⟨d, fun t ht => by simpa [mul_assoc] using hd (t * r) (by positivity)⟩ }
  have : ∀ g : this, (∀ y, 0 ≤ g.val y) → g ∈ C := fun g hg =>
    ⟨0, fun t ht => ⟨0, hz, fun y => add_nonneg (ht.mul_nonneg (hg y)) le_rfl⟩⟩
  let ⟨L, hL, hC⟩ :=
    riesz_extension C
        ⟨{  carrier := {g | ∀ y, g.val y = g.val x}
            zero_mem' := fun _ => rfl
            add_mem' := by simp; grind only
            smul_mem' := by simp; grind only },
          ⟨⟨fun g => g.val.val x, fun _ _ => rfl⟩, fun _ _ => rfl⟩⟩
        (by
          rintro ⟨g, hg⟩ ⟨d, hd⟩
          change 0 ≤ g.val x
          by_contra! h
          let ⟨t, ht⟩ := exists_nsmul_lt h (-d - 1)
          rw [nsmul_eq_mul] at ht
          let ⟨f, hf, hfg⟩ := hd t t.cast_nonneg
          let ⟨y, hy⟩ := hw f hf _ one_pos
          linarith [hg y ▸ hfg y]) <|
      by
      intro g
      let ⟨d, h⟩ := g.prop
      exact
        ⟨⟨⟨d, d.bddConst⟩, by simp⟩,
          this _ fun y => neg_le_iff_add_nonneg'.mp (abs_le.mp (h y))⟩
  let ⟨M, hM⟩ := L.exists_extend
  have eM := DFunLike.congr_fun hM
  refine
    ⟨⟨M, fun c => Trans.trans (by solve_by_elim) (hL ⟨⟨c, c.bddConst⟩, fun _ => rfl⟩),
      fun hg _ hd =>
        (hC _ (this ⟨_, Function.Bdd.of_interval hg hd⟩ hg)).trans eM.infer1.ge⟩,
      fun f hf => ?_⟩
  refine Trans.trans (hC _ ?_) (eM ⟨f, hb f hf⟩).ge
  let ⟨d, hd⟩ := hb f hf
  use d
  intro t ht
  rw [← Int.fract_add_floor t, ← natCast_floor_eq_intCast_floor ht]
  induction ⌊t⌋₊
  · refine ⟨_, hz, fun y => ?_⟩
    simp
    have := abs_le.mp (hd y)
    nlinarith [Int.fract_nonneg t, Int.fract_lt_one t]
  rename_i ih
  let ⟨g, hg, h⟩ := ih
  let ⟨g', hg', h'⟩ := ha g hg f hf
  use g', hg'
  push_cast
  exact fun y => by linarith [h y, h' y]
variable [TopologicalSpace X]
def _root_.Mean.Regular :=
  ∀ g : ℝ → X → ℝ,
    (∀ t, Continuous <| g t) →
      Antitone g →
        ∀ f,
          f.Bdd →
            (∀ x, Filter.atTop.Tendsto (g · x) (𝓝 (f x))) →
              Filter.atTop.Tendsto (m₁ ∘ g) (𝓝 (m₁ f))
variable [CompactSpace X] {J P : Type} {Y : P → TyOn J} (F₁ : Filter J)
theorem _root_.Continuous.bdd_of_continuous : Continuous f₂ → f₂.Bdd := fun hf =>
  isCompact_range hf.abs |>.bddAbove.imp fun _ h x => h (Set.mem_range_self x)
theorem _root_.Mean.exists_regular : ∃ n : Mean X, n.Regular ∧ ∀ f, Continuous f → n f = m₁ f := by
  let :=
    {f |
      Function.Bdd f ∧
        ∃ g : ℝ → X → ℝ,
          (∀ t, Continuous <| g t) ∧
            Antitone g ∧ (∀ x, Filter.atTop.Tendsto (g · x) (𝓝 (f x))) ∧ ∀ t, 0 ≤ m₁ (g t)}
  have single f hf (h : 0 ≤ m₁ f) : f ∈ this :=
    ⟨Continuous.bdd_of_continuous hf, fun _ => f, by solve_by_elim, antitone_const, by simp,
      by solve_by_elim⟩
  let ⟨n, hn⟩ :=
    this.meanSolve (single 0 continuous_const (by simp))
      (by
        intro f ⟨b, g, c, a, l, h⟩ f' ⟨b', g', .intro c' ⟨a', l', h'⟩⟩
        refine
          ⟨f + f',
            ⟨b.add b', g + g', fun t => (c t).add <| c' t, a.add a', fun x => (l x).add <| l' x,
              ?_⟩,
            by simp⟩
        simp
        grind)
      (by
        rintro f ⟨-, g, c, a, l, h⟩ ε hε
        let A t := {x | -ε ≤ g t x}
        have cl t : IsClosed <| A t := isClosed_le continuous_const <| by solve_by_elim
        have ne t : A t |>.Nonempty
        by_contra hempty
        have := m₁.le_const (c t).bdd_of_continuous fun x => le_of_not_ge <| by tauto
        grind
        let ⟨x, hx⟩ :=
          IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
            (Antitone.directed_ge fun _ _ hst x hx => hx.le_trans (a hst x)) ne
            (fun t => cl t |>.isCompact) cl
        use x, neg_le_iff_add_nonneg.mp (ge_of_tendsto' (l x) (Set.mem_iInter.mp hx)))
      fun _ h => h.1
  have ge f (c : Continuous f) :=
    hn.infer1 <| single _ (c.sub <| continuous_const (y := m₁ f)) <| by simp
  simp at ge
  have eq f (c) := le_antisymm (by simpa using ge _ c.neg) (ge f c)
  refine ⟨n, fun g c a f b l => ?_, eq⟩
  have bg t := (c t).bdd_of_continuous
  refine
    tendsto_atTop_isGLB (fun _ _ h =>
      n.mono (by solve_by_elim) (by solve_by_elim) (by solve_by_elim)) <| .intro ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact n.mono b (by solve_by_elim) (a.le_of_tendsto (tendsto_pi_nhds.mpr l) t)
  simp [upperBounds, lowerBounds, eq _ c.infer1]
  intro r h
  simpa using
    hn _
      ⟨b.sub <| Real.bddConst.infer1, fun t x => g t x - r, by fun_prop, fun _ _ le =>
        sub_le_sub_right (by solve_by_elim) _, fun x => l x |>.sub_const r,
          by simpa [m₁.sub] using h⟩
structure _root_.Filter.Refinement F (m : ∀ p j, Mean _) where
  I : Type
  U : Ultrafilter I
  index : I → J
  tendsto : Filter.Tendsto index U F
  Z : P → Type
  pr : ∀ {p}, Z p → ∀ i, Y p <| index i
  mean : ∀ p, Mean _
  calm {p} z (f : ∀ j, Y p j → ℝ) : (∀ j, Function.Bdd <| f j) → (∀ j y, 0 ≤ f j y) → (F.Tendsto
      (fun j => m p j <| f j) (𝓝 0)) → Filter.Tendsto (f _ <| pr z ·) U (𝓝 0)
  fatou {p} (f : ∀ i, Y .. → ℝ) (hb : ∀ i, Function.Bdd <| f i) (hn : ∀ i y, 0 ≤ f i y) g :
    g.Bdd →
      (∀ z ε, 0 < ε → ∀ᶠ i in U, g z ≤ f i (pr z i) + ε) →
        ∀ ε, 0 < ε → ∀ᶠ i in U, mean p g ≤ m p _ (f i) + ε
variable [F₁.NeBot]
theorem _root_.Mean.curry_neBot (G : Filter P) [G.NeBot] : F₁.curry G |>.NeBot :=
  .mk fun h =>
    Filter.eventually_curry_iff.mp
        ((by simp_all) : ∀ᶠ _ in F₁.curry G, False) |>.exists.choose_spec.exists.choose_spec
theorem _root_.Filter.exists_refinement (m : ∀ p j, Mean <| Y p j) :
    Nonempty (F₁.Refinement m) := by
  let Q p :=
    { f : ∀ j, _ //
      (∀ j, Function.Bdd <| f j) ∧
        (∀ j y, 0 ≤ f j y) ∧ F₁.Tendsto (fun j => m p j <| f j) (𝓝 0) }
  have qne p : Nonempty <| Q p := ⟨0, fun j => Real.bddConst.infer1, by simp⟩
  have qdir p : IsDirectedOrder <| Q p
  exact ⟨fun ⟨f, b, n, h⟩ ⟨g, c, n', k⟩ => by
    use ⟨_, fun j => (b j).add (by solve_by_elim),
      fun j y => add_nonneg (by solve_by_elim) n'.infer2, ?_⟩, fun j y =>
      le_add_of_nonneg_right (by solve_by_elim), fun j y => le_add_of_nonneg_left (by solve_by_elim)
    simpa using h.add k⟩
  let I := (∀ p, Q p) × J
  let G : Filter I := (Filter.pi fun _ => Filter.atTop).curry F₁
  have : G.NeBot := Mean.curry_neBot ..
  let U := Ultrafilter.of G
  have : U ≤ G := Ultrafilter.of_le.infer1
  let B p (i : I) := i.1 p |>.val i.2
  have hB p : Filter.Tendsto (m p _ <| B p ·) U <| 𝓝 0
  exact fun s hs =>
    this
      (Filter.mem_curry_iff.mpr (Filter.Eventually.of_forall fun q => q p |>.property.2.2 hs))
  let Y₀ p := { x : ∀ i, Y p i.2 // ∃ c, ∀ᶠ i in U, B p i (x i) ≤ c }
  let R₀ p : Set <| Y₀ p → ℝ :=
    {h |
      h.Bdd ∧
        ∃ (f : ∀ i, Y p i.2 → ℝ) (c : ℝ),
          (∀ i, Function.Bdd <| f i) ∧
            (∀ i x, 0 ≤ f i x) ∧
              (∀ᶠ i in U, m p i.2 (f i) ≤ c) ∧ ∀ z, ∀ᶠ i in U, c ≤ h z + f i (z.val i)}
  have aux p := by
    apply (R₀ p).meanSolve
    exact ⟨Real.bddConst.infer1, 0, 0, fun i => Real.bddConst.infer1, by simp, by simp⟩
    intro h ⟨bh, f, c, b, n, l, r⟩ h' ⟨bh', f', .intro c' <| .intro b' ⟨n', l', r'⟩⟩
    refine ⟨_, ?_, fun _ => le_rfl⟩
    refine
      ⟨bh.add bh', _, c + c', fun i => (b i).add <| b' i, fun i x =>
        add_nonneg (by solve_by_elim) (by solve_by_elim), ?_, ?_⟩
    filter_upwards [l, l'] with i hi hi'
    simpa using by linarith
    intro z
    filter_upwards [r z, r' z] with i hi hi'
    exact Trans.trans (hi.add_le_add hi') (add_add_add_comm ..)
    rintro h ⟨-, f, c, b, n, l, r⟩ ε hε
    have pick i : ∃ x, f i x + B p i x < m p i.2 (f i) + m p i.2 (B p i) + ε / 2 := by
      by_contra! h
      have := (m p i.2).const_le ((b i).add ((i.1 p).property.1 i.2)) h
      rw [map_add] at this
      linarith
    choose x hx using pick
    have bd : ∀ᶠ i in U, f i (x i) + B p i (x i) ≤ c + ε := by
      filter_upwards [l, (hB p).eventually hε.half_pos.ge_mem_nhds] with i hi hb
      grind
    let ⟨i, hi, ri⟩ := bd.and (r ⟨x, c + ε, bd.mono fun i => by grind⟩) |>.exists
    grind
    exact fun _ h => h.1
  choose M hM using aux
  refine
    .intro
      <| .mk I U Prod.snd (Filter.tendsto_snd.mono_left <| this.trans Filter.curry_le_prod) _
        Subtype.val M ?_ ?_
  rintro p ⟨z, c, hc⟩ f b n h
  refine tendsto_order.2 ⟨fun _ hn => Filter.Eventually.of_forall fun i =>
      by grind, fun ε hε => ?_⟩
  let ⟨a, hmax⟩ := NoMaxOrder.exists_gt (Max.max 0 (c / ε))
  let ⟨ha, hac⟩ := max_lt_iff.mp hmax
  let g : Q p
  use (a • f ·), fun j => b j |>.smul a, fun j y => by simp_all
  simpa using h.const_mul a
  filter_upwards [(Filter.tendsto_fst.mono_left (this.trans Filter.curry_le_prod)).apply
        p |>.eventually
      (Filter.eventually_ge_atTop g),
    hc] with i hi he
  exact ha.le.lt_of_mul_lt_mul_left <| Trans.trans (hi.infer2.trans he) (hε.div_lt_iff₀.mp hac)
  intro p f b n g bg r ε hε
  by_contra h
  have :=
    hM p _
      (by
        refine
          ⟨Real.bddConst.infer1.sub bg, f, M p g - ε, b, n,
            (Ultrafilter.frequently_iff_eventually.mp
                (Filter.not_eventually.mp h)).mono fun i hi => le_sub_iff_add_le.mpr
                <| not_le.mp hi,
            fun this => ?_⟩
        exact (r this _ hε.half_pos).mono fun i hi => by linarith : (M p g - ε / 2 - g ·) ∈ _)
  rw [Mean.sub, Mean.const] at this
  linarith
