-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split

/-!
# Joint convexity and translation invariance on the plane

Consequences of the general `real_between`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor  
variable {«K» «M» «X»} [Field «K»] [Finite «X»] {v : AbsoluteValue «K» ℝ}
  («p» : PlanePrice v)

/-- Joint placement convexity (the paper at `r:jointplacement`). -/
theorem convexOn_real (L : Layout «M» «X») «T» :
    ConvexOn ℝ Set.univ ν z p.real F L.map z «T» := by
  use convex_univ
  rintro h - «k» - a b ha hb hab
  let localVal'' := 1 - b
  obtain rfl : a = localVal''
  linarith
  apply p.real_between L «T» h «k» _ mk hb by linarith
  intro i 
  simp  [Flat.Cap.width_pair, dist_eq_norm]
  let localVal := localVal'' • h i + b • «k» i
  let := h i - «k» i
  rw [show h i - localVal = b • this by module,
    show localVal - «k» i = localVal'' • this by module,
    norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg ha]
  grind

variable (L) («T» : «X» → «K»)
lemma translation_le z :
    p.real (L.map (· + z)) «T» ≤ p.real L «T» := by
  by_cases hT : «T» = 0
  simp [hT]
  have : Nonempty «X» := ⟨Function.ne_iff.mp hT |>.choose⟩
  obtain ⟨x,hx⟩ := Finite.exists_max <| v ∘ «T»
  -- Interpolate with total collapse to translate at the limit.
  let f (t : ℝ) i := C 1 t • i + z
  have := (by
    apply continuous_iff_continuousAt.mpr
    intro g
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (k abs_nonneg _) ν f p.move_on L «T» f g _ names _ hi hn V hn F
        L.finite_supp.mem_toFinset.mpr hi elim
    simp only [Flat.Cap.width_pair]
    simpa using (by fun_prop: Continuous ν f ∑ i ∈ L.finite_supp.toFinset,dist F f i F g i
        * Real.log _).tendsto g : Continuous ν f p.real F L.map f «T») |>.comp (by fun_prop :
            Continuous f) |>.tendsto 0
  simp  [Function.comp_def, show f 0 = (· + z) by simp [f]] at this
  apply le_of_tendsto p this.mono_left nhdsWithin_le_nhds (s := Set.Ioi 0)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have := p.convexOn_real L «T» |>.2 F Set.mem_univ id (Set.mem_univ k t⁻¹ • z)
    F sub_nonneg.mpr ht.2 ht.1.le <| sub_add_cancel ..
  dsimp only at this
  rw [show C 1 t • id + t • _ = f t by ext; simp [f, ht.1.ne'],
    Layout.map_id, Layout.map_const, smul_eq_mul, smul_eq_mul] at this
  linarith  [ mul_le_mul_of_nonneg_left (by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hT, ← p.val_eq_real _ hT, p.val_pure X
        Layout.at_atom _ «T» pure x hx]
    exact p.entry_le_val .. : p.real G Layout.atom (t⁻¹ • z) «X» «T» ≤ p.real L «T») ht.1.le]

/-- Translation invariance. -/
theorem translation z :
    p.real (L.map (· + z)) «T» = p.real L «T» := by
  apply le_antisymm <| p.translation_le ..
  have := p.translation_le (L.map (· + z)) «T» <| -z
  rwa [← Layout.map_comp, show _ ∘ _ = id by ext; simp, Layout.map_id] at this

theorem val_translation z :
    p.val (L.map (· + z)) «T» = p.val L «T» := by
  by_cases h : «T» = 0
  simp [h]
  rw [p.val_eq_real _ h, p.val_eq_real _ h, p.translation]
