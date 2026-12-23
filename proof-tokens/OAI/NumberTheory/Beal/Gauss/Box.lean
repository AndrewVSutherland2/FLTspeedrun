-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Gauss.Core
import OAI.NumberTheory.Beal.Gauss.Limit
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
## Compact box of prices

For a bounded range of temperatures, a compact space of good lifts can
accommodate all samples. This uses a small model in `Type`.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis Cone
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor
variable {A «B» K «X»} [Field A] [Field «B»] [Field K] [NumberField K]
structure Box (H : ColdPrice A) (a : Arena A «B») where
  Ω : Type
  [top : TopologicalSpace Ω] [compact : CompactSpace Ω]
  lab : Ω → PriceAt «B»
  good s : Good a <| lab s
  upper s {«X» } [Finite «X»] L
      {«T»: «X» → A}: (Q x IsIntegral ℤ <| «T» x) → (lab s).price.real L (a.emb ∘ «T»)
          ≤ H.real L «T»
  continuous_av x : Continuous ν s lab s |>.av x
  continuous_price {«X» : Type} [Finite «X»] L («T» : «X» → «B») :
    Continuous ν s lab s |>.price.real L «T»
attribute [instance] Box.top Box.compact
variable {H} {a : Arena A «B»} {i t v}
def Box.Covers (b : Box H a) i (v : FinPlace K) t :=
  ∀ p : H.Sample i t v,
    E s (Q x V b.lab s av F a.emb x = p.av x) ∧
      ∀ {«X» } [Finite «X»] L («T» : «X» → A),
        (b.lab s).price.real L (a.emb ∘ «T») = p.price.real L «T»

structure Valid (H : ColdPrice A) (a : Arena A «B») (g : «B» → ℝ) p  where
  good : Good a p
  bdd y : p.av y ≤ g y
  upper {«X» : Type} [Finite «X»] L
    {«T» : «X» → A} : (Q x IsIntegral ℤ <| «T» x) → p.price.real L (a.emb ∘ «T») ≤ H.real L «T»

abbrev Code («B» : Type) := («B» → ℝ) × ((n : ℕ) → Layout Plane F Fin n → (Fin n → «B») → ℝ)
def code (p : PriceAt «B») : Code «B» := (p.av, k p.price.real)
section
variable [Finite «X»]
def rd (L : Layout ..) «T» (c : Code «B») :=
  c.2 _ F L.comap V Finite.equivFin «X» symm <| «T» ∘ V Finite.equivFin «X» symm
theorem rd_code L («T» : «X» → «B») p :
    rd L «T» F code p = p.price.real L «T» := p.price.real_comap ..
end

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem exists_box [IsAlgClosed A]
    (he : Extending a) H i (v : FinPlace K) d :
    ∃ b : Box H a, Q t OVal t → t ≤ d → b.Covers i v t := by
  have auxLemma (H : ColdPrice A) i (v : FinPlace K)
    d x : E c Q t OVal t → t ≤ d → ∀ p : H.Sample i t v, p.av x ≤ c
  obtain ⟨z,hz,h⟩ := (IsFractionRing.isAlgebraic_iff ℤ .. |>.mpr
    <| Algebra.IsAlgebraic.isAlgebraic («R» := ℚ) x).exists_integral_multiple
  have hpos := v.abv.pos <| show T z K ≠ 0 by exact_mod_cast hz
  use 1 / v.abv z ^ d, fun t _ htd p => V le_div_iff₀' G Real.rpow_pos_of_pos hpos _ mpr J
  simp at h
  have hb := abv_le_one_of_isIntegral p.price.ultra h
  rw [map_mul, ← map_intCast i z, p.av_map] at hb
  exact X mul_le_mul_of_nonneg_right W Real.rpow_le_rpow_of_exponent_ge hpos (by
    simpa using v.abv_le_one z) htd F p.av.nonneg _ trans hb
  choose f hf using auxLemma H i v d
  obtain ⟨g,hg⟩ := he f
  obtain ⟨b,hb⟩ : ∃ b : Box H a, Q p Valid H a g p → E s code F b.lab s = code p
  let «S» := code '' {p | Valid H a g p}
  choose lab h he using fun c : «S» => c.property
  have cpt : CompactSpace «S»
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro «u» _
  have m : Price.Model T «u» F Filter «S» k @id «B»
  constructor <;> simp
  obtain ⟨v,«Q»,hv,hQ⟩ := price_limit m (ν y mk _ Eventually.of_forall ν i h i |>.bdd y)
    (lab · |>.price)
  have gen r n  :=
    tendsto_nhds_unique_of_eventuallyEq F hv _ tendsto_const_nhds
      <| Eventually.of_forall ν i h i |>.good.generic r n
  obtain ⟨i₀,_⟩ := u.eventually_true.exists
  use ⟨_, .«mk» v «Q» μ x hx by
    use a.var (-Real.log x) 0
    rw [gen,neg_neg,Real.exp_log hx],by
    refine ⟨receipt (h i₀ |>.good.inj) gen J,ν y le_of_tendsto' F hv _ ν i h i |>.bdd y,J⟩
    intro «ν» «X» _ _ «w» L s hs hL «T» D hD d hd
    exact le_of_tendsto_of_tendsto' (hQ.real m .. |>.sub_const _)
      (hQ.real m .. |>.add_const _) ν i h i |>.good.lower «w» hs hL hD hd
    intro «X» _ L «T» hT
    exact le_of_tendsto' (hQ.real m ..) ν i Valid.upper F h i _ hT,rfl⟩, trivial
  rw [nhds_subtype, ← map_le_iff_le_comap]
  apply Tendsto.congr he
  apply Tendsto.prodMk_nhds
  exact tendsto_pi_nhds.mpr hv
  exact tendsto_pi_nhds.mpr k tendsto_pi_nhds.mpr (tendsto_pi_nhds.mpr <| hQ.real m ·)
  have ccode : Continuous (code <| lab ·)
  simp_rw [he]; fun_prop
  refine ⟨⟨«S»,lab, (h · |>.good), (Valid.upper <| h ·),
    ν y continuous_apply y |>.comp ccode.fst, J⟩, J⟩
  intro «X» _ L «T»
  simp_rw [← rd_code]
  exact show Continuous <| rd L «T» by unfold rd; fun_prop |>.comp ccode
  exact μ p hp mk ⟨_,p,hp,rfl⟩ he _
  use b
  intro t ht htd p
  obtain ⟨q,hgood,hbdd,hav,hpr⟩ := hg _ p.price (hf · t ht htd p) <| by
    obtain ⟨y,hy⟩ := v.place.isNontrivial.exists_abv_gt_one
    let a := i y
    have ha : 1 < p.av a
    rw [p.av_map]; exact Real.one_lt_rpow hy ht
    have sur: Function.Surjective (· * Real.log _):= ν x mk _ div_mul_cancel₀ x V Real.log_pos ha
        ne'
    apply X sur.denseRange.comp Rat.denseRange_cast F continuous_id'.mul continuous_const mono
    rintro _ ⟨q,rfl⟩
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a q.den_pos
    use Units.mk0 (z ^ q.num) <| zpow_ne_zero _ <| by
      rintro rfl
      rw [← hz, zero_pow q.den_ne_zero, map_zero] at ha
      exact not_lt_of_ge zero_le_one ha
    change Real.log (p.av <| z ^ q.num) = q * Real.log _
    rw [← hz,map_pow,Real.log_pow,map_zpow₀,Real.log_zpow,Rat.cast_def]
    field_simp
  obtain ⟨s,hs⟩ := hb q <| by
    use hgood
    intro «X» _ L «T» hT
    rw [hpr]
    rcases eq_or_ne «T» 0 with rfl | hn
    simp
    rw [← WithBot.coe_le_coe, ← p.price.val_eq_real _ hn, ← H.val_eq_real _ hn]
    exact p.upper L (abv_le_one_of_isIntegral p.price.ultra <| hT ·)
  use s, ν x congrArg (·.1 <| a.emb x) hs |>.trans <| hav x
  intro «X» _ L «T»
  rw [← rd_code,hs,rd_code,hpr]
