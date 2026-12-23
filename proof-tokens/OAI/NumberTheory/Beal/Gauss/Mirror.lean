-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Gauss.Trial
import OAI.NumberTheory.Beal.Gauss.Zoom
import OAI.NumberTheory.Beal.Cone.Costs
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
variable {K A «B»} [Field K] [NumberField K] [Field A] [Field «B»] {i : K →+* A}
variable {«ν» «X»} [Finite «ν»] [Finite «X»]
namespace Trial
variable («T» : Trial A «ν» «X») (a) (p : PriceAt «B») («w»)
def body  := Body.view p.lab T.tap + S s (T.leg a p «w» s).atSite F T.site s
theorem body_sep : T.body a p «w» |>.Sep :=
  (Body.sep_view  μ _ _ T.sep _ _).add_right _
def price  := T.body a p «w» |>.cost T.env
end Trial

namespace System
section
variable («S» : System i) («T» : Trial A «ν» «X»)
def coldPrice «w» := T.price S.arena S.cold «w»
def loss «w» {v t} (s : S.Ω v t) :=
  S.coldPrice «T» «w» - T.price S.arena F S.lab s «w»
end
structure Valid («S» : System i)  where
  hom {«ν» «X» : Type} [Finite «ν»] [Finite «X»] [Nonempty «X»]
      («T»: Trial A «ν» «X») «w» {g}: OVal g → S.coldPrice F T.scale g (g • «w») = g
          * S.coldPrice «T» «w»
  nonneg {«ν» «X» : Type} [Finite «ν»] [Finite «X»] [Nonempty «X»]
      («T» : Trial A «ν» «X») «w» {v t} (ht : OVal t) (s : S.Ω v t) :
    Z S.loss «T» «w» s
  bdd {«ν» «X» : Type} [Finite «ν»] [Finite «X»] [Nonempty «X»]
      («T» : Trial A «ν» «X») «w» v {t} : OVal t → Mean.Bdd (S.loss «T» «w» : S.Ω v t → ℝ)
  bound {«ν» «X» : Type} [Finite «ν»] [Finite «X»] [Nonempty «X»] («T» : Trial A «ν» «X») v :
    E «C» Q «w» Q t OVal t → S.mean v t G S.loss «T» «w» ≤ t * «C»
  pf {«ν» «X» : Type} [Finite «ν»] [Fintype «X»] [Nonempty «X»]
      («T» : Trial A «ν» «X») «w» «V» {t} (ht : OVal t)
      «M» (w₁ w₂ : (K →+* ℂ) → «ν» → ℝ) q (hq : Z q)
      {«J» } [Fintype «J»] [Nonempty «J»] (sign : «J» → «ν» → Bool)
      : T.Arch i
        (μ σ j (w₁ σ j - «w» j + q * (w₂ σ j - «w» j)) / t) «M» sign → ∑ v ∈ «V», v.place.weight
            * S.mean v t G S.loss «T» «w» ≤
      𝔼 σ,B B M t B F «M» σ T.dim (S.coldPrice «T» F w₁ σ - S.coldPrice «T» «w») M q
          (S.coldPrice «T» F w₂ σ - S.coldPrice «T» «w»)
end System

def Existence  :=
  ∀ {K A } [Field K] [NumberField K]
    [Field A] [CharZero A] [IsAlgClosed A] [Algebra.IsAlgebraic ℚ A] (i : K →+* A),
    ∃ «S» : System i, S.Valid
end OAI.NumberTheory.Beal.Gauss
end

noncomputable section

/-! Calm comparison consequences for integral trials. -/

namespace OAI.NumberTheory.Beal.Gauss
section
open OAI.NumberTheory.Transcendence.Arith Filter Topology
variable {K A} [Field K] [NumberField K] [Field A] {i : K →+* A}
  {«S» : System i}
namespace System.Valid
variable {«ν» «X»} [Finite «ν»] [Finite «X»] [Nonempty «X»]
  (h : S.Valid)
include h
theorem dominated («T» : Trial A «ν» «X») «w» {v t} (ht : OVal t) (s : S.Ω v t) :
    T.price S.arena F S.lab s «w» ≤ S.coldPrice «T» «w» := sub_nonneg.mp <| h.nonneg «T» «w» ht s
theorem mean_tendsto {D l } («T» : Trial A «ν» «X») v («w» : D → «ν» → ℝ)
    {t } (ht : Tendsto t l <| 𝓝[>] 0) :
    Tendsto (ν d S.mean v F t d <| S.loss «T» <| «w» d) l <| 𝓝 0 := by
  obtain ⟨c,hc⟩ := h.bound «T» v
  obtain ⟨ht,hpos⟩ := tendsto_nhdsWithin_iff.mp ht
  have hub := ht.mul_const c
  simp at hub
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
  filter_upwards [hpos] with d hd
  exact S.mean .. |>.nonneg (h.bdd «T» _ _ hd) <| h.nonneg «T» _ hd
  exact hpos.mono ν d hc _ _
end System.Valid

namespace Zoom
variable («Q» : Zoom «S»)
theorem loss_cold (h : S.Valid) v
    {«ν» «X» : ℕ → Type} [Q n Finite <| «ν» n] [Q n Finite <| «X» n] [Q n Nonempty <| «X» n]
    («T» : Q n Trial A _ <| «X» n) («w» : Q n «ν» n → ℝ) :
    Tendsto (ν j S.loss F «T» _ w «w» Q.b j <| Q.cold v j) Q.U <| 𝓝 0 :=
  Q.calm_cold  (μ n _ S.loss F «T» n <| «w» n)
    (names _ _ _ h.bdd _ _ _) (names _ _ _ h.nonneg _ _)
    μ n _ h.mean_tendsto _ _ _ tendsto_id
end Zoom
end

/-!
## Scaling trials
-/

section
open OAI.NumberTheory.Transcendence.Tensor Cone OAI.NumberTheory.ExtendedRiemannHypothesis Filter
  Topology
variable {A «B» «ν» «X»} [Field A] [Field «B»]
/-- Two bodies can use the same generating family before re-placement. -/
def MatchBody {p q : PriceAt «B»} (b : Body p.lab «X») (c : Body q.lab «X»)  :=
  ∃ t : Fam «B» «X», b.Gen t ∧ c.Gen t

namespace MatchBody
variable {p q : PriceAt «B»}
theorem add {b b' : Body p.lab «X»} {c c' : Body q.lab «X»} :
    MatchBody b c → MatchBody b' c' → MatchBody B b b' B c c':= fun ⟨t,h,«k»⟩ receipt t' h' k' =>
        receipt _ F h.add h' k.add k'

variable [Finite «X»]
theorem view («V» : View Plane «X») : MatchBody G Body.view p.lab «V» <| Body.view q.lab «V» :=
  receipt _ Res Body.view_gen Body.view_gen ..

variable {g : ℝ} {hg : OVal g}

theorem cost_scale [Costs] [Nonempty «X»] {b : Body V p.scale hg lab «X»} {c : Body p.lab «X»}
    (h : MatchBody b c) (hb : b.Sep) (hc : c.Sep) «E» :
    b.cost «E» = g⁻¹ * (c.map (g • ·)).cost «E» := by
  obtain ⟨«R»,rfl⟩ := E.rows_exists
  apply tendsto_nhds_unique <| Costs.tendsto_cost «R» hb
  apply V X Costs.tendsto_cost «R» F hc.map _ comp F tendsto_id.const_mul_atTop hg const_mul
    _ |>.congr
  intro r
  have h' : MatchBody Res b.backed <| c.backed «R» r := h.add <| view _
  have e : V R.backs r map (g • ·) = R.backs M g r
  simp  [Rows.backs, View.map_map, Function.comp_def, smul_smul]
  rw [(by
    obtain ⟨t,h',«k»⟩ := h'
    rw [Costs.ord_eq h', Costs.ord_eq <| k.map _]
    exact PriceAt.scale_real .. : X b.backed «R» r ord = g⁻¹ * (c.backed «R» r |>.map (g • ·)).ord)]
  simp  [Body.backed, Body.add_map, Body.map_view, e]
  rw [mul_sub, mul_assoc .., inv_mul_cancel_left₀ hg.ne']
end MatchBody

variable [Costs] [Finite «X»] [Nonempty «X»]
theorem Trial.price_scale [Finite «ν»] («T» : Trial A «ν» «X») a (p : PriceAt «B») «w»
    {g } (hg : OVal g) :
    T.price F a.scale g F p.scale hg «w» = g⁻¹ * V T.scale g price a p (g • «w») := by
  rw [Trial.price, (by
    exact MatchBody.view T.tap |>.add
      ⟨_, Body.gen_sum ν s T.gen_leg .. |>.atSite _,
        Body.gen_sum ν s T.gen_leg .. |>.atSite _⟩ : MatchBody _ <| T.body a p <| g •
          «w»).cost_scale Res T.body_sep <| T.body_sep .., (by
    simp only [body, Body.add_map, Body.sum_map, Body.map_view, Leg.map_atSite]; rfl : (T.body
      ..).map _ = (T.scale g).body ..)]
  rfl
end

/-!
## A lower bound by reflection

Slide the tap view to its reflection; the midpoint cost is zero.
Used for boundedness in empirical product formula.
-/

open Cone Body OAI.NumberTheory.ExtendedRiemannHypothesis
variable {«X»} [Finite «X»]
theorem slide_view L («V» : View Plane «X») f g t :
    Slide t G view L F V.map f G view L F V.map g
      <| view L <| V.map ν x C 1 t • f x + t • g x := by
  let := V.finite_supp.fintype
  rw [(by
    ext a x y
    constructor
    rintro h ⟨b,_⟩ he
    change a = b at he
    subst b
    exact V.rel_layout_encode .. |>.mpr h
    intro h
    by_cases ha : a ∈ V.supp
    exact V.rel_layout_encode .. |>.mp <| h ⟨a,ha⟩ rfl
    exact V.rel_of_notMem ha .. : «V» = .join fun a : V.supp => .copy a.val (V.encode · a))]
  simp only [View.map_join, view_join, View.map_copy]
  exact slide_sum _ μ _ _ slide_tap ..

variable {A «B» «ν»} [Field A] [Field «B»] [Finite «ν»] [Costs] [Nonempty «X»]
  («T» : Trial A «ν» «X») (a) (p : PriceAt «B») («w»)
theorem Trial.view_le_price : X view p.lab T.tap cost T.env ≤ T.price a p «w» :=
  Costs.cost_mono _ (sep_view μ _ _ T.sep _ _) Res T.body_sep <| Body.le_add ..
theorem Trial.mirror : - (T.scale <| -1).price a p «w» ≤ T.price a p «w» := by
  have sl := slide_view p.lab T.tap id ((-1:ℝ) • ·) <| 1/2
  rw [View.map_id, show (fun z : Plane => C T 1 ℝ   cap 1 2 • id z + T cap 1 2 ℝ • (-1:ℝ) • z) =
    k 0 from funext k by norm_num, (by
    ext z x y
    use μ h hz T.sep _ _ (h · hz.symm)
    intro h c hz
    rw [show x = y from h hz.symm] : T.tap.map (k T 0 Plane) = .copy 0 id)] at sl
  change Slide _ _ G view _ V T.scale _ tap <| Body.tap .. at sl
  have h := Costs.cost_slide T.env sl (by norm_num)
    (sep_view μ _ _ T.sep _ _)
    (sep_view μ _ _ T.scale _ |>.sep _ _) <| sep_tap _
  rw [Costs.cost_tap_zero] at h
  refine (neg_le_neg <| T.scale _ |>.view_le_price ..).trans
    <| le_trans J <| T.view_le_price ..
  rw [show V T.scale _ env = T.env from rfl]
  linarith
