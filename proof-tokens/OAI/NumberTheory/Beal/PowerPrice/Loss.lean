-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.PowerPrice.Zoom
import OAI.NumberTheory.Beal.ScaledModel.Rate
import OAI.NumberTheory.Beal.Gauss.LocalModel
noncomputable section
namespace OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone Degree OAI.NumberTheory.Transcendence.Arith Finset Asymptotic Filter Real
variable {«S»} [Fintype «S»]

  {A «B» : Type} [Field A] [Field «B»] {ι : «S» → Type} [Q s Fintype F ι s]
namespace Rig
variable {«X»} [Finite «X»] («R» : Rig A «X» ι)
  (p : PriceAt «B») (e z s) (a b : «S» → ℕ → ℝ)

lemma absorb (f : «X» → «B») : R.body p e z a + Body.tap _ F up 0 f = R.body p e z a := by
  rw [body, add_right_comm, up_zero, Body.tap, ← Body.view_sup, sup_eq_left.mpr]
  exact (show R.tap.Has .. from names _ _ h congrArg f <| R.tap_zero h).copy_le

variable [DecidableEq «S»]
def rest  :=
  Body.view _ R.tap + ∑ t ∈ univ.erase s, (R.leg p e z t <| a t).atSite w up R.top t

lemma restore (h : ∀ t ≠ s , b t = a t)
    {H } (ht : R.top s = H) {g } : b s = g → R.rest p e z s a + (Leg.series _
        W R.signal e z s g).atSite F up H = R.body p e z b :=
  by
  intro hg
  rw [rest, body, add_assoc, ← ht, ← hg,
    ← sum_erase_add _ _ <| mem_univ s]
  congr 2
  grind [sum_congr]
end Rig

variable [PenaltyTheory]
variable {K} [Field K] [NumberField K]
  {e : K →+* A} {«P» : System e} («Z» : Zoom «P»)
  {«X» : ℕ → Type} («R» : Q n Rig A F «X» n ι) [Q n Finite F «X» n] [Q n Nonempty F «X» n]
variable («Q»)

theorem payable [CharZero A] [IsAlgClosed A] (v : FinPlace K) (h : P.Valid)
    I (ht : Q n «R» n |>.Typed I)
    {H } (hH : Q s OVal H s) (htop : Q n V «R» n top = H)
    {a m : «S» → ℝ} (ha : Q s OVal a s) (hm : Q s OVal m s) (hme : Q s H s * V I s mass / a s = m s)
    (hQ : R s i a s < «Q» s i) : Payable «Z» «R» «Q» m := by
  have auxLemma' v (h : P.Valid) (f : ℕ → «S» → ℕ → ℝ)
    (hf : R n s f n s 0 = 0) :
    («mk» Z.U ν j P.coldPrice V «R» F Z.b j trial
      <| extend _ G wt «Q» F Z.b j <| f <| Z.b j) =
    «mk» Z.U ν j V «R» F Z.b j charge F P.lab G Z.cold v j P.arena.emb
      W vars w «X» Z.b j P.arena G wt «Q» F Z.b j <| f <| Z.b j
  simp_rw [← Rig.price_eq _ F P.generic_lab _ _ <| hf _]
  exact mk_eq.mpr <| Z.loss_cold h v («R» · |>.trial) ν n extend _ G wt «Q» n _
  have auxLemma {Ω Y : Type} {U : Ultrafilter Ω} [Zero Y]
    («P» : (Ω → «S» → Y) → Asymptotic U) f (g : «S» → Asymptotic U)
    (h : ∀ s a b, (Q j a j s = 0) → (Q j b j s = f j s) →
      (R j t t ≠ s → b j t = a j t) → «P» a ≤ «P» b + g s) :
    «P» 0 - «P» f ≤ S s g s
  classical
  suffices ∀ «T» : Finset «S», «P» 0 ≤ «P» ((«T» : Set «S»).indicator <| f ·) + ∑ s ∈ «T», g s by
    rw [sub_le_iff_le_add']
    simpa using this univ
  intro «T»
  induction «T» using Finset.induction_on with
  | empty => simp; rfl
  | insert s «T» hs ih =>
    rw [sum_insert hs, ← add_assoc]
    refine ih.trans <| add_le_add (h _ _ _ J J J) le_rfl
    simp [hs]
    simp
    intro j t ht
    simp [Set.indicator, ht]
  intro α ε hε
  rw [show (ν j «R» _ |>.drop ..) =
          ν j P.coldPrice .. - P.coldPrice ..
        from rfl,
      mk_sub,
      auxLemma' v h (k 0) μ _ _ rfl,
      auxLemma' v h (charges m α · ε) μ _ _ charges_zero ..]
  let L : Z.I → LocalModel P.B v.resPrime := Z.coldLab v |>.lab
  let z j := vars w «X» Z.b j P.arena <| wt «Q» <| Z.b j
  have hz j s i : V L j av W z j s i < exp (-(a s / Z.b j))
  erw [av_vars <| P.generic_lab _, exp_lt_exp, neg_lt_neg_iff]
  exact div_lt_div_of_pos_right Res hQ <| Z.b_pos_real j
  classical
  rw [mul_sum, map_sum]
  apply auxLemma (ν f «mk» Z.U ν j V «R» F Z.b j charge V L j toPriceAt P.arena.emb F z j <|
    f j) _
  intro s f g hf hg hgf
  have htop' j : V «R» F Z.b j top s = H s := congrFun F htop _ s
  have h := PenaltyTheory.bound Z.U L _ V Z.coldLab v rate _
    (ν j «R» _ |>.rest _ P.arena.emb F z j s <| f j)
    _ _
    0 _ _ F hH s F ha s _
    (ε * «G» (m s * exp (-2*α)) ·)
    (by rw [sub_zero, hme]; exact X G_continuousAt _ F hm s const_mul ε)
    <| Eventually.of_forall ν j ⟨Body.sep_view V «R» F Z.b j separates |>.add_right _,
       «R» _ |>.signal_typed F ht _ ..,
       V «R» F Z.b j av_signal_lt _ P.arena.emb _ s F exp_pos _ <| hz j s,
       charges_zero .., charges_mono _ _ F Z.b_pos_real j hε.le _,
       by
         intro n _ «k»
         unfold charges
         rw [← mul_expect]
         exact mul_le_mul_of_nonneg_left
           (expect_pen_le G mul_pos F hm s F exp_pos _ F Z.b_pos_real j ..) hε.le⟩
  rw [sub_zero, hme, G_limit <| hm s] at h
  apply Eq.trans_le _ <| h.trans_eq <| congrArg (· + _) ..
  apply congrArg
  funext j
  rw [«R» _ |>.restore _ _ _ s _ _ (μ _ _ rfl) F htop' j <| hf j]
  rfl
  apply congrArg
  funext j
  rw [«R» _ |>.restore _ _ _ s _ _ F hgf j F htop' j <| hg j, «R» _ |>.absorb]
  rfl
