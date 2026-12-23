-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Degree.ExposedDeterminant
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open OAI.Combinatorics
open Filter Cone Real
variable {«B»} [Field «B»] [CharZero «B»] {p}
variable (L : LocalModel «B» p)
abbrev model (s : ℝ) i (v : Unit → L.R i) : «B» :=
  L.lab.scl s * L.lift i F v ()
theorem model_av {s } (hs : Z s) i v : L.lab.av (model L s i v) ≤ 1 :=
  L.lab.int.mul_mem F L.lab.scl_mem_int.mpr hs <| L.lift_av _

/-- Approximate translation action in the fresh model. -/
theorem perm {s } (hs : Z s) b
    {«X» : Type} [Finite «X»] (z : «X» → «B») (hz : Q x L.av F z x < exp (-s)) :
    tail i F LocalModel.U «B» ∃ σ : «B» → Equiv.Perm _,
      R x v L.av (model L s i v - z x - model L s i G σ F z x v) ≤ exp (-b) := by
  let «u»  := L.lab.scl s
  have hzO x : z x / «u» ∈ L.O
  apply L.mem_O_of_lt
  rw [map_div₀, L.lab.av_scl _, div_lt_one <| exp_pos _]
  grind
  filter_upwards [eventually_all.mpr (L.eventually_mem_S <| hzO ·),
    L.tendsto_threshold.eventually <| ge_mem_nhds <| exp_pos _] with i hi hb
  use ν t Equiv.subRight k L.red i <| t/«u»
  intro x v
  let a := L.lift i <| v ()
  change L.av («u»*a - z x - «u»*L.lift i (v _ - L.red i _)) ≤ _
  rw [show «u»*a - z x = «u» * C a cap F z x «u» by rw [mul_sub,mul_div_cancel₀ _
      <| L.lab.scl_ne_zero s],
    ← mul_sub, map_mul]
  refine X mul_le_of_le_one_left F L.av.nonneg _ F L.lab.scl_mem_int.mpr hs trans <| le_trans J hb
  rw [← L.red_eq_iff (L.S i |>.sub_mem F L.lift_mem _ <| hi x) <| L.lift_mem _,
    L.red_sub F L.lift_mem _ <| hi x, L.red_lift, L.red_lift]

variable {Ω} {«u» : Ultrafilter Ω}
omit [Field «B»] [CharZero «B»] in
theorem conclude {c d a b t }
    (model : Asymptotic.const G flat «B» «u» (-t) ≤ Asymptotic.mk _ a - Asymptotic.mk _ b)
    {err } (he : Tendsto err «u» <| nhds 0)
    (actual : tail ω «u» tail i F LocalModel.U «B» c ω + a (ω,i) ≤ d ω + b (ω,i) + err ω) :
    Asymptotic.mk «u» c ≤ Asymptotic.mk «u» d + Asymptotic.const «u» t := by
  rw [show flat .. = tensor .. from rfl, map_neg, neg_le, neg_sub] at model
  rw [← Asymptotic.outer_le , map_add, Asymptotic.outer_const]
  apply le_trans _ <| add_le_add le_rfl model
  rw [← add_sub_assoc, le_sub_iff_add_le, ← add_zero <| Asymptotic.outer _ _ G Asymptotic.mk «u» d +
    _,
    ← map_zero <| Asymptotic.outer .., ← Asymptotic.mk_eq_zero.mpr he]
  simp  [Asymptotic.outer_mk,  Asymptotic.mk_add]
  apply Asymptotic.mk_mono <;> assumption

theorem env «S» Y :
    Env.pi (k Env.atom «S» Y) = Env.atom «S» (Unit → Y) :=
  Env.ext names _ _ _ by
  constructor
  exact μ h e funext (h · e)
  intro h i e
  simp_all

theorem penaltyTheory [Costs] [Bose] : PenaltyTheory where
  bound {«B»} _ _ {p Ω} «u» L b rate {«X»} _ _ A c «S» «Z» d h s hd hs pen «G» ct ok := by
    let «T» : Trial «B» p Ω Unit Unit := {
      «u», L, b, rate
      «S» _ := «S»
      d := up d
      h _ := up h
      s _ _ := s
      hs _ _ := hs
      a _ _ := C h d*S.mass/s
      ex _ := exposed «u» L b «S» d h rate.1 _ hd hs
    }
    have large := rate.1.eventually <| eventually_gt_atTop 0
    let y ω := model F L ω <| s / b ω
    let g ω (_ : Unit) («k» : Unit → ℕ) := -pen ω F «k» ()
    let gmin (q : ℝ × (Unit → ℝ)) := -«G» (q.1, q.2 ())
    refine conclude (by
      apply le_trans _ <| T.gain (μ q _ Leg.series _ G y q.1 q.2 <| pen q.1) g (k gmin)
        J J J
      rw [Fintype.sum_unique]
      fun_prop
      apply eventually_tensor .. |>.mpr
      filter_upwards [ok,large] with ω hw hb
      obtain ⟨_,_,_,h0,hm,_⟩ := hw
      refine .of_forall names i _ «k» J
      simp only [g, neg_neg, Fintype.prod_unique]
      exact Leg.gen_series W model_av _ (by positivity) i h0 hm |>.mem _
      filter_upwards [ok,large] with ω hw hb
      obtain ⟨_,_,_,_,hm,hw⟩ := hw
      intro j
      constructor
      intro «k» k' h
      simp only [net, Trial.scores, «T», Fintype.sum_unique, g]
      exact sub_le_sub (mul_le_mul_of_nonneg_right w Nat.cast_le.mpr h _
        <| by positivity) <| neg_le_neg <| hm <| h _
      intro d n _
      apply w le_trans neg_le_neg Res hw
      rw [← Finset.expect_neg_distrib]
      exact (Fintype.expect_equiv F Equiv.piUnique _
        (g ω j <| parts · 0) _ k rfl).ge) F V boseCost_tendsto_atTop G dist F up d F up h comp
            rate.1 J
    filter_upwards [ok,large] with ω hw hb
    obtain ⟨hc,ht,hz,h0,hm,_⟩ := hw
    have hs := div_nonneg hs.le hb.le
    filter_upwards [perm _ hs _ _ hz] with i hi
    obtain ⟨σ,hσ⟩ := hi
    simp  [Trial.raw, plain, Fintype.sum_unique, «T», env]
    apply Penalty.transfer _ «S» hc _ ht W model_av _ hs i h0 hm hb σ hσ ..
    intro x
    apply hz x |>.le.trans
    simpa
