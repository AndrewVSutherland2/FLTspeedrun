-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Degree.ExposedDeterminant
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open OAI.Combinatorics
open Filter Cone Real
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)
abbrev model (s : ℝ) i (v : Unit → L.R i) : B :=
  L.lab.scl s * L.lift i (v ())
theorem model_av {s } (hs : 0 ≤ s) i v : L.lab.av (model L s i v) ≤ 1 :=
  L.lab.int.mul_mem (L.lab.scl_mem_int.mpr hs) <| L.lift_av _

/-- Approximate translation action in the fresh model. -/
theorem perm {s } (hs : 0 ≤ s) b
    {X : Type} [Finite X] (z : X → B) (hz : ∀ x, L.av (z x) < exp (-s)) :
    ∀ᶠ i in LocalModel.U B, ∃ σ : B → Equiv.Perm _,
      ∀ x v, L.av (model L s i v - z x - model L s i (σ (z x) v)) ≤ exp (-b) := by
  let u  := L.lab.scl s
  have hzO x : z x / u ∈ L.O
  apply L.mem_O_of_lt
  rw [map_div₀, L.lab.av_scl _, div_lt_one <| exp_pos _]
  grind
  filter_upwards [eventually_all.mpr fun x => L.eventually_mem_S <| hzO x,
    L.tendsto_threshold.eventually <| ge_mem_nhds <| exp_pos _] with i hi hb
  use fun t => Equiv.subRight fun _ => L.red i <| t/u
  intro x v
  let a := L.lift i <| v ()
  change L.av (u*a - z x - u*L.lift i (v _ - L.red i _)) ≤ _
  rw [show u*a - z x = u * (a - z x/u) by rw [mul_sub, mul_div_cancel₀ _ <| L.lab.scl_ne_zero s],
    ← mul_sub, map_mul]
  refine (mul_le_of_le_one_left (L.av.nonneg _) <| L.lab.scl_mem_int.mpr hs).trans <| le_trans ?_ hb
  rw [← L.red_eq_iff ((L.S i).sub_mem (L.lift_mem _) <| hi x) <| L.lift_mem _,
    L.red_sub (L.lift_mem _) <| hi x, L.red_lift, L.red_lift]

variable {Ω : Type} {u : Ultrafilter Ω}
omit [Field B] [CharZero B] in
theorem conclude {c d } {a b } {t }
    (model : Asymptotic.const (flat B u) (-t) ≤ Asymptotic.mk _ a - Asymptotic.mk _ b)
    {err } (he : Tendsto err u <| nhds 0)
    (actual : ∀ᶠ ω in u, ∀ᶠ i in LocalModel.U B, c ω + a (ω,i) ≤ d ω + b (ω,i) + err ω) :
    Asymptotic.mk u c ≤ Asymptotic.mk u d + Asymptotic.const u t := by
  rw [show flat .. = tensor .. from rfl, map_neg, neg_le, neg_sub] at model
  rw [← Asymptotic.outer_le , map_add, Asymptotic.outer_const]
  apply le_trans _ <| add_le_add le_rfl model
  rw [← add_sub_assoc, le_sub_iff_add_le, ← add_zero <| Asymptotic.outer _ _ (Asymptotic.mk u d) +
    _,
    ← map_zero <| Asymptotic.outer .., ← Asymptotic.mk_eq_zero.mpr he]
  simp  [Asymptotic.outer_mk,  Asymptotic.mk_add]
  apply Asymptotic.mk_mono <;> assumption

theorem env S Y :
    Env.pi (fun _  => Env.atom S Y) = Env.atom S (Unit → Y) :=
  Env.ext fun _ _ _ => by
  constructor
  exact fun h e => funext fun i => h i e
  intro h i e
  simp_all

theorem penaltyTheory [Costs] [Bose] : PenaltyTheory where
  bound {B} _ _ {p} {Ω} u L b rate {X} _ _ A c S Z d h s hd hs pen G ct ok := by
    let T : Trial B p Ω Unit Unit := {
      u, L, b, rate
      S _ := S
      d := up d
      h _ := up h
      s _ _ := s
      hs _ _ := hs
      a _ _ := (h-d)*S.mass/s
      ex _ := exposed u L b S d h rate.1 _ hd hs
    }
    have large := rate.1.eventually <| eventually_gt_atTop 0
    let y ω := model (L ω) <| s / b ω
    let g ω (_ : Unit) (k : Unit → ℕ) := -pen ω (k ())
    let gmin (q : ℝ × (Unit → ℝ)) := -G (q.1, q.2 ())
    refine conclude (by
      apply le_trans _ <| T.gain (fun q _ => Leg.series _ (y q.1 q.2) <| pen q.1) g (fun _ => gmin)
        ?_ ?_ ?_
      rw [Fintype.sum_unique]
      fun_prop
      apply (eventually_tensor ..).mpr
      filter_upwards [ok,large] with ω hw hb
      obtain ⟨_,_,_,h0,hm,_⟩ := hw
      refine .of_forall fun i _ k => ?_
      simp only [g, neg_neg, Fintype.prod_unique]
      exact (Leg.gen_series (model_av _ (by positivity) i) h0 hm).mem _
      filter_upwards [ok,large] with ω hw hb
      obtain ⟨_,_,_,_,hm,hw⟩ := hw
      intro j
      constructor
      intro k k' h
      simp only [net, Trial.scores, T, Fintype.sum_unique, g]
      exact sub_le_sub (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr <| h _)
        <| by positivity) <| neg_le_neg <| hm <| h _
      intro d n _
      apply le_trans <| neg_le_neg <| hw ..
      rw [← Finset.expect_neg_distrib]
      exact (Fintype.expect_equiv (Equiv.piUnique _)
        (fun m  => g ω j <| parts m 0) _ fun _ => rfl).ge) ((boseCost_tendsto_atTop <| dist (up d)
          <| up h).comp rate.1) ?_
    filter_upwards [ok,large] with ω hw hb
    obtain ⟨hc,ht,hz,h0,hm,_⟩ := hw
    have hs := div_nonneg hs.le hb.le
    filter_upwards [perm _ hs _ _ hz] with i hi
    obtain ⟨σ,hσ⟩ := hi
    simp  [Trial.raw, plain, Fintype.sum_unique, T, env]
    apply Penalty.transfer _ S hc _ ht (model_av _ hs i) h0 hm hb σ hσ ..
    intro x
    apply (hz x).le.trans
    simpa
end OAI.NumberTheory.Beal.Degree
