module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Degree.Rear

import OAI.NumberTheory.Beal.Degree.ExposedDeterminant

noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics

open Filter Cone Real

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable (L : LocalModel B p)

private abbrev model (s : ℝ) (i : LocalModel.ι B) (v : Unit → L.R i) : B :=
  L.lab.scl s * L.lift i (v ())

private theorem model_av {s : ℝ} (hs : 0 ≤ s) (i) (v) : L.lab.av (model L s i v) ≤ 1 :=
  L.lab.int.mul_mem (L.lab.scl_mem_int.mpr hs) (L.lift_av _)

/-- Approximate translation action in the fresh model. -/
private theorem perm {s : ℝ} (hs : 0 ≤ s) (b : ℝ)
    {X : Type} [Finite X] (z : X → B) (hz : ∀ x, L.av (z x) < exp (-s)) :
    ∀ᶠ i in LocalModel.U B, ∃ σ : B → Equiv.Perm (Unit → L.R i),
      ∀ x v, L.av (model L s i v - z x - model L s i (σ (z x) v)) ≤ exp (-b) := by
  let u : B := L.lab.scl s
  have hu : L.av u = exp (-s) := L.lab.av_scl _
  have hzO x : z x / u ∈ L.O := L.mem_O_of_lt (by
    rw [map_div₀, hu, div_lt_one (exp_pos _)]
    exact hz x)
  filter_upwards [eventually_all.mpr (fun x => L.eventually_mem_S (hzO x)),
    L.tendsto_threshold.eventually (ge_mem_nhds (exp_pos (-b)))] with i hi hb
  refine ⟨fun t => Equiv.subRight (fun _ => L.red i (t/u)), fun x v => ?_⟩
  let a := L.lift i (v ())
  let a' := L.lift i (v () - L.red i (z x / u))
  change L.av (u*a - z x - u*a') ≤ _
  rw [show u*a - z x = u * (a - z x/u) by rw [mul_sub, mul_div_cancel₀ _ (L.lab.scl_ne_zero s)],
    ← mul_sub, map_mul]
  refine (mul_le_of_le_one_left (L.av.nonneg _) (L.lab.scl_mem_int.mpr hs)).trans (le_trans ?_ hb)
  rw [← L.red_eq_iff ((L.S i).sub_mem (L.lift_mem _) (hi x)) (L.lift_mem _),
    L.red_sub (L.lift_mem _) (hi x), L.red_lift, L.red_lift]

variable {Ω : Type} {u : Ultrafilter Ω}

omit [Field B] [CharZero B] in
private theorem conclude {c d : Ω → ℝ} {a b : Ω × LocalModel.ι B → ℝ} {t : ℝ}
    (model : Asymptotic.const (flat B u) (-t) ≤ Asymptotic.mk _ a - Asymptotic.mk _ b)
    {err : Ω → ℝ} (he : Tendsto err u (nhds 0))
    (actual : ∀ᶠ ω in u, ∀ᶠ i in LocalModel.U B, c ω + a (ω,i) ≤ d ω + b (ω,i) + err ω) :
    Asymptotic.mk u c ≤ Asymptotic.mk u d + Asymptotic.const u t := by
  rw [show flat B u = tensor u (LocalModel.U B) from rfl] at model
  rw [map_neg, neg_le, neg_sub] at model
  rw [← Asymptotic.outer_le (v := LocalModel.U B), map_add, Asymptotic.outer_const]
  refine le_trans ?_ (add_le_add le_rfl model)
  rw [← add_sub_assoc, le_sub_iff_add_le, ← add_zero (Asymptotic.outer _ _ (Asymptotic.mk u d) + _),
    ← map_zero (Asymptotic.outer u (LocalModel.U B)), ← Asymptotic.mk_eq_zero.mpr he]
  simp only [Asymptotic.outer_mk, ← Asymptotic.mk_add]
  exact Asymptotic.mk_mono ((eventually_tensor ..).mpr actual)

private theorem env (S : Sector) (Y : Type) :
    Env.pi (fun _ : Unit => Env.atom S Y) = Env.atom S (Unit → Y) :=
  Env.ext fun _ _ _ => ⟨fun h e => funext (fun i => h i e), fun h i e => congrFun (h e) i⟩

public theorem penaltyTheory [Costs] [Bose] : PenaltyTheory where
  bound {B} _ _ {p} {Ω} u L b rate {X} _ _ A c S Z d h s hd hs pen G ct ok := by
    let t := (h-d)*S.mass/s
    let T : Trial B p Ω Unit Unit := {
      u, L, b, rate
      S _ := S
      d := up d
      h _ := up h
      s _ _ := s
      hs _ _ := hs
      a _ _ := t
      ex _ := exposed u L b S d h rate.1 _ hd hs
    }
    have data := ok.and (rate.1.eventually (eventually_gt_atTop 0))
    let y (ω : Ω) := model (L ω) (s / b ω)
    let M : Legs Unit Unit L := fun q _ => Leg.series _ (y q.1 q.2) (pen q.1)
    let g (ω : Ω) (_ : Unit) (k : Unit → ℕ) := -pen ω (k ())
    let gmin (q : ℝ × (Unit → ℝ)) := -G (q.1, q.2 ())
    -- The single model direction contributes a negated penalty. The general
    -- determinant estimate compares this gain with the cost of the raw leg.
    have penalty_ok := data.mono fun _ hw => And.intro hw.1.2.2.2 (div_nonneg hs.le hw.2.le)
    have gain : Asymptotic.const _ (-G (0,t)) ≤ T.cost M - T.cost T.raw := by
      refine le_trans ?_ (T.gain M g (fun _ => gmin) ?_ ?_ ?_)
      · rw [Fintype.sum_unique]
      · fun_prop
      · apply (eventually_tensor ..).mpr
        refine penalty_ok.mono fun ω hw => .of_forall fun i _ k => ?_
        simp only [g, neg_neg, Fintype.prod_unique]
        exact (Leg.gen_series (model_av _ hw.2 i)
          hw.1.1 hw.1.2.1).mem (k ())
      · refine penalty_ok.mono fun ω hw j => ?_
        have hm := hw.1.2.1
        have hmean := hw.1.2.2
        constructor
        · intro k k' h
          -- For a single direction the net score is a linear term plus
          -- the penalty, both monotone in its index.
          simp only [net, Fintype.sum_unique]
          exact sub_le_sub (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h _))
            hw.2) (neg_le_neg (hm (h _)))
        · intro d n _
          apply le_trans (neg_le_neg (hmean n (d ())))
          rw [← Finset.expect_neg_distrib, mean]
          exact (Fintype.expect_equiv (Equiv.piUnique (fun i => WeakComposition n (d i)))
            (fun m : Keys n d => g ω j (parts m 0)) (fun w => -pen ω (w.val 0)) (fun _ => rfl)).ge
    -- The approximate translation action transports the comparison back
    -- from the model to the original body.
    refine conclude gain ((boseCost_tendsto_atTop (dist (up d) (up h))).comp rate.1) ?_
    refine data.mono fun ω tmp => ?_
    have hw := tmp.1
    have hb := tmp.2
    have hz := hw.2.2.1
    have hpen := hw.2.2.2
    have hs := div_nonneg hs.le hb.le
    refine (perm (L ω) hs (b ω) (Z ω) hz).mono fun i hi => ?_
    obtain ⟨σ,hσ⟩ := hi
    simp only [Trial.raw, plain, Fintype.sum_unique, T, env]
    exact Penalty.transfer _ S hw.1 (fun x => (hz x).le.trans (by simpa using hs)) hw.2.1
      (model_av _ hs i) hpen.1 hpen.2.1 hb σ hσ (up d) h

end OAI.NumberTheory.Beal.Degree
