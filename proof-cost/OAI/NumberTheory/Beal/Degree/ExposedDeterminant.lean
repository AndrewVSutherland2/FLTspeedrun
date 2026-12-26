module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Degree.Rear
import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Filter Topology Cone Real

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {Ω I J : Type} [Fintype I] [Fintype J]

theorem cost_plain [Costs] (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
    (rate : Rate u L b) (S : I → Sector) (d : Plane) (h : J → Plane) (s : I → J → ℝ) (hs : 0 ≤ s) :
    multiCost u L S d h (plain L b s) =
      ∑ i, oneCost u L b (S i) d h (s i) := by
  unfold multiCost oneCost
  rw [← Asymptotic.mk_sum]
  apply Asymptotic.mk_congr
  apply (eventually_tensor _ _).mpr
  filter_upwards [rate.1.eventually (eventually_ge_atTop 0)] with ω hb
  exact Eventually.of_forall fun k =>
    Rear.cost_raw (L ω) k S d h 0 (fun i j => s i j / b ω)
      (fun i j => div_nonneg (hs i j) hb)

private theorem expose {X : Type} {u : Filter X}
    (A : X → ℝ) {a : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt f (-a) 0) (h0 : f 0 = 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ r : X → ℝ,
      Tendsto r u (𝓝 (f t)) ∧ ∀ᶠ x in u, -(A x) * t ≤ r x) :
    Tendsto A u (𝓝 a) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have e := (tendsto_order.mp hf.tendsto_slope_zero_right).2 _ (neg_lt_neg hb)
    refine (e.and (eventually_mem_nhdsWithin.and
      (h.filter_mono nhdsWithin_le_nhds))).exists.elim fun t step => ?_
    have ht := step.1
    have hp : 0 < t := step.2.1
    refine step.2.2.elim fun r report => ?_
    have hr := report.1
    have he := report.2
    have fh : f t < -b*t := (div_lt_iff₀ hp).mp (by simpa [h0,div_eq_inv_mul] using ht)
    filter_upwards [he, (tendsto_order.mp hr).2 _ fh] with x hx hxe
    exact neg_lt_neg_iff.mp ((mul_lt_mul_iff_left₀ hp).mp (hx.trans_lt hxe))
  · intro b hb
    have e := (tendsto_order.mp hf.tendsto_slope_zero_left).1 _ (neg_lt_neg hb)
    refine (e.and (eventually_mem_nhdsWithin.and
      (h.filter_mono nhdsWithin_le_nhds))).exists.elim fun t step => ?_
    have ht := step.1
    have hp : t < 0 := step.2.1
    refine step.2.2.elim fun r report => ?_
    have hr := report.1
    have he := report.2
    have fh : f t < -b*t := (lt_div_iff_of_neg hp).mp (by simpa [h0,div_eq_inv_mul] using ht)
    filter_upwards [he, (tendsto_order.mp hr).2 _ fh] with x hx hxe
    exact neg_lt_neg_iff.mp ((mul_lt_mul_right_of_neg hp).mp (hx.trans_lt hxe))

/-- Setup with positive scores and exposure information. -/
structure Trial (B : Type) [Field B] [CharZero B] (p : Nat.Primes)
    (Ω I J : Type) [Fintype J] [DecidableEq J] where
  u : Ultrafilter Ω
  L : Ω → LocalModel B p
  b : Ω → ℝ
  rate : Rate u L b
  S : I → Sector
  d : Plane
  h : J → Plane
  s : I → J → ℝ
  hs : ∀ i j, 0 < s i j
  a : I → J → ℝ
  ex : ∀ i, Exposed u L b (S i) d h (s i) (a i)

namespace Trial

abbrev Sample (B Ω : Type) := (Ω × LocalModel.ι B) × ℝ
abbrev rear : Ultrafilter ℝ := Ultrafilter.of atTop

variable [DecidableEq J] (T : Trial B p Ω I J)

section
omit [Fintype I]
abbrev full : Ultrafilter (Sample B Ω) := tensor (flat B T.u) rear

theorem tendsto_flat : Tendsto (fun z : Sample B Ω => z.1) T.full (flat B T.u) :=
  tendsto_fst.mono_left curry_le_prod

theorem tendsto_outer : Tendsto (fun z : Sample B Ω => z.1.1) T.full T.u :=
  (tendsto_fst.mono_left curry_le_prod).comp T.tendsto_flat

abbrev zoom (z : Sample B Ω) := T.b z.1.1

theorem large : Tendsto T.zoom T.full atTop := T.rate.1.comp T.tendsto_outer

theorem pos : ∀ᶠ z in T.full, 0 < T.zoom z := T.large.eventually (eventually_gt_atTop 0)

abbrev scores (ω : Ω) : I → J → ℝ := fun i j => T.s i j / T.b ω

end

abbrev scene (z : Sample B Ω) := Rear.scene (T.L z.1.1) z.1.2 T.S T.d T.h z.2

abbrev raw := plain T.L T.b T.s

abbrev cost (M : Legs J I T.L) := multiCost T.u T.L T.S T.d T.h M

def diff (M : Legs J I T.L) (z : Sample B Ω) :=
  ((T.scene z).body (M z.1)).ord - ((T.scene z).body (T.raw z.1)).ord

variable [Costs]

theorem diff_outer (M : Legs J I T.L) :
    Asymptotic.outer _ rear (T.cost M - T.cost T.raw) = Asymptotic.mk T.full (T.diff M) := by
  unfold cost multiCost
  rw [← Asymptotic.mk_sub, ← Asymptotic.pack_const]
  refine Eq.trans ?_ (Asymptotic.pack_mk _ _ (fun i r => T.diff M (i,r)))
  congr 1
  funext i
  symm
  rw [Asymptotic.mk_eq_const]
  have t := Rear.tendsto (T.L i.1) i.2 T.S T.d T.h
  refine (((t (M i)).sub (t (T.raw i))).mono_left (Ultrafilter.of_le _)).congr ?_
  exact fun r => sub_sub_sub_cancel_right ..

structure Report (I J : Type) where
  n : ℕ
  [nz : NeZero n]
  D : J → I → ℕ

attribute [instance] Report.nz

instance : Nonempty (Report I J) := ⟨⟨1,0⟩⟩

def Valid (r : Sample B Ω → Report I J) : Prop :=
  ∀ᶠ z in T.full, (T.scene z).Good (T.scores z.1.1) (1/T.zoom z) (r z).n (r z).D

theorem valid : ∃ r, T.Valid r := by
  have e : ∀ᶠ z in T.full, ∃ r : Report I J,
      (T.scene z).Good (T.scores z.1.1) (1/T.zoom z) r.n r.D := by
    filter_upwards [T.pos] with z hz
    refine ((T.scene z).good (s := T.scores z.1.1)
      (fun i j => div_nonneg (T.hs i j).le hz.le) (one_div_pos.mpr hz)).elim fun n good => ?_
    let : NeZero n := ⟨good.1.ne'⟩
    exact good.2.elim fun D hd => ⟨⟨n,D⟩,hd⟩
  refine ⟨fun z => Classical.epsilon _, e.mono fun z hz => Classical.epsilon_spec hz⟩

variable {T} {r : Sample B Ω → Report I J}

def Report.frac (r : Report I J) (b : ℝ) (j : J) (i : I) : ℝ := (r.D j i : ℝ)/r.n/b

theorem Valid.scale (hr : T.Valid r) (i : I) (j : J) :
    Tendsto (fun z => (r z).frac (T.zoom z) j i) T.full (𝓝 (T.a i j)) := by
  classical
  refine (T.ex i j).elim fun f exposure => ?_
  have hf := exposure.1
  have h := exposure.2
  have h0 : f 0 = 0 := by
    have e := h.self_of_nhds
    simp at e
    exact Asymptotic.const_eq_zero.mp e.symm
  apply expose _ hf h0
  have pos := T.hs i j
  filter_upwards [h, le_mem_nhds (neg_lt_zero.mpr pos)] with t ht ht'
  let s := T.s + Pi.single i (Pi.single j t)
  have hs : 0 ≤ s := by
    intro u v
    by_cases hu : u = i
    · subst u
      by_cases hv : v = j
      · subst v
        simpa [s, add_comm] using neg_le_iff_add_nonneg.mp ht'
      · simpa [s, hv] using (T.hs i v).le
    · simpa [s, hu] using (T.hs u v).le
  let M := plain T.L T.b s
  have eq : T.cost M - T.cost T.raw = Asymptotic.const _ (f t) := by
    rw [cost, cost, cost_plain _ _ _ T.rate _ _ _ _ hs,
      cost_plain _ _ _ T.rate _ _ _ _ (fun u v => (T.hs u v).le),
      ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simpa [s] using ht
    · intro u _ hu; simp [s,hu]
  have lim : Tendsto (T.diff M) T.full (𝓝 (f t)) := by
    rw [← Asymptotic.mk_eq_const, ← T.diff_outer, eq, Asymptotic.outer_const]
  refine ⟨_, add_zero (f t) ▸ lim.add (T.large.const_div_atTop 1), ?_⟩
  filter_upwards [hr, T.pos] with z hz hp
  dsimp only [diff]
  rw [sub_add, le_sub_iff_add_le']
  refine le_trans (add_le_add le_rfl ?_) (hz.perturb (t := fun i j => s i j / T.zoom z)
    (fun i j => div_nonneg (hs i j) hp.le))
  rw [Finset.sum_comm]
  simp [scores, zoom, s, Pi.single_apply, ite_apply, add_div, ite_div, mul_ite, Report.frac]
  rw [← mul_div_assoc, mul_div_right_comm]

variable (T)

abbrev cut (z : Sample B Ω) := 1 / (T.zoom z)^2
abbrev logp (z : Sample B Ω) := log ((T.L z.1.1).av p.val)

def loss (r : Sample B Ω → Report I J) (j : J) (z : Sample B Ω) :=
  Scene.loss (r z).n ((r z).D j) (T.cut z) √(T.zoom z) (T.logp z)

omit [Fintype I] [Costs] in
private theorem squeeze : Tendsto (fun z => √(T.zoom z) * T.logp z) T.full (𝓝 0) := by
  refine T.rate.2.elim fun C hC => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_sqrt_atTop.comp T.large).const_div_atTop (-C))
    (tendsto_const_nhds (x := (0:ℝ))) ?_ ?_
  · filter_upwards [T.pos, T.tendsto_outer.eventually hC] with z hz h
    rw [Function.comp_apply, div_le_iff₀' (sqrt_pos.mpr hz),
      ← mul_assoc, mul_self_sqrt hz.le, neg_le]
    simpa only [mul_neg] using h
  · exact Eventually.of_forall fun z => mul_nonpos_of_nonneg_of_nonpos
      (sqrt_nonneg _) (log_nonpos ((T.L _).av_p_pos.le) ((T.L _).av_p_lt.le))

variable {T} in
theorem Valid.loss (hr : T.Valid r) (j : J) : Tendsto (T.loss r j) T.full (𝓝 0) := by
  have one (i : I) : Tendsto (fun z =>
      3 / T.zoom z * (r z).frac (T.zoom z) j i -
        (√(T.zoom z) * T.logp z) * (1 + (r z).frac (T.zoom z) j i))
      T.full (𝓝 0) := by
    simpa only [zero_mul, sub_self] using
      ((T.large.const_div_atTop 3).mul (hr.scale i j)).sub
        (T.squeeze.mul ((hr.scale i j).const_add 1))
  have h := tendsto_finsetSum Finset.univ (fun i _ => one i)
  rw [Finset.sum_const_zero] at h
  apply h.congr'
  filter_upwards [T.pos] with z hz
  have hn : 0 < ((r z).n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [Trial.loss, Scene.loss, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cut Report.frac
  field_simp
  rw [sq_sqrt hz.le, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    mul_left_comm _ (T.zoom z), mul_self_sqrt hz.le]
  grobner

omit [Costs] in
theorem wire : Tendsto (fun z => Scene.budget I T.d T.h (T.zoom z)) T.full (𝓝 0) := by
  simpa [Scene.budget] using tendsto_finsetSum Finset.univ
    (fun j _ => tendsto_finsetSum (Finset.univ (α := I)) (fun _ _ =>
      (boseCost_tendsto_atTop (dist T.d (T.h j))).comp T.large))

omit [Costs] [Fintype I] in
private theorem eventually_ok : ∀ᶠ z in T.full,
    let L := T.L z.1.1
    L.threshold z.1.2 ≤ exp (-T.zoom z) ∧
    ∃ x ∈ L.S z.1.2, L.av x = exp (-T.cut z) := by
  refine (eventually_tensor _ _).mpr ((eventually_tensor _ _).mpr ?_)
  filter_upwards [T.rate.1.eventually (eventually_gt_atTop 0)] with ω hb
  refine ((T.L ω).onto _ (exp_pos (-(1 / (T.b ω)^2)))).elim fun x hx => ?_
  have hxO := (T.L ω).mem_O_of_lt (x := x) (by rw [hx, exp_lt_one_iff, neg_lt_zero]; positivity)
  filter_upwards [(T.L ω).eventually_mem_S hxO,
    (T.L ω).tendsto_threshold.eventually (ge_mem_nhds (exp_pos (-T.b ω)))] with i hi he
  exact Eventually.of_forall fun _ => ⟨he,x,hi,hx⟩

/--
Exposed-score determinant estimate. For raw bodies at fixed positive
scores `s`, the fresh cost gain of passing to legs `M` is at least the sum
of `G j` over the lines `j`, evaluated at their exposures.
Here `g` records the monomial bonuses (`Bonus`), assumed monotone-net,
and `G` lower bounds their uniform-composition expectations.
-/
theorem gain [DecidableEq I] (M : Legs J I T.L)
    (g : Ω → J → (I → ℕ) → ℝ) (G : J → (ℝ × (I → ℝ)) → ℝ)
    (ct : ∀ j, ContinuousAt (G j) (0, fun i => T.a i j)) (bonus : Bonus T.u T.L T.b T.s M g)
    (ok : ∀ᶠ ω in T.u, ∀ j,
      Monotone (net (T.scores ω) (g ω) j) ∧
      ∀ (d : I → ℕ) (n : ℕ) [NeZero n],
        G j (1/T.b ω, fun i => (d i:ℝ)/n/T.b ω) ≤ mean d n (g ω j)) :
    Asymptotic.const _ (∑ j, G j (0, fun i => T.a i j)) ≤ T.cost M - T.cost T.raw := by
  refine T.valid.elim fun r hr => ?_
  let target j := G j (0, fun i => T.a i j)
  let term j z := G j (1/T.zoom z, (r z).frac (T.zoom z) j) - T.loss r j z
  have lim j : Tendsto (term j) T.full (𝓝 (target j)) := by
    rw [← sub_zero (target j)]
    exact ((ct j).tendsto.comp ((T.large.const_div_atTop 1).prodMk_nhds
      (tendsto_pi_nhds.mpr (fun i => hr.scale i j)))).sub (hr.loss j)
  have t := ((tendsto_finsetSum _ (fun j (_ : j ∈ Finset.univ) => lim j)).sub
    (T.large.const_div_atTop 1)).sub T.wire
  rw [sub_zero, sub_zero] at t
  change Asymptotic.const _ (∑ j, target j) ≤ _
  rw [← Asymptotic.outer_le (v := rear), Asymptotic.outer_const, diff_outer,
    ← Asymptotic.mk_eq_const.mpr t]
  apply Asymptotic.mk_mono
  refine (hr.and (T.pos.and ((T.tendsto_flat.eventually bonus).and
    ((T.tendsto_outer.eventually ok).and T.eventually_ok)))).mono fun z h => ?_
  have hz := h.1
  have hp := h.2.1
  have bonus := h.2.2.1
  have ok := h.2.2.2.1
  have he := h.2.2.2.2
  -- Move the raw cost and the budget to the opposite sides, and
  -- substitute a lower bound on the total gain.
  have account {a b c d x y : ℝ} (hle : x ≤ y) (h : a - b + y ≤ c + d) :
      x - b - d ≤ c - a := by
    rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le,
      sub_add_eq_add_sub, add_comm x, ← sub_add_eq_add_sub]
    exact (add_le_add le_rfl hle).trans h
  let L := T.L z.1.1
  let : CharZero L.lab.K := inferInstanceAs (CharZero B)
  have cut_pos : 0 < T.cut z := by unfold cut; positivity
  have bound := hz.gain hp ((L.S_le_O z.1.2).trans L.O_le_int)
    (Rear.symmetry _ _ _ _ _ _ he.1)
    cut_pos he.2 p.property L.av_p_lt (sqrt_pos.mpr hp) (M z.1) (g z.1.1)
    (fun j => (load_net ..).mpr (bonus j)) (fun j => (ok j).1)
  exact account (Finset.sum_le_sum fun j _ => sub_le_sub ((ok j).2 ..) le_rfl) bound

end Trial
end OAI.NumberTheory.Beal.Degree
