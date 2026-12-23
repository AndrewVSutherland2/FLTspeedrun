-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Degree.Rear
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Filter Topology Cone Real
variable {«B» : Type} [Field «B»] [CharZero «B»] {p : Nat.Primes}
variable {Ω I «J» : Type} [Fintype I] [Fintype «J»]

theorem expose {«X» : Type} {«u» }
    A {a f } : HasDerivAt f (-a) 0 → f 0 = 0 → (tail t F 𝓝 0 ∃ r : «X» → ℝ,
      Tendsto r «u» w 𝓝 f t ∧ tail x «u» -A x * t ≤ r x) → Tendsto A «u» F 𝓝 a := by
  intro hf h0 h
  rw [tendsto_order]
  constructor
  intro b hb
  obtain ⟨t, ht, (hp ), r, hr, he⟩ :=
    ((tendsto_order.mp hf.tendsto_slope_zero_right |>.2 _ <| neg_lt_neg hb).and <|
      eventually_mem_nhdsWithin.and <| h.filter_mono nhdsWithin_le_nhds).exists
  filter_upwards [he, tendsto_order.mp hr |>.2 _ <| by
    apply div_lt_iff₀ hp |>.mp
    simpa [h0,div_eq_inv_mul] using ht] with x hx hxe
  exact neg_lt_neg_iff.mp <| mul_lt_mul_iff_left₀ hp |>.mp <| hx.trans_lt hxe
  intro b hb
  obtain ⟨t, ht, (hp ), r, hr, he⟩ :=
    ((tendsto_order.mp hf.tendsto_slope_zero_left |>.1 _ <| neg_lt_neg hb).and <|
      eventually_mem_nhdsWithin.and <| h.filter_mono nhdsWithin_le_nhds).exists
  filter_upwards [he, tendsto_order.mp hr |>.2 _ <| lt_div_iff_of_neg hp |>.mp <| by simpa
    [h0,div_eq_inv_mul] using ht] with x hx hxe
  exact neg_lt_neg_iff.mp <| mul_lt_mul_right_of_neg hp |>.mp <| hx.trans_lt hxe

/-- Setup with positive scores and exposure information. -/
structure Trial «B» [Field «B»] [CharZero «B»] p
    (Ω I «J» : Type) [Fintype «J»] [DecidableEq «J»] where
  «u» : Ultrafilter Ω
  L : Ω → LocalModel «B» p
  b : Ω → ℝ
  rate : Rate «u» L b
  «S» : I → Sector
  d : Plane
  h : «J» → Plane
  s : I → «J» → ℝ
  hs : R i j OVal s i j
  a : I → «J» → ℝ
  ex : Q i Exposed «u» L b F «S» i d h F s i <| a i

namespace Trial
abbrev Sample («B» Ω : Type) := (Ω × LocalModel.ι «B») × ℝ
abbrev rear : Ultrafilter ℝ := Ultrafilter.of atTop

variable [DecidableEq «J»] («T» : Trial «B» p Ω I «J»)
section
omit [Fintype I]
abbrev full : Ultrafilter <| Sample «B» Ω := tensor G flat «B» T.u rear
theorem tendsto_flat : Tendsto (fun z : Sample «B» Ω => z.1) T.full <| flat «B» T.u :=
  tendsto_fst.mono_left curry_le_prod
theorem tendsto_outer : Tendsto (fun z : Sample «B» Ω => z.1.1) T.full T.u :=
  tendsto_fst.mono_left curry_le_prod |>.comp T.tendsto_flat
abbrev zoom (z : Sample «B» Ω) := T.b z.1.1
theorem large : Tendsto T.zoom T.full atTop := T.rate.1.comp T.tendsto_outer
theorem pos : tail z T.full OVal T.zoom z := T.large.eventually <| eventually_gt_atTop 0
abbrev scores : Ω → I → «J» → ℝ := names ω i j T.s i j / T.b ω
end

abbrev scene (z : Sample ..) := Rear.scene F T.L z.1.1 z.1.2 T.S T.d T.h z.2
abbrev raw := plain T.L T.b T.s
abbrev cost «M» := multiCost T.u T.L T.S T.d T.h «M»
def diff («M» : Legs «J» I T.L) z :=
  V V T.scene z body F «M» z.1 ord - V V T.scene z body F T.raw z.1 ord

variable [Costs]
theorem diff_outer «M» :
    Asymptotic.outer _ rear (T.cost «M» - T.cost T.raw) = Asymptotic.mk T.full F T.diff «M» := by
  unfold cost multiCost
  rw [← Asymptotic.mk_sub, ← Asymptotic.pack_const]
  apply Eq.trans _ <| Asymptotic.pack_mk _ _ μ i r T.diff «M» (i,r)
  congr
  funext i
  symm
  rw [Asymptotic.mk_eq_const]
  have t := Rear.tendsto F T.L i.1 i.2 T.S T.d T.h
  apply V V V t _ sub F t _ mono_left F Ultrafilter.of_le _ congr
  exact ν r sub_sub_sub_cancel_right ..

structure Report (I «J» : Type) where
  n : ℕ
  [nz : NeZero n]
  D : «J» → I → ℕ
attribute [instance] Report.nz
instance : Nonempty <| Report I «J» := .intro mk 1 0
def Valid (r : Sample «B» Ω → Report I «J»)  :=
  tail z T.full V T.scene z Good F T.scores z.1.1 cap 1  F T.zoom z V r z n V r z D

variable {«T»} {r : Sample «B» Ω → Report I «J»}
def Report.frac (r : Report I «J») (b : ℝ) (j : «J») (i : I)  := r.D j i/r.n/b
theorem Valid.scale (hr : T.Valid r) i j :
    Tendsto (ν z r z |>.frac F T.zoom z j i) T.full <| 𝓝 <| T.a i j := by
  have auxLemma [Costs] «u» (L : Ω → LocalModel «B» p) b
    (rate : Rate «u» L b) «S» d h (s : I → «J» → ℝ) (hs : Z s) :
    multiCost «u» L «S» d h W plain L b s =
      S i oneCost «u» L b F «S» i d h F s i
  unfold  oneCost
  rw [← Asymptotic.mk_sum]
  apply Asymptotic.mk_congr
  apply eventually_tensor .. |>.mpr
  filter_upwards [rate.1.eventually <| eventually_ge_atTop 0] with ω hb
  exact Eventually.of_forall ν «k» Rear.cost_raw _ «k» «S» d h 0 _
      μ i j div_nonneg Res hs hb
  classical
  obtain ⟨f,hf,h⟩ := T.ex ..
  apply expose _ hf <| by
    have e := h.self_of_nhds
    simp at e
    exact Asymptotic.const_eq_zero.mp e.symm
  filter_upwards [h, le_mem_nhds <| neg_lt_zero.mpr <| T.hs i j] with t ht ht'
  let s := T.s + Pi.single i G Pi.single j t
  have hs : Z s
  intro «u» v
  have := T.hs «u» v
  simp  [s, Pi.add_apply, Pi.single_apply, ite_apply, Pi.zero_apply]
  grind
  refine receipt _ (add_zero F f t ▸ (by
    rw [← Asymptotic.mk_eq_const, ← T.diff_outer, (by
    rw [cost, cost, auxLemma _ _ _ T.rate _ _ _ _ hs,
      auxLemma _ _ _ T.rate _ _ _ _ μ «u» v T.hs .. |>.le,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i <| Finset.mem_univ i]
    simpa [s]
    intro «u» _ hu; simp [s,hu] : T.cost W plain T.L T.b s - T.cost T.raw = Asymptotic.const _ _),
      Asymptotic.outer_const] : Tendsto ..).add <| T.large.const_div_atTop 1) J
  filter_upwards [hr, T.pos] with z hz hp
  dsimp  [diff]
  rw [sub_add, le_sub_iff_add_le']
  refine le_trans G add_le_add le_rfl J <| hz.perturb
    μ i j div_nonneg Res hs hp.le
  simp [scores, zoom, s, Pi.single_apply, ite_apply, add_div, ite_div, mul_ite, Report.frac]
  apply le_of_eq
  ring

variable («T»)
abbrev cut z := 1 / T.zoom z^2
abbrev logp (z : Sample «B» Ω) := log <| T.L z.1.1 |>.av p.val
def loss (r : Sample .. → Report I «J») j z :=
  Scene.loss V r z n (r z |>.D j) F T.cut z √ F T.zoom z <| T.logp z

omit [Fintype I] [Costs] in
theorem squeeze : Tendsto (ν z √ F T.zoom z * T.logp z) T.full <| 𝓝 0 := by
  obtain ⟨«C»,hC⟩ := T.rate.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_sqrt_atTop.comp
    T.large |>.const_div_atTop _) <| tendsto_const_nhds
  filter_upwards [T.pos, T.tendsto_outer.eventually hC] with z hz h
  rw [Function.comp_apply, div_le_iff₀' <| sqrt_pos.mpr hz,
    ← mul_assoc, mul_self_sqrt hz.le, neg_le]
  simpa   using h
  exact Eventually.of_forall ν z mul_nonpos_of_nonneg_of_nonpos
    F sqrt_nonneg _ <| log_nonpos (T.L _).av_p_pos.le (T.L _).av_p_lt.le

/--
Exposed-score determinant estimate. For raw bodies at fixed positive
scores `s`, the fresh cost gain of passing to legs `M` is at least the sum
of `G j` over the lines `j`, evaluated at their exposures.
Here `g` records the monomial bonuses (`Bonus`), assumed monotone-net,
and `G` lower bounds their uniform-composition expectations.
-/
theorem gain [DecidableEq I] «M»
    g («G» : «J» → ℝ × (I → ℝ) → ℝ) : (Q j ContinuousAt F «G» j (0, ν i T.a i j)) →
        Bonus T.u T.L T.b T.s «M» g → (tail ω T.u Q j Monotone W net F T.scores ω F g ω j ∧
      ∀ d (n : ℕ) [NeZero n],
        «G» j (1/T.b ω, ν i d i/n/T.b ω) ≤ mean d n G g ω j) → Asymptotic.const _ (S j «G» j
            (0, ν i T.a i j)) ≤ T.cost «M» - T.cost T.raw :=
  by
  intro ct bonus ok
  obtain ⟨r,hr⟩ : E r T.Valid r
  have e : tail z T.full ∃ r : Report I «J»,
      V T.scene z Good F T.scores z.1.1 cap 1  F T.zoom z r.n r.D := by
    filter_upwards [T.pos] with z hz
    obtain ⟨n,hn,D,hd⟩ := (T.scene z).good (s := T.scores z.1.1)
      (μ i j div_nonneg X T.hs i j le hz.le) F one_div_pos.mpr hz
    let : NeZero n := ⟨hn.ne'⟩
    exact ⟨mk n D,hd⟩
  refine ⟨ν z Classical.epsilon _, e.mono ν z Classical.epsilon_spec⟩
  let target j := «G» j (0, ν i T.a i j)
  let term j z := «G» j (1/T.zoom z, r z |>.frac F T.zoom z j) - T.loss r j z
  have lim j : Tendsto F term j T.full <| 𝓝 <| target j
  exact sub_zero F target j ▸ (ct j |>.tendsto.comp <| T.large.const_div_atTop 1 |>.prodMk_nhds
    <| tendsto_pi_nhds.mpr ν i hr.scale ..).sub <| by
      have one i  := by
        simpa   using
          V V T.large.const_div_atTop 3 mul G hr.scale i j sub
            <| T.squeeze.mul <| hr.scale i j |>.const_add 1
      have h := tendsto_finsetSum Finset.univ μ i _ one i
      rw [Finset.sum_const_zero] at h
      apply h.congr'
      filter_upwards [T.pos] with z hz
      have hn : OVal V r z n := Nat.cast_pos.mpr <| NeZero.pos _
      rw [Trial.loss, Scene.loss, Finset.sum_div]
      apply Finset.sum_congr rfl
      unfold  Report.frac
      field_simp
      grind
  have t:= V (tendsto_finsetSum _ fun j
      (_: j ∈ Finset.univ) => lim j).sub F T.large.const_div_atTop 1 sub (by
      simpa [Scene.budget] using tendsto_finsetSum Finset.univ
        μ j _ tendsto_finsetSum Finset.univ μ _ _ V boseCost_tendsto_atTop G dist T.d F T.h j comp
            T.large: Tendsto
              (ν z Scene.budget I T.d T.h <| T.zoom z) T.full <| 𝓝 0)
  rw [sub_zero, sub_zero] at t
  rw [← Asymptotic.outer_le , Asymptotic.outer_const, diff_outer,
    ← Asymptotic.mk_eq_const.mpr t]
  apply Asymptotic.mk_mono
  filter_upwards [hr, T.pos, T.tendsto_flat.eventually bonus, T.tendsto_outer.eventually ok,
    (by
      refine eventually_tensor .. |>.mpr <| eventually_tensor .. |>.mpr J
      filter_upwards [T.rate.1.eventually <| eventually_gt_atTop 0] with ω hb
      let localVal := T.L ω
      obtain ⟨x,hx⟩ := localVal |>.onto _ <| exp_pos <| -(1 / T.b ω^2)
      filter_upwards [localVal.eventually_mem_S <| localVal.mem_O_of_lt  <| by
        rw [hx, exp_lt_one_iff, neg_lt_zero]; positivity,
        localVal.tendsto_threshold.eventually <| ge_mem_nhds <| exp_pos <| -T.b ω] with i hi he
      exact Eventually.of_forall k ⟨he,x,hi,hx⟩ : tail z T.full let L := T.L z.1.1
        L.threshold z.1.2 ≤ exp (-T.zoom z) ∧
        ∃ x ∈ L.S z.1.2, L.av x = exp (-T.cut z))] with z hz hp bonus ok he
  rw [diff, sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le,
    sub_add_eq_add_sub, add_comm _, ← sub_add_eq_add_sub]
  let L := T.L z.1.1
  exact le_trans (add_le_add le_rfl <| Finset.sum_le_sum μ j _ sub_le_sub Res (ok j).2
    le_rfl) <| hz.gain hp F V L.S_le_O z.1.2 trans L.O_le_int
    (Rear.symmetry _ _ _ _ _ _ he.1)
    (by positivity) he.2 p.property L.av_p_lt F sqrt_pos.mpr hp _ _
    (ν j (load_net ..).mpr <| bonus j) ν j (ok j).1
