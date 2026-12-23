import OAI.NumberTheory.Primes
-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Profile.ProductUnary
import OAI.NumberTheory.ABC.Witt.Shape
import OAI.NumberTheory.Beal.ProbeCalculus.Push

noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open Cone Profile ProbeCalculus «G» Filter MeasureTheory OAI.NumberTheory.ABC.Witt
variable {«B»} [Field «B»] [CharZero «B»] {«p» : Nat.Primes}
  {«L» : LocalModel «B» «p»} {I a d f} [Bose]
  {Ω : World L.series}
omit [Bose] in
def Low (a d : ℝ) (f : ℝ → ℝ)  := Q r OVal r → r * C F f r a ≤ d
local notation "p" => (Probe.tap <| up a : L.Screen I Shape.id)
local notation "ΣK" "P" => L.raster I Shape.id a f
lemma has_low_congr (hf : Radial a f) {c} (hc : Score «L» c d) (he : Low a d f)
    {x y}: Ω.Has ΣK P x → Ω.Has p y → (tail i F U «B» Q «w» L.red i c ∣ y i «w» - x i «w») →
        Ω.Has ΣK P y:= by
  intro hx hy hd
  rw [← sub_add_cancel y x]
  apply World.Has.add _ hx
  apply (World.has_pull.mp
    <| V hy.sub w hx.mono tap_le_raster hf post_tapSeq _ |>.mono <| raster_pull hf le_rfl hc ▸
      raster_le_tap W radial_bend hf le_rfl hc.nonneg
      μ _ hr max_le le_rfl <| sub_le_comm.mpr <| le_div_iff₀' hr |>.mpr <| he _ hr).2.congr
  exact hd.mono μ _ hi funext ν «w» Function.invFun_eq <| hi «w» |>.imp μ _ h h.symm

/-! ### Truncation lifts -/

variable {n}

lemma raster_pull_final : Radial a f → (L.raster I G W.shape «p» u n a f).pull F up a
    (k W.final) =
      L.raster I .id a (f <| (T «p» ℝ ^ n)⁻¹ * ·) := by
  intro hf
  have hp  := p.prop.pos
  simpa   using
    raster_pull_unary   (by positivity) one_pos hf _
      <| W.reflects_final «p» n

lemma raster_push_trunc_succ: Radial a f → (L.raster I G W.shape «p» u n a f).push
    (k W.trunc n.le_succ |>.toAddMonoidHom) =
      L.raster I Res W.shape a f := by
  intro hf
  apply Probe.push_eq_of_exact _
    (k W.trunc_surjective _) (k W.exact_final) F tap_le_raster hf
  simpa   using
    raster_pull_unary_le   one_pos one_pos hf <| W.trunc_op ..
  have hp  := p.prop.pos
  have ht : OVal (T «p» ℝ ^ n)⁻¹
  positivity
  rw [raster_pull_final hf, raster_cap hf, raster_cap hf, raster_cap <| hf.dilate ht, (by
    change Measure.sum _ =
      Measure.sum _ + _
    simp [Measure.sum_fintype, Fin.sum_univ_castSucc] : L.μShape I G W.shape «p» u n 1 =
      L.μShape I G W.shape «p» n 1 + L.μShape I .id cap 1 («p» ^ n : ℕ)),
    integral_add_measure G integrable_base _ hf <| integrable_base _ hf,
    Nat.cast_pow, one_div, map_add, μShape_id, μShape_id, ← one_mul (T «p» ℝ ^ n)⁻¹,
    L.bose.μ_mul I 1 ht, one_mul, integral_map <| by fun_prop]
  exact hf.measurable.sub measurable_const |>.aestronglyMeasurable

lemma has_base_lift n (hf : Radial a f) {x} : Ω.Has (L.raster I .id a f) x → E y Ω.Has
    (L.raster I G W.shape «p» u n a f) y ∧ (μ j ω W.base <| y j ω) = x :=
  by
  intro hx
  induction n with
  | zero =>
    exact receipt _ (World.has_pull.mp (by
      simp_all [raster_pull_final, pow_zero, inv_one, one_mul] : Ω.Has (L.raster .. |>.pull F up a
        k W.final) x) |>.2) rfl
  | succ n ih =>
    obtain ⟨z, hz, rfl⟩ := ih
    rw [← raster_push_trunc_succ hf, World.has_push k W.trunc_surjective _] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    tauto

theorem has_raster_frob (hf : Radial a f) (he : Low a (-Real.log F L.av p.val) f)
    q (hq : E n q = p.val ^ n)
    {x} (hx : Ω.Has (L.raster I .id a (f <| q * ·)) x) :
    Ω.Has ΣK P μ i «w» x i «w» ^ q := by
  obtain ⟨n, rfl⟩ := hq
  have ht : OVal T («p» ^ n : ℕ) ℝ
  exact_mod_cast pow_pos p.prop.pos n
  obtain ⟨y, hy, rfl⟩ := has_base_lift n F hf.dilate ht hx
  have h := raster_pull_unary_le («L» := «L») (I := I) one_pos
    G pow_pos p.prop.pos n hf <| W.ghost_op ..
  simp only [Nat.cast_one, div_one] at h
  apply has_low_congr hf ⟨natCast_mem .., by rw [neg_neg, Real.exp_log L.av_p_pos]⟩ he
    (World.has_pull.mp <| hy.mono h).2
        <| V hx.mono w tap_le_raster hf.dilate ht post_tapSeq μ _ x x ^ («p» ^ n: ℕ)
  simp [red_natCast, Eventually.of_forall, W.ghost_dvd]
end OAI.NumberTheory.Beal.LocalModel.H

namespace OAI.NumberTheory.Beal.LocalModel.Saturation
open Cone Profile ProbeCalculus «G» H Filter Set MeasureTheory
open scoped Topology
variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  {«L» : LocalModel «B» «p»} {«F» : Type} [Finite «F»] {q : ℕ}
structure Labels («L» : LocalModel «B» «p») q (l : «F» → «B»)  where
  mem : Q x l x ∈ L.O
  fixed : Q x L.av (l x ^ q - l x) < 1
  sep : R x y x ≠ y → L.av (l x - l y) = 1

variable {l : «F» → «B»}
def code («L» : LocalModel «B» «p») (l : «F» → «B») i x := L.red i <| l x
local notation "K" => code «L» l
section
variable (hl : Labels «L» q l)
include hl
lemma Labels.sep_code :
    tail i F U «B» Pairwise μ x y L.av (L.lift i G K i x - L.lift i G K i y) = 1 := by
  filter_upwards [eventually_all.mpr (L.eventually_mem_S <| hl.mem ·)] with i hi x y hxy
  let v := l x - l y
  have hu : L.av (L.lift i G K i x - L.lift i G K i y - v) < 1
  apply lt_of_le_of_lt _ <| L.threshold_lt i
  apply (L.red_eq_iff (L.S i |>.sub_mem F L.lift_mem _ <| L.lift_mem _)
    <| L.S i |>.sub_mem F hi x <| hi y).mp
  rw [L.red_sub F L.lift_mem _ <| L.lift_mem _, L.red_sub F hi x <| hi y, red_lift, red_lift]
  rfl
  have hv : L.av v = 1 := hl.sep x y hxy
  simpa only [sub_add_cancel, max_eq_right hu.le, hv]
    using L.ultra.add_eq_max_of_ne L.av.map_neg V hu.trans_eq hv.symm ne

lemma Labels.inj : tail i F U «B» Function.Injective <| K i := by
  filter_upwards [hl.sep_code] with i hi x y h
  by_contra hn
  simpa [h] using hi hn
end

/-- Positive score sufficient for label errors as well as Witt ghost errors. -/
structure Margin («L» : LocalModel «B» «p») q (l : «F» → «B») («k» : ℝ)  where
  pos : OVal «k»
  low : «k» ≤ -Real.log F L.av p.val
  dvd : E c Score «L» c «k» ∧
    tail i F U «B» R x n L.red i c ∣ code «L» l i x - code «L» l i x ^ q ^ n

variable [Bose] {I : Sector} {«k» A D a b t : ℝ} {s : Set ℝ}
def Cover (q : ℕ) (s : Set ℝ) (A : ℝ)  := Q r A ≤ r → E n r / q ^ n ∈ s
local notation "ΣK" "P" => L.raster I Shape.id
omit [Bose] in
def radial (hs : IsBand s) := hs.window_rise a b |>.toRadial

omit [Finite «F»] in
lemma propagate (hq : E m q = p.val ^ m) (hk : Margin «L» q l «k»)
    (hs : IsBand s) (hA : OVal A) (h : Cover q s A) (hab : a ≤ b) (hd : D * C b a ≤ «k»)
    {«W» : World L.series} {x : W.Val _}
    (hx : W.Has G ΣK P a W rise a b s μ i «w» K i <| x i «w») :
    W.Has G ΣK P a W rise a b G Icc A D μ i «w» K i <| x i «w» := by
  apply World.has_of_approx hx.typed
  intro ε hε
  let p₀ j := W.Has G ΣK P a j μ i «w» K i <| x i «w»
  have hD := isBand_Icc hA D
  suffices E j Radial .. ∧ p₀ j ∧
      cost .. ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    exact receipt _ hj' by rwa [raster_defect F radial hD hj, Asymptotic.const_le]
  obtain ⟨m, hm⟩ := hq
  let s' n := Icc A D ∩ (· / q ^ n) ⁻¹' s
  obtain ⟨c, hc, hdiv⟩ := hk.dvd
  apply approx_of_countable _ F radial hD p₀ _ (rise a b <| s' ·) _ _ hε
  intro _ _ hf hg pf pg
  unfold p₀; rw [← raster_sup hf hg, World.has_sup]
  grind
  intro n
  have hf : Radial a <| rise a b <| s' n := radial <| hD.subset inter_subset_left <|
    hD.measurable.inter <| hs.measurable.preimage <| by fun_prop
  have he : Low a «k» <| rise a b <| s' n
  intro r hr
  by_cases hr : r ∈ s' n
  rw [rise_of_mem _ _ hr, max_eq_right hab]
  exact X mul_le_mul_of_nonneg_right hr.1.2 F sub_nonneg.mpr hab trans hd
  simpa  [rise_of_notMem _ _ hr] using hk.pos.le
  use hf, has_low_congr hf hc he
    (has_raster_frob hf (μ r hr he r hr |>.trans hk.low) (q ^ n)
     ⟨m * n, by simp_all [pow_mul]⟩ <| hx.mono J)
    w hx.mono tap_le_raster F radial hs
    <| hdiv.mono <| by simp_all
  simp
  have hqn : OVal T q ℝ ^ n
  rw [hm]
  exact_mod_cast pow_pos G pow_pos p.prop.pos m n
  apply raster_mono F hf.dilate hqn <| radial hs
  intro r hr
  by_cases h : q ^ n * r ∈ s' n
  have hm  := by simpa  [mul_div_cancel_left₀ _ hqn.ne'] using h.2
  simp_all [rise_of_mem]
  simpa  [rise_of_notMem _ _ h] using radial hs |>.le hr
  intro r _ t hat ht
  have hr : r ∈ Icc A D
  grind [rise_of_notMem]
  obtain ⟨n, hn⟩ := h r hr.1
  rw [rise_of_mem _ _ hr] at ht
  use n, ht.le.trans_eq (rise_of_mem _ _ <| by grind).symm

omit [Bose] in
lemma line_cost «μ» [Spectrum «μ»] : a < b → OVal A → OVal D → cost «μ» W line a b M C b a A
    W rise a b G Icc A D ≤ μ.real F Ici D * C b a :=
  by
  intro hab hA hD
  have hs := mul_pos F sub_pos.mpr hab hA
  rw [← max_eq_right hab.le, ← integral_rise measurableSet_Ici, max_eq_right hab.le]
  apply integral_le «μ» W cost_int «μ» F radial_line hs F radial G isBand_Icc hA _
      <| integrable_base
    «μ» <| radial_rise _ _ measurableSet_Ici
      <| gt_mem_nhds hD |>.filter_mono nhdsWithin_le_nhds |>.mono <| by simp
  intro r hr
  have h₁ := div_nonneg hs.le hr.le
  have h₂ (h : r ≤ A) : b - a ≤ C b a * A / r
  apply le_div_iff₀ hr |>.mpr
  simp_all
  simp only [line, bend, rise, mem_Icc, mem_Ici]
  grind

variable [Nonempty «F»]
local notation "ΣK" "R" => Read L.series (fun _ => Env.atom I «F»)
local notation "T(" a ")" => (Read.tap (up a) fun _ => id : ΣK R)
local notation "ΣK" "S" => (Probe.read (ΣK P 0 <| rise 0 t s) K : ΣK R)
local notation "L" => L.μShape I Shape.id 1
local notation "ΣK" "tail" => (Measure.real L <| Ici D)
local notation "ΣK" "fee" => (((Nat.card «F» : ℝ) - 1) * A)
local notation "ΣK" "C" => Asymptotic.const (U «B»)
section
variable (hl: Labels «L» q l) (hq: E m q = p.val ^ m) (hk: Margin «L» q l «k») (hs : IsBand s) (hA :
    OVal A) (h : Cover q s A) (hD : OVal D)
include hl hq hk hs hA h hD
lemma step (ha : Z a) (hab : a < b) (hb : b ≤ t) (hd : D * C b a ≤ «k») :
    T(b).UB (T(a) ⊔ ΣK S) <| ΣK C <| B ΣK fee ΣK tail * C b a := by
  have hr := mul_pos F sub_pos.mpr hab hA
  have hw : tail i F U «B» X Env.atom I «F» Typed I <| K i
  simp
  rw [add_mul, map_add]
  refine (by
    rw [mul_right_comm .., mul_assoc, raster_line hr]
    apply L.bose.ub_tap_read_ask _ hl.sep_code hr.le
    simp : T(b).UB (ΣK P a _ |>.read K) _).trans <| Probe.read_ub hw .. |>.mono le_rfl (by
    have hf : Radial 0 <| rise 0 t s := radial hs
    intro «W» x
    rw [World.sees_sup, World.sees_tap, World.sees_read hw, World.sees_read hw]
    rintro ⟨⟨hy, ht⟩, _, hx⟩
    use hy, propagate hq hk hs hA h hab.le hd
      <| World.has_sup.mpr ⟨hx, World.has_tap.mpr mk hx.typed ht.map K⟩ |>.mono <| by
      rw [raster_raise hf ha]
      apply raster_mono F radial hs <| hf.raise ha
      unfold rise
      grind : X ΣK P a _ read K ≤ T(a) ⊔ ΣK S) |>.weaken J
  rw [raster_defect F radial_line hr <| radial <| isBand_Icc hA _, Asymptotic.const_le]
  apply line_cost <;> assumption

lemma finite_bound (ht : OVal t) :
    T(t).UB ΣK S <| ΣK C <| B ΣK fee ΣK tail * t := by
  obtain ⟨n, hn⟩ := exists_lt_nsmul hk.pos _
  simp at hn
  have hn0  := pos_of_mul_pos_left (mul_pos hD ht |>.trans hn) hk.pos.le
  let z := t / n
  have hz : OVal z := div_pos ht hn0
  have e : n * z = t := mul_div_cancel₀ _ hn0.ne'
  suffices ∀ m : ℕ, m * z ≤ t → T(m * z).UB ΣK S F ΣK C M B ΣK fee ΣK tail M m z by
    simpa only [e] using this n e.le
  intro m
  induction m with
  | zero =>
    simp
    intro
    apply Read.le_iff_ub_zero.mp
    simp
  | succ m ih =>
    intro hb
    have hab : m * z < (u m : ) * z
    simp_all
    have hi := V ih F hab.le.trans hb sup_right ΣK S
    rw [sup_idem] at hi
    refine step hl hq hk hs hA h hD (by positivity) hab hb J |>.trans hi |>.weaken J
    simpa [add_mul] using by
      rw [← mul_div_assoc]
      exact div_le_iff₀' hn0 |>.mpr hn.le
    rw [← map_add, ← mul_add, sub_add_cancel]
end

theorem bound: Labels «L» q l → (E m q = p.val ^ m) → IsBand s → OVal A → Cover q s A → T(t).UB ΣK S
    F ΣK C M ΣK fee G max 0 t :=
  by
  intro hl hq hs hA h
  rcases le_or_gt t 0 with ht | ht
  simpa [max_eq_left ht] using Read.le_iff_ub_zero.mp <|
      (names «W» x hx World.sees_tap.mpr ⟨hx.assigns,
    hx.assigns.zero.cool <| by simpa⟩ : T(t) ≤ G Probe.read (L.raster I Shape.id 0 <| rise 0 t s) K)
  rw [max_eq_right ht.le]
  obtain ⟨«k», hk⟩ : E «k» Margin «L» q l «k»
  have ha  :=
    eventually_all.mpr ν x (by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using show Continuous (Real.exp <| -·) by fun_prop |>.tendsto 0 : Tendsto (Real.exp
        <| -·) (𝓝[>] 0) _).eventually <| lt_mem_nhds <| hl.fixed x
  obtain ⟨«k», hk, hlow, ha⟩ :=
    ((show ∀ᶠ «k» in 𝓝[>] T 0 ℝ, OVal «k» from self_mem_nhdsWithin).and
      <| V eventually_le_nhds F neg_pos.mpr G Real.log_neg L.av_p_pos L.av_p_lt filter_mono
        nhdsWithin_le_nhds |>.and ha).exists
  obtain ⟨c, hc⟩ := exists_score «L» hk
  use «k», hk, hlow, c, hc, eventually_all.mpr ν x J
  let y := (l x ^ q - l x) / c
  have hy : y ∈ L.O
  apply L.mem_O_of_lt
  rw [map_div₀, hc.av]
  exact V div_lt_one F Real.exp_pos _ mpr <| ha x
  have hc0 : c ≠ 0
  intro h
  apply Real.exp_pos _ |>.ne
  rw [← hc.av, h, map_zero]
  filter_upwards [L.eventually_mem_S hy, L.eventually_mem_S hc.mem, L.eventually_mem_S <| hl.mem x]
    with i hy hc hx n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ← sub_add_sub_cancel ..]
    apply dvd_add _ <| dvd_trans ih <| sub_dvd_pow_sub_pow ..
    rw [← dvd_neg, neg_sub]
    use L.red i y
    rw [code, ← L.red_pow hx, ← L.red_sub (L.S i |>.pow_mem hx _) hx,
      ← L.red_mul hc hy, mul_div_cancel₀ _ hc0]
  apply Read.ub_of_approx
  intro ε hε
  obtain ⟨D, hD, hD'⟩ := (eventually_gt_atTop 0 |>.and
    <| (by
    have hm := tendsto_measure_iInter_atTop (by simp)
      (μ _ _ Ici_subset_Ici.mpr)
      mk 1 Spectrum.tail («μ» := L) _ one_pos |>.ne
    rw [(by ext; simp [exists_gt] : ⋂ x , Ici x = ∅), measure_empty] at hm
    simpa   using!
      (ENNReal.tendsto_toReal <| by simp).comp hm : Tendsto (Measure.real L <| Ici ·)
        ..).eventually <| ge_mem_nhds <| div_pos hε ht).exists
  apply finite_bound hl hq hk hs hA h hD ht |>.weaken
  rw [← map_add, Asymptotic.const_le, add_mul]
  exact add_le_add le_rfl <| le_div_iff₀ ht |>.mp hD'
