-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Profile.ProductUnary
import OAI.NumberTheory.ABC.Witt.Shape
import OAI.NumberTheory.Beal.ProbeCalculus.Push

noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open Cone Profile ProbeCalculus G Filter MeasureTheory OAI.NumberTheory.ABC.Witt
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I : Sector} {a d : ℝ} {f : ℝ → ℝ} [Bose]
variable {Ω : World L.series}
omit [Bose] in
def Low (a d : ℝ) (f : ℝ → ℝ)  := ∀ r, 0 < r → r * (f r - a) ≤ d
local notation "T" => (Probe.tap (up a) : L.Screen I Shape.id)
local notation "P" => L.raster I Shape.id a f
lemma has_low_congr (hf : Radial a f) {c} (hc : Score L c d) (he : Low a d f)
    {x y} (hx : Ω.Has P x) (hy : Ω.Has T y) (hd : ∀ᶠ i in U B, ∀ w, L.red i c ∣ y i w - x i w) :
    Ω.Has P y := by
  rw [← sub_add_cancel y x]
  apply World.Has.add _ hx
  apply (World.has_pull.mp
    <| ((hy.sub <| hx.mono <| tap_le_raster hf).post_tap _).mono <| raster_pull hf le_rfl hc ▸
      raster_le_tap (radial_bend hf le_rfl hc.nonneg)
      fun _ hr => max_le le_rfl <| sub_le_comm.mpr <| (le_div_iff₀' hr).mpr <| he _ hr).2.congr
  exact hd.mono fun _ hi => funext fun w => Function.invFun_eq <| (hi w).imp fun _ h => h.symm

/-! ### Truncation lifts -/

variable {m n : ℕ}
local instance : Fact <| Nat.Prime p := .mk p.prop

omit [Bose] in
lemma μ_witt_succ :
    L.μShape I (W.shape p <| n + 1) 1 =
      L.μShape I (W.shape p n) 1 + L.μShape I .id (1 / (p ^ n : ℕ)) := by
  change Measure.sum _ =
    Measure.sum _ + _
  simp [Measure.sum_fintype, Fin.sum_univ_castSucc]

lemma raster_pull_final (hf : Radial a f) :
    (L.raster I (W.shape p <| n + 1) a f).pull (up a) (fun _ => W.final) =
      L.raster I .id a fun r => f <| ((p : ℝ) ^ n)⁻¹ * r := by
  have hp  := p.prop.pos
  simpa   using
    raster_pull_unary   (by positivity) one_pos hf _
      <| W.reflects_final p n

lemma raster_push_trunc_succ (hf : Radial a f) :
    (L.raster I (W.shape p <| n + 1) a f).push (fun _ => (W.trunc n.le_succ).toAddMonoidHom) =
      L.raster I (W.shape ..) a f := by
  refine Probe.push_eq_of_exact _
    (fun _ => W.trunc_surjective _) (fun _ => W.exact_final) (tap_le_raster hf) ?_ ?_
  simpa   using
    raster_pull_unary_le   one_pos one_pos hf <| W.trunc_op ..
  have hp  := p.prop.pos
  have ht : 0 < ((p : ℝ) ^ n)⁻¹
  positivity
  rw [raster_pull_final hf, raster_cap hf, raster_cap hf, raster_cap <| hf.dilate ht, μ_witt_succ,
    integral_add_measure (integrable_base _ hf) <| integrable_base _ hf,
    Nat.cast_pow, one_div, map_add, μShape_id, μShape_id, ← one_mul ((p : ℝ) ^ n)⁻¹,
    L.bose.μ_mul I 1 ht, one_mul, integral_map <| by fun_prop]
  exact (hf.measurable.sub measurable_const).aestronglyMeasurable

lemma has_base_lift n (hf : Radial a f) {x} (hx : Ω.Has (L.raster I .id a f) x) :
    ∃ y, Ω.Has (L.raster I (W.shape p <| n + 1) a f) y ∧ (fun j ω => W.base <| y j ω) = x := by
  induction n with
  | zero =>
    exact ⟨_, (World.has_pull.mp (by
      simp_all [raster_pull_final, pow_zero, inv_one, one_mul] : Ω.Has ((L.raster ..).pull (up a)
        fun _ => W.final) x)).2, rfl⟩
  | succ n ih =>
    obtain ⟨z, hz, rfl⟩ := ih
    rw [← raster_push_trunc_succ hf, World.has_push fun _ => W.trunc_surjective _] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    tauto

theorem has_raster_frob (hf : Radial a f) (he : Low a (-Real.log (L.av p.val)) f)
    q (hq : ∃ n , q = p.val ^ n)
    {x} (hx : Ω.Has (L.raster I .id a fun r => f <| q * r) x) :
    Ω.Has P fun i w => x i w ^ q := by
  obtain ⟨n, rfl⟩ := hq
  have ht : 0 < ((p ^ n : ℕ) : ℝ)
  exact_mod_cast pow_pos p.prop.pos n
  obtain ⟨y, hy, rfl⟩ := has_base_lift n (hf.dilate ht) hx
  have h := raster_pull_unary_le (L := L) (I := I) one_pos
    (pow_pos p.prop.pos n) hf <| W.ghost_op ..
  simp only [Nat.cast_one, div_one] at h
  apply has_low_congr hf ⟨natCast_mem .., by rw [neg_neg, Real.exp_log L.av_p_pos]⟩ he
    (World.has_pull.mp <| hy.mono h).2 <| (hx.mono <| tap_le_raster <| hf.dilate ht).post_tap fun _
      x => x ^ (p ^ n : ℕ)
  simp [red_natCast, Eventually.of_forall, W.ghost_dvd]
end OAI.NumberTheory.Beal.LocalModel.H

namespace OAI.NumberTheory.Beal.LocalModel.Saturation
open Cone Profile ProbeCalculus G H Filter Set MeasureTheory
open scoped Topology
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {F : Type} [Finite F] {q : ℕ}
structure Labels (L : LocalModel B p) q (l : F → B)  where
  mem : ∀ x, l x ∈ L.O
  fixed : ∀ x, L.av (l x ^ q - l x) < 1
  sep : ∀ x y, x ≠ y → L.av (l x - l y) = 1

variable {l : F → B}
def code (L : LocalModel B p) (l : F → B) i x := L.red i <| l x
local notation "X" => code L l
lemma Labels.sep_code (hl : Labels L q l) :
    ∀ᶠ i in U B, Pairwise fun x y => L.av (L.lift i (X i x) - L.lift i (X i y)) = 1 := by
  filter_upwards [eventually_all.mpr fun x => L.eventually_mem_S <| hl.mem x] with i hi x y hxy
  let v := l x - l y
  have hu : L.av (L.lift i (X i x) - L.lift i (X i y) - v) < 1
  apply lt_of_le_of_lt _ <| L.threshold_lt i
  apply (L.red_eq_iff ((L.S i).sub_mem (L.lift_mem _) <| L.lift_mem _)
    <| (L.S i).sub_mem (hi x) <| hi y).mp
  rw [L.red_sub (L.lift_mem _) <| L.lift_mem _, L.red_sub (hi x) <| hi y, red_lift, red_lift]
  rfl
  have hv : L.av v = 1 := hl.sep x y hxy
  simpa only [sub_add_cancel, max_eq_right hu.le, hv]
    using L.ultra.add_eq_max_of_ne L.av.map_neg (hu.trans_eq hv.symm).ne

lemma Labels.inj (hl : Labels L q l) : ∀ᶠ i in U B, Function.Injective <| X i := by
  filter_upwards [hl.sep_code] with i hi x y h
  by_contra hn
  simpa [h] using hi hn

/-- Positive score sufficient for label errors as well as Witt ghost errors. -/
structure Margin (L : LocalModel B p) q (l : F → B) (k : ℝ)  where
  pos : 0 < k
  low : k ≤ -Real.log (L.av p.val)
  dvd : ∃ c, Score L c k ∧
    ∀ᶠ i in U B, ∀ x n, L.red i c ∣ code L l i x - code L l i x ^ q ^ n

lemma Labels.margin (hl : Labels L q l) : ∃ k, Margin L q l k := by
  have ha  :=
    eventually_all.mpr fun x => (by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous fun k => Real.exp <| -k by fun_prop).tendsto 0 : Tendsto (fun k  =>
      Real.exp <| -k) (𝓝[>] 0) _).eventually <| lt_mem_nhds <| hl.fixed x
  obtain ⟨k, hk, hlow, ha⟩ :=
    ((show ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < k from self_mem_nhdsWithin).and
      <| (eventually_le_nhds <| neg_pos.mpr <| Real.log_neg L.av_p_pos L.av_p_lt).filter_mono
        nhdsWithin_le_nhds |>.and ha).exists
  obtain ⟨c, hc⟩ := exists_score L hk
  use k, hk, hlow, c, hc, eventually_all.mpr fun x => ?_
  let y := (l x ^ q - l x) / c
  have hy : y ∈ L.O
  apply L.mem_O_of_lt
  rw [map_div₀, hc.av]
  exact (div_lt_one <| Real.exp_pos _).mpr <| ha x
  have hc0 : c ≠ 0
  intro h
  apply (Real.exp_pos _).ne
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
    rw [code, ← L.red_pow hx, ← L.red_sub ((L.S i).pow_mem hx _) hx,
      ← L.red_mul hc hy, mul_div_cancel₀ _ hc0]

variable [Bose] {I : Sector} {k A D a b t : ℝ} {s : Set ℝ}
def Cover (q : ℕ) (s : Set ℝ) (A : ℝ)  := ∀ r, A ≤ r → ∃ n , r / q ^ n ∈ s
local notation "P" => L.raster I Shape.id
omit [Bose] in
lemma radial (hs : IsBand s) : Radial a <| rise a b s := (hs.window_rise ..).toRadial

omit [Finite F] in
lemma propagate (hq : ∃ m , q = p.val ^ m) (hk : Margin L q l k)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A) (hab : a ≤ b) (hd : D * (b - a) ≤ k)
    {W : World L.series} {x : W.Val _}
    (hx : W.Has (P a <| rise a b s) fun i w => X i <| x i w) :
    W.Has (P a <| rise a b <| Icc A D) fun i w => X i <| x i w := by
  apply World.has_of_approx hx.typed
  intro ε hε
  let p₀ j := W.Has (P a j) fun i w => X i <| x i w
  have hD := isBand_Icc hA D
  suffices ∃ j, Radial .. ∧ p₀ j ∧
      cost .. ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    exact ⟨_, hj', by rwa [raster_defect (radial hD) hj, Asymptotic.const_le]⟩
  obtain ⟨m, hm⟩ := hq
  let s' n := Icc A D ∩ (fun r => r / q ^ n) ⁻¹' s
  obtain ⟨c, hc, hdiv⟩ := hk.dvd
  apply approx_of_countable _ (radial hD) p₀ _ (fun n => rise a b <| s' n) _ _ hε
  intro _ _ hf hg pf pg
  unfold p₀; rw [← raster_sup hf hg, World.has_sup]
  grind
  intro n
  have hf : Radial a <| rise a b <| s' n := radial <| hD.subset inter_subset_left <|
    hD.measurable.inter <| hs.measurable.preimage <| by fun_prop
  have he : Low a k <| rise a b <| s' n
  intro r hr
  by_cases hr : r ∈ s' n
  rw [rise_of_mem _ _ hr, max_eq_right hab]
  exact (mul_le_mul_of_nonneg_right hr.1.2 <| sub_nonneg.mpr hab).trans hd
  simpa  [rise_of_notMem _ _ hr] using hk.pos.le
  use hf, has_low_congr hf hc he
    (has_raster_frob hf (fun r hr => (he r hr).trans hk.low) (q ^ n)
     ⟨m * n, by simp_all [pow_mul]⟩ <| hx.mono ?_)
    (hx.mono <| tap_le_raster <| radial hs)
    <| hdiv.mono <| by simp_all
  simp
  have hqn : 0 < (q : ℝ) ^ n
  rw [hm]
  exact_mod_cast pow_pos (pow_pos p.prop.pos m) n
  apply raster_mono (hf.dilate hqn) <| radial hs
  intro r hr
  by_cases h : q ^ n * r ∈ s' n
  have hm  := by simpa  [mul_div_cancel_left₀ _ hqn.ne'] using h.2
  simp_all [rise_of_mem]
  simpa  [rise_of_notMem _ _ h] using (radial hs).le hr
  intro r _ t hat ht
  have hr : r ∈ Icc A D
  grind [rise_of_notMem]
  obtain ⟨n, hn⟩ := h r hr.1
  rw [rise_of_mem _ _ hr] at ht
  use n, ht.le.trans_eq (rise_of_mem _ _ <| by grind).symm

omit [Bose] in
lemma line_cost μ [Spectrum μ] (hab : a < b) (hA : 0 < A) (hD : 0 < D) :
    cost μ (line a b <| (b - a) * A) (rise a b <| Icc A D) ≤ μ.real (Ici D) * (b - a) := by
  have hs := mul_pos (sub_pos.mpr hab) hA
  rw [← max_eq_right hab.le, ← integral_rise measurableSet_Ici, max_eq_right hab.le]
  apply integral_le μ (cost_int μ (radial_line hs) <| radial <| isBand_Icc hA _) <| integrable_base
    μ <| radial_rise _ _ measurableSet_Ici
      <| ((gt_mem_nhds hD).filter_mono nhdsWithin_le_nhds).mono <| by simp
  intro r hr
  have h₁ := div_nonneg hs.le hr.le
  have h₂ (h : r ≤ A) : b - a ≤ (b - a) * A / r
  apply (le_div_iff₀ hr).mpr
  simp_all
  simp only [line, bend, rise, mem_Icc, mem_Ici]
  grind

variable [Nonempty F]
local notation "R" => Read L.series (fun _ => Env.atom I F)
local notation "T(" a ")" => (Read.tap (up a) (fun _ => id) : R)
local notation "S" => (Probe.read (P 0 (rise 0 t s)) X : R)
local notation "μ" => L.μShape I Shape.id 1
local notation "tail" => (Measure.real μ (Ici D))
local notation "fee" => (((Nat.card F : ℝ) - 1) * A)
local notation "C" => Asymptotic.const (U B)
lemma step (hl : Labels L q l) (hq : ∃ m , q = p.val ^ m) (hk : Margin L q l k)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A) (hD : 0 < D)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) (hd : D * (b - a) ≤ k) :
    T(b).UB (T(a) ⊔ S) <| C <| (fee + tail) * (b - a) := by
  have hr := mul_pos (sub_pos.mpr hab) hA
  have hw : ∀ᶠ i in U B, (Env.atom I F).Typed I <| X i
  simp
  rw [add_mul, map_add]
  refine (by
    rw [mul_right_comm .., mul_assoc, raster_line hr]
    apply L.bose.ub_tap_read_ask _ hl.sep_code hr.le
    simp : T(b).UB ((P a _).read X) _).trans <| ((Probe.read_ub hw ..).mono le_rfl (by
    have hf : Radial 0 <| rise 0 t s := radial hs
    intro W x
    rw [World.sees_sup, World.sees_tap, World.sees_read hw, World.sees_read hw]
    rintro ⟨⟨hy, ht⟩, _, hx⟩
    use hy, propagate hq hk hs hA h hab.le hd
      <| (World.has_sup.mpr ⟨hx, World.has_tap.mpr ⟨hx.typed, ht.map X⟩⟩).mono <| by
      rw [raster_raise hf ha]
      apply raster_mono (radial hs) <| hf.raise ha
      unfold rise
      grind : (P a _).read X ≤ T(a) ⊔ S)).weaken ?_
  rw [raster_defect (radial_line hr) <| radial <| isBand_Icc hA _, Asymptotic.const_le]
  apply line_cost <;> assumption

omit [Bose] in
lemma tap_nonpos (ha : a ≤ 0) r : T(a) ≤ r := fun W x hx => World.sees_tap.mpr ⟨hx.assigns,
  hx.assigns.zero.cool <| by simpa⟩

lemma finite_bound (hl : Labels L q l) (hq : ∃ m , q = p.val ^ m) (hk : Margin L q l k)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A) (hD : 0 < D) (ht : 0 < t) :
    T(t).UB S <| C <| (fee + tail) * t := by
  obtain ⟨n, hn⟩ := exists_lt_nsmul hk.pos _
  simp at hn
  have hn0  := pos_of_mul_pos_left ((mul_pos hD ht).trans hn) hk.pos.le
  let z := t / n
  have hz : 0 < z := div_pos ht hn0
  have e : n * z = t := mul_div_cancel₀ _ hn0.ne'
  suffices ∀ m : ℕ, m * z ≤ t → T(m * z).UB S (C <| (fee + tail) * (m * z)) by
    simpa only [e] using this n e.le
  intro m
  induction m with
  | zero =>
    simp
    intro 
    apply Read.ub_zero
    simp
  | succ m ih =>
    intro hb
    have hab : m * z < (m + 1 : ) * z
    simp_all
    have hi := (ih <| hab.le.trans hb).sup_right S
    rw [sup_idem] at hi
    refine ((step hl hq hk hs hA h hD (by positivity) hab hb ?_).trans hi).weaken ?_
    simpa [add_mul] using by
      rw [← mul_div_assoc]
      exact (div_le_iff₀' hn0).mpr hn.le
    rw [← map_add, ← mul_add, sub_add_cancel]

theorem bound (hl : Labels L q l) (hq : ∃ m , q = p.val ^ m)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A) : T(t).UB S <| C <| fee * max 0 t := by
  rcases le_or_gt t 0 with ht | ht
  simpa [max_eq_left ht] using Read.ub_zero <| tap_nonpos ht _
  rw [max_eq_right ht.le]
  obtain ⟨k, hk⟩ := hl.margin
  apply Read.ub_of_approx
  intro ε hε
  obtain ⟨D, hD, hD'⟩ := ((eventually_gt_atTop 0).and
    <| (by
    have hm := tendsto_measure_iInter_atTop (by simp)
      (fun _ _ => Ici_subset_Ici.mpr)
      ⟨1, (Spectrum.tail («μ» := μ) _ one_pos).ne⟩
    rw [(by ext; simp [exists_gt] : ⋂ x , Ici x = ∅), measure_empty] at hm
    simpa   using!
      (ENNReal.tendsto_toReal <| by simp).comp hm : Tendsto (fun D => Measure.real μ <| Ici D)
        ..).eventually <| ge_mem_nhds <| div_pos hε ht).exists
  apply (finite_bound hl hq hk hs hA h hD ht).weaken
  rw [← map_add, Asymptotic.const_le, add_mul]
  exact add_le_add le_rfl <| (le_div_iff₀ ht).mp hD'
end OAI.NumberTheory.Beal.LocalModel.Saturation
