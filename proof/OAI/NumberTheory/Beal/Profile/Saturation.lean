module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.ABC.Witt.Shape
public import OAI.NumberTheory.Beal.ProbeCalculus.Push
public import OAI.NumberTheory.Beal.Profile.RasterComplete

import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies
import OAI.NumberTheory.Beal.Profile.ProductUnary

public noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H

open Cone Profile ProbeCalculus G Filter MeasureTheory OAI.NumberTheory.ABC.Witt

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I : Sector} {a d : ℝ} {f : ℝ → ℝ} [Bose]
variable {Ω : World L.series}

omit [Bose] in
@[expose] def Low (a d : ℝ) (f : ℝ → ℝ) : Prop := ∀ r, 0 < r → r * (f r - a) ≤ d

local notation "T" => (Probe.tap (up a) : L.Screen I Shape.id)
local notation "P" => L.raster I Shape.id a f

lemma has_low_congr (hf : Radial a f) {c} (hc : Score L c d) (he : Low a d f)
    {x y} (hx : Ω.Has P x) (hy : Ω.Has T y) (hd : ∀ᶠ i in U B, ∀ w, L.red i c ∣ y i w - x i w) :
    Ω.Has P y := by
  have hl : (P).pull (up a) (sc L .id c) ≤ T := by
    rw [raster_pull hf le_rfl hc]
    exact raster_le_tap (radial_bend hf le_rfl hc.nonneg)
      (fun _ hr => max_le le_rfl (sub_le_comm.mpr ((le_div_iff₀' hr).mpr (he _ hr))))
  have hs := hy.sub (hx.mono (tap_le_raster hf))
  rw [← sub_add_cancel y x]
  refine World.Has.add ?_ hx
  refine (World.has_pull.mp
    ((hs.post_tap (fun i => Function.invFun (sc L .id c i))).mono hl)).2.congr ?_
  exact hd.mono fun _ hi => funext fun w => Function.invFun_eq ((hi w).imp fun _ h => h.symm)

/-! ### Truncation lifts -/

variable {m n : ℕ}

local instance : Fact (Nat.Prime p) := ⟨p.prop⟩

omit [Bose] in
lemma μ_witt_succ :
    L.μShape I (W.shape p (n + 1)) 1 =
      L.μShape I (W.shape p n) 1 + L.μShape I .id (1 / ((p ^ n : ℕ) : ℝ)) := by
  rw [μShape_id]
  change Measure.sum (fun j : Fin (n + 1) => L.μ I (1 / ((p ^ j.val : ℕ) : ℝ))) =
    Measure.sum (fun j : Fin n => L.μ I (1 / ((p ^ j.val : ℕ) : ℝ))) + _
  simp [Measure.sum_fintype, Fin.sum_univ_castSucc]

lemma raster_pull_final (hf : Radial a f) :
    (L.raster I (W.shape p (n + 1)) a f).pull (up a) (fun _ => W.final) =
      L.raster I .id a (fun r => f (((p : ℝ) ^ n)⁻¹ * r)) := by
  have hp : 0 < p.val := p.prop.pos
  simpa only [Nat.cast_one, Nat.cast_pow, one_div] using
    (raster_pull_unary (L := L) (I := I) (by positivity) one_pos hf (W.final_op p n)
      (W.reflects_final p n))

lemma raster_push_trunc_succ (hf : Radial a f) :
    (L.raster I (W.shape p (n + 1)) a f).push (fun _ => (W.trunc n.le_succ).toAddMonoidHom) =
      L.raster I (W.shape p n) a f := by
  refine Probe.push_eq_of_exact (fun _ => W.final)
    (fun _ => W.trunc_surjective _) (fun _ => W.exact_final) (tap_le_raster hf) ?_ ?_
  · simpa only [Nat.cast_one, div_one, one_mul] using
      raster_pull_unary_le (L := L) (I := I) one_pos one_pos hf (W.trunc_op p n.le_succ)
  have hp : 0 < p.val := p.prop.pos
  have ht : 0 < ((p : ℝ) ^ n)⁻¹ := by positivity
  rw [raster_pull_final hf, raster_cap hf, raster_cap hf, raster_cap (hf.dilate ht), μ_witt_succ,
    integral_add_measure (integrable_base _ hf) (integrable_base _ hf),
    Nat.cast_pow, one_div, map_add, μShape_id, μShape_id, ← one_mul (((p : ℝ) ^ n)⁻¹),
    L.bose.μ_mul I 1 ht, one_mul, integral_map (by fun_prop)]
  exact (hf.measurable.sub measurable_const).aestronglyMeasurable

lemma has_base_lift (n : ℕ) (hf : Radial a f) {x} (hx : Ω.Has (L.raster I .id a f) x) :
    ∃ y, Ω.Has (L.raster I (W.shape p (n + 1)) a f) y ∧ (fun j ω => W.base (y j ω)) = x := by
  induction n with
  | zero =>
    have hh : Ω.Has ((L.raster I (W.shape p 1) a f).pull (up a) (fun _ => W.final)) x := by
      simpa only [raster_pull_final hf, pow_zero, inv_one, one_mul] using hx
    exact ⟨_, (World.has_pull.mp hh).2, rfl⟩
  | succ n ih =>
    obtain ⟨z, hz, hz'⟩ := ih
    have push := hz.mono (raster_push_trunc_succ hf).le
    obtain ⟨y, hy, hy'⟩ := (World.has_push (fun _ => W.trunc_surjective _)).mp push
    refine ⟨y, hy, Eq.trans ?_ hz'⟩
    exact congrArg (fun z j ω => W.base (z j ω)) hy'

theorem has_raster_frob (hf : Radial a f) (he : Low a (-Real.log (L.av p.val)) f)
    (q : ℕ) (hq : ∃ n : ℕ, q = p.val ^ n)
    {x} (hx : Ω.Has (L.raster I .id a (fun r => f (q * r))) x) :
    Ω.Has P (fun i w => x i w ^ q) := by
  obtain ⟨n, rfl⟩ := hq
  have ht : 0 < ((p ^ n : ℕ) : ℝ) := by exact_mod_cast pow_pos p.prop.pos n
  obtain ⟨y, hy, rfl⟩ := has_base_lift n (hf.dilate ht) hx
  have hp : Score L p.val (-Real.log (L.av p.val)) :=
    ⟨natCast_mem _ _, by rw [neg_neg, Real.exp_log L.av_p_pos]⟩
  have h := raster_pull_unary_le (L := L) (I := I) one_pos
    (pow_pos p.prop.pos n) hf (W.ghost_op p n)
  simp only [Nat.cast_one, div_one] at h
  refine has_low_congr hf hp he (World.has_pull.mp (hy.mono h)).2
    ((hx.mono (tap_le_raster (hf.dilate ht))).post_tap (fun _ x => x ^ (p ^ n : ℕ))) ?_
  simp only [red_natCast]
  exact Eventually.of_forall fun _ _ => W.ghost_dvd _

end OAI.NumberTheory.Beal.LocalModel.H

namespace OAI.NumberTheory.Beal.LocalModel.Saturation

open Cone Profile ProbeCalculus G H Filter Set MeasureTheory
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {F : Type} [Finite F] {q : ℕ}

structure Labels (L : LocalModel B p) (q : ℕ) (l : F → B) : Prop where
  mem : ∀ x, l x ∈ L.O
  fixed : ∀ x, L.av (l x ^ q - l x) < 1
  sep : ∀ x y, x ≠ y → L.av (l x - l y) = 1

variable {l : F → B}

@[expose] def code (L : LocalModel B p) (l : F → B) (i : ι B) (x : F) := L.red i (l x)
local notation "X" => code L l

lemma Labels.sep_code (hl : Labels L q l) :
    ∀ᶠ i in U B, Pairwise (fun x y => L.av (L.lift i (X i x) - L.lift i (X i y)) = 1) := by
  filter_upwards [eventually_all.mpr fun x => L.eventually_mem_S (hl.mem x)] with i hi x y hxy
  let u := L.lift i (X i x) - L.lift i (X i y)
  let v := l x - l y
  have hu : L.av (u - v) < 1 := by
    apply lt_of_le_of_lt _ (L.threshold_lt i)
    apply (L.red_eq_iff ((L.S i).sub_mem (L.lift_mem _) (L.lift_mem _))
      ((L.S i).sub_mem (hi x) (hi y))).mp
    rw [L.red_sub (L.lift_mem _) (L.lift_mem _), L.red_sub (hi x) (hi y), red_lift, red_lift]
    rfl
  have hv : L.av v = 1 := hl.sep x y hxy
  have h := hu.trans_eq hv.symm
  simpa only [sub_add_cancel, max_eq_right hu.le, hv]
    using L.ultra.add_eq_max_of_ne L.av.map_neg h.ne

lemma Labels.inj (hl : Labels L q l) : ∀ᶠ i in U B, Function.Injective (X i) := by
  filter_upwards [hl.sep_code] with i hi x y h
  by_contra hn
  simpa [h] using hi hn

/-- Positive score sufficient for label errors as well as Witt ghost errors. -/
structure Margin (L : LocalModel B p) (q : ℕ) (l : F → B) (k : ℝ) : Prop where
  pos : 0 < k
  low : k ≤ -Real.log (L.av p.val)
  dvd : ∃ c, Score L c k ∧
    (∀ᶠ i in U B, ∀ x (n : ℕ), L.red i c ∣ code L l i x - code L l i x ^ (q ^ n))

lemma Labels.margin (hl : Labels L q l) : ∃ k, Margin L q l k := by
  have ht : Tendsto (fun k : ℝ => Real.exp (-k)) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun k => Real.exp (-k)) by fun_prop).tendsto 0
  have hp : 0 < -Real.log (L.av p.val) := neg_pos.mpr (Real.log_neg L.av_p_pos L.av_p_lt)
  have ha : ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ x, L.av (l x ^ q - l x) < Real.exp (-k) :=
    eventually_all.mpr fun x => ht.eventually (lt_mem_nhds (hl.fixed x))
  obtain ⟨k, hk, hlow, ha⟩ :=
    ((show ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < k from self_mem_nhdsWithin).and
      ((eventually_le_nhds hp).filter_mono nhdsWithin_le_nhds |>.and ha)).exists
  obtain ⟨c, hc⟩ := exists_score L hk
  refine ⟨k, hk, hlow, c, hc, eventually_all.mpr fun x => ?_⟩
  let y := (l x ^ q - l x) / c
  have hy : y ∈ L.O := by
    apply L.mem_O_of_lt
    rw [show y = _ from rfl, map_div₀, hc.av]
    exact (div_lt_one (Real.exp_pos _)).mpr (ha x)
  have hc0 : c ≠ 0 := fun h => (Real.exp_pos (-k)).ne (by rw [← hc.av, h, map_zero])
  filter_upwards [L.eventually_mem_S hy, L.eventually_mem_S hc.mem, L.eventually_mem_S (hl.mem x)]
    with i hy hc hx n
  have h : L.red i c ∣ X i x - X i x ^ q := by
    rw [← dvd_neg, neg_sub]
    refine ⟨L.red i y, ?_⟩
    rw [code, ← L.red_pow hx, ← L.red_sub ((L.S i).pow_mem hx _) hx,
      ← L.red_mul hc hy, show y = _ from rfl, mul_div_cancel₀ _ hc0]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ← sub_add_sub_cancel _ (X i x ^ q)]
    exact dvd_add h (dvd_trans ih (sub_dvd_pow_sub_pow ..))

variable [Bose] {I : Sector} {k A D a b t : ℝ} {s : Set ℝ}

@[expose] def Cover (q : ℕ) (s : Set ℝ) (A : ℝ) : Prop := ∀ r, A ≤ r → ∃ n : ℕ, r / (q : ℝ) ^ n ∈ s

local notation "P" => L.raster I Shape.id

omit [Bose] in
lemma radial (hs : IsBand s) : Radial a (rise a b s) := (hs.window_rise a b).toRadial

omit [Finite F] in
lemma propagate (hq : ∃ m : ℕ, q = p.val ^ m) (hk : Margin L q l k)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A) (hab : a ≤ b) (hd : D * (b - a) ≤ k)
    {W : World L.series} {x : W.Val (fun _ => F)}
    (hx : W.Has (P a (rise a b s)) (fun i w => X i (x i w))) :
    W.Has (P a (rise a b (Icc A D))) (fun i w => X i (x i w)) := by
  refine World.has_of_approx hx.typed fun ε hε => ?_
  let p₀ j := W.Has (P a j) (fun i w => X i (x i w))
  have hD := isBand_Icc hA D
  suffices ∃ j, Radial a j ∧ p₀ j ∧
      cost (L.μShape I .id 1) (rise a b (Icc A D)) j ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    exact ⟨_, hj', by rwa [raster_defect (radial hD) hj, Asymptotic.const_le]⟩
  obtain ⟨m, hm⟩ := hq
  let s' (n : ℕ) := Icc A D ∩ ((fun r => r / (q : ℝ) ^ n) ⁻¹' s)
  obtain ⟨c, hc, hdiv⟩ := hk.dvd
  refine approx_of_countable _ (radial hD) p₀ ?_ (fun n => rise a b (s' n)) ?_ ?_ hε
  · intro _ _ hf hg pf pg
    exact (World.has_sup.mpr ⟨pf, pg⟩).mono (raster_sup hf hg).ge
  · intro n
    have hs' : IsBand (s' n) :=
      hD.subset inter_subset_left (hD.measurable.inter (hs.measurable.preimage (by fun_prop)))
    have hf : Radial a (rise a b (s' n)) := radial hs'
    have he : Low a k (rise a b (s' n)) := by
      intro r hr
      by_cases hr : r ∈ s' n
      · rw [rise_of_mem _ _ hr, max_eq_right hab]
        exact (mul_le_mul_of_nonneg_right hr.1.2 (sub_nonneg.mpr hab)).trans hd
      · simpa only [rise_of_notMem _ _ hr, sub_self, mul_zero] using hk.pos.le
    refine ⟨hf, has_low_congr hf hc he
      (has_raster_frob hf (fun r hr => (he r hr).trans hk.low) (q ^ n)
       ⟨m * n, by rw [pow_mul, hm]⟩ (hx.mono ?_))
      (hx.mono (tap_le_raster (radial hs)))
      (hdiv.mono fun _ hi w => hi _ _)⟩
    rw [Nat.cast_pow]
    have hqn : 0 < (q : ℝ) ^ n := by
      rw [hm]
      exact_mod_cast pow_pos (pow_pos p.prop.pos m) n
    refine raster_mono (hf.dilate hqn) (radial hs) fun r hr => ?_
    by_cases h : (q : ℝ) ^ n * r ∈ s' n
    · have hm : r ∈ s := by simpa only [mem_preimage, mul_div_cancel_left₀ _ hqn.ne'] using h.2
      rw [rise_of_mem _ _ h, rise_of_mem _ _ hm]
    · simpa only [rise_of_notMem _ _ h] using (radial hs).le hr
  · intro r _ t hat ht
    have hr : r ∈ Icc A D := by
      by_contra hn
      rw [rise_of_notMem _ _ hn] at ht
      exact hat.not_gt ht
    obtain ⟨n, hn⟩ := h r hr.1
    rw [rise_of_mem _ _ hr] at ht
    exact ⟨n, ht.le.trans_eq (rise_of_mem _ _ (show r ∈ s' n from ⟨hr, hn⟩)).symm⟩

omit [Bose] in
lemma line_cost (μ : Measure ℝ) [Spectrum μ] (hab : a < b) (hA : 0 < A) (hD : 0 < D) :
    cost μ (line a b ((b - a) * A)) (rise a b (Icc A D)) ≤ μ.real (Ici D) * (b - a) := by
  have hs := mul_pos (sub_pos.mpr hab) hA
  have hf : Radial a (rise a b (Icc A D)) := radial (isBand_Icc hA _)
  have hg : Radial a (rise a b (Ici D)) :=
    radial_rise _ _ measurableSet_Ici
      (((gt_mem_nhds hD).filter_mono nhdsWithin_le_nhds).mono fun _ h => not_le.mpr h)
  rw [← max_eq_right hab.le, ← integral_rise measurableSet_Ici, max_eq_right hab.le]
  refine integral_le μ (cost_int μ (radial_line hs) hf) (integrable_base μ hg) fun r hr => ?_
  have h₁ := div_nonneg hs.le hr.le
  have h₂ (h : r ≤ A) : b - a ≤ (b - a) * A / r :=
    (le_div_iff₀ hr).mpr (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab.le))
  -- Before A the line is at its floor. On [A, D] the target pays b.
  -- Beyond D we use the uniform bound b - a for the excess.
  have bound : line a b ((b - a) * A) r ≤ b := max_le hab.le (sub_le_self _ h₁)
  rcases le_total D r with tail | left
  · rw [rise_of_mem _ _ (show r ∈ Ici D from tail), max_eq_right hab.le]
    exact max_le (sub_le_sub bound (hf.le hr)) (sub_nonneg.mpr hab.le)
  refine max_le ?_ (sub_nonneg.mpr (hg.le hr))
  apply (sub_nonpos.mpr ?_).trans (sub_nonneg.mpr (hg.le hr))
  rcases le_total r A with low | mid
  · exact (max_le le_rfl (sub_le_comm.mpr (h₂ low))).trans (hf.le hr)
  · rw [rise_of_mem _ _ (show r ∈ Icc A D from ⟨mid, left⟩), max_eq_right hab.le]
    exact bound

variable [Nonempty F]
local notation "R" => Read L.series (fun _ => Env.atom I F)
local notation "T(" a ")" => (Read.tap (up a) (fun _ => id) : R)
local notation "S" => (Probe.read (P 0 (rise 0 t s)) X : R)
local notation "μ" => L.μShape I Shape.id 1

local notation "tail" => (Measure.real μ (Ici D))
local notation "fee" => (((Nat.card F : ℝ) - 1) * A)
local notation "C" => Asymptotic.const (U B)

lemma step (hl : Labels L q l) (hq : ∃ m : ℕ, q = p.val ^ m) (hk : Margin L q l k)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A) (hD : 0 < D)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) (hd : D * (b - a) ≤ k) :
    T(b).UB (T(a) ⊔ S) (C ((fee + tail) * (b - a))) := by
  have hr := mul_pos (sub_pos.mpr hab) hA
  have hv : T(b).UB ((P a (line a b ((b - a) * A))).read X) (C (fee * (b - a))) := by
    rw [mul_right_comm _ A, mul_assoc, raster_line hr]
    exact L.bose.ub_tap_read_ask (Eventually.of_forall fun _ => Env.typed_atom) hl.sep_code hr.le
  have hw : ∀ᶠ i in U B, (Env.atom I F).Typed I (X i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have prop : (P a (rise a b (Icc A D))).read X ≤ T(a) ⊔ S := by
    have hf : Radial 0 (rise 0 t s) := radial hs
    rw [Read.le_iff]
    intro W x hx
    obtain ⟨ht, hx⟩ := World.sees_sup.mp hx
    obtain ⟨hy, ht⟩ := World.sees_tap.mp ht
    have hx := ((World.sees_read hw).mp hx).2
    have hle : P a (rise a b s) ≤ P 0 (rise 0 t s) ⊔ Probe.tap (up a) := by
      rw [raster_raise hf ha]
      refine raster_mono (radial hs) (hf.raise ha) fun r hr => ?_
      by_cases h : r ∈ s
      · rw [rise_of_mem _ _ h, rise_of_mem _ _ h]
        exact max_le_max_left _ (hb.trans (le_max_right ..))
      · exact (rise_of_notMem _ _ h).le.trans (le_max_left ..)
    exact (World.sees_read hw).mpr ⟨hy, propagate hq hk hs hA h hab.le hd
      ((World.has_sup.mpr ⟨hx, World.has_tap.mpr ⟨hx.typed, ht.map X⟩⟩).mono hle)⟩
  rw [add_mul, map_add]
  refine hv.trans (((Probe.read_ub hw _ _).mono le_rfl prop).weaken ?_)
  rw [raster_defect (radial_line hr) (radial (isBand_Icc hA _)), Asymptotic.const_le]
  exact line_cost _ hab hA hD

omit [Bose] in
lemma tap_nonpos (ha : a ≤ 0) (r : R) : T(a) ≤ r := by
  rw [Read.le_iff]
  exact fun W x hx => World.sees_tap.mpr ⟨hx.assigns, hx.assigns.zero.cool (by simpa)⟩

lemma finite_bound (hl : Labels L q l) (hq : ∃ m : ℕ, q = p.val ^ m) (hk : Margin L q l k)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A) (hD : 0 < D) (ht : 0 < t) :
    T(t).UB S (C ((fee + tail) * t)) := by
  obtain ⟨n, hn⟩ := exists_lt_nsmul hk.pos (D * t)
  rw [nsmul_eq_mul] at hn
  have hn0 : (0 : ℝ) < n := pos_of_mul_pos_left ((mul_pos hD ht).trans hn) hk.pos.le
  let z := t / n
  have hz : 0 < z := div_pos ht hn0
  have hz' : D * z ≤ k := by
    rw [show z = _ from rfl, ← mul_div_assoc]
    exact (div_le_iff₀' hn0).mpr hn.le
  have e : n * z = t := mul_div_cancel₀ _ hn0.ne'
  suffices ∀ m : ℕ, m * z ≤ t → T(m * z).UB S (C ((fee + tail) * (m * z))) by
    simpa only [e] using this n e.le
  intro m
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mul_zero, map_zero]
    exact fun _ => Read.ub_zero (tap_nonpos le_rfl _)
  | succ m ih =>
    intro hb
    have hab : m * z < (m + 1 : ℕ) * z := by push_cast; gcongr; simp
    have hi := (ih (hab.le.trans hb)).sup_right S
    rw [sup_idem] at hi
    refine ((step hl hq hk hs hA h hD (by positivity) hab hb ?_).trans hi).weaken ?_
    · simpa [add_mul] using hz'
    · rw [← map_add, ← mul_add, sub_add_cancel]

theorem bound (hl : Labels L q l) (hq : ∃ m : ℕ, q = p.val ^ m)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A) : T(t).UB S (C (fee * max 0 t)) := by
  rcases le_or_gt t 0 with ht | ht
  · simpa [max_eq_left ht, mul_zero, map_zero] using Read.ub_zero (tap_nonpos ht _)
  rw [max_eq_right ht.le]
  obtain ⟨k, hk⟩ := hl.margin
  refine Read.ub_of_approx fun ε hε => ?_
  have htend : Tendsto (fun D => Measure.real μ (Ici D)) atTop (𝓝 0) := by
    have hm := tendsto_measure_iInter_atTop (fun _ => measurableSet_Ici.nullMeasurableSet)
      (fun _ _ h => Ici_subset_Ici.mpr h)
      ⟨1, (Spectrum.tail («μ» := μ) _ one_pos).ne⟩
    have e : (⋂ x : ℝ, Ici x) = ∅ := by ext; simp [exists_gt]
    rw [e, measure_empty] at hm
    simpa only [ENNReal.toReal_zero] using!
      (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hm
  obtain ⟨D, hD, hD'⟩ := ((eventually_gt_atTop 0).and
    (htend.eventually (ge_mem_nhds (div_pos hε ht)))).exists
  refine (finite_bound hl hq hk hs hA h hD ht).weaken ?_
  rw [← map_add, Asymptotic.const_le, add_mul]
  exact add_le_add le_rfl ((le_div_iff₀ ht).mp hD')

end OAI.NumberTheory.Beal.LocalModel.Saturation
