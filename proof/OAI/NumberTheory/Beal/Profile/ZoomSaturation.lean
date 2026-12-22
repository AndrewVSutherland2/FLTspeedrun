module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Profile.Definitions
public import OAI.NumberTheory.Beal.Profile.ProductBinary
public import OAI.NumberTheory.Beal.Profile.Saturation
public import OAI.NumberTheory.Beal.ScaledModel.Val

import OAI.NumberTheory.Beal.ProbeCalculus.ProbeShift
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal

/-- Profile rules are derived directly from Bose, uniformly in the scaled model. -/
class Profiles : Prop where
  bose : Bose

abbrev ScaledModel.WindowLaws {K : Type} [Field K] [NumberField K]
    {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K} {κ : ℝ} (_Z : ScaledModel v κ) := Profiles

namespace ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter
open Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}

/-- Profile in physical frequencies. -/
abbrev phys (i : Z.I) (f : ℝ → ℝ) (r : ℝ) : ℝ := f (Z.b i * r)

lemma radial (hf : Radial a f) (i : Z.I) : Radial a (phys Z i f) := hf.dilate (Z.b_pos i)

/-- The inner stage. -/
abbrev frame (i : Z.I) (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) : (Z.lab i).Screen I S :=
  (Z.lab i).raster I S a (phys Z i f)

lemma win : Z.win I S a f = Probe.pack Z.u (fun i => frame Z i I S a f) := Z.win_def ..

lemma view {D : Cut} :
    Z.view D S a f =
      Probe.pack Z.u (fun i => (Z.lab i).layer D S a (phys Z i f)) := by
  rw [ScaledModel.view, win, ← Probe.pack_focus _ _ _ D.le]

abbrev ν (i : Z.I) (I : Sector) (S : Shape) : Measure ℝ := (Z.lab i).μShape I S (Z.b i)

attribute [local instance] Profiles.bose
variable [Profiles]

lemma map (i : Z.I) : Measure.map (fun r => Z.b i * r) ((Z.lab i).μShape I S 1) = ν Z i I S := by
  rw [ν, μShape, Measure.map_sum (by fun_prop)]
  congr 1; ext1
  rw [←(Z.lab i).bose.μ_mul _ _ (Z.b_pos i), div_mul_eq_mul_div, one_mul]

lemma defect (i : Z.I) (hf : Radial a f) (hg : Radial a g) :
    (frame Z i I S a f).defect (frame Z i I S a g) =
      Asymptotic.const _ (cost (ν Z i I S) f g) := by
  unfold frame
  rw [raster_defect (radial Z hf i) (radial Z hg i), cost, cost, ← map,
    (mul_me (Z.b_pos i)).integral_map]

lemma tendsto_ν (I : Sector) (S : Shape) (hf : Integrable f logHaar) :
    Tendsto (fun i => ∫ r, f r ∂ν Z i I S) Z.u
      (𝓝 (Nat.card S.D * I.mass * ∫ r, f r ∂logHaar)) := by
  unfold ν μShape
  let := Fintype.ofFinite S.D
  simp_rw [Measure.sum_fintype, integral_finsetSum_measure
    (fun _ _ => hf.mono_measure ((Z.lab _).bose.μ_le_logHaar _ _))]
  rw [mul_assoc, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine tendsto_finsetSum _ fun d _ => ?_
  exact Bose.tends_μ _ _ (Z.tendsto_b.atTop_div_const (by exact_mod_cast S.pos d)) hf

variable {Z}

lemma win_const : Z.win I S a (fun _ => a) = Probe.tap (up a) := by
  simp [win, frame, raster_const, Probe.pack_tap]

lemma win_mono_ae (hf : Radial a f) (hg : Radial b g) (hab : a ≤ b) (h : ∀ᵐ r ∂logHaar, f r ≤ g r) :
    Z.win I S a f ≤ Z.win I S b g := by
  rw [win, win]
  refine Probe.pack_mono (.of_forall fun i => raster_mono_ae (radial Z hf i) (radial Z hg i) hab ?_)
  have hi : ∀ᵐ r ∂ν Z i I S, f r ≤ g r :=
    Measure.ae_sum_iff.mpr fun _ => ae_mono ((Z.lab i).bose.μ_le_logHaar _ _) h
  rw [← map] at hi
  exact ae_of_ae_map (by fun_prop) hi

lemma win_sup (hf : Radial a f) (hg : Radial a g) :
    Z.win I S a f ⊔ Z.win I S a g = Z.win I S a (fun r => max (f r) (g r)) := by
  rw [win, win, win, ← Probe.pack_sup]
  exact Probe.pack_congr (.of_forall fun i => raster_sup (radial Z hf i) (radial Z hg i))

lemma win_raise (hf : Radial a f) (hab : a ≤ b) :
    Z.win I S a f ⊔ Probe.tap (up b) = Z.win I S b (fun r => max b (f r)) := by
  rw [← win_const (Z := Z), win, win, win, ← Probe.pack_sup]
  refine Probe.pack_congr (.of_forall fun i => ?_)
  unfold frame
  rw [raster_const, raster_raise (radial Z hf i) hab]

lemma win_res (hf : Radial a f) (h : J ≤ I) : (Z.win I S a f).res J = Z.win J S a f := by
  rw [win, win, ← Probe.pack_res _ _ h]
  exact Probe.pack_congr (.of_forall fun i => raster_res (radial Z hf i) h)

lemma win_shift (hf : Radial a f) (t : ℝ) :
    (Z.win I S a f).shift (up t) = Z.win I S (a + t) (fun r => f r + t) := by
  rw [win, win, ← Probe.pack_shift]
  exact Probe.pack_congr (.of_forall fun i => raster_shift (radial Z hf i) _)

lemma tap_le_win (hf : Radial a f) : Probe.tap (up a) ≤ Z.win I S a f := by
  rw [← win_const (Z := Z)]
  exact win_mono_ae (Z := Z) (.const _) hf le_rfl (logHaar_ae_pos.mono fun _ hr => hf.le hr)

lemma view_shift {c : Cut} (hf : Radial a f) (t : ℝ) :
    (Z.view c S a f).shift (up t) = Z.view c S (a + t) (fun r => f r + t) := by
  rw [view, view, ← Probe.pack_shift]
  exact Probe.pack_congr (.of_forall fun i => layer_shift (radial Z hf i) _)

lemma win_cap_μ (hf : Radial a f) :
    (Z.win I S a f).cap (up a) =
      Asymptotic.mk Z.U (fun j => ∫ r, f r - a ∂ν Z j.1 I S) := by
  rw [← Probe.defect_tap_right (tap_le_win (Z := Z) hf),
    ← win_const (Z := Z), win, win, Probe.defect_pack]
  simp_rw [defect Z _ hf (Radial.const _), cost_base _ hf, ← Asymptotic.mk_const]
  rw [Asymptotic.pack_mk]

lemma win_len_sub (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => f r - g r) logHaar) :
    (Z.win I S a f).len - (Z.win I S a g).len =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r - g r ∂logHaar) := by
  have eq : (Z.win I S a f).cap (up a) - (Z.win I S a g).cap (up a) =
      (Z.win I S a f).len - (Z.win I S a g).len := sub_sub_sub_cancel_right ..
  rw [← eq, win_cap_μ (Z := Z) hf, win_cap_μ (Z := Z) hg,
    ← Asymptotic.mk_sub, Asymptotic.mk_eq_const]
  refine ((tendsto_ν Z I S hi).comp Z.tendsto_fst).congr fun j => ?_
  simp [Function.comp_apply, ← integral_sub (integrable_base _ hf) (integrable_base _ hg)]

lemma win_hinge {s : ℝ} (hs : 0 < s) :
    Z.win I S a (fun r => max a (b - s / r)) =
      Probe.pack Z.u (fun i => (Z.lab i).query I S (up a) (up b) (s / Z.b i)) := by
  simp_rw [Z.win_def, ← div_div]
  exact Probe.pack_congr (.of_forall fun i => raster_line (div_pos hs (Z.b_pos i)))

end ScaledModel.Zooming

end OAI.NumberTheory.Beal

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming

open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter
open Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}

section

lemma phys_dilate (i : Z.I) (d : ℝ) :
    phys Z i (fun r => f (d * r)) = fun r => phys Z i f (d * r) := by
  funext r
  exact congrArg f (mul_left_comm ..)

lemma pull (T : Shape) (g : ∀ j, T.X (Z.R j) →+ S.X (Z.R j)) :
    (Z.win I S a f).pull (up a) g =
      Probe.pack Z.u (fun i => (frame Z i I S a f).pull (up a) (fun j => g (i, j))) := by
  rw [win, Probe.pack_pull]

attribute [local instance] Profiles.bose
variable {Z} [Profiles] {T V : Shape} {m n : ℕ}

lemma win_pull_unary_le (hf : Radial a f) (g : Shape.Unary m n S T) (hm : 0 < m) (hn : 0 < n) :
    (Z.win I T a f).pull (up a) (fun _ => g.f) ≤
      Z.win I S a (fun r => f ((n : ℝ) / m * r)) := by
  rw [pull, win]
  refine Probe.pack_mono (.of_forall fun i => ?_)
  simpa only [frame, phys_dilate] using H.raster_pull_unary_le hm hn (radial Z hf i) g

lemma win_pull_unary (hf : Radial a f) (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) (hg : g.Reflects) :
    (Z.win I T a f).pull (up a) (fun _ => g.f) =
      Z.win I S a (fun r => f ((n : ℝ) / m * r)) := by
  rw [pull, win]
  refine Probe.pack_congr (.of_forall fun i => ?_)
  simpa only [frame, phys_dilate] using H.raster_pull_unary hm hn (radial Z hf i) g hg

/-- Plugging a constant coefficient (which may vary with the index) into a bilinear operation. -/
lemma win_pull_bilin_le (hf : Radial a f) (g : Shape.Bilin S T V) (c : ∀ j, S.X (Z.R j)) :
    (Z.win I V a f).pull (up a) (fun j => g.f (c j)) ≤ Z.win I T a f := by
  rw [pull, win]
  exact Probe.pack_mono (.of_forall fun i => H.raster_pull_bilin_le (radial Z hf i) g _)

variable (Z)

/-- Continuity of tilt: the test function `1/r`, restricted away from zero,
is log-integrable, so we can directly use convergence of measures to
bound the defect. -/
lemma pack_bend_le (hf : Radial a f) {k l : Z.I → ℝ}
    (hk : ∀ᶠ i in Z.u, 0 ≤ k i) (hl : ∀ᶠ i in Z.u, 0 ≤ l i)
    {d : ℝ} (ht : Tendsto k Z.u (𝓝 d)) (ht' : Tendsto l Z.u (𝓝 d)) :
    Probe.pack Z.u (fun i => frame Z i I S a (bend a (k i) f)) ≤
      Probe.pack Z.u (fun i => frame Z i I S a (bend a (l i) f)) := by
  obtain ⟨m, hm, hfm⟩ := hf.lower
  let g := (Ici m).indicator (fun r => r⁻¹)
  have hg : Integrable g logHaar :=
    (integrable_indicator_iff measurableSet_Ici).mpr (logHaar_integrableOn_Ici_inv hm)
  let e := fun i => |l i - k i| * ∫ r, g r ∂ν Z i I S
  have he : Tendsto e Z.u (𝓝 0) := by simpa using (ht'.sub ht).abs.mul (tendsto_ν Z I S hg)
  rw [← Probe.defect_le_zero, Probe.defect_pack]
  have eq : Asymptotic.pack Z.u (LocalModel.U Z.B) (fun i => Asymptotic.const _ (e i)) = 0 := by
    rw [Asymptotic.pack_const, Asymptotic.mk_eq_const.mpr he, map_zero, map_zero]
  rw [← eq]
  apply Asymptotic.pack_mono
  filter_upwards [hk, hl] with i hk hl
  have h₁ := radial_bend hf le_rfl hk
  have h₂ := radial_bend hf le_rfl hl
  unfold e
  rw [defect Z i h₁ h₂, Asymptotic.const_le, ← integral_const_mul]
  have hgi : Integrable g (ν Z i I S) := by
    let := Fintype.ofFinite S.D
    rw [ν, μShape, Measure.sum_fintype]
    exact integrable_finsetSum_measure.mpr fun _ _ =>
      hg.mono_measure ((Z.lab i).bose.μ_le_logHaar _ _)
  refine integral_le _ (cost_int _ h₁ h₂) (hgi.const_mul _) fun r hr => ?_
  unfold g bend
  by_cases h : r ∈ Ici m
  · rw [indicator_of_mem h, ←div_eq_mul_inv]
    have nn : 0 ≤ |l i - k i| / r := by positivity
    apply max_le ((max_sub_max_le_max ..).trans _) nn
    rw [sub_self, sub_sub_sub_cancel_left, ← sub_div]
    exact max_le nn (div_le_div_of_nonneg_right (le_abs_self _) hr.le)
  · rw [indicator_of_notMem h, mul_zero, hfm r hr (not_le.mp h),
      max_eq_left (sub_le_self _ (div_nonneg hk hr.le))]
    exact max_le (sub_nonpos.mpr (le_max_left ..)) le_rfl

variable {Z}

lemma win_pull_scale (hf : Radial a f) {c d} (hc : Z.Val c d) :
    (Z.win I S a f).pull (up a) (fun j => S.scale (c j)) =
      Z.win I S a (fun r => max a (f r - d / r)) := by
  have hd : ∀ᶠ _ in Z.u.toFilter, 0 ≤ d := Eventually.of_forall fun _ => hc.nonneg
  obtain ⟨x, hx, hc, ht⟩ := hc
  let k := fun i => -Real.log ((Z.lab i).av (x i))
  have hk : ∀ᶠ i in Z.u, Score (Z.lab i) (x i) (k i) := by
    filter_upwards [hx] with i hi
    exact ⟨hi.1, by rw [show -k i = _ from neg_neg _, Real.exp_log ((Z.lab i).av.pos hi.2)]⟩
  have hl : ∀ᶠ i in Z.u, 0 ≤ Z.b i * k i := hk.mono fun i hi => mul_nonneg (Z.b_pos i).le hi.nonneg
  rw [pull, win]
  refine Eq.trans ?_ (le_antisymm
    (pack_bend_le Z hf hl hd ht tendsto_const_nhds)
    (pack_bend_le Z hf hd hl tendsto_const_nhds ht))
  apply Probe.pack_congr
  filter_upwards [hk, Z.eventually_iff.mp hc] with i hk hi
  have he : phys Z i (bend a (Z.b i * k i) f) = bend a (k i) (phys Z i f) := by
    funext r
    unfold phys bend
    rw [mul_div_mul_left _ _ (Z.b_pos i).ne']
  unfold frame
  rw [he, ← raster_pull (radial Z hf i) le_rfl hk]
  apply probe_ext
  intro W y
  rw [World.has_pull, World.has_pull, and_congr_right_iff]
  intro _
  exact ⟨fun h => h.congr (hi.mono fun j hj => by rw [sc, ← hj]),
    fun h => h.congr (hi.mono fun j hj => by rw [sc, ← hj])⟩

end

section

variable {D : Cut} {h : ℝ → ℝ} {T V : Shape}
variable {X : Z.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)} {x : ∀ j, X j → S.X (Z.R j)}

lemma read_win (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j)) :
    ((Z.win I S a f).read x : Read Z.series A) =
      Read.pack Z.u (fun i => ((frame Z i I S a f).read (fun j => x (i, j)) :
        Read _ (fun j => A (i, j)))) := by rw [win, Read.pack_read _ (Z.eventually_iff.mp hx)]

lemma read_view (hx : ∀ᶠ j in Z.U, (A j).Typed D.I (x j)) :
    ((Z.view D S a f).read x : Read Z.series A) =
      Read.pack Z.u (fun i => (((Z.lab i).layer D S a (phys Z i f)).read (fun j => x (i, j)) :
        Read _ (fun j => A (i, j)))) := by rw [view, Read.pack_read _ (Z.eventually_iff.mp hx)]

attribute [local instance] Profiles.bose
variable [Profiles]

variable {Z}

/-- Joint price convexity through pointwise profile interpolation. -/
lemma interp_view {c : Cut} {m t : ℝ} (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (_ht : t ∈ Set.Icc 0 1) (hle : ∀ r, 0 < r → h r ≤ (1 - t) * f r + t * g r)
    (hx : ∀ᶠ j in Z.U, (A j).Typed c.I (x j)) :
    Read.Interp t ((Z.view c S a f).read x : Read Z.series A)
      ((Z.view c S b g).read x) ((Z.view c S m h).read x) := by
  rw [read_view Z hx, read_view Z hx, read_view Z hx]
  exact Read.interp_pack ((Z.eventually_iff.mp hx).mono fun i hi =>
    interp_layer (radial Z hf i) (radial Z hg i) (radial Z hh i)
      (fun _ hr => hle _ (mul_pos (Z.b_pos i) hr)) hi)

variable (Z)

/-!
To transport a rule `Has input → Has output` (or binary variant),
pack a Reading inequality, then infer the rule in the zoomed world
by assigning letters with the input sector types. To assign these
letters, first translate to make freely available floor taps on the
inputs be at nonnegative temperature.
-/

variable {W : World Z.series}

lemma assign (hf : Radial a f) (ha : 0 ≤ a) {x : W.Val (fun j => S.X (Z.R j))}
    (hx : W.Has (Z.win I S a f) x) : W.Assigns (fun _ => Env.atom I _) x := by
  rw [World.assigns_atom, ← World.has_tap, ← up_zero]
  exact hx.mono ((Probe.tap_mono (up_le ha)).trans (tap_le_win (Z := Z) hf))

section
variable {u v' : ℝ} (hf : Radial u f) (hg : Radial v' g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v') (hI : I ≤ D.I) (hJ : J ≤ D.I) (he : EnergyLe I J D.J f g h)
    (β : Shape.Bilin S T V)
include hf hg hh hu hv hI hJ he

lemma has_bilin (ha : 0 ≤ a) {x : W.Val (fun j => S.X (Z.R j))} {y : W.Val (fun j => T.X (Z.R j))}
    (hx : W.Has (Z.win I S u f) x) (hy : W.Has (Z.win J T v' g) y) :
    W.Has (Z.view D V a h) (fun j ω => β.f (x j ω) (y j ω)) := by
  let A j := (Env.atom I (S.X (Z.R j))).prod (Env.atom J (T.X (Z.R j)))
  -- All three typing rules hold pointwise, so they also hold in each frame.
  have fst (j) : (A j).Typed I Prod.fst := fun _ _ h => h.1 le_rfl
  have snd (j) : (A j).Typed J Prod.snd := fun _ _ h => h.2 le_rfl
  have mul (j) : (A j).Typed D.I (fun w => β.f w.1 w.2) :=
    fun _ _ h => by dsimp only; rw [h.1 hI, h.2 hJ]
  have h₁ := Eventually.of_forall (f := Z.U.toFilter) fst
  have h₂ := Eventually.of_forall (f := Z.U.toFilter) snd
  have h₃ := Eventually.of_forall (f := Z.U.toFilter) mul
  have ht : W.Assigns A (fun j ω => (x j ω, y j ω)) :=
    World.assigns_prod.mpr ⟨assign Z hf (ha.trans hu) hx, assign Z hg (ha.trans hv) hy⟩
  have read : ((Z.view D V a h).read (fun _ w => β.f w.1 w.2) : Read Z.series A) ≤
      (Z.win I S u f).read (fun _ => Prod.fst) ⊔ (Z.win J T v' g).read (fun _ => Prod.snd) := by
    refine (read_view Z h₃).le.trans ?_
    refine le_trans ?_ (sup_le_sup (read_win Z h₁).ge (read_win Z h₂).ge)
    rw [← Read.pack_sup]
    refine Read.pack_mono (.of_forall fun i => ?_)
    exact H.read_product_le β (radial Z hf i) (radial Z hg i) (radial Z hh i) hu hv hI hJ
      (he.dilate (Z.b_pos i)) (.of_forall fun j => fst (i, j))
      (.of_forall fun j => snd (i, j)) (.of_forall fun j => mul (i, j))
  have hr := Read.le_iff.mp read W (fun j ω => (x j ω, y j ω))
  exact ((World.sees_read h₃).mp (hr (World.sees_sup.mpr
    ⟨(World.sees_read h₁).mpr ⟨ht, hx⟩, (World.sees_read h₂).mpr ⟨ht, hy⟩⟩))).2

variable {Z}

/-- Profile product rule. -/
lemma has_view_bilin_mixed {x : W.Val (fun j => S.X (Z.R j))} {y : W.Val (fun j => T.X (Z.R j))}
    (hx : W.Has (Z.win I S u f) x) (hy : W.Has (Z.win J T v' g) y) :
    W.Has (Z.view D V a h) (fun j ω => β.f (x j ω) (y j ω)) := by
  rw [← World.has_shift (a := up (-a))] at hx hy ⊢
  rw [win_shift (Z := Z) hf] at hx
  rw [win_shift (Z := Z) hg] at hy
  rw [view_shift (Z := Z) hh]
  exact has_bilin Z (hf.shift _) (hg.shift _) (hh.shift _)
    (by gcongr) (by gcongr) hI hJ (he.add (.const _)) β (by simp) hx hy
end

end

open Saturation

variable {F : Type} [Finite F] [Nonempty F] {s : Set ℝ} {q : ℕ} {t : ℝ}

attribute [local instance] Profiles.bose
variable [Profiles]
variable (hs : IsBand s) (hq : ∃ n : ℕ, 0 < n ∧ q = v.resPrime.val ^ n)
    (hc : Covers q s) (l : Z.I → F → Z.B)
include hs hq hc

theorem read_sat (hl : ∀ᶠ i in Z.u, Labels (Z.lab i) q (l i)) :
    (Read.tap (up t) (fun _ => id) : Read Z.series (fun _ => Env.atom I F)) ≤
      (Z.win I .id 0 (rise 0 t s)).read (fun j x => Z.red j (l j.1 x)) := by
  have hq' : (1 : ℝ) < q := by
    obtain ⟨n, hn, rfl⟩ := hq
    exact_mod_cast one_lt_pow₀ v.resPrime.prop.one_lt hn.ne'
  obtain ⟨A, hA, h⟩ := hc.finite_tail hq' hs
  let e := fun i => ((Nat.card F : ℝ) - 1) * (A / Z.b i) * max 0 t
  have he : Tendsto e Z.u (𝓝 0) := by
    have h₀ := tendsto_const_nhds.div_atTop Z.tendsto_b (a := A)
    simpa using (h₀.const_mul ((Nat.card F : ℝ) - 1)).mul_const (max 0 t)
  have eq : Asymptotic.pack Z.u (LocalModel.U Z.B) (fun i => Asymptotic.const _ (e i)) = 0 := by
    rw [Asymptotic.pack_const, Asymptotic.mk_eq_const.mpr he, map_zero, map_zero]
  let R := fun i => (Read.tap (up t) (fun _ => id) :
    Read (Z.lab i).series (fun _ => Env.atom I F))
  have hr : Read.pack Z.u R = Read.tap (up t) (fun _ => id) := Read.pack_tap _ _ (fun _ _ => id)
  rw [read_win Z (Eventually.of_forall fun _ => Env.typed_atom), ← hr, Read.le_iff_ub_zero, ← eq]
  apply Read.ub_pack
  filter_upwards [hl] with i hi
  refine bound hi (hq.imp fun _ hn => hn.2) (hs.dilate (Z.b_pos i)) (div_pos hA (Z.b_pos i)) ?_
  intro r hr
  obtain ⟨_, hn⟩ := h (Z.b i * r)
  obtain ⟨n, _, hn⟩ := hn _ ⟨(div_le_iff₀' (Z.b_pos i)).mp hr, le_rfl⟩
  exact ⟨n, mem_preimage.mpr (by rwa [← mul_div_assoc])⟩

variable {Z}

/-- Reading one logarithmic period taps residue labels. -/
theorem at_of_win (hl : ∀ᶠ i in Z.u,
      (∀ x, l i x ∈ (Z.lab i).O) ∧
      (∀ x, (Z.lab i).av (l i x ^ q - l i x) < 1) ∧
      (∀ x y, x ≠ y → (Z.lab i).av (l i x - l i y) = 1))
    {W : World Z.series} {x : W.Val (fun _ => F)}
    (hx : W.Has (Z.win I .id 0 (rise 0 t s))
      (fun j ω => Z.red j (l j.1 (x j ω)))) :
    W.At (up t) x := by
  have hl : ∀ᶠ i in Z.u, Labels (Z.lab i) q (l i) := hl.mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩
  obtain ⟨hy, hz⟩ := World.assigns_atom.mp (assign Z (hs.window_rise _ _).toRadial le_rfl hx)
  have hi : ∀ᶠ j in Z.U, ∀ w w', Z.red j (l j.1 (x j w)) = Z.red j (l j.1 (x j w')) →
      x j w = x j w' := Z.eventually_iff.mpr (hl.mono fun _ h => h.inj.mono fun _ hi _ _ e => hi e)
  have hw := Read.le_iff.mp (read_sat (I := I) (t := t) Z hs hq hc l hl) W x
  refine (World.sees_tap.mp (hw ?_)).2
  apply (World.sees_read (Eventually.of_forall fun _ => Env.typed_atom)).mpr
  exact ⟨World.assigns_atom.mpr ⟨hy.of_factors hi, hz.of_factors hi⟩, hx⟩

end OAI.NumberTheory.Beal.ScaledModel.Zooming
