-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Profile.Definitions
import OAI.NumberTheory.Beal.ScaledModel.Val
import OAI.NumberTheory.Beal.Profile.Saturation
noncomputable section
namespace OAI.NumberTheory.Beal
/-- Profile rules are derived directly from Bose, uniformly in the scaled model. -/
class Profiles  where
  bose : Bose
abbrev ScaledModel.WindowLaws {K } [Field K] [NumberField K]
    {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K} {κ } (_Z : ScaledModel v κ) := Profiles

namespace ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter
open Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable («Z» : ScaledModel v κ)
variable {I «J» : Sector} {«S» : Shape} {a b : ℝ} {f g : ℝ → ℝ}
section
variable (i : Z.I)
/-- Profile in physical frequencies. -/
abbrev phys (f : ℝ → ℝ) (r : ℝ)  := f <| Z.b i * r
def radial (hf : Radial a f) i := hf.dilate <| Z.b_pos i

/-- The inner stage. -/
abbrev frame i I «S» (a : ℝ) (f : ℝ → ℝ)  :=
  Z.lab i |>.raster I «S» a <| phys «Z» i f
lemma win : Z.win I «S» a f = Probe.pack Z.u (frame «Z» · I «S» a f) := by
  rw [ScaledModel.win]
lemma view {D } :
    Z.view D «S» a f =
      Probe.pack Z.u ν i Z.lab i |>.layer D «S» a <| phys «Z» i f := by
  rw [ScaledModel.view, win,  Probe.pack_focus _ _ _ D.le]

abbrev «ν» (I : Sector) («S» : Shape)  := Z.lab i |>.μShape I «S» <| Z.b i
end
attribute [local instance] Profiles.bose
variable [Profiles]
lemma map i : Measure.map (Z.b i * ·) (Z.lab i |>.μShape I «S» 1) = «ν» «Z» i I «S» := by
  rw [μShape, Measure.map_sum <| by fun_prop]
  congr ; ext1
  rw [←Z.lab i |>.bose.μ_mul _ _ <| Z.b_pos i, div_mul_eq_mul_div, one_mul]

lemma defect i : Radial a f → Radial a g → (frame «Z» i I «S» a f).defect (frame «Z» i I «S» a g) =
      Asymptotic.const _ W cost («ν» «Z» i I «S») f g := by
  intro hf hg
  rw [raster_defect W radial «Z» hf i <| radial «Z» hg i, cost, cost, ← map,
    V mul_me F Z.b_pos i integral_map]

lemma tendsto_ν I «S» (hf : Integrable f logHaar) :
    Tendsto (∫ r, f r ∂«ν» «Z» · I «S») Z.u
      <| 𝓝 <| Nat.card S.D * I.mass * ∫ r, f r ∂logHaar := by
  unfold «ν» μShape
  let := Fintype.ofFinite S.D
  simp_rw [Measure.sum_fintype, integral_finsetSum_measure
    μ _ _ hf.mono_measure <| Z.lab _ |>.bose.μ_le_logHaar _ _]
  rw [mul_assoc, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply tendsto_finsetSum
  intro d _
  exact Bose.tends_μ _ _ (Z.tendsto_b.atTop_div_const <| by exact_mod_cast S.pos d) hf

variable {«Z»}
lemma win_const : Z.win I «S» a (k a) = Probe.tap F up a := by
  simp [win, frame, raster_const, Probe.pack_tap]

section
variable (hf : Radial a f)
include hf
lemma win_mono_ae (hg : Radial b g) (hab : a ≤ b) (h : ∀ᵐ r ∂logHaar, f r ≤ g r) :
    Z.win I «S» a f ≤ Z.win I «S» b g := by
  refine Probe.pack_mono <| .of_forall ν i raster_mono_ae W radial «Z» hf i W radial «Z» hg i hab
    J
  have hi : ∀ᵐ r ∂«ν» «Z» i I «S», f r ≤ g r :=
    Measure.ae_sum_iff.mpr k ae_mono (Z.lab i |>.bose.μ_le_logHaar _ _) h
  rw [← map] at hi
  apply ae_of_ae_map _ hi
  fun_prop

lemma win_sup (hg : Radial a g) :
    Z.win I «S» a f ⊔ Z.win I «S» a g = Z.win I «S» a ν r max F f r <| g r := by
  rw [win, win, ← Probe.pack_sup]
  exact Probe.pack_congr <| .of_forall ν i raster_sup W radial «Z» hf i <| radial «Z» hg i

lemma win_raise (hab : a ≤ b) :
    Z.win I «S» a f ⊔ Probe.tap F up b = Z.win I «S» b (max b <| f ·) := by
  rw [← win_const , win, win, ← Probe.pack_sup]
  refine Probe.pack_congr <| .of_forall ν i J
  unfold frame
  rw [raster_const, raster_raise W radial «Z» hf i hab]

lemma win_res (h : «J» ≤ I) : (Z.win I «S» a f).res «J» = Z.win «J» «S» a f := by
  rw [win, ← Probe.pack_res _ _ h]
  exact Probe.pack_congr <| .of_forall ν i raster_res W radial «Z» hf i h

lemma win_shift t :
    (Z.win I «S» a f).shift F up t = Z.win I «S» B a t (f · + t) := by
  rw [win, ← Probe.pack_shift]
  exact Probe.pack_congr <| .of_forall ν i raster_shift W radial «Z» hf i _

lemma tap_le_win : Probe.tap F up a ≤ Z.win I «S» a f := win_const («Z» := «Z») ▸
  win_mono_ae  F .const _ hf le_rfl (logHaar_ae_pos.mono μ _ hr hf.le hr)
end

lemma view_shift {c } (hf : Radial a f) t :
    (Z.view c «S» a f).shift F up t = Z.view c «S» B a t (f · + t) := by
  rw [view, view, ← Probe.pack_shift]
  exact Probe.pack_congr <| .of_forall ν i layer_shift W radial «Z» hf i _

lemma win_cap_μ : Radial a f → (Z.win I «S» a f).«cap» F up a =
      Asymptotic.mk Z.U ν j ∫ r, f r - a ∂«ν» «Z» j.1 I «S» := by
  intro hf
  rw [← Probe.defect_tap_right <| tap_le_win  hf,
    ← win_const , win, win, Probe.defect_pack]
  simp_rw [defect «Z» _ hf <| Radial.const _, cost_base _ hf, ← Asymptotic.mk_const]
  rw [Asymptotic.pack_mk]

lemma win_len_sub : Radial a f → Radial a g → Integrable (ν r f r - g r) logHaar →
    (Z.win I «S» a f).len - (Z.win I «S» a g).len =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r - g r ∂logHaar) := by
  intro hf hg hi
  have eq : (Z.win ..).«cap» _ - (Z.win ..).«cap» F up a =
      (Z.win I «S» a f).len - (Z.win I «S» a g).len := sub_sub_sub_cancel_right ..
  rw [← eq, win_cap_μ  hf, win_cap_μ  hg,
    ← Asymptotic.mk_sub, Asymptotic.mk_eq_const]
  apply tendsto_ν «Z» I «S» hi |>.comp Z.tendsto_fst |>.congr
  simp [Function.comp_apply, ← integral_sub G integrable_base _ hf <| integrable_base _ hg]

lemma win_hinge {s } : OVal s → Z.win I «S» a (max a <| b - s / ·) =
      Probe.pack Z.u ν i Z.lab i |>.query I «S» F up a F up b <| s / Z.b i := by
  intro hs
  simp_rw [ScaledModel.win, ← div_div]
  exact Probe.pack_congr <| .of_forall (raster_line <| div_pos hs <| Z.b_pos ·)
end ScaledModel.Zooming
end OAI.NumberTheory.Beal

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter
open Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ}
variable («Z» : ScaledModel v κ)
variable {I «J»} {«S» : Shape} {a b f g}
section
lemma phys_dilate i d :
    phys «Z» i (f <| d * ·) = (phys «Z» i f <| d * ·) := by grind
lemma pull («T» : Shape) (g : Q j T.X F Z.R j →+ S.X _) :
    (Z.win I «S» a f).pull F up a g =
      Probe.pack Z.u ν i frame «Z» i I «S» a f |>.pull F up a ν j g (i, j) := by
  rw [win, Probe.pack_pull]
attribute [local instance] Profiles.bose
variable {«Z»} [Profiles] {«T» «V» m n}
section
variable (hf : Radial a f) (g : Shape.Unary m n ..) (hm : OVal m) (hn : OVal n)
include hf hm hn
lemma win_pull_unary_le :
    (Z.win I «T» a f).pull F up a (k g.f) ≤
      Z.win I «S» a (f <| n / m * ·) := by
  rw [pull, win]
  refine Probe.pack_mono <| .of_forall ν i J
  simpa  [frame, phys_dilate] using H.raster_pull_unary_le hm hn W radial «Z» hf i g

lemma win_pull_unary (hg : g.Reflects) :
    (Z.win I «T» a f).pull F up a (k g.f) =
      Z.win I «S» a (f <| n / m * ·) := by
  rw [pull, win]
  refine Probe.pack_congr <| .of_forall ν i J
  simpa  [frame, phys_dilate] using H.raster_pull_unary hm hn W radial «Z» hf i g hg
end

/-- Plugging a constant coefficient (which may vary with the index) into a bilinear operation. -/
lemma win_pull_bilin_le (hf : Radial a f) (g : Shape.Bilin ..) (c : Q j S.X _) :
    (Z.win I «V» a f).pull F up a (g.f <| c ·) ≤ Z.win I «T» a f := by
  rw [pull]
  exact Probe.pack_mono <| .of_forall ν i H.raster_pull_bilin_le W radial «Z» hf i g _

variable («Z»)

variable {«Z»}
lemma win_pull_scale (hf : Radial a f) {c d} : Z.Val c d → (Z.win I «S» a f).pull F up a
    (S.scale <| c ·) =
      Z.win I «S» a ν r max a <| f r - d / r := by
  have auxLemma (hf : Radial a f) {«k» l }
    (hk : tail i Z.u Z «k» i) (hl : tail i Z.u Z l i)
    {d } (ht : Tendsto «k» Z.u <| 𝓝 d) (ht' : Tendsto l Z.u <| 𝓝 d) :
    Probe.pack Z.u (ν i frame «Z» i I «S» a <| bend a F «k» i f) ≤
      Probe.pack Z.u ν i frame «Z» i I «S» a <| bend a F l i f
  obtain ⟨m, hm, hfm⟩ := hf.lower
  let g := Ici m |>.indicator (·⁻¹)
  have hg  :=
    integrable_indicator_iff measurableSet_Ici |>.mpr <| logHaar_integrableOn_Ici_inv hm
  let e := ν i |l i - «k» i| * ∫ r, g r ∂«ν» «Z» i I «S»
  rw [← Probe.defect_le_zero, Probe.defect_pack, ← (by
    rw [Asymptotic.pack_const, Asymptotic.mk_eq_const.mpr <| by
      simpa using ht'.sub ht |>.abs.mul <| tendsto_ν «Z» I «S» hg,map_zero,map_zero]:
          Asymptotic.pack
        Z.u _ (Asymptotic.const _ <| e ·) = 0)]
  apply Asymptotic.pack_mono
  filter_upwards [hk, hl] with i hk hl
  have h₁ := radial_bend hf le_rfl hk
  have h₂ := radial_bend hf le_rfl hl
  unfold e
  rw [defect «Z» i h₁ h₂, Asymptotic.const_le, ← integral_const_mul]
  apply integral_le _ W cost_int _ h₁ h₂ <| (by
    let := Fintype.ofFinite S.D
    rw [«ν», μShape, Measure.sum_fintype]
    exact integrable_finsetSum_measure.mpr μ _ _ hg.mono_measure
        <| Z.lab i |>.bose.μ_le_logHaar _ _: Integrable g _).const_mul _
  intro r hr
  unfold g bend
  by_cases h : r ∈ Ici m
  rw [indicator_of_mem h]
  have nn : Z |l i - «k» i| / r
  positivity
  apply max_le (max_sub_max_le_max .. |>.trans _) nn
  rw [sub_self, sub_sub_sub_cancel_left, ← sub_div]
  exact max_le nn <| div_le_div_of_nonneg_right F le_abs_self _ hr.le
  rw [indicator_of_notMem h, mul_zero, hfm r hr <| not_le.mp h,
    max_eq_left <| sub_le_self _ <| div_nonneg hk hr.le]
  exact max_le F sub_nonpos.mpr Res le_max_left le_rfl
  intro hc
  have hd : tail _ Z.u.toFilter Z d := Eventually.of_forall k hc.nonneg
  obtain ⟨x, hx, hc, ht⟩ := hc
  let «k» := ν i -Real.log <| Z.lab i |>.av <| x i
  have hk : tail i Z.u Score F Z.lab i F x i <| «k» i
  filter_upwards [hx] with i hi
  use hi.1
  rw [show -«k» i = _ from neg_neg _, Real.exp_log <| Z.lab i |>.av.pos hi.2]
  have hl  := hk.mono μ i hi mul_nonneg V Z.b_pos i le hi.nonneg
  rw [pull]
  apply Eq.trans _ <| le_antisymm
    (auxLemma hf hl hd ht tendsto_const_nhds)
    <| auxLemma hf hd hl tendsto_const_nhds ht
  apply Probe.pack_congr
  filter_upwards [hk, eventually_tensor.mp hc] with i hk hi
  unfold frame
  rw [(by
    funext
    unfold phys bend
    rw [mul_div_mul_left _ _ V Z.b_pos i ne'] : phys «Z» i W bend a _ f = bend a _ _), ← raster_pull
      W radial «Z» hf i le_rfl hk]
  apply Probe.ext
  intro «W» y
  rw [World.has_pull, World.has_pull, and_congr_right_iff]
  intro
  use ν h h.congr <| hi.mono μ j hj by rw [← hj], ν h h.congr <| hi.mono μ j hj by rw [← hj]
end

section
variable {D : Cut} {h «T» «V»}
variable {«X» : Z.ι → Type} [Q j Finite F «X» j] [Q j Nonempty F «X» j]
    {A : Q j Env F «X» j} {x}

lemma read_win (hx : tail j Z.U V A j Typed I <| x j) :
    (Z.win I «S» a f |>.read x : Read Z.series A) =
      Read.pack Z.u ν i (frame «Z» i I «S» a f |>.read ν j x _ :
        Read _ ν j A (i, j)) := by rw [win, Read.pack_read _ <| eventually_tensor.mp hx]

lemma read_view (hx : tail j Z.U V A j Typed D.I <| x j) :
    (Z.view D «S» a f |>.read x : Read Z.series A) =
      Read.pack Z.u ν i ((Z.lab i |>.layer D «S» a <| phys «Z» i f).read ν j x _ :
        Read _ ν j A (i, j)) := by rw [view, Read.pack_read _ <| eventually_tensor.mp hx]
attribute [local instance] Profiles.bose
variable [Profiles]
variable {«Z»}
/-- Joint price convexity through pointwise profile interpolation. -/
lemma interp_view {c m t}: Radial a f → Radial b g → Radial m h → t ∈ Set.Icc 0 1 → (Q r OVal r →
    h r ≤ C 1 t * f r + t * g r) → (tail j Z.U V A j Typed c.I <| x j) → Read.Interp t
    (Z.view c «S» a f |>.read x : Read Z.series A)
      (Z.view c «S» b g |>.read x) (Z.view c «S» m h |>.read x) := by
  intro hf hg hh _ht hle hx
  rw [read_view «Z» hx, read_view «Z» hx, read_view «Z» hx]
  exact Read.interp_pack <| eventually_tensor.mp hx |>.mono μ i hi interp_layer W radial «Z» hf i W
      radial «Z» hg i W radial «Z» hh i
      (μ _ hr hle _ <| mul_pos F Z.b_pos i hr) hi

variable («Z»)
/-!
To transport a rule `Has input → Has output` (or binary variant),
pack a Reading inequality, then infer the rule in the zoomed world
by assigning letters with the input sector types. To assign these
letters, first translate to make freely available floor taps on the
inputs be at nonnegative temperature.
-/

variable {«W» : World Z.series}
lemma assign (hf : Radial a f) (ha : Z a) {x } : W.Has (Z.win I «S» a f) x → W.Assigns
    (k Env.atom I _) x :=
  by
  intro hx
  rw [World.assigns_atom, ← World.has_tap, ← up_zero]
  exact hx.mono <| V Probe.tap_mono F up_le ha trans <| tap_le_win  hf

section
variable {«u» v'} (hf : Radial «u» f) (hg : Radial v' g) (hh : Radial a h)
    (hu : a ≤ «u») (hv : a ≤ v') (hI : I ≤ D.I) (hJ : «J» ≤ D.I) (he : EnergyLe I «J» D.J f g h)
    (β : Shape.Bilin «S» «T» «V»)
include hf hg hh hu hv hI hJ he
lemma has_bilin (ha : Z a) {x y } : W.Has (Z.win I «S» «u» f) x → W.Has (Z.win «J» «T» v' g) y →
    W.Has (Z.view D «V» a h) μ j ω β.f G x j ω <| y j ω :=
  by
  intro hx hy
  let A j := X Env.atom I w S.X Z.R j prod <| Env.atom «J» <| T.X <| Z.R j
  have h₁ : tail j Z.U (A j).Typed .. := Eventually.of_forall fun _ _ _ h => h.1 le_rfl
  have h₂ : tail j Z.U (A j).Typed .. := Eventually.of_forall fun _ _ _ h => h.2 le_rfl
  have h₃ : tail j Z.U V A j Typed D.I ν «w» β.f «w».1 «w».2 :=
    Eventually.of_forall fun _ _ _ h => by dsimp ; rw [h.1 hI, h.2 hJ]
  have ht : W.Assigns A μ j ω (x .., y ..) :=
    World.assigns_prod.mpr ⟨assign «Z» hf F ha.trans hu hx, assign «Z» hg F ha.trans hv hy⟩
  have hr := Read.le_iff.mp (by
    rw [read_view «Z» h₃, read_win «Z» h₁, read_win «Z» h₂, ← Read.pack_sup]
    apply Read.pack_mono
    filter_upwards [eventually_tensor.mp h₁, eventually_tensor.mp h₂, eventually_tensor.mp h₃]
      with i hx hy hz
    exact H.read_product_le β W radial «Z» hf i W radial «Z» hg i W radial «Z» hh i hu hv hI hJ
      w he.dilate Z.b_pos i hx hy hz : (Z.view ..).read _ ≤
      (Z.win ..).read _ ⊔ (Z.win ..).read k Prod.snd) «W» μ j ω (x j ω, y j ω)
  rw [World.sees_sup, World.sees_read h₁, World.sees_read h₂, World.sees_read h₃] at hr
  exact hr ⟨.intro ht hx, ht, hy⟩ |>.2

variable {«Z»}
/-- Profile product rule. -/
lemma has_view_bilin_mixed {x y}: W.Has (Z.win I «S» «u» f) x → W.Has (Z.win «J» «T» v' g) y → W.Has
    (Z.view D «V» a h) μ j ω β.f G x j ω <| y j ω :=
  by
  intro hx hy
  rw [← World.has_shift (a := up <| -a)] at hx hy ⊢
  rw [win_shift  hf] at hx
  rw [win_shift  hg] at hy
  rw [view_shift  hh]
  apply has_bilin «Z» F hf.shift _ F hg.shift _ F hh.shift _ _ _ hI hJ w he.add .const _ β _ hx hy
  gcongr
  gcongr
  simp
end
end

open Saturation
variable {«F»} [Finite «F»] [Nonempty «F»] {s q t}
attribute [local instance] Profiles.bose
variable [Profiles]
variable (hs : IsBand s) (hq : ∃ n : ℕ, OVal n ∧ q = v.resPrime.val ^ n)
    (hc : Covers q s) (l : Z.I → «F» → Z.B)
include hs hq hc

variable {«Z»}
/-- Reading one logarithmic period taps residue labels. -/
theorem at_of_win (hl : tail i Z.u (Q x l i x ∈ V Z.lab i O) ∧
      (Q x V Z.lab i av (l i x ^ q - l i x) < 1) ∧
      R x y x ≠ y → V Z.lab i av (l i x - l i y) = 1)
    {«W» : World Z.series} {x }
    (hx : W.Has (Z.win I .id 0 <| rise 0 t s)
      μ j ω Z.red j <| l j.1 <| x j ω) :
    W.At F up t x := by
  have hl : tail i Z.u Labels _ q <| l i := hl.mono μ _ h receipt h.1 h.2.1 h.2.2
  obtain ⟨hy, hz⟩ := World.assigns_atom.mp <| assign «Z» (hs.window_rise ..).toRadial le_rfl hx
  have hi : tail j Z.U R «w» w' Z.red j G l j.1 G x j «w» = Z.red j G l j.1 G x j w' →
      x j «w» = x j w' := eventually_tensor.mpr <| hl.mono μ _ h h.inj.mono fun _ hi _ _ e => hi e
  have hw := Read.le_iff.mp (by
    obtain ⟨A, hA, h⟩ := hc.finite_tail (by
      obtain ⟨n, hn, rfl⟩ := hq
      exact_mod_cast one_lt_pow₀ v.resPrime.prop.one_lt hn.ne') hs
    have hr : Read.pack Z.u (ν i (Read.tap .. :
      Read V Z.lab i series k Env.atom I «F»)) = Read.tap F up t _ := Read.pack_tap _ _ μ _ _ id
    rw [read_win «Z» <| Eventually.of_forall k Env.typed_atom, ← hr, Read.le_iff_ub_zero, ← (by
      rw [Asymptotic.pack_const, Asymptotic.mk_eq_const.mpr <| by
      simpa using tendsto_const_nhds.div_atTop Z.tendsto_b (a := A).const_mul _ |>.mul_const _,
        map_zero,map_zero]: Asymptotic.pack Z.u _ (ν i Asymptotic.const _ <|
            (ν i C F Nat.card «F» 1 * cap A F Z.b i * max 0 t) i) = 0)]
    apply Read.ub_pack
    filter_upwards [hl] with i hi
    apply bound hi (hq.imp μ _ hn hn.2) w hs.dilate Z.b_pos i <| div_pos hA <| Z.b_pos i
    intro r hr
    obtain ⟨_, hn⟩ := h _
    obtain ⟨n, _, hn⟩ := hn _ mk F V div_le_iff₀' F Z.b_pos i mp hr le_rfl
    use n, mem_preimage.mpr <| by rwa [← mul_div_assoc] : (Read.tap F up t k id :
        Read Z.series k Env.atom I «F») ≤
      (Z.win I .id 0 <| rise 0 t s).read μ j x Z.red j <| l j.1 x) «W» x
  rw [World.sees_tap, World.sees_read <| Eventually.of_forall k Env.typed_atom,
    World.assigns_atom] at hw
  exact hw ⟨mk F hy.of_factors hi hz.of_factors hi, hx⟩ |>.2
