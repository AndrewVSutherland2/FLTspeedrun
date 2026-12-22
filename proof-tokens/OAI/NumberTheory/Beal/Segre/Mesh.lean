-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Segre.Roof
import OAI.NumberTheory.Beal.Angle
import OAI.NumberTheory.Beal.Profile.ProductBinary
noncomputable section
namespace OAI.NumberTheory.Beal.Segre
open Cone Profile MeasureTheory Set
/-- Data for the profile comparison. The input and output roofs share the
same heights `h`; the input score on each line is `s`, and the output
score is twice the input score, discounted by `e`. -/
structure Mesh where
  J : Type
  [fin : Fintype J] [ne : Nonempty J]
  h : J → ℝ
  s : J → ℝ
  e : J → ℝ
  inj : Function.Injective h
  hpos : ∀ j, 0 < h j
  spos : ∀ j, 0 < s j
  enonneg : ∀ j, 0 ≤ e j
  ele : ∀ j, e j ≤ s j
attribute [instance] Mesh.fin Mesh.ne
namespace Mesh
variable (M : Mesh)
def so (j : M.J)  := 2 * M.s j - M.e j
lemma sopos j : 0 < M.so j := by
  unfold so; linarith [M.spos j, M.ele j]

def G : ℝ → ℝ := roof M.h M.s
def F : ℝ → ℝ := roof M.h M.so
def G2 (r : ℝ)  := 2 * M.G r
def residual (w : ℝ → ℝ) (r : ℝ)  := max 0 <| 2 * M.F r - w r
lemma radial_G : Radial 0 M.G := radial_roof M.h M.s M.spos
lemma radial_F : Radial 0 M.F := radial_roof M.h M.so M.sopos
lemma radial_G2 : Radial 0 M.G2 := by
  unfold G2
  simpa using M.radial_G.const_mul <| by simp

lemma radial_residual {w } (hw : Radial 0 w) : Radial 0 <| M.residual w := by
  have h : Radial 0 fun r => 2 * M.F r
  simpa using M.radial_F.const_mul <| by simp
  exact h.of_le (measurable_const.max <| h.measurable.sub hw.measurable)
    (fun _ _ => le_max_left ..)
    fun _ hr => max_le (h.le hr) <| sub_le_self _ <| hw.le hr

lemma residual_mid w r : M.F r ≤ (1 - 1/2)*w r + 1/2*M.residual w r := by
  linarith [show 2*M.F r - w r ≤ M.residual .. from le_max_right ..]

/-- Integrated exposure before multiplying by sector mass. -/
def exposure (j : M.J)  := ∫ r, load M.h M.s j r ∂logHaar
lemma exposure_nonneg j : 0 ≤ M.exposure j :=
  integral_nonneg_of_ae <| logHaar_ae_pos.mono fun _ => load_nonneg _ _ _

/-- Exposure-weighted gain. -/
def gain  := ∑ j, M.e j * M.exposure j

/-- Energy error of one line. -/
def gap (j : M.J) (r : ℝ)  := r*M.G r - (r*M.h j - M.s j)
lemma gap_nonneg j {r } (hr : 0 ≤ r) : 0 ≤ M.gap j r := by
  unfold gap 
  rcases hr.eq_or_lt with rfl | hr
  simpa using (M.spos j).le
  rw [sub_nonneg, ← div_le_iff₀' hr, sub_div, mul_div_cancel_left₀ _ hr.ne']
  exact line_le_roof ..

/-- Every possible discounted-line problem in a product estimate occurs
inside the target output window (wide middle sector, band `D`, height `t`).
There the target window's energy covers twice the discount. -/
def Fits (g : Angle) (D : Band) (t : ℝ)  :=
  ∀ x ∈ g.left, ∀ y ∈ g.right, ∀ z r₁ r₂ r ,
    0 ≤ r₁ → 0 ≤ r₂ → 0 < r → r₁ + r₂ = r → r₁*x + r₂*y = r*z →
    ∀ j, M.gap j r₁ + M.gap j r₂ < M.e j →
      z ∈ Ioo g.wide.lo g.wide.hi ∧ r ∈ D ∧ 2 * M.e j ≤ r * t

variable {M} {g : Angle} {D : Band} {t : ℝ}
/-- Residual-output profile is supplied by inputs at twice their roof. -/
lemma Fits.energy (h : M.Fits g D t) K {w } (hw : Radial 0 w)
    (ok : ∀ z ∈ K, z ∈ Ioo g.wide.lo g.wide.hi → ∀ r ∈ D, t ≤ w r) :
    EnergyLe g.left g.right K M.G2 M.G2 <| M.residual w := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  unfold residual G2
  rw [mul_max_of_nonneg _ _ hr.le, mul_zero, max_le_iff]
  have hn : 0 ≤ r₁ * (2 * M.G r₁) + r₂ * (2 * M.G r₂) :=
    add_nonneg (mul_nonneg h₁ <| mul_nonneg zero_le_two <| roof_nonneg ..)
      <| mul_nonneg h₂ <| mul_nonneg zero_le_two <| roof_nonneg ..
  use hn
  unfold F
  have hw0  := mul_nonneg hr.le <| hw.le hr
  rcases roof_choice M.h .. with he | ⟨j,he⟩
  nlinarith
  have hh : 2 * M.e j ≤ 2 * (M.gap j r₁ + M.gap j r₂) + r * w r
  rcases lt_or_ge _ <| M.e j with ha | ha
  obtain ⟨hz',hr',he'⟩ := h x hx y hy z _ _ _ h₁ h₂ hr hadd hs j ha
  exact he'.trans <| (mul_le_mul_of_nonneg_left (by grind) hr.le).trans
    <| le_add_of_nonneg_left <| mul_nonneg zero_le_two
      <| add_nonneg (M.gap_nonneg j h₁) <| M.gap_nonneg j h₂
  grind
  rw [he, mul_sub, mul_left_comm, mul_sub, mul_div_cancel₀ _ hr.ne', so]
  unfold gap at hh
  subst r
  grind

/-- Lower bound on gain from one paying line active at each r in a band. -/
lemma gain_ge (M : Mesh) (A : Band) c
    (h : ∀ r ∈ A, ∃ j, M.G r = M.h j - M.s j / r ∧ c * r ≤ M.e j) :
    A.len * c ≤ M.gain := by
  classical
  let p j r := M.e j * load M.h M.s j r
  have hp j : Integrable (p j) logHaar :=
    (Segre.exposure _ _ M.inj j (M.hpos j) <| M.spos j).1.const_mul _
  have hn j {r } hr : 0 ≤ p j r := mul_nonneg (M.enonneg j) <| load_nonneg _ _ _ hr
  calc
    _ = ∫ r, (A : Set ℝ).indicator .. ∂logHaar := by
        rw [integral_indicator A.measurableSet, setIntegral_const, A.logHaar_real, smul_eq_mul]
    _ ≤ ∫ r, ∑ j, p j r ∂logHaar := by
        apply integral_mono_ae
        exact (integrable_indicator_iff A.measurableSet).mpr
          <| integrableOn_const A.logHaar_lt_top.ne
        fun_prop
        filter_upwards [logHaar_ae_pos] with r hr
        by_cases hr' : r ∈ A
        obtain ⟨j,hj,hc⟩ := h r hr'
        unfold G at hj
        apply le_trans _ <| Finset.single_le_sum (by grind) <| Finset.mem_univ j
        unfold p
        rw [indicator_of_mem hr', load, ite_eq_left hj]
        exact (le_div_iff₀ hr).mpr hc
        simp_all [Finset.sum_nonneg]
    _ = _ := by
        rw [integral_finsetSum _ <| by simp_all]
        grind [integral_const_mul, gain, exposure]
end Mesh
end OAI.NumberTheory.Beal.Segre
