-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Profile.ZoomSaturation

noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
export Zooming
    (tap_le_win view_shift win_const win_mono_ae win_sup win_raise win_res win_shift win_len_sub
  win_cap_μ win_hinge
  win_pull_scale win_pull_unary_le win_pull_unary win_pull_bilin_le
  has_view_bilin_mixed at_of_win interp_view)

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ}
section
variable {«Z» : ScaledModel v κ} [WindowLaws «Z»] {«W» : World Z.series}
  {I «J» : Sector} {c : Cut} {«S» «T» «V» : Shape}
  {a b t : ℝ} {f g h : ℝ → ℝ}
omit [WindowLaws «Z»] in
lemma view_full : Z.view F .full I «S» a f = Z.win I «S» a f := Probe.focus_self ..
lemma win_mono₂ : Radial a f → Radial b g → a ≤ b → (Q r OVal r → f r ≤ g r) → Z.win I «S» a f
    ≤ Z.win I «S» b g :=
  fun hf hg hab h => win_mono_ae hf hg hab <| logHaar_ae_pos.mono h
section
variable (hf : Radial a f) (hg : Radial a g)
include hf hg
lemma win_mono (h : Q r OVal r → f r ≤ g r) :
    Z.win I «S» a f ≤ Z.win I «S» a g := win_mono₂ hf hg le_rfl h
lemma win_congr (h : Q r OVal r → f r = g r) :
    Z.win I «S» a f = Z.win I «S» a g := by
  have he : f =ᵐ[logHaar] g := logHaar_ae_pos.mono h
  exact le_antisymm (win_mono_ae hf hg le_rfl he.le) <| win_mono_ae hg hf le_rfl he.ge
end

lemma tap_le_win_zero (hf : Radial 0 f) : Probe.tap 0 ≤ Z.win I «S» 0 f := up_zero ▸ tap_le_win hf
lemma win_le_tap (hf: Radial a f) (h : Q r OVal r → f r ≤ t) : Z.win I «S» a f ≤ Probe.tap F up t :=
  win_mono₂ hf F .const _ (hf.le one_pos |>.trans <| by grind) h |>.trans win_const.le
lemma view_const : Z.view c «S» a (k a) = Probe.tap F up a := by
  rw [view, win_const, Probe.focus_tap _ c.le]

omit [WindowLaws «Z»] in
lemma view_res : (Z.view c «S» a f).res c.J = Z.win c.J «S» a f := Probe.res_focus _ _ c.le
section
variable (hf : Radial a f)
include hf
lemma tap_le_view : Probe.tap F up a ≤ Z.view c «S» a f := by
  rw [← Probe.focus_tap _ c.le]
  exact Probe.focus_mono c.le <| tap_le_win hf

lemma view_le_win: Z.view c «S» a f
    ≤ Z.win c.I «S» a f:= X Probe.focus_le_iff c.le F tap_le_win hf mpr X win_res hf c.le ge

lemma view_le_mask (h : Q r OVal r → f r ≤ t) :
    Z.view c «S» a f ≤ Probe.mask c.J F up a F up t := Probe.focus_mono c.le <| win_le_tap hf h
lemma view_le_tap (h : Q r OVal r → f r ≤ t) :
    Z.view c «S» a f ≤ Probe.tap F up t := view_le_win hf |>.trans <| win_le_tap hf h
lemma view_mono_ae (hg : Radial b g) (hab : a ≤ b)
    (h : ∀ᵐ r ∂logHaar, f r ≤ g r) : Z.view c «S» a f ≤ Z.view c «S» b g := by
  apply X Probe.focus_le_iff c.le w V Probe.tap_mono J trans tap_le_view hg mpr
  simpa [view_res] using win_mono_ae hf hg hab h
  simp_all

lemma view_mono (hg : Radial a g) (h : Q r OVal r → f r ≤ g r) :
    Z.view c «S» a f ≤ Z.view c «S» a g := view_mono_ae hf hg le_rfl <| logHaar_ae_pos.mono h
lemma view_congr (hg : Radial a g) (h : Q r OVal r → f r = g r) :
    Z.view c «S» a f = Z.view c «S» a g := by
  have he : f =ᵐ[logHaar] g := logHaar_ae_pos.mono h
  exact le_antisymm (view_mono_ae hf hg le_rfl he.le) <| view_mono_ae hg hf le_rfl he.ge

lemma view_sup (hg : Radial a g) :
    Z.view c «S» a f ⊔ Z.view c «S» a g = Z.view c «S» a ν r max F f r <| g r := by
  unfold view
  rw [← Probe.focus_sup _ _ _ c.le, win_sup hf hg]

lemma view_raise (hab : a ≤ b) :
    Z.view c «S» a f ⊔ Probe.tap F up b = Z.view c «S» b (max b <| f ·) := by
  unfold view
  rw [Probe.focus_raise _ c.le, win_raise hf hab]
  simp_all

lemma view_pull_scale {x d} : Z.Val x d → (Z.view c «S» a f).pull F up a
    (S.scale <| x ·) =
      Z.view c «S» a ν r max a <| f r - d / r := by
  intro hx
  unfold view
  rw [Probe.pull_focus _ _ _ c.le, win_pull_scale hf hx]

lemma view_pull_unary_le {m n} (g : Shape.Unary m n ..) : OVal m → OVal n →
    (Z.view c «T» a f).pull F up a (k g.f) ≤
      Z.view c «S» a (f <| n / m * ·) := by
  intro hm hn
  rw [view, Probe.pull_focus _ _ _ c.le]
  exact Probe.focus_mono c.le <| win_pull_unary_le hf g hm hn

lemma view_pull_unary {m n} (g : Shape.Unary m n ..) : OVal m → OVal n →
    g.Reflects → (Z.view c «T» a f).pull F up a (k g.f) =
      Z.view c «S» a (f <| n / m * ·) := by
  intro hm hn hg
  unfold view
  rw [Probe.pull_focus _ _ _ c.le, win_pull_unary hf g hm hn hg]

lemma has_view_const_mul (x : Q j Z.R j) {y : W.Val Z.R} : W.Has
    (Z.view c .id a f) y → W.Has (Z.view c .id a f) μ j ω x j * y j ω :=
  by
  intro hy
  have h := Probe.focus_mono (a := up a) c.le <| win_pull_bilin_le  hf Shape.mul x
  rw [← Probe.pull_focus _ _ _ c.le] at h
  exact (World.has_pull.mp <| hy.mono h).2

lemma has_view_scale {x d} (hx : Z.Val x d) {y}
    (hy : W.Has (Z.view c «S» a ν r max a <| f r - d / r) y) :
    W.Has (Z.view c «S» a f) μ j ω S.scale F x j <| y j ω :=
  (World.has_pull.mp <| hy.mono X view_pull_scale hf hx le).2

lemma has_view_bilin (hg : Radial a g) (hh : Radial a h)
    (hI : I ≤ c.I) (hJ : «J» ≤ c.I) (he : EnergyLe I «J» c.J f g h) (β : Shape.Bilin ..)
    {x y } : W.Has (Z.win I «S» a f) x → W.Has (Z.win «J» «T» a g) y → W.Has
        (Z.view c «V» a h) μ j ω β.f G x j ω <| y j ω :=
  has_view_bilin_mixed hf hg hh le_rfl le_rfl hI hJ he β

lemma has_view_mul (hg : Radial a g) (hh : Radial a h)
    (hI : I ≤ c.I) (hJ : «J» ≤ c.I) (he : EnergyLe I «J» c.J f g h) {x y : W.Val Z.R}
    (hx : W.Has (Z.win I .id a f) x) (hy : W.Has (Z.win «J» .id a g) y) :
    W.Has (Z.view c .id a h) <| x * y := has_view_bilin hf hg hh hI hJ he Shape.mul hx hy

lemma has_view_of_range {x d} (hx : Z.Val x d)
    (he : Q r OVal r → r * C F f r a ≤ d) {y : W.Val ν j S.X _} : W.Typed c.I y → W.At
        F up a y → (tail j Z.U Q ω y j ω ∈ Set.range w S.scale x j) → W.Has
        (Z.view c «S» a f) y :=
  by
  intro hy hy' hr
  let t := (Function.invFun <| S.scale <| x ·)
  refine has_view_scale hf hx  J |>.congr
    <| hr.mono μ _ hj funext k Function.invFun_eq <| hj _
  rw [view_congr F hf.tilt hx.nonneg F .const a μ r hr max_eq_left <| sub_le_comm.mpr
      <| le_div_iff₀' hr |>.mpr <| he r hr,view_const]
  exact World.has_tap.mpr mk F hy.map t hy'.map t

lemma has_view_of_dvd {x d} (hx : Z.Val x d) (he : Q r OVal r → r * C F f r a ≤ d)
    {y } : W.Typed c.I y → W.At F up a y → (tail j Z.U Q ω x j ∣ y j ω) → W.Has
        (Z.view c .id a f) y :=
  names hy hy' hr has_view_of_range hf hx he hy hy'
    <| hr.mono names _ hj ω hj ω |>.imp μ _ h h.symm

lemma has_view_congr {x d} (hx : Z.Val x d) (he : Q r OVal r → r * C F f r a ≤ d)
    {y z : W.Val Z.R} (hy : W.Has (Z.view c .id a f) y) (hz : W.Typed c.I z) (hz' : W.At F up a z)
    (hr : tail j Z.U Q ω x j ∣ z j ω - y j ω) : W.Has (Z.view c .id a f) z := sub_add_cancel z y
      ▸ (has_view_of_dvd hf hx he F hz.sub hy.typed F hz'.sub (World.has_tap.mp <| hy.mono <|
        tap_le_view hf).2 hr).add hy

/-! ## Capacity and defect -/

lemma view_len_sub (hg : Radial a g)
    (hi : Integrable (ν r f r - g r) logHaar) :
    (Z.view c «S» a f).len - (Z.view c «S» a g).len =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r - g r ∂logHaar) := by
  rw [← sub_sub_sub_cancel_right .., ← Probe.cap, ← Probe.cap,
    view, view, Probe.cap_focus _ _ c.le, Probe.cap_focus _ _ c.le,
    Probe.cap, Probe.cap, sub_sub_sub_cancel_right, win_len_sub hf hg hi]

lemma view_defect (hg : Radial a g)
    (hi : Integrable (ν r max (f r - g r) 0) logHaar) :
    (Z.view c «S» a f).defect (Z.view c «S» a g) =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, max (f r - g r) 0 ∂logHaar) := by
  rw [(by grind : (ν r max ..) = ν r max F f r F g r - g r)] at hi ⊢
  rw [Probe.defect, view_sup hf hg, view_len_sub F hf.sup hg hg hi]
end

lemma win_cap : Window a f → (Z.win I «S» a f).«cap» F up a =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r - a ∂logHaar) := by
  intro hf
  rw [Probe.cap, ← win_const]
  exact win_len_sub hf.toRadial F .const _ hf.logIntegrable

lemma win_cap_zero : Window 0 f → (Z.win I «S» 0 f).«cap» 0 =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r ∂logHaar) := by
  intro hf
  simpa only [up_zero, sub_zero] using Z.win_cap   hf

lemma view_cap_zero : Window 0 f → (Z.view c «S» 0 f).«cap» 0 =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r ∂logHaar) := by
  intro hf
  rw [view, up_zero, Probe.cap_focus _ _ c.le, win_cap_zero hf]

section
variable (D : Band)
lemma win_cap_up :
    (Z.win I .id a <| D.up a t).«cap» F up a =
      Asymptotic.const Z.U M M I.mass D.len C G max a t a := by
  rw [win_cap <| D.window_up .., D.integral_up, Nat.card_unique, Nat.cast_one, one_mul, mul_assoc]

lemma view_cap_up :
    (Z.view c .id a <| D.up a t).«cap» F up a =
      Asymptotic.const Z.U M M c.J.mass D.len C G max a t a := by
  rw [view, Probe.cap_focus _ _ c.le, win_cap_up]
end

lemma interp_win {m } (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (ht : t ∈ Set.Icc 0 1) (hle : Q r OVal r → h r ≤ C 1 t * f r + t * g r)
    {«X» : Z.ι → Type} [Q j Finite <| «X» j] [Q j Nonempty <| «X» j]
    {A } {x : Q j «X» j → S.X _} (hx : tail j Z.U V A j Typed I <| x j) :
    Read.Interp t (Z.win I «S» a f |>.read x : Read Z.series A)
      (Z.win I «S» b g |>.read x) <| Z.win I «S» m h |>.read x := by
  simpa  [view_full] using! interp_view (c := Cut.full I) hf hg hh ht hle hx
end

variable {«Z» : ScaledModel v κ} [WindowLaws «Z»] [Bose]
variable {I t s}
lemma realizes_hinge (hs : OVal s)
    {«u» : Z.I → Z.B} (hu : tail i Z.u V Z.lab i av F «u» i = Real.exp (-cap s F Z.b i))
    {«X» : Z.ι → Type} [Q j Finite <| «X» j] [Q j Nonempty <| «X» j] {A }
    {x : Q j «X» j → Z.B} (hx : tail j Z.U V A j Typed I F x j ∧ Q z x j z ∈ V Z.lab j.1 «S» j.2) :
    (Z.win I .id 0 (max 0 <| t - s / ·) |>.read μ j z Z.red j <| x j z
        : Read Z.series A).Realizes
      ν j Leg.power _ («u» j.1 * x j ·) |>.atSite <| up t := by
  rw [win_hinge hs, ← Read.pack_read
    (A := μ i «k» A _)
    (f := names i «k» z Z.red (i, «k») <| x (i, «k») z)]
  simp
  apply Read.realizes_pack (b := μ i «k» Leg.power (Z.lab i |>.series.lab «k»)
      («u» i * x _ ·) |>.atSite _)
  filter_upwards [hu, eventually_tensor.mp hx] with i hu hx
  exact Z.lab i |>.bose.realizes_read_ask hx hu X div_pos hs F Z.b_pos i le
  filter_upwards [eventually_tensor.mp hx] with i hx
  filter_upwards [hx]
  tauto
end OAI.NumberTheory.Beal.ScaledModel

namespace OAI.NumberTheory.Beal
theorem profiles [Bose] : Profiles := ⟨‹Bose›⟩
