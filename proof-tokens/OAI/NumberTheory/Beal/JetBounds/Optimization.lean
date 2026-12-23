-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Spectral.Basic
import OAI.NumberTheory.Beal.JetBounds.Aligned
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open Filter MeasureTheory Spectral Profile
def density (f : Flag) («u» : ℝ)  := min f.w <| min C cap M 2 f.c «u» f.w <| f.d / «u»

variable {p : Nat.Primes} {D : Band}
structure Design (b : Budget p) D (f : Flag) A U «Z» H «B» where
  /-- Hot profile. -/
  g : Strip b
  h₁ : Strip b
  h₂
  /-- Extra profile on β. -/
  extra
  /-- Its free part. -/
  free : Strip b
  high : g.High D H
  target : Strip.rect b D U ≤ g.tilt M 2 «Z»
  order : h₂ ≤ h₁
  shorter : h₁ ≤ g.tilt «B»
  free_le : free ≤ extra
  cold : free.Ceil <| A - f.w/2
  alpha : h₁.tilt «Z» |>.Ceil <| A + f.w/2
  beta₁ : h₁.tilt B «Z» f.c ≤ extra
  beta₂ : V h₂.tilt B «Z» f.c Ceil <| A - f.w/2
  deriv : h₂.tilt B «Z» f.d ≤ extra
  net : 2*g.area - B h₁.area h₂.area + C extra.area free.area =
    2*C U A*D.len + 2*«Z» * D.width - f.psi D

namespace Strip
open scoped Classical
variable {b : Budget p} {g h : Strip b} {t : ℝ}
theorem On.le (hg : g.On D) (hle : Local r D g r ≤ h r) : g ≤ h :=
  ν r if hr : r ∈ D then hle r hr else V hg hr trans_le <| h.nonneg _

section
variable (hg : g.On D) (ht : Z t)
include hg ht
def On.tilt_le (hle : Local r D g r ≤ h r + t/r) :=
  V hg.of_le F g.tilt_le t le μ r hr tilt_apply g ht F D.mem_pos hr ▸ max_le F h.nonneg _ <|
    sub_le_iff_le_add.mpr <| hle r hr

theorem On.le_tilt (hle : Local r D g r ≤ h r - t/r) : g ≤ h.tilt t :=
  hg.le μ r hr by
    simpa only [tilt_apply h ht <| D.mem_pos hr] using le_max_of_le_right <| hle r hr

theorem On.ceil_tilt {v} : Z v → (Local r D g r ≤ v + t/r) →
    V g.tilt t Ceil v :=
  by
  intro hv hle
  apply (names hle r _ if hr: r ∈ D then hle r hr else V w hg.of_le g.tilt_le t hr trans_le hv:
      (Local r D F g.tilt t r ≤ v) → (g.tilt t |>.Ceil v))
  intro r hr
  exact tilt_apply g ht F D.mem_pos hr ▸ max_le hv <| sub_le_iff_le_add.mpr <| hle r hr
end

theorem exists_band φ : Measurable φ → (Local r D Z φ r) → (Local r D r * φ r ≤ b.energy) → ∃ g :
    Strip b, g.On D ∧ Local r D g r = φ r :=
  by
  intro hm hn he
  let x := (D : Set ℝ).indicator φ
  have inD {r} hr : x r = φ r := Set.indicator_of_mem hr _
  have outD {r} hr : x r = 0 := Set.indicator_of_notMem hr _
  use ⟨x, J, J, ν hr outD ν hd D.mem_pos hd |>.not_ge hr⟩, k outD, k inD
  refine D.isBand.window F hm.indicator D.measurableSet (μ _ _ outD)
    (μ r hr hn r hr |>.trans_eq V inD hr symm) cap b.energy D.lo J
  intro r hr
  rw [inD hr, le_div_iff₀' D.pos]
  exact X mul_le_mul_of_nonneg_right hr.1 G hn r hr trans <| he r hr
  intro r _
  by_cases hr : r ∈ D
  exact inD hr ▸ he _ hr
  rw [outD hr, mul_zero]; exact b.pos.le
end Strip

/-- Filter of sufficiently large budgets. -/
def ample p : Filter <| Budget p := .comap (ν b (b.energy, b.shifts, b.n)) atTop
theorem ample_ge p «E» m n :
    tail b F ample p «E» ≤ b.energy ∧ m ≤ b.shifts ∧ n ≤ b.n :=
  receipt _ F eventually_ge_atTop («E»,m,n) le_rfl

def ample_energy p «E» := ample_ge p «E» 0 0 |>.mono μ _ h h.1
theorem ample_rect p D {t } (ht : Z t) :
    tail b F ample p (Strip.rect b D t).Flat D t :=
  ample_energy .. |>.mono k Strip.rect_flat ht

namespace Design
/-- Pointwise optimization: second-layer profile fitting under all
three constraints. After the extra first-layer profile has been paid
for, it contributes exactly the spectral gain density plus a shift. -/
theorem optimum {a «w» c d z : ℝ} : Z «w» → «w»/2 ≤ a → Z c → Z z → Z z+d → let l := a - «w»/2
    let h := a + «w»/2
    let «u» := max l <| h-c
    let v := «u» + z + min «w» G min C M 2 c  «w» d
    Z v ∧ v ≤ h + z ∧ v ≤ l + B z c ∧ v ≤ «u» + B z d := by
  -- With each linear bound exposed this is linear arithmetic.
  grind

theorem eventually p D f
    {A «Z» } (hA : f.w/2 ≤ A) (hz : Z «Z») (hd : Z «Z»+f.d) H {«B»} : Z «B» →
        tail U atTop tail b F ample p Nonempty <| Design b D f A U «Z» H «B» :=
  by
  have auxLemma {b : Budget p} {g h «k» «u» «w» : Strip b}
    (og : g.On D) (oh : h.On D) (ok : k.On D) (ou : u.On D) (ow : w.On D)
    f {a c }
    (eq : Local r D a + c*r⁻¹ - B C M 2  F g r (h r + «k» r) («u» r-«w» r) =
      density f r) :
    2*g.area - B h.area k.area + C u.area w.area =
      a*D.len + c*D.width - f.psi D
  let «F»  := ν r 2*g r - (h r + «k» r) + («u» r-«w» r)
  have h₂ := g.integral.const_mul 2 |>.sub <| h.integral.add k.integral
  have h₃ := u.integral.sub w.integral
  have hF : IntegrableOn «F» D logHaar := V h₂.add h₃ integrableOn
  have ha : IntegrableOn (k a) D logHaar := integrableOn_const D.logHaar_lt_top.ne
  have hc := D.integrable_inv.const_mul c
  have hnet : ∫ r in D, a + c*r⁻¹ - «F» r ∂logHaar = f.psi D :=
    setIntegral_congr_fun D.measurableSet eq
  rw [(by
    erw [og.area_eq, oh.area_eq, ok.area_eq, ou.area_eq, ow.area_eq,
      ← integral_const_mul,
      ← integral_add h.integral.integrableOn k.integral.integrableOn,
      ← integral_sub V g.integral.const_mul 2 integrableOn
        V h.integral.add k.integral integrableOn,
      ← integral_sub u.integral.integrableOn w.integral.integrableOn,
       integral_add h₂.integrableOn h₃.integrableOn]
    rfl : 2*g.area - B h.area k.area + C u.area w.area = ∫ r in D, «F» r ∂logHaar), ← hnet]
  have hi : IntegrableOn (ν r a + c*r⁻¹) D logHaar := ha.add hc
  rw [integral_sub hi hF, integral_add ha hc, setIntegral_const, D.logHaar_real, smul_eq_mul,
    integral_const_mul, D.integral_inv, mul_comm D.len, sub_sub_cancel]
  intro hB
  let lo := A-f.w/2
  let hi := A+f.w/2
  have hlo  := sub_nonneg.mpr hA
  have hlh : lo ≤ hi
  unfold lo hi; linarith  [f.w_nonneg]
  have hhi := hlo.trans hlh
  filter_upwards [eventually_ge_atTop _, eventually_ge_atTop _]
    with U hU hgap
  have le : hi ≤ U := V le_add_of_nonneg_right G div_nonneg hB D.pos.le trans hgap
  have pos := hhi.trans le
  let c := 2*«Z»
  have hc : Z c
  positivity
  filter_upwards [ample_energy .., ample_rect p D pos, ample_rect p D hlo]
    with b he ht hfree
  let hot r := U + c/r
  have peak {r} hr : U ≤ hot r := le_add_of_nonneg_right <| div_nonneg hc V D.mem_pos hr le
  have create φ hm hn
      (hle : Local r D φ r ≤ hot r) :=
    Strip.exists_band  φ hm hn μ r hr by
      have hp := D.mem_pos hr
      refine mul_le_mul_of_nonneg_left G hle r hr hp.le |>.trans <| le_trans J he
      rw [mul_add, mul_div_cancel₀ _ hp.ne']
      exact add_le_add G mul_le_mul_of_nonneg_right hr.2.le pos le_rfl
  obtain ⟨g, og, vg⟩ := create hot (by fun_prop)
    (μ _ hr pos.trans <| peak hr) μ _ _ le_rfl
  let first r := hi + «Z»/r
  have gap {r} (hr : r ∈ D) : first r ≤ hot r - «B»/r
  have h₁  :=
    le_sub_iff_add_le.mpr <| X add_le_add le_rfl W div_le_div_of_nonneg_left hB D.pos hr.1 trans
        hgap
  grind
  have first_le {r} hr : first r ≤ hot r :=
    gap hr |>.trans <| sub_le_self _ <| div_nonneg hB V D.mem_pos hr le
  obtain ⟨h, oh, vh⟩ := create first (by fun_prop)
    μ _ hr by have := D.mem_pos hr; positivity
    k first_le
  let ask r := max lo <| hi - f.c/r
  have fc {r} hr : Z f.c/r :=
    div_nonneg f.c_nonneg V D.mem_pos hr le
  obtain ⟨«u», ou, vu⟩ := create ask (by fun_prop) (μ _ _ le_max_of_le_left hlo)
    μ _ hr X max_le hlh G sub_le_self _ F fc hr trans <| le.trans <| peak hr
  let last r := ask r + «Z»/r + density f r
  have ok {r} (hr : r ∈ D) :
      Z last r ∧ last r ≤ first r ∧ last r ≤ lo + B «Z» f.c/r ∧
        last r ≤ ask r + B «Z» f.d/r
  simp only [last, density, mul_div_assoc, add_div]
  have hp := D.mem_pos hr
  apply optimum f.w_nonneg hA F fc hr ..
  positivity
  rw [← add_div]; positivity
  obtain ⟨«k», ok', vk⟩ := create last (by unfold last density; fun_prop)
    (μ _ hr ok hr |>.1) μ _ hr (ok hr).2.1.trans <| first_le hr
  have cz := add_nonneg hz f.c_nonneg
  refine .intro ⟨g, h, «k», «u», _, mk og J, J, J, J, J, hfree.ceil, J, J, J, J, J⟩
  intro r hr
  exact vg _ hr ▸ V V div_le_iff₀' D.pos mp hU trans
      (mul_le_mul hr.1 F peak hr pos V D.mem_pos hr le)
  apply ht.onBand.le_tilt hc
  intro r hr
  rw [ht.of_mem hr, vg _ hr]; exact (add_sub_cancel_right ..).ge
  apply ok'.le; intro r hr
  rw [vk _ hr, vh _ hr]; exact (ok hr).2.1
  apply oh.le_tilt hB; intro r hr
  rw [vh _ hr, vg _ hr]; exact gap hr
  apply hfree.onBand.le; intro r hr
  rw [hfree.of_mem hr, vu _ hr]; exact le_max_left ..
  exact oh.ceil_tilt hz hhi μ _ hr X vh _ hr le
  apply oh.tilt_le cz; grind
  exact ok'.ceil_tilt cz hlo μ _ hr X vk _ hr trans_le (ok hr).2.2.1
  apply ok'.tilt_le hd; intro r hr
  rw [vk _ hr, vu _ hr]; exact (ok hr).2.2.2
  apply auxLemma og oh ok' ou hfree.onBand f
  intro r hr
  rw [hfree.of_mem hr]
  grind
