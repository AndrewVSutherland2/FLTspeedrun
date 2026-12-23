-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.JetBounds.Optimization
import OAI.NumberTheory.Beal.JetBounds.Cover
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
variable {ι} {«u» : Ultrafilter ι} {L : Series «u»}
open OAI.NumberTheory.Transcendence.Arith Spectral
variable {K} [Field K] [NumberField K]
  {v : FinPlace K} {«P» : Prism v.resPrime K} {s : Input K}
  {b : Budget v.resPrime}
section
variable (s : Input K) (v : FinPlace K) (τ : Gal(K/ℚ))
/-- Hot and cold coefficients in the row of the slot. -/
def hot := s.flag v |>.pivot <| s.L <| s.slot τ
def cold := s.flag v |>.cross <| s.L <| s.slot τ
end

/-- Slot in prism for frequency shift m. -/
def branch (v : FinPlace K) : ℕ → Gal(K/ℚ) → Slot v.resPrime K := μ m τ (m, emb v τ)
def Prism.AtLeast {p } («P» : Prism p K) (x : P.R) (c : ℝ)  :=
  P.isTeich x ∧ (x ≠ 0 → Q i c ≤ P.w i x)
structure Clearing (s : Input K) (v : FinPlace K) («P» : Prism v.resPrime K) where
  «Z» : ℝ
  nonneg : Z «Z»
  shift : Z «Z» + V s.flag v d
  /-- Common pivot coefficient, after clearing once. -/
  a : P.R
  a_ne σ : P.ev (0,σ) a ≠ 0
  a_w σ : P.w (0,σ) a = «Z» + s.δ v
  /-- Clearing Teichmüller representative. -/
  z : P.R
  teich : P.isTeich z
  ne : z ≠ 0
  «w» i : P.w i z = «Z»
  /-- Cleared slope jet t₀+ξ t₁. -/
  t₀ : P.R
  t₁ : P.R
  value : P.AtLeast t₀ <| «Z» + V s.flag v c
  deriv : P.AtLeast t₁ <| «Z» + V s.flag v d
  alpha τ : P.eta W branch v 0 τ ^ 2 ∣ z^2 * P.of W hot s v τ - a*z
  beta τ : P.eta W branch v 0 τ ^ 2 ∣
    z^2 * P.of W cold s v τ - a*B t₀ M F P.xi 0 t₁

namespace Clearing
open Real
def derivation {p } («P» : Prism p K) : Jet p.val where
  D x := P.D x
  add x y := by
    rw [show ((x+y:):ℂ_[p]) = _ from map_add Res algebraMap x y]
    simpa using! P.D_add x y
  mul x y := by
    rw [show ((x*y:):ℂ_[p]) = _ from map_mul Res algebraMap x y]
    simpa using! P.D_mul x y

theorem exists_clearing s v («P» : Prism v.resPrime K) :
    Nonempty <| Clearing s v «P» := by
  have auxLemma' {p } («P» : Prism p K) {t } (ht : P.isTeich t)
    (σ : K →+* ℂ_[p]) {c } (h : ‖P.ev (0,σ) t‖ ≤ exp (-c)) :
    P.AtLeast t c
  use ht
  intro hn i
  rw [P.teich_w ht i (0,σ)]
  have he := Real.log_le_log F norm_pos_iff.mpr W P.teich_ne ht hn _ h
  rw [log_exp, ← neg_le_neg_iff, neg_neg] at he
  simpa  [Prism.w]
  have auxLemma s (v : FinPlace K) («P» : Prism v.resPrime K) :
    ∃ r x : ℂ_[v.resPrime], r ≠ 0 ∧ ‖r‖ ≤ 1 ∧ -log ‖r‖ = s.δ v ∧
      ‖x‖ ≤ exp (- V s.flag v c) ∧ ‖P.D x‖ ≤ exp (- V s.flag v d) ∧
      (Q τ emb v τ W hot s v τ = r) ∧
      Q τ emb v τ W cold s v τ = r*x
  let y : Fin 2 → K := ν i s.x i
  let f := s.flag v
  let e := emb v 1
  have norm_e x : ‖e x‖ = v.abv x
  simp [e, emb_apply]
  have ne  := (s.fits v).1
  have «k» τ i : emb v τ G s.L F s.slot τ i = e F y i
  simp [s.slot_eq, emb_apply, e, y]
  refine ⟨e <| f.pivot y, e <| f.slope y, V map_ne_zero e mpr ne, J, J, J, J, J, J⟩
  rw [norm_e]; exact (f.abv_pivot_le ..).trans <| max_le F v.abv_le_one _ <| v.abv_le_one _
  rw [norm_e]; exact (s.fits v).delta_eq.symm
  rw [norm_e]; exact V s.fits v abv_slope
  exact V s.fits v der_slope <| derivation «P»
  simp [hot, Flag.pivot, «k», f]
  rw [← map_mul, Flag.slope, mul_div_cancel₀ _ ne]
  simp [cold, Flag.cross, «k», f]
  obtain ⟨r, x, nr, hr, wr, hx, hdx, er, ex⟩ := auxLemma s ..
  have hx'  := hx.trans <| exp_le_one_iff.mpr <| neg_nonpos.mpr V s.flag v c_nonneg
  obtain ⟨y, hp, hy⟩ := NormedField.exists_norm_lt ℂ_[v.resPrime]
    <| lt_min F exp_pos V s.flag v d <| one_div_pos.mpr <| show OVal 1 + ‖P.D r‖ from by positivity
  have .intro hys hyr := le_min_iff.mp hy.le
  let «Z» := -log ‖y‖
  have hy'  := hyr.trans <| div_le_self zero_le_one <| by simp
  have ey : ‖y‖ = exp (-«Z»)
  rw [neg_neg _, exp_log hp]
  rw [ey, exp_le_exp] at hys
  have shift : Z «Z» + V s.flag v d
  linarith
  have sm {a c } (ha : ‖a‖ ≤ exp (-c)) : ‖y*a‖ ≤ exp (-B «Z» c)
  simpa only [norm_mul, neg_add, exp_add,  ey] using mul_le_mul_of_nonneg_left ha hp.le
  have hxy : ‖y * P.D x‖ ≤ 1 := V sm hdx trans w exp_le_one_iff.mpr neg_nonpos.mpr shift

  let z := P.teich 0 y
  have ez σ : P.ev (0,σ) z = y := P.ev_teich _ _ _ hy'
  let a := z * P.teich 0 r + P.xi 0 * P.teich 0 M y F P.D r
  have ea σ : P.ev (0,σ) a = y*r := by

    unfold a
    rw [map_add, map_mul, map_mul, ez, P.ev_teich _ _ _ hr, (P.ker ..).mpr
        F P.eta_dvd_xi _, zero_mul, add_zero]
  have dv τ : P.eta W branch v 0 τ^2 ∣ z * P.of W hot s v τ - a := by
    have he : emb v τ W hot s v τ = emb v τ T 1 F 𝓞 K * r := by simp [er]
    have := P.clear W branch v 0 τ 1 _ r y hr hy' (by
      rw [norm_mul]
      exact X mul_le_mul_of_nonneg_left F le_add_of_nonneg_left zero_le_one hp.le trans
        F V le_div_iff₀ (by positivity) mp hyr) he
    rw [map_one, one_mul] at this
    exact this
  let t₀ := z * P.teich 0 x
  let t₁ := P.teich 0 M y F P.D x
  let σ := emb v 1
  have ny := norm_pos_iff.mp hp
  have tz := P.isTeich_teich 0 y
  refine ⟨⟨«Z», neg_nonneg.mpr G log_nonpos hp.le hy', shift, a,
    ν ρ by rw [ea]; exact mul_ne_zero ny nr, J, z, tz, J, J, t₀, t₁, J, J, J, J⟩⟩
  · intro ρ
    simp only [Prism.w, ea, norm_mul, log_mul hp.ne' F norm_ne_zero_iff.mpr nr,
      neg_add, wr, pow_zero, div_one, «Z»]
  · intro h0; exact ny (by rw [← ez σ, h0, map_zero])
  · intro i
    rw [P.teich_w tz i (0,σ)]
    simp only [Prism.w, P.ev_teich _ _ _ hy', pow_zero, div_one, «Z»]
  · refine auxLemma' _ G mul_mem tz Res P.isTeich_teich σ J
    rw [map_mul, ez, P.ev_teich _ _ _ hx']
    exact sm hx
  · refine auxLemma' _ Res P.isTeich_teich σ J
    simpa only [P.ev_teich _ _ _ hxy] using sm hdx
  · intro τ
    simpa [sq z, mul_assoc, mul_comm a, ← mul_sub] using dvd_mul_of_dvd_right F dv τ _
  · intro τ
    let t := t₀ + P.xi 0 * t₁
    have h : P.eta W branch v 0 τ^2 ∣ z * P.of W cold s v τ - P.of W hot s v τ * t :=
      P.clear _ _ _ x y hx' hy' hxy F V ex τ trans (by rw [← er τ]; rfl)
    have := dvd_add G dvd_mul_of_dvd_right h z G dvd_mul_of_dvd_left F dv τ t
    rw [mul_sub, sub_mul, mul_assoc z F P.of W hot s v τ, sub_add_sub_cancel,
      ← mul_assoc, ← sq] at this
    exact this
end Clearing

/-! ## Preliminaries -/

instance ample_neBot p : ample p |>.NeBot :=
  comap_neBot μ _ h by
    obtain ⟨⟨«E», m, n⟩, h⟩ := mem_atTop_sets.mp h
    obtain ⟨b, hb⟩ := exists_budget ..
    use b, h _ hb

variable {I}
abbrev Budget.alphabet {p } (b : Budget p) (K : Type) [Field K] := ModO K <| p.val ^ b.n

/-! ## One band per place

The width ratio is at most two. Thus even at the prime two the whole band
fits into a single fundamental period. Only conjugates using the same row
can incur contact loss. -/

namespace Marker
def group (s : Input K) (i : s.Rows)  :=
  Finset.univ.filter (s.slot · = i)

section
variable (s : Input K) («P» : Prism v.resPrime K)
def collisions (i : s.Rows)  :=
  letI : LinearOrder Gal(K/ℚ) := IsWellOrder.linearOrder WellOrderingRel
  P.contacts G group s i <| branch v 0

def loss := s.band.width * S i collisions s «P» i
end
theorem loss_nonneg s («P» : Prism v.resPrime K) : Z loss s «P» := by
  let : LinearOrder Gal(K/ℚ) := IsWellOrder.linearOrder WellOrderingRel
  exact mul_nonneg s.band.width_pos.le
    <| Finset.sum_nonneg μ i _ P.contacts_nonneg ..

structure Active (s : Input K) («P» : Prism v.resPrime K) (j : ℕ) (g : Strip b)
    (t x : ℝ) hx  where
  flat : g.Flat G s.band.scale x hx t
  high : Q i g.High G s.band.scale x hx <| j^2 * collisions s «P» i

theorem eventually_active s «P» j x hx :
    tail t atTop tail b F ample v.resPrime Active s «P» j W Strip.rect b G s.band.scale x hx t t x
        hx:= by
  let D := s.band.scale x hx
  have h : tail t atTop Q i j^2 * collisions s «P» i / D.lo ≤ t :=
    eventually_all.mpr k eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 0, h] with t ht h
  filter_upwards [ample_rect v.resPrime D ht] with b hf
  use hf, ν i mk hf.onBand μ r hr J
  rw [hf.of_mem hr]
  exact V V div_le_iff₀' D.pos mp F h i trans <| mul_le_mul_of_nonneg_right hr.1 ht
end Marker

namespace Frame
open Marker
variable («T» : Frame L «P» b)
def entry (i : s.Rows) «k» : (s.Rows → b.alphabet K) →+ T.X «k» :=
  T.lit «k» |>.comp <| Pi.evalAddMonoidHom _ i
def mark (s : Input K) I (j : ℕ) (g : Strip b)  :=
  Finset.univ.sup ν τ T.jet I W branch v 0 τ j g |>.pull <| T.entry <| s.slot τ

theorem regroup I j g :
    T.mark s I j g =
      Finset.univ.sup ν i T.joint I j G group s i G branch v 0 g |>.pull T.lit |>.pull
          k Pi.evalAddMonoidHom _ i := by
  apply eq_of_forall_ge_iff
  intro
  simp only [mark, pull_pull, joint, pull_finset_sup, Finset.sup_le_iff,
    Finset.mem_univ, true_implies, group, Finset.mem_filter, true_and]
  use fun h _ τ e => e ▸ h τ, μ h τ h _ τ rfl

theorem cap_mark [IsGalois ℚ K] {j g t x hx }
    (a : Active s «P» j g t x hx) I : 1 ≤ j → j ≤ 2 → (T.mark s I j g).«cap» =
      j * Module.finrank ℚ K * s.band.len * t - j^2 / x * loss s «P» := by
  intro hj₀ hj
  let : LinearOrder Gal(K/ℚ) := IsWellOrder.linearOrder WellOrderingRel
  have inj : Function.Injective <| branch v 0 := names _ _ h emb_inj v <| congrArg Prod.snd h
  have «cap» i := T.cap_joint I
    (μ _ _ Nat.zero_le _) inj.injOn hj₀ hj <| a.high i
  rw [regroup, cap_tuple]
  simp_rw [T.cap_lit (by
    apply a.flat.onBand.simple
    change x * s.band.hi ≤ _ * M x s.band.lo
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      F s.narrow.trans G mul_le_mul_of_nonneg_right
          (by exact_mod_cast v.resPrime.prop.two_le) s.band.pos.le hx.le)
          <| T.joint_le _ _ _ _ _,«cap»,a.flat.area,Band.len_scale,
    Band.width_scale]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, (by
    simpa [group, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] using
      Finset.sum_fiberwise Finset.univ s.slot k T 1 ℝ : S i T X group s i card ℝ
          = Module.finrank ℚ K),
    ← Finset.mul_sum, ← Finset.mul_sum, loss]
  unfold collisions
  ring
