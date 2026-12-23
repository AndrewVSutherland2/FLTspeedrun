-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowPrice.Recession
import OAI.NumberTheory.Beal.Width.Step
import OAI.NumberTheory.Beal.Angle.Small
import OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice
variable {K : Type} [Field K] [NumberField K]
namespace Setup
variable {D} («P» : Setup K D)
def solo := P.packet fun _ : Unit => P.S.leaf
def reshape : P.solo.Assign ≃ (Bool × Fin P.S.d → «Res» P.aux) where
  toFun x i := x () i.1 i.2
  invFun y _ b j := y (b,j)
  left_inv _ := rfl
  right_inv _ := rfl

theorem reshape_iso : P.solo.env.IsIso (Segre.env P.angle ..) P.reshape :=
  names _ _ _ ⟨names h i hi congrFun W h _ i.1 hi i.2, fun h _ b hb =>
    funext ν j h (b,j) hb⟩

/-- At launch the gate outputs mod the auxiliary place are the pure
convolution coefficients on the reshaped words. -/
theorem launch [Profiles] («C» : WindowPrice.System K)
    (sat : ∀ L : ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → Segre.Saturated L.series)
    t : Z t → seg P.angle P.S.d t w Real.log Nat.card F «Res» P.aux ≤
      C.C.cost (P.solo.taps 1 k t) := by
  intro ht
  apply C.C_transfer'.le F .const _ <| .cost _
  rintro ⟨L, hL⟩
  rw [← Asymptotic.const_le , L.const_testPrice]
  apply sat L hL P.angle P.S.d _ t ht |>.trans
  rw [← Read.cost_comap <| .of_forall k P.reshape_iso]
  refine Read.cost_mono <| Read.le_iff.mpr names «W» x hx J
  obtain ⟨hx, hp⟩ := P.solo.sees_taps.mp hx
  rw [World.sees_comap <| .of_forall k P.reshape_iso.local, Segre.taps, Segre.sees_outputs]
  use hx, hx.map <| .of_forall k P.reshape_iso.local
  intro «k»
  let j : Fin P.q := mk «k» k.isLt.trans_le <| Nat.sub_le .. |>.trans P.S.len.ge
  exact (hp () j |>.send_exact k Res.red P.aux |>.toAddMonoidHom).congr
    <| .of_forall ν z funext ν «w» by
      simp [Packet.row]
      exact P.launch_red F P.reshape _ j
end Setup

variable {q A} [Fintype A]
/-! ### Reserve and pricing -/

theorem reserve [Profiles] («C» : WindowPrice.System K) («P» : Packet K q A) base
    «B» h H (hh : Q a h a ≤ H) m : m ≠ 0 → C.C.cost (base + P.taps «B» h + P.taps «B» (k H) m)
        ≤ C.C.cost B base G P.taps «B» h +
      P.angle.ω * q * S a C H F h a * (Module.finrank ℚ K * Real.log m) := by
  intro hm
  apply C.C_transfer.cost_le_of_ub
  intro L
  let c a := P.angle.cut.J.mass * C H F h a * (Module.finrank ℚ K * Real.log m)
  rw [Test.read_add, Test.read_add, (by
    rw [Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      c, Angle.cut_J, Angle.mass_mid]
    apply Finset.sum_congr rfl
    intro _ _
    ring : P.angle.ω * q * S a C H F h a * M Res Module.finrank F Real.log m
      = S a ∑ _i : Fin q, c a)]
  refine (by
    simp only [Packet.taps, Packet.tap, Test.read_sum, Test.read_tap, map_sum]
    exact Read.ub_finset_sup μ a _ Read.ub_finset_sup μ i _ Read.tapMod_grow Res P.typed_row F hh
        a hm: P.taps «B» _ m |>.read L |>.UB
          (P.taps «B» h m |>.read
        L)
      _).sup_left _ |>.mono le_rfl <| sup_le le_rfl <| le_sup_of_le_right J
  intro «W» x hx
  obtain ⟨hx, hp⟩ := P.sees_taps.mp hx
  exact P.sees_taps.mpr mk hx μ a i hp .. |>.dvd <| dvd_zero _

/-! ### Slices -/

namespace Slices
open scoped Kronecker
variable {«J»} [Fintype «J»]
  («P» : Packet K q (A × «J»))
def assemble : (Q j P.slice j |>.Assign) ≃ P.Assign where
  toFun x a := x a.2 a.1
  invFun x j a := x _
  left_inv _ := rfl
  right_inv _ := rfl

omit [NumberField K] in
theorem iso : Env.pi (P.slice · |>.env) |>.IsIso P.env <| assemble «P» :=
  names _ _ _ ⟨μ h a h a.2 a.1, names h j a h _⟩

omit [NumberField K] in
theorem proj j : Env.pi (P.slice · |>.env) |>.«Local» V P.slice j env (· j) :=
  fun _ _ _ h => h j
theorem markers s top :
    (P.markers (s ·.1) top).pull (iso «P»).local =
      S j (P.slice j |>.markers s top).pull Res proj := by
  simp only [Packet.markers, Fintype.sum_prod_type_right, Packet.marker,
    map_sum, map_multiset_sum, Multiset.map_map, Function.comp_def, map_sum, Test.win,
      Test.pull_run]
  rfl

omit [NumberField K] in
theorem taps [DecidableEq «J»] «B» h m :
    (P.taps («B» ⊗ₖ 1) (h ·.1) m).pull (iso «P»).local =
      S j (P.slice j |>.taps «B» h m).pull Res proj := by
  simp only [Packet.taps, Fintype.sum_prod_type_right, Packet.tap,
    map_sum, Test.tap, Test.pull_run, Cmd.pull]
  refine Finset.sum_congr rfl μ j _ Finset.sum_congr rfl μ a _ Finset.sum_congr rfl μ i _ congrArg
      (ν t Test.run ..)
      <| Tap.ext rfl (funext ν x J) rfl
  simp only [Tap.pull_x, Packet.rowTap, Function.comp_apply, Packet.row,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, reduceIte]
  rfl

theorem price [Profiles] («C» : WindowPrice.System K)
    {t } {s : Q j Test ..} : t.pull (iso «P»).local = S j (s j).pull G proj «P» j → C.C.cost t
        = S j C.C.cost F s j :=
  by
  intro e
  rw [← C.C_transfer.cost_iso F iso «P», e]
  exact C.C_transfer.cost_pi s
end Slices

/-! ### Effective bounds for the family -/

open Real Filter NumberField Module
variable {g : Rate}
/-- We can absorb the two losses by deducting this absolute amount from
the output height in all price lower bounds. -/
def ρ (g : Rate) := g.r <| -2000000
theorem gain_bound {a } (ha : a.η = g.r (-1000000000)) {H }
    (hH : Z H) (hh : H ≤ g.r 500000) {n : ℕ} (lo : g.r 9000000 ≤ 2 * n)
    (hi : 2 * n ≤ g.r 200000000) («F» : Type) [Finite «F»] [Nonempty «F»] :
    a.ω * log F Nat.card «F» * M M 2 n C H F ρ g ≤ gain a n H w log Nat.card «F» := by
  rw [gain_eq, mul_sub _]
  refine mul_le_mul_of_nonneg_left G sub_le_sub_left J _ <| mul_nonneg a.omega_pos.le
    <| log_nonneg <| by exact_mod_cast Nat.card_pos
  generalize T 2 ℝ * n = «u» at *
  have hu := g.r_pos _ |>.trans_le lo
  rw [(by
    unfold loss
    field_simp
    linear_combination 2 * sq_sqrt hu.le : loss .. = «u» * (22 * a.η + 4 * a.η * «u» + 2 / √«u»)),
      mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hu.le
  rw [ρ]
  have : g.r 4500000 ≤ √«u»
  apply le_sqrt_of_sq_le
  rates
  rates

variable {D}
local notation "p" => finrank ℚ K
section
variable («P» : Setup K D) {ε} (hs : P.Static g ε)
include hs
omit hs in
theorem absorb t «w» : 2 * p * «w» ≤ g.r 600000 → t * 2 * p * «w» - g.r (-10000) ≤ 2 * p * «w» *
    C t F ρ g :=
  by
  intro hw
  rw [mul_sub, show t * 2 * p * «w» = 2 * p * «w» * t by ring]
  apply sub_le_sub_left
  unfold ρ
  rates

variable (ha : P.angle.η = g.r (-1000000000))
include ha
theorem total {H } : Z H → H ≤ g.r 500000 → P.angle.ω * P.q * M M M 2 p F log D C H F ρ g
    ≤ P.totalGain H :=
  by
  intro hH hh
  rw [mul_assoc 2 _, ← P.L.log_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans _ <| gain_bound  ha hH hh ..
  grind
  simp
  rates [hs.q_lo, show 1 ≤ P.L.m i from P.L.pos i]
  simp
  rates [hs.q_hi, hs.m_le i]
end

section
variable [Profiles] («C» : WindowPrice.System K)
  (sat : ∀ L : ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → Segre.Saturated L.series)
include sat
theorem coldStep {«P» : Setup K D} {A } [Fintype A] [DecidableEq A] (r : Run «P» A) :
    C.C.cost r.base + Fintype.card A * P.totalGain r.H ≤ C.C.cost B r.core r.reserve := by
  apply C.C_transfer'.le G .add F .cost r.base F .const _ <| .cost _
  rintro ⟨L, hL⟩
  rw [← Asymptotic.const_le , map_add, L.const_testPrice, L.const_testPrice]
  exact r.step L <| sat L hL

variable («P» : Setup K D)
def solo n t := (P.packet fun _ : Unit => P.leaf n).taps 1 k t

/-- At full exact-tap depth the reserve is free, so we get
a gain step for solo taps themselves. -/
theorem solo_gain n {t}: Z t → C.C.cost W solo «P» n t + P.totalGain t
    ≤ C.C.cost W solo «P» u n t :=
  by
  intro ht
  let r : Run «P» Unit :=
    .«mk» t ht (k P.leaf n) 1 isUnit_one _ G Function.const _ le_rfl (k 0) t le_rfl
  simpa [Run.base, Run.core, Packet.markers, r] using! coldStep «C» sat r |>.trans (by
    simpa [r, Run.core, Run.reserve] using reserve «C» r.large
      _ r.B r.h r.H r.depth_le _
      <| pow_ne_zero _ V one_pos.trans P.L.gt ne' : C.C.cost _ ≤ C.C.cost r.core)

variable {ε} (hs : P.Static g ε) (ha : P.angle.η = g.r (-1000000000))
include hs ha
theorem solo_bound t (ht : Z t) (hh : t ≤ g.r 500000) n :
    P.angle.ω * P.q * M M M 2 p V P.leaf n width C t F ρ g ≤ C.C.cost W solo «P» n t := by
  induction n with
  | zero =>
    apply le_trans _ <| (gain_le_seg _ _ ht <| log_nonneg <| by exact_mod_cast Nat.card_pos).trans
      <| P.launch «C» sat t ht
    have hd : T 2 ℝ * P.S.d = P.q
    exact_mod_cast P.S.len.symm
    apply le_trans _ <| gain_bound ha ht hh (by rates [hs.q_lo])
      (by rates [hs.q_hi]) _
    have he : OVal p := Module.finrank_pos
    rw [hd, P.leaf_zero, P.S.width P.pos, start, mul_div_cancel₀ _ <| by positivity,
      Nat.card_eq_fintype_card]
    apply le_of_eq
    ring
  | succ n ih =>
    apply le_trans _ <| (add_le_add ih <| total «P» hs ha ht hh).trans <| solo_gain «C» sat «P» n ht
    rw [P.leaf_succ, P.width_expand, ← mul_add, ← add_mul,  mul_add]

theorem good : P.family.Good C.C.cost g D ε := by
  have hω := mul_nonneg P.angle.omega_pos.le <| Nat.cast_nonneg P.q
  exact .«mk» hs.q_lo hs.q_hi ha P.L.dvd_delta_pow hs.width_zero ν n P.width n |>.trans <| by
        rw [Setup.family]; dsimp; rw [P.leaf_zero, P.S.width P.pos] hs.shaped hs.tame (by
        intro n hn t ht hh
        refine mul_le_mul_of_nonneg_left W absorb t V P.leaf n width J hω |>.trans
        <| solo_bound «C» sat «P» hs ha t ht w hh.trans g.r_strictMono.monotone (by decide) n
        rw [P.width, ← P.S.width P.pos, ← P.leaf_zero]
        rates [hs.width_zero, hs.log_le, hs.degree]) <| by
        intro A _ _ n «B» hB s top htop h hh _ _ H
        let r : Run .. := .«mk» H V g.r_pos _ le (P.leaf <| n ·) «B» hB h hh s top htop
        refine add_le_add le_rfl J |>.trans <| coldStep «C» sat r
        rw [mul_comm _ T F Fintype.card A ℝ, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ <| Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_left (absorb H _ <| by rates [hs.degree, hs.log_le]) hω |>.trans
        <| total «P» hs ha r.nonneg le_rfl
end

/-- Width API from Segre saturation in matching cold labs. -/
theorem of_saturated [Profiles] («C» : WindowPrice.System K)
    (sat : ∀ L : ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → Segre.Saturated L.series) :
    API C.C.cost where
  slice_reserve «P» s top «B» h H m := by
    apply Slices.price ..
    simp only [map_add, Slices.markers, Slices.taps, Finset.sum_add_distrib]
    rw [Slices.taps «P» «B» k H]
  reserve := reserve «C»
  eventual D hD ε hε := by
    filter_upwards [exists_setup (K := K) hD hε, Rate.small (by norm_num : T 0 ℝ < 1/10)]
      with g h hs
    obtain ⟨a, ha⟩ := Angle.exists_angle (g.r_pos <| -1000000000)
      <| (g.r_strictMono.monotone <| by decide).trans hs
    obtain ⟨«P», rfl, hP⟩ := h a
    exact mk _ good «C» sat «P» hP ha
