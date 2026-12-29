module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Width.Laws
public import OAI.NumberTheory.Beal.WindowPrice.Recession
public import OAI.NumberTheory.Beal.Segre.Twin
import OAI.NumberTheory.Beal.Width.Step
import OAI.NumberTheory.Beal.Angle.Small
import OAI.NumberTheory.Beal.Rate.Tactic
import OAI.NumberTheory.Beal.Packet.Bounds
import OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice
variable {K : Type} [Field K] [NumberField K]
namespace Setup
variable {D : ℕ} (P : Setup K D)
def solo := P.packet (fun _ : Unit => P.S.leaf)
def reshape : P.solo.Assign ≃ (Bool × Fin P.S.d → Res P.aux) where
  toFun x i := x () i.1 i.2
  invFun y _ b j := y (b,j)
  left_inv _ := rfl
  right_inv _ := rfl

theorem reshape_iso : P.solo.env.IsIso (Segre.env P.angle P.S.d (Res P.aux)) P.reshape :=
  fun _ _ _ => ⟨fun h i hi => congrFun (h () i.1 hi) i.2, fun h _ b hb =>
    funext fun j => h (b,j) hb⟩

/-- At launch the gate outputs mod the auxiliary place are the pure
convolution coefficients on the reshaped words. -/
theorem launch [Profiles] (C : WindowPrice.System K)
    (sat : ∀ L : ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → Segre.Saturated L.series)
    (t : ℝ) (ht : 0 ≤ t) :
    seg P.angle P.S.d t (Real.log (Nat.card (Res P.aux))) ≤
      C.C.cost (P.solo.taps 1 (fun _ => t)) := by
  refine C.C_transfer'.le (.const _) (.cost _) fun ⟨L, hL⟩ => ?_
  rw [← Asymptotic.const_le (u := L.U), L.const_testPrice]
  refine (sat L hL P.angle P.S.d (Res P.aux) t ht).trans ?_
  rw [← Read.cost_comap (.of_forall fun _ => P.reshape_iso)]
  refine Read.cost_mono (Read.le_iff.mpr fun W x hx => ?_)
  obtain ⟨hx, hp⟩ := P.solo.sees_taps.mp hx
  rw [World.sees_comap (.of_forall fun _ => P.reshape_iso.local), Segre.taps, Segre.sees_outputs]
  refine ⟨hx, hx.map (.of_forall fun _ => P.reshape_iso.local), fun k => ?_⟩
  let j : Fin P.q := ⟨k, k.isLt.trans_le ((Nat.sub_le ..).trans P.S.len.ge)⟩
  exact ((hp () j).send_exact (fun _ => (Res.red P.aux).toAddMonoidHom)).congr
    (.of_forall fun z => funext fun w => by
      simp [Packet.row]
      exact P.launch_red (P.reshape (x z w)) j)
end Setup

variable {q : ℕ} {A : Type} [Fintype A]
/-! ### Reserve and pricing -/

theorem reserve [Profiles] (C : WindowPrice.System K) (P : Packet K q A) (base : Test K P.env)
    (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (hh : ∀ a, h a ≤ H) (m : ℕ) (hm : m ≠ 0) :
    C.C.cost (base + P.taps B h + P.taps B (fun _ => H) m) ≤ C.C.cost (base + P.taps B h) +
      P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m)) := by
  refine C.C_transfer.cost_le_of_ub fun L => ?_
  let c (a : A) := P.angle.cut.J.mass * (H - h a) * (Module.finrank ℚ K * Real.log m)
  have e : P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m))
      = ∑ a, ∑ _i : Fin q, c a := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      c, Angle.cut_J, Angle.mass_mid]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Test.read_add, Test.read_add, e]
  have grow : ((P.taps B (fun _ => H) m).read L).UB ((P.taps B h m).read L)
      (Asymptotic.const L.U (∑ a, ∑ _i : Fin q, c a)) := by
    simp only [Packet.taps, Packet.tap, Test.read_sum, Test.read_tap, map_sum]
    exact Read.ub_finset_sup fun a _ => Read.ub_finset_sup fun i _ =>
      Read.tapMod_grow (c := P.angle.cut) (P.typed_row (B a) i) (hh a) hm
  refine (grow.sup_left _).mono le_rfl (sup_le le_rfl (le_sup_of_le_right ?_))
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨hx, hp⟩ := P.sees_taps.mp hx
  exact P.sees_taps.mpr ⟨hx, fun a i => (hp a i).dvd (dvd_zero _)⟩

/-! ### Slices -/

namespace Slices
open scoped Kronecker
variable {J : Type} [Fintype J]
variable (P : Packet K q (A × J))
def assemble : (∀ j, (P.slice j).Assign) ≃ P.Assign where
  toFun x a := x a.2 a.1
  invFun x j a := x (a,j)
  left_inv _ := rfl
  right_inv _ := rfl

omit [NumberField K] in
theorem iso : (Env.pi fun j => (P.slice j).env).IsIso P.env (assemble P) :=
  fun _ _ _ => ⟨fun h a => h a.2 a.1, fun h j a => h (a,j)⟩

omit [NumberField K] in
theorem proj (j) : (Env.pi fun j => (P.slice j).env).Local (P.slice j).env (fun x => x j) :=
  fun _ _ _ h => h j
theorem markers (s : A → Multiset (Slot K)) (top : ℝ) :
    (P.markers (fun a => s a.1) top).pull (iso P).local =
      ∑ j, ((P.slice j).markers s top).pull (proj P j) := by
  simp only [Packet.markers, Fintype.sum_prod_type_right, Packet.marker,
    map_sum, map_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def, map_sum, Test.win, Test.pull_run]
  rfl

omit [NumberField K] in
theorem taps [DecidableEq J] (B : Matrix A A (𝓞 K)) (h : A → ℝ) (m : ℕ) :
    (P.taps (B ⊗ₖ 1) (fun a => h a.1) m).pull (iso P).local =
      ∑ j, ((P.slice j).taps B h m).pull (proj P j) := by
  simp only [Packet.taps, Fintype.sum_prod_type_right, Packet.tap,
    map_sum, Test.tap, Test.pull_run, Cmd.pull]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun i _ => congrArg (fun t => Test.run (.tap t) (h a))
      (Tap.ext rfl (funext fun x => ?_) rfl)
  simp only [Tap.pull_x, Packet.rowTap, Function.comp_apply, Packet.row,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

theorem price [Profiles] (C : WindowPrice.System K)
    {t : Test K P.env} {s : ∀ j, Test K (P.slice j).env}
    (e : t.pull (iso P).local = ∑ j, (s j).pull (proj P j)) : C.C.cost t = ∑ j, C.C.cost (s j) := by
  rw [← C.C_transfer.cost_iso (iso P) t, e]
  exact C.C_transfer.cost_pi s
end Slices

/-! ### Effective bounds for the family -/

open Real Filter NumberField Module
variable {g : Rate}
/-- We can absorb the two losses by deducting this absolute amount from
the output height in all price lower bounds. -/
private def ρ (g : Rate) := g.r (-2000000)
private theorem gain_bound {a : Angle} (ha : a.η = g.r (-1000000000)) {H : ℝ}
    (hH : 0 ≤ H) (hh : H ≤ g.r 500000) {n : ℕ} (lo : g.r 9000000 ≤ 2 * n)
    (hi : 2 * n ≤ g.r 200000000) (F : Type) [Finite F] [Nonempty F] :
    a.ω * log (Nat.card F) * (2 * n * (H - ρ g)) ≤ gain a n H (log (Nat.card F)) := by
  have h := mul_nonneg a.omega_pos.le
    (log_nonneg (show (1 : ℝ) ≤ Nat.card F by exact_mod_cast Nat.card_pos))
  rw [gain_eq, mul_sub (2 * _)]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) h
  generalize (2 : ℝ) * n = u at *
  have hu := (g.r_pos _).trans_le lo
  have hu' : 0 < √u := by positivity
  have e : loss a u = u * ((22 * a.η + 4 * (a.η * u)) + 2 / √u) := by
    unfold loss
    field_simp
    linear_combination 2 * sq_sqrt hu.le
  rw [e, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hu.le
  rw [ha, ρ]
  have h₀ : g.r 4500000 ≤ √u := le_sqrt_of_sq_le (by
    rw [g.r_pow]
    haveI := g.lower lo
    exact g.rates rfl)
  haveI := g.lower hH
  haveI := g.upper hh
  haveI := g.upper hi
  haveI := g.lower h₀
  exact g.rates rfl

variable {D : ℕ}
section
variable (P : Setup K D) {ε : ℝ} (hs : P.Static g ε)
include hs
omit hs in
private theorem absorb (t w : ℝ) (hw : 2 * finrank ℚ K * w ≤ g.r 600000) :
    t * 2 * finrank ℚ K * w - g.r (-10000) ≤ 2 * finrank ℚ K * w * (t - ρ g) := by
  rw [mul_sub, show t * 2 * (finrank ℚ K : ℝ) * w = 2 * finrank ℚ K * w * t by ring]
  apply sub_le_sub_left
  unfold ρ
  haveI := g.upper hw
  exact g.rates rfl

variable (ha : P.angle.η = g.r (-1000000000))
include ha
private theorem total {H : ℝ} (hH : 0 ≤ H) (hh : H ≤ g.r 500000) :
    P.angle.ω * P.q * (2 * finrank ℚ K * log D * (H - ρ g)) ≤ P.totalGain H := by
  rw [mul_assoc (2 : ℝ) (finrank ℚ K : ℝ), ← P.L.log_sum, Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (gain_bound (n := P.N i) ha hH hh ?_ ?_ (P.L.k i))
  · grind
  · rw [Setup.N, Low.len, Nat.cast_mul]
    haveI := g.lower (show 1 ≤ P.L.m i from P.L.pos i)
    haveI := g.lower hs.q_lo
    exact g.rates rfl
  · rw [Setup.N, Low.len, Nat.cast_mul]
    haveI := g.upper (hs.m_le i)
    haveI := g.upper hs.q_hi
    exact g.rates rfl
end

section
variable [Profiles] (C : WindowPrice.System K)
  (sat : ∀ L : ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → Segre.Saturated L.series)
include sat
private theorem coldStep {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A) :
    C.C.cost r.base + Fintype.card A * P.totalGain r.H ≤ C.C.cost (r.core + r.reserve) := by
  refine C.C_transfer'.le (.add (.cost r.base) (.const _)) (.cost _) fun ⟨L, hL⟩ => ?_
  rw [← Asymptotic.const_le (u := L.U), map_add, L.const_testPrice, L.const_testPrice]
  exact r.step L (sat L hL)

variable (P : Setup K D)
private def solo (n : ℕ) (t : ℝ) := (P.packet (fun _ : Unit => P.leaf n)).taps 1 (fun _ => t)

/-- At full exact-tap depth the reserve is free, so we get
a gain step for solo taps themselves. -/
private theorem solo_gain (n) {t} (ht : 0 ≤ t) :
    C.C.cost (solo P n t) + P.totalGain t ≤ C.C.cost (solo P (n + 1) t) := by
  let r : Run P Unit :=
    ⟨t, ht, fun _ => P.leaf n, 1, isUnit_one, fun _ => t, fun _ => le_rfl,
      fun _ => 0, t, le_rfl⟩
  have h₂ : C.C.cost (r.core + r.reserve) ≤ C.C.cost r.core := by
    simpa [r, Run.core, Run.reserve] using reserve C r.large
      (r.large.markers r.s r.top) r.B r.h r.H r.depth_le (D ^ 2)
      (pow_ne_zero _ (one_pos.trans P.L.gt).ne')
  simpa [Run.base, Run.core, Packet.markers, r] using! (coldStep C sat r).trans h₂

variable {ε : ℝ} (hs : P.Static g ε) (ha : P.angle.η = g.r (-1000000000))
include hs ha
private theorem solo_bound (t) (ht : 0 ≤ t) (hh : t ≤ g.r 500000) (n) :
    P.angle.ω * P.q * (2 * finrank ℚ K * (P.leaf n).width * (t - ρ g)) ≤ C.C.cost (solo P n t) := by
  induction n with
  | zero =>
    have hlog : 0 ≤ log (Nat.card (Res P.aux)) := log_nonneg (by exact_mod_cast Nat.card_pos)
    refine le_trans ?_ ((gain_le_seg _ _ ht hlog).trans (P.launch C sat t ht))
    have hd : (2 : ℝ) * P.S.d = P.q := by exact_mod_cast P.S.len.symm
    refine le_trans ?_ (gain_bound ha ht hh (by
      rw [hd]
      haveI := g.lower hs.q_lo
      exact g.rates rfl)
      (by rw [hd]; haveI := g.upper hs.q_hi; exact g.rates rfl) _)
    have he : 0 < finrank ℚ K := Module.finrank_pos
    rw [hd, P.leaf_zero, P.S.width P.pos, start, mul_div_cancel₀ _ (by positivity),
      Nat.card_eq_fintype_card]
    exact le_of_eq (by ring)
  | succ n ih =>
    refine le_trans ?_ ((add_le_add ih (total P hs ha ht hh)).trans (solo_gain C sat P n ht))
    rw [P.leaf_succ, P.width_expand, ← mul_add, ← add_mul, ← mul_add]

private theorem good : P.family.Good C.C.cost g D ε := by
  have hω := mul_nonneg P.angle.omega_pos.le (Nat.cast_nonneg P.q)
  exact {
    q_lo := hs.q_lo
    q_hi := hs.q_hi
    eta_eq := ha
    dvd_pow := P.L.dvd_delta_pow
    width_zero := hs.width_zero
    width_eq := fun n => (P.width n).trans (by
      rw [Setup.family]; dsimp; rw [P.leaf_zero, P.S.width P.pos])
    shaped := hs.shaped
    tame := hs.tame
    launch := by
      intro n hn t ht hh
      refine (mul_le_mul_of_nonneg_left (absorb t (P.leaf n).width ?_) hω).trans
        (solo_bound C sat P hs ha t ht (hh.trans (g.r_strictMono.monotone (by decide))) n)
      rw [P.width, ← P.S.width P.pos, ← P.leaf_zero]
      haveI := g.upper hs.degree
      haveI := g.upper hs.width_zero
      haveI := g.upper hn
      haveI := g.upper hs.log_le
      exact g.rates rfl
    step := by
      intro A _ _ n B hB s top htop h hh _ _ H
      let r : Run P A := ⟨H, (g.r_pos _).le, fun a => P.leaf (n a), B, hB, h, hh, s, top, htop⟩
      refine (add_le_add le_rfl ?_).trans (coldStep C sat r)
      rw [mul_comm _ (Fintype.card A : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left (absorb H _ (by
        haveI := g.upper hs.degree
        haveI := g.upper hs.log_le
        exact g.rates rfl)) hω).trans
        (total P hs ha r.nonneg le_rfl)
  }
end

/-- Width API from Segre saturation in matching cold labs. -/
public theorem of_saturated [Profiles] (C : WindowPrice.System K)
    (sat : ∀ L : ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → Segre.Saturated L.series) :
    API C.C.cost where
  slice_reserve P s top B h H m := by
    apply Slices.price P C
    simp only [map_add, Slices.markers, Slices.taps, Finset.sum_add_distrib]
    rw [Slices.taps P B (fun _ => H)]
  reserve := reserve C
  eventual D hD ε hε := by
    filter_upwards [exists_setup (K := K) hD hε, Rate.small (by norm_num : (0:ℝ) < 1/10)]
      with g h hs
    obtain ⟨a, ha⟩ := Angle.exists_angle (g.r_pos (-1000000000))
      ((g.r_strictMono.monotone (by decide)).trans hs)
    obtain ⟨P, rfl, hP⟩ := h a
    exact ⟨_, good C sat P hP ha⟩
end OAI.NumberTheory.Beal.Width
