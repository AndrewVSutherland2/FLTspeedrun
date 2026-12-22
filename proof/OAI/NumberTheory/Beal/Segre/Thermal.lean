module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Degree.Rear
public import OAI.NumberTheory.Beal.Profile.Definitions
public import OAI.NumberTheory.Beal.Profile.ProductBinary
public import OAI.NumberTheory.Beal.Segre.Twin

import OAI.NumberTheory.Beal.Degree.LegSum
import OAI.NumberTheory.Beal.ProbeCalculus.ProbeShift
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.ScaledModel.Rate
import OAI.NumberTheory.Beal.Segre.Content
import OAI.NumberTheory.Beal.Segre.Grid
import OAI.NumberTheory.Beal.Segre.Labels

noncomputable section

namespace OAI.NumberTheory.Beal.Segre

section

open Profile Real

variable (g : Angle) {q k t : ℝ}

private lemma length_loss (hq : 2 ≤ q) : log ((1+g.η)/(1-g.η)) ≤ 6*g.η * log q := by
  have lq : 1/2 ≤ log q := calc
    _ = 1 - (2:ℝ)⁻¹ := by norm_num
    _ ≤ log 2 := one_sub_inv_le_log_of_pos (by norm_num)
    _ ≤ _ := log_le_log (by norm_num) hq
  have hp := g.pos
  have hm : 0 < 1 - g.η := sub_pos.mpr (g.small.trans_lt (by norm_num))
  calc
    _ ≤ (1+g.η)/(1-g.η) - 1 := log_le_sub_one_of_pos (div_pos (by positivity) hm)
    _ ≤ 6*g.η * (1/2) := by
      -- Cancel the common factor η after clearing the denominator.
      rw [sub_le_iff_le_add, div_le_iff₀ hm, add_mul, one_mul, ← sub_le_iff_le_add,
        sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left, ← two_mul,
        mul_right_comm 6, mul_right_comm _ g.η]
      apply mul_le_mul_of_nonneg_right _ hp.le
      exact le_trans (b := 6 * (1/2) * (1 - 1/10)) (by norm_num)
        (mul_le_mul_of_nonneg_left (sub_le_sub_left g.small _) (by norm_num))
    _ ≤ _ := mul_le_mul_of_nonneg_left lq (by positivity)

public lemma periods (hq : 2 ≤ q) (hk : 0 < k) (ht : 0 ≤ t) :
    ∃ D E : Band,
      Covers q E ∧ E.len = log q ∧
      (1 - 6*g.η) * log q ≤ D.len ∧
      (∀ r, 0 < r → r * (D.up 0 t r - 0) ≤ k) ∧
      ∀ b : Bool, EnergyLe (g.side b) (g.side (!b)) g.wide
        (E.up 0 (3*t)) (fun _ => 0) (D.up 0 t) := by
  have hq1 : 1 < q := one_lt_two.trans_le hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  let c := (1-g.η)/2
  let d := (1+g.η)/2
  -- For η ≤ 1/10 the interval [c, d] fits inside one multiplicative period.
  have hc3 : 1/3 ≤ c :=
    le_trans (b := (1 - 1/10)/2) (by norm_num)
      (div_le_div_of_nonneg_right (sub_le_sub_left g.small _) two_pos.le)
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) hc3
  have hd : 0 < d := half_pos (add_pos zero_lt_one g.pos)
  have hd' : d < (1/3)*2 :=
    lt_of_le_of_lt
      (div_le_div_of_nonneg_right (add_le_add le_rfl g.small) two_pos.le) (by norm_num)
  have hcd : d < c*q := hd'.trans_le (mul_le_mul hc3 hq two_pos.le hc.le)
  let a := k/(t+1)
  have ha : 0 < a := div_pos hk (add_pos_of_nonneg_of_pos ht zero_lt_one)
  let E : Band := ⟨d*a/q, d*a, by positivity, div_lt_self (mul_pos hd ha) hq1⟩
  let D : Band :=
    ⟨E.lo/c, a, div_pos E.pos hc, (div_lt_iff₀ hc).mpr <|
      (div_lt_iff₀ hq0).mpr (by
        rw [mul_assoc, mul_comm a]
        exact mul_lt_mul_of_pos_right hcd ha)⟩
  refine ⟨D,E,E.covers hq1 (mul_div_cancel₀ _ hq0.ne').le,?_,?_,?_,?_⟩
  · exact congrArg log (div_div_cancel₀ (mul_pos hd ha).ne')
  · -- The common scale a cancels, leaving only the radial distortion d/c.
    have hratio : D.hi/D.lo = q/(d/c) := by
      change a / (d*a/q/c) = q/(d/c)
      rw [div_div_eq_mul_div, div_div_eq_mul_div, mul_assoc, mul_comm d a,
        mul_div_mul_left _ _ ha.ne', mul_comm c q, ← div_div_eq_mul_div]
    rw [Band.len, hratio, log_div hq0.ne' (div_pos hd hc).ne']
    unfold d c
    rw [div_div_div_cancel_right₀ (show (2:ℝ) ≠ 0 by norm_num)]
    rw [sub_mul, one_mul]
    exact sub_le_sub_left (length_loss g hq) _
  · intro r hr
    rw [sub_zero]
    by_cases h : r ∈ D
    · rw [D.up_of_mem _ _ h, max_eq_right ht]
      exact (mul_le_mul_of_nonneg_left (lt_add_one t).le hr.le).trans
        ((lt_div_iff₀ (add_pos_of_nonneg_of_pos ht zero_lt_one)).mp h.2).le
    · simpa [D.up_of_notMem _ _ h] using hk.le
  · intro b x hx y hy z hz r₁ r₂ r h₁ _ hr hadd hs
    rw [mul_zero, add_zero]
    by_cases h : r ∈ D
    · have hrad : r₁ ∈ Set.Icc (c*r) (d*r) := by
        cases b
        · exact (g.radii_wide hx hy hz hr.le hadd hs).1
        · exact (g.radii_wide hy hx hz hr.le
            ((add_comm r₂ r₁).trans hadd) ((add_comm ..).trans hs)).2
      have he : r₁ ∈ E :=
        ⟨((div_le_iff₀' hc).mp h.1).trans hrad.1,
         hrad.2.trans_lt (mul_lt_mul_of_pos_left h.2 hd)⟩
      rw [D.up_of_mem _ _ h, E.up_of_mem _ _ he, max_eq_right ht,
        max_eq_right (by positivity), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ ht
      rw [← div_le_iff₀ (by norm_num : (0:ℝ) < 3), ← one_div_mul_eq_div]
      exact (mul_le_mul_of_nonneg_right hc3 hr.le).trans hrad.1
    · rw [D.up_of_notMem _ _ h, mul_zero]
      rcases h₁.eq_or_lt with e | h₁
      · rw [← e, zero_mul]
      · exact mul_nonneg h₁.le ((E.window_up ..).toRadial.le h₁)

end

section

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree Filter
open MeasureTheory Real
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (g : Angle) (n : ℕ) (D : Band) (t : ℝ)

/-! ## Discounted monomials in the convolution legs -/

section
variable {n}

section
variable (L : PriceModel) {X : Type}

/-- Energy discount by closed leg synthesis (`z` is the scaled input). -/
private lemma closed_discount {A : Leg L X} (hA : A.Closed)
    (e : ℝ) (z : Bool × Fin n → X → L.K) (hz : ∀ i, z i ∈ A.space)
    (hc : ∀ i : Fin (2*n-1), L.scl (-e) • coeff z i ∈ A.space) (k : Bool × Fin n → ℕ) :
    L.scl (-(e * segreCount k)) • ∏ i, z i ^ k i ∈ A.space := by
  apply L.shrink (b := L.scl (-e) ^ segreCount k)
  · rw [L.av_scl, map_pow, L.av_scl, neg_neg, neg_neg, ← exp_nat_mul, mul_comm]
  exact synthesize hA.subring z hz (fun _ => L.scl (-e)) hc k (d := segreCount k) le_rfl

private lemma scaled_coeff (x : Bool × Fin n → X → L.K) (u : L.K) (j : ℕ) :
    coeff (fun i => u • x i) j = u^2 • coeff x j := by
  simp [coeff, Finset.smul_sum, smul_ite, smul_smul, sq]

private lemma has_power_term {I : Type} [Fintype I] [Finite X]
    (y : I → X → L.K) (hy : ∀ i x, y i x ∈ L.int) {s : ℝ} (hs : 0 ≤ s) (i : I) :
    L.scl s • y i ∈ (∑ j, Leg.power L (L.scl s • y j)).space := by
  apply Leg.le_iff.mp (Finset.single_le_sum (fun _ _ => Leg.nonneg _) (Finset.mem_univ i))
  exact Leg.mem_power (fun x => L.int.mul_mem (L.scl_mem_int.mpr hs) (hy i x))

private lemma bonus_at_line [Finite X] (x : Bool × Fin n → X → L.K)
    (hx : ∀ i z, x i z ∈ L.int) (hc : ∀ i z, coeff x i z ∈ L.int)
    (s so' e : ℝ) (hs : 0 ≤ s) (ho : 0 ≤ so') (he : so' = 2*s-e) (k : Bool × Fin n → ℕ) :
    L.scl (-(e * segreCount k)) • ∏ i, (L.scl s • x i) ^ k i ∈
      ((∑ i, Leg.power L (L.scl s • x i)) +
        (∑ j : Fin (2*n-1), Leg.power L (L.scl so' • coeff x j))).space := by
  apply closed_discount L
  · exact (Leg.Closed.sum (fun _ _ => Leg.closed_power ..)).add
      (Leg.Closed.sum (fun _ _ => Leg.closed_power ..))
  · exact fun i => Leg.le_add_left _ _ (has_power_term L x hx hs i)
  · intro j
    apply Leg.le_add_right
    rw [scaled_coeff, smul_smul]
    apply L.shrink _ (has_power_term L (fun j : Fin (2*n-1) => coeff x j) (fun _ => hc _) ho j)
    rw [map_mul, map_pow, L.av_scl, L.av_scl, L.av_scl, ← exp_nat_mul, ← exp_add, exp_le_exp, he]
    push_cast
    rw [neg_neg, mul_neg, ← sub_eq_add_neg, neg_sub]

end

/-- Exact convolution lift for the multi-input space. -/
def convLift (n : ℕ) (z : Z.ι) (k : ℕ) : (Bool × Fin n → Z.R z) → Z.B :=
  coeff (fun i x => (Z.lab z.1).lift z.2 (x i)) k

lemma convLift_spec (z : Z.ι) (k : ℕ) (x : Bool × Fin n → Z.R z) :
    convLift Z n z k x ∈ (Z.lab z.1).S z.2 ∧
      Z.red z (convLift Z n z k x) = coeff x k := by
  let L := Z.lab z.1
  let y (i) : L.S z.2 := ⟨L.lift z.2 (x i), L.lift_mem _⟩
  have he : convLift Z n z k x = (coeff y k).val := by
    change Pi.evalRingHom _ x (convLift Z n z k) = (L.S z.2).subtype (coeff y k)
    rw [convLift, map_coeff, map_coeff]
    rfl
  rw [he]
  refine ⟨(coeff y k).prop, (L.red_coe _).trans ?_⟩
  rw [map_coeff, show (fun i => L.π z.2 (y i)) = x from funext fun i =>
    (L.red_coe _).symm.trans (L.red_lift (x i))]

namespace Mesh
variable (M : Mesh)

/-- The trial legs: input powers together with discounted exact-convolution powers. -/
def trialLegs (n : ℕ) : Legs M.J (Bool × Fin n) Z.lab :=
  fun z j =>
    let L := (Z.lab z.1).lab
    plain Z.lab Z.b (fun _ => M.s) z j +
      ∑ k : Fin (2*n-1), Leg.power L (L.scl (M.so j / Z.b z.1) • convLift Z n z k)

lemma bonus (n : ℕ) :
    Bonus Z.u Z.lab Z.b (fun _ => M.s) (M.trialLegs Z n)
      (fun z j k => M.e j / Z.b z * segreCount k) :=
  Eventually.of_forall fun z j k =>
    bonus_at_line (X := Bool × Fin n → Z.R z) (n := n) (Z.lab z.1).lab
      (fun i x => (Z.lab z.1).lift z.2 (x i))
      (fun i x => (Z.lab z.1).lift_av (x i))
      (fun i x => (Z.lab z.1).av_le_one_of_mem (convLift_spec Z z i x).1)
      (M.s j / Z.b z.1) (M.so j / Z.b z.1) (M.e j / Z.b z.1)
      (div_nonneg (M.spos j).le (Z.b_pos _).le)
      (div_nonneg (M.sopos j).le (Z.b_pos _).le)
      (by rw [so, sub_div, mul_div_assoc]) k

end Mesh
end

/-! ## Cost and exposure bounds for the trial -/

/-- Same profile on all inputs. -/
def fresh (f : ℝ → ℝ) : Read Z.series (envs g n Z.R) := inputs g n (fun _ => Z.win _ .id 0 f)

namespace Mesh

/-- Joint trial reading. -/
def trial (M : Mesh) : Read Z.series (envs g n Z.R) :=
  fresh Z g n M.G ⊔ outputs g n (Z.win g.all .id 0 M.F)

variable (M : Mesh) [Z.WindowLaws]

section roof
variable {I : Sector} {X : Z.ι → Type} [∀ z, Finite (X z)] [∀ z, Nonempty (X z)]
    {A : ∀ z, Env (X z)}

private lemma read_sup {J : Type} {x : ∀ z, X z → Z.R z} (hx : ∀ᶠ z in Z.U, (A z).Typed I (x z))
    (f : J → ℝ → ℝ) (hf : ∀ j, Radial 0 (f j)) {s : Finset J} (hs : s.Nonempty) :
    ((Z.win I .id 0 (s.sup' hs f)).read x : Read Z.series A) =
      s.sup (fun j => (Z.win I .id 0 (f j)).read x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simp
  | cons j s hj hs ih =>
    have hg : Radial 0 (s.sup' hs f) :=
      Finset.sup'_induction _ _ (fun _ hx _ hy => hx.sup hy) (fun j _ => hf j)
    rw [Finset.sup'_cons hs, Finset.sup_cons, ← ih, ← Probe.read_sup hx, win_sup (hf j) hg]
    rfl

private lemma realizes_roof [Bose] {s : M.J → ℝ} (hs : ∀ j, 0 < s j)
    (x : ∀ z, X z → Z.B) (y : ∀ z, X z → Z.R z) (hx : ∀ z, (A z).Typed I (x z))
    (hy : ∀ z w, x z w ∈ (Z.lab z.1).S z.2 ∧ Z.red z (x z w) = y z w) :
    ((Z.win I .id 0 (roof M.h s)).read y : Read Z.series A).Realizes
      (fun z => ∑ j, (Leg.power (Z.series.lab z)
        ((Z.series.lab z).scl (s j / Z.b z.1) • x z)).atSite (up (M.h j))) := by
  have e : (fun z w => Z.red z (x z w)) = y := funext fun z => funext fun w => (hy z w).2
  have ht : ∀ᶠ z in Z.U, (A z).Typed I (fun w => Z.red z (x z w)) :=
    .of_forall fun z _ _ h => congrArg _ (hx z h)
  rw [← e, roof_as_sup, read_sup Z ht _ (fun j => Radial.hinge _ _ (hs j))]
  exact Read.realizes_finset_sup fun j _ =>
    realizes_hinge (u := fun i => (Z.lab i).lab.scl _) (hs j)
      (.of_forall fun i => (Z.lab i).lab.av_scl _)
      (.of_forall fun z => ⟨hx z, fun w => (hy z w).1⟩)

end roof

variable [Bose]

private lemma oneCost_eq (I : Sector) {s : M.J → ℝ} (hs : ∀ j, 0 < s j) :
    oneCost Z.u Z.lab Z.b I 0 (fun j => up (M.h j)) s =
      (Z.win I .id 0 (roof M.h s)).cap 0 := by
  rw [Probe.cap, ← Probe.defect_of_ge (tap_le_win_zero (radial_roof _ _ hs)), ← Probe.cost_read_id]
  symm
  exact (realizes_roof Z M hs (fun z => (Z.lab z.1).lift z.2) (fun _ => id)
    (fun _ => Env.typed_atom) (fun z x => ⟨(Z.lab z.1).lift_mem x, (Z.lab z.1).red_lift x⟩)).cost

private lemma exposed [DecidableEq M.J] (I : Sector) :
    Exposed Z.u Z.lab Z.b I 0 (fun j => up (M.h j)) M.s (fun j => I.mass * M.exposure j) := by
  intro j
  have hd := (Segre.exposure _ _ M.inj j (M.hpos j) (M.spos j)).2.const_mul I.mass
  rw [mul_neg] at hd
  refine ⟨_,hd,?_⟩
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr (M.spos j))] with t ht
  have hs (i) : 0 < (M.s + Pi.single j t : M.J → ℝ) i := by
    by_cases e : i = j
    · subst i
      simpa [add_comm] using neg_lt_iff_pos_add.mp ht
    · simpa [Pi.single_apply, e] using M.spos i
  have h₁ := radial_roof M.h _ hs
  have h₂ := radial_roof M.h M.s M.spos
  have hi := h₁.logIntegrable_sub h₂ |t| fun _ hr => by
    simpa using roof_lip M.h M.s j t 0 hr
  refine (congrArg₂ (· - ·) (oneCost_eq Z M I hs) (oneCost_eq Z M I M.spos)).trans ?_
  erw [Probe.cap, Probe.cap, sub_sub_sub_cancel_right, win_len_sub h₁ h₂ hi,
    Shape.card_id, Nat.cast_one, one_mul]
  rfl

omit [Bose] in
private lemma batch {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X : ι → Type} [∀ z, Finite (X z)] [∀ z, Nonempty (X z)] {A : ∀ z, Env (X z)}
    {J D : Type} [Fintype J] [Fintype D] (a : J → Plane)
    {R : D → Read L A} (p : ∀ z, J → D → Leg (L.lab z) (X z))
    (h : ∀ d, (R d).Realizes (fun z => ∑ j, (p z j d).atSite (a j))) :
    (Finset.univ.sup R).Realizes (fun z => ∑ j, (∑ d, p z j d).atSite (a j)) := by
  refine (Read.realizes_finset_sup (fun d _ => h d)).congr (.of_forall fun z => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (Leg.place_sum Finset.univ (p z j) (a j)).symm

private lemma realizes_fresh :
    (fresh Z g n M.G).Realizes
      (fun z => ∑ j, (plain Z.lab Z.b (fun _ => M.s) z j).atSite (up (M.h j))) := by
  unfold fresh inputs
  refine batch (L := Z.series) (A := envs g n Z.R) (D := Bool × Fin n) (fun j => up (M.h j))
    (fun z j i => Leg.power _ (valAt Z.lab Z.b (fun _ => M.s) z j i)) fun i => ?_
  exact realizes_roof Z M (A := envs g n Z.R) (I := g.side i.1) M.spos
    (fun z x => (Z.lab z.1).lift z.2 (x i)) (fun _ x => x i)
    (fun _ _ _ he => congrArg _ (he i le_rfl))
    (fun z _ => ⟨(Z.lab z.1).lift_mem _, (Z.lab z.1).red_lift _⟩)

private lemma realizes_trial :
    (M.trial Z g n).Realizes
      (fun z => ∑ j, (M.trialLegs Z n z j).atSite (up (M.h j))) := by
  let p (z : Z.ι) (j) (k : Fin (2*n-1)) := Leg.power (Z.series.lab z)
    ((Z.series.lab z).scl (M.so j / Z.b z.1) • convLift Z n z k)
  have ho : (outputs g n (Z.win g.all .id 0 M.F)).Realizes
      (fun z => ∑ j, (∑ k, p z j k).atSite (up (M.h j))) := by
    unfold outputs
    refine batch (L := Z.series) (fun j => up (M.h j)) p fun k => ?_
    exact realizes_roof Z M (A := envs g n Z.R) (I := g.all) M.sopos (fun z => convLift Z n z k)
      (fun _ x => coeff x k) (fun _ => typed _) (fun _ => convLift_spec Z _ k)
  refine ((M.realizes_fresh Z g n).sup ho).congr (.of_forall fun z => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (Leg.atSite_add _ _ _).symm

lemma trial_lower [SegreTheory] :
    Asymptotic.const Z.U ((2*(n:ℝ) - √(2*(n:ℝ)))/2 * (g.ω * M.gain)) ≤
      (M.trial Z g n).cost - (fresh Z g n M.G).cost := by
  classical
  rw [(M.realizes_trial Z g n).cost, (M.realizes_fresh Z g n).cost, gain, Finset.mul_sum]
  simp_rw [mul_left_comm g.ω (M.e _)]
  exact SegreTheory.bound Z.u Z.lab Z.b Z.rate (fun i => g.side i.1) 0
    (fun j => up (M.h j)) M.s (fun j => g.ω * M.exposure j) M.e (M.trialLegs Z n)
    M.spos M.ele M.enonneg (fun j => mul_nonneg g.omega_pos.le (M.exposure_nonneg j))
    (fun i => by simpa only [g.mass_side] using M.exposed Z (g.side i.1)) (M.bonus Z n)

end Mesh

/-! ## Comparison with the rectangular window -/

/-- Rectangular output probe in the comparison. -/
@[expose] public def window : Probe Z.series g.all Z.R := Z.view ⟨_,_,g.wide_le⟩ .id 0 (D.up 0 t)

/-- Square-root degree loss applied. -/
@[expose] public def mainTerm (n : ℕ) : ℝ := 2*n - √(2*(n:ℝ))

public lemma mainTerm_nonneg : 0 ≤ mainTerm n := by
  rcases n with _ | n
  · simp [mainTerm]
  · refine sub_nonneg.mpr ((sqrt_le_left (by positivity)).mpr ?_)
    rw [sq]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le one_le_two (by exact_mod_cast Nat.succ_pos n))

/-! ## Gluing a condition (joint interpolation) across a cut -/

private lemma glue {ι : Type} {u : Ultrafilter ι} {L : Series u} {X : ι → Type}
    [∀ z, Finite (X z)] [∀ z, AddCommGroup (X z)] {A B : Sector} (h : B ≤ A)
    (C : Probe L A X → Prop) (mono : ∀ ⦃P Q⦄, P ≤ Q → C Q → C P)
    (sup : ∀ ⦃P Q⦄, C P → C Q → C (P ⊔ Q)) (P : Probe L A X)
    (pieces : ∀ I ≤ A, B = I ∨ B.Apart I → ∃ Q, C Q ∧ P.res I ≤ Q.res I) : C P := by
  suffices aux : ∀ I, B ≤ I → I ≤ A → ∃ Q, C Q ∧ P.res I ≤ Q.res I by
    obtain ⟨Q,hQ,hPQ⟩ := aux A h le_rfl
    exact mono (by simpa using hPQ) hQ
  intro I hI
  induction hI using Sector.subsector_induction with
  | self => exact fun _ => pieces B h (.inl rfl)
  | @split I J K' s hJ _ ih =>
    intro hi
    obtain ⟨Q,hQ,hPQ⟩ := ih (s.left_le.trans hi)
    obtain ⟨R,hR,hPR⟩ := pieces K' (s.right_le.trans hi) (.inr (s.apart.mono hJ le_rfl))
    refine ⟨Q ⊔ R, sup hQ hR, ?_⟩
    have hj : (P.res I).res J ≤ ((Q ⊔ R).res I).res J := by
      rw [Probe.res_res _ hi s.left_le, Probe.res_res _ hi s.left_le]
      exact hPQ.trans (Probe.res_mono (s.left_le.trans hi) le_sup_left)
    have hk : (P.res I).res K' ≤ ((Q ⊔ R).res I).res K' := by
      rw [Probe.res_res _ hi s.right_le, Probe.res_res _ hi s.right_le]
      exact hPR.trans (Probe.res_mono (s.right_le.trans hi) le_sup_right)
    rcases s with s | s
    · exact (Probe.le_split s).mpr ⟨hj,hk⟩
    · exact (Probe.le_split s).mpr ⟨hk,hj⟩

/-! ## Joint trial interpolation -/

variable [Z.WindowLaws]

private lemma half_mem : (1/2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num

namespace Mesh

private lemma fresh_interp (M : Mesh) :
    Read.Interp (1/2) ⊥ (fresh Z g n M.G2) (fresh Z g n M.G) := by
  rw [← inputs_tap_zero g n]
  unfold fresh inputs
  refine Read.interp_finset_sup fun i _ => ?_
  simpa only [win_const, up_zero] using!
    (Z.interp_win (S := .id) (.const 0) M.radial_G2 M.radial_G half_mem
      (fun _ _ => by rw [G2, mul_zero, zero_add, ← mul_assoc, one_div_mul_cancel two_ne_zero,
        one_mul]) (typed_input i))

variable {g D t} {M : Mesh}

/-- On each piece, use the target window as applicable (given by profile `w`),
then fill in the complementary endpoint using the residual-output profile. -/
private lemma piece (h : M.Fits g D t) {I} (hi : I ≤ g.all) {w : ℝ → ℝ} (hw : Radial 0 w)
    (ok : ∀ z ∈ I, z ∈ Set.Ioo g.wide.lo g.wide.hi → ∀ r ∈ D, t ≤ w r)
    (useWindow : Z.view ⟨_,_,hi⟩ .id 0 w ≤ window Z g D t) :
    Read.Interp (1/2) (outputs g n (window Z g D t)) (fresh Z g n M.G2)
      (outputs g n (Z.view ⟨_,_,hi⟩ .id 0 M.F)) := by
  let res := Z.view ⟨_,_,hi⟩ .id 0 (M.residual w)
  have hr := M.radial_residual hw
  have supply : outputs g n res ≤ fresh Z g n M.G2 :=
    outputs_le_inputs _ fun _ _ _ =>
      has_view_mul M.radial_G2 M.radial_G2 hr g.left_le g.right_le (h.energy I hw ok)
  refine Read.Interp.mono ?_ (outputs_le useWindow) supply le_rfl
  unfold outputs res
  exact Read.interp_finset_sup fun k _ =>
    interp_view hw hr M.radial_F half_mem (fun _ _ => M.residual_mid ..) (typed_output k)

private lemma trial_interp (h : M.Fits g D t) :
    Read.Interp (1/2) (outputs g n (window Z g D t)) (fresh Z g n M.G2) (M.trial Z g n) := by
  let C (P : Probe Z.series g.all Z.R) :=
    Read.Interp (1/2) (outputs g n (window Z g D t)) (fresh Z g n M.G2) (outputs g n P)
  suffices ho : C (Z.win g.all .id 0 M.F) by
    simpa only [bot_sup_eq, sup_idem, trial] using (fresh_interp Z g n M).sup ho
  refine glue g.wide_le C (fun _ _ he hq => hq.mono le_rfl le_rfl (outputs_le he)) ?_ _ ?_
  · unfold C
    intro P Q hp hq
    rw [outputs_sup]
    simpa only [sup_idem] using hp.sup hq
  intro I hi hi'
  refine ⟨Z.view ⟨_,_,hi⟩ .id 0 M.F, ?_, ?_⟩
  · have hw := (D.window_up 0 t).toRadial
    rcases hi' with rfl | ha
    · refine piece Z n h hi hw ?_ le_rfl
      intro _ _ _ _ hr
      simpa only [D.up_of_mem _ _ hr] using le_max_right ..
    · refine piece Z n h hi (.const 0) ?_ ?_
      · intro z hz hzw
        rcases ha with ha | ha
        · exact False.elim (hzw.2.not_ge (ha.trans hz.1))
        · exact False.elim (hzw.1.not_ge (hz.2.trans ha))
      · rw [view_const]
        exact Z.tap_le_view (c := ⟨_,_,g.wide_le⟩) (S := .id) hw
  · exact (win_res M.radial_F hi).le.trans (view_res (c := ⟨_,_,hi⟩)).ge

private lemma fresh_cost (g : Angle) {f : ℝ → ℝ} (hf : Radial 0 f) :
    (fresh Z g n f).cost =
      ∑ i : Bool × Fin n, (Z.win (g.side i.1) .id 0 f).cap (up 0) := by
  rw [fresh, inputs_cost, up_zero]
  exact Finset.sum_congr rfl fun _ _ => Probe.defect_of_ge (Z.tap_le_win_zero (S := .id) hf)

private lemma fresh_double (g : Angle) (M : Mesh) :
    (fresh Z g n M.G2).cost = (2:ℝ) • (fresh Z g n M.G).cost := by
  rw [fresh_cost _ _ _ M.radial_G2, fresh_cost _ _ _ M.radial_G, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [win_cap_μ M.radial_G2, win_cap_μ M.radial_G]
  simpa [sub_zero, G2, integral_const_mul] using Asymptotic.mk_const_mul 2 _

private lemma compare [Bose] [SegreTheory] (h : M.Fits g D t) :
    Asymptotic.const Z.U (mainTerm n * (g.ω * M.gain)) ≤
      (outputs g n (window Z g D t)).cost := by
  have hu := (trial_interp Z n h).cost half_mem
  rw [fresh_double, smul_smul, div_mul_cancel₀ _ two_ne_zero, one_smul,
    ← sub_le_iff_le_add] at hu
  have hb := smul_le_smul_of_nonneg_left ((M.trial_lower Z g n).trans hu) (zero_le_two (α := ℝ))
  rw [smul_smul, sub_half, mul_div_cancel₀ _ two_ne_zero, one_smul,
    ← map_smul, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (by norm_num)] at hb
  exact hb

end Mesh

public lemma compare [Bose] [SegreTheory] (ht : 0 ≤ t) :
    Asymptotic.const Z.U (mainTerm n * (g.ω * (D.len * t))) ≤
      (outputs g n (window Z g D t)).cost := by
  refine Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  let f (b) := mainTerm n * (g.ω * b)
  have hc : ContinuousAt f (D.len * t) :=
    continuousAt_const.mul (continuousAt_const.mul continuousAt_id)
  obtain ⟨b,hb,hf⟩ := (eventually_mem_nhdsWithin.and
    ((hc.continuousWithinAt (s := Set.Iio (D.len * t))).eventually
      (lt_mem_nhds (sub_lt_self _ hε)))).exists
  obtain ⟨M,hfit,hg⟩ := Mesh.exists_gain_gt g D ht hb
  have hm : f b ≤ f M.gain := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hg.le g.omega_pos.le) (mainTerm_nonneg n)
  rw [← sub_le_iff_le_add, ← map_sub]
  exact (Asymptotic.const_le.mpr ((le_of_lt hf).trans hm)).trans (Mesh.compare Z n hfit)

end

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree Filter Real

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (g : Angle) (n : ℕ) (D E : Band) {t : ℝ}
variable (F : Type) [Field F] [Finite F]

local instance {p : Nat.Primes} {R : Type} [CommRing R] [Finite R] : Finite (Modp p R) :=
  Finite.of_surjective (modp p) Ideal.Quotient.mk_surjective

private abbrev low := ∀ r, 0 < r → r * (D.up 0 t r - 0) ≤ κ * log v.resPrime.val

/-- Under the energy bound it suffices to pull the mask back
from the stage rings modulo p. -/
private lemma window_le (ht : 0 ≤ t) (hl : low (v := v) (κ := κ) (t := t) D) :
    window Z g D t ≤
      (Probe.mask g.wide 0 (up t)).pull 0 (fun _ => (modp v.resPrime).toAddMonoidHom) := by
  rw [window, view, up_zero, Probe.mask, Probe.pull_focus _ _ _ g.wide_le]
  refine Probe.focus_mono g.wide_le ?_
  change Z.win g.wide .id 0 (D.up 0 t) ≤ _
  rw [← view_full]
  refine Probe.le_iff.mpr fun W x hx => ?_
  obtain ⟨h₀,h₁⟩ := World.has_pull.mp hx
  obtain ⟨ht₀,ha₀⟩ := World.has_tap.mp h₀
  obtain ⟨ht₁,ha₁⟩ := World.has_tap.mp h₁
  let f (j : Z.ι) := Function.invFun (modp (R := Z.R j) v.resPrime)
  have hy := World.has_tap.mpr ⟨ht₁.map f, ha₁.map f⟩
  have hw := (D.window_up 0 t).toRadial
  refine has_view_congr hw Z.val_p hl (hy.mono (view_le_tap hw ?_)) ht₀ (up_zero.symm ▸ ha₀) ?_
  · intro r _
    by_cases hr : r ∈ D
    · rw [D.up_of_mem _ _ hr, max_eq_right ht]
    · rw [D.up_of_notMem _ _ hr]; exact ht
  · refine .of_forall fun j ω => modp_eq_zero.mp ?_
    simpa [map_sub] using sub_eq_zero.mpr (Function.invFun_eq (Set.mem_range_self _)).symm

private lemma descend (ht : 0 ≤ t) (hl : low (v := v) (κ := κ) (t := t) D)
    (label : ∀ j, F → Z.R j)
    (hlabel : ∀ᶠ j in Z.U, ∃ φ : F →+* Modp v.resPrime (Z.R j),
      ∀ x, modp v.resPrime (label j x) = φ x)
    (W : World Z.series) (y : Vector W n (fun _ => F)) (k : ℕ)
    (hy : W.Assigns (envs g n (fun _ => F)) y)
    (h : W.Has (Probe.mask g.wide 0 (up t) : Probe Z.series g.all (fun _ => F))
      (prodCoeff W y k)) :
    W.Has (window Z g D t) (prodCoeff W (labelAll W label y) k) := by
  refine World.Has.mono ?_ (window_le Z g D ht hl)
  refine World.has_pull.mpr ⟨World.has_tap.mpr ?_, ?_⟩
  · let f (j : Z.ι) (x : Bool × Fin n → F) := coeff (label j ∘ x) k
    exact ⟨hy.typed (f := f) (.of_forall fun _ => typed _), hy.zero.map f⟩
  · classical
    obtain ⟨S,hS,H⟩ := hlabel.exists_mem
    let f (j : Z.ι) : F →+ Modp v.resPrime (Z.R j) :=
      if hj : j ∈ S then (H j hj).choose.toAddMonoidHom else 0
    refine (h.mask_map g.wide_le f).congr ?_
    filter_upwards [hS] with j hj
    funext ω
    rw [show f j = (H j hj).choose.toAddMonoidHom from dite_eq_left hj]
    change (H j hj).choose _ = modp v.resPrime (coeff (label j ∘ y j ω) k)
    rw [map_coeff, map_coeff]
    exact congrArg (coeff · k) (funext fun i => ((H j hj).choose_spec _).symm)

private lemma match_cap (ht : 0 ≤ t) (hlen : E.len = log (Nat.card F)) (I : Sector) :
    (Z.win I .id 0 (E.up 0 t)).defect (Probe.tap 0) =
      (Probe.tap (up t) : Probe Z.series I (fun _ => F)).defect (Probe.tap 0) := by
  rw [Probe.defect_of_ge (tap_le_win_zero (E.window_up ..).toRadial),
    Probe.defect_of_ge (Probe.tap_mono (by simpa using fun _ _ => ht)),
    Probe.len_tap_zero, Probe.len_tap_zero, sub_zero, sub_zero, Probe.len_tap, Asymptotic.mk_const,
    ← Probe.cap_zero, ← up_zero, win_cap_up, max_eq_right ht, sub_zero, hlen,
    Sector.dot_up, mul_right_comm]

private abbrev wide (t : ℝ) : Probe Z.series g.all (fun _ => F) := Probe.mask g.wide 0 (up t)

private lemma transfer [CharP F v.resPrime.val] (ht : 0 ≤ t) (hl : low (v := v) (κ := κ) (t := t) D)
    (hc : Covers (Nat.card F) E) (hlen : E.len = log (Nat.card F))
    (he : ∀ b : Bool, EnergyLe (g.side b) (g.side (!b)) g.wide
      (E.up 0 (3*t)) (fun _ => 0) (D.up 0 t)) :
    (outputs g n (window Z g D t)).cost ≤
      (outputs g n (wide Z g F t)).cost := by
  have hq : ∃ n : ℕ, 0 < n ∧ Nat.card F = v.resPrime.val ^ n := by
    let := Fintype.ofFinite F
    obtain ⟨n,-,hn⟩ := FiniteField.card F v.resPrime.val
    rw [Nat.card_eq_fintype_card]
    exact ⟨n,n.pos,hn⟩
  choose l hla hlb using fun i => labels (Z.lab i) F
  refine Twin.compare (A := fun _ => Z.win _ .id 0 (E.up 0 (3*t)))
    (B := fun _ => Probe.tap (up (3*t))) (label := fun j x => Z.red j (l j.1 x))
    ⟨fun _ => (match_cap Z E F (by positivity) hlen _).le,?_,?_,?_⟩
  · intro W b y hy h
    exact World.has_tap.mpr ⟨hy.typed, at_of_win E.isBand hq hc l (.of_forall hla) h⟩
  · intro W b x y hx hy
    refine has_view_mul (c := ⟨_,_,g.wide_le⟩) (E.window_up ..).toRadial (.const _)
      (D.window_up ..).toRadial (g.side_le b) (g.side_le _) (he b) hx ?_
    rw [win_const, up_zero]; exact hy
  · exact fun W y k => descend Z g n D F ht hl _ (Z.eventually_iff.mpr (.of_forall hlb)) W y k

omit [Z.WindowLaws] in
private lemma loss (ht : 0 ≤ t) :
    (outputs g n (wide Z g F t)).cost ≤ (taps Z.series g n F t).cost +
      Asymptotic.const Z.U (2*n*(g.η*g.ω * t * log (Nat.card F))) := by
  have hq : 0 ≤ log (Nat.card F) := log_nonneg (by exact_mod_cast Finite.one_lt_card.le)
  let P := wide Z g F t
  let Q : Probe Z.series g.all (fun _ => F) := Probe.mask g.mid 0 (up t)
  have hle : Q ≤ P := by
    unfold Q P wide Probe.mask
    rw [← Probe.focus_focus _ _ g.mid_le_wide g.wide_le]
    exact Probe.focus_mono g.wide_le
      (Probe.mask_le_tap g.mid_le_wide (by simpa using fun _ _ => ht))
  have len (I : Sector) (hI : I ≤ g.all) :
      (Probe.mask I 0 (up t) : Probe Z.series g.all (fun _ => F)).len =
        Asymptotic.const Z.U (I.mass * t * log (Nat.card F)) := by
    rw [← Probe.cap_zero, Probe.mask, Probe.cap_focus _ _ hI, Probe.cap_zero,
      Probe.len_tap, Asymptotic.mk_const, Sector.dot_up]
  have hd : P.defect Q ≤ Asymptotic.const Z.U (g.η*g.ω * t * log (Nat.card F)) := by
    rw [Probe.defect_of_ge hle]
    unfold P Q wide
    rw [len _ g.wide_le, len _ g.mid_le, g.mass_mid, ← map_sub, Asymptotic.const_le,
      ← sub_mul, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_iff_le_add'.mpr (by simpa [add_mul] using g.mass_wide_le)) ht) hq
  refine (outputs_cost_le P Q).trans (add_le_add le_rfl ?_)
  refine (nsmul_le_nsmul_left (P.defect_nonneg Q) (Nat.sub_le _ _)).trans ?_
  refine (nsmul_le_nsmul_right hd _).trans ?_
  rw [← map_nsmul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

public lemma thermal [Bose] [SegreTheory] [CharP F v.resPrime.val] (hk : 0 < κ) (ht : 0 ≤ t) :
    Asymptotic.const Z.U (t * g.ω * log (Nat.card F) *
        (2*n * (1 - 10*g.η) - √(2*(n:ℝ)))) ≤
      (taps Z.series g n F t).cost := by
  have hq : (2:ℝ) ≤ Nat.card F := by exact_mod_cast (Nat.succ_le_of_lt Finite.one_lt_card)
  have hp : 0 < κ * log v.resPrime.val :=
    mul_pos hk (log_pos (by exact_mod_cast v.resPrime.prop.one_lt))
  refine (periods g hq hp ht).elim fun D bands => bands.elim fun E bounds => ?_
  have hc := bounds.1
  have hlen := bounds.2.1
  have hD := bounds.2.2.1
  have hl := bounds.2.2.2.1
  have he := bounds.2.2.2.2
  have h := ((compare Z g n D t ht).trans
    (transfer Z g n D E F ht hl hc hlen he)).trans (loss Z g n F ht)
  refine le_of_add_le_add_right (le_trans ?_ h)
  rw [← map_add, Asymptotic.const_le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD ht) g.omega_pos.le)
    (mainTerm_nonneg n))
  have hlog : 0 ≤ log (Nat.card F) := log_nonneg (one_le_two.trans hq)
  -- Factor out the full window cost. The radial loss is at most 6η of
  -- the main term, and the passage to the narrower mask costs another η.
  let a := t * g.ω * log (Nat.card F)
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg ht g.omega_pos.le) hlog
  have loss_eq : g.η * g.ω * t * log (Nat.card F) = g.η * a := by
    rw [mul_assoc g.η, mul_comm g.ω t, mul_assoc g.η]
  have width_eq : g.ω * ((1 - 6 * g.η) * log (Nat.card F) * t) = (1 - 6 * g.η) * a := by
    rw [mul_comm _ t, ← mul_assoc g.ω, mul_comm g.ω, mul_left_comm]
  rw [loss_eq, width_eq, ← mul_assoc _ g.η, mul_comm _ a, ← mul_add,
    ← mul_assoc (mainTerm n), mul_comm _ a]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mul_sub, mul_one, sub_right_comm, sub_add_eq_add_sub, ← sub_sub_eq_add_sub, ← mul_sub,
    mul_sub (mainTerm n), mul_one]
  refine sub_le_sub le_rfl (mul_le_mul (sub_le_self _ (sqrt_nonneg _)) ?_
    (mul_nonneg (by norm_num) g.pos.le) (by positivity))
  rw [← sub_one_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) g.pos.le

end OAI.NumberTheory.Beal.Segre
