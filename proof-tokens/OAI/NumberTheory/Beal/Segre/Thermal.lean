import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.ScaledModel.Rate
import OAI.NumberTheory.Beal.Segre.Content
import OAI.NumberTheory.Beal.Segre.Grid
import OAI.NumberTheory.Beal.Segre.Labels
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.Segre
section
open Profile Real
variable (g : Angle) {q «k» t}

lemma periods : 2 ≤ q → OVal «k» → Z t → ∃ D «E» : Band,
      Covers q «E» ∧ E.len = log q ∧
      C 1 M 6 g.η * log q ≤ D.len ∧
      (Q r OVal r → r * C W D.up 0 t r 0 ≤ «k») ∧
      Q b EnergyLe F g.side b (g.side !b) g.wide
        G E.up 0 M 3 t (k 0) <| D.up 0 t := by
  intro hq hk ht
  have hq1 : 1 < q
  linarith
  have hq0  := zero_lt_one.trans hq1
  let localVal' := 1-g.η
  let c := localVal'/2
  let localVal := 1+g.η
  let d := localVal/2
  have hc3 : 1/3 ≤ c
  unfold c; linarith [g.small]
  have hc : OVal c
  linarith
  have hd : OVal d
  unfold d; linarith [g.pos]
  let a := «k»/u t
  have ha : OVal a
  apply div_pos hk
  linarith
  let «E» : Band := ⟨_, _, by positivity, div_lt_self G mul_pos hd ha hq1⟩
  let D : Band :=
    ⟨_, a, div_pos E.pos hc, div_lt_iff₀ hc |>.mpr <|
      div_lt_iff₀ hq0 |>.mpr <| by linear_combination mul_lt_mul_of_pos_right (lt_of_lt_of_le (by
        unfold  d; linarith [g.small])
    <| mul_le_mul_of_nonneg_left hq hc.le : d < c*q) ha⟩
  refine ⟨D,«E»,E.covers hq1 X mul_div_cancel₀ _ hq0.ne' le,J,J,J,J⟩
  exact congrArg log <| show d*a/cap M d a  q = q by field_simp
  rw [Band.len, (by grind : D.hi/D.lo = q/cap d c), log_div hq0.ne' X div_pos hd hc ne',
    div_div_div_cancel_right₀ <| by norm_num]
  linarith  [by
    have hp := g.pos
    have hm : OVal 1 - g.η
    linarith [g.small]
    calc
      _ ≤ localVal/localVal' - 1 := log_le_sub_one_of_pos <| div_pos (by positivity) hm
      _ ≤ 6*g.η * cap 1 2 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hm]
        nlinarith [g.small]
      _ ≤ _ := mul_le_mul_of_nonneg_left (calc
      _ = 1 - 2⁻¹ := by norm_num
      _ ≤ log 2 := one_sub_inv_le_log_of_pos <| by norm_num
      _ ≤ _ := log_le_log (by norm_num) hq) <| by positivity]
  intro r hr
  by_cases h : r ∈ D
  rw [D.up_of_mem _ _ h, max_eq_right ht]
  linarith  [(lt_div_iff₀ <| by positivity).mp h.2]
  simpa [D.up_of_notMem _ _ h] using hk.le
  intro b x hx y hy z hz r₁ r₂ r h₁ _ hr hadd hs
  simp
  by_cases h : r ∈ D
  have hrad : r₁ ∈ Set.Icc M c r M d r
  cases b
  exact g.radii_wide hx hy hz hr.le hadd hs |>.1
  exact (g.radii_wide hy hx hz hr.le
    (add_comm .. |>.trans hadd) <| add_comm .. |>.trans hs).2
  rw [D.up_of_mem _ _ h, E.up_of_mem _ _ ⟨div_le_iff₀' hc |>.mp h.1 |>.trans hrad.1,
     hrad.2.trans_lt <| mul_lt_mul_of_pos_left h.2 hd⟩, max_eq_right ht,
    max_eq_right <| by positivity, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ht
  linarith  [hrad.1, mul_le_mul_of_nonneg_right hc3 hr.le]
  rw [D.up_of_notMem _ _ h, mul_zero]
  rcases h₁.eq_or_lt with e | h₁
  rw [← e, zero_mul]
  exact mul_nonneg h₁.le <| E.window_up .. |>.toRadial.le h₁
end

section
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree Filter
  MeasureTheory Real
variable {K } [Field K] [NumberField K] {v : FinPlace K} {κ }
  («Z» : ScaledModel v κ) (g : Angle) (n : ℕ) (D : Band) (t)
/-! ## Discounted monomials in the convolution legs -/

section
variable {n}
variable (L : PriceModel) {«X» : Type}

lemma scaled_coeff (x : Bool × Fin n → «X» → L.K) («u» : L.K) j :
    coeff («u» • x ·) j = «u»^2 • coeff x j := by
  simp [coeff, Finset.smul_sum,  smul_smul, sq]

lemma bonus_at_line [Finite «X»] (x : Bool × Fin n → «X» → L.K)
    (hx : R i z x i z ∈ L.int) (hc : R i z coeff x i z ∈ L.int)
    s so' e (hs : Z s) (ho : Z so') (he : so' = 2*s-e) «k» :
    L.scl (-M e F segreCount «k») • ∏ i, (L.scl s • x i) ^ «k» i ∈
      (S i Leg.power L (L.scl s • x i) +
        ∑ j : Fin <| 2*n-1, Leg.power L (L.scl so' • coeff x j)).space := by
  have auxLemma' {I } [Fintype I] 
    (y : I → «X» → L.K) (hy : R i x y i x ∈ L.int) {s } hs  i :
    L.scl s • y i ∈ (S j Leg.power L (L.scl s • y j)).space
  apply Leg.le_iff.mp <| Finset.single_le_sum (μ _ _ Leg.nonneg _) <| Finset.mem_univ i
  exact Leg.mem_power ν x L.int.mul_mem F L.scl_mem_int.mpr hs <| hy ..
  have auxLemma {A : Leg ..} (hA : A.Closed)
    e (z : Bool × Fin n → «X» → L.K) (hz : Q i z i ∈ A.space)
    (hc : ∀ i : Fin <| 2*n-1, L.scl (-e) • coeff z i ∈ A.space) «k» :
    L.scl (-M e F segreCount «k») • ∏ i, z i ^ «k» i ∈ A.space
  apply L.shrink (b := L.scl (-e) ^ segreCount «k»)
  rw [L.av_scl, map_pow, L.av_scl, neg_neg, neg_neg, ← exp_nat_mul, mul_comm]
  exact synthesize hA.subring z hz _ hc «k»  le_rfl
  apply auxLemma
  exact (Leg.Closed.sum μ _ _ Leg.closed_power ..).add
    <| Leg.Closed.sum μ _ _ Leg.closed_power ..
  exact (Leg.le_add_left _ _ <| auxLemma' x hx hs ·)
  intro j
  apply Leg.le_add_right
  rw [scaled_coeff, smul_smul]
  apply L.shrink _ <| auxLemma' _ (k hc _) ho j
  rw [map_mul, map_pow, L.av_scl, L.av_scl, L.av_scl, ← exp_nat_mul, ← exp_add, he]
  apply le_of_eq
  ring

/-- Exact convolution lift for the multi-input space. -/
def convLift n z : ℕ → (Bool × Fin n → Z.R z) → Z.B :=
  coeff μ i x Z.lab z.1 |>.lift z.2 <| x i
lemma convLift_spec z «k» x :
    convLift «Z» n z «k» x ∈ V Z.lab z.1 «S» z.2 ∧
      Z.red z (convLift «Z» n z «k» x) = coeff x «k» := by
  let L := Z.lab z.1
  let y i : L.S z.2 := mk G L.lift z.2 F x i L.lift_mem _
  rw [(by
    change Pi.evalRingHom _ x (convLift «Z» n z «k») = V L.S z.2 subtype _
    rw [convLift, map_coeff, map_coeff]
    rfl : convLift .. = X coeff y «k» val)]
  use coeff y «k» |>.prop, L.red_coe _ |>.trans J
  rw [map_coeff, funext ν i L.red_coe _ |>.symm.trans <| L.red_lift _]

namespace Mesh
variable («M» : Mesh)
/-- The trial legs: input powers together with discounted exact-convolution powers. -/
def trialLegs n : Legs M.J (Bool × Fin n) Z.lab :=
  μ z j let L := Z.lab z.1 |>.lab
    plain Z.lab Z.b G Function.const _ M.s z j +
      ∑ «k» : Fin <| 2*n-1, Leg.power L (L.scl (M.so j / Z.b z.1) • convLift «Z» n z «k»)

end Mesh
end

/-! ## Cost and exposure bounds for the trial -/

/-- Same profile on all inputs. -/
def fresh (f : ℝ → ℝ) : Read Z.series <| envs g n Z.R := inputs g n k Z.win _ .id 0 f

namespace Mesh
/-- Joint trial reading. -/
def trial («M» : Mesh)  :=
  fresh «Z» g n M.G ⊔ outputs g n (Z.win g.all .id 0 M.F)

variable («M» : Mesh) [Z.WindowLaws]
variable {I} {«X» : Z.ι → Type} [Q z Finite F «X» z] [Q z Nonempty F «X» z]
    {A}

lemma realizes_roof [Bose] {s } (hs : Q j OVal s j)
    (x : Q z «X» z → Z.B) (y : Q z «X» z → Z.R z) (hx : Q z A z |>.Typed I <| x z)
    (hy : R z «w» x z «w» ∈ V Z.lab z.1 «S» z.2 ∧ Z.red z G x z «w» = y z «w») :
    ((Z.win I .id 0 <| roof M.h s).read y : Read Z.series A).Realizes
      ν z S j (Leg.power _
        <| V Z.series.lab z scl (s j / Z.b z.1) • x z).atSite w up M.h j := by
  have auxLemma {«J» } {x : Q z «X» z → Z.R z} hx 
    f (hf : Q j Radial 0 <| f j) {s : Finset «J»} hs :
    (Z.win I .id 0 <| s.sup' hs f).read x  =
      s.sup ν j (Z.win I .id 0 <| f j).read x
  induction hs using Finset.Nonempty.cons_induction with
  | singleton  => simp
  | cons j s hj hs ih =>
    rw [Finset.sup'_cons hs, Finset.sup_cons, ← ih, ← Probe.read_sup hx, win_sup F hf j <|
      Finset.sup'_induction _ _ (names _ hx _ hx.sup) μ j _ hf j]
    rfl
  rw [← funext ν z funext (hy z · |>.2), roof_as_sup, auxLemma (.of_forall fun z _ _ h
    => congrArg _ <| hx z h) _ (Radial.hinge _ _ <| hs ·)]
  exact Read.realizes_finset_sup μ j _ realizes_hinge  F hs j
      (.of_forall ν i Z.lab i |>.lab.av_scl _)
      <| .of_forall ν z mk F hx z ν «w» hy .. |>.1

variable [Bose]

lemma exposed [DecidableEq M.J] I :
    Exposed Z.u Z.lab Z.b I 0 (up <| M.h ·) M.s (I.mass * M.exposure ·) := by
  have auxLemma I {s } hs  :
    oneCost Z.u Z.lab Z.b I 0 _ s =
      (Z.win I .id 0 <| roof M.h s).«cap» 0
  rw [Probe.cap, ← Probe.defect_of_ge <| tap_le_win_zero <| radial_roof _ _ hs, ←
    Probe.cost_read_id]
  symm
  exact (realizes_roof «Z» «M» hs _ _
    (k Env.typed_atom) μ z x ⟨Z.lab z.1 |>.lift_mem x, Z.lab z.1 |>.red_lift x⟩).cost
  intro j
  have hd := (Segre.exposure _ _ M.inj j F M.hpos j <| M.spos j).2.const_mul I.mass
  simp at hd
  refine receipt _ hd J
  filter_upwards [lt_mem_nhds <| neg_lt_zero.mpr <| M.spos j] with t ht
  have hs i : OVal (M.s + Pi.single j t : ) i
  have := M.spos i
  simp
  grind
  have h₁ := radial_roof M.h _ hs
  have h₂ := radial_roof M.h M.s M.spos
  apply (congrArg₂ _ G auxLemma I hs <| auxLemma I M.spos).trans
  refine sub_sub_sub_cancel_right .. |>.trans <| (win_len_sub h₁ h₂
      <| h₁.logIntegrable_sub h₂ _ μ _ hr by
    simpa using roof_lip M.h M.s j t 0 hr).trans J
  simp
  rfl

omit [Bose] in
lemma batch {ι «u» } {L : Series «u»}
    {«X» : ι → Type} [Q z Finite <| «X» z] [Q z Nonempty <| «X» z] {A }
    {«J» D : Type} [Fintype «J»] [Fintype D] (a : «J» → Plane)
    {«R» : D → Read L A} (p : Q z «J» → D → Leg _ F «X» z)
    (h : Q d «R» d |>.Realizes ν z S j (p z j d).atSite F a j) :
    Finset.univ.sup «R» |>.Realizes ν z S j (S d p z j d).atSite F a j := by
  refine (Read.realizes_finset_sup μ d _ h d).congr <| .of_forall ν z J
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact map_sum (⟨⟨(·.atSite _), Leg.atSite_zero _⟩, μ x y x.atSite_add ..⟩ : Leg .. →+ Body
    ..) ..|>.symm

lemma realizes_fresh :
    fresh «Z» g n M.G |>.Realizes
      ν z S j (plain Z.lab Z.b (k M.s) z j).atSite w up M.h j := by
  apply batch ..
  intro i
  exact realizes_roof «Z» «M»   M.spos
    _ _
    (fun _ _ _ he => congrArg _ <| he i le_rfl)
    μ z _ ⟨Z.lab z.1 |>.lift_mem _, Z.lab z.1 |>.red_lift _⟩

end Mesh

/-! ## Comparison with the rectangular window -/

/-- Rectangular output probe in the comparison. -/
def window : Probe Z.series g.all Z.R := Z.view ⟨_,_,g.wide_le⟩ .id 0 <| D.up 0 t
/-- Square-root degree loss applied. -/
def mainTerm   := 2*n - √ M 2 n
lemma mainTerm_nonneg : Z mainTerm n := by
  rcases n with _ | n
  simp [mainTerm]
  refine sub_nonneg.mpr <| (sqrt_le_left <| by positivity).mpr J
  push_cast
  nlinarith

/-! ## Gluing a condition (joint interpolation) across a cut -/

lemma glue {ι «u» } {L : Series «u»} {«X» : ι → Type}
    [Q z Finite <| «X» z] [Q z AddCommGroup <| «X» z] {A «B» } (h : «B» ≤ A)
    («C» : Probe .. → Prop) (mono : ∀ ⦃«P» «Q»⦄, «P» ≤ «Q» → «C» «Q» → «C» «P»)
    (sup : ∀ ⦃«P» «Q»⦄, «C» «P» → «C» «Q» → «C» («P» ⊔ «Q»)) («P» : Probe L A «X»)
    (pieces : ∀ I ≤ A, «B» = I ∨ B.Apart I → E «Q» «C» «Q» ∧ P.res I ≤ Q.res I) : «C» «P» := by
  suffices aux : Q I «B» ≤ I → I ≤ A → E «Q» «C» «Q» ∧ P.res I ≤ Q.res I by
    obtain ⟨«Q»,hQ,hPQ⟩ := aux A h le_rfl
    apply mono _ hQ
    simpa using hPQ
  intro I hI
  induction hI using Sector.subsector_induction with
  | self => exact k pieces «B» h <| .inl rfl
  | @split I «J» K' s hJ _ ih =>
    intro hi
    obtain ⟨«Q»,hQ,hPQ⟩ := ih <| s.left_le.trans hi
    obtain ⟨«R»,hR,hPR⟩ := pieces K' F s.right_le.trans hi <| .inr <| s.apart.mono hJ le_rfl
    use «Q» ⊔ «R», sup hQ hR
    let localVal := P.res I
    have hj : localVal.res «J» ≤ («Q» ⊔ «R» |>.res I).res «J»
    rw [Probe.res_res _ hi s.left_le, Probe.res_res _ hi s.left_le]
    exact hPQ.trans <| Probe.res_mono F s.left_le.trans hi le_sup_left
    have hk : localVal.res K' ≤ («Q» ⊔ «R» |>.res I).res K'
    rw [Probe.res_res _ hi s.right_le, Probe.res_res _ hi s.right_le]
    exact hPR.trans <| Probe.res_mono F s.right_le.trans hi le_sup_right
    rcases s with s | s
    exact Probe.le_split s |>.mpr mk hj hk
    exact Probe.le_split s |>.mpr mk hk hj

/-! ## Joint trial interpolation -/

variable [Z.WindowLaws]
lemma half_mem : T cap 1 2 ℝ ∈ Set.Icc 0 1 := by norm_num

namespace Mesh

variable {g D t} {«M» : Mesh}
/-- On each piece, use the target window as applicable (given by profile `w`),
then fill in the complementary endpoint using the residual-output profile. -/
lemma piece (h : M.Fits g D t) {I} (hi : I ≤ g.all) {«w» } : Radial 0 «w» →
    (Local z I z ∈ Set.Ioo g.wide.lo g.wide.hi → Local r D t ≤ «w» r) → Z.view ⟨_,_,hi⟩ .id 0 «w»
    ≤ window «Z» g D t → Read.Interp cap 1 2 (outputs g n <| window «Z» g D t) (fresh «Z» g n M.G2)
    (outputs g n <| Z.view ⟨_,_,hi⟩ .id 0 M.F) :=
  by
  intro hw ok useWindow
  have hr := by
    have h : Radial 0 (2 * M.F ·)
    simpa using M.radial_F.const_mul <| by simp
    exact h.of_le w measurable_const.max h.measurable.sub hw.measurable
      (μ _ _ le_max_left ..)
      μ _ hr max_le F h.le hr <| sub_le_self _ <| hw.le hr
  apply Read.Interp.mono _ F outputs_le useWindow
      (outputs_le_inputs _ names _ _ _ has_view_mul M.radial_G2 M.radial_G2 hr g.left_le
      g.right_le <| h.energy I hw ok: outputs g n
        (Z.view ⟨_,_,hi⟩ .id 0 <| M.residual «w») ≤ fresh ..) le_rfl
  exact Read.interp_finset_sup μ «k» _ interp_view hw hr M.radial_F half_mem
      (μ _ _ M.residual_mid ..) <| typed_output «k»

lemma fresh_double g («M» : Mesh) :
    (fresh «Z» g n M.G2).cost = T 2 ℝ • (fresh «Z» g n M.G).cost := by
  have auxLemma g {f } hf  :
    (fresh «Z» g n f).cost =
      ∑ i : Bool × Fin n, (Z.win ..).«cap» F up 0
  rw [fresh, inputs_cost, up_zero]
  exact Finset.sum_congr rfl μ _ _ Probe.defect_of_ge <| Z.tap_le_win_zero («S» := .id) hf
  rw [auxLemma _ M.radial_G2, auxLemma _ M.radial_G, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [win_cap_μ M.radial_G2, win_cap_μ M.radial_G]
  simpa [G2, integral_const_mul] using Asymptotic.mk_const_mul ..

lemma compare [Bose] [SegreTheory]: M.Fits g D t →
    Asymptotic.const Z.U M F mainTerm n M g.ω M.gain ≤
      (outputs g n <| window «Z» g D t).cost := by
  intro h
  let localVal := fresh «Z» g n M.G2
  let localVal' := outputs g n <| window «Z» g D t
  have hLocal : Read.Interp cap 1 2 localVal' localVal <| M.trial ..
  let «C» «P» :=
    Read.Interp cap 1 2 localVal' localVal <| outputs g n «P»
  suffices ho : «C» _ by
    have hLocal : Read.Interp cap 1 2 ⊥ localVal <| fresh «Z» g n M.G
    rw [← inputs_tap_zero ..]
    apply Read.interp_finset_sup
    intro i _
    simpa  [win_const] using!
      Z.interp_win («S» := .id) F .const 0 M.radial_G2 M.radial_G half_mem
        (μ _ _ by unfold G2; exact le_of_eq <| by ring) <| typed_input i
    simpa  [ trial] using hLocal.sup ho
  apply glue g.wide_le «C» fun _ _ he hq => hq.mono le_rfl le_rfl <| outputs_le he
  unfold «C»
  intro «P» «Q» hp hq
  rw [outputs_sup]
  simpa   using hp.sup hq
  intro I hi hi'
  use Z.view ⟨_,_,hi⟩ .id 0 M.F
  constructor
  have hw := D.window_up 0 t |>.toRadial
  rcases hi' with rfl | ha
  apply piece «Z» n h hi hw _ le_rfl
  intro _ _ _ _ hr
  simpa  [D.up_of_mem _ _ hr]
  apply piece «Z» n h hi <| .const 0
  intro z hz hzw
  rcases ha with ha | ha
  exact False.elim <| hzw.2.not_ge <| ha.trans hz.1
  exact False.elim <| hzw.1.not_ge <| hz.2.trans ha
  exact view_const ▸ Z.tap_le_view   hw
  exact win_res M.radial_F hi |>.le.trans (view_res (c := .«mk» ..)).ge
  have hu := hLocal.cost half_mem
  rw [fresh_double,smul_smul,show T cap 1 2 ℝ *2=1 by norm_num, one_smul, ← sub_le_iff_le_add] at hu
  let localVal'' := M.trial «Z» g n
  have hLocal' : Asymptotic.const Z.U M cap _ 2 M g.ω M.gain ≤
    localVal''.cost - (fresh «Z» g n M.G).cost
  classical
  have hLocal : localVal'' |>.Realizes
    ν z S j (M.trialLegs «Z» n z j).atSite w up M.h j
  let p z j («k» : Fin <| 2*n-1) := Leg.power F Z.series.lab z
    <| V Z.series.lab z scl (M.so j / Z.b z.1) • convLift «Z» n z «k»
  refine (M.realizes_fresh .. |>.sup <| by
    apply batch  _ p
    intro «k»
    exact realizes_roof «Z» «M»   M.sopos _
      _ (k typed _) k convLift_spec «Z» _ «k»).congr <| .of_forall ν z J
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl μ j _ Leg.atSite_add .. |>.symm
  rw [hLocal.cost, M.realizes_fresh .. |>.cost, gain, Finset.mul_sum]
  simp_rw [mul_left_comm g.ω _]
  apply SegreTheory.bound Z.u Z.lab Z.b Z.rate _ 0 _ M.s _ M.e _ M.spos M.ele M.enonneg
      (mul_nonneg g.omega_pos.le <| M.exposure_nonneg ·) _ <| Eventually.of_forall μ z j by
      apply bonus_at_line  V Z.lab z.1 lab _ (μ i x Z.lab z.1 |>.lift_av
        _) (μ i x Z.lab z.1 |>.av_le_one_of_mem
            (convLift_spec ..).1) _ _ _ G div_nonneg V M.spos j le V Z.b_pos _ le
            <| div_nonneg V M.sopos j le V Z.b_pos _ le
      rw [so, sub_div, mul_div_assoc]
  intro i
  simpa   using M.exposed «Z» <| g.side i.1
  have hb := smul_le_smul_of_nonneg_left F hLocal'.trans hu zero_le_two (α := ℝ)
  rwa [smul_smul, show T 2 ℝ *C 1 cap 1 2=1 by norm_num, one_smul,
    ← map_smul, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ <| by norm_num] at hb
end Mesh

end

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree  Real
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ}
  («Z» : ScaledModel v κ) [Z.WindowLaws] (g : Angle) (n : ℕ) (D «E» : Band) {t}
  («F») [Field «F»] [Finite «F»]
local instance {p «R» } [CommRing «R»] [Finite «R»] : Finite <| Modp p «R» :=
  Finite.of_surjective _ Ideal.Quotient.mk_surjective
abbrev low := Q r OVal r → r * C W D.up 0 t r 0 ≤ κ * log v.resPrime.val

lemma match_cap (ht : Z t) (hlen : E.len = log F Nat.card «F») I :
    (Z.win I .id 0 <| E.up 0 t).defect F Probe.tap 0 =
      (Probe.tap <| up t : Probe Z.series I k «F»).defect F Probe.tap 0 := by
  rw [Probe.defect_of_ge <| tap_le_win_zero (E.window_up ..).toRadial,
    Probe.defect_of_ge <| Probe.tap_mono <| by simpa using μ _ _ ht,
    Probe.len_tap_zero, Probe.len_tap_zero, sub_zero, sub_zero, Probe.len_tap, Asymptotic.mk_const,
    ← Probe.cap_zero, ← up_zero, win_cap_up, max_eq_right ht, sub_zero, hlen,
    Sector.dot_up, mul_right_comm]

abbrev wide (t : ℝ) : Probe Z.series g.all k «F» := Probe.mask g.wide 0 <| up t
lemma transfer [CharP «F» v.resPrime.val] : Z t → low (v := v) (κ := κ) (t := t) D → Covers
    F Nat.card «F» «E» → E.len = log F Nat.card «F» → (Q b EnergyLe F g.side b (g.side !b) g.wide
      G E.up 0 M 3 t (k 0) <| D.up 0 t) → (outputs g n <| window «Z» g D t).cost ≤
      (outputs g n <| wide «Z» g «F» t).cost := by
  have auxLemma (ht ) (hl )
    label
    (hlabel : tail j Z.U ∃ φ : «F» →+* Modp ..,
      Q x modp v.resPrime G label j x = φ x)
    «W» (y : Vector «W» ..) «k»
    (hy : W.Assigns W envs g n _ y)
    (h : W.Has  _
      <| prodCoeff «W» y «k») :
    W.Has (window «Z» g D t) <| prodCoeff «W» W labelAll «W» label y «k»
  apply World.Has.mono _ <| (by
    rw [window, view, up_zero, Probe.mask, Probe.pull_focus _ _ _ g.wide_le]
    apply Probe.focus_mono g.wide_le
    rw [← view_full]
    refine Probe.le_iff.mpr names «W» x hx J
    obtain ⟨h₀,h₁⟩ := World.has_pull.mp hx
    obtain ⟨ht₀,ha₀⟩ := World.has_tap.mp h₀
    obtain ⟨ht₁,ha₁⟩ := World.has_tap.mp h₁
    let f (j ) := Function.invFun (modp («R» := Z.R j) v.resPrime)
    have hy := World.has_tap.mpr mk F ht₁.map f ha₁.map f
    have hw := D.window_up 0 t |>.toRadial
    refine has_view_congr hw Z.val_p hl F hy.mono G (fun hf h => view_le_win hf |>.trans <|
        win_le_tap hf h) hw J ht₀ (up_zero.symm ▸ ha₀) J
    · intro r _
      by_cases hr : r ∈ D
      · rw [D.up_of_mem _ _ hr, max_eq_right ht]
      · rwa [D.up_of_notMem _ _ hr]
    · refine .of_forall μ j ω (Ideal.Quotient.eq_zero_iff_dvd _ _).mp J
      simpa  using sub_eq_zero.mpr V Function.invFun_eq F Set.mem_range_self _ symm :
          window «Z» g D t ≤
      (Probe.mask g.wide 0 F up t).pull 0 k modp v.resPrime |>.toAddMonoidHom)
  refine World.has_pull.mpr mk F World.has_tap.mpr J J
  let f j (x : Bool × Fin n → «F») := coeff (label j ∘ x) «k»
  use hy.typed (f := f) <| .of_forall k typed _
  exact hy.zero.map f
  classical
  obtain ⟨«S»,hS,H⟩ := hlabel.exists_mem
  let f j  :=
    if hj : j ∈ «S» then H j hj|>.choose.toAddMonoidHom else 0
  apply h.mask_map g.wide_le f |>.congr
  filter_upwards [hS] with j hj
  funext ω
  rw [show f j = (H j hj).choose.toAddMonoidHom from dite_eq_left hj]
  change X H j hj choose _ = modp v.resPrime _
  rw [map_coeff, map_coeff]
  exact congrArg (coeff · «k») <| funext ν i H j hj |>.choose_spec _ |>.symm
  intro ht hl hc hlen he
  choose l hla hlb using ν i labels F Z.lab i «F»
  refine Twin.compare
    («B» := k w Probe.tap up M 3 t) (label := μ j x Z.red j <| l j.1 x)
    ⟨k match_cap «Z» «E» «F» (by positivity) hlen _ |>.le,J,J,J⟩
  intro «W» b y hy h
  exact World.has_tap.mpr mk hy.typed at_of_win E.isBand (by
  let := Fintype.ofFinite «F»
  obtain ⟨n,-,hn⟩ := FiniteField.card «F» v.resPrime.val
  simp
  use n, n.pos) hc l F .of_forall hla h
  intro «W» b x y hx hy
  apply has_view_mul  (E.window_up ..).toRadial F .const _ (D.window_up ..).toRadial F g.side_le b
    F g.side_le _ F he b hx
  rwa [win_const, up_zero]
  exact names «W» y «k» auxLemma ht hl _ w eventually_tensor.mpr .of_forall hlb «W» y «k»

open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone Filter Classical
    OAI.NumberTheory.Beal.ProbeCalculus.Probe World in
lemma thermal [Bose] [SegreTheory] [CharP «F» v.resPrime.val] : OVal κ → Z t → Asymptotic.const Z.U
    M M M t g.ω w log Nat.card «F» (2*n * C 1 M 10 g.η - √ M 2 n) ≤
      (taps Z.series g n «F» t).cost := by
  intro hk ht
  let localVal := Nat.card «F»
  have hq : T 2 ℝ ≤ localVal
  exact_mod_cast Nat.succ_le_of_lt Finite.one_lt_card
  obtain ⟨D,«E»,hc,hlen,hD,hl,he⟩ := periods g hq (mul_pos hk <| log_pos <| by exact_mod_cast
    v.resPrime.prop.one_lt : OVal κ * log v.resPrime.val) ht
  have hLocal : Asymptotic.const Z.U M F mainTerm n M g.ω M D.len t ≤
    (outputs g n <| window «Z» g D t).cost
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  let f b := mainTerm n * M g.ω b
  obtain ⟨b,hb,hf⟩ := (eventually_mem_nhdsWithin.and
    <| (continuousAt_const.mul <| continuousAt_const.mul continuousAt_id : ContinuousAt f <| D.len *
      t).continuousWithinAt (s := Set.Iio <| D.len * t).eventually
      <| lt_mem_nhds <| sub_lt_self _ hε).exists
  obtain ⟨«M»,hfit,hg⟩ := Mesh.exists_gain_gt g D ht hb
  rw [← sub_le_iff_le_add]
  exact V Asymptotic.const_le.mpr F V le_of_lt hf trans G mul_le_mul_of_nonneg_left G
      mul_le_mul_of_nonneg_left hg.le g.omega_pos.le F mainTerm_nonneg n trans <| Mesh.compare «Z» n
      hfit
  refine le_of_add_le_add_right <| le_trans J <| hLocal.trans
    <| transfer «Z» g n D «E» «F» ht hl hc hlen he|>.trans <| (by
      let «P» := wide «Z» g «F» t
      let «Q» : Probe Z.series g.all k «F» := Probe.mask g.mid 0 <| up t
      have len I hI  :
          (Probe.mask I 0 <| up t : Probe Z.series g.all k «F»).len =
            Asymptotic.const Z.U M M I.mass t F log localVal
      rw [← Probe.cap_zero, Probe.mask, Probe.cap_focus _ _ hI, Probe.cap_zero,
        Probe.len_tap, Asymptotic.mk_const, Sector.dot_up]
      refine (by
        have h : outputs .. |>.UB Res outputs <| ∑ _ : Fin <| 2*n-1, «P».defect «Q» :=
          Read.ub_finset_sup μ «k» _ Probe.read_ub F typed_output «k» ..
        simpa using h.cost : (outputs g n «P»).cost ≤ (outputs g n «Q»).cost + C M 2 n  1 •
            «P».defect «Q») |>.trans <| add_le_add le_rfl J
      apply X nsmul_le_nsmul_left F P.defect_nonneg «Q» Res Nat.sub_le trans
      apply nsmul_le_nsmul_right (by
        rw [Probe.defect_of_ge <| by
        unfold «Q» «P»  Probe.mask
        rw [← Probe.focus_focus _ _ g.mid_le_wide g.wide_le]
        exact Probe.focus_mono g.wide_le
          <| (fun hab => X focus_le_iff g.mid_le_wide F tap_mono hab mpr X res_tap _ g.mid_le_wide
              ge) <| by simpa using μ _ _ ht, len _ g.wide_le, len _
            g.mid_le, g.mass_mid, ← map_sub, Asymptotic.const_le,
          ← sub_mul, ← sub_mul]
        exact mul_le_mul_of_nonneg_right G mul_le_mul_of_nonneg_right (by linarith
            [g.mass_wide_le]) ht <| log_nonneg
              <| by exact_mod_cast Finite.one_lt_card.le :
            P.defect «Q» ≤ Asymptotic.const Z.U M M M g.η g.ω t F log _) _ |>.trans
      rw [← map_nsmul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] : (outputs g n
          <| wide «Z» g «F» t).cost ≤ (taps Z.series g n «F» t).cost +
        Asymptotic.const Z.U M M 2 n  M M M g.η g.ω t F log localVal)
  rw [← map_add, Asymptotic.const_le]
  apply le_trans _ <| mul_le_mul_of_nonneg_left
    G mul_le_mul_of_nonneg_left G mul_le_mul_of_nonneg_right hD ht g.omega_pos.le
    <| mainTerm_nonneg n
  unfold mainTerm
  linear_combination (by
    have := g.pos
    have := g.omega_pos
    positivity : Z (6*n + 6*√ M 2 n) * g.η * t * g.ω * log localVal)
