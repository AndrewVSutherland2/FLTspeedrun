-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.JetBounds.JetLaws
import OAI.NumberTheory.Beal.Calibration.TaperRamp
import OAI.NumberTheory.Beal.ProbeCalculus.Residue
import OAI.NumberTheory.Beal.Calibration.PrimedEval
import OAI.NumberTheory.Beal.Packet.Bounds
import OAI.NumberTheory.Beal.Calibration.TaperCollect
import OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound

noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Taper
open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral
variable {K : Type} [Field K] [NumberField K]
theorem radical_of_unramified {p : ℕ} (hp : p.Prime)
    (hu : ¬(p : ℤ) ∣ discr K) : IsRadical (p : 𝓞 K) := by
  intro n x h
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  suffices ht : IsIntegral .. by
    use .mk _ ht, RingOfIntegers.ext <| (mul_div_cancel₀ _ hp0).symm
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_div₀, div_le_one <| w.abv.pos hp0]
  by_cases  w.resPrime.val = p
  subst p
  have he : w.e = 1 := ((not_dvd_discr_iff_isUnramifiedIn K _ <| Nat.prime_iff_prime_int.mp hp).mp
    hu).ramificationIdx_eq_one ⟨w.under_int.symm⟩
  have hx  := Ideal.IsPrime.mem_of_pow_mem inferInstance n
    <| Ideal.mem_of_dvd _ h w.resPrime_mem
  rw [w.abv_resPrime]
  simpa [by simpa  [he] using w.step_pow_e] using (w.mem_pow_iff x 1).mp <| by simpa
  simpa  [by
    simpa using (w.abv_eq_one_iff p).mpr <| by rwa [w.prime_mem_iff p hp]] using w.abv_le_one x

structure Aux (s : Input K) (v : FinPlace K) y  where
  unram : v.abv (discr K) = 1
  simple : s.band.hi ≤ v.resPrime.val * s.band.lo
  large : s.band.hi ≤ Real.log v.resPrime.val
  unit : v.abv (s.x y) = 1

theorem Aux.radical {s } {v : FinPlace K} {y } (h : Aux s v y) :
    IsRadical (v.resPrime.val : 𝓞 K) := by
  apply radical_of_unramified v.resPrime.property
  rw [← v.intCast_mem, ← v.abv_eq_one_iff]
  simpa using h.unram

theorem exists_aux (s : Input K) : ∃ v y, Aux s v y := by
  obtain ⟨y,hy⟩ := Function.ne_iff.mp s.x_ne_zero
  obtain ⟨b,hb⟩ := ((eventually_cofinite.mp <| (Place.eventually_iff_fin.mp <| Place.eventually_one
    <| Int.cast_ne_zero.mpr
      <| discr_ne_zero K).and <| Place.eventually_iff_fin.mp
        <| Place.eventually_one (x := (s.x y : K)) <| by simp_all).image fun v => (v.resPrime.val :
          ℝ)).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt <| max b _
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes N
  let := Fact.mk hp'
  obtain ⟨v,hv⟩ := (Classical.ofNonempty : PPlace K p)
  have h := hN.trans_le <| show (N : ℝ) ≤ v.resPrime.val by simp_all
  rw [max_lt_iff, max_lt_iff] at h
  have hg  :=
    of_not_not fun he => h.1.not_ge <| hb ⟨v,he,rfl⟩
  use v, y, hg.1, (div_le_iff₀ s.band.pos).mp h.2.1.le, (Real.le_log_iff_exp_le <| lt_trans
    (Real.exp_pos _) h.2.2).mpr h.2.2.le, hg.2

section
open ProbeCalculus Cone
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {q : ℕ} {a : Angle} {D : Band} {H : ℝ} {N : ℕ} [NeZero N] (J : L.TaperPack a D H N)

/-- The taper jet in slot τ at batch coordinate i. -/
def piece (i : Fin q) τ := J.jet τ (top₁ a H i) <| top₂ a H i
/-- Combine all slots and add floor d. -/
def crop (i : Fin q) d :=
  Finset.univ.sup' Finset.univ_nonempty (piece J i) ⊔ Probe.tap (up d)

theorem piece_le (h : 0 < H) (i : Fin q) τ : piece J i τ ≤ Probe.tap (up H) := by
  obtain ⟨h₁,h₂,h₃⟩ := tops a h i
  exact (J.ceil τ h₁ h₂ h₃).trans <| Probe.tap_mono <| by simp_all

variable {d : ℝ}
theorem crop_le (h : 0 < H) (i : Fin q) (hd : d ≤ H) : crop J i d ≤ Probe.tap (up H) :=
  sup_le ((Finset.sup'_le_iff ..).mpr fun τ _ => piece_le J h i τ)
    <| Probe.tap_mono <| by simp_all

theorem rebate_le [IsGalois ℚ K] (h : 0 < H) (i : Fin q) (hd : 0 ≤ d) :
    Asymptotic.const L.U (a.ω * rebate a D (Module.finrank ℚ K) H d i) ≤
      (crop J i d).cap (up d) := by
  change _ ≤ (Finset.univ.sup' Finset.univ_nonempty <| piece J i).defect _
  unfold piece
  rw [J.joint _ _ _ (fun _ _ => tops a h i) hd, Asymptotic.const_le, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, nsmul_eq_mul, rebate,
    show top₁ .. + top₂ .. - 2 * d = top₁ .. - d + (top₂ .. - d) by ring,
    mul_comm _ D.len, mul_assoc D.len,  mul_assoc a.ω]
  have hω := a.omega_pos
  have hD := D.len_pos
  gcongr <;> exact le_max_left ..

variable {x : W.Val (fun _ => 𝓞 K)}
theorem has_piece_of_unit (h : 0 < H) (i : Fin q) τ (c : 𝓞 K)
    (hc : v.abv (τ⁻¹ c) = 1) (hx : W.HasTapMod a.cut d 0 x)
    (hx' : W.HasResidue ((piece J i τ).focus a.all 0) <| c • x) :
    W.HasResidue ((piece J i τ).focus a.all 0) x := by
  obtain ⟨h₁,h₂,h₃⟩ := tops a h i
  unfold piece World.HasResidue 
  rw [← J.unit τ c hc h₁ h₂ h₃, ← Probe.pull_focus _ _ _ a.mid_le, World.has_pull]
  use World.has_tap.mpr ⟨hx.typed.map _, hx.floor.map _⟩
  assumption

theorem has_crop (i : Fin q) (hx : W.HasTapMod a.cut d 0 x)
    (hx' : ∀ τ, W.HasResidue ((piece J i τ).focus a.all 0) x) :
    W.HasResidue ((crop J i d).focus a.all 0) x := by
  rw [World.HasResidue, crop, Probe.focus_sup _ _ _ a.mid_le,
    Finset.apply_sup'_eq_sup'_comp _ (fun P => Probe.focus P ..)
      fun P Q => Probe.focus_sup P Q 0 a.mid_le,
    World.has_sup, World.has_sup']
  use fun τ _ => hx' τ, hx.hasResidue_exact le_rfl
end

open ProbeCalculus Cone WindowPrice
open scoped BigOperators
variable {s : Input K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)

section
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
open scoped Matrix
/-- Packet carrying slot τ at index x. -/
def packet (s : Input K) (x : A) (τ : Gal(K/ℚ)) : A × Letter s.m :=
  (x, .inl <| .inl <| s.slot τ)

/-- Signal after transformation at the gate input. -/
def signal (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) (z : S.P.Assign)  :=
  let i := packet s j.1 τ
  (S.P.stage.M *ᵥ (S.P.leaf i).sig (z i b)) j.2

def tintWin (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool)  :=
  Win.marker _ (fun z => τ⁻¹ • signal ..)
    <| (S.P.typed_proj (packet s j.1 τ) b).post
      fun x => τ⁻¹ • (S.P.stage.M *ᵥ (S.P.leaf _).sig x) j.2

/-- Read all transformed leaves through the ramp. -/
def tint (H : ℝ)  :=
  Finset.univ.sup fun j => Finset.univ.sup fun τ => Finset.univ.sup fun b =>
    (tintWin S j τ b).read L (S.P.angle.leaf S.band) (ramp H j.2) 0

variable {L} {W : World L.series} {z : W.Val (fun _ => S.P.Assign)}
theorem realizesProfile_signal {H } (ht : W.Sees (tint S L H) z)
    j τ b :
    L.RealizesProfile W (.full <| S.P.angle.side b)
      ((S.P.angle.leaf S.band).up 0 <| ramp H j.2)
      fun i w => τ⁻¹ • signal S j τ b (z i w) := by
  simp only [tint, World.sees_finset_sup, Win.sees_read, Band.lid_zero, Finset.mem_univ,
    forall_true_left] at ht
  exact (((ht.2 j).2 τ).2 b).2

variable (L) [L.WindowLaws]
/-- The transformed readings at the original height cost nothing extra. -/
theorem low_le j τ b :
    (tintWin S j τ b).read L (S.P.angle.leaf S.band) S.top 0 ≤ S.newMarks.read L := by
  intro W z hz
  rw [Win.sees_read, Band.lid_zero]
  use hz.assigns
  simp only [S.newMarks_eq_sum, Test.read_sum, World.sees_finset_sup,
    Packet.sees_marker, Finset.mem_univ, forall_true_left] at hz
  let x k i w := τ⁻¹ • S.P.sig (packet s j.1 τ) b k <| z i w
  have hx k  := ((hz.2 j.1).2 τ).2 b k
  refine (.sum fun k _ => (hx k).smul ((S.P.angle.leaf S.band).window_up ..).toRadial _ :
    L.RealizesProfile W _ _ <| ∑ k, (τ⁻¹ • S.P.stage.M j.2 k) • x k).congr <| .of_forall fun i =>
      funext fun w => ?_
  change _ = τ⁻¹ • signal ..
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, signal, Matrix.mulVec,
    dotProduct, Finset.smul_sum, smul_mul']
  rfl

/-- Leaf charge to upgrade from today's markers. -/
theorem tint_ub [IsGalois ℚ K] H :
    (tint S L H).UB (S.newMarks.read L)
      <| Asymptotic.const L.U <| ∑ j : A × Fin q,
        S.P.angle.ω * charge S.P.angle S.band (Module.finrank ℚ K) H S.top j.2 := by
  apply collect
  intro j
  rw [show S.P.angle.ω * charge .. =
      Fintype.card Gal(K/ℚ) * (Fintype.card Bool *
        (S.P.angle.ω * (S.P.angle.leaf S.band).len * max (ramp H j.2 - S.top) 0)) by
    rw [charge, Fintype.card_bool, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    grind]
  refine collect_const fun τ => collect_const fun b => ?_
  rw [(S.P.angle.mass_side b).symm]
  refine ((tintWin ..).read_ub_top L (le_max_right ..) ?_).mono le_rfl <| low_le S L j τ b
  grind
end

section
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {H : ℝ} {N : ℕ} [NeZero N] (J : L.TaperPack S.P.angle S.band H N)

section
variable {W : World L.series} {z : W.Val (fun _ => S.P.Assign)}
variable (h : 0 < H) (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
  (ht : W.Sees (tint S L H) z)
include h hδ ht
theorem out x k τ :
    W.HasResidue ((piece J k τ).focus S.P.angle.all 0)
      fun n w => S.P.out (packet s x τ) k <| z n w := by
  obtain ⟨ha,hb,hc⟩ := tops S.P.angle h k
  have leaf i b := realizesProfile_signal S ht (x,i) τ b
  unfold Packet.out Stage.gate 
  refine World.hasResidue_pointwise_sum fun i _ => World.hasResidue_pointwise_sum fun j _ => ?_
  have send c := J.supply τ c  
    (leaf i false) (leaf j true) ha hb hc (ramp_nonneg h i) <| ramp_nonneg h j
  split_ifs with he he'
  simpa   using! send 1 <| .inl <| tops_feed S.P.angle h he
  exact send S.P.stage.δ <| .inr ⟨hδ,tops_wrap S.P.angle he'⟩
  exact World.hasResidue_zero

theorem primed j τ :
    W.HasResidue ((piece J j.2 τ).focus S.P.angle.all 0)
      fun n w => S.X j (z n w) <| .inl <| s.slot τ := by
  obtain ⟨ha,hb,hc⟩ := tops S.P.angle h j.2
  have hp : (piece ..).ScalarStable := fun c => J.stable τ c ha hb hc
  exact World.hasResidue_pointwise_sum fun x _ =>
    (out S J h hδ ht ..).smul (hp.focus S.P.angle.mid_le) _

/-- The reserve row to fill in last. -/
def endpoint (s : Input K) (y : Fin 2) : Letter s.m := .inl <| .inr y
variable {U t : ℝ}
omit [NeZero N] h hδ ht in
/-- Rearrange the cipher row to isolate the endpoint coefficient. -/
theorem cipher_gap j y (reserve : ∀ i ≠ endpoint s y ,
      W.HasTapMod S.P.angle.cut H N
        fun n w => S.resp (.pure s U t) j (z n w) i)
    k :
    W.HasTapMod S.P.angle.cut H N fun n w =>
      S.X j (z n w) (.inl k) - s.L k y * S.X j (z n w) (.inr y) := by
  have ck := reserve (.inl <| .inl k) <| by simp [endpoint]
  simp  [S.resp_pure, Sum.elim_inl, cipherVal, smul_eq_mul] at ck
  refine (ck.add (by
    apply World.hasTapMod_pointwise_sum
    intro l hl
    have rl := reserve (.inl <| .inr l) <| by simpa [endpoint] using by grind
    simp  [S.resp_pure, Sum.elim_inl, Sum.elim_inr] at rl
    apply rl.mul_left : W.HasTapMod S.P.angle.cut H N fun n w =>
      ∑ l ∈ Finset.univ.erase y, s.L k l * S.X ..)).congr <| .of_forall fun n => funext fun w => ?_
  simp

/-- The endpoint response gets all taper jets. -/
theorem harvest j {y } (hv : Aux s v y) {d }
    (floor : W.HasTapMod S.P.angle.cut d 0
      fun n w => S.resp (.pure s U t) j (z n w) <| endpoint s y)
    (reserve : ∀ i ≠ endpoint s y ,
      W.HasTapMod S.P.angle.cut H N fun n w => S.resp (.pure s U t) j (z n w) i) :
    W.HasResidue ((crop J j.2 d).focus S.P.angle.all 0)
      fun n w => S.resp (.pure s U t) j (z n w) <| endpoint s y := by
  simp  [S.resp_pure, endpoint, Sum.elim_inl, Sum.elim_inr] at floor ⊢
  apply has_crop J _ floor
  intro τ
  refine has_piece_of_unit J h j.2 τ (s.L (s.slot τ) y) ?_ floor ?_
  rw [s.slot_eq]; simpa using hv.unit
  let x i n w := S.X j (z n w) i
  have hx : W.HasResidue ((piece J j.2 τ).focus ..)
      <| x _ - s.L .. • x _ :=
    (cipher_gap S j y reserve <| s.slot τ).hasResidue dvd_rfl <| piece_le J h _ _
  have hp : W.HasResidue _ <| x _ :=
    primed S J h hδ ht j τ
  simpa   using hp.sub hx
end

variable {y : Fin 2} {U t : ℝ}
include J
/-- After the move taps and taper requests, buying the reserve costs at
most nominal capacity minus the rebate. -/
theorem reserve_ub [IsGalois ℚ K]
    (h : 0 < H) (hv : Aux s v y) (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    ((S.reserve a N H).read L).UB ((S.taps a).read L ⊔ tint S L H)
      <| Asymptotic.const L.U <| S.denom * S.resCost a N H -
        ∑ j : A × Fin q, S.P.angle.ω *
          rebate S.P.angle S.band (Module.finrank ℚ K) H (S.d j.1 + t) j.2 := by
  intro a
  rw [S.reserve_eq, S.denom_mul_resCost, ← Finset.sum_sub_distrib]
  simp only [Test.read_sum]
  apply collect
  intro j
  let f i z := S.resp a j z i
  let c := S.P.angle.cut
  have cm : S.P.angle.ω = c.J.mass := S.P.angle.mass_mid.symm
  have ft i : S.P.env.Typed c.I <| f i := S.P.typed _
  let d i := S.d j.1 + a.h i
  have free i : Read.tapMod c (d i) N (f i) ≤ (S.taps a).read L ⊔ tint S L H
  refine le_sup_of_le_left <| Read.le_iff.mpr fun W z hz => ?_
  exact World.sees_tapMod_of (ft i) hz.assigns <| ((State.sees_taps.mp hz).2 ..).dvd <| dvd_zero _
  have dh i : d i ≤ H := (hd ..).2
  let k := endpoint s y
  apply last_rebate k
  intro i
  rw [State.ask, Test.read_tap, cm, ← mul_assoc]
  exact (Read.tapMod_grow (ft i) (dh i) <| NeZero.ne N).mono le_rfl <| free i
  intro R hR hothers
  rw [State.ask, Test.read_tap, map_sub]
  refine ((Read.tapMod_upgrade_probe  (ft k) (dh k) (NeZero.ne N) dvd_rfl
    le_sup_right <| crop_le J h _ <| dh k).mono le_rfl
      <| sup_le ((free k).trans hR) <| by
    intro W z hz
    rw [World.sees_read <| by exact .of_forall fun _ => (ft k).post _]
    use hz.assigns
    obtain ⟨ht,hr⟩ := World.sees_sup.mp <| hz.mono hR
    exact harvest S J h hδ hr j hv ((State.sees_taps.mp ht).2 ..)
      fun i hi => (State.sees_ask.mp <| hz.mono <| hothers i hi).2).weaken <| sub_le_sub ?_ ?_
  rw [cm, mul_assoc]
  exact rebate_le J h _ (hd j.1 k).1
end

variable {v : FinPlace K} {H : ℝ}
/-- Total normalized rebate minus charge, conservatively. -/
def gain (H t : ℝ)  :=
  2 * Module.finrank ℚ K * s.band.len * (S.top - 𝔼 x, S.d x - t) -
    waste S.P.angle s.band (Module.finrank ℚ K) H S.top q

variable [Nonempty A]
theorem total (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) t :
    ∑ j : A × Fin q, S.P.angle.ω *
      charge S.P.angle S.band (Module.finrank ℚ K) H S.top j.2 -
    ∑ j : A × Fin q, S.P.angle.ω *
      rebate S.P.angle S.band (Module.finrank ℚ K) H (S.d j.1 + t) j.2
    ≤ S.denom * - gain S H t := by
  let e  := Module.finrank ℚ K
  rw [(by
    rw [gain, Finset.expect_sub_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
      Finset.expect_add_distrib]
    simp_all [waste, State.band, Band.len_scale, e, neg_sub, sub_sub] : - gain .. = 𝔼 x,
      (waste S.P.angle S.band e H S.top q - 2 * e * S.band.len * (S.top - (S.d x + t)))), ←
        S.sum_eq_denom, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro x _
  simp only [← mul_sub, ← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (ramp_account S.P.angle S.band h hq hm (Nat.cast_nonneg _) _)
    S.P.angle.omega_pos.le

variable [IsGalois ℚ K] [JetAPI K] {y : Fin 2} {U t : ℝ}
omit [Fintype A] [Nonempty A] in
theorem pack (L : ScaledModel v <| H * S.κ) (h : 0 < H) (hv : Aux s v y)
    {N } [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N) :
    Nonempty <| L.TaperPack S.P.angle S.band H N := by
  have hk := mul_pos h S.κ_pos
  apply JetAPI.taper L hk hv.unram S.P.angle S.band _ H h _ N hN
  rw [State.band, Band.lo_scale, mul_left_comm _]
  exact mul_le_mul_of_nonneg_left hv.simple S.κ_pos.le
  simpa [State.band,  mul_assoc] using mul_le_mul_of_nonneg_left hv.large hk.le

theorem thermal (L : ScaledModel v <| H * S.κ) [L.WindowLaws]
    (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (hv : Aux s v y)
    (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ) {N } [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    L.testPrice.cost (S.oldMarks + S.taps a + S.reserve a N H) ≤
      L.testPrice.cost (S.marks + S.taps a) + S.denom * (S.resCost a N H - gain S H t) := by
  apply L.testPrice_le_of_ub
  obtain ⟨J⟩ := pack S L h hv hN
  rw [Test.read_add]
  refine ((Read.UB.trans (reserve_ub S J h hv hδ hd)
    <| (tint_ub ..).sup_left _).sup_left _ |>.mono le_rfl ?_).weaken ?_
  grind [State.marks, Test.read_add]
  rw [← map_add, Asymptotic.const_le]
  linear_combination total S h hq hm t
end OAI.NumberTheory.Beal.Calibration.Taper
