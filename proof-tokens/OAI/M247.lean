import OAI.M112
import OAI.NumberTheory.Beal.Calibration.PrimedEval
import OAI.NumberTheory.Beal.Packet.Bounds
import OAI.NumberTheory.Beal.ProbeCalculus.Residue
import OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound
-- From OAI/NumberTheory/Beal/Calibration/TaperRamp.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/TaperCollect.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/TaperThermal.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.Taper
section
variable {q}

/-- Depth to try to reach for a leaf. -/
def ramp (H : ℝ) (i : Fin q)  := H - H / q * i.val
variable (a : Angle) (H ) (i : Fin q)

/-- Depth received in output first jet. -/
def top₁ := C 1 a.η / 2 * B H G ramp H i

/-- Depth received in output second jet. -/
def top₂ := C 1 a.η / 2 * ramp H i
variable (a : Angle) (D : Band)

/-- Two-leaf charge at batch index i. -/
def charge e H «M»  (i : Fin q)  :=
  e * 2 * V a.leaf D len * max C G ramp H i «M» 0

/-- Two-jet rebate at index i (conservatively: subtract both layer capacities
through depth d, even if reporting a negative rebate). -/
def rebate e H d  (i : Fin q)  :=
  e * D.len * (top₁ a H i + top₂ a H i - 2 * d)

/-- Error bound for taper account. -/
def waste e H «M»  (q : ℕ)  :=
  e * B M D.len (H / q / 2 + «M»^2 / H + 2 * a.η * H) M M 6 a.η H
variable {H}

theorem ramp_nonneg (h : OVal H) (i : Fin q) : Z ramp H i := by
  have hq : OVal T q ℝ := Nat.cast_pos.mpr <| Fin.pos i
  rw [ramp, sub_nonneg]
  exact mul_le_mul_of_nonneg_left F Nat.cast_le.mpr i.isLt.le
    X div_pos h hq le |>.trans_eq <| div_mul_cancel₀ H hq.ne'

theorem ramp_le (h : OVal H) (i : Fin q) : ramp H i ≤ H := by
  apply sub_le_self
  positivity

theorem tops a (h : OVal H) (i : Fin q) :
    Z top₂ a H i ∧ top₂ a H i ≤ top₁ a H i ∧ top₁ a H i ≤ H := by
  have hl := ramp_nonneg h i
  have hm : Z 1 - a.η
  linarith [a.small]
  unfold top₁ top₂
  constructor
  positivity
  constructor
  apply mul_le_mul_of_nonneg_left <| le_add_of_nonneg_left h.le
  positivity
  linear_combination ramp_le h i / 2 + B H Res ramp * a.pos.le / 2
variable {i j «k» : Fin q}

theorem tops_feed a : OVal H → i.val + j.val = k.val → top₁ a H «k» ≤ C 1 a.η / 2 * (ramp H i
    + ramp H j) ∧
    top₂ a H «k» ≤ C 1 a.η / 2 * min G ramp H i G ramp H j := by
  intro h hk
  have eq : ramp H i + ramp H j = H + ramp H «k»
  rw [ramp, ramp, ramp, ← hk, Nat.cast_add]; ring
  rw [eq]
  use le_rfl, mul_le_mul_of_nonneg_left
    (le_min (by linarith [ramp_le h j]) <| by linarith [ramp_le h i]) <| by linarith [a.small]

theorem tops_wrap a : i.val + j.val = k.val + q → top₂ a H «k» ≤ C 1 a.η / 2 * (ramp H i
    + ramp H j) :=
  by
  intro hk
  have pq : OVal T q ℝ := Nat.cast_pos.mpr <| Fin.pos i
  rw [top₂, (by
    have hk' : i.val + j.val = T k.val ℝ + q
    exact_mod_cast hk
    grind [ramp] : ramp .. + ramp .. = ramp H «k»)]
def quad (H «M» z : ℝ)  := z * C H z / 2 + max C «M» z 0 ^ 2

theorem quad_step «M» z {«u» } : OVal «u» → z - H / 2 + 2 * max C «M» z 0 ≤
      «u»/2 + (quad H «M» C z «u» - quad H «M» z) / «u» := by
  intro hu
  rw [← sub_le_iff_le_add', le_div_iff₀ hu]
  unfold quad
  rcases le_total C «M» z 0 with hx|hx
  rw [max_eq_right hx]
  linear_combination sq_nonneg <| max C «M» C z «u» 0
  rw [max_eq_left hx, max_eq_left <| by linarith]
  linear_combination sq_nonneg «u»

/-- Accounting for one packet index, all slots and all batch coordinates. -/
theorem ramp_account a D (h : OVal H) (hq : OVal q) {«M» e }
    (hM : Z «M») (he : Z e) d :
    ∑ i : Fin q, (charge a D e H «M» i - rebate a D e H d i) ≤
      q * (waste a D e H «M» q - 2 * e * D.len * C «M» d) := by
  have hη := a.pos
  have hD := D.len_pos
  calc
    _ ≤ S i B M M e D.len B C Res ramp cap H 2 M 2 G max C «M» Res ramp 0 C M e B M M M D.len 2
        a.η H M M 6 a.η H M M M 2 e D.len C «M» d:= by
      apply Finset.sum_le_sum
      intro i _
      unfold charge rebate top₁ top₂
      linear_combination
        2 * e * max C Res ramp «M» 0 * a.leaf_len_le D
        + 2 * e * D.len * (by
        rw [add_max,sub_add_sub_cancel,sub_self, add_zero, max_comm] : max _ 0 = ramp .. - «M» + max
          _ 0) + 6 * e * a.η * max_le F X sub_le_self _ hM trans G ramp_le h i h.le
        + e * D.len * a.η * ramp_le h i + e * D.len * a.η * h.le / 2
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      unfold  waste
      linear_combination e * D.len * (by
        let «u» := H / q
        let f («k» : ℕ) := quad H «M» <| H - «u» * «k»
        have hends : f q - f 0 ≤ «M»^2
        simp [f, quad, show «u» * q = H from div_mul_cancel₀ _ <| by positivity, max_eq_left hM]
        let localVal := «u»/2
        calc
          _ ≤ ∑ i : Fin q, B localVal cap (f u i.val - f i.val) «u» := by
            apply Finset.sum_le_sum
            intro 
            simpa [f, ramp, mul_add, sub_sub] using quad_step «M» Res ramp <| by positivity
          _ = q * localVal + _ / «u» := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.sum_div, Fin.sum_univ_eq_sum_range ν «k» f u «k» - f «k»,
              Finset.sum_range_sub]
          _ ≤ q * localVal + «M»^2 / «u» := by gcongr
          _ = _ := by rw [div_div_eq_mul_div]; ring : ∑ i : Fin q, (ramp .. - H / 2 + 2 * max
              C «M» G ramp H i 0) ≤
          q * (H / q / 2 + «M»^2 / H))
end
open ProbeCalculus Cone
section

variable {ι «u» L}
  {«X» : ι → Type} [Q i Finite F «X» i] [Q i Nonempty F «X» i] {A : Q i Env F «X» i}
  {«J»} {«R» : «J» → Read L A} {e : «J» → ℝ} {«T»}

theorem collect' {s : Finset «J»} (h : Local j s V «R» j UB «T» <| Asymptotic.const «u» <| e j) :
    s.sup «R» |>.UB «T» <| Asymptotic.const «u» <| s.sum e := by
  simpa  using Read.ub_finset_sup h |>.mono le_rfl <| Finset.sup_le μ _ _ le_rfl
variable [Fintype «J»]

theorem collect (h : Q j «R» j |>.UB «T» <| Asymptotic.const «u» <| e j) :
    Finset.univ.sup «R» |>.UB «T» <| Asymptotic.const «u» <| S j e j := collect' μ j _ h j

theorem collect_const {c } (h : Q j «R» j |>.UB «T» <| Asymptotic.const «u» c) :
    Finset.univ.sup «R» |>.UB «T» <| Asymptotic.const «u» <| Fintype.card «J» * c := by
  simpa  using collect h

/-- Buy all requests, putting one of them last to claim a rebate. -/
theorem last_rebate {b } j (h : Q i «R» i |>.UB «T» <| Asymptotic.const «u» <| e i)
    (h' : Q «S» «T» ≤ «S» → (∀ i ≠ j , «R» i ≤ «S») →
      V «R» j UB «S» G Asymptotic.const «u» C F e j b) :
    Finset.univ.sup «R» |>.UB «T» <| Asymptotic.const «u» <| S i e i - b := by
  classical
  let s := Finset.univ.erase j
  rw [show Finset.univ = insert j s by simp [s],
    Finset.sup_insert, Finset.sum_insert <| by simp [s], add_sub_right_comm, map_add]
  apply ((h' _ le_sup_left μ i hi le_sup_of_le_right <| Finset.le_sup <| by simp
      [s,hi]).sup_right _ |>.mono le_rfl <| sup_le
        le_rfl le_sup_right).trans
  simpa  using (collect'  μ i _ h i).sup_left «T»
end
open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral
variable {K : Type} [Field K] [NumberField K]

theorem radical_of_unramified {p : ℕ} : p.Prime → ¬ T p ℤ ∣ discr K → IsRadical T p F 𝓞 K := by
  intro hp hu n x h
  have hp0 : T p K ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  suffices ht : IsIntegral .. by
    use .«mk» _ ht, RingOfIntegers.ext <| mul_div_cancel₀ _ hp0 |>.symm
  rw [FinPlace.isIntegral_iff]
  intro «w»
  rw [map_div₀, div_le_one <| w.abv.pos hp0]
  by_cases  w.resPrime.val = p
  subst p
  have he : w.e = 1 := (not_dvd_discr_iff_isUnramifiedIn K _ <| Nat.prime_iff_prime_int.mp hp).mp
    hu |>.ramificationIdx_eq_one ⟨w.under_int.symm⟩
  have hx  := Ideal.IsPrime.mem_of_pow_mem inferInstance n
    <| Ideal.mem_of_dvd _ h w.resPrime_mem
  rw [w.abv_resPrime]
  simpa [by simpa  [he] using w.step_pow_e] using w.mem_pow_iff x 1 |>.mp <| by simpa
  simpa  [by
    simpa using w.abv_eq_one_iff p |>.mpr <| by rwa [w.prime_mem_iff p hp]] using w.abv_le_one x

structure Aux (s : Input K) (v : FinPlace K) y  where
  unram : v.abv F discr K = 1
  simple : s.band.hi ≤ v.resPrime.val * s.band.lo
  large : s.band.hi ≤ Real.log v.resPrime.val
  unit : v.abv F s.x y = 1

theorem Aux.radical {s } {v : FinPlace K} {y } : Aux s v y → IsRadical T v.resPrime.val F 𝓞 K := by
  intro h
  apply radical_of_unramified v.resPrime.property
  rw [← v.intCast_mem, ← v.abv_eq_one_iff]
  simpa using h.unram
section
variable {v : FinPlace K} {κ} {L : ScaledModel v κ} {«W» : World L.series}
  {q a D H N} [NeZero N] («J» : L.TaperPack a D H N)
variable (i : Fin q)

/-- The taper jet in slot τ at batch coordinate i. -/
def piece τ := J.jet τ W top₁ a H i <| top₂ a H i

/-- Combine all slots and add floor d. -/
def crop d :=
  Finset.univ.sup' Finset.univ_nonempty G piece «J» i ⊔ Probe.tap F up d

theorem piece_le (h : OVal H) (i : Fin q) τ : piece «J» i τ ≤ Probe.tap F up H := by
  obtain ⟨h₁,h₂,h₃⟩ := tops a h i
  exact J.ceil τ h₁ h₂ h₃ |>.trans <| Probe.tap_mono <| by simp_all
variable {d}

theorem rebate_le [IsGalois ℚ K] (h : OVal H) (i : Fin q) : Z d → Asymptotic.const L.U (a.ω
    * rebate a D G Module.finrank ℚ K H d i) ≤
      (crop «J» i d).«cap» F up d := by
  intro hd
  change _ ≤ X Finset.univ.sup' Finset.univ_nonempty G piece «J» i defect _
  unfold piece
  rw [J.joint _ _ _ (μ _ _ tops a h i) hd, Asymptotic.const_le, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, nsmul_eq_mul, rebate,
    show top₁ .. + top₂ .. - 2 * d = top₁ .. - d + C Res top₂ d by ring,
    mul_comm _ D.len, mul_assoc D.len,  mul_assoc a.ω]
  have hω := a.omega_pos
  have hD := D.len_pos
  gcongr <;> exact le_max_left ..
variable {x}

theorem has_piece_of_unit (h : OVal H) (i : Fin q) τ (c : 𝓞 K) : v.abv (τ⁻¹ c) = 1 →
    W.HasTapMod a.cut d 0 x → (W.HasResidue (piece «J» i τ |>.focus a.all 0) <| c • x) →
        W.HasResidue
    (piece «J» i τ |>.focus a.all 0) x :=
  by
  intro hc hx hx'
  obtain ⟨h₁,h₂,h₃⟩ := tops a h i
  unfold piece World.HasResidue
  rw [← J.unit τ c hc h₁ h₂ h₃, ← Probe.pull_focus _ _ _ a.mid_le, World.has_pull]
  use World.has_tap.mpr mk F hx.typed.map _ hx.floor.map _
  assumption

theorem has_crop (i : Fin q) : W.HasTapMod a.cut d 0 x → (Q τ W.HasResidue
    (piece «J» i τ |>.focus a.all 0) x) → W.HasResidue (crop «J» i d |>.focus a.all 0) x :=
  by
  intro hx hx'
  rw [World.HasResidue, crop, Probe.focus_sup _ _ _ a.mid_le,
    Finset.apply_sup'_eq_sup'_comp _ (Probe.focus · ..)
      μ «P» «Q» Probe.focus_sup «P» «Q» 0 a.mid_le,
    World.has_sup, World.has_sup']
  use μ τ _ hx' τ, hx.hasResidue_exact le_rfl
end
open WindowPrice BigOperators

variable {s : Input K} {q A } [Fintype A]
  («S» : State s q A)
section
variable {v : FinPlace K} {κ} (L : ScaledModel v κ)
open  Matrix

/-- Packet carrying slot τ at index x. -/
def packet (s : Input K) : A → Gal(K/ℚ) → A × Letter s.m := μ x τ (x, .inl <| .inl <| s.slot τ)
variable (j : A × Fin q) (τ b )

/-- Signal after transformation at the gate input. -/
def signal (z : S.P.Assign)  :=
  let i := packet s j.1 τ
  (S.P.stage.M *ᵥ V S.P.leaf i sig G z i b) j.2

def tintWin :=
  Win.marker _ (ν z τ⁻¹ • signal ..)
    <| S.P.typed_proj W packet s j.1 τ b |>.post
      ν x τ⁻¹ • (S.P.stage.M *ᵥ V S.P.leaf _ sig x) j.2

/-- Read all transformed leaves through the ramp. -/
def tint H   :=
  Finset.univ.sup ν j Finset.univ.sup ν τ Finset.univ.sup ν b tintWin «S» j τ b |>.read L F
      S.P.angle.leaf S.band G ramp H j.2 0

variable {L «W» z}
  (L) [L.WindowLaws]

/-- Leaf charge to upgrade from today's markers. -/
theorem tint_ub [IsGalois ℚ K] H :
    tint «S» L H |>.UB F S.newMarks.read L
      <| Asymptotic.const L.U <| ∑ j : A × Fin q,
        S.P.angle.ω * charge S.P.angle S.band G Module.finrank ℚ K H S.top j.2 := by
  apply collect
  intro j
  rw [show S.P.angle.ω * charge .. =
      Fintype.card Gal(K/ℚ) * M F Fintype.card Bool M M S.P.angle.ω V S.P.angle.leaf S.band len G
          max C G ramp H j.2 S.top 0 by
    rw [charge, Fintype.card_bool, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    grind]
  refine collect_const ν τ collect_const ν b J
  rw [S.P.angle.mass_side b |>.symm]
  refine tintWin .. |>.read_ub_top L Res le_max_right J |>.mono le_rfl <| by
    intro «W» z hz
    rw [Win.sees_read, Band.lid_zero]
    use hz.assigns
    simp only [S.newMarks_eq_sum, Test.read_sum, World.sees_finset_sup,
      Packet.sees_marker, Finset.mem_univ, forall_true_left] at hz
    let x «k» i «w» := τ⁻¹ • S.P.sig W packet s j.1 τ b «k» <| z i «w»
    have hx «k»  := hz.2 j.1 |>.2 τ |>.2 b «k»
    refine (.sum μ «k» _ hx «k» |>.smul (S.P.angle.leaf S.band |>.window_up ..).toRadial _ :
      L.RealizesProfile «W» _ _ <| S «k» (τ⁻¹ • S.P.stage.M j.2 «k») • x «k»).congr
          <| .of_forall ν i funext ν «w» J
    change _ = τ⁻¹ • signal ..
    simp  [ signal, Matrix.mulVec,
      dotProduct, Finset.smul_sum]
    rfl
  grind
end
section
variable {v : FinPlace K} {κ } {L : ScaledModel v κ}
  {H N } [NeZero N] («J» : L.TaperPack S.P.angle S.band H N)

variable {«W» : World L.series} {z}
  (h : OVal H) (hδ : T v.resPrime.val F 𝓞 K ∣ S.P.stage.δ)
  (ht : W.Sees W tint «S» L H z)
include h hδ ht

/-- The reserve row to fill in last. -/
def endpoint (s : Input K) (y : Fin 2) : Letter s.m := .inl <| .inr y
variable {U t}

/-- The endpoint response gets all taper jets. -/
theorem harvest j {y } (hv : Aux s v y) {d }
    (floor : W.HasTapMod S.P.angle.cut d 0
      μ n «w» S.resp W .pure s U t j G z n «w» <| endpoint s y)
    (reserve : ∀ i ≠ endpoint s y ,
      W.HasTapMod S.P.angle.cut H N μ n «w» S.resp W .pure s U t j G z n «w» i) :
    W.HasResidue (crop «J» j.2 d |>.focus S.P.angle.all 0)
      μ n «w» S.resp W .pure s U t j G z n «w» <| endpoint s y := by
  simp  [S.resp_pure, endpoint] at floor ⊢
  apply has_crop «J» _ floor
  intro τ
  let localVal := s.slot τ
  refine has_piece_of_unit «J» h j.2 τ G s.L localVal y J floor J
  rw [s.slot_eq]; simpa using hv.unit
  let x i n «w» := S.X j G z n «w» i
  have hLocal: W.HasTapMod S.P.angle.cut H N μ n «w» S.X j G z n «w» F .inl localVal - s.L
      localVal y * S.X j G z n «w» F .inr y
  have ck := reserve w .inl .inl localVal <| by simp [endpoint]
  simp  [S.resp_pure,  cipherVal] at ck
  refine ck.add (by
    apply World.hasTapMod_pointwise_sum
    intro l hl
    have rl := reserve w .inl .inr l <| by simpa [endpoint] using by grind
    simp  [S.resp_pure] at rl
    apply rl.mul_left: W.HasTapMod S.P.angle.cut H N μ n «w» ∑ l ∈ Finset.univ.erase y,s.L
        localVal l * S.X ..) |>.congr
          <| .of_forall ν n funext ν «w» J
  simp
  let localVal' := piece «J» j.2 τ
  have hx : W.HasResidue (localVal' |>.focus ..)
      <| x _ - s.L .. • x _ :=
    hLocal.hasResidue dvd_rfl <| piece_le «J» h _ _
  have hp : W.HasResidue _ <| x _ :=
    (by
      obtain ⟨ha,hb,hc⟩ := tops S.P.angle h j.2
      have hp : piece .. |>.ScalarStable := (J.stable τ · ha hb hc)
      exact World.hasResidue_pointwise_sum μ x _ (by
          have leaf i b := by
            simp only [tint, World.sees_finset_sup, Win.sees_read, Band.lid_zero, Finset.mem_univ,
              forall_true_left] at ht
            exact ht.2 (x,i) |>.2 τ |>.2 b |>.2
          unfold Packet.out Stage.gate
          refine World.hasResidue_pointwise_sum μ i _ World.hasResidue_pointwise_sum μ j _ J
          have send c := J.supply τ c
            G leaf i false G leaf j true ha hb hc G ramp_nonneg h i <| ramp_nonneg h j
          split_ifs with he he'
          simpa   using! send 1 <| .inl <| tops_feed S.P.angle h he
          exact send S.P.stage.δ <| .inr mk hδ tops_wrap S.P.angle he'
          exact World.hasResidue_zero : W.HasResidue _
            μ n «w» S.P.out W packet s x τ j.2 <| z n «w»).smul F hp.focus S.P.angle.mid_le _ :
                W.HasResidue _
        μ n «w» S.X j G z n «w» <| .inl <| localVal)
  simpa   using hp.sub hx
end
variable {v H}

/-- Total normalized rebate minus charge, conservatively. -/
def gain H t   :=
  2 * Module.finrank ℚ K * s.band.len * (S.top - 𝔼 x, S.d x - t) -
    waste S.P.angle s.band G Module.finrank ℚ K H S.top q

variable [Nonempty A]
  [IsGalois ℚ K] [JetAPI K] {y U t}

theorem thermal (L : ScaledModel v <| H * S.κ) [L.WindowLaws]
    (h : OVal H) (hq : OVal q) (hm : Z S.top) (hv : Aux s v y)
    (hδ : T v.resPrime.val F 𝓞 K ∣ S.P.stage.δ) {N } [NeZero N] : v.resPrime.val ^ 2 ∣ N →
        (R x i S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) → let a := Act.pure s U t
    L.testPrice.cost (S.oldMarks + S.taps a + S.reserve a N H) ≤
      L.testPrice.cost B S.marks F S.taps a + S.denom * (S.resCost a N H - gain «S» H t) := by
  have auxLemma (h : OVal H) (hq : OVal q) (hm : Z S.top) t :
    ∑ j : A × Fin q, S.P.angle.ω *
      charge S.P.angle S.band G Module.finrank ℚ K H S.top j.2 -
    ∑ j : A × Fin q, S.P.angle.ω *
      rebate S.P.angle S.band G Module.finrank ℚ K H B F S.d j.1 t j.2
    ≤ S.denom * - gain «S» H t
  let e  := Module.finrank ℚ K
  rw [(by
    rw [gain, Finset.expect_sub_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
      Finset.expect_add_distrib]
    simp_all [waste, State.band,  e, sub_sub] : - gain .. = 𝔼 x,
      (waste S.P.angle S.band e H S.top q - 2 * e * S.band.len * C S.top B F S.d x t)), ←
        S.sum_eq_denom, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro x _
  simp only [← mul_sub, ← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (ramp_account S.P.angle S.band h hq hm F Nat.cast_nonneg _ _)
    S.P.angle.omega_pos.le
  intro hN hd
  apply L.testPrice_le_of_ub
  obtain ⟨«J»⟩ := by
    have hk := mul_pos h S.κ_pos
    apply JetAPI.taper L hk hv.unram S.P.angle S.band _ H h _ N hN
    rw [State.band, Band.lo_scale, mul_left_comm _]
    exact mul_le_mul_of_nonneg_left hv.simple S.κ_pos.le
    simpa [State.band,  mul_assoc] using mul_le_mul_of_nonneg_left hv.large hk.le
  rw [Test.read_add]
  refine (Read.UB.trans (by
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
    have free i : Read.tapMod c F d i N F f i ≤ V S.taps a read L ⊔ tint «S» L H
    refine le_sup_of_le_left <| Read.le_iff.mpr names «W» z hz J
    exact World.sees_tapMod_of F ft i hz.assigns <| State.sees_taps.mp hz |>.2 .. |>.dvd
        <| dvd_zero _
    have dh i : d i ≤ H := hd .. |>.2
    let «k» := endpoint s y
    apply last_rebate «k»
    intro i
    rw [State.ask, Test.read_tap, cm, ← mul_assoc]
    exact (Read.tapMod_grow F ft i F dh i <| NeZero.ne N).mono le_rfl <| free i
    intro «R» hR hothers
    rw [State.ask, Test.read_tap, map_sub]
    refine ((Read.tapMod_upgrade_probe  F ft «k» F dh «k» F NeZero.ne N dvd_rfl
      le_sup_right <| (fun hd => sup_le (Finset.sup'_le_iff .. |>.mpr μ τ _ piece_le «J» h _ τ)
                          <| Probe.tap_mono <| by simp_all) <| dh «k»).mono le_rfl
        <| sup_le (free «k» |>.trans hR) <| by
      intro «W» z hz
      rw [World.sees_read <| by exact .of_forall k V ft «k» post _]
      use hz.assigns
      obtain ⟨ht,hr⟩ := World.sees_sup.mp <| hz.mono hR
      exact harvest «S» «J» h hδ hr j hv (State.sees_taps.mp ht |>.2 ..)
        μ i hi (State.sees_ask.mp <| hz.mono <| hothers i hi).2).weaken <| sub_le_sub J J
    rw [cm, mul_assoc]
    exact rebate_le «J» h _ (hd j.1 «k»).1 : let a := Act.pure s U t
      S.reserve a N H |>.read L |>.UB (V S.taps a read L ⊔ tint «S» L H)
        <| Asymptotic.const L.U <| S.denom * S.resCost a N H -
          ∑ j : A × Fin q, S.P.angle.ω *
            rebate S.P.angle S.band G Module.finrank ℚ K H B F S.d j.1 t j.2)
    <| tint_ub .. |>.sup_left _).sup_left _ |>.mono le_rfl J |>.weaken J
  grind [State.marks, Test.read_add]
  rw [← map_add, Asymptotic.const_le]
  linear_combination auxLemma h hq hm t
