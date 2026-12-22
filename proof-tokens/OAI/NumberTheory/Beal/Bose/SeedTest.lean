-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Bose.RadialBounds
import OAI.NumberTheory.Beal.Bose.ResidueLabels

noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
open Cone ProbeCalculus Profile Filter
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
section
variable {L : LocalModel B p} {I : Sector} {h s t : ℝ}
variable {X Y : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {f g : ∀ i, X i → L.R i} {r : ∀ i, Y i → L.R i}
theorem request_congr (he : ∀ᶠ i in U B, ∀ z, f i z = g i z) :
    request L I f h s = request L I g h s :=
  Probe.read_congr etype (he.mono fun _ => funext) _

theorem comap_request (L : LocalModel B p) I f h s
    (k : ∀ i, Y i → X i) : (request L I f h s).comap k = request L I (fun i z => f i <| k i z) h s
      :=
  Read.comap_read (.of_forall fun _ => Env.local_atom.mpr Env.typed_atom) etype _

theorem testPrice_equiv (e : ∀ i, Y i ≃ X i) (he : ∀ᶠ i in U B, ∀ z, f i (e i z) = r i z) :
    testPrice L I f h s = testPrice L I r h s := by
  rw [testPrice, testPrice, ← Read.cost_comap <| iso_atom I e, comap_request, request_congr he]

theorem request_const (x : ∀ i, L.R i) : request L I (fun i (_ : X i) => x i) h s = ⊥ := by
  apply Read.ext
  intro W y hy
  rw [World.sees_read etype, World.sees_bot]
  exact and_iff_left <| W.has_const ..

theorem request_add (f g : ∀ i, X i → L.R i) :
    request L I (fun i z => f i z + g i z) h s ≤ request L I f h s ⊔ request L I g h s := by
  intro W x
  simp only [request, World.sees_sup, World.sees_read etype]
  exact fun hx => ⟨hx.1.1, hx.1.2.add hx.2.2⟩

variable [Costs]
theorem request_mul (f g : ∀ i, X i → L.R i) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    request L I (fun i z => f i z * g i z) h (s+t) ≤ request L I f h s ⊔ request L I g h t := by
  intro W x
  simp only [request, World.sees_sup, World.sees_read etype]
  exact fun hx => ⟨hx.1.1, has_query_bilin Shape.mul hs ht hx.1.2 hx.2.2⟩

theorem request_pow (f : ∀ i, X i → L.R i) (hs : 0 ≤ s) (n : ℕ) :
    request L I (fun i z => f i z ^ n) h (n*s) ≤ request L I f h s := by
  induction n with
  | zero => simp [pow_zero, request_const]
  | succ n ih =>
    simp_rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (request_mul _ f (by positivity) hs).trans <| sup_le ih le_rfl

/-- If auxiliary values depend just on a tap at the destination, we can
query them. -/
theorem request_le_tap {Z : ι B → Type} (x : ∀ i, X i → Z i) (y : ∀ i, Z i → L.R i) (hs : 0 ≤ s) :
    request L I (fun i z => y i <| x i z) h s ≤ Read.tap (up h) x := by
  intro W z
  rw [World.sees_tap, World.sees_read etype]
  rintro ⟨hz, ha⟩
  have ht := hz.typed etype (f := fun i w => y i <| x i w)
  use hz, World.Has.mono ?_ <| query_le_taps  hs
  rw [World.has_sup, World.has_tap, World.has_tap]
  use ⟨ht, hz.zero.map fun i w => y ..⟩
  constructor
  assumption
  exact ha.map y

/-- Multiplication by a lab scalar shifts the score. -/
theorem request_scale (f : ∀ i, X i → L.R i) {u } (hu : u ∈ L.O)
    (hk : L.av u = Real.exp (-t)) (hs : 0 ≤ s) :
    request L I (fun i z => L.red i u * f i z) h s = request L I f h (s+t) := by
  simp [request, ← pull_query_scale  hs hu hk, read_pull ..]

section
omit [Costs]
omit [Field B] [CharZero B] [∀ i, Finite <| X i] [∀ i, Nonempty <| X i]
  [∀ i, Finite _] [∀ i, Nonempty _] in
theorem atom_prod :
    (fun i => Env.atom I _) =
      fun i => (Env.atom I <| X i).prod <| Env.atom I <| Y i := by
  ext 
  simp [Prod.ext_iff, imp_and]

theorem cost_request_fst f :
    (request L I (fun i (z : X i × Y i) => f i z.1) h s).cost = (request L I f h s).cost := by
  rw [← comap_request .., atom_prod]
  exact Read.cost_left ..
end

variable {q : ∀ i, X i × Y i → L.R i}
/-- Joint lower bound. Product letter queries recover a second-letter query;
and after adjoining the query on a factor depending on that second letter,
they recover a first-letter query via multiplication. -/
theorem testPrice_joint (hs : 0 < s) (ht : 0 < t)
    (hr : request L I (fun i z => r i z.2) h t ≤ request L I q h s) (d : ∀ i, Y i → L.R i)
    (hd : ∀ᶠ i in U B, ∀ z, q i z * d i z.2 = f i z.1) :
    testPrice L I f h s + testPrice L I r h t ≤ testPrice L I q h s := by
  rw [← Asymptotic.const_le , map_add, ← cost_request _ _ _ _ hs,
    ← cost_request _ _ _ _ ht, ← cost_request _ _ _ _ hs]
  have ht' : (request L I r h t).comap (fun _ => Prod.snd) ≤ request L I q h s
  rwa [comap_request]
  have hs' : (request L I f h s).comap (fun _ => Prod.fst) ≤
      request L I q h s ⊔ (request L I d h 0).comap fun _ => Prod.snd
  rw [comap_request, comap_request, ← request_congr hd]
  simpa using request_mul   q _ hs.le <| le_refl 0
  generalize request L I q .. = R at ht' hs' 
  revert R
  unfold Test
  exact atom_prod ▸ fun _ h₁ => Read.cost_decouple h₁ _

theorem testPrice_recover (hs : 0 < s) (d : ∀ i, Y i → L.R i)
    (hd : ∀ᶠ i in U B, ∀ z, q i z * d i z.2 = f i z.1) :
    testPrice L I f h s ≤ testPrice L I q h s := by
  refine (le_add_of_nonneg_right <| testPrice_nonneg L I (fun i _ => 0) h hs).trans
    <| testPrice_joint hs hs ?_ d hd
  simp [request_const]

/-- Adding precision noise. -/
theorem testPrice_noise (hs : 0 < s) (ht : 0 < t) (g : ∀ i, X i × Y i → L.R i) {u }
    (hu : u ∈ L.O) (hk : L.av u = Real.exp (-t))
    (hq : ∀ᶠ i in U B, ∀ z, q i z = f i z.1 + L.red i u * g i z) :
    testPrice L I q h s ≤ testPrice L I f h s + boseCost h t := by
  have hc := (((request_ub L I g h <| add_pos hs ht).sup_left _).mono (by
    simpa [request_congr hq, ← request_scale g hu hk hs.le] using request_add _ _ : request L I q ..
      ≤ request .. ⊔ request ..) le_rfl).cost
  rw [sup_bot_eq, cost_request_fst, cost_request _ _ _ _ hs,
    cost_request _ _ _ _ hs, ← map_add, Asymptotic.const_le] at hc
  exact hc.trans <| add_le_add le_rfl <| (pot_anti L I h ht <| le_add_of_nonneg_left hs.le).trans
    <| pot_le _ _ _ ht
end

section
open Real Topology
variable [Costs] (L : LocalModel B p) {h s : ℝ}
variable {G : ι B → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {m : ℕ}
section Lower
open BoseSlice Finset
variable (I : Sector) (f : ∀ i, G i →+ L.R i)
variable {x : ∀ i, Fin m → L.R i}
variable (hx : ∀ᶠ i in U B, ∀ j, x i j ∈ Set.range (f i))
variable (hsep : ∀ᶠ i in U B,
  Pairwise fun j k => L.av (L.lift i (x i j) - L.lift i (x i k)) = 1)
include hx hsep
theorem testPrice_lower (hm : 0 < m) (hh : 0 < h) (hs : 0 < s) :
    boseCost (I.mass*h) s - boseCost (I.mass*h) (m*s) ≤ testPrice L I (fun i => f i) h s := by
  apply lower (mul_pos I.mass_pos hh) hs hm
  intro n D _
  let lab j i (w : Slice m n D) := x i <| w.val j
  let r j := request L I (lab j) h s
  have hu j : (r j).UB .. :=
    request_ub_of_range L f (hx.mono fun _ hi _ => hi _) h hs
  have hfin := ((by
    apply (Read.realizes_tap ..).ub <| Read.realizes_finset_sup fun j _ => realizes_ask_lift  hs.le
      etype
    exact hsep.mono fun i hi => rescue_slice  _ hs.le (L.lab.av_scl s)
       (fun _ => L.lift_av _) hi D : (Read.tap ..).UB _ <| Asymptotic.const _ <| D.val*s).trans <|
         Read.ub_finset_sup  fun j _ => hu j).cost
  rw [cost_tap L hh.le, sum_const, ← map_nsmul] at hfin
  rw [← Asymptotic.const_le ]
  simpa [add_comm] using hfin
end Lower

open Seed
omit [Costs] in
theorem eventually_sep {x : Fin m → B} (hx : ∀ j, x j ∈ L.O)
    (hsep : Pairwise fun j k => L.av (x j - x k) = 1) :
    ∀ᶠ i in U B, Pairwise fun j k =>
      L.av (L.lift i (L.red i <| x j) - L.lift i (L.red i <| x k)) = 1 :=
  (eventually_all.mpr fun j => L.eventually_mem_S <| hx j).mono fun _ hi j k h =>
    L.sep_lift_red (hi j) (hi k) <| hsep h

omit [Costs] in
theorem tends_tail p d (hs : 0 < s) :
    Tendsto (fun n => boseCost d <| q p n * s) atTop <| 𝓝 0 :=
  (boseCost_tendsto_atTop d).comp
    <| (tendsto_natCast_atTop_atTop.comp <| tends_q p).atTop_mul_const' hs

theorem pot_lower I (hh : 0 < h) (hs : 0 < s) : boseCost (I.mass*h) s ≤ L.pot I h s := by
  obtain ⟨emb⟩ := L.hasQbar
  rw [← testPrice_id _ _ _ hs.le, ← sub_zero <| boseCost ..]
  apply le_of_tendsto' <| tendsto_const_nhds.sub <| tends_tail p _ hs
  intro n
  exact testPrice_lower L I (fun _ => AddMonoidHom.id _)
    (.of_forall fun _ _ => .intro _ rfl)
    (eventually_sep L (L.teich_mem emb n) <| L.teich_sep ..) (NeZero.pos _) hh hs

omit [Costs] in
theorem tends_lower (hh : 0 < h) (hs : 0 < s) :
    Tendsto (fun I : Sector => boseCost (I.mass*h) s) atTop <| 𝓝 <| boseCost h s :=
  tendsto_boseCost (by simpa using tends_mass.mul_const h) tendsto_const_nhds hh hs

/-- Semicircle limit: conservation. -/
theorem tends_pot h (hs : 0 < s) :
    Tendsto (fun I => L.pot I h s) atTop <| 𝓝 <| boseCost h s := by
  rcases le_or_gt h 0 with hh|hh
  rw [boseCost_of_nonpos hh]
  exact tendsto_const_nhds.congr fun I => (pot_of_nonpos L I hh hs).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tends_lower hh hs) tendsto_const_nhds
    (fun I => pot_lower L I hh hs) fun I => pot_le L I h hs

theorem pot_scale_small I h (hs : 0 < s) {t } (ht : 0 < t) (ht1 : t ≤ 1) :
    L.pot I (t*h) (t*s) = t * L.pot I h s := by
  apply le_antisymm <| pot_scale_le L I h hs ht ht1
  have hs' := mul_pos ht hs
  have hlim := ((tends_pot L h hs).const_mul t).sub <| tends_pot L (t*h) hs'
  rw [boseCost_scale ht.le, sub_self] at hlim
  exact sub_nonpos.mp <| (((angular_pot L h hs).mul t).sub <| angular_pot L _ hs').le_of_tendsto
    (fun J => sub_nonneg.mpr <| pot_scale_le L J h hs ht ht1) (fun _ => le_rfl) hlim I

/-- Positive homogeneity. -/
theorem pot_scale I h (hs : 0 < s) {t } (ht : 0 < t) :
    L.pot I (t*h) (t*s) = t * L.pot I h s := by
  rcases le_total t 1 with ht1|ht1
  exact pot_scale_small L I h hs ht ht1
  have he := pot_scale_small L I (t*h) (mul_pos ht hs) (inv_pos.mpr ht) <| inv_le_one_of_one_le₀ ht1
  grind

/-- Curvature is dominated by total curvature. -/
theorem pot_curvature I h k (hs : 0 < s) {t } (ht : t ∈ Set.Icc 0 1) :
    (1-t)*L.pot I h s + t*L.pot I k s - L.pot I ((1-t)*h+t*k) s ≤
      (1-t)*boseCost h s + t*boseCost k s - boseCost ((1-t)*h+t*k) s :=
  ((((angular_pot L h hs).mul _).add <| (angular_pot L k hs).mul _).sub
    <| angular_pot L _ hs).le_of_tendsto (fun J => sub_nonneg.mpr <| pot_convex L J h k hs ht)
      (fun _ => le_rfl)
      ((((tends_pot L h hs).const_mul _).add <| (tends_pot L k hs).const_mul _).sub
        <| tends_pot L _ hs) I

/-- Bound for the gap of a pullback containing distinct residue labels. -/
theorem testPrice_gap I (f : ∀ i, G i →+ L.R i) {x : ∀ i, Fin m → L.R i}
    (hx : ∀ᶠ i in U B, ∀ j, x i j ∈ Set.range (f i))
    (hsep : ∀ᶠ i in U B, Pairwise fun j k => L.av (L.lift i (x i j) - L.lift i (x i k)) = 1)
    (hm : 0 < m) (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s - testPrice L I (fun i => f i) h s ≤ boseCost h (m*s) := by
  have hlim := (tends_pot L h hs).sub <| (tends_lower hh hs).sub <| tends_lower hh (by positivity :
    0 < m*s)
  simp at hlim
  exact ((angular_pot L h hs).sub <| angular_testPrice L f h hs).le_of_tendsto
    (fun J => sub_nonneg.mpr <| testPrice_le L J _ _ hs)
    (fun J => sub_le_sub le_rfl <| testPrice_lower L J f hx hsep hm hh hs) hlim I
end

open Real Topology Seed
/-! ## Teichmüller labels on a finite slot -/

variable (L : LocalModel B p) (I : Sector) {h s : ℝ}
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (emb : A →+* B)
section Slot
variable [Costs] (n : ℕ)
abbrev teichLabel i (z : Fin <| q p n)  := L.red i <| emb <| teich A z
abbrev slotLabel i (z : Fin <| q p n)  := L.red i <| emb <| slot A z
theorem teich_aux (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s - boseCost h (q p n * s) ≤
      testPrice L I (teichLabel L emb n) h s + boseCost h (-log (L.av p.val)) := by
  obtain ⟨e, he⟩ := L.teich_extn emb n
  let  := fun i => (e i).group
  apply (sub_le_comm.mp <| testPrice_gap L I  (fun i => (e i).f) (x := teichLabel L emb n)
    (he.mono fun _ hi j => by
    use (j,0)
    simpa using hi j 0)
    (eventually_sep L (L.teich_mem emb n) <| L.teich_sep ..) (NeZero.pos _) hh hs).trans
  apply testPrice_noise  hs (neg_pos.mpr <| log_neg L.av_p_pos L.av_p_lt) _ <| natCast_mem ..
  rw [neg_neg, exp_log L.av_p_pos]
  filter_upwards [he] with i hi z
  rw [hi, red_natCast]
  exact congrArg _ z.2.property.choose_spec.symm

/-- Sharp gap bound for the Teichmüller letter. -/
theorem teich_bound (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s - boseCost h (q p n * s) ≤ testPrice L I (teichLabel L emb n) h s := by
  let k := -log <| L.av p.val
  have hk  := neg_pos.mpr <| log_neg L.av_p_pos L.av_p_lt
  rw [← add_zero <| testPrice ..]
  apply ge_of_tendsto <| tendsto_const_nhds.add <| boseCost_tendsto_atTop h
  filter_upwards [eventually_ge_atTop k] with r hr
  let t := k / r
  have ht : 0 < t := div_pos hk <| hk.trans_le hr
  have ha := teich_aux L I emb n (mul_pos ht hh) <| mul_pos ht hs
  have ht' : t*r = -log _ := div_mul_cancel₀ _ (hk.trans_le hr).ne'
  rw [pot_scale _ _ _ hs ht, mul_left_comm .., ← ht',
    boseCost_scale ht.le, boseCost_scale ht.le] at ha
  rw [← mul_le_mul_iff_of_pos_left ht, mul_sub, mul_add]
  exact ha.trans <| add_le_add (testPrice_scale_le _ _ _ _ hs ht <| (div_le_one <| hk.trans_le
    hr).mpr hr) le_rfl

/-! ## Revealing the duplicate label -/

section Bit
variable {m : ℕ} [NeZero m]
def bit (z : Fin m)  := decide <| z = 0
def feeB (m : ℕ) (b : Bool)  := -log (if b then m⁻¹ else 1 - (m : ℝ)⁻¹)

section
omit [Costs]
omit [NeZero m] in
theorem fee_budget (hm : 1 < m) a : ∑ b ∈ a, exp (-feeB m b) ≤ 1 := by
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ a)
    fun _ _ _ => (exp_pos _).le).trans
  simp [feeB, -Real.log_inv, exp_log (sub_pos.mpr <| inv_lt_one_of_one_lt₀ <| by exact_mod_cast hm :
    0 < 1 - (m:ℝ)⁻¹), exp_log <| show 0 < (m:ℝ)⁻¹ by positivity]

theorem fee_mean (hm : 1 < m) : (∑' z : Fin m, feeB m (bit z)) / m = bitFee m := by
  cases m with
  | zero => omega
  | succ  =>
    rw [tsum_fintype, Fin.sum_univ_succ]
    simp [feeB, bit, bitFee, negMulLog]
    field_simp
    ring

theorem fee_bound (hm : 1 < m) (hh : 0 ≤ h) :
    (Read.tap (up h) fun _ => bit : Test L.series I fun _ => Fin m).Bound ⊥
      <| Asymptotic.const _ <| h * bitFee m := by
  have ha := Read.tap_bound (L := L.series) (I := I) (f := fun _ => bit (m := m))
    (up h) 0 etype _
    <| .of_forall fun _ a _ => fee_budget hm a
  simp only [Read.tap_zero, temp_up, temp_zero, sub_zero, max_eq_left hh, Sector.width_const,
    Nat.card_fin, fee_mean hm, Asymptotic.mk_const] at ha
  have hm' : (m:ℝ)⁻¹ ≤ 1
  apply inv_le_one_of_one_le₀
  exact_mod_cast hm.le
  have h₀ : 0 ≤ (m:ℝ)⁻¹
  positivity
  exact ha.weaken <| Asymptotic.const_le.mpr <| mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hh I.mass_le_one) <| add_nonneg (negMulLog_nonneg h₀ hm')
    <| negMulLog_nonneg (sub_nonneg.mpr hm') <| sub_le_self _ h₀
end
end Bit

theorem recovers_teich (hs : 0 ≤ s) :
    request L I (teichLabel L emb n) h s ≤
      request L I (slotLabel L emb n) h s ⊔ Read.tap (up h) fun _ => bit := by
  let mask i (b : Bool) : L.R i := if b then 0 else 1
  have hr := request_mul (I := I) (h := h) (slotLabel L emb n)
    (fun i z => mask i <| bit z) hs <| le_refl 0
  have eq i z : slotLabel L emb n i z * mask i (bit z) = teichLabel L emb n i z
  by_cases hz : z = 0 <;> simp [slotLabel, teichLabel, teich, mask, bit, hz]
  simp_rw [eq, add_zero] at hr
  exact hr.trans <| sup_le_sup le_rfl <| request_le_tap _ mask le_rfl

/-- Gap bound for the slot with a duplicate unit. -/
theorem slot_bound (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s ≤ testPrice L I (slotLabel L emb n) h s +
      (boseCost h (q p n * s) + h * bitFee (q p n)) := by
  rw [add_comm <| boseCost .., ← add_assoc, ← sub_le_iff_le_add]
  apply (teich_bound L I emb n hh hs).trans
  have hb := (((fee_bound L I (one_lt_q ..) hh.le).sup_left _).mono
    (recovers_teich L I emb n hs.le) le_rfl).cost
  rwa [sup_bot_eq, cost_request _ _ _ _ hs, cost_request _ _ _ _ hs, ← map_add,
    Asymptotic.const_le] at hb

omit [Costs] in
theorem tends_bitFee : Tendsto bitFee atTop <| 𝓝 0 := by
  have h : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) .. :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  unfold bitFee
  simpa  using
    ((continuous_negMulLog.tendsto _).comp h).add
      <| (continuous_negMulLog.tendsto _).comp <| h.const_sub 1

theorem tends_slot (hh : 0 < h) (hs : 0 < s) :
    Tendsto (fun n => testPrice L I (slotLabel L emb n) h s) atTop <| 𝓝 <| L.pot I h s := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds (fun n =>
    sub_le_iff_le_add.mpr <| slot_bound _ _ emb n hh hs) fun _ => testPrice_le _ _ _ _ hs
  simpa   using
    tendsto_const_nhds (x := L.pot ..).sub
      <| (tends_tail p h hs).add <| (tends_bitFee.comp <| tends_q p).const_mul h
end Slot

/-! ## Passing from one slot to the product seed -/

variable {b : ℝ}
omit [CharZero A] [IsAlgClosed A] in
theorem eventually_root {x } (hx : IsOfFinOrder x) : ∀ᶠ i in U B, emb x ∈ L.S i := by
  obtain ⟨n,hn,h⟩ := hx.exists_pow_eq_one
  exact L.eventually_mem_S <| L.mem_O_of_isIntegral <| IsIntegral.of_pow hn
    <| by rw [← map_pow, h, map_one]; exact isIntegral_one

omit [CharZero A] [IsAlgClosed A] in
theorem inv_finOrder {x : A} (hx : IsOfFinOrder x) : IsOfFinOrder x⁻¹ := by
  obtain ⟨n, hn, he⟩ := hx.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [inv_pow, he, inv_one]⟩

abbrev seedLabel b i (x : Seed b)  := L.red i <| emb <| Seed.value A x
theorem seed_slot [Costs] (hp : p.val < cutoff b) h (hs : 0 < s) :
    testPrice L I (slotLabel L emb <| cutoff b) h s ≤ testPrice L I (seedLabel L emb b) h s := by
  classical
  let j : Index b := .mk p hp
  let := Fintype.ofFinite <| Index b
  let X (k : Index b) := Fin <| q k.val <| cutoff b
  let Y := (k : {k // k ≠ j}) → X k.val
  let e : X j × Y ≃ Seed b := (Equiv.piSplitAt ..).symm
  let r (y : Y) := ∏ k, slot A (y k)
  have hr y : IsOfFinOrder <| r y :=
    Finset.prod_induction _ IsOfFinOrder (fun _ _ => IsOfFinOrder.mul) (by simp)
      fun _ _ => slot_finOrder ..
  have he z : Seed.value A (e z) = slot A z.1 * r z.2
  rw [Seed.value_eq, Fintype.prod_eq_mul_prod_subtype_ne ..]
  exact congrArg (fun w => slot A w.1 * r w.2) <| (Equiv.piSplitAt ..).apply_symm_apply z
  rw [testPrice_equiv (fun _ => e) <| .of_forall fun _ _ => rfl]
  apply testPrice_recover hs  fun i y => L.red i <| emb (r y)⁻¹
  apply eventually_all.mpr
  intro z
  filter_upwards [eventually_root L emb <| Seed.value_finOrder ..,
    eventually_root L emb <| inv_finOrder <| hr z.2] with i hv hu
  rw [← L.red_mul hv hu, ← map_mul, he z, mul_assoc,
    mul_inv_cancel₀ (hr z.2).isUnit.ne_zero, mul_one]

theorem seed_bound [Costs] h b (hs : 0 < s) :
    L.pot I h s ≤ testPrice L I (seedLabel L emb b) h s + Seed.loss p h b s := by
  unfold Seed.loss
  split
  next hp =>
    rcases le_or_gt h 0 with hh|hh
    rw [pot_of_nonpos _ _ hh hs, boseCost_of_nonpos hh, max_eq_right hh, zero_mul, zero_add,
      add_zero]
    exact testPrice_nonneg _ _ _ _ hs
    rw [max_eq_left hh.le]
    exact (slot_bound L I emb _ hh hs).trans
      <| add_le_add (seed_slot L I emb hp h hs) le_rfl
  next => exact (pot_le _ _ _ hs).trans <| le_add_of_nonneg_left <| testPrice_nonneg _ _ _ _ hs

theorem ask_seed [Costs] h b (hs : 0 < s) :
    (L.ask I 0 (up h) s).cap 0 ≤
      (request L I (seedLabel L emb b) h s).cost +
        Asymptotic.const _ (Seed.loss p h b s) := by
  rw [Probe.cap_zero, len_radial _ _ _ hs, cost_request _ _ _ _ hs, ← map_add, Asymptotic.const_le]
  exact seed_bound _ _ emb h b hs

theorem tends_seed_loss {Z : Type} {z } p h
    {b s : Z → ℝ} (hb : Tendsto b z atTop) {c } (hc : 0 < c) (hs : ∀ᶠ i in z, c ≤ b i * s i) :
    Tendsto (fun i => Seed.loss p h (b i) <| s i) z <| 𝓝 0 := by
  let m i := q p <| cutoff <| b i
  have hcut := tends_cutoff.comp hb
  have hz := ((boseCost_tendsto_atTop h).comp (by
    have pos := hb.eventually <| eventually_gt_atTop 0
    apply tendsto_atTop_mono' z _ <| (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(tends_div_q p).comp hb,
        pos.mono fun i hi => div_pos hi <| Nat.cast_pos.mpr <| NeZero.pos _⟩ : Tendsto (fun i => b i
          / m i) ..)).atTop_mul_const hc
    filter_upwards [pos, hs] with i hi hsi
    rw [Function.comp_apply, inv_div, div_mul_eq_mul_div, div_le_iff₀ hi, mul_assoc, mul_comm <| s
      i]
    exact mul_le_mul_of_nonneg_left hsi <| Nat.cast_nonneg _ : Tendsto (fun i => m i*s i) ..)).add
    <| (tends_bitFee.comp <| (tends_q p).comp hcut).const_mul <| max h 0
  rw [mul_zero, zero_add] at hz
  apply hz.congr'
  filter_upwards [hcut.eventually <| eventually_gt_atTop p.val] with i hi
  rw [Seed.loss, ite_eq_left <| show p.val < cutoff _ from hi]
  rfl
end OAI.NumberTheory.Beal.LocalModel.BoseImpl
