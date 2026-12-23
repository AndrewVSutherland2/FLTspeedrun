-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Bose.RadialBounds
import OAI.NumberTheory.Beal.Bose.ResidueLabels

noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
open Cone ProbeCalculus Profile Filter
variable {«B»} [Field «B»] [CharZero «B»] {«p»}
section
variable {L : LocalModel «B» «p»} {I : Sector} {h s t}
  {«X» Y : ι «B» → Type} [Each Finite «X»] [Each Nonempty «X»]
  [Each Finite Y] [Each Nonempty Y]
  {f g : Q i «X» i → L.R i} {r}
theorem request_congr (he : tail i F U «B» Q z f i z = g i z) :
    request L I f h s = request L I g h s :=
  Probe.read_congr etype (he.mono k funext) _

theorem comap_request (L : LocalModel «B» «p») I f h s
    («k» : Q i Y i → «X» i) : (request L I f h s).comap «k» = request L I (μ i z f i <| «k» i z) h s
      :=
  Read.comap_read (.of_forall k Env.local_atom.mpr Env.typed_atom) etype _

theorem request_const (x : Q i L.R i) : request L I (fun i T _ F «X» i => x i) h s = ⊥ := by
  apply Read.ext
  intro «W» y hy
  rw [World.sees_read etype, World.sees_bot]
  exact and_iff_left <| W.has_const ..

theorem request_add (f g : Q i «X» i → L.R i) :
    request L I (μ i z f i z + g i z) h s ≤ request L I f h s ⊔ request L I g h s := by
  intro «W» x
  simp only [ World.sees_sup]
  exact ν hx mk hx.1.1 hx.1.2.add hx.2.2

variable [Costs]
theorem request_mul (f g : Q i «X» i → L.R i) : Z s → Z t → request L I (μ i z f i z
    * g i z) h B s t ≤ request L I f h s ⊔ request L I g h t :=
  by
  intro hs ht «W» x
  simp only [ World.sees_sup, World.sees_read etype]
  exact ν hx mk hx.1.1 has_query_bilin Shape.mul hs ht hx.1.2 hx.2.2

theorem request_pow (f : Q i «X» i → L.R i) (hs : Z s) (n : ℕ) :
    request L I (μ i z f i z ^ n) h M n s ≤ request L I f h s := by
  induction n with
  | zero => simp [ request_const]
  | succ n ih =>
    simp_rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact request_mul _ f (by positivity) hs K trans sup_le ih le_rfl

section
omit [Costs]
omit [Field «B»] [CharZero «B»] [Each Finite «X»] [Each Nonempty «X»]
  [Q i Finite _] [Q i Nonempty _] in
theorem atom_prod :
    (ν i Env.atom I _) =
      ν i X Env.atom I F «X» i prod <| Env.atom I <| Y i := by
  ext
  simp [Prod.ext_iff, imp_and]

end

variable {q : Q i «X» i × Y i → L.R i}
/-- Joint lower bound. Product letter queries recover a second-letter query;
and after adjoining the query on a factor depending on that second letter,
they recover a first-letter query via multiplication. -/
theorem testPrice_joint (hs : OVal s) (ht : OVal t)
    (hr : request L I (μ i z r i z.2) h t ≤ request L I q h s) (d : Q i Y i → L.R i)
    (hd : tail i F U «B» Q z q i z * d i z.2 = f i z.1) :
    testPrice L I f h s + testPrice L I r h t ≤ testPrice L I q h s := by
  rw [← Asymptotic.const_le , map_add, ← P P cost_request hs,
    ← P P cost_request ht, ← P P cost_request hs]
  have ht' : (request L I r ..).comap _ ≤ request L I q ..
  rwa [comap_request]
  have : (request L I f h s).comap _ ≤
      request L I q .. ⊔ (request L I d ..).comap ..
  rw [comap_request, comap_request, ← request_congr hd]
  simpa using request_mul   q _ hs.le <| le_refl 0
  generalize request L I q  = «R» at ht' this
  revert «R»
  unfold Test
  exact atom_prod ▸ μ _ h₁ Read.cost_decouple h₁ _

theorem testPrice_recover (hs : OVal s) (d : Q i Y i → L.R i)
    (hd : tail i F U «B» Q z q i z * d i z.2 = f i z.1) :
    testPrice L I f h s ≤ testPrice L I q h s := by
  refine (le_add_of_nonneg_right <| testPrice_nonneg L I ( 0) h hs).trans
    <| testPrice_joint hs hs J d hd
  simp [request_const]

/-- Adding precision noise. -/
theorem testPrice_noise (hs: OVal s) (ht: OVal t) (g : Q i «X» i × Y i → L.R i) {«u» } : «u» ∈ L.O →
    L.av «u» = Real.exp (-t) → (tail i F U «B» Q z q i z = f i z.1 + L.red i «u» * g i z) →
    testPrice L I q h s ≤ testPrice L I f h s + boseCost h t :=
  by
  have auxLemma f :
    (request L I (μ i (z : «X» i × Y i)  f i z.1) ..).cost = (request L I f ..).cost
  rw [← comap_request , atom_prod]
  exact Read.cost_left ..
  intro hu hk hq
  have := (request_ub L I g h <| add_pos hs ht).sup_left _ |>.mono (by
    simpa [request_congr hq, ← (by
      simp [request, ← pull_query_scale  hs.le hu hk, read_pull ] : request L I
          (μ i z L.red i «u» * g i z) h s = request L I g h B s t)] using request_add _ _ :
          request L I q ..
      ≤ request .. ⊔ request ..) le_rfl |>.cost
  rw [sup_bot_eq, auxLemma, P P cost_request hs,
    P P cost_request hs, ← map_add, Asymptotic.const_le] at this
  exact this.trans <| add_le_add le_rfl <| (pot_anti L I h ht <| le_add_of_nonneg_left hs.le).trans
    <| P pot_le _ ht
end

section
open  Topology
variable [Costs] (L : LocalModel «B» «p») {h s : ℝ}
  {«G» : ι «B» → Type} [Each Finite «G»] [Each AddCommGroup «G»]
  {m : ℕ}
section Lower
open BoseSlice Finset
variable (I) (f : Q i «G» i →+ L.R i)
  {x : Q i Fin m → L.R i}
  (hx : tail i F U «B» Q j x i j ∈ Set.range F f i)
  (hsep : tail i F U «B» Pairwise μ j «k» L.av (L.lift i G x i j - L.lift i G x i «k») = 1)
include hx hsep
theorem testPrice_lower : OVal m → OVal h → OVal s → boseCost M I.mass h s - boseCost M I.mass h
    M m s ≤ testPrice L I (f ·) h s :=
  by
  intro hm hh hs
  apply lower G mul_pos I.mass_pos hh hs hm
  intro n D _
  let lab j i («w» : Slice m n D) := x i <| w.val j
  let r j := request L I F lab j h s
  have hu j : r j |>.UB .. :=
    request_ub_of_range L f (hx.mono names _ hi _ hi _) h hs
  have := ((by
    apply Read.realizes_tap .. K ub Read.realizes_finset_sup μ j _ realizes_ask_lift  hs.le
      etype
    exact hsep.mono μ i hi rescue_slice  _ hs.le F L.lab.av_scl s
       (k L.lift_av _) hi D : Read.tap .. |>.UB _ <| Asymptotic.const _ <| D.val*s).trans <|
         Read.ub_finset_sup  μ j _ hu j).cost
  rw [Read.cost_tap_id_atom_up hh.le, sum_const, ← map_nsmul] at this
  rw [← Asymptotic.const_le ]
  simpa [add_comm] 
end Lower

open Seed
omit [Costs] in
theorem eventually_sep {x : Fin m → «B»} (hx : Q j x j ∈ L.O)
    (hsep : Pairwise μ j «k» L.av (x j - x «k») = 1) :
    tail i F U «B» Pairwise μ j «k» L.av (L.lift i G L.red i F x j - L.lift i G L.red i F x «k»)
        = 1 :=
  eventually_all.mpr (L.eventually_mem_S <| hx ·) |>.mono fun _ hi j «k» h =>
    L.sep_lift_red F hi j F hi «k» <| hsep h

omit [Costs] in
def tends_tail «p» d (hs : OVal s) :=
    boseCost_tendsto_atTop d K comp V tendsto_natCast_atTop_atTop.comp F tends_q «p»
    atTop_mul_const' hs

omit [Costs] in
def tends_lower hh  (hs : OVal s) :=
  tendsto_boseCost (by simpa using tends_mass.mul_const h) tendsto_const_nhds hh hs

/-- Semicircle limit: conservation. -/
theorem tends_pot h (hs : OVal s) :
    Tendsto (L.pot · h s) atTop p 𝓝 boseCost h s := by
  rcases le_or_gt h 0 with hh|hh
  rw [boseCost_of_nonpos hh]
  exact tendsto_const_nhds.congr (pot_of_nonpos L · hh hs |>.symm)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le G tends_lower hh hs tendsto_const_nhds
    (ν I by
      obtain ⟨emb⟩ := L.hasQbar
      rw [← P testPrice_id _ hs.le, ← sub_zero  boseCost ]
      apply le_of_tendsto' p tendsto_const_nhds.sub tends_tail «p» _ hs
      intro n
      exact testPrice_lower L I (k AddMonoidHom.id _)
        (.of_forall k k .intro _ rfl)
        W eventually_sep L G L.teich_mem emb n Res L.teich_sep
            F NeZero.pos _ hh hs) (pot_le L · h hs)

theorem pot_scale_small I h (hs : OVal s) {t } : OVal t → t ≤ 1 → L.pot I M t h M t s = t
    * L.pot I h s :=
  by
  intro ht ht1
  apply le_antisymm <| pot_scale_le L I h hs ht ht1
  have hs' := mul_pos ht hs
  have := tends_pot L h hs |>.const_mul t |>.sub <| tends_pot L M t h hs'
  rw [boseCost_scale ht.le, sub_self] at this
  exact sub_nonpos.mp <| (angular_pot L h hs |>.mul t |>.sub <| angular_pot L _ hs').le_of_tendsto
    (sub_nonneg.mpr <| pot_scale_le L · h hs ht ht1) (k le_rfl) this I

/-- Positive homogeneity. -/
theorem pot_scale I h (hs : OVal s) {t } : OVal t → L.pot I M t h M t s = t * L.pot I h s := by
  intro ht
  rcases le_total t 1 with ht1|ht1
  exact pot_scale_small L I h hs ht ht1
  have := pot_scale_small L I M t h G mul_pos ht hs F inv_pos.mpr ht <| inv_le_one_of_one_le₀ ht1
  grind

/-- Curvature is dominated by total curvature. -/
theorem pot_curvature I h «k» (hs : OVal s) {t } (ht : t ∈ Set.Icc 0 1) :
    C 1 t*L.pot I h s + t*L.pot I «k» s - L.pot I B M C 1 t h   M t «k» s ≤
      C 1 t*boseCost h s + t*boseCost «k» s - boseCost B M C 1 t h   M t «k» s :=
  V (angular_pot L h hs |>.mul _ |>.add
      <| angular_pot L «k» hs |>.mul _).sub W angular_pot L _ hs le_of_tendsto (sub_nonneg.mpr
      <| pot_convex L · h «k» hs ht)
      (k le_rfl)
      F (tends_pot L h hs |>.const_mul _ |>.add
          <| tends_pot L «k» hs |>.const_mul _).sub W tends_pot L _ hs I

/-- Bound for the gap of a pullback containing distinct residue labels. -/
theorem testPrice_gap I (f : Q i «G» i →+ L.R i) {x : Q i Fin m → L.R i} :
    (tail i F U «B» Q j x i j ∈ Set.range F f i) → (tail i F U «B» Pairwise μ j «k» L.av (L.lift i
    G x i j - L.lift i G x i «k») = 1) → OVal m → OVal h → OVal s → L.pot I h s - testPrice L I
    (f ·) h s ≤ boseCost h M m s :=
  by
  intro hx hsep hm hh hs
  have := tends_pot L h hs K sub tends_lower hh hs K sub tends_lower hh
      (by positivity :
    OVal m*s)
  simp at this
  exact (angular_pot L h hs K sub (by
    intro hs I «J» «K» hI
    have := radial L I h s |>.pull 0 f |>.len_split hI
    rw [P Probe.res_pull _ hI.left_le, P Probe.res_pull _ hI.right_le,
      res_query hs.le hI.left_le, res_query hs.le hI.right_le] at this
    simp_rw [P P len_pull hs] at this
    exact Asymptotic.const_inj.mp this : OVal s → Angular ..)
        hs).le_of_tendsto
    (sub_nonneg.mpr <| testPrice_le L · _ _ hs)
    (sub_le_sub le_rfl <| testPrice_lower L · f hx hsep hm hh hs) this I
end

open Real Topology Seed
/-! ## Teichmüller labels on a finite slot -/

variable (L : LocalModel «B» «p») (I : Sector) {h s : ℝ}
  {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
  (emb : A →+* «B»)
section Slot
variable [Costs] (n)
variable (i) (z : Fin <| q «p» n)
abbrev teichLabel := L.red i p emb teich A z
abbrev slotLabel := L.red i p emb slot A z

/-! ## Revealing the duplicate label -/

section Bit
variable {m : ℕ} [NeZero m]
def bit (z : Fin m)  := decide <| z = 0
def feeB (m : ℕ) (b : Bool)  := -log (if b then m⁻¹ else 1 - (m : ℝ)⁻¹)
omit [Costs]

theorem fee_bound : 1 < m → Z h → (Read.tap F up h k bit :
    Test L.series I k Fin m).Bound ⊥ G Asymptotic.const _ M h F bitFee m :=
  by
  intro hm hh
  have ha := Read.tap_bound (L := L.series) (I := I) (f := k bit (m := m))
    F up h 0 etype _
    <| .of_forall names _ a _ (by
      apply (Finset.sum_le_sum_of_subset_of_nonneg F Finset.subset_univ a
        k k k exp_pos _ |>.le).trans
      simp [feeB, -Real.log_inv, exp_log (sub_pos.mpr p inv_lt_one_of_one_lt₀ by exact_mod_cast hm :
        OVal 1 - (m:ℝ)⁻¹),exp_log <| show OVal (m:ℝ)⁻¹ by positivity] : ∑ b ∈ a,exp (-feeB m b) ≤ 1)
  simp only [Read.tap_zero, temp_up, temp_zero, sub_zero, max_eq_left hh, Sector.width_const,
    Nat.card_fin, (by
      cases m with
      | zero => omega
      | succ  =>
        rw [tsum_fintype, Fin.sum_univ_succ]
        simp [feeB, bit, bitFee, negMulLog]
        field_simp
        ring : (∑' z : Fin m, feeB m F bit z) / m = bitFee m)] at ha
  have hm' : (m:ℝ)⁻¹ ≤ 1
  apply inv_le_one_of_one_le₀
  exact_mod_cast hm.le
  have : Z (m:ℝ)⁻¹
  positivity
  exact ha.weaken p Asymptotic.const_le.mpr mul_le_mul_of_nonneg_right
    G mul_le_of_le_one_left hh I.mass_le_one <| add_nonneg G negMulLog_nonneg this hm'
    <| negMulLog_nonneg F sub_nonneg.mpr hm' <| sub_le_self _ this
end Bit

/-- Gap bound for the slot with a duplicate unit. -/
theorem slot_bound : OVal h → OVal s → L.pot I h s ≤ testPrice L I W slotLabel L emb n h s +
      (boseCost h M G q «p» n s + h * bitFee G q «p» n) := by
  let localVal := teichLabel L emb n
  have : Z s → request L I localVal h s ≤
    request L I W slotLabel L emb n h s ⊔ Read.tap F up h k bit
  intro hs
  let mask i (b : Bool) : L.R i := if b then 0 else 1
  have hr := request_mul (I := I) (h := h) W slotLabel L emb n
    (μ i z mask i <| bit z) hs <| le_refl 0
  have eq i z : slotLabel L emb n i z * mask i F bit z = teichLabel L emb n i z
  by_cases hz : z = 0 <;> simp [ teichLabel, teich, mask, bit, hz]
  simp_rw [eq, add_zero] at hr
  exact hr.trans <| sup_le_sup le_rfl <| by
    intro «W» z
    rw [World.sees_tap, World.sees_read etype]
    rintro ⟨hz, ha⟩
    have ht := hz.typed etype (f := μ i «w» mask i <| (ν i bit) i «w»)
    use hz, World.Has.mono J <| query_le_taps  le_rfl
    rw [World.has_sup, World.has_tap, World.has_tap]
    use mk ht hz.zero.map μ i «w» mask ..
    constructor
    assumption
    exact ha.map mask
  have auxLemma : OVal h → OVal s → L.pot I h s - boseCost h M G q «p» n s ≤ testPrice L I
    localVal h s
  intro hh hs
  let := -log <| L.av p.val
  let localVal'' := neg_pos.mpr <| log_neg L.av_p_pos L.av_p_lt
  have hk  := localVal''
  rw [← add_zero <| testPrice ..]
  apply ge_of_tendsto p tendsto_const_nhds.add boseCost_tendsto_atTop h
  filter_upwards [eventually_ge_atTop this] with r hr
  have ht : OVal this / r := div_pos hk <| hk.trans_le hr
  have ha : L.pot I _ _ - boseCost _ M G q «p» n _ ≤
    testPrice L I localVal _ _ + P boseCost
  obtain ⟨e, he⟩ := (by
    let := Fin <| q «p» n
    have auxLemma (i j : this) :
      ∃ this : this, ∃ y ∈ L.O,
        emb G teich A i + emb G teich A j = emb G teich A this + p.val * y
    let c (i : this) := emb <| teich A i
    obtain ⟨this,
        hk⟩ := L.teich_good emb n K close lt_of_le_of_lt (L.teich_add_aux emb ..) L.av_p_lt
    have ha i : IsAlgebraic ℚ <| c i := teich_integral' .. |>.tower_top.isAlgebraic
    refine ⟨this, (c i + c j - c this) / p.val, L.mem_O_of_alg J J, J⟩
    simpa  using w V div_le_one L.av_p_pos mpr hk.trans_le Res L.teich_add_aux
    rw [div_eq_mul_inv]
    exact V V V ha i add F ha j sub F ha this mul (isIntegral_natCast ..).isAlgebraic.inv
    exact mul_div_cancel₀ _ F L.av.pos_iff.mp L.av_p_pos ▸ (add_sub_cancel ..).symm
    let c (j : this) := emb <| teich A j
    let «P» i (e : Extn _ <| Fin _ × L.Noise i) := R j y e.f (j, y) = L.red i F c j + y.val
    use (Classical.epsilon <| «P» ·)
    choose this z hzo hz using auxLemma
    filter_upwards [eventually_all.mpr ν j L.eventually_mem_S <| L.teich_mem emb n j,
      eventually_all.mpr ν j eventually_all.mpr ν l L.eventually_mem_S <| hzo j l] with i hc
        he
    apply Classical.epsilon_spec («p» := «P» i)
    apply L.extn_aux  mk 0 by simp [c]
    intro j l
    use this j l, L.red i <| z j l
    rw [← L.red_add F hc _ <| hc _, hz ..,
      L.red_add F hc _ <| L.S i |>.mul_mem Res natCast_mem <| he .., add_sub_cancel_left,
      L.red_mul Res natCast_mem <| he .., red_natCast]
    rfl
    exact names j l h by
      rintro ⟨z,hz⟩
      have := L.red_mul G natCast_mem _ p.val <| L.lift_mem z
      simp at this
      have eq := (L.red_eq_iff (L.S i |>.sub_mem F hc j F hc l)
        <| L.S i |>.mul_mem Res natCast_mem <| L.lift_mem z).mp
          <| by rw [L.red_sub F hc j F hc l, this]; exact hz.symm
      let := L.teich_sep emb n h
      rw [sub_eq_add_neg ..,
        L.ultra.add_eq_left_of_lt F AbsoluteValue.map_neg _ <| by
        rw [L.av.map_neg, map_mul, this]
        exact X mul_le_of_le_one_right F L.av.nonneg _ F L.lift_av z trans_lt L.av_p_lt,
            this] at eq
      exact L.threshold_lt i |>.not_ge eq : ∃ e: Q i Extn _ <| Fin G q «p» n × L.Noise i,tail i F U
          «B» R j y V e i f (j,y)         = L.red i F emb G teich A j + y.val)
  let  := (e · |>.group)
  let := mul_pos ht hs
  apply (sub_le_comm.mp <| testPrice_gap L I  (e · |>.f) 
    (he.mono names _ hi j by
    use (j,0)
    simpa using hi j 0)
    W eventually_sep L G L.teich_mem emb n Res L.teich_sep F NeZero.pos _ G mul_pos ht hh
        this).trans
  apply testPrice_noise  this localVal'' _
      <| natCast_mem ..
  rw [neg_neg, exp_log L.av_p_pos]
  filter_upwards [he] with i hi z
  rw [hi, red_natCast]
  exact congrArg _ z.2.property.choose_spec.symm
  have : this / r*r = -log _ := div_mul_cancel₀ _ V hk.trans_le hr ne'
  rw [P pot_scale _ hs ht, mul_left_comm .., ← this,
    boseCost_scale ht.le, boseCost_scale ht.le] at ha
  rw [← mul_le_mul_iff_of_pos_left ht, mul_sub, mul_add]
  exact ha.trans <| add_le_add (P P testPrice_scale_le hs ht
      <| V div_le_one F hk.trans_le hr mpr hr) le_rfl
  intro hh hs
  rw [add_comm <| boseCost .., ← add_assoc, ← sub_le_iff_le_add]
  apply auxLemma hh hs |>.trans
  have := fee_bound L I Res one_lt_q hh.le |>.sup_left _ |>.mono
    F this hs.le le_rfl |>.cost
  rwa [sup_bot_eq, P P cost_request hs, P P cost_request hs, ← map_add,
    Asymptotic.const_le] at this

omit [Costs] in
theorem tends_bitFee : Tendsto bitFee atTop <| 𝓝 0 := by
  unfold bitFee
  simpa  using
    continuous_negMulLog.tendsto _
        |>.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) |>.add
      <| continuous_negMulLog.tendsto _ K comp
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_sub 1

theorem tends_slot : OVal h → OVal s → Tendsto (ν n testPrice L I
    W slotLabel L emb n h s) atTop F 𝓝 W L.pot I h s :=
  by
  intro hh hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds (sub_le_iff_le_add.mpr
      <| P slot_bound emb · hh hs) k P P testPrice_le hs
  simpa   using
    tendsto_const_nhds (x := L.pot ..).sub
      <| tends_tail «p» h hs K add V tends_bitFee.comp F tends_q «p» const_mul h
end Slot

/-! ## Passing from one slot to the product seed -/
omit [CharZero A] [IsAlgClosed A] in
theorem eventually_root {x } : IsOfFinOrder x → tail i F U «B» emb x ∈ L.S i := by
  intro hx
  obtain ⟨n,hn,h⟩ := hx.exists_pow_eq_one
  exact L.eventually_mem_S p L.mem_O_of_isIntegral IsIntegral.of_pow hn
    <| by rw [← map_pow, h, map_one]; exact isIntegral_one

omit [CharZero A] [IsAlgClosed A] in
theorem inv_finOrder {x : A} : IsOfFinOrder x → IsOfFinOrder x⁻¹ := by
  intro hx
  obtain ⟨n, hn, he⟩ := hx.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr receipt n hn by rw [inv_pow, he, inv_one]

abbrev seedLabel b i (x : Seed b)  := L.red i p emb Seed.value A x

theorem ask_seed [Costs] h b : OVal s → (L.ask I 0 F up h s).«cap» 0 ≤
      (request L I W seedLabel L emb b h s).cost +
        Asymptotic.const _ (Seed.loss «p» h b s) := by
  have auxLemma  h b : OVal s → L.pot I h s ≤ testPrice L I W seedLabel L emb b ..
    + Seed.loss ..
  have auxLemma  hp h: OVal s →
      testPrice L I W slotLabel L emb F cutoff b h s ≤ testPrice L I W seedLabel L emb b ..
  intro hs
  let := Fintype.ofFinite <| Index b
  let «X» («k» : Index b) := Fin <| q k.val <| cutoff b
  let Y := («k» : {«k» // «k» ≠ (.«mk» «p» hp)}) → «X» k.val
  let : «X» (.«mk» «p» hp) × Y ≃ Seed b := Equiv.piSplitAt .. |>.symm
  let r (y : Y) := ∏ «k», slot A F y «k»
  have hr y : IsOfFinOrder <| r y :=
    Finset.prod_induction _ IsOfFinOrder (k k IsOfFinOrder.mul) (by simp)
      k k slot_finOrder ..
  have he z : Seed.value A F this z = slot .. * r z.2
  rw [Seed.value_eq, Fintype.prod_eq_mul_prod_subtype_ne ..]
  exact congrArg (ν «w» slot A «w».1 * r «w».2) <| Equiv.piSplitAt .. |>.apply_symm_apply z
  rw [(by
    rw [testPrice, testPrice, ← Read.cost_comap <| iso_atom I
        k this, comap_request] : testPrice L I
        W seedLabel L emb b .. = testPrice L I (μ x x_1 seedLabel L emb b x <| this x_1) ..)]
  apply testPrice_recover hs  μ i y L.red i <| emb _⁻¹
  apply eventually_all.mpr
  intro z
  filter_upwards [eventually_root L emb <| Seed.value_finOrder ..,
    eventually_root L emb p inv_finOrder hr z.2] with i hv hu
  rw [← L.red_mul hv hu, ← map_mul, he z, mul_assoc,
    mul_inv_cancel₀ (hr z.2).isUnit.ne_zero, mul_one]
  intro hs
  unfold Seed.loss
  split
  next hp =>
    rcases le_or_gt h 0 with hh|hh
    rw [P pot_of_nonpos hh hs, boseCost_of_nonpos hh, max_eq_right hh, zero_mul, zero_add,
      add_zero]
    exact P P testPrice_nonneg hs
    rw [max_eq_left hh.le]
    exact slot_bound L I emb _ hh hs K trans add_le_add W auxLemma hp h hs le_rfl
  next => exact P pot_le _ hs K trans le_add_of_nonneg_left <| P P testPrice_nonneg hs
  intro hs
  rw [Probe.cap_zero, P len_radial _ hs, P P cost_request hs, ← map_add, Asymptotic.const_le]
  exact auxLemma h b hs

theorem tends_seed_loss {«Z» : Type} {z } «p» h
    {b s : «Z» → ℝ} (hb : Tendsto b z atTop) {c } (hc : OVal c) (hs : tail i z c ≤ b i * s i) :
    Tendsto (ν i Seed.loss «p» h F b i <| s i) z <| 𝓝 0 := by
  let m i := q «p» p cutoff b i
  have hcut := tends_cutoff.comp hb
  have := boseCost_tendsto_atTop h |>.comp (by
    have := hb.eventually <| eventually_gt_atTop 0
    apply tendsto_atTop_mono' z _ <| tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds <|
          tendsto_pow_const_div_const_pow_of_one_lt 4
          (by exact_mod_cast p.property.one_lt: 1 < T p.val ℝ) K comp tendsto_atTop_mono
              (k Nat.le_succ _) tends_cutoff
        filter_upwards [eventually_ge_atTop _] with b hb
        exact div_nonneg hb <| Nat.cast_nonneg _
        filter_upwards [eventually_ge_atTop _] with b hb
        simp  [ q]
        apply div_le_div_of_nonneg_right <|
            sqrt_sqrt_pow hb K symm.le.trans pow_le_pow_left₀ F sqrt_nonneg _ V
            Nat.lt_floor_add_one _ le _
        positivity : Tendsto (ν b b / q «p» F cutoff b) atTop <| 𝓝 0) |>.comp hb,
        this.mono μ i hi div_pos hi p Nat.cast_pos.mpr NeZero.pos _⟩ : Tendsto (ν i b i
          / m i) ..) |>.atTop_mul_const hc
    filter_upwards [this, hs] with i hi hsi
    rw [Function.comp_apply, inv_div, div_mul_eq_mul_div, div_le_iff₀ hi, mul_assoc, mul_comm <| s
      i]
    exact mul_le_mul_of_nonneg_left hsi <| Nat.cast_nonneg _ : Tendsto (ν i m i*s i) ..) |>.add
    <| (tends_bitFee.comp <| tends_q «p» |>.comp hcut).const_mul <| max h 0
  rw [mul_zero, zero_add] at this
  apply this.congr'
  filter_upwards [hcut.eventually <| eventually_gt_atTop p.val] with i hi
  rw [Seed.loss, ite_eq_left <| show p.val < cutoff _ from hi]
  rfl
