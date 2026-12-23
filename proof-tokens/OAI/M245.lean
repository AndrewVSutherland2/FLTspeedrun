import OAI.M244
import OAI.NumberTheory.Beal.JetBounds.MarkerReadings
import OAI.NumberTheory.Beal.Packet.Bounds
import OAI.NumberTheory.Beal.Packet.Full
import OAI.NumberTheory.Beal.Packet.Laws
import OAI.NumberTheory.Beal.SectorTap.Sweep
import OAI.NumberTheory.Beal.WindowPrice.Recession
-- From OAI/NumberTheory/Beal/Calibration/SweepTag.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/SweepNoise.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/SweepDither.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/SweepBookkeeping.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/Sweep.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration
section
open ProbeCalculus
section
variable {K} [Field K] [NumberField K] {q A «J»}
namespace SweepData
open OAI.NumberTheory.Transcendence.Arith  WindowPrice

variable [Fintype A] [DecidableEq A] [Fintype «J»]
  {s : SweepData K q A «J»} {g}
  {v : FinPlace K} {κ} {L : ScaledModel v κ}
  (r : L.SweepPack s.P.angle.cut F span g F g.r 12000)

def tags : s.Tags L.series where
  N := r.N
  probe j := r.jet V s.reb j slot
  markers := s.P.markers s.slots s.top |>.read L
def slotEmb (hs : s.Valid g) : «J» ↪ Slot K := .«mk» _ hs.slot_injective

theorem tags_valid [L.WindowLaws] (hs : s.Valid g) : tags r |>.Valid F tile v <| g.r 12000 where
  markers := (by
    refine Read.UB.bound <| Read.UB.mono J le_rfl <| s.P.read_markers_le_tap L s.slots
    simp only [hs.markers_eq, Test.read_sum, markerCost, Finset.mul_sum, map_sum, ← mul_assoc]
    exact Read.ub_finset_sup μ _ _ Read.ub_finset_sup μ _ _ s.P.read_marker_ub L _ _
        hs.base_le_top :
          s.P.markers .. |>.read L |>.Bound F s.basal L.series
      <| Asymptotic.const L.U s.markerCost)
  supply {«W» x} hx {a j} ha {d} hd i := by
    exact r.supply _ (s.P.feeds_out x a
      G le_trans (by gcongr; exact hd.2) (by rates [hs.top] : 4 * g.r 12000 ≤ s.top)
      (s.P.sees_markers.mp hx|>.2 a _ <| by
      simpa only [hs.slots_eq] using Multiset.mem_sum.mpr receipt j ha by simp) i) F hs.slot_le j
        F hs.base_nonneg.trans hd.1 hd.2
  joint := ν a by
    let b := s.labels a |>.map <| slotEmb hs
    have h := r.joint V tile v play F ModO.modO_rep _ (by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact hs.slot_le j) (by
      intro i hi j hj hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hj
      exact hs.slot_disjoint (hne <| congrArg _ ·) : (b : Set <| Slot K).Pairwise _)
        hs.base_nonneg hs.base.2
    simp only [b, Finset.sup_map, Finset.sum_map, Angle.cut_J, Angle.mass_mid, mul_assoc] at h
    simp  [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    assumption
  ceil j _ hd := r.ceil _ F hs.slot_le j F hs.base_nonneg.trans hd.1 hd.2
  stable j _ hd a := r.stable _ a F hs.slot_le j F hs.base_nonneg.trans hd.1 hd.2
  defect j d hd := by
    apply r.defect _ F hs.slot_le j F hs.base_nonneg.trans hd.1 hd.2 le_rfl |>.le.trans
    simp [band, mul_assoc]
end SweepData
end
open NumberField Real
section
variable {K } [Field K] [NumberField K] {q A «J»}
namespace SweepData
open  Sweep SectorTap

 
variable [Fintype A] [DecidableEq A] [Fintype «J»]
  {s : SweepData K q A «J»} {g ι} {«u» : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)]
  (L : Series «u») {v}

def residual (hs : s.Valid g) :
    Residual s.B s.depth (ν a 2 * V s.P.leaf a width) s.len := .«mk» s.rank s.lo hs.diag (fun σ a
      b h => hs.tri σ a b h |>.imp_right fun mk hr hd => mk hr max_le_max_left _ hd)
          (μ σ a hs.len .. |>.1) hs.norm_sq

omit [DecidableEq A] [Fintype «J»] [Fact _] in
theorem basal_supply n {f : s.Assign n → 𝓞 K} :
    Read.tapMod s.P.angle.cut s.base 0 f ≤ s.jointBasal n L := by
  refine V Read.tapMod_le_tap Res s.context_typed trans <| Read.le_iff.mpr names «W» y hy J
  rw [jointBasal, World.sees_tap] at hy
  exact World.sees_tap.mpr mk hy.1 hy.2.map _

theorem noiseBound (hs : s.Valid g) (hp : PrimeOK g v)
    d «R» (hd : g.r 10 + 1 ≤ d) (hdr : d ≤ «R») (hr : 2 * g.r 510000 ≤ «R»)
    (hEnt : SweepEntropy K d) :
    s.NoiseBound F tile v L (d^2) <| d * g.r 12000 * «R» * exp (-d/4) where
  taps h i a := by
    rw [noisy, World.sees_finset_sup] at h
    obtain ⟨_, ha⟩ := World.sees_finset_sup.mp <| h.2 i <| Finset.mem_univ _
    exact (V World.sees_tapMod Res s.context_typed mp <| ha a <| Finset.mem_univ _).2
  bound := by
    let e := d * g.r 12000 * «R» * exp (-d/4)
    rw [(by
      simp [entropy, mul_assoc] : s.entropy _ e =
        ∑ _i : Fin q, (s.P.angle.ω *
          S a C F s.depth a s.base * (s.vol a + d^2) + Fintype.card A * e)), map_sum]
    let «B» i: s.OnBoth _ L:= Finset.univ.sup ν a Read.tapMod s.P.angle.cut s.base 0
        (s.mix F tile v i · a)
    refine Read.bound_finset_sup («S» := «B») J |>.mono le_rfl
      <| Finset.sup_le μ _ _ Finset.sup_le μ _ _ basal_supply L _
    intro i _
    rw [← s.P.angle.mass_mid]
    refine hEnt L F residual hs  J
      hs.base_nonneg hs.base.2 (ν a mk F s.base_le_depth a hs.depth_le a)
      hdr J _ (k s.context_typed ..) J
    change s.P.angle.all.hi - s.P.angle.all.lo ≤ 2
    linarith  [s.P.angle.all_hi, s.P.angle.all_lo]
    intro a
    obtain ⟨ha, hb⟩ := hs.width a
    constructor
    linarith  [ g.r_pos 490000]
    linarith
    exact names σ a x hs.mix_norm hp .. |>.trans <| exp_le_exp.mpr <| add_le_add le_rfl hd
end SweepData
end
open Matrix Cone
variable {K } [Field K] [NumberField K] {q A «J» }
namespace SweepData
variable [Fintype A] [DecidableEq A] [Fintype «J»]
  {ι } {«u» : Ultrafilter ι} {L : Series «u»} {«W» : World L}
  {s : SweepData K q A «J»}
  (n) (t : s.Tags L)
namespace Tags
def initial  :=
  s.noisy .. ⊔ (t.markers ⊔ s.basal L).prod W s.noiseTap n L s.base

/-- Read tags on `C`-rows of noise, for some array of depths. -/
def encoded (d : A → «J» → ℝ) : s.OnNoise n L :=
  Finset.univ.sup ν i Finset.univ.sup ν a s.labels a |>.sup ν j X t.probe j G d a j read μ _ z
      modO t.N <| (V s.reb j «C» *ᵥ n.vec i z) a

/-- On individual noise letters, base taps and full tags. -/
def winnings (H : ℝ) : s.OnNoise n L :=
  Read.pi ν p s.atomTap .. ⊔ t.single n H p.2
variable {n t g } {c e H y } {z }
open ProbeCalculus.World

theorem sees_encoded d (hz : W.Assigns (k s.noise n) z) :
    W.Sees G t.encoded n d z ↔ R i a Local j F s.labels a W.HasResidue G t.probe j G d a j μ «k»
        «w» (V s.reb j «C» *ᵥ n.vec i G z «k» «w») a:= by
  have ht (f : _ → ModO K t.N) :
      ∀ᶠ _k : ι in «u», V s.noise n Typed s.P.angle.mid f := .of_forall k s.noise_typed ..
  simp only [encoded, sees_finset_sup, hz, true_and, Finset.mem_univ,
    forall_true_left, sees_read <| ht _, HasResidue]
section
variable (hs : s.Valid g)
include hs
end

def padded n (t : s.Tags L) H   :=
  t.initial n ⊔ (t.encoded n μ _ _ H).right _

theorem padded_upper : s.Valid g → t.Valid n H → s.NoiseBound n L c e → g.r 12000 ≤ H →
    X t.padded n H cost ≤ V t.initial n cost + Asymptotic.const «u» F s.padding H :=
  by
  let localVal := t.encoded n s.level
  have auxLemma : s.Valid g → t.Valid n H → s.NoiseBound n L c e → g.r 12000 ≤ H →
    localVal.right _ ≤ t.initial n
  intro hs ht hb hH «W» y hy
  refine sees_right.mpr mk hy.assigns J
  rw [initial, sees_sup, sees_prod, sees_sup] at hy
  have hz := hy.2.2.assigns
  apply sees_encoded s.level hz |>.mpr
  intro i a j ha
  have hd := (mk Res s.base_le_level hs.level_le a j ha |>.trans hH : s.level .. ∈ Set.Icc s.base
      H)
  have hp := ((by
    have auxLemma {cut } {d }
      «M» (v : W.Val k A → 𝓞 K) a 
      (hv : Q b «M» a b ≠ 0 → W.HasTapMod cut d 0 μ «k» «w» v ..) :
      W.HasTapMod cut d 0 μ «k» «w» («M» *ᵥ v «k» «w») a
    apply hasTapMod_pointwise_sum
    intro b _
    by_cases h : «M» a b = 0
    simp  [h]
    exact hasTapMod_zero
    exact hv b h |>.mul_left _
    intro ha
    rw [← hs.rebate j |>.factor]
    simp  [← mulVec_mulVec]
    apply auxLemma ..
    intro b h
    exact hb.taps hy.1 .. |>.mono <| hs.level_le_depth a b j ha h : j ∈ s.labels a → W.HasTapMod
        s.P.angle.cut G s.level a j 0       μ «k» «w» (V s.reb j «C» *ᵥ s.mix n i G y «k» «w») a)
            ha) |>.hasResidue_exact <| ht.ceil j hd
  simp  [mix, mulVec_add] at hp
  apply (hasResidue_focus s.P.angle.mid_le <| hz.typed <| .of_forall k s.noise_typed n ν z
      (V s.reb j «C» *ᵥ n.vec i z) a).mp
  exact add_sub_cancel_left _
    (μ «k» «w» (V s.reb j «C» *ᵥ n.vec i _) a) ▸ hp.sub <| by
      apply hasResidue_mulVec (ht.stable j hd |>.focus s.P.angle.mid_le) ..
      intro b h
      exact ht.supply hy.2.1.1 (s.mem_labels.mpr <| hs.rebate j |>.active_C a
          F s.mem_labels.mp ha b h) hd i
  intro hs ht hb hH
  have hLocal : (t.encoded n ..).UB localVal <| Asymptotic.const «u»
      <| s.padding H
  rw [(by
    simp [Finset.mul_sum, padding, mul_assoc] : s.padding H =
      ∑ _i : Fin q, S a ∑ j ∈ s.labels a,
        s.P.angle.ω * M M 2 V s.band j len C H G s.level a j), map_sum]
  apply Read.ub_finset_sup
  intro i _
  rw [map_sum]
  apply Read.ub_finset_sup
  intro a _
  rw [map_sum]
  apply Read.ub_finset_sup
  intro j ha
  exact Probe.read_ub (.of_forall k s.noise_typed ..) .. |>.weaken
    <| ht.defect j <| (mk Res s.base_le_level hs.level_le a j ha |>.trans hH : s.level .. ∈
        Set.Icc s.base H)
  apply (hLocal.comap <| .of_forall k Env.local_snd).sup_left
    _ |>.cost.trans
  exact add_le_add (Read.cost_mono <| sup_le le_rfl <| auxLemma hs ht hb hH) le_rfl

/-- Dither inequality: the price of markers plus **pure** taps is bounded
using the noisy estimate, less rebates (winnings net of padding). -/
theorem dither : s.Valid g → t.Valid n H → s.NoiseBound n L c e → g.r 12000 ≤ H →
    (t.markers ⊔ s.raw L).cost + Asymptotic.const «u» F s.reward H ≤
      Asymptotic.const «u» (s.leafCost + s.markerCost + s.entropy c e + s.padding H) := by
  let localVal := t.markers ⊔ s.raw L
  have auxLemma : s.Valid g → t.Valid n H → s.NoiseBound n L c e → g.r 12000 ≤ H →
    localVal.cost + X t.winnings n H cost ≤ X t.padded n H cost
  intro hs ht hb hH
  have hLocal : localVal.left _ ≤
    t.initial n ⊔ (s.noiseTap n L H).right _
  refine Read.le_iff.mpr names «W» y hy sees_left.mpr mk hy.assigns J
  rw [initial, sees_sup, sees_sup, sees_prod, sees_sup, sees_right] at hy
  have hx := hy.1.2.1.1.assigns
  refine sees_sup.mpr mk hy.1.2.1.1 sees_finset_sup.mpr mk hx μ a _ sees_finset_sup.mpr mk hx μ i
      _ sees_tapMod_of F s.P.typed _ hx J
  have hp := hb.taps hy.1.1 i a |>.mono <| le_max_right ..
  simp  [mix, mulVec_add] at hp
  let f z := (s.B *ᵥ n.vec i z) a
  obtain ⟨hz, hz'⟩ := sees_tap.mp hy.2.2
  exact add_sub_cancel_right _ (μ «k» «w» f _) ▸ hp.sub <| hasTapMod_of_at
    (hz.typed <| .of_forall k s.noise_typed .. |>.mono s.P.angle.mid_le)
    F hz.zero.map _ F hz'.map _ μ _ _ by simpa using hs.depth a |>.trans hH
  refine Read.cost_decouple J _
    <| hLocal.trans <| sup_le_sup le_sup_left le_rfl
  refine Read.le_iff.mpr names «W» y hy sees_right.mpr mk hy.assigns J
  rw [padded, initial, sees_sup, sees_sup, sees_prod, sees_right] at hy
  exact sees_sup.mpr ⟨hy.1.2.2, hy.2.2⟩ |>.mono <| by
    intro «W» z hz
    have ha := hz.assigns
    rw [sees_sup, noiseTap, sees_tap, sees_encoded _ ha] at hz
    rw [winnings, sees_pi]
    rintro ⟨i, a⟩
    have hia := assigns_pi.mp ha (i, a)
    refine sees_sup.mpr ⟨sees_tap.mpr mk hia hz.1.2.map μ _ z z _,
      sees_finset_sup.mpr mk hia μ j hj J⟩
    refine (sees_read <| by simp).mpr mk hia J
    have h := hasResidue_mulVec (ht.stable j mk F hs.base.2.trans hH le_rfl) _
      _ a μ b hb hz.2 i b j <| s.mem_labels.mpr
          <| hs.rebate j |>.active_D a F s.mem_labels.mp hj b hb
    simp  [ hs.rebate j |>.inv] at h
    assumption
  intro hs ht hb hH
  have h := auxLemma hs ht hb hH |>.trans <|
    padded_upper hs ht hb hH |>.trans <| add_le_add (by
      refine hb.bound _ |>.trans <| add_le_add J le_rfl
      rw [sup_eq_right.mpr <| by
        rw [jointBasal, ← Read.prod_tap_id]
        exact sup_le_sup G Read.comap_mono (.of_forall k Env.local_fst) le_sup_right le_rfl,
          Read.prod_cost]
      refine add_le_add (ht.markers _ |>.trans J) le_rfl
      rw [sup_idem, map_add, basal, Packet.cost_tap_id _ _ hs.base_nonneg, leafCost] :
          V t.initial n cost ≤
        Asymptotic.const «u» B s.leafCost s.markerCost + (s.noiseTap n L s.base).cost
        + Asymptotic.const «u» G s.entropy c e) le_rfl
  rw [(by
    rw [winnings, Read.pi_cost, noiseTap, Read.cost_tap_id_pi]
    simp only [ht.joint]
    rw [Finset.sum_add_distrib, atomTap, add_right_inj, ← map_sum, Fintype.sum_prod_type]
    simp  [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
       Finset.mul_sum,  mul_assoc, reward] : X t.winnings n H cost =
      (s.noiseTap n L s.base).cost + Asymptotic.const «u» F s.reward H)] at h
  grind
end Tags
end SweepData
end
open NumberField Module BigOperators
section
variable {K} [Field K] [NumberField K] {q A «J»}
namespace SweepData
variable [Fintype A] [DecidableEq A] [Fintype «J»]
  {s : SweepData K q A «J»} {g}
section
variable (s )
def leafTerm a   := s.base * s.vol a

def bandTerm a   :=
  ∑ j ∈ s.labels a, 2 * V s.band j len * C s.top F V s.reb j f a

def markerTerm a   :=
  2 * ∑ j ∈ s.labels a, V s.P.angle.leaf F s.band j len * C s.top s.base

def padTerm H a   :=
  ∑ j ∈ s.labels a, 2 * V s.band j len * C H G s.level a j

def rewardTerm H a   :=
  ∑ j ∈ s.labels a, 2 * V s.band j len * C H s.base

omit [Fintype A] [DecidableEq A] [Fintype «J»] in
theorem depth_id a :
    s.depth a = s.h a + max C s.base F s.h a 0 := by
  simp_all [add_max, add_sub_cancel, add_zero, depth]
end
variable [Nonempty A]

/-- Bill the dither inequality. -/
theorem dither_testPrice (hs : s.Valid g) (ht : s.base ≤ s.top)
    (hL : Q D V s.P.angle.leaf D len ≤ D.len + 4 * s.P.angle.η)
    {c e H cost } : Z c → cost + s.reward H ≤ s.leafCost + s.markerCost + s.entropy c e
        + s.padding H → cost / M M q s.P.angle.ω F Fintype.card A ≤
      s.pred +
      (g.r (-9_000_000) * (finrank ℚ K * g.r 600000) +
        (g.r 6000 + g.r (-9_000_000)) * c +
        Fintype.card «J» * M M 8 s.P.angle.η C s.top s.base +
        e / s.P.angle.ω) := by
  have auxLemma (hs : s.Valid g) H c e :
    (s.leafCost + s.markerCost + s.entropy c e + s.padding H - s.reward H) /
        M M q s.P.angle.ω F Fintype.card A =
      𝔼 a, B F s.leafTerm a M C F s.depth a s.base B F s.vol a c +
        𝔼 a, (s.markerTerm a + s.padTerm H a - s.rewardTerm H a) +
      e / s.P.angle.ω
  rw [(by
    unfold leafCost leafTerm vol
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [hs.total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Embeddings.card]
    have hq : OVal q := Nat.cast_pos.mpr hs.q_pos
    have he : OVal finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
    simp only [ Finset.mul_sum, Leaf.width,  Finset.sum_div]
    field_simp : s.leafCost = q * s.P.angle.ω * S a s.leafTerm a)]
  unfold markerCost markerTerm  padding padTerm reward rewardTerm
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  suffices ∀ q «w» n l m c p r , OVal q → OVal «w» → OVal n →
      C B B B M M q «w» l M M M 2 q «w» m B M q M «w» c M M q n e M M q «w» p M M q «w» r/M M q
          «w» n =
        B l c/n + C B M 2 m  p  r/n + e/«w» from
    this _ _ _ _ _ _ _ _ F Nat.cast_pos.mpr hs.q_pos s.P.angle.omega_pos <| by positivity
  intros
  field_simp
  ring
  intro hc hd
  have hω := s.P.angle.omega_pos
  apply (div_le_div_of_nonneg_right F le_sub_iff_add_le.mpr hd <| by positivity).trans
  rw [auxLemma hs, (by
    simp [pred, Finset.expect_add_distrib, vol, bandTerm, band, labels, Finset.sum_filter] :
        s.pred = 𝔼 a, s.h a * s.vol a + 𝔼 a, s.bandTerm a)]
  apply le_trans <| add_le_add (add_le_add
    (Finset.expect_le_expect μ a _ (by
      rw [leafTerm, depth_id]
      linear_combination mul_le_mul_of_nonneg_left (by
        apply (Finset.sum_le_sum μ σ _ (hs.len ..).2).trans
        simp  [ Embeddings.card, nsmul_eq_mul] : s.vol a
            ≤ finrank ℚ K * g.r 600000) <| le_max_right .. : s.leafTerm a + C F s.depth a s.base *
                B F s.vol a c ≤
        s.h a * s.vol a + max C s.base F s.h a 0 * (finrank ℚ K * g.r 600000) +
          C F s.depth a s.base * c))
    <| Finset.expect_le_expect μ a _ (by
      unfold markerTerm padTerm rewardTerm bandTerm
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply le_trans _ <| add_le_add le_rfl <| mul_le_mul_of_nonneg_right
        F Nat.cast_le.mpr V s.labels a card_le_univ
        <| mul_nonneg G mul_nonneg (by norm_num) s.P.angle.pos.le <| sub_nonneg.mpr ht
      rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      linear_combination 2 * mul_le_mul_of_nonneg_right w hL s.band j F sub_nonneg.mpr ht + 2 *
        mul_le_mul_of_nonneg_left
        (show V s.reb j f a ≤ s.level .. from le_max_right ..) (s.band j).len_pos.le :
            s.markerTerm a + s.padTerm H a - s.rewardTerm H a ≤
        s.bandTerm a + Fintype.card «J» * M M 8 s.P.angle.η C s.top s.base)) le_rfl
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
    ← Finset.expect_mul, ← Finset.expect_mul, Finset.expect_add_distrib, Finset.expect_const
      Finset.univ_nonempty]
  grw [hs.tail, (by
    simp  [depth_id, Finset.expect_sub_distrib, Finset.expect_add_distrib,
      Finset.expect_const Finset.univ_nonempty]
    linear_combination hs.mean + hs.tail : 𝔼 a, C F s.depth a s.base ≤ g.r 6000 + g.r (-9_000_000))]
  apply le_of_eq
  abel
end SweepData
end
open Filter SweepData WindowPrice ProbeCalculus

open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.SectorTap Cone
    NumberField Real BigOperators in
open NumberField Real OAI.NumberTheory.Beal.Calibration.SweepData Sweep
    OAI.NumberTheory.Transcendence.Arith in
/-- Price the noisy test in a warm lab at an auxiliary prime. This bound
is uniform in the temperature, so the single-place fee vanishes at zero. -/
theorem sweepUpper K [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [JetAPI K] («S» : WindowPrice.System K) : tail g atTop SweepUpper K g S.C.cost := by
  filter_upwards [(by
    obtain ⟨N,hN⟩:= (eventually_cofinite.mp
        (w Place.eventually_iff_fin.mp Place.eventually_one w Int.cast_ne_zero.mpr discr_ne_zero K:
        ∀ᶠ v: FinPlace K in cofinite,v.abv _ =
          1) |>.image ν v v.resPrime.val).bddAbove
    filter_upwards [(by
      let «C» := ModO.repConstant <| RingOfIntegers.basis K
      have ht : Tendsto (fun g : Rate => exp <| 2 * g.r 70000) .. :=
        tendsto_exp_atTop.comp <| (Rate.tendsto_atTop <| by norm_num).const_mul_atTop <| by norm_num
      filter_upwards [ht.eventually <| eventually_ge_atTop _,
        w ht.eventually eventually_ge_atTop M 4 «C»] with g hg hc
      obtain ⟨v, hv, hv'⟩ := place_exists K
        <| show 1 ≤ exp M 2 F g.r _ from one_le_exp_iff.mpr <| by positivity
      use v, Nat.cast_lt.mp <| hg.trans_lt hv, hv.le
      intro σ z
      calc
        _ ≤ «C» * _ := ModO.norm_rep_le ..
        _ ≤ «C» * M 2 F exp _ ^ 2 := by
          have : Z «C» := ModO.repConstant_nonneg _
          simp; gcongr
        _ ≤ exp _ := by
          rw [show exp M 6 F g.r _ = exp M 2 F g.r _ ^ 3 by
            rw [pow_succ, sq, ← exp_add, ← exp_add]; ring]
          linear_combination exp _ ^ 2 * hc
        _ ≤ exp _ := exp_le_exp.mpr <| by rates : tail g atTop ∃ v : FinPlace K, N < v.resPrime.val
            ∧ PrimeOK g v)] with g hg
    obtain ⟨v, hv, hp⟩ := hg
    use v
    constructor
    exact of_not_not (hv.not_ge <| hN ⟨v, ·, rfl⟩)
    assumption : tail g atTop ∃ v : FinPlace K, v.abv F discr K = 1 ∧ PrimeOK g v), Rate.big_r <|
        Module.finrank ℚ K,
    Rate.tendsto_atTop (by decide : T 0 ℤ < 11) |>.eventually <| (by
      filter_upwards [sweep_basis K, eventually_ge_atTop 50,
        eventually_ge_atTop _] with d hb hd hm
      obtain ⟨b,hbin,hbout⟩ := hb
      have hd0 : Z d := le_trans (by norm_num) hd
      intro ι «u» _ L A _ «B» h «w» len r c t H «R» hc ht htH hh hR hw «X» _ _ «E» f hf hn
      have hH := ht.trans htH
      have hR0 := hd0.trans hR
      -- Cast shadows: two expansions of log-radius by d.
      let rad a := «w» a + d + d
      have hr a  := add_nonneg G add_nonneg (hw a).1 hd0 hd0
      have hr' a : rad a ≤ 3 * «R»
      grind
      obtain ⟨Y,_,_,«G»,e,proj,«k»,hs⟩ := exists_cast L b hc hH (by positivity) hd0 (names _ _ hx
          funext
        (hf · hx)) hr hr'
        μ x a hbin _ _ ν σ hn ..
      let «Z» := Box (K →+* ℂ) (rad · + d + d)
      let y (x : Y × «Z») := Box.val b x.2
      have hy : G.prod _ |>.Typed c.J y :=
        Env.local_atom.mp Env.local_snd |>.post <| Box.val b
      -- Symmetry and size of shadows.
      have hflip a : ∃ g : Y × «Z» ≃ Y × «Z», (Q x y F g x a = -y x a) ∧
          R x b b ≠ a → y F g x b = y x b
      obtain ⟨g,hg,hg'⟩ := Box.exists_flip  b a
      use Equiv.refl Y |>.prodCongr g, ν x hg x.2, ν x hg' x.2
      have hyn x (σ : K →+* ℂ) a : ‖σ <| y x a‖ ≤ exp B F «w» a M 5 d
      exact show «w» a + 5*d = rad a + d + d + d by ring ▸ hbout _ _ W Box.val_bound b x.2 a σ
      -- Literal bound and transfer.
      refine (transfer htH (hh · |>.2) hf hy «k» hs <| r.literal_bound L (hh · |>.1) (by
        positivity) hy hflip hyn).weaken
        <| Asymptotic.const_le.mpr <| add_le_add J J
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum μ a _ mul_le_mul_of_nonneg_left
          (add_le_add le_rfl <| overhead hd hm <| by positivity)
          <| sub_nonneg.mpr (hh a).1) c.J.mass_pos.le
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Embeddings.card, Nat.cast_mul]
      apply fee_small hd hm hR hH
      positivity
      positivity : tail d atTop SweepEntropy K d)]
    with g hp hK hent
  obtain ⟨v, hu, hp⟩ := hp
  intro q A «J» _ _ _ _ s hs
  have hd : OVal q * s.P.angle.ω * Fintype.card A
  have := hs.q_pos
  have := s.P.angle.omega_pos
  positivity
  refine div_le_iff₀ hd |>.mpr <| sub_nonpos.mp <| ge_of_tendsto (by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (a := 0) (s := Set.Ioi 0)
      <| tendsto_id (α := ℝ).mul_const <| s.test.fee / v.place.weight) J
  filter_upwards [self_mem_nhdsWithin] with κ hk
  refine sub_le_sub_left (div_le_iff₀ hd |>.mp J) _ |>.trans <| S.pf_single v hk <| Test.all_add
    .. |>.mpr mk G s.P.markers_pure _ _ s.P.taps_taps _ _ _ |>.pure
  apply S.W_transfer v hk |>.le G .div_const F .cost s.test _ <| .const _
  intro L
  obtain ⟨r⟩ := JetAPI.sweep L hk hu s.P.angle.cut _ F span_simple hp _ <| g.r_pos _
  let localVal := -g.r 11 / 4
  refine dither_testPrice hs hs.base_le_top J (H := g.r 12000)
    (e := g.r 11 * g.r 12000 * g.r 510001 * Real.exp localVal)
    w sq_nonneg g.r 11 J |>.trans
    <| add_le_add le_rfl J
  intro D
  apply s.P.angle.leaf_len_le D |>.trans
  linarith [s.P.angle.pos]
  have hw := Tags.dither hs G tags_valid r hs (noiseBound L.series hs hp _ F g.r 510001 (by
    rates) (by rates) (by rates) hent) le_rfl
  rwa [← Asymptotic.const_le , map_add, L.const_testPrice, test, Test.read_add, (by
    simp  [Packet.taps, Packet.tap, Test.read_sum]
    rfl : (s.P.taps ..).read L = s.raw L.series)]
  rw [s.P.angle.omega_eq]
  have : Real.exp localVal ≤ g.r _ := g.exp_le_r <| by rates
  rates [hs.angle, hs.top, hs.count, hs.base, Real.exp_pos <| localVal]
