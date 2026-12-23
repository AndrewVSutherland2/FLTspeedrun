-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.SweepProtocol
import OAI.NumberTheory.Beal.Packet.Full

noncomputable section
open NumberField Real Module Matrix
open scoped BigOperators
namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A «J» : Type}
namespace SweepData
variable [Fintype A] [DecidableEq A] [Fintype «J»]
variable {ι : Type} {«u» : Ultrafilter ι} {L : Series «u»} {«W» : World L}
variable {s : SweepData K q A «J»}
variable (n) (t : s.Tags L)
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

variable {n t} {g : Rate} {c e H : ℝ}
variable {y : W.Val (k s.Assign n)} {z : W.Val (k Fin q × A → n.α)}
open ProbeCalculus.World
theorem sees_encoded d (hz : W.Assigns (k s.noise n) z) :
    W.Sees G t.encoded n d z ↔ R i a Local j F s.labels a W.HasResidue G t.probe j G d a j μ «k»
        «w» (V s.reb j «C» *ᵥ n.vec i G z «k» «w») a:= by
  have ht (f : (Fin q × A → n.α) → ModO K t.N) :
      ∀ᶠ _k : ι in «u», V s.noise n Typed s.P.angle.mid f := .of_forall k s.noise_typed ..
  simp only [encoded, sees_finset_sup, hz, true_and, Finset.mem_univ,
    forall_true_left, sees_read <| ht _, HasResidue]

section
variable (hs : s.Valid g)
include hs
/-- From noisy row taps, we can tap the `C`-rows of noisy outputs
through the tag levels. -/
theorem tap_C (hb : s.NoiseBound n L c e)
    (hy : W.Sees Res s.noisy y) i a j : j ∈ s.labels a → W.HasTapMod s.P.angle.cut G s.level a j 0
      μ «k» «w» (V s.reb j «C» *ᵥ s.mix n i G y «k» «w») a := by
  have auxLemma {cut } {d }
    «M» (v : W.Val k A → 𝓞 K) (a : A)
    (hv : Q b «M» a b ≠ 0 → W.HasTapMod cut d 0 μ «k» «w» v «k» «w» b) :
    W.HasTapMod cut d 0 μ «k» «w» («M» *ᵥ v «k» «w») a
  apply hasTapMod_pointwise_sum
  intro b _
  by_cases h : «M» a b = 0
  simp  [h, zero_mul]
  exact hasTapMod_zero
  exact hv b h |>.mul_left _
  intro ha
  rw [← hs.rebate j |>.factor]
  simp  [← mulVec_mulVec]
  apply auxLemma ..
  intro b h
  exact hb.taps hy .. |>.mono <| hs.level_le_depth a b j ha h

theorem level_mem (hH : g.r 12000 ≤ H)
    a j (ha : j ∈ s.labels a) : s.level a j ∈ Set.Icc s.base H :=
  mk Res s.base_le_level hs.level_le a j ha |>.trans hH
end

def padded n (t : s.Tags L) (H : ℝ)  :=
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
  have hd := level_mem hs hH a j ha
  have hp := tap_C hs hb hy.1 i a j ha |>.hasResidue_exact <| ht.ceil j hd
  simp  [mix, mulVec_add, Pi.add_apply] at hp
  apply (hasResidue_focus s.P.angle.mid_le <| hz.typed <| .of_forall k s.noise_typed n ν z
      (V s.reb j «C» *ᵥ n.vec i z) a).mp
  exact add_sub_cancel_left _
    (μ «k» «w» (V s.reb j «C» *ᵥ n.vec i _) a) ▸ hp.sub <| by
      apply hasResidue_mulVec (ht.stable j hd |>.focus s.P.angle.mid_le) ..
      intro b h
      exact ht.supply hy.2.1.1 (s.mem_labels.mpr <| hs.rebate j |>.active_C a
          F s.mem_labels.mp ha b h) hd i
  intro hs ht hb hH
  have hLocal : (t.encoded n μ _ _ H).UB localVal <| Asymptotic.const «u»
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
    <| ht.defect j <| level_mem hs hH a j ha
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
  simp  [mix, mulVec_add, Pi.add_apply] at hp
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
    simp  [mulVec_mulVec, hs.rebate j |>.inv, one_mulVec] at h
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
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
       Finset.mul_sum,  mul_assoc, reward] : X t.winnings n H cost =
      (s.noiseTap n L s.base).cost + Asymptotic.const «u» F s.reward H)] at h
  grind
