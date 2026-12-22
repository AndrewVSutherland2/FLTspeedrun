-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.SweepProtocol
import OAI.NumberTheory.Beal.Packet.Full

noncomputable section
open NumberField Real Module Matrix
open scoped BigOperators
namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}
namespace SweepData
variable [Fintype A] [DecidableEq A] [Fintype J]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {s : SweepData K q A J}
variable (n : Noise K) (t : s.Tags L)
namespace Tags
def initial  :=
  s.noisy .. ⊔ (t.markers ⊔ s.basal L).prod (s.noiseTap n L s.base)

/-- Read tags on `C`-rows of noise, for some array of depths. -/
def encoded (d : A → J → ℝ) : s.OnNoise n L :=
  Finset.univ.sup fun i => Finset.univ.sup fun a => (s.labels a).sup fun j =>
    (t.probe j <| d a j).read fun _ z =>
      modO t.N <| ((s.reb j).C *ᵥ n.vec i z) a

/-- On individual noise letters, base taps and full tags. -/
def winnings (H : ℝ) : s.OnNoise n L :=
  Read.pi fun p  => s.atomTap .. ⊔ t.single n H p.2

variable {n t} {g : Rate} {c e H : ℝ}
variable {y : W.Val (fun _ => s.Assign n)} {z : W.Val (fun _ => Fin q × A → n.α)}
open ProbeCalculus.World
theorem sees_encoded d (hz : W.Assigns (fun _ => s.noise n) z) :
    W.Sees (t.encoded n d) z ↔ ∀ i a, ∀ j ∈ s.labels a,
      W.HasResidue (t.probe j <| d a j) fun k w => ((s.reb j).C *ᵥ n.vec i (z k w)) a := by
  have ht (f : (Fin q × A → n.α) → ModO K t.N) :
      ∀ᶠ _k : ι in u, (s.noise n).Typed s.P.angle.mid f := .of_forall fun _ => s.noise_typed ..
  simp only [encoded, sees_finset_sup, hz, true_and, Finset.mem_univ,
    forall_true_left, sees_read <| ht _, HasResidue]

omit [NumberField K] [DecidableEq A] in
theorem hasTapMod_mulVec {cut } {d }
    M (v : W.Val fun _ => A → 𝓞 K) (a : A)
    (hv : ∀ b, M a b ≠ 0 → W.HasTapMod cut d 0 fun k w => v k w b) :
    W.HasTapMod cut d 0 fun k w => (M *ᵥ v k w) a := by
  apply hasTapMod_pointwise_sum 
  intro b _
  by_cases h : M a b = 0
  simp  [h, zero_mul]
  exact hasTapMod_zero
  exact (hv b h).mul_left _

/-- From noisy row taps, we can tap the `C`-rows of noisy outputs
through the tag levels. -/
theorem tap_C (hs : s.Valid g) (hb : s.NoiseBound n L c e)
    (hy : W.Sees (s.noisy ..) y) i a j (ha : j ∈ s.labels a) :
    W.HasTapMod s.P.angle.cut (s.level a j) 0
      fun k w => ((s.reb j).C *ᵥ s.mix n i (y k w)) a := by
  rw [← (hs.rebate j).factor]
  simp  [← mulVec_mulVec]
  apply hasTapMod_mulVec ..
  intro b h
  exact (hb.taps hy ..).mono <| hs.level_le_depth a b j ha h

/-- Markers supply tags through the levels on the `C`-rows of pure outputs,
by linear combination within the active set. -/
theorem tag_C (hs : s.Valid g) (ht : t.Valid n H)
    {x } (hx : W.Sees t.markers x)
    i a j (ha : j ∈ s.labels a) {d } (hd : d ∈ Set.Icc s.base H) :
    W.HasResidue ((t.probe j d).focus s.P.angle.all 0)
      fun k w => ((s.reb j).C *ᵥ s.output i (x k w)) a := by
  apply hasResidue_mulVec ((ht.stable j hd).focus s.P.angle.mid_le) ..
  intro b h
  exact ht.supply hx (s.mem_labels.mpr <| (hs.rebate j).active_C a (s.mem_labels.mp ha) b h) hd i

theorem level_mem (hs : s.Valid g) (hH : g.r 12000 ≤ H)
    a j (ha : j ∈ s.labels a) : s.level a j ∈ Set.Icc s.base H :=
  ⟨s.base_le_level .., (hs.level_le a j ha).trans hH⟩

/-- Initial reading supplies tags on noise through the levels,
by subtraction of the pure versions. -/
theorem overlap (hs : s.Valid g) (ht : t.Valid n H)
    (hb : s.NoiseBound n L c e) (hH : g.r 12000 ≤ H) :
    (t.encoded n s.level).right _ ≤ t.initial n := by
  intro W y hy
  refine sees_right.mpr ⟨hy.assigns, ?_⟩
  rw [initial, sees_sup, sees_prod, sees_sup] at hy
  have hz := hy.2.2.assigns
  apply (sees_encoded s.level hz).mpr
  intro i a j ha
  have hd := level_mem hs hH a j ha
  have hp := (tap_C hs hb hy.1 i a j ha).hasResidue_exact <| ht.ceil j hd
  simp  [mix, mulVec_add, Pi.add_apply] at hp
  apply (hasResidue_focus s.P.angle.mid_le <| hz.typed <| .of_forall fun _ => s.noise_typed n fun z
    => ((s.reb j).C *ᵥ n.vec i z) a).mp
  exact add_sub_cancel_left _
    (fun k w => ((s.reb j).C *ᵥ n.vec i _) a) ▸ hp.sub <| tag_C hs ht hy.2.1.1 i a j ha hd

/-- Full-level encoding lets us decode all the individual tags. -/
theorem decode (hs : s.Valid g) (ht : t.Valid n H) (hH : g.r 12000 ≤ H) :
    t.winnings n H ≤ s.noiseTap n L s.base ⊔ t.encoded n fun _ _ => H := by
  intro W z hz
  have ha := hz.assigns
  rw [sees_sup, noiseTap, sees_tap, sees_encoded _ ha] at hz
  rw [winnings, sees_pi]
  rintro ⟨i, a⟩
  have hia := assigns_pi.mp ha (i, a)
  refine sees_sup.mpr ⟨sees_tap.mpr ⟨hia, hz.1.2.map fun _ z => z _⟩,
    sees_finset_sup.mpr ⟨hia, fun j hj => ?_⟩⟩
  refine (sees_read <| by simp).mpr ⟨hia, ?_⟩
  have h := hasResidue_mulVec (ht.stable j ⟨hs.base.2.trans hH, le_rfl⟩) _
    _ a fun b hb =>
      hz.2 i b j <| s.mem_labels.mpr <| (hs.rebate j).active_D a (s.mem_labels.mp hj) b hb
  simp  [mulVec_mulVec, (hs.rebate j).inv, one_mulVec] at h
  assumption

/-- Given the noise through all relevant depths, we needn't distinguish
pure and noisy taps. -/
theorem recover (hs : s.Valid g) (hb : s.NoiseBound n L c e) (hH : g.r 12000 ≤ H) :
    (t.markers ⊔ s.raw L).left _ ≤
      t.initial n ⊔ (s.noiseTap n L H).right _ := by
  refine Read.le_iff.mpr fun W y hy => sees_left.mpr ⟨hy.assigns, ?_⟩
  rw [initial, sees_sup, sees_sup, sees_prod, sees_sup, sees_right] at hy
  have hx := hy.1.2.1.1.assigns
  refine sees_sup.mpr ⟨hy.1.2.1.1, sees_finset_sup.mpr ⟨hx, fun a _ =>
    sees_finset_sup.mpr ⟨hx, fun i _ => sees_tapMod_of (s.P.typed _) hx ?_⟩⟩⟩
  have hp := (hb.taps hy.1.1 i a).mono <| le_max_right ..
  simp  [mix, mulVec_add, Pi.add_apply] at hp
  let f z := (s.B *ᵥ n.vec i z) a
  obtain ⟨hz, hz'⟩ := sees_tap.mp hy.2.2
  exact add_sub_cancel_right _ (fun k w => f _) ▸ hp.sub <| hasTapMod_of_at
    (hz.typed <| .of_forall fun _ => (s.noise_typed ..).mono s.P.angle.mid_le)
    (hz.zero.map _) (hz'.map _) fun _ _ => by simpa using (hs.depth a).trans hH

def padded n (t : s.Tags L) (H : ℝ)  :=
  t.initial n ⊔ (t.encoded n fun _ _ => H).right _
theorem lower (hs : s.Valid g) (ht : t.Valid n H)
    (hb : s.NoiseBound n L c e) (hH : g.r 12000 ≤ H) :
    (t.markers ⊔ s.raw L).cost + (t.winnings n H).cost ≤ (t.padded n H).cost := by
  refine Read.cost_decouple ?_ _
    <| (recover hs hb hH).trans <| sup_le_sup le_sup_left le_rfl
  refine Read.le_iff.mpr fun W y hy => sees_right.mpr ⟨hy.assigns, ?_⟩
  rw [padded, initial, sees_sup, sees_sup, sees_prod, sees_right] at hy
  exact (sees_sup.mpr ⟨hy.1.2.2, hy.2.2⟩).mono <| decode hs ht hH

theorem winnings_cost (ht : t.Valid n H) :
    (t.winnings n H).cost =
      (s.noiseTap n L s.base).cost + Asymptotic.const u (s.reward H) := by
  rw [winnings, Read.pi_cost, noiseTap, Read.cost_tap_id_pi]
  simp only [ht.joint]
  rw [Finset.sum_add_distrib, atomTap, add_right_inj, ← map_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
     Finset.mul_sum,  mul_assoc, reward]

theorem padding_ub (hs : s.Valid g) (ht : t.Valid n H) (hH : g.r 12000 ≤ H) :
    (t.encoded n fun _ _ => H).UB (t.encoded n s.level) <| Asymptotic.const u <| s.padding H := by
  rw [(by
    simp [Finset.mul_sum, padding, mul_assoc] : s.padding H =
      ∑ _i : Fin q, ∑ a, ∑ j ∈ s.labels a,
        s.P.angle.ω * (2 * (s.band j).len * (H - s.level a j))), map_sum]
  apply Read.ub_finset_sup
  intro i _
  rw [map_sum]
  apply Read.ub_finset_sup
  intro a _
  rw [map_sum]
  apply Read.ub_finset_sup
  intro j ha
  exact (Probe.read_ub (.of_forall fun _ => s.noise_typed ..) ..).weaken
    <| ht.defect j <| level_mem hs hH a j ha

theorem padded_upper (hs : s.Valid g) (ht : t.Valid n H)
    (hb : s.NoiseBound n L c e) (hH : g.r 12000 ≤ H) :
    (t.padded n H).cost ≤ (t.initial n).cost + Asymptotic.const u (s.padding H) := by
  apply (((padding_ub hs ht hH).comap <| .of_forall fun _ => Env.local_snd).sup_left
    _).cost.trans
  exact add_le_add (Read.cost_mono <| sup_le le_rfl <| overlap hs ht hb hH) le_rfl

theorem initial_upper (hs : s.Valid g) (ht : t.Valid n H) (hb : s.NoiseBound n L c e) :
    (t.initial n).cost ≤
      Asymptotic.const u (s.leafCost + s.markerCost) + (s.noiseTap n L s.base).cost
      + Asymptotic.const u (s.entropy c e) := by
  refine (hb.bound _).trans <| add_le_add ?_ le_rfl
  rw [sup_eq_right.mpr <| by
    rw [jointBasal, ← Read.prod_tap_id]
    exact sup_le_sup (Read.comap_mono (.of_forall fun _ => Env.local_fst) le_sup_right) le_rfl,
      Read.prod_cost]
  refine add_le_add ((ht.markers _).trans ?_) le_rfl
  rw [sup_idem, map_add, basal, Packet.cost_tap_id _ _ hs.base_nonneg, leafCost]

/-- Dither inequality: the price of markers plus **pure** taps is bounded
using the noisy estimate, less rebates (winnings net of padding). -/
theorem dither (hs : s.Valid g) (ht : t.Valid n H)
    (hb : s.NoiseBound n L c e) (hH : g.r 12000 ≤ H) :
    (t.markers ⊔ s.raw L).cost + Asymptotic.const u (s.reward H) ≤
      Asymptotic.const u (s.leafCost + s.markerCost + s.entropy c e + s.padding H) := by
  have h := (lower hs ht hb hH).trans <|
    (padded_upper hs ht hb hH).trans <| add_le_add (initial_upper hs ht hb) le_rfl
  rw [winnings_cost ht] at h
  grind
end Tags
end SweepData
end OAI.NumberTheory.Beal.Calibration
