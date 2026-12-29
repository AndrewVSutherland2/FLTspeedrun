module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Calibration.SweepDefinitions
public import OAI.NumberTheory.Beal.WindowPrice.Recession
public import OAI.NumberTheory.Beal.JetBounds.JetLaws
import OAI.NumberTheory.Beal.Calibration.SweepTag
import OAI.NumberTheory.Beal.Calibration.SweepNoise
import OAI.NumberTheory.Beal.Calibration.SweepDither
import OAI.NumberTheory.Beal.Calibration.SweepBookkeeping
import OAI.NumberTheory.Beal.Packet.Laws
import OAI.NumberTheory.Beal.Rate.Tactic
public section
namespace OAI.NumberTheory.Beal.Calibration
open Filter SweepData WindowPrice ProbeCalculus
open scoped Topology
/-- Price the noisy test in a warm lab at an auxiliary prime. This bound
is uniform in the temperature, so the single-place fee vanishes at zero. -/
theorem sweepUpper (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [JetAPI K] (S : WindowPrice.System K) : ∀ᶠ g in atTop, SweepUpper K g S.C.cost := by
  filter_upwards [prime_unramified K, Rate.big_r (Module.finrank ℚ K),
    (Rate.tendsto_atTop (by decide : (0 : ℤ) < 11)).eventually (SectorTap.sweep_entropy K)]
    with g hp hK hent
  obtain ⟨v, hu, hp⟩ := hp
  intro q A J _ _ _ _ s hs
  have hd : 0 < q * s.P.angle.ω * Fintype.card A := by
    have := hs.q_pos
    have := s.P.angle.omega_pos
    positivity
  have hlim : Tendsto (fun κ : ℝ => κ * (s.test.fee / v.place.weight)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (a := 0) (s := Set.Ioi (0 : ℝ))
      ((tendsto_id (α := ℝ)).mul_const (s.test.fee / v.place.weight)))
  refine (div_le_iff₀ hd).mpr (sub_nonpos.mp (ge_of_tendsto hlim ?_))
  filter_upwards [self_mem_nhdsWithin] with κ hk
  have pure : s.test.Pure :=
    (Test.all_add ..).mpr ⟨s.P.markers_pure _ _, (s.P.taps_taps _ _ _).pure⟩
  refine (sub_le_sub_left ((div_le_iff₀ hd).mp ?_) _).trans (S.pf_single v hk pure)
  refine (S.W_transfer v hk).le (.div_const (.cost s.test) _) (.const _) fun L => ?_
  obtain ⟨r⟩ := JetAPI.sweep L hk hu s.P.angle.cut (span g) (span_simple hp) (g.r 12000) (g.r_pos _)
  have hb := noiseBound L.series hs hp (g.r 11) (g.r 510001) (g.rates rfl) (g.rates rfl)
    (g.rates rfl) hent
  refine (dither_testPrice hs hs.base_le_top ?_ (H := g.r 12000)
    (e := g.r 11 * g.r 12000 * g.r 510001 * Real.exp (-g.r 11 / 4))
    (sq_nonneg (g.r 11)) ?_).trans
    (add_le_add le_rfl ?_)
  · exact fun D => (s.P.angle.leaf_len_le D).trans (by linarith [s.P.angle.pos])
  · have hw := Tags.dither hs (tags_valid (s := s) (L := L) (g := g) r hs) hb le_rfl
    have raw_eq : (s.P.taps s.B s.h).read L = s.raw L.series := by
      simp only [Packet.taps, Packet.tap, Test.read_sum, Test.read_tap]
      rfl
    rwa [← Asymptotic.const_le (u := L.U), map_add, L.const_testPrice, test, Test.read_add, raw_eq]
  · rw [s.P.angle.omega_eq]
    have h₀ : Real.exp (-g.r 11 / 4) ≤ g.r (-10000000000) := g.exp_le_r (g.rates rfl)
    haveI := g.upper hK
    haveI := g.upper hs.count
    haveI := g.value hs.angle
    haveI := g.value hs.top
    haveI := g.lower hs.base.1
    haveI := g.upper h₀
    exact g.rates rfl
end OAI.NumberTheory.Beal.Calibration
