-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowPrice.Recession
import OAI.NumberTheory.Beal.Calibration.SweepTag
import OAI.NumberTheory.Beal.Calibration.SweepNoise
import OAI.NumberTheory.Beal.Calibration.SweepDither
import OAI.NumberTheory.Beal.Calibration.SweepBookkeeping
import OAI.NumberTheory.Beal.Packet.Laws
section
namespace OAI.NumberTheory.Beal.Calibration
open Filter SweepData WindowPrice ProbeCalculus
open scoped Topology
/-- Price the noisy test in a warm lab at an auxiliary prime. This bound
is uniform in the temperature, so the single-place fee vanishes at zero. -/
theorem sweepUpper K [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [JetAPI K] («S» : WindowPrice.System K) : tail g atTop SweepUpper K g S.C.cost := by
  filter_upwards [prime_unramified K, Rate.big_r <| Module.finrank ℚ K,
    Rate.tendsto_atTop (by decide : T 0 ℤ < 11) |>.eventually <| SectorTap.sweep_entropy K]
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
    simp only [Packet.taps, Packet.tap, Test.read_sum, Test.read_tap]
    rfl : (s.P.taps ..).read L = s.raw L.series)]
  rw [s.P.angle.omega_eq]
  have : Real.exp localVal ≤ g.r _ := g.exp_le_r <| by rates
  rates [hs.angle, hs.top, hs.count, hs.base, Real.exp_pos <| localVal]
