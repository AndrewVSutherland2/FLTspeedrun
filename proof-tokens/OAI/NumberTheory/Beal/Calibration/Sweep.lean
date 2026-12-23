-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowPrice.Recession
import OAI.NumberTheory.Beal.Calibration.SweepTag
import OAI.NumberTheory.Beal.Calibration.SweepNoise
import OAI.NumberTheory.Beal.Calibration.SweepDither
import OAI.NumberTheory.Beal.Calibration.SweepBookkeeping
import OAI.NumberTheory.Beal.Packet.Laws

namespace OAI.NumberTheory.Beal.Calibration
open Filter SweepData WindowPrice ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.SectorTap Cone
    NumberField Real BigOperators in
open NumberField Real OAI.NumberTheory.Beal.Calibration.SweepData Sweep
    OAI.NumberTheory.Transcendence.Arith in
/-- Price the noisy test in a warm lab at an auxiliary prime. This bound
is uniform in the temperature, so the single-place fee vanishes at zero. -/
theorem sweepUpper «K» [Field «K»] [NumberField «K»] [IsGalois ℚ «K»]
    [Profiles] [JetAPI «K»] («S» : WindowPrice.System «K») : tail g atTop SweepUpper «K» g S.C.cost
        := by
  filter_upwards [(by
    obtain ⟨N,hN⟩:= (eventually_cofinite.mp
        (w Place.eventually_iff_fin.mp Place.eventually_one w Int.cast_ne_zero.mpr discr_ne_zero
            «K»:
        ∀ᶠ v: FinPlace «K» in cofinite,v.abv _ =
          1) |>.image ν v v.resPrime.val).bddAbove
    filter_upwards [(by
      let «C» := ModO.repConstant <| RingOfIntegers.basis «K»
      have ht : Tendsto (fun g : Rate => exp <| 2 * g.r 70000) .. :=
        tendsto_exp_atTop.comp <| (Rate.tendsto_atTop <| by norm_num).const_mul_atTop <| by norm_num
      filter_upwards [ht.eventually <| eventually_ge_atTop _,
        w ht.eventually eventually_ge_atTop M 4 «C»] with g hg hc
      obtain ⟨v, hv, hv'⟩ := place_exists «K»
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
        _ ≤ exp _ := exp_le_exp.mpr <|
            by rates : tail g atTop ∃ v : FinPlace «K», N < v.resPrime.val
            ∧ PrimeOK g v)] with g hg
    obtain ⟨v, hv, hp⟩ := hg
    use v
    constructor
    exact of_not_not (hv.not_ge <| hN ⟨v, ·, rfl⟩)
    assumption : tail g atTop ∃ v : FinPlace «K», v.abv F discr «K» = 1 ∧ PrimeOK g v),
        Rate.big_r <|
        Module.finrank ℚ «K»,
    Rate.tendsto_atTop (by decide : T 0 ℤ < 11) |>.eventually <| (by
      filter_upwards [sweep_basis «K», eventually_ge_atTop 50,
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
      let «Z» := Box («K» →+* ℂ) (rad · + d + d)
      let y (x : Y × «Z») := Box.val b x.2
      have hy : G.prod _ |>.Typed c.J y :=
        Env.local_atom.mp Env.local_snd |>.post <| Box.val b
      -- Symmetry and size of shadows.
      have hflip a : ∃ g : Y × «Z» ≃ Y × «Z», (Q x y F g x a = -y x a) ∧
          R x b b ≠ a → y F g x b = y x b
      obtain ⟨g,hg,hg'⟩ := Box.exists_flip  b a
      use Equiv.refl Y |>.prodCongr g, ν x hg x.2, ν x hg' x.2
      have hyn x (σ : «K» →+* ℂ) a : ‖σ <| y x a‖ ≤ exp B F «w» a M 5 d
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
      positivity : tail d atTop SweepEntropy «K» d)]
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
