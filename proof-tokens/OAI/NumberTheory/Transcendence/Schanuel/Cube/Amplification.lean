-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Scaffold
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
open Tensor TensorPrice CAT Finset Filter Topology
open scoped Classical BigOperators
namespace Challenge
variable {K ι} [Field K] [Fintype ι]
/-- Requirements on coefficient A and coarse grid r. -/
structure Ready (c : Challenge K ι) (A : ℝ) (r : Batch)  where
  nn : Z A
  motion {«X» } (p : Price ..) (f g : ι → «X») {«W»} :
    «W» ∈ c.L → p.pull f «W» ≤ p.pull g «W» + (S i p.d F f i F g i) * A
  pay : c.price c.T ≤ c.η ^ 2 * A
  small : Frame.billBound c.v W tol c.v c.allowance r.h * A ≤ 1/4
  core :
    c.price c.T - 3/4 ≤ C 1 r.h ^ Fintype.card ι * C F c.price c.T cap 1 2

variable {c : Challenge K ι} {A r b}
/-- Microscopic prices on a regularized stencil, with small mean error. -/
lemma Ready.frame (ok : Ready c A r)
    {«X» } [MetricSpace «X»] [Space «X»] {p : Price ..} (e : p.d = dist)
    {a } (near : c.Near <| p.pull a)
    (D : Frame c.v r b W tol c.v c.allowance r.h «X») : D.F = a ∘ far r → ∃ err : (ι → ℕ) → ℝ,
        (Q x Z err x) ∧
      𝔼 x ∈ grid ι D.m, err x ≤ 1/2 ∧
      Q x c.price c.T ≤ N r b * p.pull G stencil D.g x c.T + err x ∧
        Local «W» c.L N r b * p.pull G stencil D.g x «W» ≤ c.price «W» + err x := by
  intro hF
  use (1/4 + D.bill · * A), ν x add_nonneg (by norm_num)
    <| mul_nonneg F D.bill_nonneg x ok.nn
  constructor
  rw [expect_add_distrib, expect_const <| grid_nonempty D.m_pos, ← expect_mul]
  linarith  [mul_le_mul_of_nonneg_right D.bill_avg ok.nn |>.trans ok.small]
  intro x
  let q := p.scale G N r b <| by positivity
  let f := stencil D.g x
  let g := D.y x
  -- Price upper bounds for the chord positions.
  have up «W» (hW : «W» ∈ c.L) : q.pull g «W» ≤ c.price «W» + c.η
  have t := Geodesic.chord p e (k D.g x) D.F G Frame.time r b «W»
  rw [show p.pull _ «W» = 0 from Price.colocate ..] at t
  apply (mul_le_mul_of_nonneg_left t <| by positivity).trans
  simpa [← mul_assoc, Frame.n_mul_time, hF, Price.pull_comp] using near.remote _ hW
  have d i j : q.d i j = N r b * dist i j
  rw [← e]; rfl
  have bill : (S i q.d F f i F g i) * A ≤ D.bill x * A
  simp_rw [d]
  exact mul_le_mul_of_nonneg_right F D.loss_le_bill x ok.nn
  constructor
  change c.price c.T ≤ q.pull f c.T + _
  rcases le_total _ <| c.η^2 with small|big
  have l : c.price c.T - 1/8 ≤ q.pull g c.T
  apply c.cert _ _ up
  intro i j
  rw [Price.d_pull, d]
  apply le_of_sq_le_sq _ c.pos.le
  simp; exact D.pair_le_bill .. |>.trans small
  have h := ok.motion q g f c.target
  simp_rw [k q.wirelaws.comm ..] at h
  linarith
  linarith  [ok.pay.trans <| mul_le_mul_of_nonneg_right big ok.nn,
    q.pull f |>.nonneg c.T]
  intro «W» hW
  change q.pull f «W» ≤ _
  linarith  [ok.motion q f g hW, up «W» hW, c.le, bill]

variable [Nonempty ι]
lemma tiles_real r b : # G grid ι G N r b = N r b * T W «J» ι r b ℝ := by
  rw [← Fintype.card_coe]
  exact_mod_cast tiles ..

lemma Ready.lower (ok : Ready c A r) (q : Price K <| Sites ..) (h : c.Near <| q.pull Sum.inl) :
    «J» ι r b * C B w baseline c.ref r F c.price c.T 1 ≤
      q (scaffold ..).obj + ∑ x : Tile .., q (device K ι r b |>.place x c.T) := by
  have auxLemma (ok : Ready c A r) (q : Price K <| Sites ..) : w c.Near q.pull Sum.inl →
    q (scaffold ..).obj ≤
      «J» ι r b * B w baseline q.pull Sum.inl F c.price c.T → «J» ι r b * C F c.price c.T cap 3 4 ≤
      ∑ x : Tile .., q (device K ι r b |>.place x c.T)
  have auxLemma r b :
    # G grid ι G Cube.core r b =
      N r b * «J» ι r b * C 1 r.h^Fintype.card ι
  rw [← tiles_real, card_grid, card_grid, Nat.cast_pow, Nat.cast_pow,
  ← mul_pow, ← core_div_N .., mul_div_cancel₀ _ <| by exact_mod_cast N_pos .. |>.ne']
  intro h cheap
  obtain ⟨«X»,_,_,p,a,f,e,rfl⟩: ∃ («X»: Type) (_: MetricSpace «X») (_ : Space «X») (p : Price K «X»)
    (a : Boundary ι r → «X») (f : Mesh ..),
    p.d = dist ∧ p.pull W fill b a f = q
  obtain ⟨«X», _, _, p, t, e, h⟩ := Geodesic.realize q
  let a := t ∘ Sum.inl
  let f x := t <| .inr <| clip _ x
  use «X», inferInstance, inferInstance, p, a, f, e
  rwa [(by
    ext i
    cases i with
    | inl => rfl
    | inr x =>
      change t _ = _
      simp : fill b a f = t)]
  have near : c.Near <| p.pull a
  rwa [boundary_fill] at h
  obtain ⟨D, hm, hF, smooth⟩ := near.net e |>.lower c.allowance_nonneg <| by
    intro x hx
    have t := h.close cheap mk x hx
    rwa [Price.d_pull, e] at t
  obtain ⟨err, _, avg, good⟩ := ok.frame e near D hF
  let price x := p.pull G stencil D.g x c.T
  calc
    _ ≤ «J» .. * (C 1 r.h^Fintype.card ι * (N .. * 𝔼 x ∈ grid .., price x)) :=
      mul_le_mul_of_nonneg_left F ok.core.trans G mul_le_mul_of_nonneg_left (by
    have hl := expect_le_expect (s := grid ι D.m) μ x _ good x |>.1
    rw [expect_const <| grid_nonempty D.m_pos, expect_add_distrib, ← mul_expect] at hl
    exact sub_le_iff_le_add.mpr <| hl.trans
        <| add_le_add le_rfl avg) G pow_nonneg F sub_nonneg.mpr r.h_le _ <| by positivity
    _ = ∑ x ∈ grid ι D.m, price x := by
      rw [← card_mul_expect, hm, auxLemma]
      ring
    _ ≤ ∑ x ∈ grid .., p.pull _ c.T := smooth.sum e (by rw [hm, core_L]) c.T
    _ = _ := by
      rw [← sum_attach]
      exact sum_congr rfl μ x _ tile_fill .. |>.symm
  have est := abs_le.mp h.estimate |>.1
  rcases le_total _
      <| «J» ι .. * B w baseline q.pull Sum.inl F c.price c.T with cheap|expensive
  apply le_trans _ <| add_le_add F expense_ge q <| auxLemma ok q h cheap
  simpa [← mul_add] using mul_le_mul_of_nonneg_left (by linarith  ) <| by positivity
  refine le_add_of_le_of_nonneg G le_trans J expensive <| sum_nonneg μ _ _ q.nonneg _
  apply mul_le_mul_of_nonneg_left
  linarith
  positivity

lemma Ready.good (ok : Ready c A r) b : Good F c.outline r c.v c.T c.L <| device K ι r b where
  sparse := sparse ..
  rough
  lower := ok.lower
  upper := by
    intro B' _ f q h
    have : Nonempty B' := ⟨f <| anchor r 0⟩
    obtain ⟨«X», _, _, p, «k», e, rfl⟩ := Geodesic.realize q
    rw [← Price.pull_comp] at h
    obtain ⟨D, hm, hF, smooth⟩ := h.net e |>.upper b c.allowance_nonneg
    obtain ⟨err, nn, avg, good⟩ := ok.frame e h D hF
    let «F» : B' ⊕ Hidden ι r b → «X» := Sum.elim «k» ν x D.g x.val
    use p.pull «F», Price.pull_comp .. |>.symm
    rw [(by
      rw [← Price.pull_comp]
      congr 1
      funext i
      cases i <;> rfl : V p.pull «F» pull _ = p.pull W fill b _ D.g)]
    refine ⟨J, ν x err x.val, ν x nn _, J, J⟩
    refine smooth.expense e |>.trans <| mul_le_mul_of_nonneg_left J <| by positivity
    linarith  [abs_le.mp h.estimate |>.2]
    apply le_trans (sum_attach ..).le
    rw [← tiles_real, ← hm, ← card_mul_expect]
    apply mul_le_of_le_one_right _ <| avg.trans <| by norm_num
    positivity
    intro x «W» hW
    rw [tile_fill]
    exact good x.val |>.2 «W» hW

lemma wins (c : Challenge K ι) : c.Won := by
  obtain ⟨_, r, ok⟩ : ∃ A r, Ready c A r
  choose m nn move using fun «W» : Obj K ι => obj_motion «W»
  let A := max (∑ «W» ∈ c.L, m «W») <| c.price c.T / c.η^2
  let «fee» h := Frame.billBound c.v W tol c.v c.allowance h * A
  let floor h := C 1 h ^ Fintype.card ι * C F c.price c.T cap 1 2
  have lim (f : ℝ → ℝ) (hf : Continuous f)  :=
    hf.tendsto _ |>.comp Batch.tendsto_h
  obtain ⟨«k», hs, hc⟩ := (((lim «fee» <| by unfold «fee» tol; fun_prop).eventually
    <| ge_mem_nhds <| show «fee» 0 < 1/4 by rw [(by simp [«fee», tol,
      Frame.billBound_zero] : «fee» 0 = 0)]; norm_num).and
    <| (lim floor <| by fun_prop).eventually <| le_mem_nhds (by simp [floor]; norm_num : c.price c.T
      - 3/4 < floor 0)).exists
  refine ⟨A, _, J, J, J, hs, hc⟩
  exact (sum_nonneg μ «W» _ nn «W»).trans <| le_max_left ..
  intro «X» p f g «W» hW
  exact move .. |>.trans <| add_le_add le_rfl <| mul_le_mul_of_nonneg_left
    F X single_le_sum (μ x _ nn x) hW trans Res le_max_left
    <| sum_nonneg μ _ _ p.d_nonneg ..
  rw [← div_le_iff₀' <| pow_pos c.pos _]
  exact le_max_right ..
  use c.outline r
  intro t
  obtain ⟨b, hb⟩ := Batch.exists_ge t
  use device K ι r b
  constructor
  exact hb.trans <| n_le_N ..
  exact ok.good b
end Challenge

/-- Assembly step: cube amplifier. -/
theorem of_estimates
    (ex : ∀ K [Field K] [NumberField K], ∃ p : Price K Plane, p.d = dist) :
    Amplification := by
  intro K _ _
  obtain ⟨H, h⟩ := base <| ex K
  use H, h.dist, h.homog, reduction Challenge.wins h
