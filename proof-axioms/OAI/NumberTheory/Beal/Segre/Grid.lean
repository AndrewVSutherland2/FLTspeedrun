module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Segre.Mesh
import OAI.Arithmetic

noncomputable section
namespace OAI.NumberTheory.Beal.Segre
open Real Set Filter
open scoped Topology

namespace Mesh

private structure Small (g : Angle) (D : Band) (d : ℝ) : Prop where
  pos : 0 < d
  dlo : 8*d < D.lo
  width : D.lo/2 + 4*d < D.hi/2 - 4*d
  low : 12*d < D.lo * (g.left.lo + g.right.lo - 2*g.wide.lo)
  high : 12*d < D.lo * (2*g.wide.hi - (g.left.hi + g.right.hi))

variable {g : Angle} {D : Band} {d t : ℝ}

private lemma Small.lt_half (hd : Small g D d) : d < D.lo/2 := by
  rw [lt_div_iff₀ two_pos, mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) hd.pos.le) hd.dlo

private lemma margin_lo (g : Angle) : 0 < g.left.lo + g.right.lo - 2*g.wide.lo := by
  rw [sub_pos, mul_comm]
  exact (lt_div_iff₀ two_pos).mp g.mean_lo

private lemma margin_hi (g : Angle) : 0 < 2*g.wide.hi - (g.left.hi + g.right.hi) := by
  rw [sub_pos, mul_comm]
  exact (div_lt_iff₀ two_pos).mp g.mean_hi

private lemma eventually_small (g : Angle) (D : Band) : ∀ᶠ d in 𝓝[>] 0, Small g D d := by
  have H (m a : ℝ) (ha : 0 < a) : ∀ᶠ d in 𝓝[>] 0, m*d < a :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul m)).eventually
      (gt_mem_nhds (by simpa using ha))
  filter_upwards [self_mem_nhdsWithin,
    H 8 _ D.pos, H 16 _ (sub_pos.mpr D.lt),
    H 12 _ (mul_pos D.pos (margin_lo g)),
    H 12 _ (mul_pos D.pos (margin_hi g))] with d h1 h2 h3 h4 h5
  refine ⟨h1,h2,?_,h4,h5⟩
  -- Room for two margins of width 4d in the halved band costs 16d in D.
  rw [lt_sub_iff_add_lt, add_assoc, ← two_mul, ← mul_assoc, add_comm, ← lt_sub_iff_add_lt,
    ← sub_div, lt_div_iff₀ two_pos, mul_right_comm]
  norm_num
  exact h3

private lemma angle_ok (hd : Small g D d) {x y z r₁ r₂ r : ℝ}
    (hx : x ∈ g.left) (hy : y ∈ g.right) (hr : D.lo ≤ r) (he : r₁+r₂=r) (hz : r₁*x+r₂*y=r*z)
    (h : |r₁-r₂| ≤ 6*d) : z ∈ Ioo g.wide.lo g.wide.hi := by
  have hr' := D.pos.trans_le hr
  have hxy : |x-y| ≤ 2 := by
    obtain ⟨hx₁,hx₂⟩ := g.left_le hx
    obtain ⟨hy₁,hy₂⟩ := g.right_le hy
    rw [abs_sub_le_iff, ← one_add_one_eq_two, ← sub_neg_eq_add]
    exact ⟨sub_le_sub (hx₂.trans g.all_hi) (g.all_lo.trans hy₁),
      sub_le_sub (hy₂.trans g.all_hi) (g.all_lo.trans hx₁)⟩
  have herr : |r * (2*z-(x+y))| ≤ 12*d := by
    have hId : r * (2*z-(x+y)) = (r₁-r₂)*(x-y) := by
      rw [mul_sub, mul_left_comm, ← hz, ← he]
      grobner
    rw [hId, abs_mul, show 12*d = 6*d*2 by rw [mul_right_comm]; norm_num]
    exact mul_le_mul h hxy (abs_nonneg _) (le_trans (abs_nonneg _) h)
  rw [abs_mul, abs_of_pos hr'] at herr
  have hm := (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans herr
  have lo := (abs_lt.mp ((mul_lt_mul_iff_right₀ D.pos).mp (hm.trans_lt hd.low))).1
  have hi := (abs_lt.mp ((mul_lt_mul_iff_right₀ D.pos).mp (hm.trans_lt hd.high))).2
  rw [neg_sub] at lo
  refine ⟨(mul_lt_mul_iff_right₀ two_pos).mp ?_, (mul_lt_mul_iff_right₀ two_pos).mp ?_⟩
  · rw [← sub_lt_sub_iff_right (x+y)]
    exact (sub_le_sub_left (add_le_add hx.1 hy.1) _).trans_lt lo
  · rw [← sub_lt_sub_iff_right (x+y)]
    exact hi.trans_le (sub_le_sub_left (add_le_add hx.2 hy.2) _)

private structure Grid (g : Angle) (D : Band) (d t : ℝ) where
  small : Small g D d
  ht : 0 ≤ t
  C : ℝ
  pos : 0 < C
  large : t * D.hi ≤ C * d^2
  net : Finset ℝ
  subset : (net : Set ℝ) ⊆ Icc (D.lo/2) (D.hi/2)
  dense : ∀ r ∈ Icc (D.lo/2) (D.hi/2), ∃ j : net, |r-j.val| ≤ d

private lemma exists_grid (hd : Small g D d) (ht : 0 ≤ t) : Nonempty (Grid g D d t) := by
  refine (exists_gt (max 0 (t*D.hi / d^2))).elim fun C large => ?_
  have hp := (max_lt_iff.mp large).1
  have hC := (max_lt_iff.mp large).2
  refine ((isCompact_Icc (a := D.lo/2) (b := D.hi/2)).finite_cover_balls hd.pos).elim
    fun N cover => ?_
  have hN := cover.1
  have hf := cover.2.1
  have h := cover.2.2
  refine ⟨hd,ht,C,hp,(div_le_iff₀ (sq_pos_of_pos hd.pos)).mp hC.le,hf.toFinset,
    by simpa using hN, ?_⟩
  intro r hr
  obtain ⟨w,hw,hwr⟩ := mem_iUnion₂.mp (h hr)
  rw [Metric.mem_ball, Real.dist_eq] at hwr
  exact ⟨⟨w,hf.mem_toFinset.mpr hw⟩,hwr.le⟩

namespace Grid
variable (G : Grid g D d t)

private abbrev paid (j : G.net) : Prop := D.lo/2 ≤ j.val - 3*d ∧ j.val + 3*d ≤ D.hi/2

private lemma positive (j : G.net) : 0 < j.val := (half_pos D.pos).trans_le (G.subset j.prop).1

private def bonus (j : G.net) : ℝ :=
  if G.paid j then t * (j.val - 3*d) else 0

private lemma bonus_le (j : G.net) : G.bonus j ≤ t * D.hi := by
  unfold bonus
  split
  next h =>
    have hd : 0 ≤ 3*d := mul_nonneg (by norm_num) G.small.pos.le
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ hd).trans
      ((le_add_of_nonneg_right hd).trans (h.2.trans (half_le_self D.hi_pos.le)))) G.ht
  exact mul_nonneg G.ht D.hi_pos.le

private abbrev mesh : Mesh where
  J := G.net
  ne := by
    obtain ⟨j,_⟩ := G.dense _ (left_mem_Icc.mpr (div_le_div_of_nonneg_right D.lt.le two_pos.le))
    exact ⟨j⟩
  h j := 2 * G.C * j.val
  s j := G.C * j.val^2
  e := G.bonus
  inj := fun _ _ he => Subtype.ext (mul_left_cancel₀ (mul_pos two_pos G.pos).ne' he)
  hpos j := mul_pos (mul_pos two_pos G.pos) (G.positive j)
  spos j := mul_pos G.pos (sq_pos_of_pos (G.positive j))
  enonneg j := by
    unfold bonus
    split
    next h => exact mul_nonneg G.ht ((half_pos D.pos).le.trans h.1)
    exact le_rfl
  ele j := by
    refine (G.bonus_le j).trans (G.large.trans (mul_le_mul_of_nonneg_left ?_ G.pos.le))
    exact pow_le_pow_left₀ G.small.pos.le
      (G.small.lt_half.le.trans (G.subset j.prop).1) _

private lemma challenge (j k : G.net) {r : ℝ} (hr : 0 ≤ r) :
    G.C * ((r-j.val)^2 - (r-k.val)^2) ≤ G.mesh.gap j r := by
  -- Subtract two squared distances. Their common quadratic term cancels,
  -- leaving the difference between the two affine scores.
  have line (u : ℝ) :
      G.C * (r-u)^2 = G.C*r^2 - (r*(2*G.C*u) - G.C*u^2) := by
    rw [sub_sq, mul_add, mul_sub, sub_add_eq_add_sub, sub_sub_eq_add_sub,
      ← mul_assoc G.C, ← mul_assoc G.C, mul_comm G.C 2, mul_comm _ r, mul_assoc r]
  rw [mul_sub, line, line, sub_sub_sub_cancel_left]
  exact sub_le_sub_right (sub_nonneg.mp (G.mesh.gap_nonneg k hr)) _

private lemma closer (j : G.net) (hp : G.paid j) {r : ℝ} (h : 3*d ≤ |r - j.val|) :
    ∃ k : G.net, |r - k.val| + d ≤ |r - j.val| := by
  -- Move two mesh widths towards r. Rounding to a net point loses at most one width.
  have hd := mul_nonneg two_pos.le G.small.pos.le
  have hm : 2*d ≤ 3*d := mul_le_mul_of_nonneg_right (by norm_num) G.small.pos.le
  have hj := G.subset j.prop
  have hy : ∃ y ∈ Icc (D.lo/2) (D.hi/2), |r-y| + 2*d = |r-j.val| := by
    rcases le_total j.val r with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h ⊢
      refine ⟨j.val + 2*d, ⟨hj.1.trans (le_add_of_nonneg_right hd),
        (add_le_add le_rfl hm).trans hp.2⟩, ?_⟩
      rw [← sub_sub, abs_of_nonneg (sub_nonneg.mpr (hm.trans h)), sub_add_cancel]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at h ⊢
      refine ⟨j.val - 2*d, ⟨hp.1.trans (sub_le_sub_left hm _),
        (sub_le_self _ hd).trans hj.2⟩, ?_⟩
      rw [abs_sub_comm, sub_right_comm, abs_of_nonneg (sub_nonneg.mpr (hm.trans h)),
        sub_add_cancel]
  obtain ⟨y, hy, heq⟩ := hy
  obtain ⟨k, hk⟩ := G.dense y hy
  refine ⟨k, ?_⟩
  rw [← heq, two_mul, ← add_assoc]
  exact add_le_add ((abs_sub_le r y k.val).trans (add_le_add le_rfl hk)) le_rfl

private lemma close (j : G.net) {r : ℝ} (hr : 0 ≤ r)
    (hp : G.paid j) (hg : G.mesh.gap j r < G.bonus j) : |r-j.val| < 3*d := by
  by_contra! h
  obtain ⟨k,hk⟩ := G.closer j hp h
  apply hg.not_ge
  refine (G.bonus_le j).trans (G.large.trans (le_trans ?_ (G.challenge j k hr)))
  apply mul_le_mul_of_nonneg_left _ G.pos.le
  have hh := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) G.small.pos.le) hk 2
  rw [add_sq, sq_abs, sq_abs] at hh
  rw [le_sub_iff_add_le']
  have nonneg := mul_nonneg (mul_nonneg two_pos.le (abs_nonneg (r-k.val))) G.small.pos.le
  exact (add_le_add (le_add_of_nonneg_right nonneg) le_rfl).trans hh

private lemma fits : G.mesh.Fits g D t := by
  intro x hx y hy z r₁ r₂ r h₁ h₂ _ he hz j hb
  change _ < G.bonus j at hb
  have h₁' := G.mesh.gap_nonneg j h₁
  have h₂' := G.mesh.gap_nonneg j h₂
  have hp : G.paid j := by
    by_contra hn
    rw [bonus, ite_eq_right hn] at hb
    exact hb.not_ge (add_nonneg h₁' h₂')
  have h₁j := G.close j h₁ hp ((le_add_of_nonneg_right h₂').trans_lt hb)
  have h₂j := G.close j h₂ hp ((le_add_of_nonneg_left h₁').trans_lt hb)
  -- Both radii are within three mesh widths of the same paid point.
  have nearby {u : ℝ} (h : |u-j.val| < 3*d) : j.val - 3*d < u ∧ u < j.val + 3*d := by
    rw [abs_sub_lt_iff] at h
    exact ⟨sub_lt_comm.mp h.2, sub_lt_iff_lt_add'.mp h.1⟩
  have a := nearby h₁j
  have b := nearby h₂j
  have lower : 2*(j.val - 3*d) ≤ r := by rw [two_mul, ← he]; exact (add_lt_add a.1 b.1).le
  have hr : r ∈ D := by
    refine ⟨?_, ?_⟩
    · simpa only [add_halves, ← he] using
        add_le_add (hp.1.trans a.1.le) (hp.1.trans b.1.le)
    · simpa only [add_halves, ← he] using
        add_lt_add (a.2.trans_le hp.2) (b.2.trans_le hp.2)
  have balance : |r₁-r₂| ≤ 6*d := by
    rw [show (6:ℝ) = 3+3 by norm_num, add_mul]
    apply (abs_sub_le r₁ j.val r₂).trans
    rw [abs_sub_comm j.val r₂]
    exact (add_lt_add h₁j h₂j).le
  refine ⟨angle_ok G.small hx hy hr.1 he hz balance, hr, ?_⟩
  change 2 * G.bonus j ≤ r*t
  rw [bonus, ite_eq_left hp, mul_left_comm, mul_comm r]
  exact mul_le_mul_of_nonneg_left lower G.ht

private lemma active {r : ℝ} (hr : r ∈ Icc (D.lo/2) (D.hi/2)) :
    ∃ j : G.net, G.mesh.G r = G.mesh.h j - G.mesh.s j/r ∧ |r-j.val| ≤ d := by
  have hrd : d < r := G.small.lt_half.trans_le hr.1
  have hr' := G.small.pos.trans hrd
  obtain ⟨k,hk⟩ := G.dense r hr
  let : Nonempty G.mesh.J := G.mesh.ne
  rcases roof_choice G.mesh.h G.mesh.s r with hz | ⟨j,hj⟩
  · have h := line_le_roof G.mesh.h G.mesh.s k r
    rw [hz, sub_nonpos, le_div_iff₀ hr'] at h
    have hh : k.val < 2*r := by
      rw [two_mul]
      exact sub_lt_iff_lt_add.mp ((abs_sub_le_iff.mp hk).2.trans_lt hrd)
    exact False.elim ((not_lt_of_ge h) (by
      change G.C*k.val^2 < 2*G.C*k.val*r
      rw [sq, ← mul_assoc, mul_assoc 2, mul_assoc 2, mul_left_comm 2]
      exact mul_lt_mul_of_pos_left hh (mul_pos G.pos (G.positive k))))
  · refine ⟨j, hj, le_trans ?_ hk⟩
    have hh := G.challenge j k hr'.le
    rw [gap, Mesh.G, hj, mul_sub r, mul_div_cancel₀ _ hr'.ne', sub_self] at hh
    exact sq_le_sq.mp (sub_nonpos.mp (nonpos_of_mul_nonpos_right hh G.pos))

private lemma gain :
    Real.log ((D.hi/2 - 4*d)/(D.lo/2 + 4*d)) * (t * (1 - 8*d/D.lo)) ≤ G.mesh.gain := by
  have hd := mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) G.small.pos.le
  let A : Band := ⟨_,_, add_pos_of_pos_of_nonneg (half_pos D.pos) hd, G.small.width⟩
  apply G.mesh.gain_ge A
  intro r hr
  obtain ⟨hlo,hhi⟩ : D.lo/2 + 4*d ≤ r ∧ r < D.hi/2 - 4*d := hr
  have interval : r ∈ Icc (D.lo/2) (D.hi/2) :=
    ⟨(le_add_of_nonneg_right hd).trans hlo, hhi.le.trans (sub_le_self _ hd)⟩
  obtain ⟨j,hj,hclose⟩ := G.active interval
  -- One width for rounding leaves three widths on each side of j.
  obtain ⟨hrj, hjr⟩ := abs_sub_le_iff.mp hclose
  have up := sub_le_iff_le_add'.mp hrj
  have down := sub_le_iff_le_add'.mp hjr
  have split : 4*d = 3*d + d := by rw [show (4:ℝ) = 3+1 by norm_num, add_mul, one_mul]
  have hp : G.paid j := by
    rw [split] at hlo hhi
    constructor
    · rw [le_sub_iff_add_le]
      exact le_of_add_le_add_right (by rw [add_assoc]; exact hlo.trans up)
    · refine (add_le_add down le_rfl).trans ?_
      rw [add_right_comm, add_assoc]
      exact (lt_sub_iff_add_lt.mp hhi).le
  refine ⟨j,hj,?_⟩
  change _ ≤ G.bonus j
  rw [bonus, ite_eq_left hp, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ G.ht
  have h : 4*d ≤ 8*d/D.lo*r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ D.pos]
    have doubled : D.lo ≤ 2*r := by
      rw [mul_comm]
      exact (div_le_iff₀ two_pos).mp interval.1
    refine (mul_le_mul_of_nonneg_left doubled hd).trans_eq ?_
    rw [← mul_assoc, mul_right_comm (4:ℝ) d 2]
    norm_num
  rw [sub_mul, one_mul]
  refine (sub_le_sub_left h _).trans ?_
  rw [split, add_comm (3*d), ← sub_sub]
  exact sub_le_sub_right (sub_le_iff_le_add.mpr up) _

end Grid

/-- Mesh gains can approach logarithmic band length times target height. -/
public lemma exists_gain_gt (g : Angle) (D : Band) {t b : ℝ} (ht : 0 ≤ t) (hb : b < D.len * t) :
    ∃ M : Mesh, M.Fits g D t ∧ b < M.gain := by
  let f (d : ℝ) := Real.log ((D.hi/2 - 4*d)/(D.lo/2 + 4*d)) * (t * (1 - 8*d/D.lo))
  have hf : ContinuousAt f 0 := by
    have := D.pos
    have := D.hi_pos
    have h1 : D.lo / 2 + 4 * 0 ≠ 0 := by positivity
    have h2 : (D.hi / 2 - 4 * 0) / (D.lo / 2 + 4 * 0) ≠ 0 := by
      rw [mul_zero, sub_zero, add_zero]; positivity
    unfold f
    fun_prop (disch := first | assumption | positivity)
  have h0 : f 0 = D.len * t := by
    simp [f, Band.len, div_div_div_cancel_right₀ (show (2:ℝ) ≠ 0 by norm_num)]
  obtain ⟨d,hd,h⟩ := ((eventually_small g D).and
    (hf.continuousWithinAt.eventually (lt_mem_nhds (hb.trans_eq h0.symm)))).exists
  obtain ⟨G⟩ := exists_grid hd ht
  exact ⟨G.mesh, G.fits, (show b < f d from h).trans_le G.gain⟩

end Mesh
end OAI.NumberTheory.Beal.Segre
