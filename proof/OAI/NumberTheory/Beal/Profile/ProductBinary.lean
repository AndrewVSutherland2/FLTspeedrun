module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Profile.ProductUnary

import OAI.Arithmetic
import OAI.NumberTheory.Beal.ProbeCalculus.ProbeShift
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Profile

open Cone

/-- If two momenta in sectors `I` and `J` sum to one in `K`, the output
energy is at most the sum of input energies.

We include zero radii (zero energy); slope sectors are closed. -/
def EnergyLe (I J K : Sector) (f g h : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ J, ∀ z ∈ K, ∀ r₁ r₂ r : ℝ,
    0 ≤ r₁ → 0 ≤ r₂ → 0 < r → r₁ + r₂ = r → r₁ * x + r₂ * y = r * z →
      r * h r ≤ r₁ * f r₁ + r₂ * g r₂

variable {I J K : Sector} {f g h f' g' h' : ℝ → ℝ}

lemma weight_mono {r : ℝ} (hr : 0 ≤ r) (h : ∀ r, 0 < r → f r ≤ g r) : r * f r ≤ r * g r := by
  rcases hr.eq_or_lt with rfl|hr
  · simp
  · exact mul_le_mul_of_nonneg_left (h r hr) hr.le

lemma EnergyLe.const (t : ℝ) : EnergyLe I J K (fun _ => t) (fun _ => t) (fun _ => t) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hadd _
  rw [← add_mul, hadd]

lemma EnergyLe.add (e : EnergyLe I J K f g h) (e' : EnergyLe I J K f' g' h') :
    EnergyLe I J K (fun r => f r + f' r) (fun r => g r + g' r) (fun r => h r + h' r) := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  rw [mul_add, mul_add, mul_add, add_add_add_comm]
  exact add_le_add (e x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs)
    (e' x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs)

lemma EnergyLe.dilate (e : EnergyLe I J K f g h) {t : ℝ} (ht : 0 < t) :
    EnergyLe I J K (fun r => f (t * r)) (fun r => g (t * r)) (fun r => h (t * r)) := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  apply e x hx y hy z hz _ _ _ (mul_nonneg ht.le h₁) (mul_nonneg ht.le h₂) (mul_pos ht hr)
  · rw [← mul_add, hadd]
  · rw [mul_assoc, mul_assoc, mul_assoc, ← mul_add, hs]

end OAI.NumberTheory.Beal.Profile

namespace OAI.NumberTheory.Beal.LocalModel.H

open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

section

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a : ℝ} {f : ℝ → ℝ}
variable {D : Type} [Finite D]

/-- A finite menu lattice rule. If at each radius satisfying
all demands under the target at that radius forces `good`,
the target itself is good.

Indeed join those demands for each realized signature, then meet
the resulting joins. -/
lemma lattice_rule (hf : Radial a f) (good : (ℝ → ℝ) → Prop)
    (mono : ∀ g, Radial a g → good g → (∀ r, 0 < r → g r ≤ f r) → good f)
    (inf : ∀ u v, Radial a u → Radial a v → good u → good v → good (u ⊓ v))
    (g : D → ℝ → ℝ) (hg : ∀ i, Radial a (g i))
    (h : ∀ r, 0 < r → ∀ j, Radial a j → (∀ i, g i r ≤ f r → g i ≤ j) → good j) : good f := by
  let sig (r : ℝ) := {i | g i r ≤ f r}
  classical
  let A := ↥(sig '' Ioi 0)
  let : Nonempty A := ⟨⟨_, 1, one_pos, rfl⟩⟩
  let := Fintype.ofFinite D
  let := Fintype.ofFinite A
  let v (d : A) (i : Option ↥d.val) := i.elim (fun _ => a) (fun i => g i)
  let j (d : A) := Finset.univ.sup' Finset.univ_nonempty (v d)
  have hj (d : A) : Radial a (j d) := by
    refine Finset.sup'_induction (p := Radial a) Finset.univ_nonempty
      (v d) (fun _ h₁ _ h₂ => h₁.sup h₂) ?_
    rintro (_|i) _
    · exact .const _
    · exact hg _
  have hc (d : A) : good (j d) := by
    obtain ⟨d, r, hr, rfl⟩ := d
    exact h r hr _ (hj _) (fun i hi => Finset.le_sup' (v ⟨_, r, hr, rfl⟩)
      (Finset.mem_univ (some (⟨i, hi⟩ : ↥(sig r)))))
  have key := Finset.inf'_induction (p := fun x => Radial a x ∧ good x)
    Finset.univ_nonempty j (fun x hx y hy => ⟨hx.1.inf hy.1, inf _ _ hx.1 hy.1 hx.2 hy.2⟩)
    (fun d _ => And.intro (hj d) (hc d))
  refine mono _ key.1 key.2 fun r hr => ?_
  apply (Finset.inf'_le j (Finset.mem_univ ⟨_, r, hr, rfl⟩) r).trans
  unfold j
  rw [Finset.sup'_apply]
  refine Finset.sup'_le _ _ ?_
  rintro (_|i) _
  · exact hf.le hr
  · exact i.property

/-- Additive localization for binary products. -/
structure Demand where
  height : ℝ
  score : ℝ

/-- A demand is eligible at a radius if the target energy strictly
exceeds the affine energy. This includes the test at zero. -/
def Demand.eligible (d : Demand) (f : ℝ → ℝ) (r : ℝ) : Prop := r * (d.height - f r) < d.score

abbrev Val (W : World L.series) (S : Shape) := W.Val (fun i => S.X (L.R i))

/-- `x` is ready at radius `r` if it has all eligible queries,
with scores shifted by `k` to account for a scalar. -/
def Ready (W : World L.series) (I : Sector) (S : Shape) (f : ℝ → ℝ)
    (d : D → Demand) (b r k : ℝ) (x : Val W S) : Prop :=
  ∀ j, (d j).eligible f r →
    0 < (d j).score + k ∧ W.Has (q L I S b (d j).height ((d j).score + k)) x

variable [Bose]

/-- To prove an additive property of a value satisfying profile `f`,
it suffices to check on scaled values that are ready (before scaling)
at a single radius. -/
theorem localize (hf : Radial a f) (d : D → Demand) (W : World L.series) (I : Sector) (S : Shape) :
    ∀ᶠ b in atBot,
      ∀ (p : Val W S → Prop),
      (∀ x y, p x → p y → p (x + y)) →
      (∀ r, 0 ≤ r → ∀ c k, Score L c k → ∀ x, Ready W I S f d b r k x →
        p (fun i w => sc L S c i (x i w))) →
      ∀ x, W.Has (L.raster I S a f) x → p x := by
  -- Choose a score shift making every score positive.
  have : ∀ᶠ k in (atTop : Filter ℝ), ∀ j, 0 < (d j).score + k := by
    rw [eventually_all]
    exact fun j => (eventually_gt_atTop (-(d j).score)).mono fun _ h => by
      rw [add_comm]; exact neg_lt_iff_pos_add.mp h
  obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop 0).and this).exists
  obtain ⟨c, hc⟩ := exists_score L hk
  -- Choose a single query dominating all positive-score demands.
  obtain ⟨h, hh⟩ := Finite.exists_le (fun j => (d j).height)
  have : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j, 0 < (d j).score → s ≤ (d j).score := by
    rw [eventually_all]
    exact fun j => eventually_imp_distrib_left.mpr fun h => ge_mem_nhds h
  obtain ⟨s, hs, hs'⟩ :=
    ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and
      (this.filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [eventual_transfer_le (I := I) (S := S) (h := h) hf hc hk hs]
    with b hb p add test x hx
  obtain ⟨y, hy, hy'⟩ := World.has_transfer.mp (hx.mono hb)
  -- The residual satisfies every demand eligible at zero.
  let scale (z : Val W S) : Val W S := fun i w => sc L S c i (z i w)
  have hr : p (x - scale y) := by
    rw [raster_line hs] at hy'
    have rd : Ready W I S f d b 0 0 (x - scale y) := by
      intro j e
      have hj : 0 < (d j).score := by simpa [Demand.eligible] using e
      rw [add_zero]
      exact ⟨hj, hy'.mono (q_mono (hh _) hs.le (hs' _ hj))⟩
    simpa [sc] using! test 0 le_rfl 1 0 score_one _ rd
  -- For y itself, use the lattice rule and the tests at all positive radii.
  let good g := ∀ z, W.Has (L.raster I S b g) z → p (scale z)
  suffices good (bend b k f) by
    simpa using add _ _ hr (this y hy)
  have hf' : Radial b (bend b k f) := radial_bend_pos hf hk
  refine lattice_rule hf' good ?_ ?_
    (fun j => line b (d j).height ((d j).score + k)) (fun j => radial_line (hk' j)) ?_
  · exact fun _ hg h hle z hz => h z (hz.mono (raster_mono hg hf' hle))
  · intro u v hu hv u' v' z hz
    obtain ⟨w, uw, vw⟩ := World.has_inf.mp (hz.mono (raster_inf hu hv).le)
    have he : scale (z - w) + scale w = scale z := by
      funext i x
      simp [scale]
    exact he ▸ add _ _ (v' _ vw) (u' _ uw)
  · intro r hr g hg h z hz
    refine test r hr.le c k hc z fun j hj => ?_
    refine ⟨hk' j, ?_⟩
    rw [← raster_line (hk' j)]
    apply hz.mono
    refine raster_mono (radial_line (hk' j)) hg fun x _ => ?_
    apply h j _ x
    unfold line bend
    apply max_le_max_left
    unfold Demand.eligible at hj
    rw [add_div, ← sub_sub]
    exact sub_le_sub_right (sub_le_comm.mpr ((le_div_iff₀' hr).mpr hj.le)) _

end

section

open scoped Pointwise
variable {I J K : Sector} {f g h : ℝ → ℝ} {r t u v : ℝ}

/-- A simultaneous pair of demands, and separating site. -/
structure Pair (I J K : Sector) where
  site : Plane
  left : Demand
  right : Demand
  height : ℝ
  temp_left : ∀ x ∈ I, temp x site ≤ left.height
  temp_right : ∀ x ∈ J, temp x site ≤ right.height
  temp_lower : ∀ x ∈ K, height ≤ temp x site

def Pair.reaches (p : Pair I J K) (r t : ℝ) : Prop :=
  p.left.score + p.right.score < r * (p.height - t)

/-- Separation for a single pair of radii. -/
lemma separate (he : EnergyLe I J K f g h) (hr : 0 < r) (ht : t < h r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ p : Pair I J K, p.reaches r t ∧ p.left.eligible f u ∧ p.right.eligible g v := by
  by_contra hn
  let ok (S : Plane) (c a b : ℝ) :=
    (∀ x ∈ I, temp x S ≤ a) ∧ (∀ x ∈ J, temp x S ≤ b) ∧ (∀ x ∈ K, c ≤ temp x S)
  have hfail (S c a b) (h : ok S c a b) : r * (c - t) ≤ u * (a - f u) + v * (b - g v) := by
    by_contra! hx
    obtain ⟨d, hd, hd'⟩ := exists_between (lt_sub_iff_add_lt.mpr hx)
    obtain ⟨e, he, he'⟩ := exists_between (lt_sub_comm.mp hd')
    exact hn ⟨⟨S, ⟨a, d⟩, ⟨b, e⟩, c, h.1, h.2.1, h.2.2⟩, lt_sub_iff_add_lt'.mp he', hd, he⟩
  have test (S c a b) (h : ok S c a b) : r * c ≤ u * a + v * b := by
    by_contra! hx
    obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr hx) (r * t - u * f u - v * g v)

    rw [nsmul_eq_mul] at hn
    have hm {x y : ℝ} (le : x ≤ y) := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)
    have hscale : ok ((n : ℝ) • S) (n * c) (n * a) (n * b) := by
      simp only [ok, temp_smul]
      exact ⟨fun x hx => hm (h.1 x hx), fun x hx => hm (h.2.1 x hx), fun x hx => hm (h.2.2 x hx)⟩
    linarith_grobner only [hn, hfail _ _ _ _ hscale]
  have hup (c) : ok (up c) c c c := by simp [ok]
  -- Opposite constant sites force conservation of the total radius.
  have hadd : u + v = r := by
    apply le_antisymm
    · simpa only [mul_neg_one, ← neg_add, neg_le_neg_iff] using test _ _ _ _ (hup (-1))
    · simpa only [mul_one] using test _ _ _ _ (hup 1)
  let S : Plane := PiLp.single 2 0 1
  have hS (x) : temp x S = x := by simp [S, temp]
  have hpos : ok S K.lo I.hi J.hi := by
    simp only [ok, hS]
    exact ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.1⟩
  have hneg : ok (-S) (-K.hi) (-I.lo) (-J.lo) := by
    simp only [ok, temp_neg, hS, neg_le_neg_iff]
    exact ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.2⟩
  have hes : (((fun x => u * x) '' Icc I.lo I.hi + (fun x => v * x) '' Icc J.lo J.hi) ∩
      ((fun x => r * x) '' Icc K.lo K.hi)).Nonempty := by
    have hI := mul_le_mul_of_nonneg_left I.lt.le hu
    have hJ := mul_le_mul_of_nonneg_left J.lt.le hv
    have hK := mul_le_mul_of_nonneg_left K.lt.le hr.le
    rw [image_mul_left_Icc hu I.lt.le, image_mul_left_Icc hv J.lt.le,
      image_mul_left_Icc hr.le K.lt.le,
      Icc_add_Icc hI hJ, Icc_inter_Icc, nonempty_Icc]
    have upper : u * I.lo + v * J.lo ≤ r * K.hi := by
      simpa only [mul_neg, ← neg_add, neg_le_neg_iff] using test _ _ _ _ hneg
    exact max_le (le_min (add_le_add hI hJ) upper)
      (le_min (test _ _ _ _ hpos) hK)
  obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, z, hz, e⟩ := hes
  have low : u * f u + v * g v ≤ r * t := by
    simpa only [zero_sub, mul_neg, ← neg_add, neg_le_neg_iff] using hfail _ _ _ _ (hup 0)
  exact (mul_lt_mul_of_pos_left ht hr).not_ge
    ((he x hx y hy z hz _ _ _ hu hv hr hadd e.symm).trans low)

lemma Demand.eventual (d : Demand) (hf : LowerSemicontinuous f) (h : d.eligible f u) :
    ∀ᶠ x in 𝓝 u, 0 ≤ x → d.eligible f x := by
  have ht : Continuous (fun y : ℝ => u * (d.height - y)) := by fun_prop
  obtain ⟨y, hy, hy'⟩ := ((show ∀ᶠ y in 𝓝[<] (f u), y < f u from self_mem_nhdsWithin).and
    (((ht.tendsto _).eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds)).exists
  have ht : Continuous (fun x : ℝ => x * (d.height - y)) := by fun_prop
  filter_upwards [hf u y hy, (ht.tendsto _).eventually (gt_mem_nhds hy')] with x hx hx' h0
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.le _) h0) hx'

/-- Low vertical site for tails. -/
def Pair.vertical (I J K : Sector) (a b c : ℝ) : Pair I J K :=
  ⟨up a, ⟨a, b⟩, ⟨a, c⟩, a, by simp, by simp, by simp⟩

lemma low_eligible {a b w : ℝ} (hf : Radial w f) (ha : a ≤ w) (hu : 0 ≤ u) (hb : -u < b) :
    Demand.eligible ⟨a - 1, b⟩ f u := by
  rw [← mul_neg_one] at hb
  refine lt_of_le_of_lt (weight_mono (f := fun r => a - 1 - f r) (g := fun _ => -1) hu ?_) hb
  intro r hr
  rw [sub_right_comm, sub_le_iff_le_add, neg_add_cancel]
  exact sub_nonpos.mpr (ha.trans (hf.le hr))

lemma finite_menu (he : EnergyLe I J K f g h) (hf : Radial u f) (hg : Radial v g)
    (hf' : LowerSemicontinuous f) (hg' : LowerSemicontinuous g) (hr : 0 < r) (ht : t < h r) :
    ∃ (s : Set ℝ) (D : Set (Pair I J K)), IsBand s ∧ s ∈ 𝓝 r ∧ D.Finite ∧
      (∀ p ∈ D, ∀ x ∈ s, p.reaches x t) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → ∃ p ∈ D, p.left.eligible f x ∧ p.right.eligible g y) := by
  let V (p : Pair I J K) := interior
      {x : ℝ × ℝ | 0 ≤ x.1 → 0 ≤ x.2 → p.left.eligible f x.1 ∧ p.right.eligible g x.2}
  let B := {p : Pair I J K | p.reaches r t}

  let a := min u v
  obtain ⟨M, hM⟩ := exists_gt (1 - r * (a - 1 - t))
  have hcov : Icc 0 M ×ˢ Icc 0 M ⊆ ⋃ p ∈ B, V p := by
    intro x hx
    obtain ⟨p, hp, h₁, h₂⟩ := separate he hr ht hx.1.1 hx.2.1
    refine mem_iUnion₂.mpr ⟨p, hp, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [(continuous_fst.tendsto x).eventually (Demand.eventual _ hf' h₁),
      (continuous_snd.tendsto x).eventually (Demand.eventual _ hg' h₂)]
    exact fun _ h k hx hy => ⟨h hx, k hy⟩
  obtain ⟨D, hDB, hD, hcov⟩ := (isCompact_Icc.prod isCompact_Icc).elim_finite_subcover_image
    (fun _ _ => isOpen_interior) hcov
  let p := Pair.vertical I J K (a - 1) (-M) 1
  let q := Pair.vertical I J K (a - 1) 1 (-M)
  let E := insert p (insert q D)
  have hE : E.Finite := (hD.insert _).insert _
  have tail : 1 + -M < r * (a - 1 - t) := sub_lt_comm.mp hM
  have hEB : E ⊆ B := insert_subset ((add_comm ..).trans_lt tail) (insert_subset tail hDB)
  have hreach : ∀ᶠ x in 𝓝 r, ∀ p ∈ E, p.reaches x t := by
    rw [hE.eventually_all]
    exact fun p hp => (tendsto_id.mul_const (p.height - t)).eventually (lt_mem_nhds (hEB hp))
  obtain ⟨l, d, hld, hs, hreach⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (inter_mem (Ioi_mem_nhds hr) hreach)
  have hl : 0 < l := (hreach (left_mem_Icc.mpr (hld.1.trans hld.2))).1
  refine ⟨_, _, isBand_Icc hl d, hs, hE, fun _ hp _ hx => (hreach hx).2 _ hp, fun x y hx hy => ?_⟩
  rcases lt_or_ge M x with h | hx'
  · exact ⟨p, Or.inl rfl,
      low_eligible hf (min_le_left ..) hx (neg_lt_neg h),
      low_eligible hg (min_le_right ..) hy (neg_nonpos.mpr hy |>.trans_lt one_pos)⟩
  rcases lt_or_ge M y with h | hy'
  · exact ⟨q, Or.inr (Or.inl rfl),
      low_eligible hf (min_le_left ..) hx (neg_nonpos.mpr hx |>.trans_lt one_pos),
      low_eligible hg (min_le_right ..) hy (neg_lt_neg h)⟩
  obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp (hcov (a := (x, y)) ⟨⟨hx, hx'⟩, hy, hy'⟩)
  exact ⟨z, Or.inr (Or.inr hz), interior_subset h hx hy⟩

end

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable [Bose] {T V : Shape} {D : Cut} {W : World L.series}
variable {a b u v t : ℝ} {f g h : ℝ → ℝ} {s : Set ℝ}

abbrev scale (c : B) (x : Val W S) : Val W S := fun i w => sc L S c i (x i w)
abbrev product (β : Shape.Bilin S T V) (x : Val W S) (y : Val W T) : Val W V :=
  fun i w => β.f (x i w) (y i w)

variable (β : Shape.Bilin S T V)
variable {x : Val W S} {y : Val W T}

lemma input (hI : I ≤ J) {j : Plane} (ht : 0 ≤ t) (hu : ∀ r ∈ I, temp r j ≤ u)
    (hx : W.Has (q L I S b u t) x) : W.Has (L.query J S (up b) j t) x := by
  refine ((World.has_res hI).mp (hx.mono ?_)).2
  rw [L.bose.res_query ht hI]
  exact L.bose.query_mono ht le_rfl (by simpa)

lemma output (hs : IsBand s) {j : Plane} (hu : ∀ r ∈ D.J, u ≤ temp r j)
    (ht : 0 < t) {c : B} {k : ℝ} (hc : Score L c k) (he : ∀ r ∈ s, t - k ≤ r * (u - v))
    (hx : W.Has (L.query D.I S (up b) j t) x) : W.Has (L.layer D S b (rise b v s)) (scale c x) := by
  refine (World.has_pull (f := sc L S c) (a := up b) |>.mp (hx.mono ?_)).2
  have h := (hs.window_rise b v).toRadial
  rw [layer_pull h le_rfl hc, layer, Probe.focus_le_iff D.le (L.bose.tap_le_query ht.le),
    L.bose.res_query ht.le D.le]
  apply le_trans (b := q L D.J S b u t) _ (L.bose.query_mono ht.le le_rfl (by simpa))
  rw [← raster_line ht]
  refine raster_mono (radial_bend h le_rfl hc.nonneg) (radial_line ht) fun r hr => ?_
  have hlo := sub_le_self b (div_nonneg hc.nonneg hr.le)
  unfold bend line
  by_cases hrs : r ∈ s
  · rw [rise_of_mem _ _ hrs, ← max_sub_sub_right, ← max_assoc, max_eq_left hlo]
    apply max_le_max_left
    have e := (div_le_iff₀' hr).mpr (he r hrs)
    rw [sub_div] at e
    rw [le_sub_iff_add_le, sub_add_eq_add_sub, add_comm v, ← sub_add_eq_add_sub]
    exact le_sub_iff_add_le.mp e
  rw [rise_of_notMem _ _ hrs, max_eq_left hlo]
  exact le_max_left ..

lemma local_term (hI : I ≤ D.I) (hJ : J ≤ D.I) (hf : Radial u f) (hg : Radial v g)
    (hx : W.Has (L.raster I S u f) x) (hy : W.Has (L.raster J T v g) y)
    (hs : IsBand s) {M : Set (Pair I J D.J)} (hM : M.Finite) (h : ∀ z ∈ M, ∀ r ∈ s, z.reaches r t)
    (hcov : ∀ x y, 0 ≤ x → 0 ≤ y → ∃ z ∈ M, z.left.eligible f x ∧ z.right.eligible g y) :
    ∀ᶠ b in atBot, W.Has (L.layer D V b (rise b t s)) (product β x y) := by
  have : Finite M := hM
  filter_upwards [localize hf (fun z : M => z.val.left) W I S,
    localize hg (fun z : M => z.val.right) W J T] with b h₁ h₂
  let P := L.layer D V b (rise b t s)
  refine h₁ (fun x => W.Has P (product β x y)) ?_ ?_ x hx
  · intro x z hx hz
    exact (hx.add hz).congr (.of_forall fun i => funext fun w =>
      (congrArg (fun f => f (y i w)) (map_add β.f (x i w) (z i w))).symm)
  intro r hr c k hc x hx
  refine h₂ (fun y => W.Has P (product β (scale c x) y)) ?_ ?_ y hy
  · intro y z hy hz
    exact (hy.add hz).congr (.of_forall fun i => funext fun w =>
      (map_add (β.f (scale c x i w)) (y i w) (z i w)).symm)
  intro s hs' d l hd y hy
  refine (hcov r s hr hs').elim fun z hz => ?_
  -- One term of the localized product.
  specialize hx ⟨z, hz.1⟩ hz.2.1
  specialize hy ⟨z, hz.1⟩ hz.2.2
  have hq := L.bose.has_query_bilin β hx.1.le hy.1.le
    (input hI hx.1.le z.temp_left hx.2)
    (input hJ hy.1.le z.temp_right hy.2)
  refine (output hs z.temp_lower (add_pos hx.1 hy.1) (hc.mul hd) ?_ hq).congr ?_
  · intro r hr
    rw [add_add_add_comm, add_sub_cancel_right]
    exact (h z hz.1 r hr).le
  · filter_upwards [L.eventually_mem_S hc.mem, L.eventually_mem_S hd.mem] with i hc hd
    funext w
    dsimp only [scale, sc, product]
    rw [β.scale_l, β.scale_r, L.red_mul hc hd, V.scale_mul_apply]

lemma product_lsc (hf : Radial u f) (hg : Radial v g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v) (hI : I ≤ D.I) (hJ : J ≤ D.I) (he : EnergyLe I J D.J f g h)
    (hf' : LowerSemicontinuous f) (hg' : LowerSemicontinuous g)
    (hx : W.Has (L.raster I S u f) x) (hy : W.Has (L.raster J T v g) y) :
    W.Has (L.layer D V a h) (product β x y) := by
  have ht : W.Has (Probe.tap (up a) : L.Screen D.I V) (product β x y) := by
    have hf :=
      World.has_tap.mp (hx.mono ((Probe.tap_mono (up_le hu)).trans (tap_le_raster hf)))
    have hg :=
      World.has_tap.mp (hy.mono ((Probe.tap_mono (up_le hv)).trans (tap_le_raster hg)))
    exact World.has_tap.mpr ⟨(hf.1.mono hI).map₂ (hg.1.mono hJ) (fun _ x y => β.f x y),
      hf.2.map₂ hg.2 (fun _ x y => β.f x y)⟩
  refine World.has_of_approx ht.typed fun ε hε => ?_
  let μ := L.μShape D.J V 1
  let p j := W.Has (L.layer D V a j) (product β x y)
  suffices ∃ j, Radial a j ∧ p j ∧ cost μ h j ≤ ε by
    obtain ⟨j, hj, hj', hne⟩ := this
    refine ⟨_, hj', ?_⟩
    rwa [layer_defect hh hj, Asymptotic.const_le]
  refine approx_of_local μ hh p ?_ ?_ ?_ hε
  · unfold p; rw [layer_const]; exact ht
  · intro _ _ hi hj pi pj
    exact (World.has_sup.mpr ⟨pi, pj⟩).mono (layer_sup hi hj).ge
  · intro r hr t _ ht'
    obtain ⟨s, M, hs, hs', hM, hz, hcov⟩ := finite_menu he hf hg hf' hg' hr ht'
    obtain ⟨b, hb, hb'⟩ := ((eventually_le_atBot a).and
      (local_term β hI hJ hf hg hx hy hs hM hz hcov)).exists
    have h := (hs.window_rise b t).toRadial
    refine ⟨_, h.raise hb, ?_, ?_⟩
    · exact (World.has_sup.mpr ⟨hb', ht⟩).mono (layer_raise h hb).ge
    · filter_upwards [hs'] with x hx
      simpa only [rise_of_mem _ _ hx] using (le_max_right ..).trans (le_max_right ..)

omit [Bose] in
private lemma use_lsc {M : Prop} (μ : Measure ℝ) [Spectrum μ]
    (hf : Radial a f) {ε : ℝ} (hε : 0 < ε)
    (finish : ∀ g, Radial a g → LowerSemicontinuous g →
      (∀ r, 0 < r → f r ≤ g r) → cost μ g f ≤ ε → M) : M := by
  obtain ⟨g, hg, hl, hfg, hc⟩ := exists_lsc μ hf hε
  exact finish g hg hl hfg hc

/-- Bilinear profile rule for measurable inputs. -/
theorem read_product_le (hf : Radial u f) (hg : Radial v g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v) (hI : I ≤ D.I) (hJ : J ≤ D.I) (he : EnergyLe I J D.J f g h)
    {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {A : ∀ i, Env (X i)} {x : ∀ i, X i → S.X (L.R i)} {y : ∀ i, X i → T.X (L.R i)}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i)) (hy : ∀ᶠ i in U B, (A i).Typed J (y i))
    (hz : ∀ᶠ i in U B, (A i).Typed D.I (fun w => β.f (x i w) (y i w))) :
    ((L.layer D V a h).read (fun i w => β.f (x i w) (y i w)) : Read L.series A) ≤
      (L.raster I S u f).read x ⊔ (L.raster J T v g).read y := by
  rw [Read.le_iff_ub_zero]
  refine Read.ub_of_approx fun ε hε => ?_
  refine use_lsc (L.μShape I S 1) hf (half_pos hε) fun f' h₁ k₁ l₁ n₁ => ?_
  refine use_lsc (L.μShape J T 1) hg (half_pos hε) fun g' h₂ k₂ l₂ n₂ => ?_
  have ub := (Probe.read_ub hx (L.raster I S u f') (L.raster I S u f)).sup
    (Probe.read_ub hy (L.raster J T v g') (L.raster J T v g))
  refine (ub.mono ?_ le_rfl).weaken ?_
  · rw [Read.le_iff]
    intro W x h
    have hsup := World.sees_sup.mp h
    have hx := (World.sees_read hx).mp hsup.1
    have hy := (World.sees_read hy).mp hsup.2
    refine (World.sees_read hz).mpr ⟨hx.1, product_lsc β h₁ h₂ hh hu hv hI hJ ?_ k₁ k₂ hx.2 hy.2⟩
    intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
    exact (he x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs).trans
      (add_le_add (weight_mono h₁ l₁) (weight_mono h₂ l₂))
  · rw [raster_defect h₁ hf, raster_defect h₂ hg, zero_add, ← map_add, Asymptotic.const_le]
    exact (add_le_add n₁ n₂).trans_eq (add_halves _)

end OAI.NumberTheory.Beal.LocalModel.H
