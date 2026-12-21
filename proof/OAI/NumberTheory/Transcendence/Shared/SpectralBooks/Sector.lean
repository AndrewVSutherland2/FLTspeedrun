module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

public import Mathlib.Analysis.Normed.Module.Basic

public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Module
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
import OAI.Arithmetic

/-! # Busemann convex sectors

For a pair of geodesic segments with equal basepoint, and with distances proportional
at equal times, the interpolating sector has seminorm geometry.
See `sectorMap_triangle_seminorm`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- OAI/Geometry/HyperbolicGroups/Basic

/-- A constant-speed metric segment, parametrized on [0,1]. -/
def IsSegment {X : Type*} [MetricSpace X] (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist x y

def IsGeodesic (X : Type*) [MetricSpace X] : Prop := ∀ x y : X, ∃ γ, IsSegment γ x y

end

section -- Sector

open Set

variable {X : Type*} [MetricSpace X]

/-- Metric characterization of the point at parameter `t` on a segment. -/
def SectorFraction (a b z : X) (t : ℝ) : Prop :=
  dist a z = t * dist a b ∧ dist z b = (1-t) * dist a b

/-- Busemann convexity in its metric-fraction form. -/
def SectorBusemann (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b a' b' z w : X, ∀ t ∈ Icc (0 : ℝ) 1,
    SectorFraction a b z t → SectorFraction a' b' w t →
    dist z w ≤ (1-t) * dist a a' + t * dist b b'

/-- Choose a metric segment in the geodesic space. -/
noncomputable def sectorSegment (g : IsGeodesic X) (a b : X) : ℝ → X := (g a b).choose

theorem sectorSegment_fraction (g : IsGeodesic X) (a b : X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    SectorFraction a b (sectorSegment g a b t) t := by
  have h : IsSegment (sectorSegment g a b) a b := (g a b).choose_spec
  constructor
  · calc
      dist a _ = dist (sectorSegment g a b 0) (sectorSegment g a b t) := by rw [h.1]
      _ = _ := by simpa [abs_of_nonneg ht.1] using h.2.2 0 unitInterval.zero_mem t ht
  · calc
      dist _ b = dist (sectorSegment g a b t) (sectorSegment g a b 1) := by rw [h.2.1]
      _ = _ := by
        simpa [abs_of_nonpos (sub_nonpos.mpr ht.2)] using h.2.2 t ht 1 unitInterval.one_mem

theorem SectorBusemann.fraction_unique (hB : SectorBusemann X) {a b z w : X} {t : ℝ}
    (ht : t ∈ Icc 0 1) (hz : SectorFraction a b z t) (hw : SectorFraction a b w t) :
    z = w := dist_le_zero.mp (by simpa using hB a b a b z w t ht hz hw)

/-- Parameter domain of the sector with allowable radii `D`. -/
def sectorDomain (D : Set ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ∈ D}

private theorem sectorRatio_mem {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : v / (u+v) ∈ Icc 0 1 := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · simp [← h]
  exact ⟨div_nonneg hv h.le, (div_le_one h).mpr (le_add_of_nonneg_left hu)⟩

/-- The manuscript's sector map. At the origin the parameter `0/0` is zero. -/
noncomputable def sectorMap (g : IsGeodesic X) (a b : ℝ → X) (p : ℝ × ℝ) : X :=
  sectorSegment g (a (p.1+p.2)) (b (p.1+p.2)) (p.2/(p.1+p.2))

/-- Distances to the two boundary rays at the radius of a sector point. -/
theorem sectorMap_boundary_dist (g : IsGeodesic X) {a b : ℝ → X} {D : Set ℝ} {c : ℝ}
    (hsep : ∀ r ∈ D, dist (a r) (b r) = c*r) {p : ℝ × ℝ} (hp : p ∈ sectorDomain D) :
    dist (a (p.1+p.2)) (sectorMap g a b p) = c*p.2 ∧
    dist (sectorMap g a b p) (b (p.1+p.2)) = c*p.1 := by
  obtain ⟨hu, hv, hD⟩ := hp
  obtain ⟨ha, hb⟩ := sectorSegment_fraction g (a (p.1+p.2)) (b (p.1+p.2)) (sectorRatio_mem hu hv)
  change dist _ (sectorMap g a b p) = _ at ha
  change dist (sectorMap g a b p) _ = _ at hb
  rw [hsep _ hD] at ha hb
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · obtain ⟨hu0,hv0⟩ := (add_eq_zero_iff_of_nonneg hu hv).mp h.symm
    simpa [hu0, hv0] using And.intro ha hb
  · rw [mul_left_comm, div_mul_cancel₀ _ h.ne'] at ha
    rw [sub_mul, one_mul, mul_left_comm (_ / _), div_mul_cancel₀ _ h.ne',
      mul_add, add_sub_cancel_right] at hb
    exact ⟨ha, hb⟩

/-- Constant-speed paths parametrized by radius take affine parameters to metric fractions. -/
private theorem radial_fraction {a : ℝ → X} {D : Set ℝ} {A : ℝ}
    (ha : ∀ r ∈ D, ∀ s ∈ D, dist (a r) (a s) = |r-s| * A)
    {r s t : ℝ} (hr : r ∈ D) (hs : s ∈ D) (ht : t ∈ Icc 0 1) (hi : (1-t)*r+t*s ∈ D) :
    SectorFraction (a r) (a s) (a ((1-t)*r+t*s)) t := by
  constructor
  · rw [ha _ hr _ hi, ha _ hr _ hs, show r-((1-t)*r+t*s) = t*(r-s) by grind only,
      abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · rw [ha _ hi _ hs, ha _ hr _ hs, show (1-t)*r+t*s-s = (1-t)*(r-s) by grind only,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), mul_assoc]

/-- The sector map intertwines affine interpolation with geodesic interpolation. -/
theorem sectorMap_affine (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {D : Set ℝ} (hD : Convex ℝ D) {A B c : ℝ}
    (ha : ∀ r ∈ D, ∀ s ∈ D, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ D, ∀ s ∈ D, dist (b r) (b s) = |r-s| * B) (hsep : ∀ r ∈ D, dist (a r) (b r) = c*r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain D) (hq : q ∈ sectorDomain D) {t : ℝ} (ht : t ∈ Icc 0 1) :
    sectorMap g a b ((1-t) • p + t • q) =
      sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t := by
  let k := (1-t) • p + t • q
  let w := sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t
  have hw : SectorFraction (sectorMap g a b p) (sectorMap g a b q) w t :=
    sectorSegment_fraction g _ _ ht
  have hk₁ : k.1 = (1-t)*p.1+t*q.1 := rfl
  have hk₂ : k.2 = (1-t)*p.2+t*q.2 := rfl
  have hr : k.1+k.2 = (1-t)*(p.1+p.2)+t*(q.1+q.2) := by
    rw [hk₁, hk₂, add_add_add_comm, ← mul_add, ← mul_add]
  have ht' := sub_nonneg.mpr ht.2
  have hsum : (1-t)*(p.1+p.2)+t*(q.1+q.2) ∈ D := hD hp.2.2 hq.2.2 ht' ht.1 (sub_add_cancel ..)
  have hk : k ∈ sectorDomain D := ⟨add_nonneg (mul_nonneg ht' hp.1) (mul_nonneg ht.1 hq.1),
    add_nonneg (mul_nonneg ht' hp.2.1) (mul_nonneg ht.1 hq.2.1), hr ▸ hsum⟩
  have hp' := sectorMap_boundary_dist g hsep hp
  have hq' := sectorMap_boundary_dist g hsep hq
  have hleft := hB _ _ _ _ _ _ t ht (radial_fraction ha hp.2.2 hq.2.2 ht hsum) hw
  have hright := hB _ _ _ _ _ _ t ht hw (radial_fraction hb hp.2.2 hq.2.2 ht hsum)
  rw [←hr, hp'.1, hq'.1] at hleft
  rw [←hr, hp'.2, hq'.2] at hright
  rw [show (1-t)*(c*p.2)+t*(c*q.2) = c*k.2 by
    rw [hk₂, mul_left_comm _ c, mul_left_comm t c, ← mul_add]] at hleft
  rw [show (1-t)*(c*p.1)+t*(c*q.1) = c*k.1 by
    rw [hk₁, mul_left_comm _ c, mul_left_comm t c, ← mul_add]] at hright
  have htr := dist_triangle (a (k.1+k.2)) w (b (k.1+k.2))
  rw [hsep _ hk.2.2] at htr
  have hval := sectorMap_boundary_dist g hsep hk
  have hfra := sectorSegment_fraction g (a (k.1+k.2)) (b (k.1+k.2)) (sectorRatio_mem hk.1 hk.2.1)
  -- The two upper bounds sum to the distance between the boundary points.
  rw [mul_add, add_comm] at htr
  obtain ⟨hl, hr⟩ := (add_eq_add_iff_eq_and_eq hleft hright).mp
    (le_antisymm (add_le_add hleft hright) htr)
  exact hB.fraction_unique (sectorRatio_mem hk.1 hk.2.1) hfra
    ⟨hl.trans (hval.1.symm.trans hfra.1), hr.trans (hval.2.symm.trans hfra.2)⟩

/-- Restrictions of the sector map to the two coordinate axes. -/
theorem sectorMap_axes (g : IsGeodesic X) {a b : ℝ → X} {D : Set ℝ} {c r : ℝ}
    (hsep : ∀ s ∈ D, dist (a s) (b s) = c*s) (hr : 0 ≤ r) (hrD : r ∈ D) :
    sectorMap g a b (r,0) = a r ∧ sectorMap g a b (0,r) = b r := by
  have h₁ := (sectorMap_boundary_dist g hsep (p := (r,0)) ⟨hr, le_rfl, by simpa⟩).1
  have h₂ := (sectorMap_boundary_dist g hsep (p := (0,r)) ⟨le_rfl, hr, by simpa⟩).2
  simp_all

end

section -- SectorChord

/-!
# Comparing affine chords with parallel displacements

Contract one chord toward a center chosen to land its initial point at the
interior base of the other chord. At a sufficiently small scale this center
lies in the parameter domain, so Busemann convexity compares the two speeds.
-/

open Set Filter
open scoped Topology

variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : Set E} (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q))

include hseg hcon

/-- Comparing proportional chords when the chord on the left starts in the interior. -/
theorem convex_chord_dist_le {p q r s : E} (hp : p ∈ interior C)
    (hq : q ∈ C) (hr : r ∈ C) (hs : s ∈ C) {c : ℝ} (hc : 0 < c)
    (he : q - p = c • (s - r)) : dist (H p) (H q) ≤ c * dist (H r) (H s) := by
  let z (t : ℝ) := (1-t)⁻¹ • (p - t • r)
  have hcont : ContinuousAt z 0 := by dsimp [z]; fun_prop (disch := norm_num)
  have hz : ∀ᶠ t in 𝓝 (0 : ℝ), z t ∈ C :=
    hcont (mem_interior_iff_mem_nhds.mp (by simpa [z] using hp))
  obtain ⟨t,hz,ht₀,ht⟩ := ((eventually_nhdsWithin_of_eventually_nhds hz).and
    (Ioo_mem_nhdsGT (lt_min zero_lt_one hc))).exists
  obtain ⟨ht₁, htc⟩ := lt_min_iff.mp ht
  have hbase : (1-t) • z t + t • r = p := by simp [z, smul_smul, sub_ne_zero.mpr ht₁.ne']
  have htI : t / c ∈ Icc 0 1 := ⟨div_nonneg ht₀.le hc.le, (div_le_one hc).2 htc.le⟩
  have htq : (t / c) • (q - p) = t • (s - r) := by rw [he, smul_smul, div_mul_cancel₀ _ hc.ne']
  have hend : (1-t) • z t + t • s = (1 - t/c) • p + (t/c) • q := by
    calc
      _ = ((1-t) • z t + t • r) + t • (s-r) := by
        rw [smul_sub, add_assoc, ← add_sub_assoc, add_sub_cancel_left]
      _ = _ := by rw [hbase, ← htq, smul_sub, sub_smul, one_smul,
                       sub_add_eq_add_sub, add_sub_assoc]
  have h := hcon (z t) hz r hr s hs t ⟨ht₀.le,ht₁.le⟩
  rw [hbase, hend, hseg p (interior_subset hp) q hq _ htI] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_assoc, mul_comm _ c] at h
  exact le_of_mul_le_mul_left h ht₀

/-- A constant-speed affine parametrization of a convex domain with nonempty
interior in a Busemann convex space induces a seminorm on its difference space.
Represent each vector by a short chord based at a single interior point. Chord
comparison makes its speed independent of the representative and the triangle
inequality gives subadditivity. Extend to the boundary by moving both endpoints
toward the same interior point. -/
theorem convex_seminorm_of_affine (hC : Convex ℝ C) (hI : (interior C).Nonempty) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) := by
  classical
  obtain ⟨o, ho⟩ := hI
  have hzero : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have shrink (v : E) : ∀ᶠ t : ℝ in 𝓝[>] 0, o + t • v ∈ interior C := by
    apply ((hzero.smul_const v).const_add o).eventually
    simpa using isOpen_interior.eventually_mem ho
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  choose k hk hkU using fun v ↦ (hpos.and (shrink v)).exists
  let f (v : E) := dist (H o) (H (o + k v • v)) / k v
  have rep {p q : E} (hp : p ∈ interior C) (hq : q ∈ interior C)
      {c : ℝ} (hc : 0 < c) (v : E) (he : q-p = c • v) : dist (H p) (H q) = c * f v := by
    rw [show c * f v = c / k v * dist (H o) (H (o + k v • v)) by
      rw [div_mul_eq_mul_div, mul_div_assoc]]
    have eq : q-p = (c / k v) • ((o + k v • v)-o) := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (hk v).ne', he]
    have ht := div_pos hc (hk v)
    refine le_antisymm (convex_chord_dist_le H hseg hcon hp (interior_subset hq)
      (interior_subset ho) (interior_subset (hkU v)) ht eq) ?_
    rw [← le_inv_mul_iff₀ ht]
    exact convex_chord_dist_le H hseg hcon ho (interior_subset (hkU v))
      (interior_subset hp) (interior_subset hq) (inv_pos.mpr ht)
      (by rw [eq, inv_smul_smul₀ ht.ne'])
  have hom (a : ℝ) (v : E) : f (a • v) = ‖a‖ * f v := by
    change dist _ _ / _ = _
    rw [div_eq_iff (hk _).ne', mul_comm _ (k _), ← mul_assoc]
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [dist_comm]
      exact rep (hkU _) ho (mul_pos (hk _) (norm_pos_iff.mpr ha.ne)) v
        (by rw [Real.norm_eq_abs, abs_of_neg ha, ← neg_sub, add_sub_cancel_left,
          mul_neg, neg_smul, mul_smul])
    · simp
    · exact rep ho (hkU _) (mul_pos (hk _) (norm_pos_iff.mpr ha.ne')) v
        (by rw [Real.norm_of_nonneg ha.le, add_sub_cancel_left, mul_smul])
  have fadd (v w : E) : f (v + w) ≤ f v + f w := by
    obtain ⟨t, ht, hv, hvw⟩ := (hpos.and ((shrink v).and (shrink (v+w)))).exists
    have hd := dist_triangle (H o) (H (o+t • v)) (H (o+t • (v+w)))
    rw [rep ho hvw ht (v+w) (by simp), rep ho hv ht v (by simp),
      rep hv hvw ht w (by rw [add_sub_add_left_eq_sub, smul_add, add_sub_cancel_left]),
      ← mul_add] at hd
    exact le_of_mul_le_mul_left hd ht
  refine ⟨Seminorm.of f fadd hom, fun p hp q hq => ?_⟩
  let chord (x : E) (t : ℝ) := (1-t) • x + t • o
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hlim (x : E) (hx : x ∈ C) : Tendsto (fun t ↦ H (chord x t)) (𝓝[>] 0) (𝓝 (H x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := hzero.mul_const (dist (H x) (H o))
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [hsmall] with t ht using
      (hseg x hx o (interior_subset ho) t ⟨ht.1.le, ht.2.le⟩).symm.trans (dist_comm _ _)
  rw [dist_comm]
  apply tendsto_nhds_unique ((hlim q hq).dist (hlim p hp))
  have hnorm := (hzero.const_sub 1).mul_const (f (p-q))
  rw [sub_zero, one_mul] at hnorm
  apply hnorm.congr'
  filter_upwards [hsmall] with t ht
  have hint (x : E) (hx : x ∈ C) : chord x t ∈ interior C :=
    hC.openSegment_self_interior_subset_interior hx ho
      ⟨1-t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel _ _, rfl⟩
  exact (rep (hint q hq) (hint p hp) (sub_pos.mpr ht.2) (p-q) (by
    unfold chord
    rw [add_sub_add_right_eq_sub, smul_sub])).symm

end

section -- SectorTriangle

/-! # The seminorm on the parameter triangle of a bounded sector -/

open Set

/-- Convex radius ranges give convex sector domains. -/
theorem convex_sectorDomain {D : Set ℝ} (hD : Convex ℝ D) : Convex ℝ (sectorDomain D) := by
  intro p hp q hq a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_⟩
  change (a*p.1+b*q.1)+(a*p.2+b*q.2) ∈ D
  rw [show (a*p.1+b*q.1)+(a*p.2+b*q.2) = a*(p.1+p.2)+b*(q.1+q.2) by
    rw [add_add_add_comm, ← mul_add, ← mul_add]]
  exact hD hp.2.2 hq.2.2 ha hb hab

/-- Every positive-radius sector triangle contains an open rectangle. -/
theorem sectorDomain_Icc_interior_nonempty {R : ℝ} (hR : 0 < R) :
    (interior (sectorDomain (Icc 0 R))).Nonempty := by
  let U := Ioo 0 (R/2) ×ˢ Ioo 0 (R/2)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hsub : U ⊆ sectorDomain (Icc 0 R) := by
    rintro p ⟨⟨hx,hx'⟩,hy,hy'⟩
    exact ⟨hx.le, hy.le, add_nonneg hx.le hy.le, (add_le_add hx'.le hy'.le).trans_eq
      (add_halves _)⟩
  obtain ⟨x, hx⟩ := exists_between (half_pos hR)
  exact ⟨(x,x), interior_maximal hsub hU ⟨hx,hx⟩⟩

variable {X : Type*} [MetricSpace X]

/-- Distances in the bounded sector, including its edges, are given by a single seminorm. -/
theorem sectorMap_triangle_seminorm (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {A B c R : ℝ} (hR : 0 < R)
    (ha : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ Icc 0 R, dist (a r) (b r) = c*r) :
    ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p ∈ sectorDomain (Icc 0 R), ∀ q ∈ sectorDomain (Icc 0 R),
      dist (sectorMap g a b p) (sectorMap g a b q) = N (p-q) := by
  let H := sectorMap g a b
  have hfrac {p q : ℝ × ℝ} (hp : p ∈ sectorDomain (Icc 0 R))
      (hq : q ∈ sectorDomain (Icc 0 R)) {t : ℝ} (ht : t ∈ Icc 0 1) :
      SectorFraction (H p) (H q) (H ((1-t) • p + t • q)) t := by
    change SectorFraction _ _ (sectorMap g a b _) _
    rw [sectorMap_affine g hB (convex_Icc _ _) ha hb hsep hp hq ht]
    exact sectorSegment_fraction g _ _ ht
  refine convex_seminorm_of_affine H ?_ ?_ (convex_sectorDomain (convex_Icc _ _))
    (sectorDomain_Icc_interior_nonempty hR)
  · exact fun _ hp _ hq _ ht ↦ (hfrac hp hq ht).1
  · intro z hz p hp q hq t ht
    simpa using hB _ _ _ _ _ _ t ht (hfrac hz hp ht) (hfrac hz hq ht)

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
