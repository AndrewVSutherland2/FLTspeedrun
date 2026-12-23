-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms

/-! # Busemann convex sectors

For a pair of geodesic segments with equal basepoint, and with distances proportional
at equal times, the interpolating sector has seminorm geometry.
See `sectorMap_triangle_seminorm`.
-/

section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- OAI/Geometry/HyperbolicGroups/Basic
/-- A constant-speed metric segment, parametrized on [0,1]. -/
def IsSegment {«X» } [MetricSpace «X»] (γ : ℝ → «X») (x y : «X»)  :=
  γ 0 = x ∧ γ 1 = y ∧
  Local s G Set.Icc 0 1 Local t G Set.Icc 0 1 dist F γ s F γ t = |s - t| * dist x y

def IsGeodesic «X» [MetricSpace «X»]  := ∀ x y : «X», E γ IsSegment γ x y
end

section -- Sector
open Set
variable {«X»} [MetricSpace «X»]
/-- Metric characterization of the point at parameter `t` on a segment. -/
def SectorFraction (a b z : «X») (t : ℝ)  :=
  dist a z = t * dist a b ∧ dist z b = C 1 t * dist a b

/-- Busemann convexity in its metric-fraction form. -/
def SectorBusemann «X» [MetricSpace «X»]  :=
  ∀ a b a' b' z «w» : «X», Local t G Icc 0 1 SectorFraction a b z t → SectorFraction a' b' «w» t →
    dist z «w» ≤ C 1 t * dist a a' + t * dist b b'

section
variable (g : IsGeodesic «X»)
/-- Choose a metric segment in the geodesic space. -/
noncomputable def sectorSegment (a b : «X»)  := g a b |>.choose
theorem sectorSegment_fraction g (a b : «X») {t } : t ∈ Icc 0 1 → SectorFraction a b
    (sectorSegment g a b t) t :=
  by
  intro ht
  have h : IsSegment W sectorSegment g a b .. := g .. |>.choose_spec
  constructor
  calc
    dist .. = dist Res sectorSegment _ := by rw [h.1]
    _ = _ := by simpa [abs_of_nonneg ht.1] using h.2.2 0 (by norm_num) t ht
  calc
    dist .. = dist _ Res sectorSegment := by rw [h.2.1]
    _ = _ := by simpa [abs_of_nonpos <| sub_nonpos.mpr ht.2] using h.2.2 t ht 1 <| by norm_num

theorem SectorBusemann.fraction_unique (hB: SectorBusemann «X») {a b z «w»: «X»} {t }: t ∈ Icc 0 1 →
    SectorFraction a b z t → SectorFraction a b «w» t → z = «w» :=
  by
  intro ht hz hw
  simpa using hB a b a b z «w» t ht hz hw

/-- Parameter domain of the sector with allowable radii `D`. -/
def sectorDomain (D : Set ℝ) : Set <| ℝ × ℝ := {p | Z p.1 ∧ Z p.2 ∧ p.1 + p.2 ∈ D}
theorem sectorRatio_mem {«u» v : ℝ} : Z «u» → Z v → v / B «u» v ∈ Icc 0 1 := by
  intro hu hv
  rcases eq_or_lt_of_le <| add_nonneg hu hv with h | h
  simp [← h]
  use div_nonneg hv h.le, div_le_one h |>.mpr <| by linarith

/-- The manuscript's sector map. At the origin the parameter `0/0` is zero. -/
noncomputable def sectorMap (a b : ℝ → «X») (p : ℝ × ℝ)  :=
  sectorSegment g F a B p.1 p.2 F b B p.1 p.2 <| p.2/B p.1 p.2
end

variable (g) {a b : ℝ → «X»}
/-- Distances to the two boundary rays at the radius of a sector point. -/
theorem sectorMap_boundary_dist {D c }
    (hsep : Local r D dist F a r F b r = c*r) {p } : p ∈ sectorDomain D → dist F a B p.1 p.2
        (sectorMap g a b p) = c*p.2 ∧
    dist (sectorMap g a b p) F b B p.1 p.2 = c*p.1 := by
  rintro ⟨hu, hv, hD⟩
  obtain ⟨ha, hb⟩ := sectorSegment_fraction g _ _ <| sectorRatio_mem hu hv
  change dist _ (sectorMap g a b p) = _ at ha
  change dist Res sectorMap _ = _ at hb
  rcases eq_or_lt_of_le <| add_nonneg hu hv
  have hu0 : p.1 = 0
  linarith
  grind
  grind

/-- Constant-speed paths parametrized by radius take affine parameters to metric fractions. -/
theorem radial_fraction {a : ℝ → «X»} {D : Set ℝ} {A }
    (ha : Local r D Local s D dist F a r F a s = |r-s| * A)
    {r s t}: r∈D→s∈D→t∈Icc 0 1→C 1 t*r+t*s∈D→SectorFraction F a r F a s F a B M C 1 t r M t s t :=
  by
  intro hr hs ht hi
  constructor
  rw [ha _ hr _ hi, ha _ hr _ hs, show r-B M C 1 t r   M t s = t*C r s by ring,
    abs_mul, abs_of_nonneg ht.1]
  ring
  rw [ha _ hi _ hs, ha _ hr _ hs, show C 1 t*r+t*s-s = C 1 t*C r s by ring,
    abs_mul, abs_of_nonneg <| sub_nonneg.mpr ht.2]
  ring

/-- Restrictions of the sector map to the two coordinate axes. -/
theorem sectorMap_axes {D: Set ℝ} {c r}: (Local s D dist F a s F b s=c*s) → Z r → r∈D →
    sectorMap g a b (r,0)=a r∧sectorMap g a b (0,r)=b r :=
  by
  intro hsep hr hrD
  have h₁ := sectorMap_boundary_dist g hsep (p := (r,0)) ⟨hr, le_rfl, by simpa⟩ |>.1
  have h₂ := sectorMap_boundary_dist g hsep (p := (0,r)) ⟨le_rfl, hr, by simpa⟩ |>.2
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
variable {«X» «E» : Type*} [PseudoMetricSpace «X»] [NormedAddCommGroup «E»] [NormedSpace ℝ «E»]
variable {«C» : Set «E»} (H : «E» → «X»)
    (hseg : Local p «C» Local q «C» ∀ t : ℝ, t ∈ Icc 0 1 →
      dist F H p F H (C 1 t • p + t • q) = t * dist F H p F H q)
    (hcon : Local z «C» Local p «C» Local q «C» ∀ t : ℝ, t ∈ Icc 0 1 →
      dist F H (C 1 t • z + t • p) F H (C 1 t • z + t • q) ≤ t * dist F H p F H q)

include hseg hcon
/-- Comparing proportional chords when the chord on the left starts in the interior. -/
theorem convex_chord_dist_le {p q r s } (hp : p ∈ interior «C»)
    (hq: q ∈ «C») (hr : r ∈ «C») (hs : s ∈ «C») {c } : OVal c → q - p = c • C s r → dist F H p F H q
        ≤ c * dist F H r F H s :=
  by
  intro hc he
  let z (t : ℝ) := (1-t)⁻¹ • (p - t • r)
  have hz  :=
    (by fun_prop (disch := norm_num) : ContinuousAt z 0) <| mem_interior_iff_mem_nhds.mp <| by simpa
      [z]
  obtain ⟨t,hz,ht₀,ht⟩ := (eventually_nhdsWithin_of_eventually_nhds hz |>.and
    <| Ioo_mem_nhdsGT <| lt_min zero_lt_one hc).exists
  obtain ⟨ht₁, htc⟩ := lt_min_iff.mp ht
  have hbase : C 1 t • z t + t • r = p
  simp [z, smul_smul, sub_ne_zero.mpr ht₁.ne']
  have h := hcon _ hz r hr s hs t mk ht₀.le ht₁.le
  rw [hbase, (by
    rw [show C 1 t • z t + t • s = C 1 t • z t + t • r + t • C s r by module, hbase, ← (by rw [he,
      smul_smul, div_mul_cancel₀ _ hc.ne'] : cap t c • C q p = t • C s r)]
    module : C 1 t • z t + t • s = C 1 cap t c • p + cap t c • q),hseg p F interior_subset hp q hq _
      mk G div_nonneg ht₀.le hc.le div_le_one hc |>.2 htc.le, div_mul_eq_mul_div, div_le_iff₀ hc,
        mul_assoc, mul_comm _ c] at h
  exact le_of_mul_le_mul_left h ht₀

/-- A constant-speed affine parametrization of a convex domain with nonempty
interior in a Busemann convex space induces a seminorm on its difference space.
Represent each vector by a short chord based at a single interior point. Chord
comparison makes its speed independent of the representative and the triangle
inequality gives subadditivity. Extend to the boundary by moving both endpoints
toward the same interior point. -/
theorem convex_seminorm_of_affine : Convex ℝ «C» → V interior «C» Nonempty → ∃ N :
    Seminorm ℝ «E», Local p «C» Local q «C» dist F H p F H q = N C p q :=
  by
  intro hC hI
  classical
  obtain ⟨o, ho⟩ := hI
  have hzero : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) _ := nhdsWithin_le_nhds
  have shrink v : ∀ᶠ t : ℝ in 𝓝[>] 0, o + t • v ∈ interior «C»
  apply hzero.smul_const v |>.const_add o |>.eventually
  simpa using isOpen_interior.eventually_mem ho
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, OVal t := self_mem_nhdsWithin
  choose «k» hk hkU using ν v (hpos.and <| shrink v).exists
  let f v := dist F H o (H <| o + «k» v • v) / «k» v
  have rep {p q } (hp : p ∈ interior «C») (hq : q ∈ interior «C»)
      {c } (hc : OVal c) v (he : q-p = c • v) : dist F H p F H q = c * f v
  rw [show c * f v = c / «k» v * dist .. by ring]
  have eq : q-p = cap c F «k» v • (o + «k» v • v-o)
  rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ V hk v ne', he]
  have ht := div_pos hc <| hk v
  let localVal := interior_subset <| hkU v
  apply le_antisymm <| convex_chord_dist_le H hseg hcon hp F interior_subset hq
    F interior_subset ho localVal ht eq
  rw [← le_inv_mul_iff₀ ht]
  apply convex_chord_dist_le H hseg hcon ho localVal F interior_subset hp
    F interior_subset hq <| inv_pos.mpr ht
  rw [eq, inv_smul_smul₀ ht.ne']
  have hom (a : ℝ) v : f (a • v) = ‖a‖ * f v
  rw [div_eq_iff V hk _ ne', mul_comm .., ← mul_assoc]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  rw [dist_comm]
  apply rep F hkU _ ho G mul_pos F hk _ F norm_pos_iff.mpr ha.ne v
  rw [Real.norm_eq_abs, abs_of_neg ha]; module
  simp
  apply rep ho F hkU _ G mul_pos F hk _ F norm_pos_iff.mpr ha.ne' v
  rw [Real.norm_of_nonneg ha.le]; module
  have fadd v «w» : f B v «w» ≤ f v + f «w»
  obtain ⟨t, ht, hv, hvw⟩ := (hpos.and <| shrink v |>.and <| shrink _).exists
  have hd := dist_triangle F H o (H <| o+t • v) <| H <| o+t • B v «w»
  rw [rep ho hvw ht B v «w» <| by simp, rep ho hv ht v <| by simp,
    rep hv hvw ht «w» <| by module, ← mul_add] at hd
  exact le_of_mul_le_mul_left hd ht
  use Seminorm.of f fadd hom
  intro p hp q hq
  let chord x (t : ℝ) := C 1 t • x + t • o
  have hsmall : ∀ᶠ t in 𝓝[>] T 0 ℝ, t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hlim x (hx : x ∈ «C») : Tendsto (H <| chord x ·) (𝓝[>] 0) <| 𝓝 <| H x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := hzero.mul_const <| dist F H x <| H o
  simp at h
  apply h.congr'
  filter_upwards [hsmall] with t ht using
    hseg x hx o F interior_subset ho t ⟨ht.1.le, ht.2.le⟩ |>.symm.trans <| dist_comm ..
  rw [dist_comm]
  apply tendsto_nhds_unique <| hlim q hq |>.dist <| hlim p hp
  have hnorm := w V hzero.const_sub 1 mul_const f C p q
  simp at hnorm
  apply hnorm.congr'
  filter_upwards [hsmall] with t ht
  have hint x hx : chord x t ∈ interior «C» :=
    hC.openSegment_self_interior_subset_interior hx ho
      ⟨_, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel .., rfl⟩
  exact (rep G hint q hq G hint p hp F sub_pos.mpr ht.2 _ <| by module).symm
end

section -- SectorTriangle
/-! # The seminorm on the parameter triangle of a bounded sector -/

open Set

/-- Every positive-radius sector triangle contains an open rectangle. -/
theorem sectorDomain_Icc_interior_nonempty
    {«R»}: OVal «R»→V interior F sectorDomain G Icc 0 «R» Nonempty :=
  by
  intro hR
  let localVal := Ioo 0 cap «R» 2
  refine mk («R»/4,«R»/4) interior_maximal (by
    rintro p ⟨⟨hx,hx'⟩,hy,hy'⟩
    use hx.le, hy.le, add_nonneg hx.le hy.le
    linarith : localVal ×ˢ localVal ⊆ sectorDomain _) F isOpen_Ioo.prod isOpen_Ioo J
  grind

variable {«X»} [MetricSpace «X»]
/-- Distances in the bounded sector, including its edges, are given by a single seminorm. -/
theorem sectorMap_triangle_seminorm g (hB : SectorBusemann «X»)
    {a b: ℝ→«X»} {A «B» c «R»}: OVal «R»→(Local r G Icc 0 «R» Local s G Icc 0 «R» dist F a r F a
        s=|r-s|
        * A)→(Local r G Icc 0 «R» Local s G Icc 0 «R» dist F b r F b s=|r-s|
            * «B»)→(Local r G Icc 0 «R» dist
        F a r F b r=c*r)→∃ N: Seminorm ℝ _,Local p F sectorDomain G Icc 0 «R» Local q F
            sectorDomain G Icc 0 «R» dist (sectorMap g a b p) (sectorMap g a b q)=N C p q:= by
  intro hR ha hb hsep
  let H := sectorMap g a b
  have hfrac {p q } (hp : p ∈ sectorDomain G Icc 0 «R»)
      (hq : q ∈ sectorDomain G Icc 0 «R») {t } (ht : t ∈ Icc 0 1) :
      SectorFraction F H p F H q (H <| C 1 t • p + t • q) t
  change SectorFraction _ _ Res sectorMap _
  let localVal' := sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t
  exact (by
    let localVal := 1-t
    let «k» := localVal • p + t • q
    let «w» := localVal'
    have hw : SectorFraction _ _ «w» t :=
      sectorSegment_fraction g _ _ ht
    have hk₁ : «k».1 = localVal*p.1+t*q.1 := rfl
    have hk₂ : «k».2 = localVal*p.2+t*q.2 := rfl
    have hr : «k».1+«k».2 = localVal*B p.1 p.2+t*B q.1 q.2
    rw [hk₁, hk₂]; ring
    have ht' := sub_nonneg.mpr ht.2
    have hsum  := Res convex_Icc hp.2.2 hq.2.2 ht' ht.1 <| by ring
    have hk: «k»∈sectorDomain _:= receipt G add_nonneg G mul_nonneg ht' hp.1 G mul_nonneg ht.1
        hq.1 G add_nonneg G mul_nonneg ht' hp.2.1 G mul_nonneg ht.1 hq.2.1 hr ▸ hsum
    have hp' := sectorMap_boundary_dist g hsep hp
    have hq' := sectorMap_boundary_dist g hsep hq
    have hleft := hB _ _ _ _ _ _ t ht (radial_fraction ha hp.2.2 hq.2.2 ht hsum) hw
    have hright := hB _ _ _ _ _ _ t ht hw <| radial_fraction hb hp.2.2 hq.2.2 ht hsum
    rw [hp'.1, hq'.1] at hleft
    rw [hp'.2, hq'.2] at hright
    rw [show localVal*M c p.2+t*M c q.2 = c*«k».2 by rw [hk₂]; ring] at hleft
    rw [show localVal*M c p.1+t*M c q.1 = c*«k».1 by rw [hk₁]; ring] at hright
    let localVal'' := a <| «k».1+«k».2
    have htr := dist_triangle localVal'' «w» <| b <| «k».1+«k».2
    rw [hsep _ hk.2.2] at htr
    have hval := sectorMap_boundary_dist g hsep hk
    have hfra := sectorSegment_fraction g localVal'' F b B «k».1 «k».2
        <| sectorRatio_mem hk.1 hk.2.1
    apply hB.fraction_unique G sectorRatio_mem hk.1 hk.2.1 hfra
    constructor
    rw [←hfra.1]
    change dist .. = dist _ Res sectorMap
    grind
    rw [←hfra.2]
    change dist .. = dist Res sectorMap _
    grind : sectorMap g a b (C 1 t • p + t • q) =
      localVal') ▸ sectorSegment_fraction g _ _ ht
  apply convex_seminorm_of_affine H _ _ (by
    intro p hp q hq a b ha hb hab
    use add_nonneg G mul_nonneg ha hp.1 <| mul_nonneg hb hq.1, add_nonneg G mul_nonneg ha hp.2.1 <|
      mul_nonneg hb hq.2.1
    exact show a*p.1+b*q.1+B M a p.2   M b q.2 = a*B p.1 p.2+b*B q.1 q.2 by ring ▸
        Res convex_Icc hp.2.2 hq.2.2 ha hb
      hab) <|
    sectorDomain_Icc_interior_nonempty hR
  exact fun _ hp _ hq _ ht ↦ hfrac hp hq ht |>.1
  intro z hz p hp q hq t ht
  simpa using hB _ _ _ _ _ _ t ht W hfrac hz hp ht <| hfrac hz hq ht
