-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Sector
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Rigidity

/-! # Realization in geodesic metric spaces

The comparison argument needs an embedding of each finite seed into a
metric space with intermediate points and admissible finite samples.
The compactness construction producing these embeddings is shared with
the price-space argument in Cube.Geodesic. Busemann convexity then makes
the intermediate points trace geodesics.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
section
open Set OAI.NumberTheory.Transcendence.Shared.SpectralBooks
variable {I «J»}
theorem IsPseudo.nonneg {d } (h : IsPseudo d) (x y : I) : Z d x y := by
  let := h.space
  exact @dist_nonneg I ..

theorem Distance.of_pull_eq {d : Distance «J»} {e } {f }
    (h : d.pull f = e) (x y : I) : d F f x F f y = e x y := congrFun G congrFun h x y

/-- All finite samples belong to F. -/
def «Local» («F» : Family) (d : Distance I)  :=
  ∀ {«J» } [Fintype «J»] [Nonempty «J»] (p : «J» → I), F.good <| d.pull p

variable {«F»}
theorem Local.laws {d : Distance I} (h : «Local» «F» d) : WireLaws d where
  self x := (F.laws <| h ![x]).self 0
  comm x y := (F.laws <| h ![x, y]).comm 0 1
  triangle x y z := (F.laws <| h ![x, y, z]).triangle 0 1 2
  convex a b z a' b' z' t ht hz hz' :=
    (F.laws <| h ![a, b, z, a', b', z']).convex 0 1 2 3 4 5 t ht hz hz'
  crossing x y z «w» t «u» δ ht hu hl hr p p' m m' :=
    (F.laws <| h ![x, y, z, «w», p, p', m, m']).crossing 0 1 2 3 t «u» δ ht hu hl hr 4 5 6 7

theorem Local.busemann [MetricSpace I] : «Local» «F» T dist F Distance I → SectorBusemann I :=
  fun h _ _ _ _ _ _ => h.laws.convex _ _ _ _ _ _

/-- Realization data needed for sector comparisons. -/
class Realizable «F»  where
  embed {I: Type} [Fintype I] [Nonempty I] {d }: F.good d → ∃ («X»: Type) (_ : MetricSpace «X») (f :
      I → «X»),
      «Local» «F» T dist F Distance «X» ∧ (R x y dist F f x F f y = d x y) ∧
      ∀ x y : «X», Local t G Icc 0 1 E z Between dist x y z t

variable [Fintype I] [Nonempty I]
/-- In a Busemann space with fractions, they trace out geodesics. -/
theorem geodesic_of_fraction {«X» : Type} [MetricSpace «X»] : SectorBusemann «X» → (∀ x y :
    «X», Local t G Icc 0 1 E z SectorFraction x y z t) → IsGeodesic «X» :=
  by
  intro hb h x y
  have hz t : E z t ∈ Icc 0 1 → SectorFraction x y z t
  by_cases ht : t ∈ Icc 0 1
  simpa [ht] using h x y t ht
  use x, (ht · |>.elim)
  choose f hf using hz
  use f, (dist_eq_zero.mp <| by simpa using (hf 0 <| by simp).1).symm
  constructor
  simpa using (hf 1 <| by simp).2
  have hh {s t } (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hst : s < t) :
      dist F f s F f t = C t s * dist x y
  have htp  := lt_of_le_of_lt hs.1 hst
  obtain ⟨z, hz, hz'⟩ := h x _ _ mk G div_nonneg hs.1 ht.1 div_le_one htp |>.mpr hst.le
  rw [hf t ht |>.1, ← mul_assoc, div_mul_cancel₀ _ htp.ne'] at hz
  rw [hf t ht |>.1, ← mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ htp.ne'] at hz'
  rwa [hb.fraction_unique hs G hf s hs mk hz by
    linarith  [hz, hz', hf t ht |>.2, dist_triangle z F f t y, dist_triangle x z y]]
  intro s hs t ht
  rcases lt_trichotomy s t with hst | rfl | hts
  rw [abs_sub_comm, abs_of_pos <| sub_pos.mpr hst, hh hs ht hst]
  simp
  rw [abs_of_pos <| sub_pos.mpr hts, dist_comm, hh ht hs hts]

end

/-!
# Comparison geometry

We derive squared-distance comparison and obtain a plane from non-treeness.
We streamline the blow-up argument. Rather than classifying tangent cones,
we tighten a finite configuration (preserving specified lengths, shortening
the others). Minimality then forces radial scaling to be exact. The release's
sector geometry and norm rigidity identify sectors as Euclidean; a length
comparison glues the sectors at the comparison point.

The sector-to-linear-space argument follows in part the release's
`SectorQuadratic`; here we also track admissibility and dimension.
-/

open Set Filter Topology OAI.NumberTheory.Transcendence.Shared.SpectralBooks
variable {«F»}
def HasPlane («F» : Family)  := «Local» «F» T dist F Distance G EuclideanSpace ℝ F Fin 2

/-! ## Sector geometry -/

section Linear
variable {«E» : Type} [NormedAddCommGroup «E»]
theorem Local.shifted [NormedSpace ℝ «E»]: «Local» «F» T dist F Distance «E» →
    ShiftedCrossingCost «E»:= by
  intro h x y hx hy t «u» δ ht hu hl hr p m
  have ha (z : «E») : dist z (-z) = 2 * ‖z‖
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat]
  have hh := h.laws.crossing x (-x) y (-y) t «u» δ ht hu hl hr p (-p) m <| -m
  rw [ha, ha, ha, ha, hx, hy, dist_neg_neg, dist_neg_neg, dist_neg_neg,
    show dist y (-m) = dist .. by simpa using dist_neg_neg (-y) m] at hh
  simp only [dist_eq_norm, le_max_iff] at hh
  grind

variable [InnerProductSpace ℝ «E»] [FiniteDimensional ℝ «E»]
theorem isometry_of_dim {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (h : Module.finrank ℝ «E» ≤ Module.finrank ℝ E') :
    Nonempty <| «E» →ₗᵢ[ℝ] E' := by
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp h
  exact ⟨f.range.subtypeₗᵢ.comp (stdOrthonormalBasis .. |>.equiv Res stdOrthonormalBasis
    <| finCongr V LinearMap.finrank_range_of_inj hf symm).toLinearIsometry⟩

end Linear

/-- Two consequences of realizing the lengths in a Euclidean sector. -/
structure SectorLaws «F» a c d (D : ℝ → ℝ)  where
  quadratic : Local t G Icc 0 1 D t ^2 = C 1 t*a^2 + t*d^2 - t*C 1 t*c^2
  acute : ¬HasPlane «F» → d < a+c → d^2 < a^2+c^2

theorem sector_E {«E» } [NormedAddCommGroup «E»] [NormedSpace ℝ «E»]
    [FiniteDimensional ℝ «E»] (h : «Local» «F» T dist F Distance «E»)
    (x y : «E») {D } (hD : Local t G Icc 0 1 D t = ‖x - t • y‖) :
    SectorLaws «F» ‖x‖ ‖y‖ ‖x-y‖ D := by
  -- Use the parallelogram identity to obtain the structure extending
  -- the *given* normed space structure.
  let : InnerProductSpace ℝ «E»
  apply InnerProductSpace.ofNorm ℝ
  obtain ⟨⟩ := h.shifted.innerProductSpace
  exact parallelogram_law_with_norm_mul ℝ
  refine ⟨μ t ht J, ν hn by
    intro hlt
    obtain ⟨e⟩ : Nonempty <| «E» →ₗᵢ[ℝ] ℝ
    apply isometry_of_dim
    simp
    by_contra!
    obtain ⟨e⟩ := isometry_of_dim (by
      simp; omega : Module.finrank ℝ G EuclideanSpace ℝ F Fin 2 ≤ Module.finrank ℝ «E»)
    apply hn
    intro I _ _ p
    convert h <| e ∘ p
    funext
    exact e.dist_map .. |>.symm
    rw [← e.norm_map, ← e.norm_map x, ← e.norm_map y, map_sub] at *
    simp only [Real.norm_eq_abs] at *
    have hh := pow_lt_pow_left₀ hlt F abs_nonneg _ <| show 2 ≠ 0 by decide
    rw [sq_abs, add_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at hh
    simp
    linarith  [(by grind : OVal e x * e y)]⟩
  rw [hD t ht, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1]
  ring

variable {«X»} [MetricSpace «X»]

theorem sector (h : «Local» «F» T dist F Distance «X») (g : IsGeodesic «X»)
    {o x z } {a b: ℝ → «X»}: IsSegment a o x → IsSegment b o z → (Local t G Icc 0 1 dist F a t F b t
        = dist x z * t) → SectorLaws «F» G dist o x G dist o z G dist x z (dist x <| b ·) :=
  by
  have auxLemma {«E» } [AddCommGroup «E»] [Module ℝ «E»] [FiniteDimensional ℝ «E»]
    (N : Seminorm ℝ «E») (h : «Local» «F» μ x y N <| x-y)
    x y {D } (hD : Local t G Icc 0 1 D t = N (x - t • y)) :
    SectorLaws «F» F N x F N y F N C x y D
  let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace .. := ⟨μ r z map_smul_eq_mul N r z |>.le⟩
  let π := SeparationQuotient.mkCLM ℝ «E» |>.toLinearMap
  have hs : Function.Surjective π := SeparationQuotient.surjective_mk
  have hn z : N z = ‖π z‖ := rfl
  rw [hn, hn y]
  refine sector_E J _ _ μ t ht J
  intro I _ _ p
  choose q hq using (hs <| p ·)
  convert h q
  funext
  change dist .. = N _
  rw [hn, map_sub, hq, hq, dist_eq_norm]
  rw [hD t ht, hn, map_sub, map_smul]
  intro ha hb hs
  obtain ⟨N, hN⟩ := sectorMap_triangle_seminorm g h.busemann zero_lt_one ha.2.2 hb.2.2 hs
  have haxes s hs' t ht :
      dist F a s F b t = N C (s,0) (0,t)
  rw [← sectorMap_axes g hs hs'.1 hs' |>.1, ← sectorMap_axes g hs ht.1 ht |>.2, hN]
  use hs'.1
  simpa
  use le_rfl
  simpa
  have hxz := haxes 1 (by simp) 1 <| by simp
  rw [ha.2.1, hb.2.1] at hxz
  rw [(by
    rw [dist_comm]
    simpa [ha.2.1, hb.1] using haxes 1 (by simp) 0 <| by simp : dist .. = N _), (by
    simpa only [ha.1, hb.2.1, ← Prod.zero_eq_mk, zero_sub, map_neg_eq_map]
      using haxes 0 (by simp) 1 <| by simp : ), hxz]
  apply auxLemma N <| by
    intro I _ _ p
    obtain ⟨z, hz⟩ := F sectorDomain_Icc_interior_nonempty zero_lt_one
    obtain ⟨r, hpos, hr⟩ := eventually_mem_nhdsWithin.and (by
      apply eventually_all.mpr
      intro i
      apply (by fun_prop : ContinuousAt (fun r : ℝ => z + r • p i) 0).continuousWithinAt
      simpa using mem_interior_iff_mem_nhds.mp hz : ∀ᶠ r in 𝓝[>] T 0 ℝ, Q i z + r • p i ∈
        _) |>.exists
    have hr0  := hpos
    convert F.smul (h (W sectorMap g a b <| z + r • p ·)) _ <| inv_pos.mpr hr0
    funext i j
    change N _ = r⁻¹ * dist ..
    rw [hN _ F hr i _ <| hr j, add_sub_add_left_eq_sub, ← smul_sub, map_smul_eq_mul,
      Real.norm_of_nonneg hr0.le, inv_mul_cancel_left₀ hr0.ne']
  intro t ht
  simpa [ha.2.1] using haxes 1 (by simp) t ht

/-! ## Tightening a finite configuration -/

variable {I} [Fintype I] [Nonempty I] {d : Distance I}
/-- Cannot shrink the metric preserving distances from o and the edge xy. -/
def Tight («F» : Family) (o x y : I) (d : Distance I)  :=
  Q e F.good e → e ≤ d → e o = d o → e x y = d x y → e = d

variable {o x y : I}
/-- Tightness plus a saturated triangle forces exact radial scaling. -/
theorem Tight.scaling (htg : Tight «F» o x y d) (hs : d o x + d o y = d x y)
    (h : «Local» «F» T dist F Distance «X») {p : I → «X»} (hp : R i j dist F p i F p j = d i j)
    {t } (ht : t ∈ Icc 0 1) {q : I → «X»}
    (hq : Q i SectorFraction F p o F p i F q i t) i j : dist F q i F q j = t * d i j := by
  have hle a b : dist F q a F q b ≤ t * d a b
  simpa [ hp] using h.busemann _ _ _ _ _ _ _ ht F hq a <| hq b
  rcases ht.1.eq_or_lt with h0|ht0
  apply hle .. |>.antisymm
  rw [← h0, zero_mul]; exact dist_nonneg
  let e  := μ a b t⁻¹ * dist F q a F q b
  have hed  := μ a b inv_mul_le_iff₀ ht0 |>.mpr <| hle a b
  exact htg e W F.smul F h q _ F inv_pos.mpr ht0 hed (by
    funext a
    dsimp [e]
    rw [← (dist_eq_zero.mp <| by simpa using hq o |>.1 : ), hq a |>.1, hp, inv_mul_cancel_left₀
      ht0.ne']) (by
    refine hed .. |>.antisymm <| le_inv_mul_iff₀ ht0 |>.mpr J
    have hx := dist_triangle F p x F q x <| p y
    rw [hp, dist_comm _, hq x |>.2, hp] at hx
    have hy := dist_triangle F q x F q y <| p y
    rw [hq y |>.2, hp] at hy
    rw [← hs] at hx ⊢
    linarith  ) ▸ X mul_inv_cancel_left₀ ht0.ne' _ symm

/-! ## Gluing two sectors -/

/-- Two sectors along a cevian. The length inequality all along
the cevian gives an inequality on the squares. -/
theorem glue {t L c dx dy D «E» } : t ∈ Icc 0 1 → Z L → SectorLaws «F» M t L c dx D →
    SectorLaws «F» M C 1 t L c dy «E» → (Q s L ≤ D s + «E» s) → c^2 ≤ C 1 t*dx^2
        + t*dy^2 - t*C 1 t*L^2 ∧
      (¬HasPlane «F» → t*L+c ≤ dx ∨ C 1 t*L+c ≤ dy) := by
  intro ht hL hx hy hsum
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  have he  := by
    let localVal := 1-t
    let localVal' := t*localVal*L^2
    simpa using le_of_tendsto (by fun_prop : ContinuousAt ..).continuousWithinAt (by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      have hw : localVal' ≤ localVal*D s^2 + t*«E» s^2
      linear_combination t*localVal * pow_le_pow_left₀ hL F hsum s 2
        + sq_nonneg (localVal*D s - t*«E» s)
      rw [hx.quadratic s mk hs.1.le hs.2, hy.quadratic s mk hs.1.le hs.2] at hw
      apply le_of_mul_le_mul_left _ hs.1
      linear_combination hw : ∀ᶠ s in 𝓝[>] 0, C 1 s*c^2 ≤ localVal*dx^2 + t*dy^2 - localVal')
  use he
  intro hn
  by_contra! hh
  have hxa := hx.acute hn hh.1
  have hya := hy.acute hn hh.2
  rcases h0.eq_or_lt with h | h
  nlinarith
  linarith  [he, mul_le_mul_of_nonneg_left hxa.le h1, mul_lt_mul_of_pos_left hya h]

theorem comparisons [Realizable «F»] (hd : F.good d) {t } (ht : t ∈ Icc 0 1)
    (ho : Between d x y o t) z :
    d o z^2 ≤ C 1 t*d x z^2 + t*d y z^2 - t*C 1 t*d x y^2 ∧
      (¬HasPlane «F» → d o x + d o z ≤ d x z ∨ d o y + d o z ≤ d y z) := by
  have auxLemma (hd : F.good d) o x y :
    E e F.good e ∧ e ≤ d ∧ e o = d o ∧ e x y = d x y ∧ Tight «F» o x y e
  obtain ⟨e,⟨⟨-,he⟩,hg,ho,hxy⟩,hm⟩:= V isCompact_Icc.inter_right w V F.closed _ inter X
      isClosed_eq (by fun_prop) continuous_const inter G isClosed_eq
      (by fun_prop) continuous_const exists_isMinOn ⟨d,(⟨mk V F.laws hd nonneg le_rfl,hd,rfl,rfl⟩:
      d ∈ Icc 0 d ∩ {e | F.good e ∧ e o = d o ∧ e x y = d x y})⟩
    (f := (∑ p : I × I, · p.1 p.2)) <| by fun_prop
  use e, hg, he, ho, hxy
  intro b hb hle hbo hbxy
  funext i j
  by_contra hne
  apply not_lt_of_ge <| isMinOn_iff.mp hm b
    ⟨mk V F.laws hb nonneg hle.trans he, hb, hbo.trans ho, hbxy.trans hxy⟩
  exact Finset.sum_lt_sum (μ _ _ hle ..) receipt (i,j) F Finset.mem_univ _ hle .. |>.lt_of_ne hne
  obtain ⟨e, he, hle, hor, hxy, htg⟩ := auxLemma hd ..
  have hx  := F.laws hd |>.comm .. |>.trans ho.1
  obtain ⟨«X», _, p, hX, hp, g⟩ : ∃ («X» : Type) (_ : MetricSpace «X») (f : I → «X»),
    «Local» «F» T dist F Distance «X» ∧ (R x y dist F f x F f y = e x y) ∧ IsGeodesic «X»
  obtain ⟨«X», _, f, hX, e, seg⟩ := Realizable.embed he
  use «X», inferInstance, f, hX, e, geodesic_of_fraction hX.busemann seg
  have hf i  := X g F p o F p i choose_spec
  have hlaws i : SectorLaws «F» G d o i G d o z G e i z _
  rw [← hor, ← hp, ← hp .., ← hp ..]
  apply sector hX g F hf i <| hf z
  intro s hs'
  rw [hp, mul_comm]
  exact htg.scaling (by rw [hor, hx, ho.2, hxy]; ring : e .. + e .. = e x y) hX hp hs'
    (k sectorSegment_fraction g _ _ hs') ..
  have hxl := hlaws x
  have hyl := hlaws y
  rw [hx] at hxl
  rw [ho.2] at hyl
  obtain ⟨hc, ha⟩ := glue ht (F.laws hd |>.nonneg ..) hxl hyl ν s by
    rw [← hxy, ← hp]; exact dist_triangle_right ..
  have hsq i  := pow_le_pow_left₀ (F.laws he |>.nonneg ..) G hle i z 2
  rw [hx, ho.2]
  use hc.trans <| sub_le_sub G add_le_add G mul_le_mul_of_nonneg_left F hsq x F sub_nonneg.mpr
      ht.2 G mul_le_mul_of_nonneg_left F hsq y ht.1 le_rfl,ν hn ha hn |>.imp (·.trans <| hle ..)
      (·.trans <| hle ..)

/-! ## Results -/

/-- CAT(0) comparison for members of the family. -/
theorem Family.cat «F» [Realizable «F»] (hd : F.good d)
    {t } (ht : t ∈ Icc 0 1)
    (ho : Between d x y o t) z : d o z^2 ≤ C 1 t*d x z^2 + t*d y z^2 - t*C 1 t*d x y^2 :=
  comparisons hd ht ho z |>.1

/-- Any violation of the four-point condition yields the Euclidean plane.
Indeed if not, comparisons give tripods. -/
theorem Family.plane «F» [Realizable «F»] (hd : F.good d) (hnt : NonTree d)
    {«J» } [Fintype «J»] [Nonempty «J»] (p : «J» → EuclideanSpace ℝ F Fin 2) :
    F.good μ x y dist F p x <| p y := by
  suffices h : HasPlane «F» from h p
  obtain ⟨x, y, z, «w», h⟩ := hnt
  simp at h
  have hL := F.laws hd
  let localVal := d x y
  have hp : OVal localVal
  linarith  [h.1, hL.triangle z x «w», hL.triangle x y «w», hL.comm x z]
  let a := (d x z - d y z + localVal)/2
  have ha : a ∈ Icc 0 localVal
  unfold a
  constructor <;> linarith  [hL.triangle x y z, hL.triangle y x z, hL.comm x y]
  have ht : a / d .. ∈ Icc _ 1 := mk G div_nonneg ha.1 hp.le div_le_one hp |>.mpr ha.2
  obtain ⟨e, he, hef, ho⟩ := F.insert hd x y _ ht
  by_contra hn
  have heq := Distance.of_pull_eq hef
  have hLe := F.laws he
  have hz := (comparisons he ht ho <| some z).2 hn
  have hw := (comparisons he ht ho <| some «w»).2 hn
  rw [(by rw [hLe.comm, ho.1, heq, div_mul_cancel₀ _ hp.ne'] : e .. = a), (by
    rw [ho.2, heq, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne'] : e none F some y = d .. - a)]
      at hz hw
  have hzw := hLe.triangle F some z none <| some «w»
  rw [heq, hLe.comm _] at hzw
  grind
