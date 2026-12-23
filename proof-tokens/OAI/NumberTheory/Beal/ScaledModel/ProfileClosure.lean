-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.SectorTap.Basic
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ} (L : ScaledModel v κ)
/-- The value `x` realizes profile `f` in world `W` across cut `c` at floor zero.
It is typed on the input sector and admits a tap at zero. -/
structure RealizesProfile («W» : World L.series) (c : Cut) f
    x  where
  typed : W.Typed c.I x
  floor : W.At 0 x
  has : W.Has (L.view c Shape.id 0 f) μ j ω L.glob j <| x j ω
end OAI.NumberTheory.Beal.ScaledModel

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ} (L : ScaledModel v κ)
open Filter
namespace ScaledModel.RealizesProfile
variable {L} {«W» : World L.series} {c : Cut}
variable {x y f g}
theorem congr (hx : L.RealizesProfile «W» c f x) (h : tail j L.U x j = y j) :
    L.RealizesProfile «W» c f y :=
  receipt F hx.typed.congr h F hx.floor.congr h hx.has.congr <| h.mono μ _ hj by grind

theorem const (a : L.ι → 𝓞 K) : L.RealizesProfile «W» c f μ j _ a j :=
  receipt Res W.typed_const Res W.at_const W.has_const ..
@[simp] theorem zero : L.RealizesProfile «W» c f 0 := const _
section
variable (hx : L.RealizesProfile «W» c f x)
include hx
theorem add (hy : L.RealizesProfile «W» c f y) :
    L.RealizesProfile «W» c f <| x+y :=
  by
  use hx.typed.add hy.typed, hx.floor.add hy.floor
  simpa   using! hx.has.add hy.has

theorem neg : L.RealizesProfile «W» c f <| -x :=
  .«mk» hx.typed.neg hx.floor.neg <| by simpa   using! hx.has.neg

theorem sub (hy : L.RealizesProfile «W» c f y) :
    L.RealizesProfile «W» c f <| x-y := sub_eq_add_neg x y ▸ hx.add hy.neg
end
theorem sum {ι s } {x : ι → W.Val _} : (Local i s L.RealizesProfile «W» c f <| x i) →
    L.RealizesProfile «W» c f (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (μ _ _ RealizesProfile.add) zero

variable [WindowLaws L]
section
variable (hx : L.RealizesProfile «W» c f x) (hf : Radial 0 f)
include hx hf in
theorem mono (hg : Radial 0 g)
    (h : Q r OVal r → g r ≤ f r) : L.RealizesProfile «W» c g x :=
  .«mk» hx.typed hx.floor <| hx.has.mono <| view_mono hg hf h

/-- An exact sector tap gives a window through that height. -/
theorem of_exact {d } : W.HasTapMod c d 0 x → Radial 0 f → (Q r OVal r → f r ≤ max 0 d) →
    L.RealizesProfile «W» c f x :=
  by
  intro hx hf h
  use hx.typed, hx.floor, World.Has.mono J <| view_le_mask hf h
  simp
  apply (by
    rcases le_total 0 d
    grind
    apply World.hasTapMod_of_nonpos hx.typed hx.floor
    grind : W.HasTapMod c _ 0 x).send (L.glob · |>.toAddMonoidHom)
  simp

theorem up_of_exact {d } (hx : W.HasTapMod c d 0 x) (D : Band) :
    L.RealizesProfile «W» c G D.up 0 d x := by
  apply of_exact hx (D.window_up ..).toRadial
  intro r _
  by_cases h : r ∈ D
  rw [D.up_of_mem _ _ h]
  exact D.up_of_notMem _ _ h |>.le.trans <| le_max_left ..

include hx hf in
theorem smul (a : 𝓞 K) :
    L.RealizesProfile «W» c f <| a • x := by
  use hx.typed.map μ _ z a*z, hx.floor.map μ _ z a*z
  simpa   using has_view_const_mul hf _ hx.has

/-- Change of scalar, exact including descent. -/
theorem smul_iff (hf : Radial 0 f) {a : 𝓞 K} (ha : a ≠ 0) :
    L.RealizesProfile «W» c f (a • x) ↔
      L.RealizesProfile «W» c (ν r max 0 <| f r - κ * -Real.log F v.abv a / r) x := by
  constructor
  rintro ⟨tx, fx, px⟩
  have e : tail j L.U R i «k» a • x j i = a • x j «k» → x j i = x j «k»
  simp_all
  have t := tx.of_factors e
  have «u» := fx.of_factors e
  use t
  rw [← view_pull_scale hf <| L.val_glob ha, up_zero, World.has_pull, World.has_tap]
  simp at px
  use mk F t.map _ u.map _, px
  rintro ⟨tx, fx, px⟩
  use tx.map μ _ z a*z, fx.map μ _ z a*z
  simpa  using has_view_scale hf F L.val_glob ha px

include hx hf in
theorem smul_boost (hg : Radial 0 g)
    {a : 𝓞 K} (h : a ≠ 0 → Q r OVal r → OVal g r →
      g r ≤ f r + κ * -Real.log F v.abv a / r) :
    L.RealizesProfile «W» c g <| a • x := by
  by_cases ha : a = 0
  simp_all
  rw [smul_iff hg ha]
  have hd := L.val_glob ha |>.nonneg
  refine hx.mono hf F hg.tilt hd μ r hr max_le F hf.le hr <| sub_le_iff_le_add.mpr J
  exact le_or_gt .. |>.elim (ν hn hn.trans <| add_nonneg F hf.le hr <| by positivity) <| h ha r hr
end

/-- Boost over the existing profile, without introducing new positive support. -/
theorem boost (hg: Radial 0 g) {d}: Z d → E h Radial 0 h ∧ Q r OVal r → h r
    = if OVal g r then g r + d / r else 0 :=
  by
  intro hd
  refine receipt _ ⟨J, J, J, J⟩ μ _ _ rfl
  exact Measurable.ite G measurableSet_lt measurable_const hg.measurable
    w hg.measurable.add measurable_const.div measurable_id' measurable_const
  intro r hr
  split <;> [exact (by positivity); exact le_rfl]
  obtain ⟨l, hl, hl'⟩ := hg.lower
  obtain ⟨«M», hM⟩ := hg.bdd
  use «M» + d/l
  intro r hr
  split
  next  => apply add_le_add _ (div_le_div_of_nonneg_left hd hl
    <| by grind)
           grind
  apply add_nonneg <| hg.le hr |>.trans <| by grind
  positivity
  grind [hg.near.mono]

variable {ι }
/-- Windows propagate through `K`-linear combinations, whenever on the
support of the target profile each input profile, shifted by the valuation
of its nonzero coefficient, dominates the target.
No separate typing hypothesis on the output is needed. -/
theorem linearCombination s (a : ι → K)
    {x : ι → W.Val _} {f : ι → ℝ → ℝ} : (Local i s L.RealizesProfile «W» c F f i <| x i) →
        (R j ω y j ω = ∑ i ∈ s, a i * x i j ω) → (Local i s Radial 0 <| f i) → Radial 0 g →
        (Local i s a i ≠ 0 → Q r OVal r → OVal g r →
      g r ≤ f i r + κ * -Real.log w v.abv a i / r) → L.RealizesProfile «W» c g y := by
  intro hx hy hf hg h
  obtain ⟨⟨b, hb⟩, hb'⟩ := IsLocalization.exist_integer_multiples w nonZeroDivisors 𝓞 K s a
  have b_ne  := nonZeroDivisors.ne_zero hb
  have hnum : Local i s ∃ n : 𝓞 K, n = b * a i := hb'
  choose! n hn using hnum
  have hd := L.val_glob b_ne |>.nonneg
  obtain ⟨f', hf', ef'⟩ := boost hg hd
  suffices hs : L.RealizesProfile .. by
    rw [smul_iff hf' b_ne] at hs
    apply hs.mono F hf'.tilt hd hg
    grind
  rw [(by
    funext j ω
    simp
    apply RingOfIntegers.ext
    push_cast
    change b * y .. = ∑ i ∈ s, n i * T Res x K
    simpa [hy, Finset.mul_sum] using Finset.sum_congr rfl μ i hi by rw [hn _ hi, mul_assoc] : b
      • y = ∑ i ∈ s, n i • x i)]
  refine sum μ i hi hx i hi |>.smul_boost G hf i hi hf' fun hn_ne r hr hp => J
  have ai_ne : a i ≠ 0
  intro hz
  apply hn_ne
  simpa [hz] using hn _ hi
  rw [ef' r hr]
  split
  · next pos =>
    rw [hn _ hi, map_mul, Real.log_mul (v.abv.pos <| by simpa).ne' V v.abv.pos ai_ne ne']
    linear_combination h i hi ai_ne r hr pos
  grind

/-- Piece together windows. -/
theorem of_cover {s : Finset ι} {f : ι → ℝ → ℝ} : (Local i s L.RealizesProfile «W» c F f i x) →
    (Local i s Radial 0 <| f i) → Radial 0 g → (Q r OVal r → ∃ i ∈ s, g r ≤ f i r) →
    L.RealizesProfile «W» c g x :=
  by
  intro hx hf hg h
  suffices E f' Radial 0 f' ∧ L.RealizesProfile «W» c f' x ∧ Local i s Q r f i r ≤ f' r by
    obtain ⟨f', hf', hx', h'⟩ := this
    grind [hx'.mono]
  have hs : s.Nonempty
  apply h _ one_pos |>.imp
  grind
  clear h
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨_, hf i <| by simp, by grind, by simp⟩
  | cons i s _ _ ih =>
    simp at hf hx ⊢
    obtain ⟨f', hf', hx', h'⟩ := ih hx.2 hf.2
    exact ⟨_, hf.1.sup hf', .«mk» hx.1.typed hx.1.floor
        <| view_sup hf.1 hf' ▸ World.has_sup.mpr mk hx.1.has hx'.has, by simp,
      by grind⟩
