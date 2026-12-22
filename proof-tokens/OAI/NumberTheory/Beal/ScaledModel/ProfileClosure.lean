-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.SectorTap.Basic
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
/-- The value `x` realizes profile `f` in world `W` across cut `c` at floor zero.
It is typed on the input sector and admits a tap at zero. -/
structure RealizesProfile (W : World L.series) (c : Cut) f
    x  where
  typed : W.Typed c.I x
  floor : W.At 0 x
  has : W.Has (L.view c Shape.id 0 f) fun j ω => L.glob j <| x j ω
end OAI.NumberTheory.Beal.ScaledModel

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
open Filter
namespace ScaledModel.RealizesProfile
variable {L} {W : World L.series} {c : Cut}
variable {x y : W.Val (fun _ => 𝓞 K)} {f g : ℝ → ℝ}
theorem congr (hx : L.RealizesProfile W c f x) (h : ∀ᶠ j in L.U, x j = y j) :
    L.RealizesProfile W c f y :=
  ⟨hx.typed.congr h, hx.floor.congr h,
    hx.has.congr <| h.mono fun _ hj => by grind⟩

theorem const (a : L.ι → 𝓞 K) : L.RealizesProfile W c f fun j _ => a j :=
  ⟨W.typed_const .., W.at_const .., W.has_const ..⟩
@[simp] theorem zero : L.RealizesProfile W c f 0 := const _
theorem add (hx : L.RealizesProfile W c f x) (hy : L.RealizesProfile W c f y) :
    L.RealizesProfile W c f <| x+y :=
  by
  use hx.typed.add hy.typed, hx.floor.add hy.floor
  simpa   using! hx.has.add hy.has

theorem neg (hx : L.RealizesProfile W c f x) : L.RealizesProfile W c f <| -x :=
  .mk hx.typed.neg hx.floor.neg <| by simpa   using! hx.has.neg

theorem sub (hx : L.RealizesProfile W c f x) (hy : L.RealizesProfile W c f y) :
    L.RealizesProfile W c f <| x-y := sub_eq_add_neg x y ▸ hx.add hy.neg
theorem sum {ι } {s } {x : ι → W.Val _}
    (hx : ∀ i ∈ s, L.RealizesProfile W c f <| x i) : L.RealizesProfile W c f <| ∑ i ∈ s, x i :=
      Finset.sum_induction _ _ (fun _ _ => RealizesProfile.add) zero hx

variable [WindowLaws L]
theorem mono (hx : L.RealizesProfile W c f x) (hf : Radial 0 f) (hg : Radial 0 g)
    (h : ∀ r, 0 < r → g r ≤ f r) : L.RealizesProfile W c g x :=
  .mk hx.typed hx.floor <| hx.has.mono <| view_mono hg hf h

theorem sup (hxf : L.RealizesProfile W c f x) (hxg : L.RealizesProfile W c g x)
    (hf : Radial 0 f) (hg : Radial 0 g) : L.RealizesProfile W c (fun r => max (f r) <| g r) x :=
  .mk hxf.typed hxf.floor <| view_sup hf hg ▸ World.has_sup.mpr ⟨hxf.has, hxg.has⟩

/-- An exact sector tap gives a window through that height. -/
theorem of_exact {d } (hx : W.HasTapMod c d 0 x) (hf : Radial 0 f)
    (h : ∀ r, 0 < r → f r ≤ max 0 d) : L.RealizesProfile W c f x := by
  use hx.typed, hx.floor, World.Has.mono ?_ <| view_le_mask hf h
  simp
  apply (by
    rcases le_total 0 d 
    grind
    apply World.hasTapMod_of_nonpos hx.typed hx.floor
    grind : W.HasTapMod c _ 0 x).send fun j => (L.glob j).toAddMonoidHom
  simp

theorem up_of_exact {d } (hx : W.HasTapMod c d 0 x) (D : Band) :
    L.RealizesProfile W c (D.up 0 d) x := by
  apply of_exact hx (D.window_up ..).toRadial
  intro r _
  by_cases h : r ∈ D
  rw [D.up_of_mem _ _ h]
  exact (D.up_of_notMem _ _ h).le.trans <| le_max_left ..

theorem smul (hx : L.RealizesProfile W c f x) (hf : Radial 0 f) (a : 𝓞 K) :
    L.RealizesProfile W c f <| a • x := by
  use hx.typed.map fun _ z => a*z, hx.floor.map fun _ z => a*z
  simpa   using has_view_const_mul hf _ hx.has

/-- Change of scalar, exact including descent. -/
theorem smul_iff (hf : Radial 0 f) {a : 𝓞 K} (ha : a ≠ 0) :
    L.RealizesProfile W c f (a • x) ↔
      L.RealizesProfile W c (fun r => max 0 <| f r - κ * -Real.log (v.abv a) / r) x := by
  constructor
  rintro ⟨tx, fx, px⟩
  have e : ∀ᶠ j in L.U, ∀ i k, a • x j i = a • x j k → x j i = x j k
  simp_all
  have t := tx.of_factors e
  have u := fx.of_factors e
  use t
  rw [← view_pull_scale hf <| L.val_glob ha, up_zero, World.has_pull, World.has_tap]
  simp at px
  use ⟨t.map _, u.map _⟩, px
  rintro ⟨tx, fx, px⟩
  use tx.map fun _ z => a*z, fx.map fun _ z => a*z
  simpa  using has_view_scale hf (L.val_glob ha) px

theorem smul_boost (hx : L.RealizesProfile W c f x) (hf : Radial 0 f) (hg : Radial 0 g)
    {a : 𝓞 K} (h : a ≠ 0 → ∀ r, 0 < r → 0 < g r →
      g r ≤ f r + κ * -Real.log (v.abv a) / r) :
    L.RealizesProfile W c g <| a • x := by
  by_cases ha : a = 0
  simp_all
  rw [smul_iff hg ha]
  have hd := (L.val_glob ha).nonneg
  refine hx.mono hf (hg.tilt hd) fun r hr => max_le (hf.le hr) <| sub_le_iff_le_add.mpr ?_
  exact (le_or_gt ..).elim (fun hn =>
    hn.trans <| add_nonneg (hf.le hr) <| by positivity) <| h ha r hr

/-- Boost over the existing profile, without introducing new positive support. -/
theorem boost (hg : Radial 0 g) {d } (hd : 0 ≤ d) :
    ∃ h, Radial 0 h ∧ ∀ r, 0 < r → h r = if 0 < g r then g r + d / r else 0 := by
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  exact Measurable.ite (measurableSet_lt measurable_const hg.measurable)
    (hg.measurable.add <| measurable_const.div measurable_id') measurable_const
  intro r hr
  split <;> [exact (by positivity); exact le_rfl]
  obtain ⟨l, hl, hl'⟩ := hg.lower
  obtain ⟨M, hM⟩ := hg.bdd
  use M + d/l
  intro r hr
  split
  next  => apply add_le_add _ (div_le_div_of_nonneg_left hd hl
    <| by grind)
           grind
  apply add_nonneg <| (hg.le hr).trans <| by grind
  positivity
  grind [hg.near.mono]

/-- Windows propagate through `K`-linear combinations, whenever on the
support of the target profile each input profile, shifted by the valuation
of its nonzero coefficient, dominates the target.
No separate typing hypothesis on the output is needed. -/
theorem linearCombination {ι } s (a : ι → K)
    {x : ι → W.Val _} {f : ι → ℝ → ℝ} (hx : ∀ i ∈ s, L.RealizesProfile W c (f i) <| x i)
    (hy : ∀ j ω, y j ω = ∑ i ∈ s, a i * x i j ω)
    (hf : ∀ i ∈ s, Radial 0 <| f i) (hg : Radial 0 g)
    (h : ∀ i ∈ s, a i ≠ 0 → ∀ r, 0 < r → 0 < g r →
      g r ≤ f i r + κ * -Real.log (v.abv <| a i) / r) :
    L.RealizesProfile W c g y := by
  obtain ⟨⟨b, hb⟩, hb'⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors <| 𝓞 K) s a
  have b_ne  := nonZeroDivisors.ne_zero hb
  have hnum : ∀ i ∈ s, ∃ n : 𝓞 K, n = b * a i := hb'
  choose! n hn using hnum
  have hd := (L.val_glob b_ne).nonneg
  obtain ⟨f', hf', ef'⟩ := boost hg hd
  suffices hs : L.RealizesProfile .. by
    rw [smul_iff hf' b_ne] at hs
    apply hs.mono (hf'.tilt hd) hg
    grind
  rw [(by
    funext j ω
    simp
    apply RingOfIntegers.ext
    push_cast
    change b * y .. = ∑ i ∈ s, n i * (x .. : K)
    simpa [hy, Finset.mul_sum] using Finset.sum_congr rfl fun i hi => by rw [hn _ hi, mul_assoc] : b
      • y = ∑ i ∈ s, n i • x i)]
  refine sum fun i hi => (hx i hi).smul_boost (hf i hi) hf' fun hn_ne r hr hp => ?_
  have ai_ne : a i ≠ 0
  intro hz
  apply hn_ne
  simpa [hz] using hn _ hi
  rw [ef' r hr] 
  split
  · next pos =>
    rw [hn _ hi, map_mul, Real.log_mul (v.abv.pos <| by simpa).ne' (v.abv.pos ai_ne).ne']
    linear_combination h i hi ai_ne r hr pos
  grind

/-- Piece together windows. -/
theorem of_cover {ι } {s : Finset ι} {f : ι → ℝ → ℝ}
    (hx : ∀ i ∈ s, L.RealizesProfile W c (f i) x) (hf : ∀ i ∈ s, Radial 0 <| f i) (hg : Radial 0 g)
    (h : ∀ r, 0 < r → ∃ i ∈ s, g r ≤ f i r) : L.RealizesProfile W c g x := by
  suffices ∃ f', Radial 0 f' ∧ L.RealizesProfile W c f' x ∧ ∀ i ∈ s, ∀ r, f i r ≤ f' r by
    obtain ⟨f', hf', hx', h'⟩ := this
    grind [hx'.mono]
  have hs : s.Nonempty
  apply (h _ one_pos).imp
  grind
  clear h
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨_, hf i <| by simp, by grind, by simp⟩
  | cons i s _ _ ih =>
    simp at hf hx ⊢
    obtain ⟨f', hf', hx', h'⟩ := ih hx.2 hf.2
    exact ⟨_, hf.1.sup hf', hx.1.sup hx' hf.1 hf', by simp,
      by grind⟩
end ScaledModel.RealizesProfile
end OAI.NumberTheory.Beal
