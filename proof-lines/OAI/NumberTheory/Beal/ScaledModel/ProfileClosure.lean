-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.Jets.WittScale
noncomputable section
variable {K : Type}
section
open NumberField
  -- Revised for ShortFLT9, adapted from OpenAI.
variable [Field K] [NumberField K] {v : FinPlace K} {κ} (L : v.ScaledModel κ)
structure _root_.FinPlace.ScaledModel.RealizesProfile (W : L.series.World) (c : Beal.Cut) f
    x where
  typed : W.Typed c.I x
  floor : W.At 0 x
  has : W.Has (L.view c Profile.Shape.id 0 f) fun j ω => L.glob j <| x j ω
variable {W c x y f g L} (hx : L.RealizesProfile W c f x)
theorem _root_.FinPlace.ScaledModel.RealizesProfile.congr (hx : L.RealizesProfile W c f x) (h :
    (∀ᶠ j in L.U, x j = y j)) : L.RealizesProfile W c f y :=
    ⟨hx.typed.congr h, hx.floor.congr h, hx.has.congr (h.mono (by grind))⟩
@[simp]
theorem _root_.FinPlace.ScaledModel.RealizesProfile.zero : L.RealizesProfile W c f 0 :=
  ⟨W.typed_const .., W.at_const .., W.has_const.infer1 fun i => L.glob i 0⟩
include hx
theorem _root_.FinPlace.ScaledModel.RealizesProfile.add (hy : L.RealizesProfile W c f y) :
    L.RealizesProfile W c f (x + y) :=
  ⟨hx.typed.add hy.typed, hx.floor.add hy.floor, by simpa using! hx.has.add hy.has⟩
theorem _root_.FinPlace.ScaledModel.RealizesProfile.neg : L.RealizesProfile W c f (-x) :=
  .mk (hx.typed.map fun _ => Neg.neg) (hx.floor.map fun _ => Neg.neg) <| by
    simpa using! hx.has.neg
omit hx
variable [L.WindowLaws] (hf : Real.Radial 0 f)
def _root_.FinPlace.ScaledModel.RealizesProfile.mono : Real.Radial 0 g → (∀ r, 0 < r → g r ≤ f r) →
    L.RealizesProfile W c g x :=
  fun hg h => .mk hx.typed hx.floor (hx.has.mono (FinPlace.ScaledModel.view_mono hg hf h))
theorem _root_.Ultrafilter.Series.World.HasTapMod.of_exact :
    W.HasTapMod c y 0 x →
      Real.Radial 0 f → (∀ r, 0 < r → f r ≤ Max.max 0 y) → L.RealizesProfile W c f x :=
          fun hx hf h => by
        use hx.typed, hx.floor,
          Ultrafilter.Series.World.Has.mono ?_ (c.le.focus_mono
              (FinPlace.ScaledModel.win_le_tap hf h))
        simp
        apply
          (by grind [LE.le.hasTapMod_of_nonpos hx.typed hx.floor] : W.HasTapMod.infer2 0 x).send
            (L.glob · |>.toAddMonoidHom)
        simp
theorem _root_.FinPlace.ScaledModel.RealizesProfile.up_of_exact (hx : W.HasTapMod c y 0 x)
    (D : Band) : L.RealizesProfile W c (D.up 0 y) x := hx.of_exact
        (D.window_up ..).toRadial fun r => by by_cases h : r ∈ D <;> simp
        [h, Band.up_of_mem, Band.up_of_notMem]
def _root_.FinPlace.ScaledModel.RealizesProfile.smul (a : 𝓞 K) :
    L.RealizesProfile W c f <| a • x := by
  use hx.typed.map fun _ z => a * z, hx.floor.map fun _ z => a * z
  simp
  exact
    Ultrafilter.Series.World.has_pull.mp
        (hx.has.mono
          (Cone.Sector.Probe.pull_focus.infer2.infer1 c.le |>.trans_le <|
            c.le.focus_mono
              (FinPlace.ScaledModel.win_pull_bilin_le hf Profile.Shape.mul
                fun j => L.glob j a))) |>.2
include hf in
theorem _root_.Real.Radial.smul_iff {a : 𝓞 K} (ha : a ≠ 0) :
    L.RealizesProfile W c f (a • x) ↔
      (L.RealizesProfile W c <| fun r => Max.max 0 <| f r - κ * -Real.log (v.abv a) / r) x := by
  constructor
  intro (.mk tx fx px)
  have e : ∀ᶠ j in L.U, ∀ i k, a • x j i = a • x j k → x j i = x j k
  simp_all
  have := tx.of_factors e
  have u := fx.of_factors e
  use this
  rw [← FinPlace.ScaledModel.view_pull_scale hf <| L.val_glob ha, Cone.up_zero,
    Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.has_tap]
  simp at px
  use ⟨this.map.infer1, u.map.infer1⟩, px
  intro (.mk tx fx px)
  use tx.map fun _ z => a * z, fx.map fun _ z => a * z
  simpa using
    (Ultrafilter.Series.World.has_pull.mp
        (px.mono (FinPlace.ScaledModel.view_pull_scale hf (L.val_glob ha)).le)).2
variable {ι} {f : ι → FnR ℝ}
theorem _root_.Finset.linearCombination s (a : ι → K) {x : ι → _} :
    (∀ i ∈ s, (L.RealizesProfile W c) (f i) <| x i) →
      (∀ j ω, y j ω = ∑ i ∈ s, a i * x i j ω) →
        (∀ i ∈ s, Real.Radial 0 <| f i) →
          Real.Radial 0 g →
            (∀ i ∈ s,
                a i ≠ 0 → ∀ r, 0 < r → 0 < g r → g r ≤ f i r + κ * -Real.log (v.abv (a i)) / r) →
              L.RealizesProfile W c g y := by
  intro hx hy hf hg h
  let ⟨⟨b, hb⟩, hb'⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K)) s a
  choose! n hn using hb'
  change ∀ i ∈ s, n i = b * a i at hn
  let d := κ * -Real.log (v.abv b)
  have := L.val_glob hb.ne_zero |>.nonneg
  let f' r := if 0 < g r then g r + d / r else 0
  have hf' : Real.Radial 0 f' := by
    constructor
    exact
      Measurable.ite (measurableSet_lt measurable_const hg.measurable)
        (hg.measurable.add (measurable_const.div measurable_id')) measurable_const
    intro r hr
    unfold f'
    split <;> positivity
    let ⟨l, hl, hl'⟩ := hg.lower
    let ⟨M, hM⟩ := hg.bdd
    use M + d / l
    intro r hr
    unfold f'
    split
    next =>
      apply add_le_add.infer1 <| hl.div_le_div_of_nonneg_left this (by grind)
      grind
    apply add_nonneg <| (hg.le hr).trans (by simp_all)
    positivity
    grind [hg.near.mono]
  suffices hs : L.RealizesProfile ..
    by
    rw [hf'.smul_iff hb.ne_zero] at hs
    apply hs.mono (hf'.tilt this) hg
    grind
  rw [(by
      funext
      simp
      apply RingOfIntegers.ext
      push_cast
      grind [Finset.mul_sum, rfl.sum_congr] : b • y = ∑ i ∈ s, n i • x i)]
  refine
    Finset.sum_induction _ _ (fun _ _ => FinPlace.ScaledModel.RealizesProfile.add)
      FinPlace.ScaledModel.RealizesProfile.zero fun i hi => ?_
  by_cases hn_ne : n i = 0
  simp_all
  rw [hf'.smul_iff hn_ne]
  have := L.val_glob hn_ne |>.nonneg
  have hh := hf i hi
  refine
    (hx i hi).mono hh (hf'.tilt this) fun r hr => max_le (hh.le hr) (sub_le_iff_le_add.mpr ?_)
  have : a i ≠ 0
  contrapose! hn_ne
  simpa [hn_ne] using hn.infer1 hi
  unfold f'
  split
  next pos =>
    rw [hn.infer1 hi, map_mul, Real.log_mul (by simp_all) (by simp_all)]
    grind
  exact add_nonneg (hh.le hr) (by positivity)
theorem _root_.FinPlace.ScaledModel.RealizesProfile.of_cover {s : Finset ι} :
    (∀ i ∈ s, (L.RealizesProfile W c) (f i) x) →
      (∀ i ∈ s, Real.Radial 0 <| f i) →
        Real.Radial 0 g → (∀ r, 0 < r → ∃ i ∈ s, g r ≤ f i r) → L.RealizesProfile W c g x :=
            fun hx hf hg h => by
          suffices ∃ f', Real.Radial 0 f' ∧ L.RealizesProfile W c f' x ∧ ∀ i ∈ s, ∀ r, f i r ≤ f' r
            by
            let ⟨f', hf', hx', h'⟩ := this
            grind [hx'.mono]
          have : s.Nonempty := by grind [one_pos]
          clear h
          induction this using Finset.Nonempty.cons_induction
          rename_i i
          exact ⟨_, hf i (by simp), by grind⟩
          rename_i ih
          simp at hf hx
          let ⟨f', hf', hx', h'⟩ := ih hx.2 hf.2
          exact
            ⟨_, hf.1.sup hf',
              .mk hx.1.typed hx.1.floor <|
                FinPlace.ScaledModel.view_sup hf.1 hf' ▸
                  Ultrafilter.Series.World.has_sup.mpr <| .intro hx.1.has hx'.has,
              by grind⟩
end
variable
  [Field K] [NumberField K]
    -- From OAI/NumberTheory/Beal/Frobenius.lean:
    -- Revised for ShortFLT9, adapted from OpenAI.
    -- From OAI/NumberTheory/Beal/JetBounds/JetLaws.lean:
    -- Revised for ShortFLT9, adapted from OpenAI.
open NumberField
variable {K₁} [Field K₁] [NumberField K₁] (v : FinPlace K₁) in
def _root_.FinPlace.bealFrob : Gal(K₁/ℚ) :=
  Classical.epsilon fun σ => ∀ x : 𝓞 K₁, v.abv (σ x - x ^ v.resPrime.val) < 1
variable {v : FinPlace K} {κ}
inductive _root_.FinPlace.ScaledModel.Feeds (L : v.ScaledModel κ) (W : L.series.World) :
    Beal.Cut → Slot K → ℝ → W.Val (𝓞 K) → Prop
  | exact {c s t x} : W.HasTapMod c t 0 x → L.Feeds W c s t x
  | add {c s t x y} : L.Feeds W c s t x → L.Feeds W c s t y → L.Feeds W c s t (x + y)
  | smul {c s t x} : L.Feeds W c s t x → ∀ a : 𝓞 K, L.Feeds W c s t <| a • x
  |
  mul {a : Angle} {s t h x y} (le : 4 * t ≤ h)
    (hx : L.RealizesProfile W a.left.cutFull ((a.leaf s.band).up 0 h) <| s.σ⁻¹ • x)
    (hy : L.RealizesProfile W a.right.cutFull ((a.leaf s.band).up 0 h) <| s.σ⁻¹ • y) :
    L.Feeds W a.cut s t (x * y)
structure _root_.FinPlace.ScaledModel.TaperPack (L : v.ScaledModel κ) (a : Angle) D H (N : ℕ)
    [NeZero N] where
  jet : Gal(K/ℚ) → ℝ → ℝ → a.mid.Probe L.series (N.ModO K)
  floor τ {t u} : 0 ≤ u → u ≤ t → t ≤ H → Plane.probeTap 0 ≤ jet τ t u
  ceil τ {t u} : 0 ≤ u → u ≤ t → t ≤ H → jet τ t u ≤ t.coneUp.probeTap
  stable τ {t u} c :
    0 ≤ u → u ≤ t → t ≤ H → (jet τ t u |>.pull 0 fun _ => .mulLeft c) ≤ jet τ t u
  unit τ {t u} c :
    v.abv (τ⁻¹ c) = 1 →
      0 ≤ u →
        u ≤ t → t ≤ H → (jet τ t u |>.pull 0 fun _ => .mulLeft (N.modO c)) = jet τ t u
  supply {W} τ {t u l r} c {x y} :
    L.RealizesProfile W a.left.cutFull ((a.leaf D).up 0 l) (τ⁻¹ • x) →
      L.RealizesProfile W a.right.cutFull ((a.leaf D).up 0 r) (τ⁻¹ • y) →
        0 ≤ u →
          u ≤ t →
            t ≤ H →
              0 ≤ l →
                0 ≤ r →
                  t ≤ (1 - a.η) / 2 * (l + r) ∧ u ≤ (1 - a.η) / 2 * Min.min l r ∨
                      (v.resPrime.val : 𝓞 K) ∣ c ∧ u ≤ (1 - a.η) / 2 * (l + r) →
                    W.Has ((jet τ t u).focus a.all 0) fun i w =>
                      N.modO <| c * (x i w * y i w)
  joint {s} hne (t u : Gal(K/ℚ) → ℝ) {d} :
    (∀ τ ∈ s, 0 ≤ u τ ∧ u τ ≤ t τ ∧ t τ ≤ H) →
      0 ≤ d →
        (s.sup' hne fun τ => jet τ (t τ) <| u τ).defect d.coneUp.probeTap =
          L.U.asymptoticConst
            (a.ω * D.len * ∑ τ ∈ s, (Max.max (t τ - d) 0 + Max.max (u τ - d) 0))
structure _root_.FinPlace.ScaledModel.SweepPack (L : v.ScaledModel κ) (c : Beal.Cut) P H where
  N : ℕ
  [ne : NeZero N]
  jet : Slot K → ℝ → c.J.Probe L.series (N.ModO K)
  floor s {t} : s.band ≤ P → 0 ≤ t → t ≤ H → Plane.probeTap 0 ≤ jet s t
  ceil s {t} : s.band ≤ P → 0 ≤ t → t ≤ H → jet s t ≤ t.coneUp.probeTap
  stable s {t} a : s.band ≤ P → 0 ≤ t → t ≤ H → (jet s t).pull 0 (fun _ => .mulLeft a) ≤ jet s t
  supply {W} s {t x} :
    L.Feeds W c s t x →
      s.band ≤ P → 0 ≤ t → t ≤ H → W.Has ((jet s t).focus c.I 0) fun i w => N.modO (x i w)
  defect s {t u} :
    s.band ≤ P →
      0 ≤ u →
        u ≤ t →
          t ≤ H →
            (jet s t).defect (jet s u) =
              L.U.asymptoticConst (c.J.mass * 2 * s.band.len * (t - u))
  joint {s : Finset _} {h} (y : Nat.ModO K (v.resPrime.val ^ 2) → _) :
    (∀ x, Nat.modO _ (y x) = x) → (∀ i ∈ s, i.band ≤ P) →
      (s : Set <| Slot K).Pairwise (fun i j => i.σ = j.σ → Disjoint (i.band : Set ℝ) j.band) →
        0 ≤ h →
          h ≤ H →
            let tap : Ultrafilter.Series.Read L.series fun _ => Cone.Sector.atom c.J _ :=
              h.coneUp.readTap fun _ => id
            (tap ⊔ s.sup fun i => (jet i H).read fun _ x => N.modO (y x)).cost =
              tap.cost + L.U.asymptoticConst (c.J.mass * 2 * (∑ i ∈ s, i.band.len) * (H - h))
attribute [instance] FinPlace.ScaledModel.SweepPack.ne
abbrev _root_.Spectral.Input.overlapCoords (s : Spectral.Input K) :=
  s.Rows ⊕ Fin 2
structure _root_.FinPlace.ScaledModel.LeafPack (L : v.ScaledModel κ) (hk : 0 < κ)
    (s : Spectral.Input K) I t loss where
  N : ℕ
  [ne : NeZero N]
  probe : Cone.Sector.Probe L.series I fun _ => s.Rows → N.ModO K
  floor : Plane.probeTap 0 ≤ probe
  «cap» :
    probe.cap 0 =
      L.U.asymptoticConst (I.mass * (Module.finrank ℚ K * Real.cyclicFreq.len * t - 2 * loss))
  supply {W} (x : s.Rows → W.Val _) (htyped : ∀ i, W.Typed I <| x i)
    (hfloor : ∀ i, W.At 0 <| x i) (hp : W.Has probe fun i w j => N.modO (x j i w)) τ :
    L.RealizesProfile W I.cutFull ((Real.cyclicFreq.scale (κ / 2) (by positivity)).up 0 t) <|
      τ⁻¹ • x (s.slot τ)
attribute [instance] FinPlace.ScaledModel.LeafPack.ne
structure _root_.FinPlace.ScaledModel.FlagOverlap (L : v.ScaledModel κ) hk
    (s : Spectral.Input K) (c : Beal.Cut) d U₀ U loss (N : ℕ) [NeZero N] where
  probe : c.J.Probe L.series fun _ => s.overlapCoords → N.ModO K
  floor : Plane.probeTap (Real.coneUp d) ≤ probe
  ceil : probe ≤ Plane.probeTap (Real.coneUp (d + U))
  le_cap :
    L.U.asymptoticConst
        (c.J.mass *
          (Module.finrank ℚ K *
                (2 * Real.cyclicFreq.len * U₀ + (s.flag v).psi Real.cyclicFreq +
                  2 * Real.cyclicFreq.width * s.δ v) -
              2 * Real.cyclicFreq.width * Real.log (v.abv (discr K)) -
            4 * loss)) ≤
      probe.cap d.coneUp
  by_marker {W} (x : s.overlapCoords → W.Val _) :
    (∀ i, W.HasTapMod c d 0 <| x i) →
      (∀ τ, L.Feeds W c ⟨τ, Real.cyclicFreq.scale κ hk⟩ (d + U) (x (.inl (s.slot τ)))) →
        W.Has (probe.focus c.I 0) fun i w j => N.modO (x j i w)
  by_taps {W : L.series.World} (x : s.overlapCoords → W.Val _) :
    (∀ i, W.HasTapMod c d 0 <| x i) →
      (∀ i, W.HasTapMod c (d + U) 0 <| x (.inl i) - ∑ j, s.L i j • x (.inr j)) →
        W.HasTapMod c (d + (U₀ + (s.flag v).w / 2)) 0 (∑ j, (s.flag v).α j • x (.inr j)) →
          W.HasTapMod c (d + (U₀ - (s.flag v).w / 2)) 0 (∑ j, (s.flag v).β j • x (.inr j)) →
            W.Has (probe.focus c.I 0) fun i w j => N.modO (x j i w)
class _root_.JetAPI K [Field K] [NumberField K] [IsGalois ℚ K] where
  taper {v : FinPlace K} {κ} (L : v.ScaledModel κ) (hk : 0 < κ) (hu : v.abv (discr K) = 1) a
    (D : Band) (simple : D.hi ≤ v.resPrime.val * D.lo) H (pos : 0 < H)
    (low : H * D.hi ≤ κ * Real.log v.resPrime.val) N [NeZero N] :
    v.resPrime.val ^ 2 ∣ N → Nonempty (L.TaperPack a D H N)
  sweep {v : FinPlace K} {κ} (L : v.ScaledModel κ) (hk : 0 < κ) (hu : v.abv (discr K) = 1) c
    (P : Band) (simple : P.hi ≤ v.resPrime.val * P.lo) H :
    0 < H → Nonempty (L.SweepPack c P H)
  flagOverlap s (v : FinPlace K) U₀ :
    (s.flag v).w / 2 ≤ U₀ →
      ∃ loss,
        0 ≤ loss ∧
          (∀ᶠ t in Filter.atTop,
              ∀ {κ} (L : v.ScaledModel κ) hk I, Nonempty <| L.LeafPack hk s I t loss) ∧
            ∀ᶠ U in Filter.atTop,
              ∃ q,
                0 < q ∧
                  ∀ {κ} (L : v.ScaledModel κ) hk N [NeZero N] (_ : q ∣ N) c d (_ : 0 ≤ d),
                    Nonempty <| L.FlagOverlap hk s c d U₀ U loss N
  realizesProfile_frob {v : FinPlace K} {κ} {L : v.ScaledModel κ} (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) {g} (hg : g.Window 0)
    (low : ∀ r, 0 < r → r * g r ≤ κ * Real.log v.resPrime.val) {W c x} :
    L.RealizesProfile W c (fun ξ₁ => g (v.resPrime.val * ξ₁)) x →
      L.RealizesProfile W c g (v.bealFrob • x)
  feeds_frob {v : FinPlace K} {κ} {L : v.ScaledModel κ} (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) {g} (hg : g.Window 0) {s a t} (ha : 0 ≤ a) (ht : a ≤ t)
    (low : ∀ r, 0 < r → r * (g r - a) ≤ κ * (2 * Real.log v.resPrime.val))
    (le : ∀ r, 0 < r → g (v.resPrime.val * r) ≤ s.band.up a t r) {W c x} :
    L.Feeds W c s t x →
      W.HasTapMod c a 0 x → L.RealizesProfile W c g (v.bealFrob • s.σ⁻¹ • x)
  covers {v : FinPlace K} {κ} {L : v.ScaledModel κ} (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {ι : Type} [Finite ι] {D : ι → Band} {t} (ht : 0 ≤ t)
    (cover : ∀ r, 0 < r → ∃ i, ∃ n : ℤ, (v.resPrime.val : ℝ) ^ n * r ∈ D i)
    (low : ∀ i, t * (D i).hi ≤ κ * Real.log v.resPrime.val) {W I x} :
    (∀ (σ : Gal(K/ℚ)) i,
        L.RealizesProfile W (Cone.Sector.cutFull I) ((D i).up 0 t) <| σ • x) →
      W.At t.coneUp fun i w => v.resPrime.val.modO (x i w)
-- Revised for ShortFLT9, adapted from OpenAI.
open NumberField
variable {L : v.ScaledModel κ} {W : L.series.World} {s t c α} {z : α → W.Val (𝓞 K)} {d}
theorem _root_.FinPlace.ScaledModel.RealizesProfile.untwist {τ : Gal(K/ℚ)} {x}
    (hx : L.RealizesProfile W s t <| τ⁻¹ • x) : W.Typed s.I x ∧ W.At 0 x :=
  smul_inv_smul τ x ▸ ⟨hx.typed.map fun _ z => τ • z, hx.floor.map fun _ z => τ • z⟩
@[simp]
theorem _root_.FinPlace.ScaledModel.Feeds.zero : L.Feeds W c s t 0 :=
  .exact Ultrafilter.Series.World.hasTapMod_zero
theorem _root_.FinPlace.ScaledModel.Feeds.pointwise_sum
    (h : ∀ i ∈ d, L.Feeds W c s t <| z i) :
    L.Feeds W c s t <| fun j w => ∑ i ∈ d, z i j w := by
  suffices L.Feeds W c s t <| ∑ i ∈ d, _ by simpa [← Finset.sum_apply]
  classical
  induction d using Finset.induction_on
  simp
  rename_i i _ hi _
  simpa [hi.sum_insert] using (h i (by simp)).add (by simp_all)
open Matrix
theorem _root_.Nat.Packet.feeds_out (P : Nat.Packet ..) (x : W.Val _) (a : d) {h}
    (le : 4 * t ≤ h)
    (hx :
      ∀ b k,
          L.RealizesProfile W (Cone.Sector.cutFull (P.angle.side b))
            ((P.angle.leaf s.band).up 0 h) fun i w => s.σ⁻¹ • P.sig a b k (x i w))
    (k : Fin c) : L.Feeds W P.angle.cut s t fun i w => P.out a k <| x i w := by
  let y b i w := (P.leaf a).sig (x i w a b)
  let z b i w := P.stage.M *ᵥ y b i w
  have hy j l : L.Feeds .. := .mul le (hx Bool.false j) <| hx Bool.true l
  have hz j l :
    L.Feeds W P.angle.cut s t fun i w => z Bool.false i w j * z Bool.true i w l
  simp [z, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine
    FinPlace.ScaledModel.Feeds.pointwise_sum fun _ _ =>
      FinPlace.ScaledModel.Feeds.pointwise_sum fun _ _ => ?_
  simp_rw [mul_mul_mul_comm]
  exact hy.infer2 |>.smul _
  unfold Nat.Packet.out Nat.Stage.gate
  refine
    FinPlace.ScaledModel.Feeds.pointwise_sum fun _ _ =>
      FinPlace.ScaledModel.Feeds.pointwise_sum fun _ _ => ?_
  split_ifs
  tauto
  exact hz.infer2 |>.smul P.stage.δ
  exact .exact Ultrafilter.Series.World.hasTapMod_zero
