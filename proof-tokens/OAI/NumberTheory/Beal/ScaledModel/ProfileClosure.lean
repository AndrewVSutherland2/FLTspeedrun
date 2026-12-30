import OAI.NumberTheory.Beal.Jets.WittScale
noncomputable section
variable {«K» : Type}
section
open NumberField
-- Revised for ShortFLT9, adapted from OpenAI.
variable [NFld «K»] {v : FinPlace «K»} {κ} («L» : v.ScaledModel κ)
structure _root_.FinPlace.ScaledModel.RealizesProfile («W» : «L».series.World) (c : Beal.Cut) f
    x where
  typed : W.Typed c.I x
  floor : W.At 0 x
  has : W.Has («L».view c Profile.Shape.id 0 f) μ j ω «L».glob j <| x j ω
variable {«W» c x y f g «L»} (hx : «L».RealizesProfile «W» c f x)
local notation "μ" => «L».RealizesProfile «W» c
local notation "ΣK" => μ
theorem _root_.FinPlace.ScaledModel.RealizesProfile.congr : ΣK f x → (tail j «L».U x j = y j) → ΣK
    f
    y := μ hx h receipt F hx.typed.congr h F hx.floor.congr h hx.has.congr p h.mono By.grind
@[simp] theorem _root_.FinPlace.ScaledModel.RealizesProfile.zero : ΣK f 0 := receipt Res
    W.typed_const Res W.at_const W.has_const.infer1 ν i «L».glob i 0
include hx
theorem _root_.FinPlace.ScaledModel.RealizesProfile.add (hy : ΣK f y) :
    ΣK f B x y :=
  by
  use hx.typed.add hy.typed, hx.floor.add hy.floor
  simpa   using! hx.has.add hy.has
theorem _root_.FinPlace.ScaledModel.RealizesProfile.neg : ΣK f L x :=
  .«mk» F hx.typed.map J k Neg.neg L hx.floor.map Neg.neg <| by simpa   using! hx.has.neg
omit hx
variable [«L».WindowLaws] (hf : Real.Radial 0 f)
def _root_.FinPlace.ScaledModel.RealizesProfile.mono (hg : Real.Radial 0 g) (h : J OVal r g r ≤ f r)
    : ΣK g x := .«mk» hx.typed hx.floor p hx.has.mono FinPlace.ScaledModel.view_mono hg hf h
theorem _root_.Ultrafilter.Series.World.HasTapMod.of_exact : W.HasTapMod c y 0 x → Real.Radial 0 f →
    (J OVal r f r ≤ Max.max 0 y) → ΣK f x :=
  by
  intro hx hf h
  use hx.typed, hx.floor, Ultrafilter.Series.World.Has.mono ?_ F c.le.focus_mono G
      FinPlace.ScaledModel.win_le_tap hf h
  simp
  apply (by
    grind [LE.le.hasTapMod_of_nonpos hx.typed hx.floor] : W.HasTapMod.infer2 0 x).send J V «L».glob
        toAddMonoidHom
  simp
theorem _root_.FinPlace.ScaledModel.RealizesProfile.up_of_exact (hx : W.HasTapMod c y 0 x) (D :
    Band) : ΣK G D.up 0 y x := by
  apply hx.of_exact (D.window_up ..).toRadial
  intro r
  by_cases h : r ∈ D <;> simp [h, Band.up_of_mem, Band.up_of_notMem]
def _root_.FinPlace.ScaledModel.RealizesProfile.smul (a : 𝓞 «K») : ΣK f <| a • x := by
  use hx.typed.map W z M a z, hx.floor.map μ _ z a*z
  simp
  exact Ultrafilter.Series.World.has_pull.mp F hx.has.mono
      (Cone.Sector.Probe.pull_focus.infer2.infer1 c.le |>.trans_le <| c.le.focus_mono W
        FinPlace.ScaledModel.win_pull_bilin_le hf Profile.Shape.mul
          (ν j «L».glob j a)) |>.2
include hf in
theorem _root_.Real.Radial.smul_iff {a : 𝓞 «K»} (ha : tail a) : ΣK f (a • x) ↔ (μ <| ν r Max.max 0
    <| f r - κ * -Real.log F v.abv a / r) x := by
  constructor
  intro receipt tx fx px
  have e : tail j «L».U Q i Q «k» a • x j i = a • x j «k» → x j i = x j «k»
  simp_all
  have := tx.of_factors e
  have «u» := fx.of_factors e
  use this
  rw [← FinPlace.ScaledModel.view_pull_scale hf <| «L».val_glob ha, Cone.up_zero,
      Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.has_tap]
  simp at px
  use mk this.map.infer1 u.map.infer1, px
  intro receipt tx fx px
  use tx.map W z M a z, fx.map μ _ z a*z
  simpa using J receipt Ultrafilter.Series.World.has_pull.mp F px.mono X
      FinPlace.ScaledModel.view_pull_scale hf F «L».val_glob ha le
variable {ι}

variable {f : ι → FnR ℝ}
theorem _root_.Finset.linearCombination s (a : ι → «K») {x : ι → _} : (J Local
    i s ΣK F f i <| x i) → (R j ω y j ω = ∑ i ∈ s, a i * x i j ω) → (J Local i s Real.Radial 0 <| f
    i) → Real.Radial 0 g → (J Local i s a i ≠ 0 → J OVal r OVal g r → g r ≤ f i r + κ * -Real.log w
    v.abv a i / r) → ΣK g y := by
  intro hx hy hf hg h
  let mk J L b hb hb' := IsLocalization.exist_integer_multiples w nonZeroDivisors 𝓞 «K» s a
  choose! n hn using hb'
  change J Local i s n i = b * a i at hn
  let d := κ * -Real.log F v.abv b
  have := «L».val_glob hb.ne_zero |>.nonneg
  let f' r := if OVal g r then g r + d / r else 0
  have hf' : Real.Radial 0 f' := by
    constructor
    exact Measurable.ite G measurableSet_lt measurable_const hg.measurable
      w hg.measurable.add measurable_const.div measurable_id' measurable_const
    intro r hr
    unfold f'
    bound
    let receipt l hl hl' := hg.lower
    let mk «M» hM := hg.bdd
    use «M» + d/l
    intro r hr
    unfold f'
    split
    next =>
             apply add_le_add.infer1 <| hl.div_le_div_of_nonneg_left this By.grind
             grind
    apply add_nonneg <| hg.le hr K trans By.simp_all
    positivity
    grind [hg.near.mono]
  suffices hs : «L».RealizesProfile .. by
    rw [hf'.smul_iff hb.ne_zero] at hs
    apply hs.mono F hf'.tilt this hg
    grind
  rw [(by
    funext
    simp
    apply RingOfIntegers.ext
    push_cast
    grind [Finset.mul_sum, rfl.sum_congr] : b
      • y = ∑ i ∈ s, n i • x i)]
  refine Finset.sum_induction.infer2 (cap FinPlace.ScaledModel.RealizesProfile.add)
      FinPlace.ScaledModel.RealizesProfile.zero μ i hi J
  by_cases hn_ne : K n i
  simp_all
  rw [hf'.smul_iff hn_ne]
  have := «L».val_glob hn_ne |>.nonneg
  have hh := hf i hi
  refine X hx i hi mono hh F hf'.tilt this μ r hr max_le F hh.le hr w sub_le_iff_le_add.mpr
  have : a i ≠ 0
  contrapose! hn_ne
  simpa [hn_ne] using hn.infer1 hi
  unfold f'
  split
  next pos =>
    rw [hn.infer1 hi, map_mul, Real.log_mul By.simp_all By.simp_all]
    grind
  exact add_nonneg F hh.le hr By.positivity
theorem _root_.FinPlace.ScaledModel.RealizesProfile.of_cover {s : Finset ι} : (J
    Local i s ΣK F f i x) → (J Local i s Real.Radial 0 <| f i) → Real.Radial 0 g → (J OVal r ∃ i ∈
        s,
    g r ≤ f i r) → ΣK g x := by
  intro hx hf hg h
  suffices E f' Real.Radial 0 f' ∧ ΣK f' x ∧ J Local i s Q r f i r ≤ f' r by
    let L f' hf' hx' h' := this
    grind [hx'.mono]
  have : s.Nonempty
  grind [one_pos]
  clear h
  induction this using Finset.Nonempty.cons_induction
  rename_i i
  exact receipt _ p F hf i by simp By.grind
  rename_i ih
  simp at hf hx
  let L f' hf' hx' h' := ih hx.2 hf.2
  exact L _ F hf.1.sup hf' (.«mk» hx.1.typed hx.1.floor <| FinPlace.ScaledModel.view_sup hf.1 hf' ▸
      Ultrafilter.Series.World.has_sup.mpr mk hx.1.has hx'.has) By.grind
end
variable [NFld «K»]
-- From OAI/NumberTheory/Beal/Frobenius.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/JetBounds/JetLaws.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
open NumberField
variable {K₁} [NFld K₁] (v : FinPlace K₁) in
def _root_.FinPlace.bealFrob : Gal(K₁ / ℚ) := Classical.epsilon ν σ ∀ x : 𝓞 K₁, v.abv (σ x - x ^
    v.resPrime.val) < 1
variable {v : FinPlace «K»} {κ}
inductive _root_.FinPlace.ScaledModel.Feeds («L» : v.ScaledModel κ) («W» : «L».series.World)
    : Beal.Cut → Slot «K» → ℝ → W.Val F 𝓞 «K» → Prop
  | exact {c s t x} : W.HasTapMod c t 0 x → «L».Feeds «W» c s t x
  | add {c s t x y} : «L».Feeds «W» c s t x → «L».Feeds «W» c s t y → «L».Feeds «W» c s t B x y
  | smul {c s t x} : «L».Feeds «W» c s t x → ∀ a : 𝓞 «K», «L».Feeds «W» c s t <| a • x
  | mul {a : Angle} {s t h x y}
      (le : 4*t ≤ h) (hx : «L».RealizesProfile «W» a.left.cutFull G V a.leaf s.band up 0 h <| s.σ⁻¹
          •
      x) (hy : «L».RealizesProfile «W» a.right.cutFull G V a.leaf s.band up 0 h <| s.σ⁻¹ • y) :
      «L».Feeds «W» a.cut s t M x y
structure _root_.FinPlace.ScaledModel.TaperPack («L» : v.ScaledModel κ) (a : Angle) D H (N : ℕ)
    [NeZero N] where
  jet : Gal(«K»/ℚ) → ℝ → ℝ → a.mid.Probe «L».series F N.ModO «K»
  floor τ {t «u»} : Z «u» → «u» ≤ t → t ≤ H → Plane.probeTap 0 ≤ jet τ t «u»
  ceil τ {t «u»} : Z «u» → «u» ≤ t → t ≤ H → jet τ t «u» ≤ t.coneUp.probeTap
  stable τ {t «u»} c : Z «u» → «u» ≤ t → t ≤ H → (jet τ t «u» |>.pull 0 k .mulLeft c) ≤ jet τ t «u»
  unit τ {t «u»} c : v.abv (τ⁻¹ c) = 1 → Z «u» → «u» ≤ t → t ≤ H →
    (jet τ t «u» |>.pull 0 k .mulLeft F N.modO c) = jet τ t «u»
  supply {«W»} τ {t «u» l r} c {x y} : «L».RealizesProfile «W» a.left.cutFull G V a.leaf D up 0 l
      (τ⁻¹
      • x) → «L».RealizesProfile «W» a.right.cutFull G V a.leaf D up 0 r (τ⁻¹ • y) → Z «u» → «u» ≤ t
          →
      t ≤ H → Z l → Z r → t ≤ C 1 a.η/2 * B l r ∧ «u» ≤ C 1 a.η/2 * Min.min l r ∨ T v.resPrime.val F
      𝓞 «K» ∣ c ∧ «u» ≤ C 1 a.η/2 * B l r → W.Has G (jet τ t «u»).focus a.all 0 μ i «w» N.modO <| c
      * (x i «w» * y i «w»)
  joint {s} hne (t «u» : Gal(«K»/ℚ) → ℝ) {d} : (J Local τ s Z «u» τ ∧ «u» τ ≤ t τ ∧ t τ ≤ H) → Z d →
      (s.sup' hne ν τ jet τ F t τ <| «u» τ).defect d.coneUp.probeTap = «L».U.asymptoticConst (a.ω *
      D.len * ∑ τ ∈ s, (Max.max C F t τ d 0 + Max.max C F «u» τ d 0))
abbrev _root_.FinPlace.sweepTile (v : FinPlace «K») := Nat.ModO «K» μ v.resPrime.val
structure _root_.FinPlace.ScaledModel.SweepPack («L» : v.ScaledModel κ) (c : Beal.Cut) «P» H where
  N : ℕ
  [ne : NeZero N]
  jet : Slot «K» → ℝ → c.J.Probe «L».series F N.ModO «K»
  floor s {t} : s.band ≤ «P» → Z t → t ≤ H → Plane.probeTap 0 ≤ jet s t
  ceil s {t} : s.band ≤ «P» → Z t → t ≤ H → jet s t ≤ t.coneUp.probeTap
  stable s {t} a : s.band ≤ «P» → Z t → t ≤ H → X jet s t pull 0 (k .mulLeft a) ≤ jet s t
  supply {«W»} s {t x} : «L».Feeds «W» c s t x → s.band ≤ «P» → Z t → t ≤ H → W.Has G X jet s t
    focus c.I 0 μ i «w» N.modO G x i «w»
  defect s {t «u»} : s.band ≤ «P» → Z «u» → «u» ≤ t → t ≤ H →
    X jet s t defect G jet s «u» = «L».U.asymptoticConst M M M c.J.mass 2 s.band.len C t «u»
  joint {s : Finset _} {h} (y : v.sweepTile → _) (lift : Q x Nat.modO _ F y x = x) :
    (J Local i s i.band ≤ «P») → (s : Set <| Slot «K»).Pairwise (μ i j i.σ = j.σ →
      Disjoint T i.band F Set ℝ j.band) → Z h → h ≤ H →
    let tap : Ultrafilter.Series.Read «L».series k Cone.Sector.atom c.J _ := h.coneUp.readTap k id
    (tap ⊔ s.sup ν i X jet i H read μ _ x N.modO F y x).cost =
      tap.cost + «L».U.asymptoticConst M M M c.J.mass 2 (∑ i ∈ s, i.band.len) C H h
attribute [instance] FinPlace.ScaledModel.SweepPack.ne
abbrev _root_.Spectral.Input.overlapCoords (s : Spectral.Input «K») := s.Rows ⊕ Fin 2
structure _root_.FinPlace.ScaledModel.LeafPack («L» : v.ScaledModel κ) (hk : OVal κ) (s :
    Spectral.Input «K») I t loss where
  N : ℕ
  [ne : NeZero N]
  probe : Cone.Sector.Probe «L».series I k s.Rows → N.ModO «K»
  floor : Plane.probeTap 0 ≤ probe
  «cap»: probe.cap 0 =
      «L».U.asymptoticConst M I.mass C M M G Module.finrank ℚ «K» Real.cyclicFreq.len t M 2
      loss
  supply {«W»} (x : s.Rows → W.Val _) (htyped : Q i W.Typed I <| x i) (hfloor : Q i W.At 0 <| x i)
      (hp : W.Has probe names i «w» j N.modO W x j i «w») τ :
      «L».RealizesProfile «W» I.cutFull G X Real.cyclicFreq.scale J C κ 2 By.positivity up 0 t <|
          τ⁻¹ • x F
      s.slot τ
attribute [instance] FinPlace.ScaledModel.LeafPack.ne
structure _root_.FinPlace.ScaledModel.FlagOverlap («L» : v.ScaledModel κ) hk (s : Spectral.Input
    «K»)
    (c : Beal.Cut) d U₀ U loss (N : ℕ) [NeZero N] where
  probe : c.J.Probe «L».series k s.overlapCoords → N.ModO «K»
  floor : Plane.probeTap F Real.coneUp d ≤ probe
  ceil : probe ≤ Plane.probeTap F Real.coneUp B d U
  le_cap: «L».U.asymptoticConst M c.J.mass (Module.finrank ℚ «K» * (2 * Real.cyclicFreq.len * U₀ +
      V s.flag v
      psi Real.cyclicFreq + 2 * Real.cyclicFreq.width * s.δ v) - 2 *
          Real.cyclicFreq.width * Real.log w v.abv discr «K» - 4 *
      loss) ≤ probe.cap d.coneUp
  by_marker {«W»} (x : s.overlapCoords → W.Val _)
      : (Q i W.HasTapMod c d 0 <| x i) → (Q τ «L».Feeds «W» c ⟨τ,
          Real.cyclicFreq.scale κ hk⟩ B d U F x w
          .inl
          s.slot τ) → W.Has G probe.focus c.I 0 names i «w» j N.modO W x j i «w»
  by_taps {«W» : «L».series.World} (x : s.overlapCoords → W.Val _) : (Q i W.HasTapMod c d 0 <| x i)
      →
      (Q i W.HasTapMod c B d U 0 <| x F .inl i - S j s.L i j • x F .inr j) → W.HasTapMod c B d B U₀
      J C V s.flag v «w» 2 0 (S j V s.flag v α j • x F .inr j) → W.HasTapMod c B d C U₀ J C V s.flag
      v «w» 2 0 (S j V s.flag v β j • x F .inr j) → W.Has G probe.focus c.I 0 names i «w» j N.modO W
      x j i «w»
class _root_.JetAPI «K» [NFld «K»] [IsGalois ℚ «K»] where
  taper {v : FinPlace «K»} {κ} («L» : v.ScaledModel κ) (hk : OVal κ)
      (hu : v.abv F discr «K» = 1) a (D : Band) (simple : D.hi ≤ v.resPrime.val * D.lo)
      H (pos : OVal H) (low : H * D.hi ≤ κ * Real.log v.resPrime.val)
      N [NeZero N] : v.resPrime.val ^ 2 ∣ N → Nonempty («L».TaperPack a D H N)
  sweep {v : FinPlace «K»} {κ} («L» : v.ScaledModel κ) (hk : OVal κ)
      (hu : v.abv F discr «K» = 1) c («P» : Band) (simple : P.hi ≤ v.resPrime.val * P.lo)
      H : OVal H → Nonempty W «L».SweepPack c «P» H
  flagOverlap s (v : FinPlace «K») U₀ : V s.flag v «w» /2 ≤ U₀ → E loss Z loss ∧ (tail t
      Filter.atTop ∀ {κ} («L» : v.ScaledModel κ) hk I, Nonempty <| «L».LeafPack hk s I t loss) ∧
          tail U
      Filter.atTop E q OVal q ∧ ∀ {κ} («L» : v.ScaledModel κ) hk N [NeZero N] (_ : q ∣ N) c d (_ : Z
      d), Nonempty <| «L».FlagOverlap hk s c d U₀ U loss N
  realizesProfile_frob {v : FinPlace «K»} {κ} {«L» : v.ScaledModel κ} (hk : OVal κ) (hu : v.abv F
      discr «K» = 1) {g} (hg : g.Window 0) (low : Q r OVal r → r * g r ≤ κ * Real.log
      v.resPrime.val) {«W» c x} : «L».RealizesProfile «W» c (g M v.resPrime.val ·) x →
      «L».RealizesProfile «W» c g (v.bealFrob • x)
  feeds_frob {v : FinPlace «K»} {κ} {«L» : v.ScaledModel κ} (hk : OVal κ) (hu : v.abv F discr «K» =
      1)
      {g} (hg : g.Window 0) {s a t} (ha : Z a) (ht : a ≤ t) (low : Q r OVal r → r * C F g r a ≤ κ *
      M 2 F Real.log v.resPrime.val) (le : Q r OVal r → g M v.resPrime.val r ≤ s.band.up a t r) {«W»
      c x} : «L».Feeds «W» c s t x → W.HasTapMod c a 0 x → «L».RealizesProfile «W» c g (v.bealFrob •
      s.σ⁻¹ • x)
  covers {v : FinPlace «K»} {κ} {«L» : v.ScaledModel κ} (hk : OVal κ) (hu : v.abv F discr «K» = 1)
      {ι
      : Type} [Finite ι] {D : ι → Band} {t} (ht : Z t) (cover : J OVal r E i ∃ n : ℤ, T
          v.resPrime.val ℝ ^ n * r ∈ D i) (low : Q i t * V D i hi ≤ κ * Real.log v.resPrime.val)
              {«W» I
      x} : (∀ (σ : Gal(«K»/ℚ)) i, «L».RealizesProfile «W» F Cone.Sector.cutFull I G V D i up 0 t <|
          σ
      • x) → W.At t.coneUp μ i «w» v.resPrime.val.modO G x i «w»
-- Revised for ShortFLT9, adapted from OpenAI.
open NumberField
variable {«L» : v.ScaledModel κ} {«W» : «L».series.World} {s t c α} {z : α →
    «W».Val F 𝓞 «K»} {d}
theorem _root_.FinPlace.ScaledModel.RealizesProfile.untwist {τ : Gal(«K»/ℚ)} {x} (hx :
    «L».RealizesProfile «W» s t <| τ⁻¹ • x) : W.Typed s.I x ∧ W.At 0 x := smul_inv_smul τ x ▸
    ⟨hx.typed.map μ _ z τ • z, hx.floor.map μ _ z τ • z⟩
local notation "names" => «L».Feeds «W» c s t
@[simp] theorem _root_.FinPlace.ScaledModel.Feeds.zero : mk names := .exact
    Ultrafilter.Series.World.hasTapMod_zero
theorem _root_.FinPlace.ScaledModel.Feeds.pointwise_sum (h : J Local i d names <| z i) :
    names <| μ j «w» L i d W z i j «w» := by
  suffices names <| L i d _ by simpa [← Finset.sum_apply]
  classical
  induction d using Finset.induction_on
  simp
  rename_i i _ hi _
  simpa [hi.sum_insert] using X h i By.simp add By.simp_all
open Matrix
theorem _root_.Nat.Packet.feeds_out («P» : Nat.Packet.infer1.infer2) (x : W.Val _) (a : d) {h} (le :
    4*t
    ≤ h) (hx : R b «k» «L».RealizesProfile «W» w Cone.Sector.cutFull P.angle.side b G V P.angle.leaf
    s.band up 0 h μ i «w» s.σ⁻¹ • P.sig a b «k» G x i «w») («k» : Fin c) : «L».Feeds «W» P.angle.cut
        s
    t μ i «w» P.out a «k» <| x i «w» := by
  let y b i «w» := P.leaf a K sig x i «w» a b
  let z b i «w» := P.stage.M *ᵥ y b i «w»
  have hy j l : «L».Feeds .. := .mul le G hx Bool.false j <| hx Bool.true l
  have hz j l : «L».Feeds «W» P.angle.cut s t μ i «w» z Bool.false i «w» j * z Bool.true i «w» l
  simp [z, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine FinPlace.ScaledModel.Feeds.pointwise_sum cap FinPlace.ScaledModel.Feeds.pointwise_sum cap J
  simp_rw [mul_mul_mul_comm]
  exact hy .. |>.smul _
  unfold Nat.Packet.out Nat.Stage.gate
  refine FinPlace.ScaledModel.Feeds.pointwise_sum cap FinPlace.ScaledModel.Feeds.pointwise_sum cap J
  split_ifs
  tauto
  exact hz .. |>.smul P.stage.δ
  exact .exact Ultrafilter.Series.World.hasTapMod_zero
