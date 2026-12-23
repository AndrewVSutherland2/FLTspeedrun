import OAI.NumberTheory.Beal.Packet
import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
-- From OAI/NumberTheory/Beal/Frobenius.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/JetBounds/JetLaws.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith
section
variable {«K»} [Field «K»] [NumberField «K»] (v : FinPlace «K»)

/-- Choice of arithmetic Frobenius (arbitrary if there is none). -/
def frob : Gal(«K»/ℚ) := Classical.epsilon ν σ ∀ x : 𝓞 «K», v.abv (σ x - x ^ v.resPrime.val) < 1

theorem frob_spec [IsGalois ℚ «K»] : ∀ x : 𝓞 «K», v.abv (frob v x - x ^ v.resPrime.val) < 1 := by
  -- Similarly to the relative version in Transcendence/Arith/Place/Unramified.lean.
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(«K»/ℚ) v.asIdeal
  suffices ∃ σ : Gal(«K»/ℚ), ∀ x : 𝓞 «K», v.abv (σ x - x ^ v.resPrime.val) < 1 from
    Classical.epsilon_spec this
  use σ, ν x (v.abv_lt_one_iff <| σ • x - x ^ v.resPrime.val).mpr <| hσ x
end
open ProbeCalculus Cone Filter Profile

variable {«K» : Type} [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {κ}

/-! ### Marker propagation -/

/-- Syntactic supply of two jet layers on the slot's band, through
height `t` from floor zero, across sector `cut.J`. Slot action:
reads `s.σ⁻¹ • x`. -/
inductive ScaledModel.Feeds (L : ScaledModel v κ) («W» : World L.series)
    : Cut → Slot «K» → ℝ → W.Val (k 𝓞 «K») → Prop
  | exact {c s t x} : W.HasTapMod c t 0 x → L.Feeds «W» c s t x
  | add {c s t x y} : L.Feeds «W» c s t x → L.Feeds «W» c s t y → L.Feeds «W» c s t B x y
  | smul {c s t x} : L.Feeds «W» c s t x → ∀ a : 𝓞 «K», L.Feeds «W» c s t <| a • x
  | mul {a : Angle} {s t h x y }
      (le : 4*t ≤ h) (hx : L.RealizesProfile «W» F .full a.left (a.leaf s.band |>.up 0 h)
          <| s.σ⁻¹ • x)
      (hy : L.RealizesProfile «W» F .full a.right (a.leaf s.band |>.up 0 h) <| s.σ⁻¹ • y) :
      L.Feeds «W» a.cut s t <| x * y
/-! ### Unramified taper -/
namespace ScaledModel
/-- One low-energy band, a one-layer and two-layer jet at given
heights jointly. On bringing the floor up to d, we can still count
all the capacities above d in every slot simultaneously. -/
structure TaperPack (L : ScaledModel v κ) (a : Angle) D H (N : ℕ) [NeZero N] where
  /-- First height: one layer. Second height: both layers. -/
  jet : Gal(«K»/ℚ) → ℝ → ℝ → Probe L.series a.mid k ModO «K» N
  floor τ {t «u»} : Z «u» → «u» ≤ t → t ≤ H → Probe.tap 0 ≤ jet τ t «u»
  ceil τ {t «u»} : Z «u» → «u» ≤ t → t ≤ H → jet τ t «u» ≤ Probe.tap F up t
  stable τ {t «u»} c : Z «u» → «u» ≤ t → t ≤ H →
    (jet τ t «u»).pull 0 (k .mulLeft c) ≤ jet τ t «u»
  unit τ {t «u»} c : v.abv (τ⁻¹ c) = 1 → Z «u» → «u» ≤ t → t ≤ H →
    (jet τ t «u»).pull 0 (k .mulLeft <| modO N c) = jet τ t «u»
  supply {«W» } τ {t «u» l r} c
      {x y } :
    L.RealizesProfile «W» F .full a.left (a.leaf D |>.up 0 l) (τ⁻¹ • x) →
    L.RealizesProfile «W» F .full a.right (a.leaf D |>.up 0 r) (τ⁻¹ • y) →
    Z «u» → «u» ≤ t → t ≤ H →
    Z l → Z r →
    t ≤ C 1 a.η/2 * B l r ∧ «u» ≤ C 1 a.η/2 * min l r ∨
      T v.resPrime.val F 𝓞 «K» ∣ c ∧ «u» ≤ C 1 a.η/2 * B l r →
    W.Has (jet τ t «u» |>.focus a.all 0) μ i «w» modO N <| c * (x i «w» * y i «w»)
  joint {s } hne
      (t «u» : Gal(«K»/ℚ) → ℝ) {d } :
    (J Local τ s Z «u» τ ∧ «u» τ ≤ t τ ∧ t τ ≤ H) →
    Z d →
    (s.sup' hne ν τ jet τ F t τ <| «u» τ).defect w Probe.tap up d =
      Asymptotic.const L.U (a.ω * D.len *
        ∑ τ ∈ s, (max C F t τ d 0 + max C F «u» τ d 0))

/-! ### Unramified dither during sweeps -/

abbrev sweepTile (v : FinPlace «K») := ModO «K» <| v.resPrime.val ^ 2

/-- Several possibly high-energy slots. The precision is no longer
fixed in advance; we get saturation on *any* lift of a fresh tile. -/
structure SweepPack (L : ScaledModel v κ) (c : Cut) «P» H where
  N : ℕ
  [ne : NeZero N]
  jet : Slot «K» → ℝ → Probe L.series c.J k ModO «K» N
  floor s {t} : s.band ≤ «P» → Z t → t ≤ H → Probe.tap 0 ≤ jet s t
  ceil s {t} : s.band ≤ «P» → Z t → t ≤ H → jet s t ≤ Probe.tap F up t
  stable s {t} a : s.band ≤ «P» → Z t → t ≤ H →
    X jet s t pull 0 (k .mulLeft a) ≤ jet s t
  supply {«W» } s {t x } :
    L.Feeds «W» c s t x →
    s.band ≤ «P» → Z t → t ≤ H →
    W.Has (jet s t |>.focus c.I 0) μ i «w» modO N <| x i «w»
  defect s {t «u»} : s.band ≤ «P» → Z «u» → «u» ≤ t → t ≤ H →
    X jet s t defect G jet s «u» = Asymptotic.const L.U M M M c.J.mass 2 s.band.len C t «u»
  joint {s : Finset _} {h} (y : sweepTile v → 𝓞 «K»)
      (lift : Q x modO _ F y x = x) :
    (J Local i s i.band ≤ «P») →
    (s : Set <| Slot «K»).Pairwise (μ i j i.σ = j.σ →
      Disjoint T i.band F Set ℝ j.band) →
    Z h → h ≤ H →
    let tap : Read L.series k Env.atom c.J _ := Read.tap F up h k id
    (tap ⊔ s.sup ν i jet i H |>.read μ _ x modO N <| y x).cost =
      tap.cost + Asymptotic.const L.U M M M c.J.mass 2 (∑ i ∈ s, i.band.len) C H h
attribute [instance] SweepPack.ne

/-! ### Portal -/

abbrev overlapCoords (s : Spectral.Input «K») := s.Rows ⊕ Fin 2

/-- Ordinary markers (one leaf family) and capacity accounting
for self-overlap among all slots simultaneously. -/
structure LeafPack (L : ScaledModel v κ) (hk : OVal κ) (s : Spectral.Input «K»)
    I t loss where
  N : ℕ
  [ne : NeZero N]
  probe : Probe L.series I k s.Rows → ModO «K» N
  floor : Probe.tap 0 ≤ probe
  «cap»: probe.cap 0 = Asymptotic.const L.U M I.mass C M M G Module.finrank ℚ «K» s.band.len t M 2
      loss
  supply {«W» } (x : s.Rows → W.Val _)
      (htyped : Q i W.Typed I <| x i) (hfloor : Q i W.At 0 <| x i)
      (hp : W.Has probe names i «w» j modO N <| x j i «w») τ :
    L.RealizesProfile «W» F .full I G (s.band.scale J C κ 2 <| by positivity).up 0 t
        <| τ⁻¹ • x F s.slot τ
attribute [instance] LeafPack.ne

/-- Overlap between the jet supplied by leaf markers, and flag basis taps. -/
structure FlagOverlap (L : ScaledModel v κ) hk (s : Spectral.Input «K»)
    (c : Cut) d U₀ U loss (N : ℕ) [NeZero N] where
  probe : Probe L.series c.J k overlapCoords s → ModO «K» N
  floor : Probe.tap F up d ≤ probe
  ceil : probe ≤ Probe.tap F up B d U
  le_cap: Asymptotic.const L.U M c.J.mass (Module.finrank ℚ «K» * (2 * s.band.len * U₀
      + V s.flag v psi s.band +
        2 * s.band.width * s.δ v) -
      2 * s.band.width * Real.log w v.abv discr «K» -
      4 * loss) ≤ probe.cap F up d
  by_marker {«W» } (x : overlapCoords s → W.Val _)
      : (Q i W.HasTapMod c d 0 <| x i) → (Q τ L.Feeds «W» c ⟨τ, s.band.scale κ hk⟩ B d U <| x
          <| .inl <| s.slot τ) → W.Has G probe.focus c.I 0 names i «w» j modO N <| x j i «w»
  by_taps {«W» : World L.series} (x : overlapCoords s → W.Val _)
      : (Q i W.HasTapMod c d 0 <| x i) → (Q i W.HasTapMod c B d U 0 <| x
          F .inl i - S j s.L i j • x F .inr j) → (W.HasTapMod c B d B U₀ J C V s.flag v «w»  2 0
        <| S j V s.flag v α j • x F .inr j) → (W.HasTapMod c B d C U₀ J C V s.flag v «w»  2 0
        <| S j V s.flag v β j • x F .inr j) → W.Has G probe.focus c.I 0 names i «w» j modO N
            <| x j i «w»
end ScaledModel

/-! ### Interface -/

class JetAPI «K» [Field «K»] [NumberField «K»] [IsGalois ℚ «K»]  where
  taper {v : FinPlace «K»} {κ } (L : ScaledModel v κ) (hk : OVal κ)
      (hu : v.abv F discr «K» = 1) a (D : Band) (simple : D.hi ≤ v.resPrime.val * D.lo)
      H (pos : OVal H) (low : H * D.hi ≤ κ * Real.log v.resPrime.val)
      N [NeZero N] : v.resPrime.val ^ 2 ∣ N → Nonempty (L.TaperPack a D H N)
  sweep {v : FinPlace «K»} {κ } (L : ScaledModel v κ) (hk : OVal κ)
      (hu : v.abv F discr «K» = 1) c («P» : Band) (simple : P.hi ≤ v.resPrime.val * P.lo)
      H : OVal H → Nonempty W L.SweepPack c «P» H
  flagOverlap s (v : FinPlace «K»)
      U₀ : V s.flag v «w» /2 ≤ U₀ → E loss Z loss ∧
    (tail t atTop ∀ {κ } (L : ScaledModel v κ) hk I,
      Nonempty <| L.LeafPack hk s I t loss) ∧
    tail U atTop E q OVal q ∧
      ∀ {κ } (L : ScaledModel v κ) hk
        N [NeZero N] (_ : q ∣ N) c d (_ : Z d),
        Nonempty <| L.FlagOverlap hk s c d U₀ U loss N
  /-- Frobenius shift of ordinary windows at low energy. -/
  realizesProfile_frob {v : FinPlace «K»} {κ } {L : ScaledModel v κ} (hk : OVal κ)
      (hu : v.abv F discr «K» = 1) {g } (hg : Window 0 g)
      (low : Q r OVal r → r * g r ≤ κ * Real.log v.resPrime.val)
      {«W» c x } :
    L.RealizesProfile «W» c (g <| v.resPrime.val * ·) x →
    L.RealizesProfile «W» c g (frob v • x)
  /-- Frobenius shift of marker supplies: twice the energy budget. -/
  feeds_frob {v : FinPlace «K»} {κ } {L : ScaledModel v κ} (hk : OVal κ)
      (hu : v.abv F discr «K» = 1) {g } (hg : Window 0 g)
      {s a t } (ha : Z a) (ht : a ≤ t)
      (low : Q r OVal r → r * C F g r a ≤ κ * M 2 F Real.log v.resPrime.val)
      (le : Q r OVal r → g M v.resPrime.val r ≤ s.band.up a t r)
      {«W» c x } :
    L.Feeds «W» c s t x → W.HasTapMod c a 0 x →
    L.RealizesProfile «W» c g (frob v • s.σ⁻¹ • x)
  /-- Saturation of ordinary windows on conjugates. -/
  covers {v : FinPlace «K»} {κ } {L : ScaledModel v κ} (hk : OVal κ)
      (hu : v.abv F discr «K» = 1) {ι : Type} [Finite ι] {D : ι → Band} {t } (ht : Z t)
      (cover : Q r OVal r → ∃ (i : ι) (n : ℤ), T v.resPrime.val ℝ ^n * r ∈ D i)
      (low : Q i t * V D i hi ≤ κ * Real.log v.resPrime.val)
      {«W» I x } :
    (∀ (σ : Gal(«K»/ℚ)) i, L.RealizesProfile «W» F .full I (D i |>.up 0 t) <| σ • x) →
    W.At F up t μ i «w» modO v.resPrime.val <| x i «w»
