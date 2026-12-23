-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.SpectralBound.GlobalEstimate
import OAI.NumberTheory.Beal.JetBounds.MarkerReadings
import OAI.NumberTheory.Beal.ProbeCalculus.TapMatrix
import OAI.NumberTheory.Beal.Packet.Bounds
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
open scoped PointwiseFamily
noncomputable section
/-!
Real-valued cost increments, for ease of adding up deterministic bounds.
See `OAI.NumberTheory.Beal.WindowPrice.Standard`.
-/

namespace OAI.NumberTheory.Beal.SpectralBound
section
open ProbeCalculus WindowPrice Cone Filter Profile
section
variable {ι «u»} {L : Series «u»}
  {«X» : ι → Type} [ΣK i Finite «X»] [ΣK i Nonempty «X»] {A : Q i Env F «X» i}
def Afford («R» «B» : Read L A) (d : ℝ)  := R.UB «B» <| Asymptotic.const «u» d

namespace Afford
variable {«R» R' «B» B' : Read L A} {d d'}
theorem mono : Afford «R» «B» d → R' ≤ «R» → «B» ≤ B' → Afford R' B' d := Read.UB.mono
section
variable (h : Afford «R» «B» d)
include h
theorem weaken (hle : d ≤ d') : Afford «R» «B» d' :=
  Read.UB.weaken h <| Asymptotic.const_le.mpr hle
theorem trans (h' : Afford «B» B' d') : Afford «R» B' <| d+d' := by
  grind [Afford, map_add, Read.UB.trans]

theorem attach : Afford («R» ⊔ «B») «B» d :=
  by
  apply Read.UB.sup_right h «B» |>.mono le_rfl
  simp
end

variable {«J»} [Fintype «J»] {f : «J» → Read L A}
theorem sum {c : «J» → ℝ} (h : Q j Afford F f j «B» <| c j) :
    Afford F Finset.univ.sup f «B» <| S j c j := by
  rw [Afford, map_sum]
  apply (Read.ub_finset_sup μ j _ h j).mono le_rfl
  simp

theorem many (h: Q j Afford F f j «B» d): Afford F Finset.univ.sup f «B» <| Fintype.card «J»
    * d:= by
  simpa using sum h

/-- A saving on one read among many. -/
theorem one {a } (h : Q j Afford F f j «B» d) (h' : E j Afford F f j «B» <| d - a) :
    Afford F Finset.univ.sup f «B» <| Fintype.card «J» * d - a := by
  classical
  obtain ⟨j,hj⟩ := h'
  have hs := sum («B» := «B») (f := f) (c := (d - if · = j then a else 0)) <| by
    intro i
    split
    grind
    simpa using h i
  simp_all

variable {Y : ι → Type} [ΣK i Finite Y] [ΣK i AddCommGroup Y]
    {I g}

theorem base (hg : tail i «u» V A i Typed I <| g i)
    («P» : Probe L I Y) : Probe.tap 0 ≤ «P» → P.cap 0 = Asymptotic.const «u» d → Afford (A := A)
        F P.read g ⊥ d :=
  by
  grind [Afford, Probe.defect_tap_right, Probe.read_ub_bot]
end Afford
end

open NumberField OAI.NumberTheory.Transcendence.Arith MeasureTheory
/-- Saving a profile's integral on a window. -/
theorem Afford.win {K } [Field K] [NumberField K] {v κ }
    {L : ScaledModel v κ} [L.WindowLaws] {«X» } [Finite «X»] [Nonempty «X»] {A : Env «X»}
    («w»: Win K A) D {h } (hh: Z h) {«B» g } (hg : Window 0 g) (hle : Q r OVal r → g r ≤ D.up 0 h r)
    (hs : R «W» x W.Sees «B» x →
      L.RealizesProfile «W» w.cut g μ i ω w.x <| x i ω) :
    Afford (w.read L D h 0) «B» <| w.cut.J.mass * (D.len * h - ∫ r, g r ∂logHaar) := by
  rw [Win.read, Band.lid_zero]
  apply (Probe.read_ub w.glob_typed (L.view w.cut Shape.id 0 <| D.up 0 h)
      (L.view w.cut Shape.id 0 g) |>.mono le_rfl
          <| Read.le_iff.mpr names «W» x hx World.sees_read w.glob_typed |>.mpr mk hx.assigns
          (names «W» x hx hs «W» x hx |>.has) «W» x
        hx).weaken _
  have hc := L.view_cap_up (c := w.cut) (a := 0) (t := h) D
  rw [up_zero, max_eq_right hh, sub_zero, Probe.cap_zero] at hc
  rw [Probe.defect_of_ge <| L.view_mono hg.toRadial (D.window_up ..).toRadial hle,
    hc, ← Probe.cap_zero, L.view_cap_zero hg, Nat.card_unique, Nat.cast_one, one_mul,
    ← map_sub, mul_assoc,  mul_sub]
end

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
  NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators
variable {K} [Field K] [NumberField K] {s : Input K} {q A} [Fintype A]
  {«S» : State s q A} {v : FinPlace K}
section
theorem Scene.flagH_mem (z : Scene s) i : flagH s z.U z.t v i ∈ Set.Icc 0 z.U :=
  Act.mix_h_mem s v F sub_nonneg.mpr V z.flag_lt v le V z.flag_add_lt v le <| .inl i

open Matrix
variable {κ} {L : ScaledModel v κ} {«W» : World L.series}
section
variable («W» : World L.series)
def Tapped (c : Cut) (d : ℝ) (m : ℕ) {«J» : Type}
    (x : W.Val k «J» → 𝓞 K)  := Q i W.HasTapMod c d m μ n «w» x n «w» i
def Flagged (z : Scene s) (c : Cut) (d : ℝ)
    (x : W.Val k Coord s.m → 𝓞 K)  :=
  Q i W.HasTapMod c (d + flagH s z.U z.t v i) 0
    μ n «w» (cipherFlag s v *ᵥ x n «w») i
end

variable {z : Scene s} {c d} {m : ℕ}
section
variable {x y : W.Val (k Coord s.m → 𝓞 K)}
theorem Tapped.left (h : Tapped «W» c d m <| x+y) (hy : Tapped «W» c d m y) : Tapped «W» c d m x :=
  add_sub_cancel_right x y ▸ ν i h i |>.sub <| hy i

theorem Flagged.left (h: Flagged «W» z c d <| x+y)
    (hy: Flagged «W» z c d y): Flagged «W» z c d x:= by
  rw [← add_sub_cancel_right x y]
  intro i
  simp only [Pi.sub_apply, mulVec_sub]
  exact h i |>.sub <| hy i

theorem Flagged.basal (h : Flagged «W» z c d x) : Tapped «W» c d 0 x :=
  V World.hasTapMod_mulVec_iff Res cipherFlag_unit mp
    ν i h i |>.mono <| le_add_of_nonneg_right (z.flagH_mem i).1

theorem flagged_iff :
    Flagged «W» z c d x ↔
      (Q i W.HasTapMod c B d z.U 0 μ n «w» cipherVal s G x n «w» i) ∧
        Q i W.HasTapMod c (d + flagH s z.U z.t v F .inr i) 0
          μ n «w» flagVal s v G x n «w» i := by
  simp only [Flagged, cipherFlag_mulVec, Sum.forall]
  rfl

theorem flagged_of_at (ht : W.Typed c.I x) (hf : W.At 0 x)
    {H } : W.At F up H x → d + z.U ≤ H → Flagged «W» z c d x := by
  intro ha hle i
  let f := ν p (cipherFlag s v *ᵥ p) i
  apply World.hasTapMod_of_at F ht.map _ F hf.map _ <| ha.map k f
  intro _ _
  simpa using add_le_add_right (z.flagH_mem ..).2 d |>.trans hle
end

variable {«J» : Type}
/-- Coordinatewise reduction. -/
def residue m : («J» → 𝓞 K) →+ «J» → ModO K m where
  toFun x i := modO m <| x i
  map_zero' := funext <| by simp
  map_add' _ _ := funext <| by simp

variable [NeZero m]
theorem tapped_iff [Finite «J»] {x : W.Val k «J» → 𝓞 K} (ht : W.Typed c.I x) (hf : W.At 0 x) :
    Tapped «W» c d m x ↔ W.Has (Probe.mask (I := c.I) c.J 0 <| up d)
      μ n «w» residue m <| x n «w» := by
  rw [World.has_mask_pi c.le]
  exact forall_congr' ν i World.hasTapMod_iff_mod
    (ht.map μ _ a a i) <| hf.map μ _ a a i

variable {x y hk}
/-- Portal probe on y, from flagging x+y, feeding x, tapping y basally. -/
theorem Flagged.flagOverlap («P» : L.FlagOverlap hk s c d z.t z.U F z.loss v m) : (Flagged «W» z c d
    <| x + y) → Tapped «W» c d 0 y → (Q τ L.Feeds «W» c ⟨τ, s.band.scale κ hk⟩ B d z.U
      μ n «w» x n «w» <| .inl <| s.slot τ) → W.Has G P.probe.focus c.I 0 μ n «w» residue m
          <| y n «w» :=
  by
  intro h hy feed
  suffices hp : W.Has .. by
    rw [← add_sub_cancel_left x y]
    simp only [Pi.sub_apply, map_sub]
    exact hp.sub <| P.by_marker _ F h.basal.left hy feed
  obtain ⟨hc,hf⟩ := flagged_iff.mp h
  apply P.by_taps _ h.basal
  assumption
  all_goals
    first | apply hf 0 |>.congr | apply hf 1 |>.congr
    exact .of_forall ν n funext ν «w» rfl
end

namespace Eval
variable {L : ScaledModel v S.κ} {«W» : World L.series}
  {x y : W.Val (k S.P.Assign)} {z : Scene s} {m H}

section
variable («W» : World L.series) (j : A × Fin q) (x : W.Val k S.P.Assign)
def «X» :
    W.Val k Coord s.m → 𝓞 K := μ n «w» S.X j <| x n «w»
def «Z» :
    W.Val k Coord s.m → 𝓞 K := μ n «w» S.Z j <| x n «w»
end

open Calibration.State (archive flagTest mixTest)
theorem sees_archive :
    W.Sees F S.archive.read L x ↔
      W.Sees F S.oldMarks.read L x ∧
      (Q j Tapped «W» S.P.angle.cut F S.d j.1 0 <| «X» «W» j x) ∧
      Q j Tapped «W» S.P.angle.cut F S.d j.1 0 <| «Z» «W» j x := by
  rw [archive, Test.read_add, World.sees_sup, State.sees_taps]
  apply and_congr_right
  intro hx
  rw [and_iff_right hx.assigns, ← forall_and]
  apply forall_congr'
  intro
  rw [Sum.forall]
  simp only [State.resp_idle]
  simp only [Act.idle, add_zero]
  rfl

theorem sees_mix :
    W.Sees (S.mixTest z.U z.t v |>.read L) x ↔
      W.Sees F S.oldMarks.read L x ∧ W.Sees F S.newMarks.read L x ∧
      (Q j Flagged «W» z S.P.angle.cut F S.d j.1 <| «X» «W» j x + «Z» «W» j x) ∧
      Q j Tapped «W» S.P.angle.cut F S.d j.1 0 <| «Z» «W» j x := by
  rw [mixTest, State.marks, add_assoc, Test.read_add, World.sees_sup]
  apply and_congr_right
  intro hx
  rw [Test.read_add, World.sees_sup, State.sees_taps, and_iff_right hx.assigns]
  apply and_congr_right
  intro
  rw [← forall_and]
  apply forall_congr'
  intro
  rw [Sum.forall]
  simp only [State.resp_mix, ← cipherFlag_mulVec]
  simp only [Act.mix, Sum.elim_inl, Sum.elim_inr, add_zero]
  rfl

/-- Splicing recovers archive. -/
theorem archive_unswap : W.Assigns (k S.P.env) x → (W.Sees
    F S.archive.read L μ n «w» S.splice G x n «w» <| y n «w») → (W.Sees
    F S.archive.read L μ n «w» S.splice G y n «w» <| x n «w») → W.Sees F S.archive.read L x :=
  by
  intro hx h₁ h₂
  rw [sees_archive, State.oldMarks, Packet.sees_markers] at h₁ h₂ ⊢
  use mk hx J, h₁.2.1, h₂.2.2
  rintro ⟨a,i|i⟩
  tauto
  tauto

/-- Current markers give feeds on primed X packets. Works also at any
changed depth (used in neutral substitution). -/
theorem feeds_scaled {r t } (h : W.Sees (S.newMarks.scale r |>.read L) x)
    j (le : 4*t ≤ r*S.top) τ :
    L.Feeds «W» S.P.angle.cut ⟨τ,S.band⟩ t
      μ n «w» S.X j G x n «w» <| .inl <| s.slot τ := by
  simp only [State.newMarks_eq_sum, map_sum, Packet.scale_marker, Test.read_sum,
    World.sees_finset_sup, Packet.sees_marker] at h
  apply ScaledModel.Feeds.pointwise_sum
  intro a _
  exact S.P.feeds_out x _ le
    (by simp_all) _ |>.smul _

theorem archive_of_mix : W.Sees (S.mixTest z.U z.t v |>.read L) x → W.Sees F S.archive.read L x :=
    by
  intro h
  obtain ⟨ho, -, hf,hz⟩ := sees_mix.mp h
  exact sees_archive.mpr ⟨ho, ν j hf j |>.basal.left <| hz j, hz⟩

set_option maxHeartbeats 800000 in
theorem flag_unswap : Ready z «S» m H → W.Assigns (k S.P.env) x → W.Assigns
    (k S.P.env) y → (W.Sees (S.mixTest z.U z.t v |>.read L) μ n «w» S.splice G x n «w»
    <| y n «w») → (W.Sees F S.archive.read L μ n «w» S.splice G y n «w» <| x n «w») →
        W.At F up H y →
    W.Sees (S.flagTest z.U z.t v |>.read L) x :=
  by
  have auxLemma (hx : W.Assigns G Function.const _ S.P.env x)
    (h : W.Sees F S.newMarks.read L μ n «w» S.splice G x n «w» <| y n «w») :
    W.Sees F S.newMarks.read L x
  simp only [State.newMarks_eq_sum, Test.read_sum, World.sees_finset_sup, Packet.sees_marker] at h ⊢
  use hx, μ a ha mk hx μ τ ht mk hx h.2 a ha |>.2 τ ht |>.2
  intro hr hx hy h₁ h₂ ha
  obtain ⟨ho, -, hz⟩ := sees_archive   (x := x).mp
    <| archive_unswap  hx F archive_of_mix h₁ h₂
  obtain ⟨-, hn, hf, -⟩ := sees_mix   («W» := «W»).mp h₁
  have hLocal : W.Sees (S.flagTest z.U z.t v |>.read L) x ↔
    W.Sees F S.oldMarks.read L x ∧ W.Sees F S.newMarks.read L x ∧
    (Q j Flagged «W» z S.P.angle.cut F S.d j.1 <| «X» «W» j x) ∧
    Q j Tapped «W» S.P.angle.cut F S.d j.1 0 <| «Z» «W» j x
  rw [flagTest, State.neutralTest, add_assoc, State.lockTest, add_right_comm ..,
    S.flagTaps_eq z.U, State.marks, add_assoc, Test.read_add, World.sees_sup]
  apply and_congr_right
  intro hx
  simp only [Test.read_add, World.sees_sup, Test.read_sum, World.sees_finset_sup,
    State.sees_ask, hx.assigns, true_and, Finset.mem_univ, forall_true_left,
    flagged_iff, forall_and]
  rfl
  refine hLocal.mpr ⟨ho, auxLemma hx hn, ν j J, hz⟩
  exact hf j |>.left <| flagged_of_at     (x := «Z» «W» j y)
      (hy.typed <| .of_forall k S.P.typed _) F hy.zero.map _
      F ha.map _ <| hr.ceil _
end Eval

namespace Eval
open Real
variable {L : ScaledModel v S.κ} {«W» : World L.series}
  {x z} {m : ℕ} [NeZero m] {H}

/-- Probe on reduced coordinate tuples, on the middle sector. -/
abbrev Middle (L : ScaledModel v S.κ) (m : ℕ) [NeZero m] :=
  Probe L.series S.P.angle.mid k Coord s.m → ModO K m
section
variable («Q» : Middle L m)
def peek (f : S.P.Assign → Coord s.m → 𝓞 K) : Read L.series k S.P.env :=
  Q.focus S.P.angle.all 0 |>.read μ _ x residue m <| f x
theorem sees_peek «Q» f :
    W.Sees G peek «Q» f x ↔
      W.Assigns (k S.P.env) x ∧
      W.Has G Q.focus S.P.angle.all 0 μ n «w» residue m <| f <| x n «w» :=
  World.sees_read <| .of_forall k S.P.typed _

theorem sees_peek_tap (hx : W.Assigns (k S.P.env) x) f :
    W.Sees G peek T w Probe.tap up H G Middle L m f x ↔
      Tapped «W» S.P.angle.cut H m μ n «w» f <| x n «w» := by
  rw [sees_peek, and_iff_right hx]
  exact (tapped_iff (c := S.P.angle.cut) (hx.typed <| .of_forall k S.P.typed f)
    <| hx.zero.map _).symm

def allowance («S» : State s q A) (m : ℕ) d H :=
  ∑ _ : Coord s.m,
    S.P.angle.ω * M C H d (Module.finrank ℚ K * log m)

theorem peek_upgrade (hle : «Q» ≤ Probe.tap F up H) {d gain }
    (hc : Asymptotic.const L.U gain ≤ Q.cap F up d) f :
    Afford G peek T w Probe.tap up H G Middle L m f G peek «Q» f <| allowance «S» m d H - gain := by
  have auxLemma d H :
    (Probe.tap <| up H : Middle L m).«cap» F up d = Asymptotic.const L.U (allowance «S» m d H)
  rw [Probe.cap, Probe.len_tap, Probe.len_tap, Asymptotic.mk_const, Asymptotic.mk_const,
    ← map_sub, Nat.card_fun, ModO.card, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow,
    Sector.dot_up, Sector.dot_up, Angle.mass_mid, Nat.card_eq_fintype_card,
    allowance, Finset.sum_const]
  grind
  apply Probe.read_ub (.of_forall k S.P.typed _) .. |>.weaken
  rw [Probe.defect_focus _ _ _ S.P.angle.mid_le, Probe.defect_of_ge hle, map_sub, ← auxLemma]
  unfold Probe.cap at *
  grind
end

abbrev Doors (z : Scene s) (L : ScaledModel v S.κ) (m : ℕ) [NeZero m] :=
  ∀ j : A × Fin q, L.FlagOverlap S.κ_pos s S.P.angle.cut F S.d j.1 z.t z.U F z.loss v m

variable («P» : Doors z L m)
/-- Archive plus overlap probes on Z. -/
def reserveReading  :=
  S.archive.read L ⊔ Finset.univ.sup ν j peek V «P» j probe <| S.Z j
theorem archive_le_reserveReading : S.archive.read L ≤ reserveReading «P» := le_sup_left

theorem afford_sup {«R» «T» «B»: Read L.series k S.P.env} {c d}: Afford «R» «B» c →
    Afford «T» «B» d →
    Afford («R» ⊔ «T») «B» B c d :=
  by
  intro h «k»
  unfold Afford
  simpa using h.sup «k»

theorem upgrade [Nonempty A] (hr : Ready z «S» m H) :
    Afford (S.archivePlus m H |>.read L) F reserveReading «P»
      <| S.denom * (S.resCost .idle m H - z.gain v) := by
  rw [mul_sub, ← S.sum_j_const <| z.gain v, S.denom_mul_resCost, ← Finset.sum_sub_distrib,
    State.archivePlus, add_comm, Test.read_add]
  refine Afford.sum J |>.attach.mono G sup_le_sup (by
    refine Read.le_iff.mpr names «W» x hx (by
      rw [State.sees_reserve, and_iff_right hx.assigns]
      apply forall_congr'
      intro
      rw [Sum.forall]
      simp only [State.resp_idle]
      rfl : W.Sees (S.reserve .idle m H |>.read L) x ↔
        Q j Tapped «W» S.P.angle.cut H m W «X» «W» j x ∧ Tapped «W» S.P.angle.cut H m
            W «Z» «W» j x).mpr ν j J
    obtain ⟨a,b⟩ := World.sees_sup.mp <| World.sees_finset_sup.mp hx |>.2 j <| Finset.mem_univ j
    use sees_peek_tap hx.assigns _ |>.mp a,sees_peek_tap hx.assigns _ |>.mp b) F
        archive_le_reserveReading «P» le_rfl
  intro j
  rw [Fintype.sum_sum_type, add_sub_assoc]
  simp only [Act.idle, add_zero]
  exact afford_sup (by
    let d := S.d j.1
    have hle : d ≤ H := le_add_of_nonneg_right z.U_pos.le |>.trans <| hr.ceil _
    rw [← sub_zero <| allowance ..]
    apply peek_upgrade w Probe.tap up d
      (Probe.tap_mono <| by simp_all) (by grind [Probe.cap]) _ |>.mono le_rfl
    apply le_trans _ <| archive_le_reserveReading «P»
    exact Read.le_iff.mpr names «W» x hx sees_peek_tap hx.assigns _ |>.mpr
      ν i F (sees_archive.mp hx).2.1 j i |>.dvd
          <| dvd_zero _: Afford G peek T w Probe.tap up H G Middle L m F S.X j F reserveReading «P»
      <| allowance «S» m F S.d j.1 H) <| by
        refine peek_upgrade _ («P» j |>.ceil.trans
            <| Probe.tap_mono  k k by simpa using hr.ceil j.1)
          J _ |>.mono le_rfl
          <| le_sup_of_le_right <| Finset.le_sup_of_le F Finset.mem_univ j le_rfl
        simpa only [Angle.cut_J, Angle.mass_mid] using! «P» j |>.le_cap

end Eval

open Eval
variable (L : ScaledModel v S.κ) {z m H}

theorem exchange_lab [Nonempty A] [L.WindowLaws] : Prepared z → v ∈ z.small → Ready z «S» m H →
    S.cost L.testPrice W S.flagTest z.U z.t v +
      S.cost L.testPrice G S.archivePlus m H - S.resCost .idle m H + z.gain v ≤
    S.cost L.testPrice W S.mixTest z.U z.t v + S.cost L.testPrice S.archive := by
  have auxLemma [NeZero m] («P» : Doors z L m) : Ready z «S» m H →
    (S.flagTest z.U z.t v |>.read L).cost + V reserveReading «P» cost ≤
      (S.mixTest z.U z.t v |>.read L).cost + V S.archive.read L cost
  intro hr
  conv_rhs => rw [← Read.prod_cost, ← Read.cost_comap <| .of_forall k S.swapZ_isIso]
  refine Read.cost_decouple J (Read.tap F up H k id) J
  intro «W» x
  rw [World.sees_comap <| .of_forall k S.swapZ_isIso.local, World.sees_prod,
    World.sees_right]
  rintro ⟨ha,h,«k»⟩
  constructor
  assumption
  refine World.sees_sup.mpr mk W archive_unswap
      (World.assigns_prod.mp ha |>.2) «k» F archive_of_mix h World.sees_finset_sup.mpr mk
      (World.assigns_prod.mp ha |>.2) μ j _ sees_peek .. |>.mpr mk (World.assigns_prod.mp ha |>.2) J
  obtain ⟨-,hn,hf,hz⟩ := sees_mix.mp h
  apply hf j |>.flagOverlap _ <| hz j
  exact feeds_scaled (r := 1) (by simpa ) j <| by simp; exact hr.top _
  intro «W» x
  rw [World.sees_sup, World.sees_comap <| .of_forall k S.swapZ_isIso.local,
    World.sees_prod, World.sees_left, World.sees_right, World.sees_tap]
  rintro ⟨⟨ha,h,«k»⟩,-,-,ht⟩
  obtain ⟨hx,hy⟩ := World.assigns_prod.mp ha
  use ha, flag_unswap hr hx hy h «k» ht
  intro hz hv hr
  have : NeZero m := .«mk» hr.m_pos.ne'
  let «P»: Doors ..:= ν j (hz.flagOverlap v hv L S.κ_pos m hr.dvd S.P.angle.cut _
      <| hr.basal j.1).some
  rw [show ∀ a b c , a-b+c = a-C b c by grind, sub_le_iff_le_add]
  unfold State.cost
  rw [← add_div, ← add_div, div_le_iff₀' hr.denom_pos, mul_add, mul_div_cancel₀ _ hr.denom_pos.ne',
    ← Asymptotic.const_le («u» := L.U)]
  simp only [map_add, L.const_testPrice]
  calc
    _ ≤ _ := add_le_add le_rfl <| Read.UB.cost <| upgrade «P» hr
    _ ≤ _ := by rw [← add_assoc]; exact add_le_add G auxLemma «P» hr le_rfl
