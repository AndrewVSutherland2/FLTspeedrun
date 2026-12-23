-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cut
import OAI.SetTheory.CountableIncompleteness
import OAI.NumberTheory.Beal.Residue
import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter NumberField
open OAI.SetTheory (not_countableInterFilter_iff_exists_tendsto_atTop)
variable {ι : Type} {«u» : Ultrafilter ι} {L : Series «u»}
variable {K} [Field K]
/-- Supply predicate for a residue or exact sector tap: all finite additive
images killing the modulus have the corresponding mask. Includes typing
and tap at zero. Modulus zero denotes an exact tap. -/
structure World.HasTapMod («W» : World L) (c : Cut) d (m : ℕ)
    x  where
  typed : W.Typed c.I x
  floor : W.At 0 x
  send {«G» : ι → Type} [Q i Finite <| «G» i] [Q i AddCommGroup <| «G» i]
    (φ : Q i 𝓞 K →+ «G» i) : (R i z φ i (m • z) = 0) → W.Has (Probe.mask (I := c.I) c.J 0
        <| up d) μ i «w» φ i <| x i «w»

namespace SectorTap
/-- Positive moduli to realize exact taps. -/
def seq («u» : Ultrafilter ι) (i : ι)  := by
  classical
  exact if h : ¬ CountableInterFilter u.toFilter then
    (not_countableInterFilter_iff_exists_tendsto_atTop «u» |>.mp h).choose i + 1
  else 1

instance (i ) : NeZero <| seq «u» i := by
  constructor
  unfold seq
  split <;> simp

theorem seq_tendsto [Fact ¬ CountableInterFilter u.toFilter] : Tendsto F seq «u» «u» atTop := by
  have h : ¬ CountableInterFilter u.toFilter := Fact.out
  apply tendsto_atTop_mono _ (not_countableInterFilter_iff_exists_tendsto_atTop «u» |>.mp
    h).choose_spec
  simp [seq, h]
end SectorTap

namespace Read
variable [NumberField K]
  {«X»} [Finite «X»] [Nonempty «X»] {A : Env «X»}
/-- Tap `x` across `c.J` at depth `d`, modulo `m`; `m = 0` denotes an exact tap.
The specification assumes `A.Typed c.I x` (and countable incompleteness of `u` for exact taps). -/
def tapMod : Cut → ℝ → ℕ → («X» → 𝓞 K) → Read L k A := fun c d m x => if h : m = 0 then
    (Probe.mask (I := c.I) c.J 0 <| up d).read μ i y modO G SectorTap.seq «u» i <| x y
  else
    letI : NeZero m := .«mk» h
    (Probe.mask (I := c.I) c.J 0 <| up d).read μ _ y modO m <| x y

theorem tapMod_ne_zero c d m [NeZero m] (x : «X» → 𝓞 K) :
    (tapMod c d m x : Read L k A) =
      (Probe.mask (I := c.I) c.J 0 <| up d).read μ _ y modO m <| x y := by
  rw [tapMod, dite_eq_right <| NeZero.ne m]

theorem tapMod_exact c d (x : «X» → 𝓞 K) :
    (tapMod c d 0 x : Read L k A) =
      (Probe.mask (I := c.I) c.J 0 <| up d).read μ i y modO G SectorTap.seq «u» i <| x y := by
  rw [tapMod, dite_eq_left rfl]
end Read
end OAI.NumberTheory.Beal.ProbeCalculus

namespace OAI.NumberTheory.Beal.ProbeCalculus.World
open Cone Filter NumberField
variable {ι} {«u» : Ultrafilter ι} {L : Series «u»} {«W» : World L}
variable {K} [Field K]
  {c d e} {m n : ℕ}
  {x y : W.Val (k 𝓞 K)}
theorem hasTapMod_const («W» : World L) c d m (x : ι → 𝓞 K) :
    W.HasTapMod c d m μ i _ x i where
  typed := typed_const ..
  floor := at_const ..
  send _ _ := has_const ..

@[simp] theorem hasTapMod_zero : W.HasTapMod c d m (0 : W.Val k 𝓞 K) :=
  hasTapMod_const ..
theorem HasTapMod.congr (hx : W.HasTapMod c d m x) (h : tail i «u» x i = y i) :
    W.HasTapMod c d m y where
  typed := hx.typed.congr h
  floor := hx.floor.congr h
  send φ hφ := hx.send φ hφ |>.congr <| h.mono μ _ hi by simp [hi]

theorem HasTapMod.mono (hx : W.HasTapMod c d m x) (h : e ≤ d) : W.HasTapMod c e m x where
  typed := hx.typed
  floor := hx.floor
  send φ hφ := hx.send φ hφ |>.mono <| Probe.mask_mono c.le <| by simp [h]

theorem HasTapMod.dvd (hx : W.HasTapMod c d m x) (h : n ∣ m) : W.HasTapMod c d n x where
  typed := hx.typed
  floor := hx.floor
  send φ hφ := hx.send φ <| by
    obtain ⟨«k», rfl⟩ := h
    intro i z
    rw [mul_smul, hφ]

theorem HasTapMod.send_exact {«G» : ι → Type} [Q i Finite <| «G» i] [Q i AddCommGroup <| «G» i]
    (hx : W.HasTapMod c d 0 x) (φ : Q i 𝓞 K →+ «G» i) :
    W.Has (Probe.mask (I := c.I) c.J 0 <| up d) μ i «w» φ i <| x i «w» := by
  apply hx.send φ
  simp

theorem HasTapMod.add (hx : W.HasTapMod c d m x) (hy : W.HasTapMod c d m y) :
    W.HasTapMod c d m <| x + y where
  typed := hx.typed.add hy.typed
  floor := hx.floor.add hy.floor
  send φ hφ := by
    simp
    exact hx.send φ hφ |>.add <| hy.send φ hφ

theorem HasTapMod.map {K' } [Field K'] (hx : W.HasTapMod c d m x) (f : ι → 𝓞 K →+ 𝓞 K') :
    W.HasTapMod c d m μ i «w» f i <| x i «w» where
  typed := hx.typed.map _
  floor := hx.floor.map _
  send φ hφ := hx.send (ν i φ i |>.comp _) <| by
    intro i z
    rw [AddMonoidHom.comp_apply, map_nsmul, hφ]

section
variable (hx : W.HasTapMod c d m x)
include hx
theorem HasTapMod.sub (hy : W.HasTapMod c d m y) :
    W.HasTapMod c d m <| x - y :=
  sub_eq_add_neg x y ▸ hx.add <| hy.map k -AddMonoidHom.id _
theorem HasTapMod.mul_left (a : 𝓞 K) :
    W.HasTapMod c d m μ i «w» a * x i «w» := hx.map k AddMonoidHom.mulLeft a
end

theorem hasTapMod_pointwise_sum {κ } {x : κ → W.Val k 𝓞 K} {s }
    (h : Local j s W.HasTapMod c d m <| x j) : W.HasTapMod c d m μ i «w» ∑ j ∈ s, x j i «w» := by
  simpa  [← Finset.sum_apply] using (by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj hs =>
      rw [Finset.sum_insert hj]
      exact (h j <| by simp).add <| hs μ «k» hk by
        apply h «k»
        simp [hk] : W.HasTapMod c d m <| ∑ j ∈ s, x j)

/-- Masked homomorphism readings are ordered by kernels. -/
theorem has_mask_of_ker_le {«X» «G» H : ι → Type} [Q i AddGroup <| «X» i]
    [Q i Finite <| «G» i] [Q i AddCommGroup <| «G» i]
    [Q i Finite <| H i] [Q i AddCommGroup <| H i]
    {I «J» } (hle : «J» ≤ I) {a b } {x : W.Val «X»}
    (p : Q i «X» i →+ «G» i) (q : Q i «X» i →+ H i) (h : R i z p i z = 0 → q i z = 0)
    (hp : W.Has (Probe.mask (I := I) «J» a b) μ i «w» p i <| x i «w») :
    W.Has (Probe.mask (I := I) «J» a b) μ i «w» q i <| x i «w» := by
  let f i  :=
    p i |>.rangeRestrict.liftOfSurjective V p i rangeRestrict_surjective
      mk _ μ z hz h i z <| congrArg Subtype.val hz
  refine (has_mask_of_injective hle (p · |>.range.subtype)
      (.of_forall k Subtype.val_injective) hp : W.Has _ μ i «w» p i |>.rangeRestrict
        _).mask_map hle f |>.congr <| .of_forall ν i funext k J
  exact AddMonoidHom.liftOfRightInverse_comp_apply ..

/-- Exact sector taps allow division by any nonzero scalar.
To recover a finite image, choose an auxiliary quotient in which the scaled
residue distinguishes that image. -/
theorem HasTapMod.of_mul [NumberField K] {a : 𝓞 K}
    (hx : W.HasTapMod c d 0 μ i «w» a * x i «w») (ha : a ≠ 0) :
    W.HasTapMod c d 0 x where
  typed := hx.typed.of_factors <| .of_forall names _ _ _ mul_left_cancel₀ ha
  floor := hx.floor.of_factors <| .of_forall names _ _ _ mul_left_cancel₀ ha
  send {«G»} _ _ φ _ := by
    let p i := Ideal.span {a * Nat.card F «G» i}
    have (i : ι) : Finite <| 𝓞 K ⧸ p i
    apply Ideal.finiteQuotientOfFreeOfNeBot
    simp [p, ha, Nat.card_pos.ne']
    let q i := V Ideal.Quotient.mk F p i toAddMonoidHom
    apply has_mask_of_ker_le c.le (ν i q i |>.comp <| AddMonoidHom.mulLeft a) φ _ <|
      hx.send_exact q
    intro i z hz
    obtain ⟨t, rfl⟩ := mul_dvd_mul_iff_left ha |>.mp <| Ideal.mem_span_singleton.mp <|
      Ideal.Quotient.eq_zero_iff_mem.mp hz
    rw [← nsmul_eq_mul, map_nsmul, card_nsmul_eq_zero']

section
variable [NumberField K] [NeZero m]
theorem HasTapMod.send_mod : W.HasTapMod c d m x → W.Has (Probe.mask (I := c.I) c.J 0
    <| up d) μ i «w» modO m <| x i «w» :=
  by
  intro hx
  apply hx.send k modO m |>.toAddMonoidHom
  simp

theorem hasTapMod_iff_mod (ht : W.Typed c.I x) (hf : W.At 0 x) :
    W.HasTapMod c d m x ↔
      W.Has (Probe.mask (I := c.I) c.J 0 <| up d) μ i «w» modO m <| x i «w» := by
  use HasTapMod.send_mod,ν h .«mk» ht hf μ φ hφ has_mask_of_ker_le c.le
      (k modO m |>.toAddMonoidHom) φ J h
  intro i z hz
  obtain ⟨t, rfl⟩ := modO_eq_zero.mp hz
  rw [← nsmul_eq_mul, hφ]
end

theorem hasTapMod_of_at (ht : W.Typed c.I x) (hf : W.At 0 x)
    {a } (ha : W.At a x) (hd : Local r c.J d ≤ temp r a) :
    W.HasTapMod c d m x where
  typed := ht
  floor := hf
  send φ _ := by
    have htx := ht.map (φ ·)
    apply has_sup.mpr ⟨has_tap.mpr mk htx hf.map _, has_tap.mpr mk htx ha.map _⟩ |>.mono
    rw [Probe.mask, Probe.focus_le_iff c.le le_sup_left, Probe.res_sup _ _ c.le,
      Probe.res_tap a c.le]
    exact le_sup_of_le_right <| Probe.tap_mono <| by simpa

theorem hasTapMod_of_nonpos : W.Typed c.I x → W.At 0 x → d ≤ 0 → W.HasTapMod c d m x := by
  intro ht hf hd
  apply hasTapMod_of_at ht hf hf
  simp [hd]
theorem at_of_mask {«G» } [Q i Finite <| «G» i] [Q i AddCommGroup <| «G» i]
    {x : W.Val «G»} {I «J» a b } : «J» ≤ I → W.Typed «J» x → W.Has (Probe.mask (I := I) «J» a b) x →
        W.At b x :=
  by
  intro h ht hx
  have hr := has_res h |>.mpr mk ht hx
  rw [Probe.res_mask _ _ h] at hr
  exact has_tap.mp hr |>.2

/-- Changing the exterior tap of a focus when the new tap is known. -/
theorem Has.change_focus {«G» } [Q i Finite <| «G» i] [Q i AddCommGroup <| «G» i]
    {x I «J» a b } {«P» : Probe L «J» «G»} : W.Has G P.focus I a x → «J» ≤ I → W.At b x → W.Has
        G P.focus I b x :=
  by
  intro hx h hb
  apply has_sup.mpr ⟨hx, has_tap.mpr mk hx.typed hb⟩ |>.mono
  rw [Probe.focus_le_iff h le_sup_right, Probe.res_sup _ _ h, Probe.res_focus _ _ h]
  exact le_sup_left

section
variable [NumberField K] {«X»} [Finite «X»] [Nonempty «X»] {A}
  {z} {f : «X» → 𝓞 K}
theorem sees_tapMod_ne_zero [NeZero m] (hf : A.Typed c.I f) :
    W.Sees (Read.tapMod (A := A) c d m f) z ↔
      W.Assigns (k A) z ∧ W.HasTapMod c d m μ i «w» f <| z i «w» := by
  rw [Read.tapMod_ne_zero, sees_read <| by exact .of_forall k hf.post _]
  apply and_congr_right
  intro hz
  rw [hasTapMod_iff_mod (hz.typed <| .of_forall k hf) <| hz.zero.map _]

theorem sees_tapMod_of : A.Typed c.I f → W.Assigns (k A) z →
    (W.HasTapMod c d m μ i «w» f <| z i «w») → W.Sees (Read.tapMod (A := A) c d m f) z :=
  by
  intro hf hz h
  rcases eq_or_ne m 0 with rfl | hm
  rw [Read.tapMod_exact, sees_read <| by exact .of_forall k hf.post _]
  use hz, h.send_exact ν i modO _ |>.toAddMonoidHom
  have : NeZero m := .«mk» hm
  exact sees_tapMod_ne_zero hf |>.mpr mk hz h
