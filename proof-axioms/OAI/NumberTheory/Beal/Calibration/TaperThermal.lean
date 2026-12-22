module -- Revised for ShortFLT9, adapted from OpenAI.

import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import OAI.NumberTheory.Beal.JetBounds.JetLaws
public import OAI.NumberTheory.Beal.Calibration.TaperRamp
public import OAI.NumberTheory.Beal.ProbeCalculus.Residue
public import OAI.NumberTheory.Beal.Calibration.PrimedEval
import OAI.NumberTheory.Beal.Packet.Bounds
import OAI.NumberTheory.Beal.Calibration.TaperCollect
import OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound

public noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open Module in
/-- The trace of a nilpotent endomorphism vanishes: factor it through its range, which is
smaller, and cycle the trace. -/
private theorem trace_nilpotent {k : Type*} [Field k] (d : ℕ) : ∀ {V : Type*} [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {f : V →ₗ[k] V}, finrank k V = d → IsNilpotent f →
    LinearMap.trace k V f = 0 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro V _ _ _ f hd ⟨n, hn⟩
    rcases subsingleton_or_nontrivial V with hV | hV
    · rw [Subsingleton.elim f 0, map_zero]
    have hr : finrank k f.range < d := hd ▸ Submodule.finrank_lt fun h => by
      have hs := (LinearMap.range_eq_top.1 h).iterate n
      rw [← Module.End.coe_pow, hn] at hs
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      obtain ⟨w, hw⟩ := hs v
      exact hv hw.symm
    have hf : f = f.range.subtype ∘ₗ f.rangeRestrict := rfl
    have hp (m : ℕ) (v : f.range) :
        ((((f.rangeRestrict ∘ₗ f.range.subtype) ^ m) v : f.range) : V) = (f ^ m) v := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
        rfl
    conv_lhs => rw [hf]
    rw [LinearMap.trace_comp_comm']
    refine ih _ hr rfl ⟨n, LinearMap.ext fun v => Subtype.ext ((hp n v).trans ?_)⟩
    rw [hn]
    rfl

/-- An element with a power divisible by `p` has all its trace products divisible by `p`,
since the trace of a nilpotent matrix over a field is zero. The trace form is invertible
modulo `p`, so the coordinates of the element are divisible by `p`. -/
theorem radical_of_unramified {p : ℕ} (hp : p.Prime)
    (hu : ¬(p : ℤ) ∣ discr K) : IsRadical (p : 𝓞 K) := by
  intro n x h
  have := Fact.mk hp
  let b := RingOfIntegers.basis K
  let f := (Int.castRingHom (ZMod p)).mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom
  have f0 : f p = 0 := by
    rw [map_natCast, ← map_natCast (Matrix.scalar _), ZMod.natCast_self, map_zero]
  have t (y : 𝓞 K) : (Int.castRingHom (ZMod p)) (Algebra.trace ℤ (𝓞 K) (x * y)) = 0 := by
    have hn : IsNilpotent (f (x * y)) := ⟨n, by
      obtain ⟨z, hz⟩ := h
      rw [← map_pow, mul_pow, hz, mul_assoc, map_mul, f0, zero_mul]⟩
    have := trace_nilpotent _ rfl (hn.map (Matrix.toLinAlgEquiv' (R := ZMod p)))
    erw [Matrix.trace_toLin'_eq] at this
    rw [Algebra.trace_eq_matrix_trace b, AddMonoidHom.map_trace]
    exact this
  have hd : ((Int.castRingHom (ZMod p)).mapMatrix (Algebra.traceMatrix ℤ b)).det ≠ 0 := by
    rw [← RingHom.map_det, ← Algebra.discr_def, discr_eq_discr]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hu
  have hv := Matrix.eq_zero_of_mulVec_eq_zero hd (v := Int.castRingHom
      (ZMod p) ∘ b.equivFun x) <| by
    ext i
    have := RingHom.map_mulVec (Int.castRingHom (ZMod p)) (Algebra.traceMatrix ℤ b) (b.equivFun x) i
    rw [Algebra.traceMatrix_of_basis_mulVec] at this
    exact this.symm.trans (t _)
  rw [← b.sum_equivFun x]
  refine Finset.dvd_sum fun i _ => ?_
  rw [zsmul_eq_mul]
  have := map_dvd (Int.castRingHom (𝓞 K)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
    (congrFun hv i))
  rw [map_natCast] at this
  exact this.mul_right _

structure Aux (s : Input K) (v : FinPlace K) (y : Fin 2) : Prop where
  unram : v.abv (discr K) = 1
  large : s.band.hi ≤ Real.log v.resPrime.val
  unit : v.abv (s.x y) = 1

theorem Aux.radical {s : Input K} {v : FinPlace K} {y : Fin 2} (h : Aux s v y) :
    IsRadical (v.resPrime.val : 𝓞 K) := by
  apply radical_of_unramified v.resPrime.property
  rw [← v.intCast_mem, ← v.abv_eq_one_iff]
  simpa using h.unram

theorem exists_aux (s : Input K) : ∃ v y, Aux s v y := by
  obtain ⟨y,hy⟩ := Function.ne_iff.mp s.x_ne_zero
  have good : ∀ᶠ v : FinPlace K in cofinite, v.abv (discr K) = 1 ∧ v.abv (s.x y) = 1 :=
    (Place.eventually_iff_fin.mp (Place.eventually_one (Int.cast_ne_zero.mpr
      (discr_ne_zero K)))).and (Place.eventually_iff_fin.mp
        (Place.eventually_one (x := (s.x y : K)) (by exact_mod_cast hy)))
  obtain ⟨b,hb⟩ := ((eventually_cofinite.mp good).image (fun v => (v.resPrime.val : ℝ))).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt (max b (Real.exp s.band.hi))
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes N
  let := Fact.mk hp'
  obtain ⟨v,hv⟩ := (Classical.ofNonempty : PPlace K p)
  have h := hN.trans_le (show (N : ℝ) ≤ v.resPrime.val by rw [hv]; exact_mod_cast hp)
  rw [max_lt_iff] at h
  have hg : v.abv (discr K) = 1 ∧ v.abv (s.x y) = 1 :=
    of_not_not fun he => h.1.not_ge (hb ⟨v,he,rfl⟩)
  exact ⟨v,y,hg.1,
    (Real.le_log_iff_exp_le (lt_trans (Real.exp_pos _) h.2)).mpr h.2.le,hg.2⟩

section

open ProbeCalculus Cone

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {q : ℕ} {a : Angle} {D : Band} {H : ℝ} {N : ℕ} [NeZero N] (J : L.TaperPack a D H N)

/-- The taper jet in slot τ at batch coordinate i. -/
@[expose] def piece (i : Fin q) (τ : Gal(K/ℚ)) := J.jet τ (top₁ a H i) (top₂ a H i)

/-- Combine all slots and add floor d. -/
@[expose] def crop (i : Fin q) (d : ℝ) :=
  (Finset.univ.sup' Finset.univ_nonempty (piece J i)) ⊔ Probe.tap (up d)

theorem piece_le (h : 0 < H) (i : Fin q) (τ : Gal(K/ℚ)) : piece J i τ ≤ Probe.tap (up H) := by
  obtain ⟨h₁,h₂,h₃⟩ := tops a h i
  exact (J.ceil τ h₁ h₂ h₃).trans (Probe.tap_mono (by simp [h₃]))

variable {d : ℝ}

theorem crop_le (h : 0 < H) (i : Fin q) (hd : d ≤ H) : crop J i d ≤ Probe.tap (up H) :=
  sup_le ((Finset.sup'_le_iff _ _).mpr fun τ _ => piece_le J h i τ)
    (Probe.tap_mono (by simp [hd]))

theorem rebate_le [IsGalois ℚ K] (h : 0 < H) (i : Fin q) (hd : 0 ≤ d) :
    Asymptotic.const L.U (a.ω * rebate a D (Module.finrank ℚ K) H d i) ≤
      (crop J i d).cap (up d) := by
  change _ ≤ (Finset.univ.sup' Finset.univ_nonempty (piece J i)).defect (Probe.tap (up d))
  unfold piece
  rw [J.joint _ (fun _ => top₁ a H i) (fun _ => top₂ a H i) (fun _ _ => tops a h i) hd]
  rw [Asymptotic.const_le, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, nsmul_eq_mul, rebate,
    show top₁ a H i + top₂ a H i - 2 * d = (top₁ a H i - d) + (top₂ a H i - d) by
      rw [two_mul, add_sub_add_comm],
    mul_comm (Module.finrank ℚ K : ℝ) D.len, mul_assoc D.len, ← mul_assoc a.ω]
  have hω := a.omega_pos
  have hD := D.len_pos
  gcongr <;> exact le_max_left ..

variable {x : W.Val (fun _ => 𝓞 K)}

theorem has_piece_of_unit (h : 0 < H) (i : Fin q) (τ : Gal(K/ℚ)) (c : 𝓞 K)
    (hc : v.abv (τ⁻¹ (c:K)) = 1) (hx : W.HasTapMod a.cut d 0 x)
    (hx' : W.HasResidue ((piece J i τ).focus a.all 0) (c • x)) :
    W.HasResidue ((piece J i τ).focus a.all 0) x := by
  obtain ⟨h₁,h₂,h₃⟩ := tops a h i
  unfold piece World.HasResidue at *
  rw [← J.unit τ c hc h₁ h₂ h₃, ← Probe.pull_focus _ _ _ a.mid_le, World.has_pull]
  refine ⟨World.has_tap.mpr ⟨hx.typed.map _, hx.floor.map _⟩, ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, map_mul] using! hx'

theorem has_crop (i : Fin q) (hx : W.HasTapMod a.cut d 0 x)
    (hx' : ∀ τ, W.HasResidue ((piece J i τ).focus a.all 0) x) :
    W.HasResidue ((crop J i d).focus a.all 0) x := by
  rw [World.HasResidue, crop, Probe.focus_sup _ _ _ a.mid_le,
    Finset.apply_sup'_eq_sup'_comp _ (fun P => Probe.focus P a.all 0)
      (fun P Q => Probe.focus_sup P Q 0 a.mid_le),
    World.has_sup, World.has_sup']
  exact ⟨fun τ _ => hx' τ, hx.hasResidue_exact le_rfl⟩

end

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)

section
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

open scoped Matrix

/-- Packet carrying slot τ at index x. -/
@[expose] def packet (s : Input K) (x : A) (τ : Gal(K/ℚ)) : A × Letter :=
  (x, .inl (.inl (s.slot τ)))

/-- Signal after transformation at the gate input. -/
@[expose] def signal (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) (z : S.P.Assign) : 𝓞 K :=
  let i := packet s j.1 τ
  (S.P.stage.M *ᵥ ((S.P.leaf i).sig (z i b))) j.2

@[expose] def tintWin (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) : Win K S.P.env :=
  Win.marker (S.P.angle.side b) (fun z => τ⁻¹ • signal S j τ b z)
    ((S.P.typed_proj (packet s j.1 τ) b).post
      (fun x => τ⁻¹ • (S.P.stage.M *ᵥ ((S.P.leaf _).sig x)) j.2))

/-- Read all transformed leaves through the ramp. -/
@[expose] def tint (H : ℝ) : Read L.series (fun _ => S.P.env) :=
  Finset.univ.sup fun j => Finset.univ.sup fun τ => Finset.univ.sup fun b =>
    (tintWin S j τ b).read L (S.P.angle.leaf S.band) (ramp H j.2) 0

variable {L} {W : World L.series} {z : W.Val (fun _ => S.P.Assign)}

theorem realizesProfile_signal {H : ℝ} (ht : W.Sees (tint S L H) z)
    (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) :
    L.RealizesProfile W (.full (S.P.angle.side b))
      ((S.P.angle.leaf S.band).up 0 (ramp H j.2))
      (fun i w => τ⁻¹ • signal S j τ b (z i w)) := by
  simp only [tint, World.sees_finset_sup, Win.sees_read, Band.lid_zero, Finset.mem_univ,
    forall_true_left] at ht
  exact (((ht.2 j).2 τ).2 b).2

variable (L) [L.WindowLaws]

/-- The transformed readings at the original height cost nothing extra. -/
private theorem low_le (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) :
    (tintWin S j τ b).read L (S.P.angle.leaf S.band) S.top 0 ≤ S.newMarks.read L := by
  refine Read.le_iff.mpr fun W z hz => ?_
  rw [Win.sees_read, Band.lid_zero]
  refine ⟨hz.assigns, ?_⟩
  simp only [S.newMarks_eq_sum, Test.read_sum, World.sees_finset_sup,
    Packet.sees_marker, Finset.mem_univ, forall_true_left] at hz
  let x (k : Fin q) (i w) := τ⁻¹ • S.P.sig (packet s j.1 τ) b k (z i w)
  let D := S.P.angle.leaf S.band
  let c := Cut.full (S.P.angle.side b)
  have hx (k) : L.RealizesProfile W c (D.up 0 S.top) (x k) := ((hz.2 j.1).2 τ).2 b k
  have hs : L.RealizesProfile W c (D.up 0 S.top) (∑ k, (τ⁻¹ • S.P.stage.M j.2 k) • x k) :=
    .sum fun k _ => (hx k).smul (D.window_up ..).toRadial _
  refine hs.congr (.of_forall fun i => funext fun w => ?_)
  change _ = τ⁻¹ • signal S j τ b (z i w)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, signal, Matrix.mulVec,
    dotProduct, Finset.smul_sum, smul_mul']
  rfl

/-- Leaf charge to upgrade from today's markers. -/
theorem tint_ub [IsGalois ℚ K] (H : ℝ) :
    (tint S L H).UB (S.newMarks.read L)
      (Asymptotic.const L.U (∑ j : A × Fin q,
        S.P.angle.ω * charge S.P.angle S.band (Module.finrank ℚ K) H S.top j.2)) := by
  refine collect fun j => ?_
  rw [show S.P.angle.ω * charge S.P.angle S.band (Module.finrank ℚ K) H S.top j.2 =
      Fintype.card Gal(K/ℚ) * (Fintype.card Bool *
        (S.P.angle.ω * (S.P.angle.leaf S.band).len * max (ramp H j.2 - S.top) 0)) by
    rw [charge, Fintype.card_bool, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    rw [Nat.cast_ofNat]
    grobner]
  refine collect_const fun τ => collect_const fun b => ?_
  rw [show S.P.angle.ω = (tintWin S j τ b).cut.J.mass from (S.P.angle.mass_side b).symm]
  refine ((tintWin _ _ _ _).read_ub_top L (le_max_right ..) ?_).mono le_rfl (low_le S L j τ b)
  intro r _
  simp only [zero_div, add_zero]
  exact sub_le_iff_le_add'.mp (le_max_left ..)

end

section
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {H : ℝ} {N : ℕ} [NeZero N] (J : L.TaperPack S.P.angle S.band H N)

section
variable {W : World L.series} {z : W.Val (fun _ => S.P.Assign)}
variable (h : 0 < H) (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
  (ht : W.Sees (tint S L H) z)
include h hδ ht

theorem out (x : A) (k : Fin q) (τ : Gal(K/ℚ)) :
    W.HasResidue ((piece J k τ).focus S.P.angle.all 0)
      (fun n w => S.P.out (packet s x τ) k (z n w)) := by
  obtain ⟨ha,hb,hc⟩ := tops S.P.angle h k
  let sig (i b n w) := signal S (x,i) τ b (z n w)
  have leaf (i : Fin q) (b : Bool) := realizesProfile_signal S ht (x,i) τ b
  unfold Packet.out Stage.gate Stage.mul
  refine World.hasResidue_pointwise_sum fun i _ => World.hasResidue_pointwise_sum fun j _ => ?_
  have send (c : 𝓞 K) := J.supply τ c (x := sig i false) (y := sig j true)
    (leaf i false) (leaf j true) ha hb hc (ramp_nonneg h i) (ramp_nonneg h j)
  split_ifs with he he'
  · simpa only [one_mul] using! send 1 (.inl (tops_feed S.P.angle h he))
  · exact send S.P.stage.δ (.inr ⟨hδ,tops_wrap S.P.angle he'⟩)
  · exact World.hasResidue_zero

theorem primed (j : A × Fin q) (τ : Gal(K/ℚ)) :
    W.HasResidue ((piece J j.2 τ).focus S.P.angle.all 0)
      (fun n w => S.X j (z n w) (.inl (s.slot τ))) := by
  obtain ⟨ha,hb,hc⟩ := tops S.P.angle h j.2
  have hp : (piece J j.2 τ).ScalarStable := fun c => J.stable τ c ha hb hc
  unfold State.X State.primed
  exact World.hasResidue_pointwise_sum fun x _ =>
    (out S J h hδ ht x j.2 τ).smul (hp.focus S.P.angle.mid_le) (S.B j.1 x)

/-- The reserve row to fill in last. -/
@[expose] def endpoint (y : Fin 2) : Letter := .inl (.inr y)

variable {U t : ℝ}

omit [NeZero N] h hδ ht in
/-- Rearrange the cipher row to isolate the endpoint coefficient. -/
private theorem cipher_gap (j : A × Fin q) (y : Fin 2) (reserve : ∀ i, i ≠ endpoint y →
      W.HasTapMod S.P.angle.cut H N
        (fun n w => S.resp (.pure s U t) j (z n w) i))
    (k : XCoord) :
    W.HasTapMod S.P.angle.cut H N (fun n w =>
      S.X j (z n w) (.inl k) - s.L k y * S.X j (z n w) (.inr y)) := by
  have ck := reserve (.inl (.inl k)) (by simp [endpoint])
  simp only [S.resp_pure, Sum.elim_inl, cipherVal, smul_eq_mul] at ck
  have rest : W.HasTapMod S.P.angle.cut H N (fun n w =>
      ∑ l ∈ Finset.univ.erase y, s.L k l * S.X j (z n w) (.inr l)) := by
    refine World.hasTapMod_pointwise_sum fun l hl => ?_
    have rl := reserve (.inl (.inr l)) (by simpa [endpoint] using Finset.mem_erase.mp hl |>.1)
    simp only [S.resp_pure, Sum.elim_inl, Sum.elim_inr] at rl
    exact rl.mul_left (s.L k l)
  refine (ck.add rest).congr (.of_forall fun n => funext fun w => ?_)
  simp

/-- The endpoint response gets all taper jets. -/
theorem harvest (j : A × Fin q) {y : Fin 2} (hv : Aux s v y) {d : ℝ}
    (floor : W.HasTapMod S.P.angle.cut d 0
      (fun n w => S.resp (.pure s U t) j (z n w) (endpoint y)))
    (reserve : ∀ i, i ≠ endpoint y →
      W.HasTapMod S.P.angle.cut H N (fun n w => S.resp (.pure s U t) j (z n w) i)) :
    W.HasResidue ((crop J j.2 d).focus S.P.angle.all 0)
      (fun n w => S.resp (.pure s U t) j (z n w) (endpoint y)) := by
  simp only [S.resp_pure, endpoint, Sum.elim_inl, Sum.elim_inr] at floor ⊢
  refine has_crop J _ floor fun τ => ?_
  refine has_piece_of_unit J h j.2 τ (s.L (s.slot τ) y) ?_ floor ?_
  · rw [s.slot_eq]; simpa using hv.unit
  let x (i : Coord) (n w) := S.X j (z n w) i
  have hx : W.HasResidue ((piece J j.2 τ).focus S.P.angle.all 0)
      (x (.inl (s.slot τ)) - s.L (s.slot τ) y • x (.inr y)) :=
    (cipher_gap S j y reserve (s.slot τ)).hasResidue dvd_rfl (piece_le J h _ _)
  have hp : W.HasResidue ((piece J j.2 τ).focus S.P.angle.all 0) (x (.inl (s.slot τ))) :=
    primed S J h hδ ht j τ
  simpa only [sub_sub_cancel] using hp.sub hx

end

variable {y : Fin 2} {U t : ℝ}
include J

/-- After the move taps and taper requests, buying the reserve costs at
most nominal capacity minus the rebate. -/
theorem reserve_ub [IsGalois ℚ K]
    (h : 0 < H) (hv : Aux s v y) (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    ((S.reserve a N H).read L).UB ((S.taps a).read L ⊔ tint S L H)
      (Asymptotic.const L.U (S.denom * S.resCost a N H -
        ∑ j : A × Fin q, S.P.angle.ω *
          rebate S.P.angle S.band (Module.finrank ℚ K) H (S.d j.1 + t) j.2)) := by
  intro a
  rw [S.reserve_eq, S.denom_mul_resCost, ← Finset.sum_sub_distrib]
  simp only [Test.read_sum]
  refine collect fun j => ?_
  let f (i) (z) := S.resp a j z i
  let c := S.P.angle.cut
  have cm : S.P.angle.ω = c.J.mass := S.P.angle.mass_mid.symm
  have ft (i) : S.P.env.Typed c.I (f i) := S.P.typed _
  let d i := S.d j.1 + a.h i
  have free (i) : Read.tapMod c (d i) N (f i) ≤ (S.taps a).read L ⊔ tint S L H := by
    refine le_sup_of_le_left (Read.le_iff.mpr fun W z hz => ?_)
    exact World.sees_tapMod_of (ft i) hz.assigns (((State.sees_taps.mp hz).2 j i).dvd (dvd_zero _))
  have dh (i) : d i ≤ H := (hd _ _).2
  let k := endpoint y
  refine last_rebate k ?_ ?_
  · intro i
    rw [State.ask, Test.read_tap, cm, ← mul_assoc]
    exact (Read.tapMod_grow (ft i) (dh i) (NeZero.ne N)).mono le_rfl (free i)
  intro R hR hothers
  let Q := crop J j.2 (d k)
  have qfree : (Q.focus c.I 0).read (fun _ z => modO N (f k z)) ≤ R := by
    refine Read.le_iff.mpr fun W z hz => ?_
    rw [World.sees_read (by exact .of_forall fun _ => (ft k).post (modO N))]
    refine ⟨hz.assigns, ?_⟩
    obtain ⟨ht,hr⟩ := World.sees_sup.mp (hz.mono hR)
    exact harvest S J h hδ hr j hv ((State.sees_taps.mp ht).2 j k)
      (fun i hi => (State.sees_ask.mp (hz.mono (hothers i hi))).2)
  rw [State.ask, Test.read_tap, map_sub]
  refine ((Read.tapMod_upgrade_probe (Q := Q) (ft k) (dh k) (NeZero.ne N) dvd_rfl
    le_sup_right (crop_le J h _ (dh k))).mono le_rfl
      (sup_le ((free k).trans hR) qfree)).weaken (sub_le_sub ?_ ?_)
  · rw [cm, mul_assoc]
  · exact rebate_le J h _ (hd j.1 k).1

end

variable {v : FinPlace K} {H : ℝ}

/-- Total normalized rebate minus charge, conservatively. -/
@[expose] def gain (H t : ℝ) : ℝ :=
  2 * Module.finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - t) -
    waste S.P.angle s.band (Module.finrank ℚ K) H S.top q

variable [Nonempty A]

-- Sum over batch indices first. The ramp estimate then leaves only an
-- average over packets, which explains the mean depth in gain.
private theorem total (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (t : ℝ) :
    (∑ j : A × Fin q, S.P.angle.ω *
      charge S.P.angle S.band (Module.finrank ℚ K) H S.top j.2) -
    (∑ j : A × Fin q, S.P.angle.ω *
      rebate S.P.angle S.band (Module.finrank ℚ K) H (S.d j.1 + t) j.2)
    ≤ S.denom * (- gain S H t) := by
  let e : ℝ := Module.finrank ℚ K
  have eq : - gain S H t = 𝔼 x,
      (waste S.P.angle S.band e H S.top q - 2 * e * S.band.len * (S.top - (S.d x + t))) := by
    rw [gain, Finset.expect_sub_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
      Finset.expect_add_distrib]
    simp_all [waste, State.band, Band.len_scale, e, neg_sub, sub_sub]
  rw [eq, ← S.sum_eq_denom, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [← mul_sub, ← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (ramp_account S.P.angle S.band h hq hm (Nat.cast_nonneg _) (S.d x + t))
    S.P.angle.omega_pos.le

variable [IsGalois ℚ K] [JetAPI K] {y : Fin 2} {U t : ℝ}

omit [Fintype A] [Nonempty A] in
private theorem pack (L : ScaledModel v (H * S.κ)) (h : 0 < H) (hv : Aux s v y)
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N) :
    Nonempty (L.TaperPack S.P.angle S.band H N) := by
  have hk := mul_pos h S.κ_pos
  refine JetAPI.taper L hk hv.unram S.P.angle S.band ?_ H h ?_ N hN
  · rw [State.band, Band.hi_scale, Band.lo_scale, mul_left_comm (v.resPrime.val : ℝ)]
    exact mul_le_mul_of_nonneg_left (band_simple _) S.κ_pos.le
  · simpa [State.band, Band.hi_scale, ← mul_assoc] using mul_le_mul_of_nonneg_left hv.large hk.le

theorem thermal (L : ScaledModel v (H * S.κ)) [L.WindowLaws]
    (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (hv : Aux s v y)
    (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ) {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    L.testPrice.cost (S.oldMarks + S.taps a + S.reserve a N H) ≤
      L.testPrice.cost (S.marks + S.taps a) + S.denom * (S.resCost a N H - gain S H t) := by
  intro a
  apply L.testPrice_le_of_ub
  obtain ⟨J⟩ := pack S L h hv hN
  let R := (S.oldMarks + S.taps a).read L
  rw [Test.read_add]
  refine ((Read.UB.trans (reserve_ub S J h hv hδ hd)
    ((tint_ub S L H).sup_left _)).sup_left R |>.mono le_rfl ?_).weaken ?_
  · simp only [State.marks, Test.read_add, R]
    exact sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      (sup_le le_sup_right (le_sup_right.trans le_sup_left))
  · rw [← map_add, Asymptotic.const_le, sub_add, mul_sub]
    linear_combination (norm := grind only) total S h hq hm t

end OAI.NumberTheory.Beal.Calibration.Taper
