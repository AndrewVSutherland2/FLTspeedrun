-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.WindowPrice.Recession
noncomputable section
section
open Classical
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K} [Field K] [NumberField K] {X} {A : Cone.Env X} {J D N} {P : A.Mux K J D N} {v κ L}
  {S : P.Schedule v κ} {T} (R : S.Run T L)
abbrev _root_.Cone.Env.Mux.Schedule.Run.Random (k : L.ι) :=
  P.Noise → Real.Seed (R.b k.1)
abbrev _root_.Cone.Env.Mux.Schedule.Run.Data k :=
  (J → X) × R.Random k
abbrev _root_.Cone.Env.Mux.Schedule.Run.onPage (_R : S.Run T L) (_ : L.ι) :=
  A
abbrev _root_.Cone.Env.Mux.Schedule.Run.atom (u : P.Noise) (k : L.ι) :
    Cone.Env (Real.Seed (R.b k.1)) :=
  u.2.2.val.atom.infer1
abbrev _root_.Cone.Env.Mux.Schedule.Run.pageEnv [Fintype J] (k : L.ι) :
    Cone.Env <| J → X :=
  Function.Each.envPi fun _ => R.onPage k
section
variable [Fintype D]
abbrev _root_.Cone.Env.Mux.Schedule.Run.seedEnv k : Cone.Env <| R.Random k :=
  Function.Each.envPi fun xc => R.atom xc k
abbrev _root_.Cone.Env.Mux.Schedule.Run.env [Fintype J] k : Cone.Env <| R.Data k :=
  (R.pageEnv k).prod (R.seedEnv k)
variable (P)
abbrev _root_.Cone.Env.Mux.runFocus i : P.Piece i → Beal.Cut := fun a =>
  .mk _ a <| P.win i |>.cut.partition_parts.le a.property
end
def _root_.Cone.Env.Mux.Schedule.Run.gauge : S.Run T L → D → L.I → L.B :=
  fun _R i k => (L.lab k).lab.scl (P.floorScore S.h T i / L.b k)
section
variable (i)
def _root_.Cone.Env.Mux.Schedule.Run.phase t k :=
  R.z k i t / R.gauge i k
def _root_.Cone.Env.Mux.Schedule.Run.sigCoeff (j : N.Fin) k :=
  L.red k (R.phase i (j.castSucc, Option.none) k.1)
variable (k)
def _root_.Cone.Env.Mux.Schedule.Run.sig x :=
  if R.live then L.glob k ((P.win i).x x) else 0
def _root_.Cone.Env.Mux.Schedule.Run.noiseCoeff j a k :=
  L.red k (R.phase i (j, Option.some a) k.1) * L.glob k (P.win i).d
def _root_.Cone.Env.Mux.Schedule.Run.noise (x : Real.Seed <| R.b k.1) : L.R k :=
  L.red k (R.σ (x.value R.F))
def _root_.Cone.Env.Mux.Schedule.Run.sigMix (x : J → X) :=
  ∑ j, R.sigCoeff i j k * R.sig i k (x (P.page i j))
def _root_.Cone.Env.Mux.Schedule.Run.noiseMix a k (x : R.Random k) :=
  ∑ j, R.noiseCoeff i j a k * R.noise k (x ⟨i, j, a⟩)
def _root_.Cone.Env.Mux.Schedule.Run.mix (x : R.Data k) :=
  R.sigMix i k x.1 + ∑ a, R.noiseMix i a k x.2
variable [FiniteNE X]
def _root_.Cone.Env.Mux.Schedule.Run.bare : J → L.series.Read R.onPage := fun s =>
  (if R.live then P.tap s else 0) |>.read ..
variable [Fintype D]
def _root_.Cone.Env.Mux.Schedule.Run.pageRead (f : D → N.Fin → FnR ℝ) s :=
  R.bare s ⊔
    Finset.univ.sup fun i =>
      Finset.univ.sup fun j =>
        if P.page i j = s then L.view (P.win i).cut .id 0 (f i j) |>.read (R.sig i) else ⊥
variable [Fintype J]
def _root_.Cone.Env.Mux.Schedule.Run.pageBase : L.series.Read R.pageEnv :=
  Ultrafilter.Series.Read.pi fun s => (R.bare s).raise (S.raiseBy T s)
def _root_.Cone.Env.Mux.Schedule.Run.pages : Bool → L.series.Read R.pageEnv := fun lower =>
  Ultrafilter.Series.Read.pi fun s =>
    (R.pageRead (S.depth T lower) s).raise (S.raiseBy T s)
def _root_.Cone.Env.Mux.Schedule.Run.ear (_R : S.Run T L) u f :=
  Function.sensorListen (P.level S.h T u) (S.curve T u.1 u.2.2 |>.slope u.2.1) f
def _root_.Cone.Env.Mux.Schedule.Run.noiseRead u : FnR ℝ → L.series.Read (R.atom u) :=
  fun f => L.win u.2.2.val .id 0 (R.ear u f) |>.read R.noise
def _root_.Cone.Env.Mux.Schedule.Run.noiseBase : L.series.Read R.seedEnv :=
  Ultrafilter.Series.Read.pi (Ultrafilter.Series.Read.raise ⊥ <| P.level S.h T ·)
def _root_.Cone.Env.Mux.Schedule.Run.noises : (P.Noise → FnR ℝ) → L.series.Read R.seedEnv :=
  fun f =>
  Ultrafilter.Series.Read.pi fun u =>
    (R.noiseRead u (f u)).raise (P.level S.h T u)
def _root_.Cone.Env.Mux.Schedule.Run.extraMode : S.Run T L → P.Noise → FnR ℝ :=
  fun _R u => S.curve T u.1 u.2.2 |>.comp u.2.1
def _root_.Cone.Env.Mux.Schedule.Run.winMode : S.Run T L → P.Noise → FnR ℝ :=
  fun _R u => S.curve T u.1 u.2.2 |>.full
def _root_.Cone.Env.Mux.Schedule.Run.base : L.series.Read R.env :=
  R.pageBase.prod R.noiseBase
def _root_.Cone.Env.Mux.Schedule.Run.send (f : P.Piece i → FnR ℝ) : L.series.Read R.env :=
  Finset.univ.sup fun a => L.view (P.runFocus i a) .id 0 (f a) |>.read (R.mix i)
def _root_.Cone.Env.Mux.Schedule.Run.transcript (f : ∀ i, P.Piece i → _) :=
  R.base ⊔ Finset.univ.sup fun i => R.send i <| f i
def _root_.Cone.Env.Mux.Schedule.Run.full (_R : S.Run T L) i := fun a =>
  S.curve T i a |>.full
def _root_.Cone.Env.Mux.Schedule.Run.cap (_R : S.Run T L) i := fun a =>
  S.curve T i a |>.cap
def _root_.Cone.Env.Mux.Schedule.Run.padded :=
  R.transcript R.full ⊔ (R.noises R.extraMode).right R.pageEnv
def _root_.Cone.Env.Mux.Schedule.Run.side : L.series.Read R.pageEnv :=
  Finset.univ.sup fun i =>
    Finset.univ.sup fun a =>
      L.view (P.runFocus i a) .id 0 (R.full i a) |>.read (R.sigMix i)
def _root_.Cone.Env.Mux.Schedule.Run.gap (_R : S.Run T L) i t :=
  P.score S.h T S.δ S.β i t - P.floorScore S.h T i
end
section
variable (i : D) (u)
theorem _root_.Cone.Env.Mux.Schedule.Run.phase_O k : R.phase i u k ∈ (L.lab k).O := by
  apply L.lab.infer1.mem_O_of_lt
  rw [Cone.Env.Mux.Schedule.Run.phase, map_div₀, R.av, Cone.Env.Mux.Schedule.Run.gauge,
    L.lab k |>.lab.av_scl, Real.exp_sub.infer2.symm, neg_sub'.infer2.symm, Real.exp_lt_one_iff,
    neg_neg_iff_pos]
  exact sub_pos.mpr <| div_lt_div_of_pos_right R.ok.score_gt.infer2 L.b_pos.infer1
theorem _root_.Cone.Env.Mux.Schedule.Run.val_phase :
    L.Val (fun j => L.red j <| R.phase i u j.1) <| R.gap i u := by
  refine ⟨_, .of_forall fun k => .intro R.phase_O.infer3 ?_, .of_forall fun _ => rfl, ?_⟩
  exact
    div_ne_zero (ne_zero_of_map (R.av.infer3.trans_ne Real.exp_pos.infer1.ne')) <|
      L.lab.infer1 |>.lab.scl_ne_zero _
  exact tendsto_const_nhds.congr fun k => by
    rw [Cone.Env.Mux.Schedule.Run.phase, map_div₀, R.av, Cone.Env.Mux.Schedule.Run.gauge,
    L.lab k |>.lab.av_scl, Real.exp_sub.infer2.symm, Cone.Env.Mux.Schedule.Run.gap,
    neg_sub'.infer2.symm, sub_div.infer3.symm, Real.log_exp, neg_neg,
    mul_div_cancel₀.infer1 (L.b_pos k)]
theorem _root_.Cone.Env.Mux.Schedule.Run.val_sigCoeff :
    L.Val (R.sigCoeff i u) <| S.port T i |>.slope u := by
  simpa [Cone.Env.Mux.Schedule.Run.gap, Cone.Env.Mux.score, add_sub_assoc] using! R.val_phase.infer2
def _root_.Cone.Env.Mux.Schedule.Run.val_noiseCoeff j a :=
  (by
        simp [Cone.Env.Mux.curve, Cone.Env.Mux.Schedule.γ, Cone.Env.Mux.Schedule.Run.gap,
          Cone.Env.Mux.score, add_assoc] :
        (S.curve T i a).slope j = R.gap i (j, a) + (P.win i).slope v κ) ▸
      (R.val_phase ..).mul <|
    L.val_glob (P.win i).ne
theorem _root_.Cone.Env.Mux.Schedule.Run.sig_typed :
    ∀ᶠ j in L.U, A.Typed (P.win i).cut.I <| R.sig i j := by
  exact .of_forall fun j x y h => by norm_num
      [Cone.Env.Mux.Schedule.Run.sig, P.win.infer1 |>.typed h]
section
variable [Fintype J]
theorem _root_.Cone.Env.Mux.Schedule.Run.sigMix_typed :
    ∀ᶠ j in L.U, (R.pageEnv j).Typed (P.win i).cut.I <| R.sigMix i j :=
        R.sig_typed.infer1.mono fun j h => fun x y e => rfl.sum_congr (by solve_by_elim)
theorem _root_.Cone.Env.Mux.Schedule.Run.mix_typed [Fintype D] :
    ∀ᶠ j in L.U, (R.env j).Typed (P.win i).cut.I <| R.mix i j :=
        R.sigMix_typed.infer1.mono fun j h => fun x y e => by
      rw [Cone.Env.Mux.Schedule.Run.mix, h e.1]
      congr with
      exact rfl.sum_congr fun n _ => by rw [e.2.infer1 Cone.Env.Mux.runFocus.infer3.le]
end
include R
theorem _root_.Cone.Env.Mux.Schedule.Run.raise_nonneg : 0 ≤ S.raiseBy T u :=
  (mul_pos P.off_pos.infer1 (S.pos.mul_pos R.ok.t_pos)).le
theorem _root_.Cone.Env.Mux.Schedule.Run.level_nonneg : 0 ≤ P.level S.h T u :=
  R.ok.curve .. |>.level u.2.1
theorem _root_.Cone.Env.Mux.Schedule.Run.radial_full : Real.Radial 0 <| R.full i u :=
  R.ok.curve .. |>.radial_full
theorem _root_.Cone.Env.Mux.Schedule.Run.radial_cap : Real.Radial 0 <| R.cap i u :=
  R.ok.curve .. |>.radial_cap
theorem _root_.Cone.Env.Mux.Schedule.Run.radial_extra : Real.Radial 0 <| R.extraMode u :=
  R.ok.curve .. |>.radial_comp u.2.1
theorem _root_.Cone.Env.Mux.Schedule.Run.radial_win : Real.Radial 0 <| R.winMode u :=
  R.radial_full ..
end
variable {W : L.series.World}
theorem _root_.Ultrafilter.Series.World.Has.has_of_sum {I}
    {p : Cone.Sector.Probe L.series I L.R} [Fintype X] j {f : X → _} :
    W.Has p (∑ i, f i) → (∀ i ≠ j, W.Has p <| f i) → W.Has p (f j) := fun hs hf => by
      simpa using
      hs.sub
        (Ultrafilter.Series.World.has_sum <| by grind :
          W.Has.infer1 (∑ i ∈ Finset.univ.erase j, f i))
variable (x : W.Val fun _ => J → X) (lower W) (x₁ : W.Val R.Random)
def _root_.Cone.Env.Mux.Schedule.Run.sIn : N.Fin → W.Val L.R := fun j k w =>
  R.sig lower k (x k w (P.page lower j))
def _root_.Cone.Env.Mux.Schedule.Run.sOut : N.Fin → W.Val L.R := fun j k w =>
  R.sigCoeff lower j k * R.sIn W x lower j k w
def _root_.Cone.Env.Mux.Schedule.Run.sMix : W.Val L.R := fun k w =>
  R.sigMix lower k <| x k w
section
variable {W x}
theorem _root_.Cone.Env.Mux.Schedule.Run.sMix_eq :
    R.sMix W x lower = ∑ j, R.sOut W x lower j := by
  funext
  simp [Cone.Env.Mux.Schedule.Run.sMix, Cone.Env.Mux.Schedule.Run.sOut,
    Cone.Env.Mux.Schedule.Run.sIn, Cone.Env.Mux.Schedule.Run.sigMix]
variable [FiniteNE X] [Fintype J]
theorem _root_.Cone.Env.Mux.Schedule.Run.sIn_tap (hx : W.Sees R.pageBase x) i j :
    W.Typed (P.win i).cut.I (R.sIn W x i j) ∧
      W.At (Real.coneUp ((S.port T i).level j)) (R.sIn W x i j) := by
  use (Ultrafilter.Series.World.assigns_pi.mp hx.assigns _).typed (R.sig_typed i)
  have : W.shift.infer1 |>.At .. :=
    LE.le.sees_raise R.raise_nonneg.infer1
        (Ultrafilter.Series.World.sees_pi.mp hx (P.page i j)) |>.assigns.zero.map
      (R.sig i)
  rwa [Ultrafilter.Series.World.shift_at, sub_neg_eq_add, zero_add, Cone.Env.Mux.Schedule.raiseBy,
    P.page_off] at this
def _root_.Cone.Env.Mux.Schedule.Run.channel : S.Run T L → Bool → D → N.Fin → FnR ℝ :=
  fun _R lower i => S.port T i |>.channel (S.curve T i (P.core i)) lower
theorem _root_.Cone.Env.Mux.Schedule.Run.sees_pages [Profiles] [Fintype D] :
    W.Sees (R.pages lower) x ↔
      W.Sees R.pageBase x ∧
        ∀ i j,
            W.Has (L.view (P.win i).cut .id 0 <| R.channel lower i j) <|
              R.sOut W x i j := by
  have auxLemma hx i j :
    W.Has.infer1 (R.sOut W x i j) ↔
      (W.shift <| -Real.coneUp (S.raiseBy T (P.page i j))).Has
        (L.view P.win.infer1.cut .id 0 <| S.depth T lower i j) _
  rw [Cone.Env.Mux.Schedule.raiseBy, P.page_off]
  exact
    Real.Radial.has_mul_iff (((S.port ..).radial_channel _ _) (R.ok.curve ..))
      ((R.ok.port i).level j) (R.val_sigCoeff ..) (R.sIn_tap hx ..).1 (R.sIn_tap hx ..).2
  simp [Cone.Env.Mux.Schedule.Run.pages, Ultrafilter.Series.World.sees_pi,
    LE.le.sees_raise R.raise_nonneg.infer1, Cone.Env.Mux.Schedule.Run.pageRead,
    Ultrafilter.Series.World.sees_finset_sup]
  constructor
  intro h
  have hb :=
    Ultrafilter.Series.World.sees_pi.mpr fun s =>
      (LE.le.sees_raise R.raise_nonneg.infer1).mpr (h s).1
  use hb, fun i j => auxLemma hb .. |>.mpr ?_
  have hh := (h <| P.page i j).2.2 i |>.2 j
  simp [Filter.Eventually.worldSees_read <| R.sig_typed i] at hh
  tauto
  rintro ⟨hb, hh⟩ s
  have := LE.le.sees_raise R.raise_nonneg.infer1 (Ultrafilter.Series.World.sees_pi.mp hb s)
  use this, this.assigns, fun i => .intro this.assigns fun j => ?_
  split
  subst s
  exact
    (Filter.Eventually.worldSees_read (R.sig_typed i)).mpr
      ⟨this.assigns, auxLemma hb .. |>.mp hh.infer2⟩
  exact Ultrafilter.Series.World.sees_bot.mpr this.assigns
end
def _root_.Cone.Env.Mux.Schedule.Run.nIn : P.Noise → W.Val L.R := fun u k w =>
  R.noise k (x₁ k w u)
def _root_.Cone.Env.Mux.Schedule.Run.nOut i : P.Piece i → Fin (N + 1) → W.Val L.R :=
  fun a j k w => R.noiseCoeff i j a k * R.nIn W x₁ ⟨i, j, a⟩ k w
def _root_.Cone.Env.Mux.Schedule.Run.nBlock i a :=
  ∑ j, R.nOut W x₁ i a j
def _root_.Cone.Env.Mux.Schedule.Run.nMix i :=
  ∑ a, R.nBlock W x₁ i a
variable [Fintype D]
section
variable (hx : W.Sees R.noiseBase x₁) {W x₁}
include hx
theorem _root_.Cone.Env.Mux.Schedule.Run.nIn_tap u :
    W.Typed u.2.2.val (R.nIn W x₁ u) ∧
      W.At (Real.coneUp (P.level S.h T u)) (R.nIn W x₁ u) := by
  use (Ultrafilter.Series.World.assigns_pi.mp hx.assigns u).typed Beal.etype
  simp [Cone.Env.Mux.Schedule.Run.noiseBase, Ultrafilter.Series.World.sees_pi,
    LE.le.sees_raise R.level_nonneg.infer1] at hx
  have : W.shift.infer1 |>.At .. := hx u |>.zero.map R.noise
  rwa [Ultrafilter.Series.World.shift_at, sub_neg_eq_add, zero_add] at this
theorem _root_.Cone.Env.Mux.Schedule.Run.apart_block i a b (hne : b ≠ a) f :
    W.Has (L.view (P.runFocus i a) .id 0 f) <| R.nBlock W x₁ i b := by
  apply Ultrafilter.Series.World.has_sum
  intros
  have := (P.runFocus i b).le
  refine this.has_res.mp ?_ |>.2
  rw [FinPlace.ScaledModel.view,
    Cone.Sector.Probe.res_focus_apart.infer2 (P.runFocus i a).le this
      (P.win.infer1 |>.cut.partition_parts.apart a.property b.property (by grind))]
  refine Ultrafilter.Series.World.has_tap.mpr ⟨(R.nIn_tap hx _).1.map _, ?_⟩
  simp
  exact hx.assigns.zero.map fun k y => R.noiseCoeff .. * R.noise k y.infer1
omit hx in
theorem _root_.Cone.Env.Mux.Schedule.Run.auto_cap [Profiles] (hx : W.Sees R.noiseBase x₁)
    lower a :
    W.Has (L.view (P.runFocus lower a) .id 0 (R.cap lower a)) (R.nMix W x₁ lower) :=
        Ultrafilter.Series.World.has_sum fun b _ => by
      by_cases h : b = a
      subst b
      exact
        Ultrafilter.Series.World.has_sum fun j _ =>
          Real.Radial.has_mul_auto R.radial_cap.infer2 R.level_nonneg.infer1 R.val_noiseCoeff.infer3
            ((R.nIn_tap hx _).1.mono Cone.Env.Mux.runFocus.infer3.le) (R.nIn_tap hx _).2 fun r _ =>
            Sensor.listen_eq_zero.mpr Nat.Curve.cap_le_line.infer3
      exact (R.apart_block hx) _ _ _ h _
end
variable [Fintype J] [FiniteNE X] {W lower}
theorem _root_.Cone.Env.Mux.Schedule.Run.sees_transcript f :
    W.Sees (R.transcript f) lower ↔
      W.Sees R.pageBase fun k w => lower k w |>.1 ∧
        W.Sees R.noiseBase fun k w => lower k w |>.2 ∧
          ∀ i a,
              W.Has (L.view (P.runFocus i a) .id 0 (f i a)) <|
                R.sMix W (fun k w => lower k w |>.1) i +
                  R.nMix W (fun k w => lower k w |>.2) i := by
  rw [Cone.Env.Mux.Schedule.Run.transcript, Ultrafilter.Series.World.sees_sup, and_assoc.symm,
      Ultrafilter.Series.World.sees_prod.symm]
  exact and_congr_right fun h => by
    simp [Cone.Env.Mux.Schedule.Run.send, Ultrafilter.Series.World.sees_finset_sup,
      Filter.Eventually.worldSees_read R.mix_typed.infer1, h.assigns]
    congr!
    simp [Cone.Env.Mux.Schedule.Run.mix, Cone.Env.Mux.Schedule.Run.nMix,
      Cone.Env.Mux.Schedule.Run.nBlock, Cone.Env.Mux.Schedule.Run.sMix,
      Cone.Env.Mux.Schedule.Run.nIn, Cone.Env.Mux.Schedule.Run.nOut,
      Cone.Env.Mux.Schedule.Run.noiseMix]
variable [Profiles]
theorem _root_.Cone.Env.Mux.Schedule.Run.cap_upper :
    R.transcript R.cap ≤ (R.pages Bool.false).prod R.noiseBase := fun W z hz => by
      let ⟨hx, hy⟩ := Ultrafilter.Series.World.sees_prod.mp hz
      let := R.sees_pages Bool.false hx
      refine
        R.sees_transcript.infer1 |>.mpr
          ⟨this, hy, fun i a => Ultrafilter.Series.World.Has.add ?_ <| R.auto_cap hy ..⟩
      rw [Cone.Env.Mux.Schedule.Run.sMix_eq]
      exact Ultrafilter.Series.World.has_sum fun j _ => by
        by_cases ha : a = P.core i
        subst a
        tauto
        exact
          Real.Radial.has_mul_auto R.radial_cap.infer2 (R.ok.port.infer1.level j)
            R.val_sigCoeff.infer2 (R.sIn_tap this ..).1 (R.sIn_tap this ..).2 fun r hr =>
            Sensor.listen_eq_zero.mpr <| R.ok.exterior i j ha r hr
theorem _root_.Cone.Env.Mux.Schedule.Run.padded_lower :
    (R.pages Bool.true).cost + (R.noises R.winMode).cost ≤ R.padded.cost :=
  LE.le.cost_decouple'
      (Trans.trans
        (by
          refine
            Ultrafilter.Series.Read.le_iff.mpr fun W z hz =>
              Ultrafilter.Series.World.sees_left.mpr <| .intro hz.assigns ?_
          refine (R.sees_transcript.infer1 hz).elim fun hb ⟨hy, h⟩ =>
            R.sees_pages.infer1.mpr <| .intro hb fun i j => ?_
          have hc := R.ok.curve i <| P.core i
          have hs :=
            (h.infer2 |>.mono
                  (L.view_mono hc.radial_cap hc.radial_full fun r _ =>
                    S.curve.infer3 |>.cap_le_full r)).sub <|
              R.auto_cap hy ..
          rw [add_sub_cancel_right, Cone.Env.Mux.Schedule.Run.sMix_eq] at hs
          have := S.port T i |>.radial_channel Bool.true j hc
          refine Ultrafilter.Series.World.Has.has_of_sum j (hs.mono
              (L.view_mono this hc.radial_cap fun _ => S.port.infer2 |>.channel_le Bool.true j
                  hc)) ?_
          exact fun k hne =>
            this.has_mul_auto ((R.ok.port i).level k) R.val_sigCoeff.infer2
              (R.sIn_tap hb ..).1 (R.sIn_tap hb ..).2 fun _ =>
              by
              refine fun hr => Sensor.listen_eq_zero.mpr ?_
              unfold Nat.Port.channel
              split
              rename_i hk
              exact hk rfl k hne
              exact R.ok.port i |>.line_nonneg k hr)
        le_sup_left)
      R.side <|
    by
    refine
      Ultrafilter.Series.Read.le_iff.mpr fun W z hz =>
        Ultrafilter.Series.World.sees_right.mpr <| .intro hz.assigns ?_
    rw [Cone.Env.Mux.Schedule.Run.padded, Ultrafilter.Series.World.sees_sup,
      Ultrafilter.Series.World.sees_sup, R.sees_transcript, Ultrafilter.Series.World.sees_right,
      Ultrafilter.Series.World.sees_left] at hz
    have := hz.2.2
    simp only [Cone.Env.Mux.Schedule.Run.side, Ultrafilter.Series.World.sees_finset_sup,
      Filter.Eventually.worldSees_read R.sigMix_typed.infer1, this.assigns, true_and,
      Finset.mem_univ, forall_true_left] at this
    have hb := hz.1.1.2.1
    have hn := hz.1.2.2
    simp [Cone.Env.Mux.Schedule.Run.noises, Ultrafilter.Series.World.sees_pi,
      LE.le.sees_raise R.level_nonneg.infer1, Cone.Env.Mux.Schedule.Run.noiseRead,
      Beal.etype.worldSees_read] at hn ⊢
    let ear {f : P.Noise → FnR ℝ} (hf : ∀ u, Real.Radial 0 <| f u) i a j :=
      Trans.trans
        ((hf ⟨i, j, a⟩).has_mul_iff R.level_nonneg.infer1 (R.val_noiseCoeff i j a)
          ((R.nIn_tap hb ⟨i, j, a⟩).1.mono (P.runFocus i a).le) (R.nIn_tap hb ..).2)
        (Sensor.has_piece_iff (Ultrafilter.Series.World.shift_typed.mpr (R.nIn_tap hb .. |>.1)))
    have h i a j := ear R.radial_extra i a j |>.mpr (hn _).2
    refine fun ⟨i, j, a⟩ => .intro (hn _).1 <| ear R.radial_win i a j ?_
    have hc := R.ok.curve i a
    let c := S.curve T i a
    have H := hc.radial_pay j
    rw [(funext fun r => by
          unfold Cone.Env.Mux.Schedule.Run.winMode
          grind [Nat.Curve.pay, Nat.Curve.comp, Nat.Curve.full_nonneg] :
        R.winMode _ = fun r => Max.max (c.pay j r) (c.comp j r)),
      ← L.view_sup H <| hc.radial_comp j, Ultrafilter.Series.World.has_sup]
    refine .intro ?_ <| h.infer3
    have := hz.1.1.2.2.infer2.sub (this i a)
    erw [add_sub_cancel_left] at this
    refine
      Ultrafilter.Series.World.Has.has_of_sum j
        ((this.has_of_sum a fun _ hne => R.apart_block hb _ _ _ hne _).mono
          (L.view_mono H hc.radial_full fun r _ =>
            by
            unfold Nat.Curve.pay
            split
            rfl
            exact c.full_nonneg r))
        ?_
    exact fun k hne =>
      h.infer3.mono
        (L.view_mono H (hc.radial_comp k) fun r _ =>
          (by grind [Nat.Curve.pay, Nat.Curve.comp, Nat.Curve.full_nonneg] :
            c.pay j r ≤ c.comp.infer2))
end
  -- From OAI/NumberTheory/Beal/Sensor/FormulaLimit.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/Sensor/Main.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K₁}
section
open Topology Classical
variable [Field K₁] [NumberField K₁] {X} {A : Cone.Env X} {J D N} {P : A.Mux K₁ J D N} {v κ}
  (S : P.Schedule v κ)
def _root_.Cone.Env.Mux.Schedule.path i : P.Piece i → N.Trajectory := fun a =>
  ⟨P.base i, S.h, S.pos, if a.val = (P.win i).cut.J then _ else N, by
    split
    exact P.start_gt i |>.le; rfl,
    fun ξ₁ => if a.val = (P.win i).cut.J then Fin.lastCases 0 (P.top i) ξ₁ else 0,
    by simp⟩
variable [Fintype D]
def _root_.Cone.Env.Mux.Schedule.adjustment T :=
  ∑ i, ∑ a, a.val.mass * ∫ r, (S.path i a).reduction (S.γ i) T r ∂Profile.logHaar
variable [FiniteNE X] (v₁ : FinPlace K₁) (κ₁ δ P) [Profiles] [Cone.Costs]
theorem _root_.Cone.Env.Mux.read_bounded s :
    ∃ M,
      ∀ L : FinPlace.ScaledModel v₁ κ₁,
        (P.read L δ s).cost ≤ Ultrafilter.asymptoticConst L.U M := by
  have aux {Y a t} (h : a ≤ t) {L : FinPlace.ScaledModel v₁ κ₁} (f : X → Y) :
    (a.coneUp.readTap fun _ => f : Ultrafilter.Series.Read L.series A) ≤
      Plane.readTap (Real.coneUp t) fun _ => id :=
    fun W x hx =>
    Ultrafilter.Series.World.sees_tap.mpr
      ⟨hx.assigns,
        Ultrafilter.Series.World.At.cool ((Ultrafilter.Series.World.sees_tap.mp hx).2.map _)
          (by simp_all)⟩
  have auxLemma i j :
    ∀ᶠ t in Filter.atTop,
      ∀ L : FinPlace.ScaledModel v₁ κ₁, P.slot L δ i j ≤ Plane.readTap (Real.coneUp t) ..
  obtain ⟨a, ha⟩ := P.band .. |>.window_lid 0 .. |>.bdd
  filter_upwards [Filter.eventually_ge_atTop a] with t ht L
  refine P.win.infer1.read_le_tap_top L ?_ |>.trans <| aux ht _
  intro r hr
  specialize ha r <| Band.mem_pos.infer1 hr
  rw [((Band.lid_of_mem _ _) _ _) hr] at ha
  exact le_max_right.infer2 |>.trans ha
  let := P.tap s
  have :
    ∀ᶠ t in Filter.atTop,
      ∀ L : FinPlace.ScaledModel v₁ κ₁,
        this.read L.series A ≤ Plane.readTap (Real.coneUp t) fun _ => id
  induction this using WindowPrice.TapList.induct
  simp
  rename_i a
  filter_upwards [Filter.eventually_ge_atTop a]
  simp_all
  rename_i hs hr
  filter_upwards [hs, hr]
  simp_all
  obtain ⟨t, ht, hb, hw⟩ :=
    ((Filter.eventually_ge_atTop.infer1).and
        (this.and <|
          Filter.eventually_all.mpr fun xc => Filter.eventually_all.mpr (auxLemma xc))).exists
  refine ⟨A.drift <| Real.coneUp t, fun L => ?_⟩
  rw [Ultrafilter.Asymptotic.mk_const.infer2.symm, ← LE.le.cost_tap_drift ht]
  exact LE.le.cost_mono <| sup_le (hb L)
      <| Finset.sup_le fun i _ => Finset.sup_le fun j _ => by split <;> simp [hw]
variable [Fintype J]
theorem _root_.Cone.Env.Mux.cost_eq (L : v₁.ScaledModel κ₁) :
    L.U.asymptoticConst (P.cost L δ) = ∑ s, (P.read L δ s).cost := by
  simp [Cone.Env.Mux.cost]
  congr with
  exact (P.read_bounded ..).elim fun M h => LE.le.const_st_of_nonneg
      Ultrafilter.Series.Read.cost_nonneg.infer1 <| h L
end
variable [Finite K₁] (M)
def _root_.Cone.PriceModel.tapListBody : WindowPrice.TapList K₁ →+ Cone.PriceModel.Body M K₁
    where
  toFun b := M.bodyView b.view
  map_zero' := by simp
  map_add' _ _ := by simp [Cone.PriceModel.Body.view_sup]
theorem _root_.WindowPrice.TapList.body_ask {Y} (f : K₁ → Y) h :
    M.tapListBody (f.tapListAsk h) = Cone.PriceModel.bodyTap M h.coneUp f := by
  simp [Cone.PriceModel.tapListBody]
  rfl
variable [Nonempty K₁] {ι} {u : Ultrafilter ι} (L₁ : u.Series) (A₁)
  (b : WindowPrice.TapList K₁) {K} [Field K] [NumberField K] {X} {A : Cone.Env X} {J D N}
  {P : A.Mux K J D N} {v κ L} {S : P.Schedule v κ} {T} (R : S.Run T L)
theorem _root_.WindowPrice.TapList.realizes :
    b.read L₁ A₁ |>.Realizes fun k => Cone.PriceModel.tapListBody _ b := by
  induction b using WindowPrice.TapList.induct
  simpa using Ultrafilter.Series.Read.realizes_bot
  simpa [WindowPrice.TapList.body_ask] using Plane.realizes_tap.infer2
  rename_i ih kh
  simp
  exact ih.sup kh
variable [Fintype J] [Fintype D] in
abbrev _root_.Cone.Env.Mux.Schedule.Run.hardware k :=
  P.rig R.e S.h T R.live <| R.b k
section
def _root_.FinPlace.ScaledModel.Codes (L : v.ScaledModel κ) k x y :=
  x ∈ (L.lab k.1).S k.2 ∧ L.red k x = y
section
variable {k x x' y y'} (h : L.Codes k x y) (h' : L.Codes k x' y')
include h h'
theorem _root_.FinPlace.ScaledModel.Codes.add : L.Codes k (x + x') (y + y') :=
  ⟨AddMemClass.add_mem h.1 h'.1,
    Trans.trans (L.lab.infer1.red_add h.1 h'.1) (h.2.congrArg₂.infer1 h'.2)⟩
theorem _root_.FinPlace.ScaledModel.Codes.mul : L.Codes k (x * x') (y * y') :=
  ⟨h.1.mul_mem h'.1, Trans.trans (L.lab.infer1.red_mul h.1 h'.1) (h.2.congrArg₂.infer1 h'.2)⟩
end
theorem _root_.Cone.Env.Mux.Schedule.Run.codes_zero {k} : L.Codes k 0 0 :=
  ⟨ZeroMemClass.zero_mem.infer1, by simp⟩
variable [Fintype J] [Fintype D] (i)
def _root_.Cone.Env.Mux.Schedule.Run.lifted k : R.Data k → L.B :=
  R.hardware k.1 |>.signal R.σ (fun j t => R.phase j t k.1) i
end
section
variable [Fintype J] [Fintype D] [FiniteNE X] [Profiles] [Bose]
open NumberField in
theorem _root_.Cone.Env.Mux.Schedule.Run.cost_full :
    (R.transcript R.full).cost = L.u.asymptoticOuter _ R.raw := by
  have hpos i := mul_pos (S.pos.mul_pos (R.ok.t_pos.pow_pos 2)) (P.base i).pos
  rw [Cone.Env.Mux.Schedule.Run.transcript,
    ((by  have rr (b : WindowPrice.TapList X) {t} (ht : 0 ≤ t) :
            (b.raise t).read .. = (b.read L.series A).raise t := by
            rw [WindowPrice.TapList.raise, WindowPrice.TapList.read_add,
              WindowPrice.TapList.read_ask, ← LE.le.raise_bot ht]
            induction b using WindowPrice.TapList.induct
            simp
            simp [Cone.up_add]
            case' add ih kh =>
              rw [map_add, WindowPrice.TapList.read_add, WindowPrice.TapList.read_add, ←
                sup_idem (a := Ultrafilter.Series.Read.raise ⊥ t), sup_sup_sup_comm, ih, kh]
            all_goals
              exact Ultrafilter.Series.Read.ext fun W x ha => by
                simp [ht.sees_raise, Ultrafilter.Series.World.sees_tap,
                Ultrafilter.Series.World.shift_at, ha]
          have hp s : (R.bare.infer1.raise (S.raiseBy T s)).Realizes _
          simpa [Cone.Env.Mux.Schedule.Run.bare, ← rr _ <| R.raise_nonneg s] using
            WindowPrice.TapList.realizes ..
          have hn u :
            (Ultrafilter.Series.Read.raise ⊥ <| P.level S.h T u :
                  Ultrafilter.Series.Read L.series <| R.atom u).Realizes
              _
          simpa [LE.le.raise_bot <| R.level_nonneg u] using Plane.realizes_tap.infer2
          apply
            ((((Ultrafilter.Series.Read.realizes_finset_sup fun j _ =>
                            (hp j).comap (.of_forall fun _ => by tauto)).comap
                        (by simp)).sup
                    ((Ultrafilter.Series.Read.realizes_finset_sup fun j _ =>
                          (hn j).comap (.of_forall fun _ => (by solve_by_elim))).comap
                      (.of_forall fun k => Cone.Env.local_snd))).add_tap_zero
                _).congr
          refine Filter.Eventually.of_forall fun k => ?_
          change _ = Cone.PriceModel.tapListBody _ _
          have body M b (f : R.Data k → X) :
            Cone.PriceModel.tapListBody M (b.pull f) =
              (Cone.PriceModel.tapListBody M b).comap f
          induction b using WindowPrice.TapList.induct <;> simp_all [WindowPrice.TapList.body_ask]
          simp [Cone.Env.Mux.rigTap, map_add, map_sum, body, WindowPrice.TapList.body_ask,
            Cone.up_zero, Cone.PriceModel.Body.comap_sum, Cone.PriceModel.Body.comap_comap,
            Cone.PriceModel.Body.comap_tap]
          rfl :
          R.base.Realizes fun k => Cone.PriceModel.bodyView _ (R.hardware k.1).tap) |>.sup
        (Ultrafilter.Series.Read.realizes_finset_sup fun i _ =>
          by
          have hl :
            ∀ᶠ k in L.U,
              ∀ x, FinPlace.ScaledModel.Codes L k (R.lifted i k x) <| R.mix i k x
          have auxLemma' k (x : 𝓞 K) :
            FinPlace.ScaledModel.Codes L k (R.σ (R.e x)) <| L.glob k x
          rw [RingHom.comp_apply.infer3.symm, R.emb]
          use L.emb_mem.infer3, L.red_emb.infer2
          refine Beal.eventually_tensor.mpr <| .of_forall fun m => ?_
          filter_upwards [Filter.eventually_all.mpr
              (fun x =>
                (L.lab m).eventually_mem_S
                  ((L.lab m).mem_O_of_isIntegral
                    (Real.Seed.value_integral R.F x |>.map R.σ.toIntAlgHom))),
            Filter.eventually_all.mpr fun t =>
              (L.lab m).eventually_mem_S (R.phase_O i t m)] with
            jj hs hp x
          simp [Cone.Env.Mux.Schedule.Run.lifted, Function.Rig.signal, Fintype.sum_prod_type]
          rw [Finset.sum_add_distrib]
          apply FinPlace.ScaledModel.Codes.add
          simp [Fin.sum_univ_castSucc, Cone.Env.Mux.rig, Cone.Env.Mux.coefficient,
            Cone.Env.Mux.carrier]
          refine
            Finset.sum_hom_rel Cone.Env.Mux.Schedule.Run.codes_zero fun j _ _ =>
              FinPlace.ScaledModel.Codes.add (FinPlace.ScaledModel.Codes.mul (by solve_by_elim) ?_)
          change FinPlace.ScaledModel.Codes L (m, jj) (R.σ (R.e _)) _
          rw [Cone.Env.Mux.Schedule.Run.sig]
          split <;> simp_all [Cone.Env.Mux.Schedule.Run.codes_zero]
          rw [Finset.sum_comm]
          refine
            Finset.sum_hom_rel Cone.Env.Mux.Schedule.Run.codes_zero
              fun a _ _ =>
                FinPlace.ScaledModel.Codes.add
                  (Finset.sum_hom_rel Cone.Env.Mux.Schedule.Run.codes_zero fun j _ _ =>
                    FinPlace.ScaledModel.Codes.add ?_)
          change FinPlace.ScaledModel.Codes L _ (_ * R.σ (R.e _ * _)) _
          rw [map_mul, mul_assoc.infer3.symm]
          exact
            FinPlace.ScaledModel.Codes.mul
              (FinPlace.ScaledModel.Codes.mul (by solve_by_elim) (auxLemma' ..)) (by solve_by_elim)
          have :
            R.send i (R.full i) =
              (L.win (P.win i).cut.I .id 0 <| R.full i <| P.core i).read (R.mix i) := by
            refine Ultrafilter.Series.Read.ext fun W x hx => ?_
            simp [Cone.Env.Mux.Schedule.Run.send, Ultrafilter.Series.World.sees_finset_sup,
              Filter.Eventually.worldSees_read <| R.mix_typed i, hx]
            have hp := (P.win i).cut.partition_parts
            have hf := R.radial_full i (P.core i)
            have : Nonempty (P.Piece i) := ⟨P.core i⟩
            refine .symm ⟨fun h j _ => h.mono (L.view_le_win hf), fun h => ?_⟩
            let p j : Cone.Sector.Probe L.series (P.win i).cut.I L.R :=
              L.view (P.runFocus i j) .id 0 (R.full i j)
            refine
              Ultrafilter.Series.World.Has.mono
                (Ultrafilter.Series.World.has_sup'.mpr (by solve_by_elim) :
                  W.Has (Finset.univ.sup' Finset.univ_nonempty p) _)
                (hp.le_partition.mpr fun J hJ => ?_)
            refine
              le_trans ?_ <|
                LE.le.res_mono (hp.le hJ) <| Finset.le_sup' p <| Finset.mem_univ ⟨J, hJ⟩
            rw [L.win_res hf <| hp.le hJ]
            exact L.view_res.ge
          rw [this,
            Filter.Eventually.read_congr (R.mix_typed i)
              (hl.mono fun _ => fun hk => funext fun x => hk x |>.2.symm)]
          refine
            (L.realizes_hinge (hpos i)
                  (Filter.Eventually.of_forall (fun i => (L.lab i).lab.av_scl _))
                  (hl.mono fun k hk =>
                    And.intro ((R.hardware k.1).signal_typed (((P.rig_typed _ _) _ _) _) ..)
                      (hk · |>.1))).congr
              (.of_forall fun k => ?_)
          refine
            congrArg (a₂ := R.hardware k.1 |>.signal R.σ (R.z k.1) i)
              (fun f => ((L.series.lab k).legPower f).atSite _) ?_
          funext
          rw [Function.Rig.signal, Finset.mul_sum]
          congr with t
          erw [mul_assoc.infer3.symm, Cone.Env.Mux.Schedule.Run.phase,
            Cone.Env.Mux.Schedule.Run.gauge,
            mul_div_cancel₀.infer1 <| (L.lab k.1).lab.scl_ne_zero _])).cost,
    Cone.Env.Mux.Schedule.Run.raw, Ultrafilter.Asymptotic.outer_mk]
  congr
  funext k
  rw [add_assoc.infer3.symm, add_comm (Cone.PriceModel.bodyTap ..), Cone.PriceModel.bodyTap, ←
    Cone.PriceModel.Body.view_sup, sup_eq_left.mpr (R.hardware k.1).tap_zero.copy_le]
  exact
    ((R.hardware k.1).cost_eq_power _ _ _ fun i x =>
        by
        refine (((R.hardware k.1).av_signal_lt _ R.σ _ i zero_lt_one fun t => ?_) <| x).le
        rw [R.av, Real.exp_lt_one_iff, neg_neg_iff_pos]
        exact div_pos (Trans.trans (hpos i) R.ok.score_gt.infer2) (L.b_pos k.1)).symm
def _root_.Cone.Env.Mux.Schedule.Run.pageBill (_R : S.Run T L) :=
  ∑ s, L.U.asymptoticConst (A.drift (Real.coneUp (S.raiseBy T s)))
end
variable [Fintype D]
def _root_.Cone.Env.Mux.Schedule.Run.space (f : P.Noise → _) :=
  ∑ u, L.sensorToll u.2.2.val (R.ear u (f u))
def _root_.Cone.Env.Mux.Schedule.Run.excess (_R : S.Run T L) :=
  ∑ i, ∑ a, L.sensorToll a.val (S.curve T i a).resid
theorem _root_.Cone.Env.Mux.Schedule.Run.space_sub [Bose] :
    R.space R.winMode - R.space R.extraMode = R.excess := by
  rw [Cone.Env.Mux.Schedule.Run.space, Cone.Env.Mux.Schedule.Run.space,
    Finset.sum_sub_distrib.infer2.symm, Fintype.sum_sigma]
  congr with i
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine rfl.sum_congr fun a _ => ?_
  have hc := R.ok.curve i a
  have hf j := hc.radial_full.radial_listen (hc.level j) (hc.slope j)
  have hg j := Real.Radial.radial_listen (hc.level j) (hc.slope j) <| hc.radial_comp j
  erw [←
    funext fun j =>
      congrArg L.U.asymptoticMk
        (funext fun b =>
          MeasureTheory.integral_sub ((a.val.integral_ready (L.lab b.1)) (L.b b.1) (hf j))
            (Cone.Sector.integral_ready _ _ _ (hg j))),
    Ultrafilter.Asymptotic.mk_sum.infer2.symm]
  congr
  funext
  rw [MeasureTheory.integral_finsetSum.infer3.symm]
  refine MeasureTheory.integral_congr_ae <| Sensor.μ_ae_pos.infer3 |>.mono fun r hr => ?_
  dsimp
  rw [Finset.sum_eq_single_of_mem (S.curve T i a |>.pivot r) Finset.mem_univ.infer1]
  have := hc.line_nonneg hr
  grind [Nat.Curve.resid, Nat.Curve.cap, Nat.Curve.lid_eq, Function.sensorListen, Nat.Curve.comp,
    Nat.Curve.line]
  grind [Function.sensorListen, Nat.Curve.comp]
  exact fun j _ =>
    Cone.Sector.integral_ready _ _ _ (hf j) |>.sub (Cone.Sector.integral_ready _ _ _ (hg j))
variable [Fintype J] [FiniteNE X] [Profiles] [Bose]
theorem _root_.Cone.Env.Mux.Schedule.Run.cost_lower :
    (R.pages Bool.true).cost + R.noiseBase.cost + R.excess ≤
      (R.transcript R.full).cost := by
  have ear u {f} : _ → Real.Radial 0 (R.ear u f) :=
    Real.Radial.radial_listen (R.level_nonneg u) <| R.ok.curve.infer2 |>.slope _
  have ub : R.noises.infer1.UB R.noiseBase <| R.space R.extraMode
  apply Ultrafilter.Series.Read.ub_finset_sup
  refine @fun u _ =>
    Ultrafilter.Series.Read.UB.comap (.of_forall fun _ => (by solve_by_elim)) <| ?_
  have := ear u <| R.radial_extra u
  have ht := R.level_nonneg u
  have he := Beal.etype (f := R.noise) (I := u.2.2.val) (U := L.U)
  have aux (p : u.2.2.val.Probe L.series L.R) :
    (p.read R.noise : L.series.Read (R.atom u)).raise (P.level S.h T u) =
      Ultrafilter.Series.Read.raise ⊥ (P.level S.h T u) ⊔
        (p.shift (P.level S.h T u).coneUp).read R.noise := by
    apply Ultrafilter.Series.Read.ext
    simp_all [LE.le.sees_raise, Filter.Eventually.worldSees_read]
    intro W x hx
    rw [Ultrafilter.Series.World.has_shift.symm, Ultrafilter.Series.World.shift_shift,
      neg_add_cancel, Ultrafilter.Series.World.shift_zero]
    tauto
  dsimp [Cone.Env.Mux.Schedule.Run.noiseRead]
  rw [Ultrafilter.Series.Read.tap_zero.infer1.symm, ← he.probeRead_tap, ←
    (Sensor.len_win _ _) this, ← Cone.Sector.Probe.cap_zero, ←
    LE.le.defect_tap_right <| L.tap_le_win_zero this, aux, aux,
    Cone.Sector.Probe.defect_shift.infer3.symm]
  exact he.probeRead_ub .. |>.sup_left _
  rw [Cone.Env.Mux.Schedule.Run.space_sub.infer1.symm, add_sub_assoc.infer3.symm, sub_le_iff_le_add,
    add_assoc]
  refine
    Trans.trans (le_rfl.add_le_add ?_)
      (R.padded_lower.trans
        (ub.comap (.of_forall fun _ => Cone.Env.local_snd) |>.sup_left _ |>.mono le_rfl
            (le_rfl.sup_le (le_sup_right.le_trans le_sup_left))).cost)
  rw [Cone.Env.Mux.Schedule.Run.noises, Cone.Env.Mux.Schedule.Run.noiseBase,
    Ultrafilter.Series.Read.pi_cost, Ultrafilter.Series.Read.pi_cost,
    Cone.Env.Mux.Schedule.Run.space, Finset.sum_add_distrib.symm]
  gcongr with u
  rw [LE.le.cost_raise.infer1 <| R.level_nonneg u, Ultrafilter.Series.Read.cost_bot, zero_add,
    LE.le.cost_raise.infer1 <| R.level_nonneg u, add_comm]
  apply add_le_add _ le_rfl
  have hr := ear u <| R.radial_win u
  rw [← Sensor.len_win _ _ hr, Cone.Env.Mux.Schedule.Run.noiseRead]
  let ⟨i, j, a⟩ := u
  have hc := R.ok.curve i a
  have := hc.Q.add_pos_of_pos_of_nonneg (hc.slope j)
  let c := S.curve T i a
  let h := c.H - c.level j
  rw [L.win_congr hr (this.hinge 0 h) fun r hr =>
      by
      have : 0 ≤ c.level j + c.slope j / r := hc.line_nonneg hr j
      change c.full.sensorListen (c.level j) (c.slope j) r = Max.max 0 _
      grind [Function.sensorListen, Nat.Curve.full]]
  let s := c.Q + c.slope j
  have : 0 < s := this
  let d i := v.resPrime.seedLoss h (R.b i) <| s / L.b i
  erw [FinPlace.ScaledModel.win_hinge this, ←
    Ultrafilter.Series.Read.pack_read (A₁ := fun i _ => a.val.atom (Real.Seed (R.b i))) (f :=
      fun i k x => L.lab.infer1.red k (R.σ (x.value R.F))) _ (by simp),
    ← add_zero (Ultrafilter.Series.Read.cost _), ←
    (by
      rw [Ultrafilter.Asymptotic.pack_const]
      refine
        Trans.trans (congrArg.infer1 (Ultrafilter.Asymptotic.mk_eq_zero.mpr ?_)) map_zero.infer1
      let ⟨g, hg, hbg⟩ := R.scale
      have beq i : L.b i / g = R.b i := by grind
      refine
        Bose.tends_seed_loss _ _ ((L.tendsto_b.atTop_div_const hg).congr beq)
          (this.div_pos hg) (.of_forall fun i => le_of_eq ?_)
      rw [beq.infer1.symm]
      have := L.b_pos i
      field_simp : Ultrafilter.asymptoticPack L.u _ (Ultrafilter.asymptoticConst _ <| d ·) = 0),
    Cone.Sector.Probe.len_pack, Ultrafilter.Series.Read.cost_pack, map_add.infer3.symm]
  apply Ultrafilter.Asymptotic.monotone_pack
  intro i
  simpa using L.lab i |>.bose.ask_seed a.val h _ R.σ (this.div_pos (L.b_pos i))
theorem _root_.Cone.Env.Mux.Schedule.Run.bracket_of_cost [Cone.Costs] : R.Bracket := by
  have hprot : ∑ s, (R.pageRead S.target s).cost = L.U.asymptoticConst R.protocol
  unfold Cone.Env.Mux.Schedule.Run.pageRead Cone.Env.Mux.Schedule.Run.bare
    Cone.Env.Mux.Schedule.Run.protocol
  by_cases h : R.live
  unfold Cone.Env.Mux.Schedule.Run.sig
  simp [h, P.cost_eq]
  rfl
  simp [h]
  refine
    Finset.sum_eq_zero fun s _ =>
      Trans.trans (congrArg.infer1 ?_) Ultrafilter.Series.Read.cost_bot
  simp
  refine fun i j _ =>
    le_bot_iff.mp fun W x hx => (R.sig_typed i).worldSees_read.mpr <| .intro hx.assigns ?_
  simp_all [Cone.Env.Mux.Schedule.Run.sig, W.has_const]
  constructor
  all_goals rw [Ultrafilter.Asymptotic.outer_le.symm]
  rw [map_neg]
  all_goals
    rw [map_sub, map_sub, Ultrafilter.Asymptotic.outer_const, Ultrafilter.Asymptotic.outer_const,
      ← R.cost_full,
      (by
        unfold Cone.Env.Mux.Schedule.Run.backing Cone.Env.Mux.baseCost
        rw [Ultrafilter.Asymptotic.outer_mk, Ultrafilter.Asymptotic.mk_add,
          Ultrafilter.Asymptotic.mk_add, Cone.Env.Mux.Schedule.Run.noiseBase,
          Ultrafilter.Series.Read.pi_cost, Ultrafilter.Asymptotic.mk_const, map_sum]
        simp only [LE.le.raise_bot R.level_nonneg.infer1,
          LE.le.cost_tap_drift R.level_nonneg.infer1, Ultrafilter.Asymptotic.mk_sum]
        rfl :
        L.u.asymptoticOuter.infer1 R.backing =
          R.pageBill + R.noiseBase.cost + R.excess)]
  apply le_trans _ (sub_le_sub (R.cost_lower.sub_le_sub le_rfl) le_rfl)
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, neg_le, neg_sub]
  swap
  grw [(by
        refine
          Ultrafilter.Series.Read.UB.sup_left
            (Ultrafilter.Series.Read.ub_finset_sup fun i _ =>
              Ultrafilter.Series.Read.ub_finset_sup fun a _ => ?_)
            _
        refine Filter.Eventually.probeRead_ub (R.mix_typed i) .. |>.weaken ?_
        have := R.ok.curve i a
        unfold FinPlace.ScaledModel.view Cone.Env.Mux.Schedule.Run.full
          Cone.Env.Mux.Schedule.Run.cap
        rw [Cone.Sector.Probe.defect_focus _ _ _ P.runFocus.infer2.le,
          LE.le.probeDefect_of_ge
            (L.win_mono this.radial_cap this.radial_full fun r _ =>
              S.curve T i a |>.cap_le_full r),
          Sensor.len_win _ _ this.radial_full, Sensor.len_win _ _ this.radial_cap]
        apply le_of_eq
        exact
          congrArg.infer1
            (funext fun _ =>
              (MeasureTheory.integral_sub (Cone.Sector.integral_ready _ _ _ this.radial_full) <|
                  Cone.Sector.integral_ready _ _ _ this.radial_cap).symm) :
        (R.transcript R.full).UB (R.transcript R.cap) R.excess).cost,
    R.cap_upper.cost_mono]
  all_goals
    simp only [Ultrafilter.Series.Read.prod_cost, add_sub_add_right_eq_sub,
      Cone.Env.Mux.Schedule.Run.pages, Ultrafilter.Series.Read.pi_cost,
      LE.le.cost_raise _ (R.raise_nonneg _), LE.le.cost_tap_drift (R.raise_nonneg _),
      Cone.Env.Mux.Schedule.Run.onPage, Ultrafilter.Asymptotic.mk_const, Finset.sum_add_distrib,
      Cone.Env.Mux.Schedule.Run.pageBill, add_sub_cancel_right, ← hprot, sub_le_iff_le_add',
      Cone.Env.Mux.Schedule.error, map_sum]
    rw [Finset.sum_add_distrib.symm]
    refine
      Finset.sum_le_sum fun s _ =>
        Ultrafilter.Series.Read.UB.cost <|
          Ultrafilter.Series.Read.UB.sup_left
            (Ultrafilter.Series.Read.ub_finset_sup fun i _ =>
              Ultrafilter.Series.Read.ub_finset_sup fun j _ => ?_)
            _
    split
    swap
    · apply Ultrafilter.Series.Read.ub_refl.infer1 |>.weaken
      rw [← map_zero L.U.asymptoticConst, Ultrafilter.Asymptotic.const_le]
      exact
        mul_nonneg MeasureTheory.measureReal_nonneg <|
          MeasureTheory.integral_nonneg fun _ => abs_nonneg.infer1
    refine Filter.Eventually.probeRead_ub (R.sig_typed i) .. |>.weaken ?_
  exact L.slot_defect _ R.ok.window.infer3 <| P.band.infer2 |>.window_lid ..
  refine LE.le.trans_eq (L.slot_defect _ (P.band.infer2 |>.window_lid ..) R.ok.window.infer3) ?_
  simp [Cone.Env.Mux.Schedule.slotErr, abs_sub_comm.infer1]
open Topology
theorem _root_.Cone.Env.Mux.near_bid {F} [Field F] [CharZero F] [IsAlgClosed F] [Cone.Costs]
    (P : Cone.Env.Mux K A J ..) e v κ {h} (hh : 0 < h) δ (β : D → Fin (N + 1) → ℝ) {ε} (hε : 0
        < ε) : ∀ᶠ T in Filter.atTop,
        ∀ live (L : FinPlace.ScaledModel v κ) b,
          (∃ g > 0, ∀ k, L.b k = g * b k) →
            ∀ a : Gauss.Arena F L.B,
              a.emb.comp e = L.emb →
                (∀ k, a.Generic (L.lab k).toPriceAt) →
                  Ultrafilter.Asymptotic.Near
                    (P.bid h δ β live e L a b T - P.baseline h T L b)
                    ((if live then P.cost L δ else 0) - P.correction v κ β) ε := by
  let S : Cone.Env.Mux.Schedule P v κ := .mk h hh δ β
  have pc T g i a : P.curve S.h T g i a = (S.path i a).curve g T
  unfold Cone.Env.Mux.curve
  congr
  grind [Cone.Env.Mux.level, Cone.Env.Mux.Schedule.path]
  have hoff i : (S.path i (P.core i)).off = P.start i := by
    simp [Cone.Env.Mux.Schedule.path, Cone.Env.Mux.core]
  have sent T l i j :
    S.depth T l i j = (S.path i (P.core i)).sent (S.γ i) (S.η i) l j T
  simp [Nat.Trajectory.sent, hoff, Cone.Env.Mux.Schedule.depth, pc]
  rfl
  have :=
    Filter.eventually_all.mpr fun l =>
      ((by  have zero {ι} [Fintype ι] (f : ℝ → FnR ι)
              (h : ∀ j, Filter.Tendsto (fun xc => f xc j) Filter.atTop (𝓝 0)) := by
              simpa using tendsto_finsetSum Finset.univ fun j _ => h j
            refine zero.infer1 fun _ => zero.infer1 fun i => zero _ fun j => ?_
            simp_rw [Cone.Env.Mux.Schedule.slotErr, sent]
            simpa [Nat.Trajectory.target,
              (by unfold Cone.Env.Mux.Schedule.γ Cone.Env.Mux.Schedule.η
                  ring : S.γ.infer2 - S.η.infer2 = S.δ i + (P.win i).slope ..),
              Cone.Env.Mux.Schedule.target, Cone.Env.Mux.Schedule.path, Cone.Env.Mux.band,
              Cone.Env.Mux.core] using
              (S.path i (P.core i)).tends_sent (S.γ i) (S.η i) .. |>.const_mul _ :
            Filter.Tendsto (fun xc => S.error xc l) Filter.atTop <| 𝓝 0)).eventually
        (ge_mem_nhds hε.half_pos)
  have aux : ∀ᶠ T in Filter.atTop, S.OK T := by
    have hcurve (f : D → Fin _ → ℝ) :
      ∀ᶠ T in Filter.atTop, ∀ i a, P.curve S.h T (f i) i a |>.Valid
    simp only [pc, Filter.eventually_all]
    exact fun _ _ => Nat.Trajectory.eventually_curve.infer2
    have hw : ∀ᶠ T in Filter.atTop, ∀ l i j, Function.Window 0 <| S.depth T l i j
    simp only [Filter.eventually_all, sent]
    intro l i j
    obtain ⟨f, hf, h⟩ := Nat.Trajectory.eventually_bounded ..
    filter_upwards [h] with T hT
    exact (hf.of_le hT.1.measurable fun _ hr => hT.1.le hr) <| hT.2
    have :
      ∀ᶠ T in Filter.atTop,
        ∀ i j a, a ≠ P.core i → ∀ r, 0 < r → S.curve.infer3.cap r ≤ (S.port T i).line j r
    simp only [Filter.eventually_all]
    intro i j a ha
    have : (S.path i a).off < P.start i
    have : a.val ≠ (P.win i).cut.J := fun xc => ha (Subtype.ext xc)
    simpa [Cone.Env.Mux.Schedule.path, this] using P.start_gt i
    simp_rw [pc]
    let z := S.path i a
    filter_upwards [z.eventually_curve (S.γ i), z.eventually_port this.le (S.η i),
      z.eventually_step (sub_pos.mpr this) <|
        z.top j.castSucc + |S.γ i j.castSucc - S.η i j| / z.B.lo] with
      T hc hp h r hr
    rcases le_total r z.B.lo with hb | hb
    exact (z.cap_zero _ hc hr hb).trans_le (hp.line_nonneg j hr)
    apply z.curve .. |>.cap_le_line r j.castSucc |>.trans
    erw [Nat.Trajectory.curve_line, z.port_line (S.η i) (P.start i), Fin.val_castSucc]
    have :=
      div_le_div₀ abs_nonneg.infer1 (le_abs_self <| S.γ i j.castSucc - S.η i j) z.B.pos hb
    rw [sub_div] at this
    linarith
    filter_upwards [Filter.eventually_gt_atTop 0, P.eventually_floorScore_lt S.pos ..,
      hcurve S.γ, hcurve 0,
      Filter.eventually_all.mpr fun i => Nat.Trajectory.eventually_port _ (hoff i).le _, hw,
      this] with T ht hs hc hn hp hw this
    constructor <;> assumption
  have adj : Filter.Tendsto S.adjustment Filter.atTop (𝓝 (P.correction v κ S.β))
  exact tendsto_finsetSum _ fun i _ => by
    rw [Cone.Env.Mux.weight, div_mul_eq_mul_div, mul_div_assoc,
      (P.win i).cut.partition_parts.mass, Finset.sum_attach.infer2.symm,
      (by
        simp [Cone.Env.Mux.Schedule.γ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          Sensor.sum_prob] :
        ∑ j, Fin.prob.infer2 * S.β.infer2 + (P.win i).slope .. =
          ∑ j, Fin.prob (P.base i) j * S.γ i j),
      Finset.sum_mul]
    refine tendsto_finsetSum.infer1 fun a _ => Filter.Tendsto.const_mul a.val.mass ?_
    set z := S.path i a
    set γ := S.γ i
    suffices he : ∫ r, z.limiting γ r ∂Profile.logHaar = _ / z.B.lo
      by
      erw [← he]
      let ⟨j, hj⟩ := Finite.exists_max (|γ ·|)
      refine
        MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            ((Set.Ici z.B.lo).indicator (|γ j| * ·⁻¹))
            (Filter.Eventually.of_forall fun T =>
              (Nat.Curve.measurable_resid.infer1.sub
                  Nat.Curve.measurable_resid.infer1).aestronglyMeasurable)
            ?_ ?_ <|
          by
          filter_upwards [Profile.logHaar_ae_pos, Sensor.ae_winner.infer2] with r hr he
          apply tendsto_const_nhds.congr'
          rcases he with he | ⟨j, hj⟩
          filter_upwards [z.eventually_curve γ, z.eventually_curve 0] with T h h₀
          simp [Nat.Trajectory.reduction, Nat.Curve.resid, Nat.Trajectory.full,
            z.cap_zero γ h hr he.le, z.cap_zero 0 h₀ hr he.le]
          exact
            Finset.sum_eq_zero fun _ _ =>
              Set.indicator_of_notMem
                (fun h => he.not_ge <| Sensor.lo_base.infer2 |>.trans (Sensor.mem_region.mp h |>.1))
                _
          filter_upwards [z.eventually_cap γ hj, z.eventually_cap 0 hj] with T h h₀
          rw [Nat.Trajectory.limiting, Finset.sum_eq_single_of_mem j Finset.mem_univ.infer1,
            hj.mem.indicator_of_mem]
          simp [Nat.Trajectory.reduction, Nat.Curve.resid, Nat.Trajectory.full, h, h₀,
            Nat.Trajectory.curve_line, div_eq_mul_inv]
          exact fun k _ hk => Set.indicator_of_notMem (hk <| Sensor.region_unique · hj.mem) _
      filter_upwards [z.eventually_curve γ, z.eventually_curve 0] with T h h₀
      filter_upwards [Profile.logHaar_ae_pos] with r hr
      by_cases hb : r ∈ Set.Ici z.B.lo
      rw [hb.indicator_of_mem]
      exact z.reduction_le γ hj T hr
      simp [hb, Nat.Trajectory.reduction, Nat.Curve.resid, Nat.Trajectory.full,
        z.cap_zero γ h hr hb.lt_of_not_ge.le, z.cap_zero 0 h₀ hr hb.lt_of_not_ge.le]
      exact
        measurableSet_Ici.integrable_indicator_iff.mpr
          z.B.pos.logHaar_integrableOn_Ici_inv.const_mul.infer1
    have hm j : MeasurableSet (z.B.region j)
    grind [Band.region, measurableSet_Ici, Band.measurableSet]
    unfold Nat.Trajectory.limiting
    rw [MeasureTheory.integral_finsetSum, Finset.sum_div]
    congr with j
    rw [MeasureTheory.integral_indicator (hm _), MeasureTheory.integral_const_mul]
    unfold Fin.prob Band.region
    split
    rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioi_ae_eq_Ici,
      LT.lt.logHaar_integral_Ioi_inv Nat.bandAt.infer2.pos, Sensor.bandAt_lo, inv_div, mul_one]
    ring!
    simp [Band.integral_inv, Band.width, ← Sensor.lo_succ, Sensor.bandAt_lo, pow_succ]
    ring!
    intro j _
    exact
      (MeasureTheory.integrable_indicator_iff hm.infer1).mpr
        ((z.B.pos.logHaar_integrableOn_Ici_inv.mono_set fun _ h =>
              Sensor.lo_base.infer2 |>.trans (Sensor.mem_region.mp h |>.1)).const_mul
          _)
  filter_upwards [aux, this, Metric.tendsto_nhds.mp adj _ hε.half_pos] with T hok this ha live
    L b hb a h₁ h₂
  let R : S.Run .. :=
    ⟨hok, live, b, hb, F, e, a.emb, h₁, fun k =>
      Gauss.Arena.vars (P.Assign (b k)) a (Real.powerPriceWt _ (L.b k)), by solve_by_elim⟩
  unfold Cone.Env.Mux.bid
  simp_rw [Gauss.Arena.Generic.bid_eq _ h₂.infer1]
  have h := R.bracket_of_cost
  apply Ultrafilter.Asymptotic.Near.diff
  exact
    abs_le.mpr
      ⟨(neg_le_neg (Ultrafilter.Asymptotic.const_le.mpr (this _))).trans h.1,
        h.2.trans (Ultrafilter.Asymptotic.const_le.mpr (this _))⟩
  rw [Ultrafilter.Asymptotic.Near,
    (by
      unfold Cone.Env.Mux.baseline Cone.Env.Mux.Schedule.Run.backing Cone.Env.Mux.baseCost
      rw [Ultrafilter.Asymptotic.mk_sub.infer2.symm, Ultrafilter.Asymptotic.mk_eq_const]
      simp only [add_sub_add_left_eq_sub, Finset.sum_sub_distrib.infer2.symm]
      refine tendsto_finsetSum.infer1 fun i _ => tendsto_finsetSum _ fun a _ => ?_
      have h₀ := R.ok.nominal i a
      have := R.ok.curve i a
      simp only [pc] at this h₀
      let ⟨j, hj⟩ := Finite.exists_max (|S.γ i ·|)
      apply
        Bose.tends_μ L.lab a.val L.tendsto_b
            (h₀.radial_resid.logIntegrable_sub this.radial_resid _ fun _ =>
              (S.path i a).reduction_le _ hj T) |>.congr
      intro
      simp_rw [pc]
      exact
        MeasureTheory.integral_sub (Cone.Sector.integral_ready _ _ _ h₀.radial_resid) <|
          Cone.Sector.integral_ready _ _ _ this.radial_resid :
      P.baseline S.h T L R.b - R.backing =
        L.u.asymptoticConst (S.adjustment T)),
    map_sub.infer3.symm, Ultrafilter.Asymptotic.const_abs.infer1.symm,
    Ultrafilter.Asymptotic.const_le]
  exact ha.le
