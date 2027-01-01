-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.JetBounds.Aligned
noncomputable section
variable {ι : Type}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (u) (X : TyOn ι) [CommRing.Each X]
def _root_.Filter.germIdeal : Ideal (∀ i, X i)
    where
  carrier := {x | ∀ᶠ i in u, x i = 0}
  zero_mem' := Filter.Eventually.of_forall fun _ => rfl
  add_mem' := @fun x y hx hy => by
    exact hx.and hy |>.mono <| by simp_all
  smul_mem' := fun c x hx => hx.mono (by simp_all)
def _root_.Filter.GermRing :=
  _ ⧸ Filter.germIdeal u X
deriving CommRing
variable {X}
def _root_.Filter.germRingMk : (∀ i, X i) →+* Filter.GermRing u X :=
  Ideal.Quotient.mk.infer1
lemma _root_.Filter.germRingSurj : Function.Surjective <| Filter.germRingMk u (X := X) :=
  Ideal.Quotient.mk_surjective
variable {x : ∀ i, X i} {Y u} [CommRing.Each Y] (f : ∀ i, X i →+* Y i)
lemma _root_.Filter.GermRing.eq_zero : u.germRingMk x = 0 ↔ ∀ᶠ i in u, x i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem
lemma _root_.Filter.GermRing.eq {y} :
    u.germRingMk x = u.germRingMk y ↔ ∀ᶠ i in u, x i = y i := by
  rw [sub_eq_zero.symm, map_sub.infer3.symm, Filter.GermRing.eq_zero]
  simp [sub_eq_zero]
lemma _root_.Filter.GermRing.cast_zero {n : ℕ} :
    (∀ i, (n : X i) = 0) → (n : Filter.GermRing u X) = 0 := by
  rw [← map_natCast u.germRingMk, Filter.GermRing.eq_zero]
  simp_all
def _root_.Filter.GermRing.map : u.GermRing X →+* Filter.GermRing u Y :=
  Ideal.Quotient.lift _ (u.germRingMk.comp (RingHom.pi fun i => (f i).comp (Pi.evalRingHom ..)))
    fun _ hx => Filter.GermRing.eq_zero.mpr (hx.mono (by simp_all))
lemma _root_.Filter.GermRing.map_mk x :
    Filter.GermRing.map f (u.germRingMk x) = Filter.germRingMk u fun i => f i <| x i :=
  rfl
def _root_.Filter.GermRing.witt {p : ℕ} [Fact p.Prime] {n} :
    p.WittVector (u.GermRing X) →+* Filter.GermRing u fun i => p.wittW n (X i) :=
  RingHom.liftOfSurjective (WittVector.map u.germRingMk)
    (WittVector.map_surjective _ u.germRingSurj)
    ⟨u.germRingMk.comp
        (RingHom.pi fun i => Nat.wittW.map (Pi.evalRingHom X i) |>.comp Nat.wittW.ofFull),
      fun x hx => by
        have : ∀ᶠ i in u, ∀ j : n.Fin, x.coeff j i = 0
        exact Filter.eventually_all.mpr fun j => Filter.GermRing.eq_zero.mp (by rw
            [WittVector.map_coeff.infer3.symm, hx, WittVector.zero_coeff])
        exact
          Filter.GermRing.eq_zero.mpr (this.mono fun i hi => TruncatedWittVector.ext (by simp_all))⟩
end
  -- From OAI/NumberTheory/Beal/Jets/Place.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/Jets/Main.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
section
variable [Field ι] [NumberField ι] {v : FinPlace ι} {κ} (Z : v.ScaledModel κ)
  (b : v.resPrime.Budget)
  {P : v.resPrime.Prism ι}
structure _root_.FinPlace.ScaledModel.Placed (C : Z.U.Coeff P.R (Z.buildX b)) where
  compatibility x : ∀ᶠ j in Z.U, C.rep (P.of x) j = Z.buildLit b j (Nat.modO _ x)
  teich {x} :
    P.isTeich x →
      x ≠ 0 →
        ∃ z,
          ‖z‖ ≤ 1 ∧
            z ≠ 0 ∧
              (∀ i, P.w i x = v.resPrime.val ^ (2 * b.n) * -Real.log ‖z‖) ∧
                ∀ᶠ j in Z.U,
                  C.rep x j =
                    Jets.Over.l (Nat.wittW.teich (Nat.redMk v.resPrime.val (Z.sec b.n z j)))
  eta s τ : ∀ᶠ j in Z.U, Z.buildListen b s τ j (C.rep (P.eta (s, v.jetsEmb τ)) j) = 0
def _root_.FinPlace.ScaledModel.sectionRed {k} (hk : k ∣ v.resPrime.val ^ b.n) :
    v.resPrime.OC →+* Filter.GermRing Z.U.toFilter fun xc => k.Red (Z.R xc) :=
  have mem i (x : v.resPrime.OC) := (Z.lab i).eventually_mem_S (Z.cp_mem_O i b.n x.property)
  { toFun x := Filter.germRingMk Z.U.toFilter (k.redMk <| Z.sec b.n x ·)
    map_one' := by
      simp [FinPlace.ScaledModel.sec]
      rfl
    map_zero' := by
      simp
      rfl
    map_add' x
      y := by
      rw [map_add.infer3.symm, Filter.GermRing.eq]
      refine Beal.eventually_tensor.mpr (Filter.Eventually.of_forall fun i => ?_)
      have := Z.exists_spec i b.n |>.choose_spec
      filter_upwards [Z.dvd_error b.n i ((this.alg _).sub ((this.alg _).add (this.alg _)))
          (this.add _ _),
        mem i x, mem i y, mem i (x + y)] with j hd h1 h2 h3
      erw [Nat.Primes.LocalModel.red_sub.infer1 h3 <| AddMemClass.add_mem h1 h2,
        Nat.Primes.LocalModel.red_add.infer1 h1 h2] at hd
      rw [Pi.add_apply, map_add.infer3.symm, sub_eq_zero.symm, map_sub.infer3.symm,
        Nat.Red.mk_eq_zero]
      apply Nat.cast_dvd_cast hk |>.trans
      rwa [Nat.cast_pow]
    map_mul' x
      y := by
      rw [map_mul.infer3.symm, Filter.GermRing.eq]
      refine Beal.eventually_tensor.mpr (Filter.Eventually.of_forall fun i => ?_)
      have := Z.exists_spec i b.n |>.choose_spec
      filter_upwards [Z.dvd_error b.n i (this.alg.infer1.sub (this.alg.infer1.mul this.alg.infer1))
          (this.mul x.property y.property),
        mem i x, mem i y, mem i (x * y)] with j hd h1 h2 h3
      erw [Nat.Primes.LocalModel.red_sub _ h3 (h1.mul_mem h2),
        Nat.Primes.LocalModel.red_mul _ h1 h2] at hd
      rw [Pi.mul_apply, map_mul.infer3.symm, sub_eq_zero.symm, map_sub.infer3.symm,
        Nat.Red.mk_eq_zero]
      apply Nat.cast_dvd_cast hk |>.trans
      rwa [Nat.cast_pow] }
structure _root_.FinPlace.ScaledModel.PlacedGerm
    (φ : P.R →+* Filter.GermRing Z.U.toFilter (Z.buildX b)) where
  of x : φ (P.of x) = Filter.germRingMk Z.U.toFilter fun _ => Jets.Over.r x
  teich {x} :
    P.isTeich x →
      ∃ z : v.resPrime.OC,
        φ x =
            Filter.germRingMk Z.U.toFilter
              (fun j =>
                Jets.Over.l (Nat.wittW.teich (Nat.redMk v.resPrime.val (Z.sec b.n z j)))) ∧
          ∀ σ, P.ev (0, σ) x = z ^ v.resPrime.val ^ (2 * b.n)
def _root_.FinPlace.ScaledModel.evalHom :
    v.resPrime.jetsSlot ι → P.R →+* Filter.GermRing Z.U.toFilter (Z.buildQ b) := fun i =>
  (Z.sectionRed b dvd_rfl).comp (((P.ev i).codRestrict _) (P.norm_ev_le_one i))
lemma _root_.Jets.Build.evalHom_def i x :
    Z.evalHom b i x =
      Filter.germRingMk Z.U.toFilter (Nat.redMk _ <| Z.sec b.n (P.ev i x) ·) :=
  rfl
theorem _root_.FinPlace.ScaledModel.buildPlace :
    P.Lifts → ∃ C, Z.Placed (P := P) b C := fun h => by
      obtain ⟨φ, hφ⟩ : ∃ φ, Z.PlacedGerm b φ
      let : _ →+* (Filter.GermRing Z.U.toFilter) (Z.buildX b) :=
        (Filter.GermRing.map fun _ => Jets.Over.l).comp Filter.GermRing.witt
      obtain ⟨φ, ho, ht⟩ :=
        h.lift.infer1 (Filter.GermRing.cast_zero (by simp))
          (Z.sectionRed b
            (dvd_pow_self _
              (by
                have := b.big
                omega)))
          (Filter.germRingMk Z.U.toFilter |>.comp (RingHom.pi fun _ => Jets.Over.r)) this
      use φ, ho, fun {x} hx => ?_
      obtain ⟨z, hz, he⟩ := ht x hx
      refine ⟨z, ?_, he⟩
      simp [hz, FinPlace.ScaledModel.sectionRed, this, ← WittVector.map_teichmuller,
        Filter.GermRing.witt, RingHom.liftOfSurjective_comp_apply]
      exact congrArg.infer1 (funext fun i => congrArg Jets.Over.l
          (by exact Nat.wittW.map_teich (Pi.evalRingHom _ i) _))
      choose this hf using (Filter.germRingSurj.infer1 <| φ ·)
      refine
        .intro
          (.mk this (Filter.GermRing.eq (y := 1) (by simp_all)) (fun x y =>
            by
            apply Filter.GermRing.eq (y := this x + this y).mp
            simp_all) fun x y =>
            by
            apply Filter.GermRing.eq (y := this x * this y).mp
            simp_all)
          <| .mk ?_ ?_ ?_
      exact fun x => by simpa [Jets.Build.lit_modO] using Filter.GermRing.eq.mp (hf.infer1.trans
          (hφ.of x))
      intro x hx hne
      let ⟨z, hz, he⟩ := hφ.teich hx
      refine .intro z <| .intro z.property ⟨?_, ?_, Filter.GermRing.eq.mp
          <| Trans.trans hf.infer1 hz⟩
      refine fun h0 => P.teich_ne hx hne (0, v.jetsEmb 1) ?_
      rw [he, h0, zero_pow v.resPrime.prop.ne_zero.pow_ne_zero.infer1]
      intro i
      rw [P.teich_w hx i (0, i.2), Nat.Primes.Prism.w, he]
      simp
      intro s τ
      have :=
        DFunLike.congr_fun
          (by
            apply h.hom_ext
            exact .intro b.n <| mod_cast Filter.GermRing.cast_zero fun _ => Nat.Red.cast_self
            intro
            rw [RingHom.comp_apply, hφ.of, Filter.GermRing.map_mk, Jets.Build.evalHom_def, P.ev_of,
              Filter.GermRing.eq]
            exact Filter.Eventually.of_forall fun _ => by
              have h j x : Z.glob j x = Z.sec b.n (v.embedding x) j
              simp [FinPlace.ScaledModel.sec, FinPlace.ScaledModel.cp_embedding]
              simp [FinPlace.ScaledModel.buildBranch, h]
              rfl
            refine fun x hx => (hφ.teich hx).elim fun z ⟨hz, he⟩ => ?_
            rw [RingHom.comp_apply, hz, Filter.GermRing.map_mk, Jets.Build.evalHom_def,
              (by
                rw [pow_add, pow_mul, ← he _]
                simpa using P.teich_consistent hx 0 s (v.jetsEmb τ) _ :
                P.ev _ x = z ^ v.resPrime.val ^ (2 * b.n + s)),
              Filter.GermRing.eq]
            have := map_pow (Z.sectionRed b dvd_rfl) z <| v.resPrime.val ^ (2 * b.n + s)
            simp [FinPlace.ScaledModel.sectionRed, ← map_pow, Filter.GermRing.eq] at this
            filter_upwards [this]
            simp_all [FinPlace.ScaledModel.buildLate, Nat.wittW.late_teich] :
            (Filter.GermRing.map <| FinPlace.ScaledModel.buildListen Z b s τ).comp φ =
              FinPlace.ScaledModel.evalHom Z b (s, FinPlace.jetsEmb v τ))
          (P.eta (s, v.jetsEmb τ))
      rw [RingHom.comp_apply, hf.infer1.symm, Filter.GermRing.map_mk, Jets.Build.evalHom_def,
        Filter.GermRing.eq] at this
      simpa [Nat.Primes.Prism.ev_eta_self]
end
section
variable {u} {L : Ultrafilter.Series u} {I p} {b : Nat.Primes.Budget p}
  {X Y : ι → Type} [FiniteGroups X] [FiniteGroups Y] {P₁ : b.Strip → L.BProbe I Y}
structure _root_.Jets.Build.Tracks (P : b.Strip → L.BProbe I X) where
  ceil {t g} : g.Ceil t → (P g).Ceil t
  sup {f g h} : (∀ r, 0 < r → h r = Max.max (f r) (g r)) → P h = P f ⊔ P g
  cool {f g t} : 0 ≤ t → (∀ r, 0 < r → g r = Max.max 0 (f r - t)) → (P f).cool t = P g
  curved : Jets.Curved P
lemma _root_.Jets.Build.Tracks.pull (hp : Jets.Build.Tracks P₁) (f : ∀ i, X i →+ _) :
    Jets.Build.Tracks fun g => P₁ g |>.pull f
    where
  ceil hc := hp.ceil hc |>.pull hc.nonneg f
  sup hs := by rw [hp.sup hs, Ultrafilter.Series.BProbe.pull_sup]
  cool ht hc := by rw [Ultrafilter.Series.BProbe.cool_pull, hp.cool ht hc]
  curved := Jets.Curved.pull hp.curved f
lemma _root_.Jets.Build.tracks_of_pull {f : ∀ i, X i →+ _}
    (hf : ∀ i, Function.Surjective <| f i) (hp : Jets.Build.Tracks fun g => P₁ g |>.pull f) :
    Jets.Build.Tracks P₁
    where
  ceil
    hc := fun W _ hy => by
    simpa [Function.surjInv_eq] using
      (Ultrafilter.Series.BProbe.has_pull.mp
          ((hy.tap_map fun xc => Function.surjInv (hf xc)).mono (hp.ceil hc))).2
  sup
    hs :=
    Ultrafilter.Series.BProbe.pull_inj f hf <|
      by
      simpa [Ultrafilter.Series.BProbe.pull_sup] using hp.sup hs
  cool ht
    hc :=
    Ultrafilter.Series.BProbe.pull_inj f hf <|
      by
      simpa [Ultrafilter.Series.BProbe.cool_pull.infer3.symm] using hp.cool ht hc
  curved := by
    intro t g h k hc A _ _ x
    let z := fun i a => Function.surjInv hf.infer1 <| x i a
    have :
      Ultrafilter.Series.Read.Interp t ((P₁.infer1.pull f).read z) (((P₁ h).pull f).read z)
        ((P₁.infer1.pull f).read z) :=
      hp.curved hc z
    simpa [Ultrafilter.Series.BProbe.read_pull, z, Function.surjInv_eq]
lemma _root_.Jets.Build.tracks_finset_sup {D} (s : Finset D)
    {F : D → b.Strip → L.BProbe I X} : (∀ d, Jets.Build.Tracks <| F d) →
        Jets.Build.Tracks fun g => s.sup fun xc => F xc g :=
  @fun h => by
  classical
  induction s using Finset.induction_on
  use fun hc => hc.nonneg.ceil_bot, fun _ => sup_idem.infer1.symm, fun _ _ =>
    Ultrafilter.Series.BProbe.cool_bot.infer1
  exact @fun _ _ _ _ _ _ _ _ _ =>
    Real.interp_refl.infer2
  rename_i d _ _ ih
  simp
  constructor
  exact fun hc => h.infer1.ceil hc |>.sup <| ih.ceil hc
  intro _ _ _ hs
  rw [h.infer1.sup hs, ih.sup hs, sup_sup_sup_comm]
  intro _ _ _ ht hc
  rw [Ultrafilter.Series.BProbe.cool_sup, h d |>.cool ht hc, ih.cool ht hc]
  intro _ _ _ _ hc _ _ _ x
  simpa [Filter.Eventually.read_sup <| Filter.Eventually.of_forall fun _ => Cone.Env.typed_atom]
      using h d |>.curved hc x |>.sup <| ih.curved hc x
end
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ a₁} {Z : v.ScaledModel κ}
  {b₁ : v.resPrime.Budget} [Z.WindowLaws] {J}
structure _root_.FinPlace.ScaledModel.Project (Z : v.ScaledModel κ) (b : v.resPrime.Budget)
    (a : ℝ) (S : Profile.Shape) {Y : TyOn Z.ι} [CommRing.Each Y]
    (q : ∀ j, S.X (Z.R j) →+ Y j) where
  pos : 0 < a
  surj j : Function.Surjective <| q j
  mul : ∃ β : Profile.Shape.Bilin .., ∀ j x y, q j (β.f x y) = q j x * q j y
  kills I (g : b.Strip) (W : Z.series.World) x :
    W.Has (Plane.probeTap 0 : I.Probe Z.series _) x →
      (∀ j ω, q j (x j ω) = 0) → W.Has (Z.win I S 0 (g <| · / a)) x
lemma _root_.LT.lt.radial_strip (ha : 0 < a₁) (g : b₁.Strip) : Real.Radial 0 (g <| · / a₁) := by
  simpa [div_eq_inv_mul, Function.comp_def] using g.win.toRadial.dilate <| inv_pos.mpr ha
section
variable {S} {Y : TyOn Z.ι} [CommRing.Each Y] [Finite.Each Y]
  {q : ∀ j, S.X (Z.R j) →+ Y j} (P : Z.Project b₁ a₁ S q)
lemma _root_.LT.lt.tracks_win (ha : 0 < a₁) {F : b₁.Strip → _}
    (h : ∀ g, (F g).raw = Z.win J S 0 (g <| · / a₁)) : Jets.Build.Tracks F
    where
  ceil {t g}
    hc := by
    grind [Ultrafilter.Series.BProbe.Ceil,
      Z.win_le_tap (ha.radial_strip g) fun _ hr => hc _ (hr.div_pos ha)]
  sup {f g k}
    hs := Eq.raw_injective <| by simp [h, Z.win_sup (ha.radial_strip f) (ha.radial_strip g),
      show k = f ⊔ g from hs.ext_pos]
  cool {f g t} ht
    hc := by
    apply Eq.raw_injective
    have ht' : 0 - t ≤ 0 := by simpa
    have := ha.radial_strip f
    rw [ht.raw_cool, h, h, Cone.up_neg.infer1.symm, Z.win_shift this, Cone.up_zero.symm,
      Z.win_raise this.shift.infer1 ht']
    exact
      Z.win_congr (this.shift.infer1.raise ht') (ha.radial_strip g) fun _ hr =>
        hc _ (hr.div_pos ha)
  curved := by
    intro t f g k hc _ _ _ x
    simp_all
    simpa [FinPlace.ScaledModel.view_full] using!
      Z.interp_view (c := J.cutFull) (ha.radial_strip f) (ha.radial_strip g)
        (ha.radial_strip k) hc.1 (fun _ hr => hc.2.infer1 (hr.div_pos ha))
        (Filter.Eventually.of_forall fun _ => Cone.Env.typed_atom)
def _root_.FinPlace.ScaledModel.Project.pull_push J g :=
  LE.le.pull_push_of_kernel q P.surj (Z.tap_le_win_zero (P.pos.radial_strip g))
    (P.kills J g)
def _root_.FinPlace.ScaledModel.Project.len_push I (g : b₁.Strip) :
    (Z.win I S 0 (g <| · / a₁) |>.push q).len =
      Z.U.bProbeScale I (Nat.card S.D * g.area) := by
  rw [Cone.Sector.Probe.cap_zero.infer1.symm, ←
    LE.le.cap_pull_of_surjective q _
      (LE.le.tap_le_push P.surj (Z.tap_le_win_zero (P.pos.radial_strip g))) P.surj,
    P.pull_push]
  have hg := g.win.dilate (inv_pos.mpr P.pos)
  simp only [Function.comp_def] at hg
  simp_rw [div_eq_inv_mul, Cone.up_zero.symm, Z.win_cap hg,
    sub_zero, LT.lt.logHaar_integral_mul <| inv_pos.mpr P.pos, mul_comm.infer1 I.mass,
    mul_assoc, Ultrafilter.Series.BProbe.scale_apply, Nat.Primes.Budget.Strip.area]
def _root_.FinPlace.ScaledModel.Project.heights I : b₁.Strip → Z.series.BProbe I Y := fun g =>
  .mk _ (LE.le.tap_le_push P.surj (Z.tap_le_win_zero (P.pos.radial_strip g)))
    ⟨_, P.len_push .. |>.le⟩
lemma _root_.FinPlace.ScaledModel.Project.cap I g :
    (P.heights I g).cap = Nat.card S.D * g.area := by
  apply Ultrafilter.scale_inj
  rw [Ultrafilter.Series.BProbe.scale_cap]
  exact P.len_push.infer2
lemma _root_.FinPlace.ScaledModel.Project.pull I g :
    ((P.heights I g).pull q).raw = Z.win I S 0 (g <| · / a₁) :=
  P.pull_push ..
def _root_.FinPlace.ScaledModel.Project.tracks I :=
  Jets.Build.tracks_of_pull P.surj (P.pos.tracks_win (P.pull I))
variable {W : Z.series.World} {g}
lemma _root_.FinPlace.ScaledModel.Project.has_mul (z : ∀ j, Y j) {x} (hx : W.Has
    (P.heights J g).raw x) : W.Has (P.heights J g).raw fun j ω => z j * x j ω := by
  let ⟨β, hβ⟩ := P.mul
  choose t ht using fun j => P.surj j <| z j
  obtain ⟨x, hx', rfl⟩ := Ultrafilter.Series.World.has_push P.surj hx
  let ⟨_, hy⟩ :=
    Ultrafilter.Series.World.has_pull.mp
      (hx'.mono (Z.win_pull_bilin_le (P.pos.radial_strip g) β t))
  exact (Ultrafilter.Series.World.has_push P.surj).mpr ⟨_, hy, by simp_all⟩
end
variable (hκ : 0 < κ) (b : v.resPrime.Budget) {s I} {Ω : Z.series.World}
section
lemma _root_.Nat.Primes.Budget.buildEnough :
    s ≤ b.shifts → v.resPrime.val ^ s * b.energy ≤ b.n * Real.log v.resPrime.val := fun hs => by
      let ⟨d, ⟨hd, h, _⟩⟩ := b.enough
      exact
        Trans.trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ Nat.prime_one_lt.infer1.le hs) b.pos.le)
          (h.trans (mul_le_mul_of_nonneg_right (by simp_all) Nat.prime_log_pos.infer1.le))
include hκ
variable (Z)
lemma _root_.FinPlace.ScaledModel.buildHigh (hs : s ≤ b.shifts) : Z.Project b (κ
    * v.resPrime.val ^ s) .id (Y := Z.buildQ b) fun _ =>
        Nat.redMk _ |>.toAddMonoidHom := by
  have : 0 < κ * v.resPrime.val ^ s := by
    have := NumberTheory.prime_pos v.resPrime
    positivity
  use this, fun _ => Nat.redSurj.infer1, ⟨Profile.Shape.mul, by solve_by_elim⟩
  refine fun I g W x hx hk => Z.view_full.symm ▸ ?_
  rw [Cone.up_zero.symm] at hx
  let ⟨ht, ha⟩ := Ultrafilter.Series.World.has_tap.mp hx
  have hp (n : ℕ) :
    Z.Val (fun ξ₁ => v.resPrime.val ^ n) (n * (κ * Real.log v.resPrime.val))
  induction n
  simpa using Z.val_glob one_ne_zero
  rename_i ih
  simpa [pow_succ, add_mul] using ih.mul Z.val_p
  refine
    (this.radial_strip g).has_view_of_dvd (hp b.n) ?_ ht ha
      (Filter.Eventually.of_forall fun j ω => ?_)
  intro r hr
  apply le_trans
  simpa [← mul_assoc, this.ne'.mul_div_cancel₀] using
    mul_le_mul_of_nonneg_left (g.low (hr.div_pos this)) this.le
  simpa [mul_assoc, mul_left_comm.infer1 κ] using mul_le_mul_of_nonneg_left (b.buildEnough hs) hκ.le
  simpa using Nat.Red.mk_eq_zero.mp hk.infer2
lemma _root_.FinPlace.ScaledModel.deep :
    s ≤ b.n →
      Z.Project b (κ / (v.resPrime.val ^ (2 * b.n))) (Nat.wShape ..) (Y := Z.buildT s)
        fun _ => Nat.wittW.map (Nat.redMk v.resPrime.val) |>.toAddMonoidHom := fun _ => by
          have : 0 < κ / v.resPrime.val ^ (2 * b.n) := by simp_all
              [NumberTheory.prime_pos v.resPrime]
          refine ⟨this, fun _ => Nat.wittW.map_surj.infer1 Nat.redSurj.infer1,
              ⟨Nat.wittW.mul_op.infer3, by
            simp⟩, fun I g Ω x hx hz => Z.view_full ▸ ?_⟩
          rw [Cone.up_zero.symm] at hx
          obtain ⟨r, hv, hd⟩ :
            ∃ y,
              Z.Val y (κ * (Real.log v.resPrime.val / v.resPrime.val ^ s)) ∧
                ∀ᶠ j in Z.U, y j ^ v.resPrime.val ^ s ∣ v.resPrime.val
          have hp := v.resPrime.prop.pos.pow_pos s
          let ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (v.resPrime.val : ℂ_[v.resPrime.val]) hp
          have hx₀ : x ≠ 0 := by grind [Nat.cast_ne_zero, Nat.Prime.ne_zero, zero_pow]
          have : ‖x‖ ≤ 1
          rw [← pow_le_one_iff_of_nonneg (norm_nonneg x) hp.ne', norm_pow.infer2.symm, hx]
          exact Nat.norm_p_lt_one.infer3 |>.le
          use Z.sec 0 x
          constructor
          have he := congrArg (Real.log ‖·‖) hx
          rw [norm_pow, Real.log_pow, Nat.cast_pow, «Local».norm_p, Real.log_inv] at he
          rw [(div_eq_iff (mod_cast hp : 0 < (v.resPrime.val : ℝ) ^ s)).mpr <| by
              rw [neg_mul, mul_comm, he, neg_neg]]
          exact Z.val_sec.infer1 this hx₀
          exact Beal.eventually_tensor.mpr <| Filter.Eventually.of_forall fun i => by
            let a := Z.cp i 0 x ^ v.resPrime.val ^ s
            have hn : a ≠ 0 := pow_ne_zero.infer1 (Z.cp_ne hx₀ _ _)
            filter_upwards [Z.lab.infer1.eventually_mem_S (Z.cp_mem_O i 0 this),
              (Z.lab i).eventually_mem_S
                ((Z.lab i).mem_O_of_alg
                  (by
                    rw [map_div₀]
                    apply div_le_one_of_le₀.infer1 <| by simp
                    rw [map_pow, Z.av_cp, ← Real.rpow_mul_natCast norm_nonneg.infer1, mul_comm,
                      Real.rpow_natCast_mul norm_nonneg.infer1, norm_pow.infer2.symm, hx]
                    simpa [v.abv_resPrime, «Local».norm_p] using Z.av_emb i v.resPrime.val |>.le)
                  (by
                    rw [div_eq_mul_inv]
                    exact
                      isAlgebraic_natCast.infer1 |>.mul
                        (Z.exists_spec.infer2 |>.choose_spec.alg _ |>.pow _).inv :
                    IsAlgebraic ℚ (v.resPrime.val / a)))] with
              j hj hd
            exact ⟨(Z.lab i).red j <| v.resPrime.val / a, by
              erw [← Nat.Primes.LocalModel.red_pow.infer1 hj,
                  Nat.Primes.LocalModel.red_natCast.infer3.symm, ←
              Nat.Primes.LocalModel.red_mul.infer1 hj.pow_mem.infer1 hd, hn.mul_div_cancel₀.infer1]⟩
          let ⟨ht, ha⟩ := Ultrafilter.Series.World.has_tap.mp hx
          refine (this.radial_strip g).has_view_of_range hv ?_ ht ha (hd.mono fun j hd ω => ?_)
          refine fun t ht => le_trans (b := κ / v.resPrime.val ^ (2 * b.n) * b.energy) ?_ ?_
          simpa [← mul_assoc, this.ne'.mul_div_cancel₀.infer1] using
            mul_le_mul_of_nonneg_left (g.low (ht.div_pos this)) this.le
          have : b.n ≤ (v.resPrime.val : ℝ) ^ b.n :=
              mod_cast Nat.lt_pow_self v.resPrime.prop.one_lt |>.le
          have := Nat.prime_one_lt v.resPrime
          rw [div_mul_eq_mul_div, mul_div_assoc]
          apply mul_le_mul_of_nonneg_left.infer1 hκ.le
          field_simp
          calc
            _ ≤ v.resPrime.val ^ b.n * Real.log v.resPrime.val * v.resPrime.val ^ b.n := by
              have := this.le
              gcongr
              apply (by simpa using Nat.Primes.Budget.buildEnough b Nat.zero_le.infer1 :).trans
              gcongr
            _ = _ := by ring
          have h i : r j ^ v.resPrime.val ^ i.val ∣
              TruncatedWittVector.coeff (p := v.resPrime.val) i (x j ω)
          refine
            Trans.trans (pow_dvd_pow.infer1 (i.isLt.le.pow_le_pow_right v.resPrime.prop.pos))
              (hd.trans ?_)
          rw [Nat.Red.mk_eq_zero.symm]
          exact
            Trans.trans (congrArg (TruncatedWittVector.coeff i) (hz j ω))
              (TruncatedWittVector.coeff_zero ..)
          choose y hy using h
          refine ⟨TruncatedWittVector.mk v.resPrime.val y, TruncatedWittVector.ext (p :=
              v.resPrime.val) fun i => ?_⟩
          erw [Nat.wittW.slot_teich_mul]
          exact (hy i).symm
abbrev _root_.FinPlace.ScaledModel.buildBase I g :=
  Z.deep hκ b le_rfl |>.heights I g
lemma _root_.FinPlace.ScaledModel.has_late (hs : s ≤ b.shifts) g {x} (hx : Ω.Has
    (Z.buildBase hκ b I g).raw x) : Ω.Has
    ((Z.buildHigh hκ b hs).heights I g).raw fun j ω => Z.buildLate b s j (x j ω) := by
  let := Z.deep hκ b le_rfl
  obtain ⟨y, hy, rfl⟩ := Ultrafilter.Series.World.has_push this.surj hx
  have : Function.Window 0 fun ξ₁ => g (ξ₁ / (κ / v.resPrime.val ^ (2 * b.n)))
  simpa [div_eq_inv_mul, Function.comp_def] using g.win.dilate <| inv_pos.mpr this.pos
  rw [Z.view_full.symm] at hy
  have : b.n ≤ 2 * b.n + s + 1 := by omega
  obtain ⟨z, hz, rfl⟩ :
    ∃ z,
      Ω.Has
          (Z.view I.cutFull (Nat.wShape v.resPrime.val (2 * b.n + s + 1)) 0
            fun ξ₁ => g (ξ₁ / (κ / v.resPrime.val ^ (2 * b.n))))
          z ∧
        (fun j ω => this.wTrunc (z j ω)) = y
  generalize 2 * b.n + s + 1 = n at this
  induction n, this using Nat.le_induction
  tauto
  rename_i ih
  obtain ⟨z, hz, rfl⟩ := ih
  rw [← this.toRadial.view_push_trunc_succ this.logIntegrable,
    Ultrafilter.Series.World.has_push fun _ => Nat.wittW.trunc_surjective.infer1] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  tauto
  let := Z.buildHigh hκ b hs
  refine
    (Ultrafilter.Series.World.has_push this.surj).mpr
      ⟨_, ?_, funext fun _ => funext fun _ => LE.le.late_trunc.infer2 |>.symm⟩
  rw [Z.view_full.symm]
  have :=
    Z.view_pull_unary_le (c := I.cutFull) (this.pos.radial_strip g)
        (Nat.ghost_op v.resPrime.val (2 * b.n + s)) one_pos <|
      by
      have := v.resPrime.prop.pos
      positivity
  refine Ultrafilter.Series.World.has_pull.mp (Ultrafilter.Series.World.Has.mono ?_ this) |>.2
  have := NumberTheory.prime_pos v.resPrime
  have e r :
    v.resPrime.val ^ (2 * b.n + s) * r / (κ * v.resPrime.val ^ s) =
      r / (κ / v.resPrime.val ^ (2 * b.n))
  rw [pow_add]
  field_simp
  simp_all
end
variable {y t} (Z)
lemma _root_.FinPlace.ScaledModel.digit (hD : v.resPrime.Period y) {g : b.Strip} (hg : g.Flat y t)
    {a} (ha : 0 < a) (x : Ω.Val fun _ => ZMod v.resPrime.val)
    (hx : Ω.Has (Z.win I .id 0 (g <| · / a)) fun j ω => x j ω |>.val) : Ω.At t.coneUp x := by
  have := y.isBand.dilate <| inv_pos.mpr ha
  refine
    Z.at_of_win this ⟨1, one_pos, pow_one.infer1⟩
      (fun r hr =>
        (y.covers Nat.prime_one_lt.infer1 hD.ge _ ((inv_pos.mpr ha).mul_pos hr)).imp (by grind))
      (fun _ c => c.val)
      (.of_forall fun i =>
        .mk (by simp)
          <| .of_forall fun j =>
            ⟨ZMod.castHom
                (ringChar.dvd
                  (map_natCast.infer2.symm.trans
                    (Ideal.Quotient.eq_zero_iff_dvd.infer2.mpr dvd_rfl)))
                _,
              fun c => by simp [← ZMod.natCast_val]⟩)
      (I := I) ?_
  simpa only [←
    Z.win_congr (ha.radial_strip g) this.window_rise.infer2.toRadial fun r hr => by
      rw [hg.2 _ <| hr.div_pos ha, div_eq_inv_mul]; rfl, Nat.Primes.LocalModel.red_natCast]
def _root_.FinPlace.ScaledModel.mainProbe I : b.Strip → Z.series.BProbe I (Z.buildX b) :=
  fun g =>
  Finset.univ.sup fun i => Z.buildBase hκ b I g |>.pull fun _ => Jets.Over.Ix.overProj i
variable {g x Z hκ b}
lemma _root_.Jets.Build.tracks_main :
    Jets.Build.Tracks <| FinPlace.ScaledModel.mainProbe Z hκ b I :=
  Jets.Build.tracks_finset_sup _ fun _ =>
    FinPlace.ScaledModel.deep Z hκ b le_rfl |>.tracks I |>.pull _
lemma _root_.LE.le.has_focus_main (h : J ≤ I) :
    Ω.Has (((FinPlace.ScaledModel.mainProbe Z hκ b) J g).raw.focus I 0) x ↔
      Ω.Has (Plane.probeTap 0 : I.Probe Z.series _) x ∧
        ∀ i,
          Ω.Has (((FinPlace.ScaledModel.buildBase Z hκ b) J g).raw.focus I 0) fun j ω =>
            Jets.Over.Ix.overProj i (x j ω) := by
  let c : Beal.Cut := .mk I J h
  change Ω.SuppliesAtCut c .. ↔ _
  rw [← Ultrafilter.Series.World.supplies_bot (c := c)]
  by_cases hx : Ω.SuppliesAtCut c ⊥ x
  simp [FinPlace.ScaledModel.mainProbe, hx.supplies_finset_sup,
    Ultrafilter.Series.World.supplies_pull, hx]
  rfl
  exact iff_of_false (fun a => hx <| a.mono bot_le) fun b => hx b.1
lemma _root_.Jets.Build.has_main :
    Ω.Has (FinPlace.ScaledModel.mainProbe Z hκ b I g).raw x ↔
      Ω.Has (Plane.probeTap 0 : I.Probe Z.series _) x ∧
        ∀ i,
          Ω.Has (FinPlace.ScaledModel.buildBase Z hκ b I g).raw fun j ω =>
            Jets.Over.Ix.overProj i (x j ω) :=
  by simpa using le_rfl.has_focus_main
lemma _root_.Ultrafilter.Series.World.Has.has_main_mul
    (hx : Ω.Has (FinPlace.ScaledModel.mainProbe Z hκ b I g).raw x) (y : ∀ j, _) :
    Ω.Has (FinPlace.ScaledModel.mainProbe Z hκ b I g).raw fun j ω => y j * x j ω := by
  let ⟨ht, hb⟩ := Jets.Build.has_main.mp hx
  refine
    Jets.Build.has_main.mpr
      <| .intro ht.tap_map.infer1 fun i =>
        (Ultrafilter.Series.World.has_sum (d := Finset.univ) fun k _ =>
              FinPlace.ScaledModel.deep Z hκ b le_rfl |>.has_mul
                (i.overProj <| y · * Jets.Over.r (Jets.Over.basis K k)) (hb k)).congr
          (Filter.Eventually.of_forall fun j => funext fun ω => ?_)
  rw [Jets.Over.proj_mul_left, Finset.sum_apply, Finset.sum_apply]
  grind
