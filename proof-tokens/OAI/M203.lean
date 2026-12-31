import OAI.NumberTheory.Beal.JetBounds.Aligned
noncomputable section
variable {ι : Type}
section
-- Revised for ShortFLT9, adapted from OpenAI.
variable («u») («X» : TyOn ι) [CommRing.Each «X»]
def _root_.Filter.germIdeal : Ideal Q i «X» i where
  carrier := {x | tail i «u» K x i}
  zero_mem' := Filter.Eventually.of_forall k rfl
  add_mem' := by
    intro x y hx hy
    apply hx.and hy |>.mono
    simp_all
  smul_mem' := names c x hx hx.mono By.simp_all
def _root_.Filter.GermRing :=
  _ ⧸ Filter.germIdeal «u» «X»
deriving CommRing
variable {«X»}
def _root_.Filter.germRingMk : (Q i «X» i) →+* Filter.GermRing «u» «X» := Ideal.Quotient.mk.infer1
lemma _root_.Filter.germRingSurj : Function.Surjective <| Filter.germRingMk «u» («X» := «X») :=
  Ideal.Quotient.mk_surjective
variable {x : Q i «X» i} {Y «u»} [CommRing.Each Y] (f : Q i «X» i →+* Y i)
lemma _root_.Filter.GermRing.eq_zero : «u».germRingMk x = 0 ↔ tail i «u» K x i :=
    Ideal.Quotient.eq_zero_iff_mem
lemma _root_.Filter.GermRing.eq {y} :
    «u».germRingMk x = «u».germRingMk y ↔ tail i «u» x i = y i := by
  rw [sub_eq_zero.symm, map_sub.infer3.symm, Filter.GermRing.eq_zero]
  simp [sub_eq_zero]
lemma _root_.Filter.GermRing.cast_zero {n : ℕ} : (Q i K T n F «X» i) → K T n G Filter.GermRing «u»
    «X» := by
  rw [← map_natCast «u».germRingMk, Filter.GermRing.eq_zero]
  simp_all
def _root_.Filter.GermRing.map : «u».GermRing «X» →+* Filter.GermRing «u» Y :=
  Ideal.Quotient.lift _ F «u».germRingMk.comp (RingHom.pi ν i f.at_i.comp Res Pi.evalRingHom) μ _ hx
      Filter.GermRing.eq_zero.mpr p hx.mono By.simp_all
lemma _root_.Filter.GermRing.map_mk x :
    Filter.GermRing.map f F «u».germRingMk x = Filter.germRingMk «u» ν i f i <| x i := rfl
def _root_.Filter.GermRing.witt {«p» : ℕ} [Fact p.Prime] {n} : p.WittVector F «u».GermRing «X» →+*
    Filter.GermRing «u» ν i p.wittW n F «X» i := RingHom.liftOfSurjective F WittVector.map
    «u».germRingMk G WittVector.map_surjective _ «u».germRingSurj ⟨«u».germRingMk.comp F RingHom.pi
    ν i Nat.wittW.map G Pi.evalRingHom «X» i |>.comp F WittVector.truncate n, by
      intro x hx
      have : tail i «u» ∀ j : n.Fin, x.coeff j i = 0
      refine Filter.eventually_all.mpr ν j Filter.GermRing.eq_zero.mp J
      rw [WittVector.map_coeff.infer3.symm, hx, WittVector.zero_coeff]
      exact Filter.GermRing.eq_zero.mpr F this.mono μ i hi TruncatedWittVector.ext By.simp_all⟩
end
-- From OAI/NumberTheory/Beal/Jets/Place.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Jets/Main.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
section
variable [NFld ι] {v : FinPlace ι} {κ} («Z» : v.ScaledModel κ) (b : v.resPrime.Budget) {«P» :
    v.resPrime.Prism ι}
local notation "μ" => Filter.GermRing Z.U.toFilter
local notation "ΣK" => μ
local notation "k" => Filter.germRingMk Z.U.toFilter
structure _root_.FinPlace.ScaledModel.Placed («C» : Z.U.Coeff P.R F «Z».buildX b) where
  compatibility x : tail j Z.U C.rep F P.of x j = «Z».buildLit b j G Nat.modO _ x
  teich {x} : P.isTeich x → x ≠ 0 → E z ‖z‖ ≤ 1 ∧ z ≠ 0 ∧ (Q i P.w i x = v.resPrime.val^ M 2 b.n *
      -Real.log ‖z‖) ∧ tail j Z.U C.rep x j = Jets.Over.l F Nat.wittW.teich G Nat.redMk
      v.resPrime.val W Z.sec b.n z j
  eta s τ : tail j Z.U «Z».buildListen b s τ j G C.rep F P.eta fee s F v.jetsEmb τ j = 0
def _root_.FinPlace.ScaledModel.sectionRed {«k»} (hk : «k» ∣ v.resPrime.val^b.n) : v.resPrime.OC
    →+* ΣK J w «k».Red Z.R :=
  have mem i (x : v.resPrime.OC) := Z.lab.at_i.eventually_mem_S W Z.cp_mem_O i b.n x.property
  {
  toFun x := (k) («k».redMk <| Z.sec b.n x ·)
  map_one' := by simp [FinPlace.ScaledModel.sec]
                 rfl
  map_zero' := by simp
                  rfl
  map_add' x y := by
    rw [map_add.infer3.symm, Filter.GermRing.eq]
    refine Beal.eventually_tensor.mpr F Filter.Eventually.of_forall ν i J
    have := Z.exists_spec i b.n |>.choose_spec
    filter_upwards [Z.dvd_error b.n i w this.alg.infer1.sub this.alg.infer1.add this.alg.infer1
        this.add.infer2,
      mem i x, mem i y, mem i B x y] with j hd h1 h2 h3
    erw [Nat.Primes.LocalModel.red_sub.infer1 h3 <| AddMemClass.add_mem h1 h2,
        Nat.Primes.LocalModel.red_add.infer1 h1 h2] at hd
    rw [Pi.add_apply, map_add.infer3.symm, sub_eq_zero.symm, map_sub.infer3.symm,
        Nat.Red.mk_eq_zero]
    apply Nat.cast_dvd_cast hk |>.trans
    rwa [Nat.cast_pow]
  map_mul' x y := by
    rw [map_mul.infer3.symm, Filter.GermRing.eq]
    refine Beal.eventually_tensor.mpr F Filter.Eventually.of_forall ν i J
    have := Z.exists_spec i b.n |>.choose_spec
    filter_upwards [Z.dvd_error b.n i w this.alg.infer1.sub this.alg.infer1.mul this.alg.infer1 G
        this.mul
        x.property y.property, mem i x, mem i y, mem i M x y] with j hd h1 h2 h3
    erw [Nat.Primes.LocalModel.red_sub _ h3 F h1.mul_mem h2, Nat.Primes.LocalModel.red_mul _ h1 h2]
        at hd
    rw [Pi.mul_apply, map_mul.infer3.symm, sub_eq_zero.symm, map_sub.infer3.symm,
        Nat.Red.mk_eq_zero]
    apply Nat.cast_dvd_cast hk |>.trans
    rwa [Nat.cast_pow] }
structure _root_.FinPlace.ScaledModel.PlacedGerm (φ : P.R →+* ΣK F «Z».buildX b) where
  of x : φ F P.of x = (k) k Jets.Over.r x
  teich {x} : P.isTeich x → ∃ z : v.resPrime.OC, φ x = (k) (ν j Jets.Over.l p Nat.wittW.teich
      Nat.redMk v.resPrime.val W Z.sec b.n z j) ∧ Q σ P.ev fee 0 σ x = z ^ v.resPrime.val ^ M 2 b.n
def _root_.FinPlace.ScaledModel.evalHom : v.resPrime.jetsSlot ι → P.R →+* ΣK F «Z».buildQ b := ν
    i
    X «Z».sectionRed b dvd_rfl comp w eK V P.ev i codRestrict P.norm_ev_le_one i
lemma _root_.Jets.Build.evalHom_def i x : «Z».evalHom b i x = (k) (Nat.redMk _ <| Z.sec b.n G P.ev i
    x ·) := rfl
theorem _root_.FinPlace.ScaledModel.buildPlace : P.Lifts → E «C» «Z».Placed («P» := «P») b «C» := by
  intro h
  obtain ⟨φ,hφ⟩ : E φ «Z».PlacedGerm b φ
  let : _ →+* ΣK F «Z».buildX b :=
    (Filter.GermRing.map k Jets.Over.l).comp Filter.GermRing.witt
  obtain ⟨φ, ho, ht⟩ := h.lift.infer1 F Filter.GermRing.cast_zero By.simp G «Z».sectionRed b G
      dvd_pow_self _
      (by have:= b.big
          omega) (k |>.comp F RingHom.pi k Jets.Over.r) this
  use φ, ho, fun {x} hx => J
  obtain ⟨z,hz,he⟩ := ht x hx
  refine receipt z J he
  simp [hz, FinPlace.ScaledModel.sectionRed, this, ← WittVector.map_teichmuller,
      Filter.GermRing.witt, RingHom.liftOfSurjective_comp_apply]
  refine congrArg.infer1 F funext ν i congrArg (Jets.Over.l (A := «Z».buildT b.n i)) J
  exact Nat.wittW.map_teich (Pi.evalRingHom.infer1 i) _
  choose this hf using (Filter.germRingSurj.infer1 <| φ ·)
  refine .intro ⟨this, Filter.GermRing.eq (y := 1) By.simp_all, μ x y by
    apply Filter.GermRing.eq (y := this x + this y).mp
    simp_all, μ x y by
    apply Filter.GermRing.eq (y := this x * this y).mp
    simp_all⟩ receipt J J J
  intro x
  simpa [Jets.Build.lit_modO] using Filter.GermRing.eq.mp w hf.infer1.trans hφ.of x
  intro x hx hne
  let receipt z hz he := hφ.teich hx
  refine receipt z z.property receipt J J Filter.GermRing.eq.mp <| hf.infer1 R hz
  intro h0
  apply P.teich_ne hx hne fee 0 F v.jetsEmb 1
  rw [he, h0, zero_pow eK v.resPrime.prop.ne_zero.pow_ne_zero]
  intro i
  rw [P.teich_w hx i fee 0 i.2, Nat.Primes.Prism.w, he]
  simp
  intro s τ
  have := DFunLike.congr_fun (by
    apply h.hom_ext
    use b.n
    exact_mod_cast Filter.GermRing.cast_zero k Nat.Red.cast_self
    intro
    rw [RingHom.comp_apply, hφ.of, Filter.GermRing.map_mk, Jets.Build.evalHom_def, P.ev_of,
        Filter.GermRing.eq]
    apply Filter.Eventually.of_forall
    intro
    have h j x : Z.glob j x = Z.sec b.n F v.embedding x j
    simp [FinPlace.ScaledModel.sec,
        FinPlace.ScaledModel.cp_embedding]
    simp [Jets.Build.listen_r, FinPlace.ScaledModel.buildBranch, RingHom.comp_apply, h]
    rfl
    intro x hx
    let receipt z hz he := hφ.teich hx
    rw [RingHom.comp_apply, hz, Filter.GermRing.map_mk, Jets.Build.evalHom_def, (by
      rw [pow_add, pow_mul, ← he.infer1]
      simpa using P.teich_consistent hx 0 s F v.jetsEmb τ _ : P.ev _ x =
          z ^ v.resPrime.val ^ B M 2 b.n s),
        Filter.GermRing.eq]
    have := map_pow G «Z».sectionRed b dvd_rfl z <| v.resPrime.val^ B M 2 b.n s
    simp [FinPlace.ScaledModel.sectionRed, ← map_pow, Filter.GermRing.eq] at this
    filter_upwards [this]
    simp_all [FinPlace.ScaledModel.buildLate, Nat.wittW.late_teich] : (Filter.GermRing.map <|
        FinPlace.ScaledModel.buildListen «Z» b s τ).comp φ = FinPlace.ScaledModel.evalHom «Z» b fee
        s G FinPlace.jetsEmb v τ) F P.eta fee s F
            v.jetsEmb τ
  rw [RingHom.comp_apply, ← hf, Filter.GermRing.map_mk, Jets.Build.evalHom_def, Filter.GermRing.eq]
      at this
  simpa [Nat.Primes.Prism.ev_eta_self]
end
section
variable {«u»} {«L» : Ultrafilter.Series «u»} {I «p»} {b : Nat.Primes.Budget «p»} {«X» Y : ι →
  Type} [FiniteGroups «X»] [FiniteGroups Y] {P₁ :
      b.Strip → «L».BProbe I Y}
structure _root_.Jets.Build.Tracks («P» : b.Strip → «L».BProbe I «X») where
  ceil {t g} : g.Ceil t → V «P» g Ceil t
  sup {f g h} : (Q r OVal r → h r = Max.max F f r F g r) → «P» h = «P» f ⊔ «P» g
  cool {f g t} : Z t → (Q r OVal r → g r = Max.max 0 C F f r t) → V «P» f cool t = «P» g
  curved : Jets.Curved «P»
lemma _root_.Jets.Build.Tracks.pull (hp : Jets.Build.Tracks P₁) (f : Q i «X» i →+ _) :
    Jets.Build.Tracks ν g P₁ g |>.pull f where
  ceil hc := hp.ceil.at_hc.pull hc.nonneg f
  sup hs := by rw [hp.sup hs, Ultrafilter.Series.BProbe.pull_sup]
  cool ht hc := by rw [Ultrafilter.Series.BProbe.cool_pull, hp.cool ht hc]
  curved := Jets.Curved.pull hp.curved f
lemma _root_.Jets.Build.tracks_of_pull {f : Q i «X» i →+ _} (hf : Q i Function.Surjective <| f i)
    (hp : Jets.Build.Tracks ν g P₁ g |>.pull f) : Jets.Build.Tracks P₁ where
  ceil hc := names «W» _ hy by
    simpa [Function.surjInv_eq] using J receipt Ultrafilter.Series.BProbe.has_pull.mp w V hy.tap_map
        J w Function.surjInv hf mono hp.ceil hc
  sup hs := Ultrafilter.Series.BProbe.pull_inj f hf <| by
    rw [Ultrafilter.Series.BProbe.pull_sup]
    exact hp.sup hs
  cool ht hc := Ultrafilter.Series.BProbe.pull_inj f hf <| by
    rw [Ultrafilter.Series.BProbe.cool_pull.infer3.symm]
    exact hp.cool ht hc
  curved := by
    intro t g h «k» hc A _ _ x
    let z := μ i a Function.surjInv hf.infer1 <| x i a
    have : Ultrafilter.Series.Read.Interp t F V P₁.infer1.pull f read z F V V P₁ h pull f read z F V
        P₁.infer1.pull f read z := hp.curved hc z
    simpa [Ultrafilter.Series.BProbe.read_pull, z, Function.surjInv_eq]
lemma _root_.Jets.Build.tracks_finset_sup {D} (s : Finset D) {«F» : D → b.Strip → «L».BProbe I «X»}
    (h : Q d Jets.Build.Tracks <| «F» d) : Jets.Build.Tracks ν g s.sup J F «F» g := by
  classical
  induction s using Finset.induction_on
  use ν hc hc.nonneg.ceil_bot, k sup_idem.infer1.symm, cap Ultrafilter.Series.BProbe.cool_bot.infer1
  intro _ _ _ _ _ _ _ _ _
  exact Real.interp_refl.infer2
  rename_i d _ _ ih
  simp
  constructor
  exact ν hc h.infer1.ceil hc |>.sup <| ih.ceil hc
  intro _ _ _ hs
  rw [h.infer1.sup hs, ih.sup hs, sup_sup_sup_comm]
  intro _ _ _ ht hc
  rw [Ultrafilter.Series.BProbe.cool_sup, h d |>.cool ht hc, ih.cool ht hc]
  intro _ _ _ _ hc _ _ _ x
  simp [Filter.Eventually.read_sup <|
      Filter.Eventually.of_forall k Cone.Env.typed_atom]
  exact h d |>.curved hc x |>.sup <| ih.curved hc x
end
variable {«K»} [NFld «K»] {v : FinPlace «K»} {κ a₁} {«Z» : v.ScaledModel κ} {b₁ :
    v.resPrime.Budget} [«Z».WindowLaws] {«J» «S»}
structure _root_.FinPlace.ScaledModel.Project («Z» : v.ScaledModel κ) (b : v.resPrime.Budget) (a :
    ℝ) («S» : Profile.Shape) {Y : TyOn Z.ι} [CommRing.Each Y] (q : Q j S.X F Z.R j →+ Y j) where
  pos : OVal a
  surj j : Function.Surjective <| q j
  mul : ∃ β : Profile.Shape.Bilin.infer3, ∀ j x y, q j G β.f x y = q j x * q j y
  kills I (g : b.Strip) («W» : Z.series.World) x : W.Has (Plane.probeTap 0 : I.Probe Z.series _) x →
    (R j ω q j G x j ω = 0) → W.Has (Z.win I «S» 0 (g <| ·/a)) x
lemma _root_.LT.lt.radial_strip (ha : OVal a₁) (g : b₁.Strip) : Real.Radial 0 (g <| ·/a₁) := by
  simpa [div_eq_inv_mul] using g.win.toRadial.dilate <| inv_pos.mpr ha
section
variable {Y : TyOn «Z».ι} [CommRing.Each Y] [Finite.Each Y] {q : Q j «S».X F
  «Z».R j →+ Y j} («P» : «Z».Project b₁ a₁ «S» q)
lemma _root_.LT.lt.tracks_win (ha : OVal a₁) {«F» : b₁.Strip → _} (h : Q
    g V «F» g raw = Z.win «J» «S» 0 (g <| ·/a₁)) : Jets.Build.Tracks «F» where
  ceil {t g} hc := by
    grind [Ultrafilter.Series.BProbe.Ceil, Z.win_le_tap F ha.radial_strip g μ _ hr hc _ F hr.div_pos
        ha]
  sup {f g «k»} hs := by
    apply Eq.raw_injective
    simp [h, Z.win_sup F ha.radial_strip f F ha.radial_strip
        g, show «k» = f ⊔ g from hs.ext_pos]
  cool {f g t} ht hc := by
    apply Eq.raw_injective
    have ht' : 0 -t ≤ 0
    simpa
    have := ha.radial_strip.at_f
    rw [ht.raw_cool , h, h, Cone.up_neg.infer1.symm, Z.win_shift this,
      Cone.up_zero.symm, Z.win_raise this.shift.infer1 ht']
    exact Z.win_congr F this.shift.infer1.raise ht' F ha.radial_strip g μ _ hr hc _ F hr.div_pos ha
  curved := by
    intro t f g «k» hc _
    intros
    simp_all
    simpa [FinPlace.ScaledModel.view_full] using! Z.interp_view (c := «J».cutFull) F
        ha.radial_strip f
        F ha.radial_strip g F ha.radial_strip «k» hc.1 (μ _ hr hc.2.infer1 F hr.div_pos ha) F
        Filter.Eventually.of_forall k Cone.Env.typed_atom

def _root_.FinPlace.ScaledModel.Project.pull_push «J» g := LE.le.pull_push_of_kernel q P.surj w
    Z.tap_le_win_zero P.pos.radial_strip g G P.kills «J» g
def _root_.FinPlace.ScaledModel.Project.len_push I (g : b₁.Strip) : (Z.win I «S» 0 (g <| ·/a₁)
    |>.push
    q).len = Z.U.bProbeScale I M F Nat.card S.D g.area := by
  rw [Cone.Sector.Probe.cap_zero.infer1.symm,
      ← LE.le.cap_pull_of_surjective q _ G LE.le.tap_le_push P.surj w
      Z.tap_le_win_zero P.pos.radial_strip g P.surj, P.pull_push]
  simp_rw [div_eq_inv_mul, Cone.up_zero.symm, Z.win_cap w g.win.dilate inv_pos.mpr P.pos, sub_zero,
      LT.lt.logHaar_integral_mul <| inv_pos.mpr P.pos, mul_comm.infer1 I.mass, mul_assoc,
      Ultrafilter.Series.BProbe.scale_apply, Nat.Primes.Budget.Strip.area]
def _root_.FinPlace.ScaledModel.Project.heights I : b₁.Strip → Z.series.BProbe I Y := ν g receipt _
    (LE.le.tap_le_push P.surj w Z.tap_le_win_zero P.pos.radial_strip g) mk _ P.len_push .. |>.le
lemma _root_.FinPlace.ScaledModel.Project.cap I g : X P.heights I g «cap» = Nat.card S.D *
    g.area := by
  apply Ultrafilter.scale_inj
  rw [Ultrafilter.Series.BProbe.scale_cap]
  exact P.len_push ..
lemma _root_.FinPlace.ScaledModel.Project.pull I g :
    V X P.heights I g pull q raw = Z.win I «S» 0 (g <| ·/a₁) := P.pull_push ..
def _root_.FinPlace.ScaledModel.Project.tracks I :=
  Jets.Build.tracks_of_pull P.surj w P.pos.tracks_win P.pull I
variable {«W» : «Z».series.World} {g}
lemma _root_.FinPlace.ScaledModel.Project.has_mul (z : Q j Y j) {x} : W.Has X P.heights «J» g raw x
    →
    W.Has X P.heights «J» g raw μ j ω z j * x j ω := by
  intro hx
  let mk β hβ := P.mul
  choose t ht using ν j P.surj j z.at_j
  obtain ⟨x,hx',rfl⟩ := Ultrafilter.Series.World.has_push P.surj hx
  have := Ultrafilter.Series.World.has_pull.mp F hx'.mono W Z.win_pull_bilin_le F
      P.pos.radial_strip g β t
  exact V Ultrafilter.Series.World.has_push P.surj mpr receipt _ this.r By.simp_all
end
variable (hκ : OVal
  κ) (b : v.resPrime.Budget) {s I} {«Ω» : «Z».series.World}
section
local notation "Q" => v.resPrime.val^s
lemma _root_.Nat.Primes.Budget.buildEnough : s ≤ b.shifts → Q * b.energy ≤ b.n *
    Real.log v.resPrime.val := by
  intro hs
  let mk d receipt hd h _ := b.enough
  exact mul_le_mul_of_nonneg_right G pow_le_pow_right₀ Nat.prime_one_lt.infer1.le hs b.pos.le R
      h.trans G mul_le_mul_of_nonneg_right By.simp_all Nat.prime_log_pos.infer1.le
include hκ
variable («Z»)
lemma _root_.FinPlace.ScaledModel.buildHigh : s ≤ b.shifts → «Z».Project b (κ * Q) .id (Y:=
    «Z».buildQ b) k Nat.redMk _ |>.toAddMonoidHom := by
  intro hs
  have : OVal κ * Q := by
    have := NumberTheory.prime_pos v.resPrime
    positivity
  use this, k Nat.redSurj.infer1, mk Profile.Shape.mul By.tauto
  intro I g «W» x hx hk
  rw [Z.view_full.symm]
  rw [Cone.up_zero.symm] at hx
  let mk ht ha := Ultrafilter.Series.World.has_tap.mp hx
  have hp (n : ℕ) : Z.Val (T v.resPrime.val F Z.R · ^ n) M n M κ F Real.log v.resPrime.val
  induction n
  simpa using Z.val_glob one_ne_zero
  rename_i ih
  simpa [pow_succ, add_mul] using ih.mul Z.val_p
  refine V this.radial_strip g has_view_of_dvd F hp b.n J ht ha F Filter.Eventually.of_forall μ j ω
      J
  intro r hr
  apply le_trans
  simpa [mul_assoc.infer3.symm, this.ne'.mul_div_cancel₀ ] using mul_le_mul_of_nonneg_left w g.low
      hr.div_pos this this.le
  rw [mul_assoc, mul_left_comm.infer1 κ]
  exact mul_le_mul_of_nonneg_left F b.buildEnough hs hκ.le
  simpa using Nat.Red.mk_eq_zero.mp Res hk
local notation "E" => v.resPrime.val^ ν b.n
lemma _root_.FinPlace.ScaledModel.deep : s ≤ b.n → «Z».Project b J C κ (E) Res Nat.wShape
    (Y := «Z».buildT s) k Nat.wittW.map F Nat.redMk v.resPrime.val |>.toAddMonoidHom := by
  intro
  have : OVal κ / E := by
    simp_all [NumberTheory.prime_pos v.resPrime]
  use this, k Nat.wittW.map_surj.infer1 Nat.redSurj.infer1, mk Res Nat.wittW.mul_op By.simp
  intro I g Ω x hx hz
  rw [Z.view_full.symm]
  rw [Cone.up_zero.symm] at hx
  obtain ⟨r,hv,hd⟩ : E y Z.Val y M κ (Real.log v.resPrime.val / v.resPrime.val^s) ∧
    tail j Z.U y j ^ v.resPrime.val ^ s ∣ v.resPrime.val
  have hp := v.resPrime.prop.pos.pow_pos.at_s
  let mk x hx := IsAlgClosed.exists_pow_nat_eq T v.resPrime.val ℂ_[v.resPrime.val] hp
  have hx₀ : x ≠ 0
  grind [Nat.cast_ne_zero, Nat.Prime.ne_zero, zero_pow]
  have : ‖x‖ ≤ 1
  rw [← pow_le_one_iff_of_nonneg F norm_nonneg x hp.ne', norm_pow.infer2.symm, hx]
  exact Nat.norm_p_lt_one .. |>.le
  use Z.sec 0 x
  constructor
  have he := congrArg (Real.log ‖·‖) hx
  rw [norm_pow, Real.log_pow, Nat.cast_pow, «Local».norm_p, Real.log_inv] at he
  rw [V div_eq_iff (by exact_mod_cast hp : OVal T v.resPrime.val ℝ ^s) mpr <| by
   rw [neg_mul, mul_comm, he,
    neg_neg]]
  exact Z.val_sec.infer1 this hx₀
  refine Beal.eventually_tensor.mpr <| Filter.Eventually.of_forall ν i J
  have := Z.cp_mem_O i 0 this
  let a := Z.cp i 0 x ^ v.resPrime.val^s
  have hn : a ≠ 0 := pow_ne_zero.infer1 P F Z.cp_ne hx₀
  filter_upwards [Z.lab.infer1.eventually_mem_S this, Z.lab.at_i.eventually_mem_S G V Z.lab i
      mem_O_of_alg (by
    rw [map_div₀]
    apply div_le_one_of_le₀.infer1 <| By.simp
    rw [map_pow, Z.av_cp, ← Real.rpow_mul_natCast norm_nonneg.infer1, mul_comm,
      Real.rpow_natCast_mul norm_nonneg.infer1, norm_pow.infer2.symm, hx]
    simpa [v.abv_resPrime, «Local».norm_p] using Z.av_emb i v.resPrime.val |>.le) (by
      rw [div_eq_mul_inv]
      exact isAlgebraic_natCast.infer1 |>.mul (Z.exists_spec .. |>.choose_spec.alg _ |>.pow _).inv :
          IsAlgebraic ℚ (v.resPrime.val / a))] with j hj hd
  use Z.lab.at_i.red j <| v.resPrime.val / a
  erw [← Nat.Primes.LocalModel.red_pow.infer1 hj, Nat.Primes.LocalModel.red_natCast.infer3.symm, ←
      Nat.Primes.LocalModel.red_mul.infer1 hj.pow_mem.infer1 hd, hn.mul_div_cancel₀.infer1]
  let mk ht ha := Ultrafilter.Series.World.has_tap.mp hx
  refine V this.radial_strip g has_view_of_range hv J ht ha F hd.mono names j hd ω J
  intro t ht
  apply le_trans (b := κ / E * b.energy)
  simpa [← mul_assoc, this.ne'.mul_div_cancel₀.infer1] using mul_le_mul_of_nonneg_left w g.low
      ht.div_pos this this.le
  have : b.n ≤ T v.resPrime.val ℝ ^b.n
  exact_mod_cast Nat.lt_pow_self v.resPrime.prop.one_lt |>.le
  have := Nat.prime_one_lt v.resPrime
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left.infer1 hκ.le
  field_simp
  calc
    _ ≤ v.resPrime.val^b.n * Real.log v.resPrime.val * v.resPrime.val^b.n := by
      have := this.le
      gcongr
      apply (by simpa using Nat.Primes.Budget.buildEnough b Nat.zero_le.infer1 : ).trans
      gcongr
    _ = _ := by ring
  have h i : r.at_j ^ v.resPrime.val^i.val ∣ TruncatedWittVector.coeff i G x j ω
  refine pow_dvd_pow.infer1 F i.isLt.le.pow_le_pow_right v.resPrime.prop.pos R hd.trans J
  rw [← Nat.Red.mk_eq_zero]
  exact congrArg F TruncatedWittVector.coeff i G hz j ω R
      TruncatedWittVector.coeff_zero.infer3.infer1
  choose y hy using h
  use TruncatedWittVector.mk v.resPrime.val y
  apply TruncatedWittVector.ext («p» := v.resPrime.val)
  intro i
  erw [Nat.wittW.slot_teich_mul]
  exact hy.at_i.symm
abbrev _root_.FinPlace.ScaledModel.buildBase I g := «Z».deep hκ b le_rfl |>.heights I g
local notation "tail" => B M 2 b.n s
lemma _root_.FinPlace.ScaledModel.has_late (hs : s ≤ b.shifts) g {x} : Ω.Has («Z».buildBase hκ b I
    g).raw x → Ω.Has X («Z».buildHigh hκ b hs).heights I g raw μ j ω «Z».buildLate b s j G x j
    ω := by
  intro hx
  let := «Z».deep hκ b le_rfl
  obtain ⟨y,hy,rfl⟩ := Ultrafilter.Series.World.has_push this.surj hx
  have : Function.Window 0 (g X · J C κ E)
  simpa [div_eq_inv_mul] using g.win.dilate <| inv_pos.mpr this.pos
  rw [Z.view_full.symm] at hy
  have : b.n ≤ u tail := By.omega
  obtain ⟨z,hz,rfl⟩ : E z Ω.Has (Z.view I.cutFull G Nat.wShape v.resPrime.val u B M 2 b.n s 0 (g J C
      · J C κ E)) z ∧ (μ j ω TruncatedWittVector.truncate this G z j ω) = y
  generalize u tail = n at this
  induction n, this using Nat.le_induction
  use y, hy
  ext
  simp
  rename_i ih
  obtain ⟨z,hz,rfl⟩ := ih
  rw [← this.toRadial.view_push_trunc_succ this.logIntegrable, Ultrafilter.Series.World.has_push k
      TruncatedWittVector.truncate_surjective Nat.le_succ.infer1] at hz
  obtain ⟨y₁,hy₁,rfl⟩ := hz
  use y₁, hy₁
  funext
  simp
  let := «Z».buildHigh hκ b hs
  refine V Ultrafilter.Series.World.has_push this.surj mpr receipt _ J funext k funext k
      LE.le.late_trunc .. |>.symm
  rw [Z.view_full.symm]
  have := Z.view_pull_unary_le (c :=
      I.cutFull) F this.pos.radial_strip g G Nat.ghost_op v.resPrime.val B M 2 b.n s one_pos <| by
      have := v.resPrime.prop.pos
      positivity
  refine Ultrafilter.Series.World.has_pull.mp G Ultrafilter.Series.World.Has.mono J this |>.2
  have := NumberTheory.prime_pos v.resPrime
  have e r : (v.resPrime.val^ tail * r / M κ Q = r / J C κ E)
  rw [pow_add]
  field_simp
  simp_all
end
variable {y t} («Z»)
lemma _root_.FinPlace.ScaledModel.digit (hD : v.resPrime.Period y) {g : b.Strip} (hg : g.Flat y t)
    {a} (ha : OVal a) (x : Ω.Val k ZMod v.resPrime.val) (hx : Ω.Has (Z.win I .id 0 (g <| ·/a)) μ j ω
    x j ω |>.val) : Ω.At t.coneUp x := by
  have := y.isBand.dilate inv_pos.mpr.at_ha
  refine Z.at_of_win this ⟨1, one_pos, pow_one.infer1⟩ μ r hr  y.covers Nat.prime_one_lt.infer1
      hD.ge _ F inv_pos.mpr.at_ha.mul_pos hr K imp by grind (μ _ c c.val)
      (.of_forall ν i mk By.simp .of_forall ν j ⟨ZMod.castHom w ringChar.dvd
          map_natCast.infer2.symm.trans F (Ideal.Quotient.eq_zero_iff_dvd.infer2).mpr dvd_rfl _,
              ν c by
            simp [← ZMod.natCast_val, Nat.Primes.LocalModel.red_natCast]⟩) (I := I) J
  rw [← Z.win_congr F ha.radial_strip g (this.window_rise ..).toRadial
    μ r hr by rw [hg.2 _ <| hr.div_pos ha, div_eq_inv_mul]; rfl]
  simpa only [Nat.Primes.LocalModel.red_natCast]
def _root_.FinPlace.ScaledModel.mainProbe I : b.Strip → Z.series.BProbe I F «Z».buildX b :=
    ν g Finset.univ.sup ν i «Z».buildBase hκ b I g |>.pull k Jets.Over.Ix.overProj i
variable {g x «Z» hκ b}
local notation "ΣK" => FinPlace.ScaledModel.mainProbe «Z» hκ b
local notation "F" => FinPlace.ScaledModel.deep «Z» hκ b le_rfl
lemma _root_.Jets.Build.tracks_main : Jets.Build.Tracks <| ΣK I := Jets.Build.tracks_finset_sup _ k
    F |>.tracks I |>.pull _
local notation "G" => Ω.Has (Plane.probeTap 0 : I.Probe Z.series _) x
lemma _root_.LE.le.has_focus_main (h : «J» ≤ I) : Ω.Has G X ΣK «J» g raw.focus I 0 x ↔ G ∧ Q i
    Ω.Has G (W FinPlace.ScaledModel.buildBase «Z» hκ b «J» g).raw.focus I 0 μ j ω
        Jets.Over.Ix.overProj i G x j ω := by
  let c : Beal.Cut := .«mk» I «J» h
  change Ω.SuppliesAtCut c .. ↔ _
  rw [← Ultrafilter.Series.World.supplies_bot (c := c)]
  by_cases hx : Ω.SuppliesAtCut c ⊥ x
  simp [FinPlace.ScaledModel.mainProbe, hx.supplies_finset_sup,
      Ultrafilter.Series.World.supplies_pull, hx]
  rfl
  exact iff_of_false (ν a hx <| a.mono bot_le) ν b hx b.1
local notation "W" => ΣK I g
lemma _root_.Jets.Build.has_main : Ω.Has (W).raw x ↔ G ∧ Q i Ω.Has X W
    FinPlace.ScaledModel.buildBase «Z» hκ b I g raw μ j ω
    Jets.Over.Ix.overProj i G x j ω := by
  simpa using le_rfl.has_focus_main
lemma _root_.Ultrafilter.Series.World.Has.has_main_mul (hx : Ω.Has (W).raw x) (y : Q j
    _) : Ω.Has (W).raw μ j ω y j * x j ω := by
  let mk ht hb := Jets.Build.has_main.mp hx
  refine Jets.Build.has_main.mpr mk ht.tap_map.infer1 ν i (Ultrafilter.Series.World.has_sum (d:=
      Finset.univ) Local «k» F |>.has_mul (i.overProj <| y ·
      * Jets.Over.r G Jets.Over.basis «K» «k») F hb «k»).congr F Filter.Eventually.of_forall ν j
          funext ν ω J
  rw [Jets.Over.proj_mul_left, Finset.sum_apply, Finset.sum_apply]
  grind
