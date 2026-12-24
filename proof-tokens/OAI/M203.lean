import OAI.NumberTheory.Beal.JetBounds.Aligned
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Witt vectors of germs to germs of truncated Witt vectors

Simple infrastructure for local jet coefficient maps. We use dependent
ring families (the stage ring varies).
-/

variable {ι : Type} («u») («X» : ι → Type) [CommRing.Each «X»]
def _root_.Filter.germIdeal : Ideal Q i «X» i where
  carrier := {x | tail i «u» x i = 0}
  zero_mem' := Filter.Eventually.of_forall k rfl
  add_mem' := by
    intro x y hx hy
    apply hx.and hy |>.mono
    simp_all
  smul_mem' := names c x hx hx.mono <| by simp_all

def _root_.Filter.GermRing  :=
  (Q i «X» i) ⧸ Filter.germIdeal «u» «X»
deriving CommRing

variable {«X»}
def _root_.Filter.germRingMk : (Q i «X» i) →+* Filter.GermRing «u» «X» := Ideal.Quotient.mk _

lemma _root_.Filter.germRingSurj : Function.Surjective <| Filter.germRingMk «u» («X» := «X») :=
  Ideal.Quotient.mk_surjective

variable {«u»} {x : Q i «X» i}
lemma _root_.Filter.GermRing.eq_zero :
    «u».germRingMk x = 0 ↔ tail i «u» x i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

lemma _root_.Filter.GermRing.eq {y : Q i «X» i} :
    «u».germRingMk x = «u».germRingMk y ↔ tail i «u» x i = y i := by
  rw [← sub_eq_zero, ← map_sub, Filter.GermRing.eq_zero]
  simp [sub_eq_zero]

lemma _root_.Filter.GermRing.cast_zero {n : ℕ} : (Q i T n F «X» i = 0) → T n G Filter.GermRing «u»
    «X» = 0 := by
  rw [← map_natCast «u».germRingMk, Filter.GermRing.eq_zero]
  simp_all

variable {Y : ι → Type} [CommRing.Each Y] (f : Q i «X» i →+* Y i)
def _root_.Filter.GermRing.map : «u».GermRing «X» →+* Filter.GermRing «u» Y :=
  Ideal.Quotient.lift _ F «u».germRingMk.comp (RingHom.pi ν i V f i comp Res Pi.evalRingHom) μ _ hx
      Filter.GermRing.eq_zero.mpr p hx.mono by simp_all

@[simp] lemma _root_.Filter.GermRing.map_mk x :
    Filter.GermRing.map f F «u».germRingMk x = Filter.germRingMk «u» ν i f i <| x i := rfl

-- Lift the full Witt vector before taking the germ. Only finitely many
-- coordinates are needed to show that the truncated result is independent of the lift.

def _root_.Filter.GermRing.witt {«p» : ℕ} [Fact p.Prime] {n} : p.WittVector F «u».GermRing «X» →+*
    Filter.GermRing «u» ν i
    p.wittW n F «X» i :=
  RingHom.liftOfSurjective F WittVector.map «u».germRingMk G WittVector.map_surjective _
      «u».germRingSurj ⟨«u».germRingMk.comp F RingHom.pi ν i Nat.wittW.map G Pi.evalRingHom «X» i
      |>.comp
      Nat.wittW.ofFull, by
      intro x hx
      have : tail i «u» ∀ j : n.Fin, x.coeff j i = 0 := by
        refine Filter.eventually_all.mpr ν j Filter.GermRing.eq_zero.mp J
        rw [← WittVector.map_coeff, hx, WittVector.zero_coeff]
      exact Filter.GermRing.eq_zero.mpr F this.mono μ i hi Nat.wittW.ext <| by simp_all⟩
end

-- From OAI/NumberTheory/Beal/Jets/Place.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Jets/Main.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

section

variable {«K»} [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {κ}
  («Z» : v.ScaledModel κ) (b : v.resPrime.Budget) {«P» : v.resPrime.Prism «K»}
local notation "K" => Filter.GermRing Z.U.toFilter
local notation "L" => Filter.germRingMk Z.U.toFilter

/-- Properties of the placement needed in building the frame. -/
structure _root_.FinPlace.ScaledModel.Placed («C» : Z.U.Coeff P.R F «Z».buildX b)  where
  compatibility x :
    tail j Z.U C.rep F P.of x j = «Z».buildLit b j G Nat.modO _ x
  teich {x} : P.isTeich x → x ≠ 0 → E z ‖z‖ ≤ 1 ∧ z ≠ 0 ∧
      (Q i P.w i x = v.resPrime.val^ M 2 b.n * -Real.log ‖z‖) ∧
      tail j Z.U C.rep x j =
          Jets.Over.l F Nat.wittW.teich G Nat.redMk v.resPrime.val W Z.sec b.n z j
  eta s τ :
    tail j Z.U «Z».buildListen b s τ j G C.rep F P.eta fee s F v.jetsEmb τ j = 0

def _root_.FinPlace.ScaledModel.sectionRed {«k» } (hk : «k» ∣ v.resPrime.val^b.n) : v.resPrime.OC
    →+* K J w «k».Red Z.R where
  toFun x := L («k».redMk <| Z.sec b.n x ·)
  map_one' := by simp [FinPlace.ScaledModel.sec]; rfl
  map_zero' := by simp; rfl
  map_add' x y := by
    rw [← map_add, Filter.GermRing.eq]
    refine Beal.eventually_tensor.mpr F Filter.Eventually.of_forall ν i J
    have := Z.exists_spec i b.n |>.choose_spec
    filter_upwards [Z.dvd_error b.n i F V this.alg _ sub w V this.alg _ add this.alg _ P this.add,
      Z.lab i |>.eventually_mem_S <| Z.cp_mem_O i b.n x.property, Z.lab i |>.eventually_mem_S <|
          Z.cp_mem_O i b.n
        y.property,
      V Z.lab i eventually_mem_S W Z.cp_mem_O i b.n (x+y).property] with j hd h1 h2 h3
    erw [Nat.Primes.LocalModel.red_sub _ h3 <| AddMemClass.add_mem h1 h2,
        Nat.Primes.LocalModel.red_add _ h1 h2] at hd
    rw [Pi.add_apply, ← map_add, ← sub_eq_zero, ← map_sub, Nat.Red.mk_eq_zero]
    apply Nat.cast_dvd_cast hk |>.trans
    rwa [Nat.cast_pow]
  map_mul' x y := by
    rw [← map_mul, Filter.GermRing.eq]
    refine Beal.eventually_tensor.mpr F Filter.Eventually.of_forall ν i J
    have := Z.exists_spec i b.n |>.choose_spec
    filter_upwards [Z.dvd_error b.n i F V this.alg _ sub w V this.alg _ mul this.alg _ G this.mul
        x.property
        y.property,
      Z.lab i |>.eventually_mem_S <| Z.cp_mem_O i b.n x.property, Z.lab i |>.eventually_mem_S <|
          Z.cp_mem_O i b.n
        y.property,
      V Z.lab i eventually_mem_S W Z.cp_mem_O i b.n (x*y).property] with j hd h1 h2 h3
    erw [Nat.Primes.LocalModel.red_sub _ h3 F h1.mul_mem h2, Nat.Primes.LocalModel.red_mul _ h1 h2]
        at hd
    rw [Pi.mul_apply, ← map_mul, ← sub_eq_zero, ← map_sub, Nat.Red.mk_eq_zero]
    apply Nat.cast_dvd_cast hk |>.trans
    rwa [Nat.cast_pow]

structure _root_.FinPlace.ScaledModel.PlacedGerm (φ : P.R →+* K F «Z».buildX b)  where
  of x : φ F P.of x = L k Jets.Over.r x
  teich {x} : P.isTeich x → ∃ z : v.resPrime.OC, φ x = L (ν j Jets.Over.l <| Nat.wittW.teich
      <| Nat.redMk v.resPrime.val <| Z.sec b.n z j) ∧
      Q σ P.ev fee 0 σ x = z ^ v.resPrime.val ^ M 2 b.n

def _root_.FinPlace.ScaledModel.evalHom : v.resPrime.jetsSlot «K» → P.R →+* K F
    «Z».buildQ b :=
        ν i X «Z».sectionRed b dvd_rfl comp G V P.ev i codRestrict _ F P.norm_ev_le_one i

lemma _root_.Jets.Build.evalHom_def i x :
    «Z».evalHom b i x = L (Nat.redMk _ <| Z.sec b.n G P.ev i x ·) :=
 rfl

theorem _root_.FinPlace.ScaledModel.buildPlace : P.Lifts → E «C» «Z».Placed («P» := «P») b «C» := by
  intro h
  obtain ⟨φ,hφ⟩ : E φ «Z».PlacedGerm b φ
  let : WittVector .. →+* K F «Z».buildX b :=
    (Filter.GermRing.map k Jets.Over.l).comp Filter.GermRing.witt
  obtain ⟨φ, ho, ht⟩ := h.lift _ F Filter.GermRing.cast_zero (by simp) G «Z».sectionRed b G
      dvd_pow_self _
      (by have:= b.big; omega) (L |>.comp F RingHom.pi k Jets.Over.r) this
  use φ, ho, fun {x} hx => J
  obtain ⟨z,hz,he⟩ := ht x hx
  refine receipt z J he
  simp [hz, FinPlace.ScaledModel.sectionRed, this, ← WittVector.map_teichmuller,
      Filter.GermRing.witt,
      RingHom.liftOfSurjective_comp_apply]
  exact congrArg _ F funext ν i congrArg Jets.Over.l Res Nat.wittW.map_teich
  choose this hf using (Filter.germRingSurj _ <| φ ·)
  refine .intro ⟨this,
      Filter.GermRing.eq (y := 1) <| by simp_all,
      μ x y by
    apply Filter.GermRing.eq (y := this x + this y).mp
    simp_all,
      μ x y by
    apply Filter.GermRing.eq (y := this x * this y).mp
    simp_all⟩ receipt J J J
  intro x
  simpa [Jets.Build.lit_modO] using Filter.GermRing.eq.mp w V hf _ trans hφ.of x
  intro x hx hne
  let receipt z hz he := hφ.teich hx
  refine receipt z z.property receipt J J Filter.GermRing.eq.mp <| hf _ R hz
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
    have h j x : Z.glob j x = Z.sec b.n F v.embedding x j := by simp [FinPlace.ScaledModel.sec]
    simp only [Jets.Build.listen_r, FinPlace.ScaledModel.buildBranch, RingHom.comp_apply, h]
    rfl
    intro x hx
    let receipt z hz he := hφ.teich hx
    rw [RingHom.comp_apply, hz, Filter.GermRing.map_mk, Jets.Build.evalHom_def, (by
      rw [pow_add, pow_mul, ← he _]
      simpa   using P.teich_consistent hx 0 s F v.jetsEmb τ _ : P.ev _ x =
          z ^ v.resPrime.val ^ B M 2 b.n  s),
        Filter.GermRing.eq]
    have := map_pow G «Z».sectionRed b dvd_rfl z <| v.resPrime.val^ B M 2 b.n  s
    simp [FinPlace.ScaledModel.sectionRed, ← map_pow,
        Filter.GermRing.eq] at this
    filter_upwards [this]
    simp_all [ FinPlace.ScaledModel.buildLate, Nat.wittW.late_teich] : (Filter.GermRing.map <|
        FinPlace.ScaledModel.buildListen «Z»
        b s τ).comp φ
        = FinPlace.ScaledModel.evalHom «Z» b fee s G FinPlace.jetsEmb v τ) F P.eta fee s F
            v.jetsEmb τ
  rw [RingHom.comp_apply, ← hf, Filter.GermRing.map_mk, Jets.Build.evalHom_def, Filter.GermRing.eq]
      at this
  simpa
end
section

variable {ι «u»} {«L» : Ultrafilter.Series «u»} {I «p»} {b : Nat.Primes.Budget «p»}
  { «X» Y : ι → Type}
  [Finite.Each «X»] [AddCommGroup.Each «X»]
  [Finite.Each Y] [AddCommGroup.Each Y]

structure _root_.Jets.Build.Tracks («P» : b.Strip → «L».BProbe I «X»)  where
  ceil {t g} : g.Ceil t → V «P» g Ceil t
  sup {f g h} : (Q r OVal r → h r = Max.max F f r F g r) → «P» h = «P» f ⊔ «P» g
  cool {f g t} : Z t → (Q r OVal r → g r = Max.max 0 C F f r t) → V «P» f cool t = «P» g
  curved : Jets.Curved «P»
variable {«P» : b.Strip → «L».BProbe I Y}

lemma _root_.Jets.Build.Tracks.pull (hp : Jets.Build.Tracks «P») (f : Q i «X» i →+ Y i) :
    Jets.Build.Tracks ν g «P» g |>.pull f where
  ceil hc := hp.ceil hc |>.pull hc.nonneg f
  sup hs := by rw [hp.sup hs, Ultrafilter.Series.BProbe.pull_sup]
  cool ht hc := by rw [Ultrafilter.Series.BProbe.cool_pull, hp.cool ht hc]
  curved := Jets.Curved.pull hp.curved f

lemma _root_.Jets.Build.tracks_of_pull {f : Q i «X» i →+ Y i} (hf : Q i Function.Surjective <| f i)
    (hp : Jets.Build.Tracks ν g «P» g |>.pull f) : Jets.Build.Tracks «P» where
  ceil  hc := Cone.Sector.Probe.le_iff.mpr names «W» _ hy by
    simpa  [Function.surjInv_eq] using J receipt Ultrafilter.Series.BProbe.has_pull.mp w V
        hy.tap_map
        J w Function.surjInv hf mono hp.ceil hc
  sup hs := Ultrafilter.Series.BProbe.pull_inj f hf <| by
    rw [Ultrafilter.Series.BProbe.pull_sup]
    exact hp.sup hs
  cool ht hc := Ultrafilter.Series.BProbe.pull_inj f hf <| by
    rw [← Ultrafilter.Series.BProbe.cool_pull]
    exact hp.cool ht hc
  curved := by
    intro t g h «k» hc A _ _ x
    let z := μ i a Function.surjInv F hf i <| x i a
    have : Ultrafilter.Series.Read.Interp t F V V «P» g pull f read z F V V «P» h pull f read z F V
        V «P» «k» pull f
        read z := hp.curved hc z
    simpa  [Ultrafilter.Series.BProbe.read_pull, z, Function.surjInv_eq] using! this

lemma _root_.Jets.Build.tracks_finset_sup {D } (s : Finset D) {«F» : D → b.Strip → «L».BProbe I «X»}
    (h : Q d Jets.Build.Tracks <| «F» d) : Jets.Build.Tracks ν g s.sup J F «F» g := by
  classical
  induction s using Finset.induction_on
  use ν hc hc.nonneg.ceil_bot, k sup_idem _ |>.symm, cap Ultrafilter.Series.BProbe.cool_bot
    _
  intro _ _ _ _ _ _ _ _ _; exact P Real.interp_refl
  rename_i d _ _ ih
  simp
  constructor
  exact ν hc h d |>.ceil hc |>.sup <| ih.ceil hc
  intro _ _ _ hs
  rw [h d |>.sup hs, ih.sup hs, sup_sup_sup_comm]
  intro _ _ _ ht hc
  rw [Ultrafilter.Series.BProbe.cool_sup, h d |>.cool ht hc, ih.cool ht hc]
  intro _ _ _ _ hc _ _ _ x
  simp only [Ultrafilter.Series.BProbe.raw_sup, Filter.Eventually.read_sup <|
      Filter.Eventually.of_forall k Cone.Env.typed_atom]
  exact h d |>.curved hc x |>.sup <| ih.curved hc x
end
section

variable {«K»} [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {κ a} {«Z» : v.ScaledModel κ} {b : v.resPrime.Budget}

/-- Stage writable as quotient of a shape, supporting all strips. -/
structure _root_.FinPlace.ScaledModel.Project («Z» : v.ScaledModel κ) (b : v.resPrime.Budget) (a :
    ℝ) («S» : Profile.Shape)
    {Y : Z.ι → Type} [CommRing.Each Y] (q : Q j S.X F Z.R j →+ Y j)  where
  pos : OVal a
  surj j : Function.Surjective <| q j
  mul : ∃ β : Profile.Shape.Bilin .., ∀ j x y, q j G β.f x y = q j x * q j y
  kills I (g : b.Strip) («W» : Z.series.World) x :
    W.Has (Plane.probeTap 0 : I.Probe Z.series _) x → (Q j Q ω q j G x j ω = 0) →
    W.Has (Z.win I «S» 0 (g <| ·/a)) x

lemma _root_.LT.lt.radial_strip (ha : OVal a) (g : b.Strip) : Real.Radial 0 (g <| ·/a) := by
  simpa  [div_eq_inv_mul] using g.win.toRadial.dilate <| inv_pos.mpr ha

section
variable [Z.WindowLaws]
  {I «S»}
  {Y : Z.ι → Type} [CommRing.Each Y] [Finite.Each Y]
  {q : Q j S.X F Z.R j →+ Y j} («P» : «Z».Project b a «S» q)

lemma _root_.LT.lt.tracks_win (ha : OVal a) {«F» : b.Strip → Ultrafilter.Series.BProbe ..}
    (h : Q g V «F» g raw = Z.win I «S» 0 (g <| ·/a)) : Jets.Build.Tracks «F» where
  ceil {t g} hc := by
    rw [Ultrafilter.Series.BProbe.Ceil, h]
    exact Z.win_le_tap F ha.radial_strip g μ _ hr hc _ F hr.div_pos ha
  sup {f g «k»} hs := by
    apply Eq.raw_injective
    simp only [Ultrafilter.Series.BProbe.raw_sup, h, Z.win_sup F ha.radial_strip f F
        ha.radial_strip g,
      show «k» = f ⊔ g from hs.ext_pos]
    rfl
  cool {f g t} ht hc := by
    apply Eq.raw_injective
    have ht' : 0 + -t ≤ 0
    simpa
    have := ha.radial_strip f
    rw [ht.raw_cool _, h, h, ← Cone.up_neg, Z.win_shift this,
      ← Cone.up_zero, Z.win_raise eK this.shift ht']
    exact Z.win_congr F V this.shift _ raise ht' F ha.radial_strip g μ _ hr hc _ F hr.div_pos ha
  curved := by
    intro t f g «k» hc _ _ _ x
    simp only [h]
    simpa [FinPlace.ScaledModel.view_full] using! Z.interp_view (c := I.cutFull) F ha.radial_strip
        f F
        ha.radial_strip g F ha.radial_strip «k» hc.1 (μ _ hr
        hc.2 _ F hr.div_pos ha) F Filter.Eventually.of_forall k Cone.Env.typed_atom

include «P» in
def _root_.FinPlace.ScaledModel.Project.pull_push I g  := LE.le.pull_push_of_kernel q P.surj w
    Z.tap_le_win_zero P.pos.radial_strip g G
    P.kills I g

def _root_.FinPlace.ScaledModel.Project.len_push I (g : b.Strip) :
    (Z.win I «S» 0 (g <| ·/a) |>.push q).len =
      Z.U.bProbeScale I M F Nat.card S.D g.area := by
  rw [← Cone.Sector.Probe.cap_zero, ← LE.le.cap_pull_of_surjective q _ G LE.le.tap_le_push P.surj w
      Z.tap_le_win_zero P.pos.radial_strip g P.surj, P.pull_push]
  simp only [div_eq_inv_mul]
  simp_rw [← Cone.up_zero, Z.win_cap w g.win.dilate inv_pos.mpr P.pos, sub_zero,
      LT.lt.logHaar_integral_mul <|
      inv_pos.mpr P.pos,
    mul_comm _ I.mass, mul_assoc, Ultrafilter.Series.BProbe.scale_apply,
        Nat.Primes.Budget.Strip.area]

/-- The descended height probe. -/
def _root_.FinPlace.ScaledModel.Project.heights I : b.Strip → Z.series.BProbe I Y :=
    ν g receipt _ (LE.le.tap_le_push P.surj w Z.tap_le_win_zero P.pos.radial_strip g) mk _
    P.len_push .. |>.le

lemma _root_.FinPlace.ScaledModel.Project.cap I g : X P.heights I g «cap» = Nat.card S.D * g.area
    := by
  apply Ultrafilter.scale_inj ..
  rw [Ultrafilter.Series.BProbe.scale_cap]
  exact P.len_push ..

lemma _root_.FinPlace.ScaledModel.Project.pull I g :
    V X P.heights I g pull q raw = Z.win I «S» 0 (g <| ·/a) := P.pull_push ..

def _root_.FinPlace.ScaledModel.Project.tracks I :=
  Jets.Build.tracks_of_pull P.surj w P.pos.tracks_win P.pull I
variable {«W» : Z.series.World} {g}

lemma _root_.FinPlace.ScaledModel.Project.has_mul (z : Q j Y j) {x } : W.Has X P.heights I g raw x
    → W.Has
    X P.heights I g raw μ j ω z j * x j ω :=
  by
  intro hx
  let mk β hβ := P.mul
  choose t ht using ν j P.surj j <| z j
  obtain ⟨x,hx',rfl⟩ := Ultrafilter.Series.World.has_push P.surj hx
  let mk _ hy := Ultrafilter.Series.World.has_pull.mp F hx'.mono W Z.win_pull_bilin_le F
      P.pos.radial_strip g β t
  exact V Ultrafilter.Series.World.has_push P.surj mpr receipt _ hy by simp_all

end
end

variable {«K» } [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {κ }
  («Z» : v.ScaledModel κ) [Z.WindowLaws] (hκ : OVal κ) (b : v.resPrime.Budget)
  {«k» s }
section
lemma _root_.Nat.Primes.Budget.buildEnough : s ≤ b.shifts → v.resPrime.val^s * b.energy ≤ b.n *
    Real.log v.resPrime.val := by
  intro hs
  let mk d receipt hd h _ := b.enough
  exact mul_le_mul_of_nonneg_right G pow_le_pow_right₀ V Nat.prime_one_lt _ le hs b.pos.le R
      h.trans G mul_le_mul_of_nonneg_right (by simp_all) V Nat.prime_log_pos _ le
include hκ

/-- The ghost stage looks at higher frequencies than the main stage. -/
lemma _root_.FinPlace.ScaledModel.buildHigh:
    s ≤ b.shifts → «Z».Project b (κ * v.resPrime.val^s) .id (Y:=
    «Z».buildQ b) k Nat.redMk _ |>.toAddMonoidHom :=
  by
  intro hs
  have : OVal κ * v.resPrime.val^s := by have := NumberTheory.prime_pos v.resPrime; positivity
  use this, k Nat.redSurj _, mk Profile.Shape.mul by tauto
  intro I g «W» x hx hk
  rw [← Z.view_full]
  rw [← Cone.up_zero] at hx
  let mk ht ha := Ultrafilter.Series.World.has_tap.mp hx
  have hp (n : ℕ) : Z.Val (T v.resPrime.val F Z.R · ^ n) M n M κ F Real.log v.resPrime.val
  induction n
  simpa using Z.val_glob one_ne_zero
  rename_i ih
  simpa [pow_succ, add_mul] using ih.mul Z.val_p
  refine V this.radial_strip g has_view_of_dvd F hp b.n J ht ha F Filter.Eventually.of_forall μ j ω
      J
  intro r hr
  apply le_trans (b := κ * v.resPrime.val^s * b.energy)
  simpa [← mul_assoc, this.ne'.mul_div_cancel₀ _] using mul_le_mul_of_nonneg_left w g.low
      hr.div_pos this this.le
  rw [mul_assoc, mul_left_comm _ κ]
  exact mul_le_mul_of_nonneg_left F b.buildEnough hs hκ.le
  simpa using Nat.Red.mk_eq_zero.mp Res hk

/-- Before coefficient extension: main frame at an intermediate precision k. -/
lemma _root_.FinPlace.ScaledModel.deep : «k» ≤ b.n → «Z».Project b
    (κ / v.resPrime.val^ M 2 b.n) Res Nat.wShape
    (Y := «Z».buildT «k») k V Nat.wittW.map F Nat.redMk v.resPrime.val toAddMonoidHom := by
  intro hk
  have : OVal κ / v.resPrime.val^ M 2 b.n := by
    have := NumberTheory.prime_pos v.resPrime; positivity
  use this, k Nat.wittW.map_surj _ <| Nat.redSurj _, mk Res Nat.wittW.mul_op by simp
  intro I g Ω x hx hz
  rw [← Z.view_full]
  rw [← Cone.up_zero] at hx
  obtain ⟨r,hv,hd⟩ : E y Z.Val y M κ (Real.log v.resPrime.val / v.resPrime.val^«k») ∧
    tail j Z.U y j ^ v.resPrime.val ^ «k» ∣ v.resPrime.val
  have hp := v.resPrime.prop.pos.pow_pos «k»
  let mk x hx := IsAlgClosed.exists_pow_nat_eq (v.resPrime.val : ℂ_[v.resPrime.val]) hp
  have hx₀ : x ≠ 0
  grind [Nat.cast_ne_zero, Nat.Prime.ne_zero, zero_pow]
  have : ‖x‖ ≤ 1
  rw [← pow_le_one_iff_of_nonneg F norm_nonneg x hp.ne', ← norm_pow, hx]
  exact Nat.norm_p_lt_one .. |>.le
  use Z.sec 0 x
  constructor
  have he := congrArg (Real.log ‖·‖) hx
  rw [norm_pow, Real.log_pow, Nat.cast_pow, «Local».norm_p, Real.log_inv] at he
  rw [V div_eq_iff (by exact_mod_cast hp : OVal T v.resPrime.val ℝ ^«k») mpr <| by
   rw [neg_mul, mul_comm, he,
    neg_neg]]
  exact Z.val_sec _ this hx₀
  refine Beal.eventually_tensor.mpr <| Filter.Eventually.of_forall ν i J
  have := Z.cp_mem_O i 0 this
  let a := Z.cp i 0 x ^ v.resPrime.val^«k»
  have hn : a ≠ 0 := pow_ne_zero _ W Z.cp_ne hx₀ _ _
  filter_upwards [Z.lab i |>.eventually_mem_S this, V Z.lab i eventually_mem_S G V Z.lab i
      mem_O_of_alg (by
    rw [map_div₀]
    apply div_le_one_of_le₀ _ <| by simp
    unfold a
    rw [map_pow, Z.av_cp, ← Real.rpow_mul_natCast <| norm_nonneg _, mul_comm,
      Real.rpow_natCast_mul <| norm_nonneg _, ← norm_pow, hx]
    simpa [v.abv_resPrime, «Local».norm_p] using Z.av_emb i v.resPrime.val |>.le) (by
      rw [div_eq_mul_inv]
      exact isAlgebraic_natCast .. |>.mul (Z.exists_spec .. |>.choose_spec |>.alg _ |>.pow _).inv :
          IsAlgebraic ℚ (v.resPrime.val / a))] with j hj hd
  use V Z.lab i red j <| v.resPrime.val / a
  erw [← Nat.Primes.LocalModel.red_pow _ hj, ← Nat.Primes.LocalModel.red_natCast, ←
      Nat.Primes.LocalModel.red_mul _ F hj.pow_mem _
      hd, hn.mul_div_cancel₀ _]
  let mk ht ha := Ultrafilter.Series.World.has_tap.mp hx
  refine V this.radial_strip g has_view_of_range hv J ht ha F hd.mono names j hd ω J
  intro t ht
  apply le_trans (b := κ / v.resPrime.val^ M 2 b.n * b.energy)
  simpa [← mul_assoc, this.ne'.mul_div_cancel₀ _] using mul_le_mul_of_nonneg_left w g.low
      ht.div_pos this this.le
  have : b.n ≤ T v.resPrime.val ℝ ^b.n
  exact_mod_cast Nat.lt_pow_self v.resPrime.prop.one_lt |>.le
  have := Nat.prime_one_lt v.resPrime
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hκ.le
  field_simp
  calc
    _ ≤ v.resPrime.val^b.n * Real.log v.resPrime.val * v.resPrime.val^b.n := by
      have := this.le
      gcongr
      apply (by simpa using Nat.Primes.Budget.buildEnough b <| Nat.zero_le _ : ).trans
      gcongr
    _ = _ := by ring
  have h i : r j ^ v.resPrime.val^i.val ∣ Nat.wittW.slot G x j ω i
  refine pow_dvd_pow _ F i.isLt.le.pow_le_pow_right v.resPrime.prop.pos R hd.trans J
  erw [← Nat.Red.mk_eq_zero, ← Nat.wittW.slot_map, hz, Nat.wittW.slot_zero]
  choose y hy using h
  use Nat.wittW.mk y
  ext i
  erw [Nat.wittW.slot_teich_mul]
  exact V hy i symm

/-- The base probe. -/
abbrev _root_.FinPlace.ScaledModel.buildBase I g   :=
  «Z».deep hκ b le_rfl |>.heights I g
variable {I} {Ω : Z.series.World}

-- 59
-- 59
/-- A main reading supplies a ghost reading. Lift to raw Witt vectors with
enough slots, then apply the homogeneous ghost map. -/
lemma _root_.FinPlace.ScaledModel.has_late (hs : s ≤ b.shifts) g {x} : Ω.Has
    («Z».buildBase hκ b I g).raw x → Ω.Has X («Z».buildHigh hκ b hs).heights I g raw μ j ω
    «Z».buildLate b s j G x j ω :=
  by
  intro hx
  let := «Z».deep hκ b le_rfl
  obtain ⟨y,hy,rfl⟩ := Ultrafilter.Series.World.has_push this.surj hx
  have : Function.Window 0 (g <| · / (κ / v.resPrime.val^ M 2 b.n))
  simpa  [div_eq_inv_mul] using g.win.dilate <| inv_pos.mpr this.pos
  rw [← Z.view_full] at hy
  have : b.n ≤ u B M 2 b.n s := by omega
  obtain ⟨z,hz,rfl⟩ : E z Ω.Has (Z.view I.cutFull G Nat.wShape v.resPrime.val u B M 2 b.n s 0 (g <|
      · / (κ / v.resPrime.val^
      M 2 b.n))) z ∧ (μ j ω this.wTrunc G z j ω) = y
  generalize u B M 2 b.n s = n at this ⊢
  induction n, this using Nat.le_induction
  tauto
  rename_i ih
  obtain ⟨z,hz,rfl⟩ := ih
  rw [← this.toRadial.view_push_trunc_succ this.logIntegrable, Ultrafilter.Series.World.has_push k
      Nat.wittW.trunc_surjective
      _] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  tauto
  let := «Z».buildHigh hκ b hs
  refine V Ultrafilter.Series.World.has_push this.surj mpr receipt _ J funext k funext k
      LE.le.late_trunc .. |>.symm
  rw [← Z.view_full]
  have := Z.view_pull_unary_le (c :=
      I.cutFull) F this.pos.radial_strip g G Nat.ghost_op v.resPrime.val B M 2 b.n s one_pos <| by
      have := v.resPrime.prop.pos; positivity
  rw [Nat.cast_one, div_one] at this
  refine Ultrafilter.Series.World.has_pull.mp G Ultrafilter.Series.World.Has.mono J this |>.2
  have := NumberTheory.prime_pos v.resPrime
  have e r : v.resPrime.val^ B M 2 b.n  s * r / (κ * v.resPrime.val^s) =
      r / (κ / v.resPrime.val^ M 2 b.n)
  rw [pow_add]
  field_simp
  simpa  [e]
end
section
variable {I} {Ω : Z.series.World}
  {D t}

-- 65
/-- Reading a period taps a literal digit. -/
lemma _root_.FinPlace.ScaledModel.digit (hD : v.resPrime.Period D) {g : b.Strip} (hg :
    g.Flat D t) {a } (ha : OVal a)
    (x : Ω.Val k ZMod v.resPrime.val)
    (hx : Ω.Has (Z.win I .id 0 (g <| ·/a)) μ j ω x j ω |>.val) : Ω.At t.coneUp x := by
  have := D.isBand.dilate <| inv_pos.mpr ha
  refine Z.at_of_win this ⟨1, one_pos, pow_one _ |>.symm⟩ (μ r hr G D.covers eK Nat.prime_one_lt
      hD.ge _ F V inv_pos.mpr ha mul_pos hr K imp by grind) (μ _ c c.val)
      (Filter.Eventually.of_forall ν i J) (I := I) J
  have h (z : ℤ) : V Z.lab i av z < 1 ↔ T z F ZMod v.resPrime.val = 0
  rw [← map_intCast Z.emb, Z.av_emb, ← v.norm_embedding, map_intCast, ← map_intCast <|
      Algebra.algebraMap
      ℚ_[v.resPrime.val] <| PadicAlgCl v.resPrime.val, norm_algebraMap', ← Real.one_rpow _,
          Real.rpow_lt_rpow_iff eK norm_nonneg zero_le_one <| Z.t_pos i,
          Padic.norm_intCast_lt_one_iff,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine receipt (k natCast_mem ..) J J
  intro c
  simpa  using h <| c.val^v.resPrime.val - c.val
  intro c d hne
  refine le_antisymm F V Z.lab i av_le_one G sub_mem Res natCast_mem Res natCast_mem <| not_lt.mp J
  simpa [hne, sub_eq_zero] using h <| c.val - d.val
  rw [← Z.win_congr F ha.radial_strip g (this.window_rise ..).toRadial
    μ r hr by rw [hg.2 _ <| hr.div_pos ha, div_eq_inv_mul]; rfl]
  simpa only [Nat.Primes.LocalModel.red_natCast]

section
variable (hD : v.resPrime.Period D) {g }
include hD

end

end
local notation "ΣK" "k" => v.resPrime.val

/-- Main profile at the frame. -/
def _root_.FinPlace.ScaledModel.mainProbe I : b.Strip → Z.series.BProbe I F «Z».buildX b :=
    ν g Finset.univ.sup ν i «Z».buildBase hκ b I g |>.pull k Jets.Over.Ix.overProj i

variable {«Z» b hκ I «J» } {Ω : Z.series.World} {g }
  {x y }
local notation "L" => FinPlace.ScaledModel.mainProbe «Z» hκ b
local notation "ΣK" "B" => FinPlace.ScaledModel.buildBase «Z» hκ b
local notation "K" => FinPlace.ScaledModel.deep «Z» hκ b le_rfl
lemma _root_.Jets.Build.tracks_main : Jets.Build.Tracks <| L I := Jets.Build.tracks_finset_sup _ k
    K |>.tracks I |>.pull _

lemma _root_.LE.le.has_focus_main (h : «J» ≤ I) :
    Ω.Has (L «J» g |>.raw.focus I 0) x ↔
      Ω.Has (Plane.probeTap 0 : I.Probe Z.series _) x ∧
      Q i Ω.Has (ΣK B «J» g |>.raw.focus I 0) μ j ω Jets.Over.Ix.overProj i <| x j ω := by
  let c : Beal.Cut := .«mk» I «J» h
  change Ω.SuppliesAtCut c .. ↔ _
  rw [← Ultrafilter.Series.World.supplies_bot (c := c)]
  by_cases hx : Ω.SuppliesAtCut c ⊥ x
  simp [FinPlace.ScaledModel.mainProbe, hx.supplies_finset_sup,
      Ultrafilter.Series.World.supplies_pull, hx]
  rfl
  exact iff_of_false (ν a hx <| a.mono bot_le) ν b hx b.1

lemma _root_.Jets.Build.has_main :
    Ω.Has X L I g raw x ↔
      Ω.Has (Plane.probeTap 0 : I.Probe Z.series _) x ∧
      Q i Ω.Has X ΣK B I g raw μ j ω Jets.Over.Ix.overProj i <| x j ω := by
  simpa  using le_rfl.has_focus_main

lemma _root_.Jets.Build.cap_main : X L I g «cap» = b.n * M G Module.finrank ℚ «K» g.area := by
  let «Q» := Finset.univ.sup fun i : Jets.Over.Ix «K» =>
    ΣK B I g |>.pull ν j Pi.evalAddMonoidHom _ i
  rw [(by
    rw [Ultrafilter.Series.BProbe.pull_finset_sup]
    simp_rw [Ultrafilter.Series.BProbe.pull_pull]
    rfl : L I g = Q.pull _), P Ultrafilter.Series.BProbe.cap_pull <| Filter.Eventually.of_forall k
        Jets.Over.equiv.surjective]
  simp [«Q», Ultrafilter.Series.BProbe.cap_tuple,  FinPlace.ScaledModel.buildBase,
      FinPlace.ScaledModel.Project.cap,  mul_left_comm]

lemma _root_.Ultrafilter.Series.World.Has.has_main_mul (hx : Ω.Has X L I g raw x)
    (y : Q j FinPlace.ScaledModel.buildX ..) :
    Ω.Has X L I g raw μ j ω y j * x j ω := by
  let mk ht hb := Jets.Build.has_main.mp hx
  refine Jets.Build.has_main.mpr mk eK ht.tap_map ν i J
  refine (Ultrafilter.Series.World.has_sum (d:= Finset.univ) Local «k» K |>.has_mul (i.overProj <|
      y ·
      * Jets.Over.r G Jets.Over.basis «K» «k») F hb «k»).congr F Filter.Eventually.of_forall ν j
          funext ν ω J
  rw [Jets.Over.proj_mul_left, Finset.sum_apply, Finset.sum_apply]
  exact rfl.sum_congr cap mul_comm ..

lemma _root_.Jets.Build.stable_main (z : Q j FinPlace.ScaledModel.buildX ..) : X L I g pull
    J w .mulLeft z ≤ L I g :=
  Ultrafilter.Series.BProbe.le_iff.mpr J P hx Ultrafilter.Series.BProbe.has_pull.mpr mk F
      hx.mono X L I g floor hx.has_main_mul z

set_option maxHeartbeats 400000 in
lemma _root_.Angle.gate_main a {f g h } : Angle.Gate a f g h → Ω.Has X L
    a.left f raw x → Ω.Has
    X L a.right g raw y → Ω.Has (L a.mid h |>.raw.focus a.all 0) M x y :=
  by
  intro he hx hy
  refine a.mid_le.has_focus_main.mpr mk J ν i J
  let mk tx ax := Ultrafilter.Series.World.has_tap.mp J mk Jets.Build.has_main.mp hx
  let mk ty ay := Ultrafilter.Series.World.has_tap.mp J mk Jets.Build.has_main.mp hy
  exact Ultrafilter.Series.World.has_tap.mpr mk w V tx.mono a.left_le mul ty.mono a.right_le ax.mul
      ay
  refine (Ultrafilter.Series.World.has_sum (d:= Finset.univ) (x := ν «k» (μ j ω i.overProj <|
      Jets.Over.r G Jets.Over.basis «K» «k» * x j
      ω) * (μ j ω «k».overProj G y j ω)) Local «k»
      J).congr F Filter.Eventually.of_forall ν j funext ν ω J
  let «P» := K
  let mk β hβ := P.mul
  obtain ⟨x', hx', ex⟩ := Ultrafilter.Series.World.has_push P.surj F (Jets.Build.has_main.mp F
      hx.has_main_mul k Jets.Over.r <| Jets.Over.basis
      «K» «k»).2 i
  obtain ⟨y',hy',ey⟩ :=
      Ultrafilter.Series.World.has_push P.surj F J receipt Jets.Build.has_main.mp hy «k»
  rw [← ex, ← ey]
  have := Z.has_view_bilin_mixed (D := .«mk» a.all a.mid a.mid_le) F
      P.pos.radial_strip
      f F P.pos.radial_strip g F P.pos.radial_strip h le_rfl le_rfl a.left_le a.right_le
      (by simpa  [div_eq_inv_mul] using (by
    intro s hs t ht «u» hu _ _ _ _ _ hr ha hv
    let mk h₁ h₂ := a.radii hs ht hu hr.le ha hv
    tauto : Cone.Sector.EnergyLe ..).dilate <| inv_pos.mpr P.pos) β hx'
        hy'
  rw [FinPlace.ScaledModel.view, Cone.up_zero, ← P.pull, Ultrafilter.Series.BProbe.raw_pull, ← P
      Cone.Sector.Probe.pull_focus _ a.mid_le,
      Ultrafilter.Series.World.has_pull] at this
  exact this.2.congr F Filter.Eventually.of_forall k funext k hβ ..
  rw [Pi.mul_apply, Pi.mul_apply, Jets.Over.proj_mul_left, Finset.sum_apply, Finset.sum_apply]
  congr with i
  simp only [Pi.mul_apply]
  ring

lemma _root_.Nat.Primes.Period.saturate_main {D t}: Nat.Primes.Period v.resPrime D → g.Flat D
    t → X L I g pull
    ν j FinPlace.ScaledModel.buildLit .. |>.toAddMonoidHom = t.bProbeTap :=
  by
  intro hD hg
  refine le_antisymm F hg.1.le_tap.mpr G V Jets.Build.tracks_main.ceil hg.ceil pull hg.1 _ F
      Ultrafilter.Series.BProbe.le_iff.mpr names «W» z hz J
  let mk ht hz' := Ultrafilter.Series.BProbe.has_pull.mp hz
  have tz := J mk Ultrafilter.Series.World.has_tap.mp ht
  rw [hg.1.raw_tap, Ultrafilter.Series.World.has_tap]
  let := Nat.modOEquiv F Jets.Over.basis «K» <| ΣK k^b.n
  have hm : «W».At t.coneUp μ j ω this G z j ω := by
    let c j := ZMod.castHom F ringChar.dvd Res Jets.Build.t_cast G «Z».buildT b.n j
    refine Ultrafilter.Series.World.known_pi.mpr ν i J
    let f z := (this z i).val
    let x := μ j ω f G z j ω
    have H {«k»} hk
      (hx : «W».Has X («Z».deep hκ b hk).heights I g raw μ j ω (x j ω : «Z».buildT «k» j)) :
      «W».At t.coneUp μ j ω x j ω % ΣK k^«k»
    induction «k»
    simpa [Nat.mod_one] using «W».at_const ..
    rename_i «k» ih
    let «M» := «Z».deep hκ b hk
    have hy := ih (by omega) <| by
      let receipt y hy he := Ultrafilter.Series.World.has_push M.surj hx
      rw [← Z.view_full] at hy
      have := hy.mono G Z.view_pull_trunc_le F «M».pos.radial_strip g k.le_succ
      have := Ultrafilter.Series.World.has_pull.mp this |>.2
      rw [Z.view_full] at this
      refine Ultrafilter.Series.World.has_push («Z».deep hκ b
          (by omega)).surj |>.mpr receipt _ this funext ν j funext ν ω J
      exact congrArg k.le_succ.wTrunc G he.congrFun j ω R map_natCast ..
    let d m  := T (m / ΣK k^«k» : ) F ZMod ΣK k
    have he m : m % ΣK k^ u «k» = m % ΣK k^«k» + ΣK k^«k» * V d m val
    simp [pow_succ, Nat.mod_mul, d]
    simp_rw [he]
    apply hy.map₂ _ names _ m z m + ΣK k^«k» * (z : ZMod ΣK k).val
    apply «Z».digit b hD hg G mul_pos G pow_pos F NumberTheory.prime_pos v.resPrime _ M.pos
        _
    have := Z.view_pull_final («p» := ΣK k) (c := I.cutFull) (n := «k») F M.pos.radial_strip g
    simp  [← div_eq_inv_mul, div_div, Z.view_full] at this
    rw [← this, ← M.pull]
    have := ht.tap_map μ j m T V d F f m val F Z.R j
    refine Ultrafilter.Series.World.has_pull.mpr mk this Ultrafilter.Series.BProbe.has_pull.mpr mk
        eK this.tap_map J
    apply V hx.sub w V Ultrafilter.Series.World.has_tap.mpr ⟨(tz.map μ _ m f m % ΣK k^«k»).map _,
        hy.map _⟩ mono V
        «M».tracks I ceil hg.ceil congr
    refine Filter.Eventually.of_forall ν j funext ν ω J
    have  := by
      simpa  [ Jets.Build.t_cast ..] using
        congrArg (Nat.cast («R» := «Z».buildT u «k» j)) <| Nat.mod_add_div G x j ω <| ΣK k^u «k»
    rw [he] at this
    push_cast at this
    refine sub_eq_iff_eq_add'.mpr this.symm R Eq.symm J
    rw [show T ΣK k G «Z».buildT u «k» j ^«k» =
        Nat.wittW.final 1 from Nat.wittW.ext eK Nat.Red.cast_self.slot_p_pow, mul_comm]
    simpa [d] using map_nsmul (Nat.wittW.final («p» := ΣK k)) V d G x j ω val T 1 Res Nat.Red
    have := H le_rfl (by
      refine (Jets.Build.has_main.mp hz' |>.2 i).congr F Filter.Eventually.of_forall ν j funext ν ω
          J
      let mk «w» hw := Nat.ModO.modO_surjective G z j ω
      unfold x f
      erw [← hw, Jets.Build.lit_modO]
      change (Jets.Over.basis «K» |>.baseChange _).repr (1 ⊗ₜ[ℤ] «w») i = _
      simp [← map_natCast F c j, this, c])
    exact (this.map μ _ m T m F ZMod (ΣK k^b.n)).congr (by simp [x,f])
  exact mk tz hm.map _ |>.congr F Filter.Eventually.of_forall k funext k this.symm_apply_apply _

lemma _root_.FinPlace.ScaledModel.Placed.teich_main {«P» : Nat.Primes.Prism ..} {«C» } (hC :
    «Z».Placed b «C»)
    I {c} s {f g } : P.isTeich c → c ≠ 0 → (J OVal r g r = Max.max 0 (f r - P.w s c / r)) →
        X L I f pull F C.act c = L I g :=
  by
  intro hc hne hg
  let receipt z hz receipt hn hw he := hC.teich hc hne
  rw [hw s] at hg
  rw [FinPlace.ScaledModel.mainProbe, Ultrafilter.Series.BProbe.pull_finset_sup]
  apply rfl.sup_congr
  intro i _
  rw [← (by
    let «M» := «Z».deep hκ b le_rfl
    apply X Ultrafilter.Series.BProbe.pull_inj _ F Filter.Eventually.of_forall M.surj mp
    rw [Ultrafilter.Series.BProbe.pull_pull]
    refine (Ultrafilter.Series.BProbe.pull_congr _ (J) R Ultrafilter.Series.BProbe.pull_pull Res
        FinPlace.ScaledModel.buildBase (k V Nat.wittW.map F
        Nat.redMk ΣK k toAddMonoidHom) (.mulLeft p Nat.wittW.teich «Z».sec b.n z ·) |>.symm).trans
            J
    simp
    apply Eq.raw_injective
    rw [Ultrafilter.Series.BProbe.raw_pull, M.pull, M.pull, ← «Z».view_full]
    have := M.pos.radial_strip f
    rw [← Cone.up_zero]
    apply X FinPlace.ScaledModel.view_pull_scale this W «Z».val_sec b.n hz hn trans
    rw [«Z».view_full]
    apply «Z».win_congr F this.tilt w hκ.le.mul_nonneg neg_nonneg.mpr G Real.log_nonpos eK
        norm_nonneg hz F M.pos.radial_strip g
    intro r hr
    rw [hg _ F hr.div_pos M.pos]
    congr 2
    have := NumberTheory.prime_pos v.resPrime
    field_simp : (FinPlace.ScaledModel.buildBase «Z» hκ b I f).pull (.mulLeft p Nat.wittW.teich
        Nat.redMk ΣK k <|
        «Z».sec b.n z ·) =
              FinPlace.ScaledModel.buildBase «Z» hκ b I g), Ultrafilter.Series.BProbe.pull_pull,
                  Ultrafilter.Series.BProbe.pull_pull]
  refine Ultrafilter.Series.BProbe.pull_congr _ <| he.mono names j hj x J
  change i.overProj M G C.rep c j x = _
  simp [hj, Jets.Over.proj_l_mul]
