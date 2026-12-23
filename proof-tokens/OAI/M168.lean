import OAI.NumberTheory.Beal.Jets.StageRings
import OAI.NumberTheory.Beal.Jets.WittGerm
import OAI.NumberTheory.Beal.Jets.WittScale
-- From OAI/NumberTheory/Beal/Jets/Place.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Jets/Main.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Transcendence.Arith Filter OAI.NumberTheory.ABC.Witt
section

variable {«K»} [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {κ}
  («Z» : ScaledModel v κ) (b : Budget v.resPrime) {«P» : Prism v.resPrime «K»}
local notation "K" => GermRing Z.U.toFilter
local notation "L" => GermRing.mk Z.U.toFilter

/-- Properties of the placement needed in building the frame. -/
structure Placed («C» : Coeff Z.U P.R <| «X» «Z» b)  where
  compatibility x :
    tail j Z.U C.rep F P.of x j = lit «Z» b j G modO _ x
  teich {x} : P.isTeich x → x ≠ 0 → E z ‖z‖ ≤ 1 ∧ z ≠ 0 ∧
      (Q i P.w i x = v.resPrime.val^ M 2 b.n * -Real.log ‖z‖) ∧
      tail j Z.U C.rep x j = Over.l F W.teich G Red.mk v.resPrime.val W Z.sec b.n z j
  eta s τ :
    tail j Z.U listen «Z» b s τ j G C.rep F P.eta (s, emb v τ) j = 0

lemma mod_eq {j «k»} (hk: «k» ∣ v.resPrime.val^b.n) {x y}:
    T v.resPrime.val F Z.R j ^b.n ∣ x-y → Red.mk «k» x
    = Red.mk «k» y:= by
  intro h
  rw [← sub_eq_zero, ← map_sub, Red.mk_eq_zero]
  apply Nat.cast_dvd_cast hk |>.trans
  grind

def sectionRed {«k» } (hk : «k» ∣ v.resPrime.val^b.n) : OC v.resPrime →+* K (Red «k» <| Z.R ·) where
  toFun x := L (Red.mk «k» <| Z.sec b.n x ·)
  map_one' := by simp; rfl
  map_zero' := by simp; rfl
  map_add' x y := by
    rw [← map_add, GermRing.eq]
    filter_upwards [Z.sec_add b.n x.property y.property] with j h
    exact mod_eq «Z» b hk h |>.trans <| map_add ..
  map_mul' x y := by
    rw [← map_mul, GermRing.eq]
    filter_upwards [Z.sec_mul b.n x.property y.property] with j h
    exact mod_eq «Z» b hk h |>.trans <| map_mul ..

lemma sectionRed_def {«k» } hk x :
    sectionRed «Z» b hk x = L (Red.mk «k» <| Z.sec b.n x ·) := rfl

structure PlacedGerm (φ : P.R →+* K G «X» «Z» b)  where
  of x : φ F P.of x = L k Over.r x
  teich {x} : P.isTeich x → ∃ z : OC v.resPrime, φ x = L (ν j Over.l <| W.teich
      <| Red.mk v.resPrime.val <| Z.sec b.n z j) ∧
      Q σ P.ev (0, σ) x = z ^ v.resPrime.val ^ M 2 b.n

def evalHom (i : Slot v.resPrime «K») : P.R →+* K G «Q» «Z» b :=
  sectionRed «Z» b dvd_rfl |>.comp <| P.ev i |>.codRestrict _ <| P.norm_ev_le_one i

lemma evalHom_def i x :
    evalHom «Z» b i x = L (Red.mk _ <| Z.sec b.n G P.ev i x ·) :=
 rfl

theorem place : P.Lifts → E «C» Placed («P» := «P») «Z» b «C» := by
  intro h
  obtain ⟨φ,hφ⟩ : E φ PlacedGerm  «Z» b φ
  let : WittVector .. →+* K G «X» «Z» b :=
    (GermRing.map k Over.l).comp GermRing.witt
  obtain ⟨φ,ho,ht⟩ := h.lift _ p GermRing.cast_zero by simp
    (sectionRed «Z» b <| dvd_pow_self _ <| by have:= b.big; omega) (L K comp RingHom.pi k Over.r)
        this
  use φ, ho, fun {x} hx => J
  obtain ⟨z,hz,he⟩ := ht x hx
  refine receipt z J he
  simp [hz, sectionRed_def, RingHom.comp_apply, GermRing.witt_teich, GermRing.map_mk, this]
  choose this hf using (GermRing.surj _ <| φ ·)
  refine .intro ⟨this,
      GermRing.eq (y := 1).mp <| by simp_all,
      μ x y by
    apply GermRing.eq (y := this x + this y).mp
    simp_all,
      μ x y by
    apply GermRing.eq (y := this x * this y).mp
    simp_all⟩ receipt J J J
  intro x
  simpa  [lit_modO] using GermRing.eq.mp <| hf _ |>.trans <| hφ.of x
  intro x hx hne
  obtain ⟨z,hz,he⟩ := hφ.teich hx
  refine ⟨z, z.property, J, J, GermRing.eq.mp <| hf _ |>.trans hz⟩
  intro h0
  apply P.teich_ne hx hne (0, emb v 1)
  rw [he, h0, zero_pow <| pow_ne_zero _ v.resPrime.prop.ne_zero]
  intro i
  rw [P.teich_w hx i (0, i.2), Prism.w, he]
  simp
  intro s τ
  have := DFunLike.congr_fun (by
    apply h.hom_ext
    use b.n
    exact_mod_cast GermRing.cast_zero k Red.cast_self
    intro
    rw [RingHom.comp_apply, hφ.of, GermRing.map_mk, evalHom_def, P.ev_of, GermRing.eq]
    apply Eventually.of_forall
    intro
    rw [listen_r, branch_def, ← Z.sec_embedding b.n]
    rfl
    intro x hx
    obtain ⟨z,hz,he⟩ := hφ.teich hx
    rw [RingHom.comp_apply, hz, GermRing.map_mk, evalHom_def, (by
      rw [pow_add, pow_mul, ← he _]
      simpa   using P.teich_consistent hx 0 s G emb v τ _ : P.ev _ x =
          z ^ v.resPrime.val ^ B M 2 b.n  s),
        GermRing.eq]
    have := map_pow W sectionRed «Z» b dvd_rfl z <| v.resPrime.val^ B M 2 b.n  s
    rw [sectionRed_def, sectionRed_def, ← map_pow, GermRing.eq] at this
    filter_upwards [this]
    simp_all [ late, W.late_teich] : (GermRing.map <| listen «Z» b s τ).comp φ
        = evalHom «Z» b (s, emb v τ)) <| P.eta (s, emb v τ)
  rw [RingHom.comp_apply, ← hf, GermRing.map_mk, evalHom_def, GermRing.eq] at this
  simpa
end
section
open Cone ProbeCalculus

variable {ι «u»} {«L» : Series «u»} {I «p»} {b : Budget «p»}
  { «X» Y : ι → Type}  
  [Each Finite «X»] [Each AddCommGroup «X»]
  [Each Finite Y] [Each AddCommGroup Y]

structure Tracks («P» : Strip b → BProbe «L» I «X»)  where
  ceil {t g} : g.Ceil t → V «P» g Ceil t
  sup {f g h} : (Q r OVal r → h r = max F f r F g r) → «P» h = «P» f ⊔ «P» g
  cool {f g t} : Z t → (Q r OVal r → g r = max 0 C F f r t) → V «P» f cool t = «P» g
  curved : Curved «P»
variable {«P» : Strip b → BProbe «L» I Y}

lemma Tracks.pull (hp : Tracks «P») (f : Q i «X» i →+ Y i) : Tracks ν g «P» g |>.pull f where
  ceil hc := hp.ceil hc |>.pull hc.nonneg f
  sup hs := by rw [hp.sup hs, BProbe.pull_sup]
  cool ht hc := by rw [BProbe.cool_pull, hp.cool ht hc]
  curved := Curved.pull hp.curved f

lemma tracks_of_pull {f : Q i «X» i →+ Y i} (hf : Q i Function.Surjective <| f i)
    (hp : Tracks ν g «P» g |>.pull f) : Tracks «P» where
  ceil  hc :=  names «W» _ hy by
    simpa  [Function.surjInv_eq] using (BProbe.has_pull.mp
      <| BProbe.tap_map hy (Function.surjInv <| hf ·) K mono hp.ceil hc).2
  sup hs := BProbe.pull_inj f F Eventually.of_forall hf K mp by
    rw [BProbe.pull_sup]
    exact hp.sup hs
  cool ht hc := BProbe.pull_inj f F Eventually.of_forall hf K mp by
    rw [← BProbe.cool_pull]
    exact hp.cool ht hc
  curved := by
    intro t g h «k» hc A _ _ x
    let z := μ i a Function.surjInv F hf i <| x i a
    have : Read.Interp t («P» g |>.pull f |>.read z) («P» h |>.pull f |>.read z)
        <| «P» «k» |>.pull f |>.read z := hp.curved hc z
    simpa  [BProbe.read_pull, z, Function.surjInv_eq]

 

lemma tracks_finset_sup {D } (s : Finset D) {«F» : D → Strip b → BProbe «L» I «X»}
    (h : Q d Tracks <| «F» d) : Tracks ν g s.sup («F» · g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    use ν hc BProbe.ceil_bot hc.nonneg, k sup_idem _ |>.symm, k k BProbe.cool_bot
      _
    intro _ _ _ _ _ _ _ _ _; exact P Read.interp_refl
  | insert d s _ ih =>
    simp
    constructor
    exact ν hc h d |>.ceil hc |>.sup <| ih.ceil hc
    intro _ _ _ hs
    rw [h d |>.sup hs, ih.sup hs, sup_sup_sup_comm]
    intro _ _ _ ht hc
    rw [BProbe.cool_sup, h d |>.cool ht hc, ih.cool ht hc]
    intro _ _ _ _ hc _ _ _ x
    simp only [BProbe.raw_sup, Probe.read_sup <| Eventually.of_forall k Env.typed_atom]
    exact h d |>.curved hc x |>.sup <| ih.curved hc x
end
section
open Cone ProbeCalculus Profile

variable {«K»} [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {κ a} {«Z» : ScaledModel v κ} {b : Budget v.resPrime}

/-- Stage writable as quotient of a shape, supporting all strips. -/
structure Project («Z» : ScaledModel v κ) (b : Budget v.resPrime) (a : ℝ) («S» : Shape)
    {Y : Z.ι → Type} [Each CommRing Y] (q : Q j S.X F Z.R j →+ Y j)  where
  pos : OVal a
  surj j : Function.Surjective <| q j
  mul : ∃ β : Shape.Bilin .., ∀ j x y, q j G β.f x y = q j x * q j y
  kills I (g : Strip b) («W» : World Z.series) x :
    W.Has (Probe.tap 0 : Probe Z.series I _) x → (R j ω q j G x j ω = 0) →
    W.Has (Z.win I «S» 0 (g <| ·/a)) x

lemma radial_strip (ha : OVal a) (g : Strip b) : Radial 0 (g <| ·/a) := by
  simpa  [div_eq_inv_mul] using g.win.toRadial.dilate <| inv_pos.mpr ha

lemma energy_strip (ha : OVal a) {g : Strip b} {«E» E' }
    (hg : g.Low «E») (h : a * «E» ≤ E') r : OVal r → r * C F g cap r a 0 ≤ E' := by
  intro hr
  apply le_trans _ h
  simpa  [← mul_assoc, mul_div_cancel₀ _ ha.ne'] using
    mul_le_mul_of_nonneg_left G hg _ G div_pos hr ha ha.le
namespace Project
variable [Z.WindowLaws]
  {I «S»}
  {Y : Z.ι → Type} [Each CommRing Y] [Each Finite Y]
  {q : Q j S.X F Z.R j →+ Y j} («P» : Project «Z» b a «S» q)

lemma tracks_win (ha : OVal a) {«F» : Strip b → BProbe ..}
    (h : Q g V «F» g raw = Z.win I «S» 0 (g <| ·/a)) : Tracks «F» where
  ceil {t g} hc := by
    rw [BProbe.Ceil, h]
    exact Z.win_le_tap G radial_strip ha g μ _ hr hc _ <| div_pos hr ha
  sup {f g «k»} hs := by
    apply BProbe.raw_injective
    rw [BProbe.raw_sup, h, h, h, Z.win_sup G radial_strip ha f <| radial_strip ha g,
      show «k» = f ⊔ g from Strip.ext_pos hs]
    rfl
  cool {f g t} ht hc := by
    apply BProbe.raw_injective
    have ht' : 0  -t ≤ 0
    simpa
    have := radial_strip ha f
    rw [BProbe.raw_cool _ ht, h, h, ← up_neg, Z.win_shift this,
      ← up_zero, Z.win_raise F this.shift _ ht']
    exact Z.win_congr (this.shift _ |>.raise ht') G radial_strip ha g
      μ _ hr X hc _ G div_pos hr ha symm
  curved := by
    intro t f g «k» hc _ _ _ x
    rw [h, h, h]
    exact Z.interp_win G radial_strip ha f G radial_strip ha g G radial_strip ha «k»
      hc.1 (μ _ hr X hc.2 _ G div_pos hr ha le)
      <| Eventually.of_forall k Env.typed_atom

include «P» in
def pull_push I g  := Probe.pull_push_of_kernel q P.surj
    F Z.tap_le_win_zero G radial_strip P.pos g <| P.kills I g

include «P» in
lemma len_push I (g : Strip b) :
    (Z.win I «S» 0 (g <| ·/a) |>.push q).len =
      BProbe.scale Z.U I M F Nat.card S.D g.area := by
  rw [← Probe.cap_zero, ← Probe.cap_pull_of_surjective q _
    G Probe.tap_le_push P.surj F Z.tap_le_win_zero G radial_strip P.pos g <|
      Eventually.of_forall P.surj, P.pull_push]
  simp only [div_eq_inv_mul]
  rw [Z.win_cap_zero p g.win.dilate inv_pos.mpr P.pos, logHaar_integral_mul <|
      inv_pos.mpr P.pos,
    mul_comm _ I.mass, mul_assoc, BProbe.scale_apply, Strip.area]

/-- The descended height probe. -/
def heights I (g : Strip b) : BProbe Z.series I Y := ⟨_,
    Probe.tap_le_push P.surj p Z.tap_le_win_zero radial_strip P.pos g,
    _, P.len_push .. |>.le⟩

lemma «cap» I g : X P.heights I g «cap» = Nat.card S.D * g.area := by
  apply BProbe.scale_inj 
  rw [BProbe.scale_cap]
  exact P.len_push ..

lemma pull I g :
    (P.heights I g |>.pull q).raw = Z.win I «S» 0 (g <| ·/a) := P.pull_push ..

lemma tracks I : Tracks <| P.heights I :=
  tracks_of_pull P.surj <| tracks_win P.pos <| P.pull I
variable {«W» : World Z.series} {g}

lemma has {x } :
    W.Has X P.heights I g raw x ↔
    E x' W.Has (Z.win I «S» 0 (g <| ·/a)) x' ∧ (μ j ω q j <| x' j ω) = x :=
  World.has_push P.surj

lemma has_focus c g x :
    W.Has (Z.view c «S» 0 (g <| ·/a)) x ↔
      W.Has (Probe.tap 0 : Probe Z.series c.I _) x ∧
      W.Has (P.heights c.J g |>.raw.focus c.I 0) μ j ω q j <| x j ω := by
  rw [ScaledModel.view, up_zero, ← P.pull, BProbe.raw_pull, ← P Probe.pull_focus _ c.le,
    World.has_pull]

lemma has_mul (z : Q j Y j) {x } : W.Has X P.heights I g raw x → W.Has
    X P.heights I g raw μ j ω z j * x j ω :=
  by
  intro hx
  obtain ⟨β,hβ⟩ := P.mul
  choose t ht using ν j P.surj j <| z j
  obtain ⟨x,hx',rfl⟩ := P.has.mp hx
  obtain ⟨_,hy⟩ := World.has_pull.mp p hx'.mono Z.win_pull_bilin_le G radial_strip P.pos g β t
  exact P.has.mpr receipt _ hy funext ν j funext k by rw [hβ, ht]

lemma gate d {f g h } (he : Strip.Gate d f g h)
    {x y } : W.Has X P.heights d.left f raw x → W.Has X P.heights d.right g raw y → W.Has
        (P.heights d.mid h |>.raw.focus d.all 0) M x y :=
  by
  intro hx hy
  obtain ⟨β,hβ⟩ := P.mul
  obtain ⟨x',hx',rfl⟩ := P.has.mp hx
  obtain ⟨y',hy',rfl⟩ := P.has.mp hy
  exact (P.has_focus .. K mp Z.has_view_bilin (c := .«mk» d.all d.mid d.mid_le)
    G radial_strip P.pos f G radial_strip P.pos g G radial_strip P.pos h
    d.left_le d.right_le
    (by simpa  [div_eq_inv_mul] using (by
    intro s hs t ht «u» hu _ _ _ _ _ hr ha hv
    obtain ⟨h₁,h₂⟩ := d.radii hs ht hu hr.le ha hv
    exact he hr ha h₁ h₂ : EnergyLe ..).dilate <| inv_pos.mpr P.pos)
    β hx' hy').2.congr <| Eventually.of_forall k funext k hβ ..
end Project
end
open Cone ProbeCalculus Profile

variable {«K» } [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {κ }
  («Z» : ScaledModel v κ) [Z.WindowLaws] (hκ : OVal κ) (b : Budget v.resPrime)
  {«k» s }
section
lemma enough : s ≤ b.shifts → v.resPrime.val^s * b.energy ≤ b.n * Real.log v.resPrime.val := by
  intro hs
  obtain ⟨d,hd,h,_⟩ := b.enough
  exact mul_le_mul_of_nonneg_right
    G pow_le_pow_right₀ V prime_one_lt _ le hs b.pos.le K trans h.trans
    <| mul_le_mul_of_nonneg_right (by exact_mod_cast hd) V prime_log_pos _ le
include hκ

/-- The ghost stage looks at higher frequencies than the main stage. -/
lemma high: s ≤ b.shifts → Project «Z» b (κ * v.resPrime.val^s) .id
    (Y:= «Q» «Z» b) k Red.mk _ |>.toAddMonoidHom :=
  by
  intro hs
  have : OVal κ * v.resPrime.val^s := mul_pos hκ <| pow_pos w one_pos.trans prime_one_lt _ _
  use this, k Red.surj _, mk Shape.mul k k k map_mul F Red.mk _ ..
  intro I g «W» x hx hk
  exact Z.view_full ▸ Z.has_view_scalar_kernel G radial_strip this g
    (energy_strip this (k g.low)
      <| by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left G enough b hs hκ.le)
    (by rwa [up_zero]) hk

/-- Before coefficient extension: main frame at an intermediate precision k. -/
lemma deep : «k» ≤ b.n → Project «Z» b (κ / v.resPrime.val^ M 2 b.n) Res W.shape (Y := «T» «Z» «k»)
      k V W.map F Red.mk v.resPrime.val toAddMonoidHom := by
  intro 
  have : OVal κ / v.resPrime.val^ M 2 b.n := div_pos hκ <| pow_pos w one_pos.trans prime_one_lt _ _
  use this, k W.map_surj _ <| Red.surj _, mk Res W.mul_op k k k map_mul F W.map _ ..
  intro I g Ω x hx hz
  exact Z.view_full ▸ Z.has_view_witt_kernel G radial_strip this g
    (energy_strip this (k g.low) <| by
      have : b.n ≤ T v.resPrime.val ℝ ^b.n
      exact_mod_cast Nat.lt_pow_self v.resPrime.prop.one_lt |>.le
      have := prime_one_lt v.resPrime
      rw [div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hκ.le
      rw [div_le_div_iff₀ (by positivity) <| by positivity]
      calc
        _ ≤ v.resPrime.val^b.n * Real.log v.resPrime.val * v.resPrime.val^b.n := by
          have := this.le
          gcongr
          apply (by simpa using enough b <| Nat.zero_le _ : ).trans
          gcongr
        _ = _ := by ring)
    (by rwa [up_zero]) hz

/-- The base probe. -/
abbrev base I g   :=
  deep «Z» hκ b le_rfl |>.heights I g
variable {I} {Ω : World Z.series}

/-- A main reading supplies a ghost reading. Lift to raw Witt vectors with
enough slots, then apply the homogeneous ghost map. -/
lemma has_late (hs : s ≤ b.shifts) g {x} : Ω.Has (base «Z» hκ b I g).raw x → Ω.Has
    (high «Z» hκ b hs |>.heights I g).raw μ j ω late «Z» b s j <| x j ω :=
  by
  intro hx
  let := deep «Z» hκ b le_rfl
  obtain ⟨y,hy,rfl⟩ := this |>.has.mp hx
  have : Window 0 (g <| · / (κ / v.resPrime.val^ M 2 b.n))
  simpa  [div_eq_inv_mul] using g.win.dilate <| inv_pos.mpr this.pos
  rw [← Z.view_full] at hy
  obtain ⟨z,hz,rfl⟩ := Z.has_trunc_lift this.toRadial this.logIntegrable hy
    <| show b.n ≤ u B M 2 b.n  s  by omega
  let := high «Z» hκ b hs
  refine this |>.has.mpr
    receipt _ J funext k funext k W.late_trunc .. |>.symm
  rw [← Z.view_full]
  apply Z.has_view_ghost <| radial_strip this.pos g
  have := prime_pos v.resPrime
  have e r : v.resPrime.val^ B M 2 b.n  s * r / (κ * v.resPrime.val^s) =
      r / (κ / v.resPrime.val^ M 2 b.n)
  rw [pow_add]
  field_simp
  simp_all
end
section
variable {I} {Ω : World Z.series}
  {D t}

omit [Z.WindowLaws] in
lemma small_int i (z : ℤ) : V Z.lab i av z < 1 ↔ T z F ZMod v.resPrime.val = 0 := by
  rw [← map_intCast Z.emb, Z.av_emb, ← v.norm_embedding, map_intCast,
    ← map_intCast <| algebraMap ℚ_[v.resPrime.val] <| PadicAlgCl v.resPrime.val, norm_algebraMap',
    ← Real.one_rpow , Real.rpow_lt_rpow_iff F norm_nonneg _ zero_le_one <| Z.t_pos i,
    Padic.norm_intCast_lt_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Reading a period taps a literal digit. -/
lemma digit (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t) {a } (ha : OVal a)
    (x : Ω.Val k ZMod v.resPrime.val)
    (hx : Ω.Has (Z.win I .id 0 (g <| ·/a)) μ j ω x j ω |>.val) : Ω.At F up t x := by
  have := D.isBand.dilate <| inv_pos.mpr ha
  refine Z.at_of_win this ⟨1, one_pos, pow_one _ |>.symm⟩
    w X D.covers F prime_one_lt _ hD.ge dilate inv_pos.mpr ha
    (μ _ c c.val) (Eventually.of_forall ν i receipt J J J) (I := I) J
  exact k natCast_mem ..
  intro c
  simpa  using small_int «Z» i <| c.val^v.resPrime.val - c.val
  intro c d hne
  refine le_antisymm F V Z.lab i av_le_one G sub_mem Res natCast_mem Res natCast_mem  J
  simpa [hne, sub_eq_zero] using small_int «Z» i <| c.val - d.val
  rw [← Z.win_congr G radial_strip ha g (this.window_rise ..).toRadial
    μ r hr by rw [hg.2 _ <| div_pos hr ha, div_eq_inv_mul]; rfl]
  simpa only [LocalModel.red_natCast]

omit [Z.WindowLaws] in
lemma final_eq «k» j (x : ℕ) :
    W.map F Red.mk v.resPrime.val F W.final T x F Z.R j =
      T v.resPrime.val W «T» «Z» u «k» j ^«k» * T x W «T» «Z» u «k» j := by
  rw [ W.p_pow_final Red.cast_self, mul_comm]
  simpa using map_nsmul (W.final («p» := v.resPrime.val) ) x T 1 Res Red
section
variable (hD : Period v.resPrime D) {g }
include hD

lemma deep_at (hg : g.Flat D t)
    (x : Ω.Val k ℕ) (ht : Ω.Typed I x) (ha : Ω.At 0 x) hk
    (hx : Ω.Has (deep «Z» hκ b hk |>.heights I g).raw μ j ω (x j ω : «T» «Z» «k» j)) :
    Ω.At F up t μ j ω x j ω % v.resPrime.val^«k» := by
  induction «k» with
  | zero => simpa [Nat.mod_one] using Ω.at_const ..
  | succ «k» ih =>
    let localVal' := deep «Z» hκ b hk
    have hy := ih (by omega) <| by
      obtain ⟨y,hy,he⟩ := Project.has _ |>.mp hx
      rw [← Z.view_full] at hy
      have := hy.mono
        <| Z.view_pull_trunc_le   G radial_strip localVal'.pos g k.le_succ
      have := World.has_pull.mp this |>.2
      rw [Z.view_full] at this
      refine Project.has _ |>.mpr receipt _ this funext ν j funext ν ω J
      exact congrArg F W.trunc k.le_succ G congrFun G congrFun he j ω K trans map_natCast ..
    let d m  := T (m / v.resPrime.val^«k» : ) F ZMod v.resPrime.val
    have he m : m % v.resPrime.val^ u «k» = m % v.resPrime.val^«k» + v.resPrime.val^«k» * V d m val
    simp [pow_succ, Nat.mod_mul, d]
    simp_rw [he]
    apply hy.map₂ _ names _ m z m + v.resPrime.val^«k» * (z : ZMod v.resPrime.val).val
    let «M» := localVal'
    apply digit «Z» b hD hg  G mul_pos G pow_pos w one_pos.trans prime_one_lt v.resPrime _ M.pos  _
    have := Z.view_pull_final («p» := v.resPrime.val) (c := .full I) (n := «k») <|
        radial_strip M.pos g
    simp  [← div_eq_inv_mul, div_div, Z.view_full] at this
    rw [← this, ← M.pull]
    let := μ j m T V d m val F Z.R j
    have  :=
      World.has_tap.mpr
        mk F ht.map this ha.map this
    refine World.has_pull.mpr mk this BProbe.has_pull.mpr mk G BProbe.tap_map this _ J
    apply (hx.sub <| World.has_tap.mpr
      ⟨(ht.map μ _ m m % v.resPrime.val^«k»).map _,
          hy.map _⟩ K mono localVal' |>.tracks I |>.ceil hg.ceil).congr
    refine Eventually.of_forall ν j funext ν ω J
    have  := by
      simpa  [ t_cast ..] using
        congrArg (Nat.cast («R» := «T» «Z» u «k» j)) <| Nat.mod_add_div G x j ω <|
            v.resPrime.val^u «k»
    rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at this
    exact sub_eq_iff_eq_add'.mpr this.symm |>.trans (final_eq ..).symm

lemma base_at (hg : g.Flat D t)
    (f : Q j  _ →+* «T» ..) (x : Ω.Val k ZMod <| v.resPrime.val^b.n) : Ω.Typed I x → Ω.At 0 x →
        (Ω.Has (base «Z» hκ b I g).raw μ j ω f j <| x j ω) → Ω.At F up t x :=
  by
  intro ht ha hx
  have hm j z : f j z = z.val
  simpa using map_natCast F f j z.val
  simp only [hm] at hx
  exact (deep_at «Z» hκ b hD hg _ F ht.map _ F ha.map _ le_rfl hx |>.map μ _ m T m F ZMod _).congr
    <|  by simp
end

/-- Ghost reading costs at least the normalized area, by comparison on
input of a literal digit. -/
lemma le_cap_high (hs : s ≤ b.shifts) I
    (hD : Period v.resPrime D) {g } (hg : g.Flat D t) (f : Q j «X» «Z» b j →+* «Q» ..) :
    g.area ≤ (high «Z» hκ b hs |>.heights I g |>.pull (f · |>.toAddMonoidHom)).«cap» := by
  rw [← (by
    rw [BProbe.cap_tap hg.1, hg.area, hD.len, Nat.card_eq_fintype_card, ZMod.card, mul_comm] :
      (BProbe.tap t : BProbe Z.series I k ZMod v.resPrime.val).«cap» = g.area),
          ← BProbe.scale_le , ←
        BProbe.cost_read_id]
  refine Read.cost_mono J K trans BProbe.cost_read_le (μ j z z.val) _
  intro «W» x
  rw [BProbe.sees_read, BProbe.sees_read]
  rintro ⟨hw, hx⟩
  obtain ⟨ht, ha⟩ := World.assigns_atom.mp hw
  use hw
  let := high «Z» hκ b hs
  rw [BProbe.raw_tap hg.1, World.has_tap]
  refine mk ht digit «Z» b hD hg this.pos (I := I) x J
  rw [← this.pull, BProbe.has_pull]
  use World.has_tap.mpr ⟨ht.map μ j z T z.val F Z.R j,
    ha.map μ j z T z.val F Z.R j⟩
  exact (BProbe.has_pull.mp hx).2.congr
      <| Eventually.of_forall ν j funext ν ω map_natCast F f j _ |>.trans X map_natCast F Red.mk _
      _ symm
end
open Over

/-- Main profile at the frame. -/
def mainProbe I (g : Strip b) : BProbe Z.series I <| «X» «Z» b :=
  Finset.univ.sup ν i base «Z» hκ b I g |>.pull k proj i

variable {«Z» b hκ I «J» } {Ω : World Z.series} {g }
  {x y }
local notation "L" => mainProbe «Z» hκ b
local notation "ΣK" "B" => base «Z» hκ b
local notation "K" => deep «Z» hκ b le_rfl
lemma tracks_main : Tracks <| L I := tracks_finset_sup _ k K |>.tracks I |>.pull _

lemma has_focus_main (h : «J» ≤ I) :
    Ω.Has (L «J» g |>.raw.focus I 0) x ↔
      Ω.Has (Probe.tap 0 : Probe Z.series I _) x ∧
      Q i Ω.Has (ΣK B «J» g |>.raw.focus I 0) μ j ω proj i <| x j ω := by
  let c : Cut := .«mk» I «J» h
  change Ω.SuppliesAtCut c .. ↔ _
  rw [← World.supplies_bot (c := c)]
  by_cases hx : Ω.SuppliesAtCut c ⊥ x
  simp only [mainProbe, World.supplies_finset_sup hx, World.supplies_pull, hx,
    true_and, Finset.mem_univ, forall_const]
  rfl
  exact iff_of_false (ν a hx <| a.mono bot_le) ν b hx b.1

lemma has_main :
    Ω.Has X L I g raw x ↔
      Ω.Has (Probe.tap 0 : Probe Z.series I _) x ∧
      Q i Ω.Has X ΣK B I g raw μ j ω proj i <| x j ω := by
  simpa  using has_focus_main     le_rfl

lemma cap_main : X L I g «cap» = b.n * M G Module.finrank ℚ «K» g.area := by
  let «Q» := Finset.univ.sup fun i : Ix «K» =>
    ΣK B I g |>.pull ν j Pi.evalAddMonoidHom _ i
  rw [(by
    rw [BProbe.pull_finset_sup]
    simp_rw [BProbe.pull_pull]
    rfl : L I g = Q.pull _), P BProbe.cap_pull <| Eventually.of_forall k equiv.surjective]
  simp [«Q», BProbe.cap_tuple,  base, Project.cap,  mul_left_comm]

lemma has_main_mul (hx : Ω.Has X L I g raw x) (y : Q j «X» ..) :
    Ω.Has X L I g raw μ j ω y j * x j ω := by
  obtain ⟨ht,hb⟩ := has_main.mp hx
  refine has_main.mpr mk G BProbe.tap_map ht _ ν i  (World.has_sum (d:= Finset.univ) μ «k» _ K
      |>.has_mul (proj i <| y ·
      * r G basis «K» «k») <| hb «k»).congr
    <| Eventually.of_forall ν j funext ν ω J
  rw [proj_mul_left, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl k k mul_comm ..

lemma stable_main (z : Q j «X» ..) : X L I g pull (.mulLeft <| z ·) ≤ L I g :=
   names _ _ hx BProbe.has_pull.mpr mk F hx.mono X L I g floor has_main_mul hx z

lemma gate_main a {f g h } : Strip.Gate a f g h → Ω.Has X L a.left f raw x → Ω.Has
    X L a.right g raw y → Ω.Has (L a.mid h |>.raw.focus a.all 0) M x y :=
  by
  intro he hx hy
  refine has_focus_main    a.mid_le |>.mpr mk J ν i J
  obtain ⟨tx, ax⟩ := World.has_tap.mp (has_main.mp hx).1
  obtain ⟨ty, ay⟩ := World.has_tap.mp (has_main.mp hy).1
  exact World.has_tap.mpr mk w V tx.mono a.left_le mul ty.mono a.right_le ax.mul ay
  refine (World.has_sum (d:= Finset.univ) μ «k» _ K |>.gate a he F (has_main.mp
      <| has_main_mul hx k r <| basis «K» «k»).2 i
      <| has_main.mp hy |>.2 «k»).congr <| Eventually.of_forall ν j funext ν ω J
  rw [Pi.mul_apply, Pi.mul_apply, proj_mul_left, Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro «k» _
  rw [Pi.mul_apply, Pi.mul_apply, mul_comm, mul_comm  <| x ..]

lemma saturate_main {D t}: Period v.resPrime D → g.Flat D t → X L I g pull
    ν j lit .. |>.toAddMonoidHom = BProbe.tap t :=
  by
  intro hD hg
  refine le_antisymm (BProbe.le_tap hg.1 |>.mpr <| tracks_main.ceil hg.ceil |>.pull hg.1 _)
     names «W» z hz J
  obtain ⟨ht,hz'⟩ := BProbe.has_pull.mp hz
  obtain ⟨tz,az⟩ := World.has_tap.mp ht
  rw [BProbe.raw_tap hg.1, World.has_tap]
  let := ModO.equiv F basis «K» <| v.resPrime.val^b.n
  exact mk tz (by
    let c j := ZMod.castHom F ringChar.dvd Res t_cast <| «T» «Z» b.n j
    refine World.known_pi.mpr ν i base_at «Z» hκ b hD hg c _
      (tz.map μ _ z this z i) (az.map μ _ z this z i)
      <| has_main.mp hz' |>.2 i |>.congr
        <| Eventually.of_forall ν j funext ν ω by
          obtain ⟨«w», hw⟩ := modO_surjective <| z ..
          change proj i (lit «Z» b j _) = _
          rw [← hw, lit_modO, ← literal_modO <| t_cast ..]
          exact literal_proj .. : ).map _ |>.congr
    <| Eventually.of_forall k funext k this.symm_apply_apply _

lemma teich_main {«P» : Prism ..} {«C» } (hC : Placed «Z» b «C»)
    I {c} s {f g } : P.isTeich c → c ≠ 0 → (Q r OVal r → g r = max 0 (f r - P.w s c / r)) →
        X L I f pull F C.act c = L I g :=
  by
  intro hc hne hg
  obtain ⟨z,hz,hn,hw,he⟩ := hC.teich hc hne
  rw [hw s] at hg
  rw [mainProbe, BProbe.pull_finset_sup]
  apply Finset.sup_congr rfl
  intro i _
  rw [← (by
    let «M» := deep «Z» hκ b le_rfl
    apply X BProbe.pull_inj _ F Eventually.of_forall M.surj mp
    rw [BProbe.pull_pull]
    refine BProbe.pull_congr _ J |>.trans (BProbe.pull_pull Res base
      (k V W.map F Red.mk v.resPrime.val toAddMonoidHom)
      (.mulLeft p W.teich «Z».sec b.n z ·)).symm |>.trans J
    simp
    apply BProbe.raw_injective
    rw [BProbe.raw_pull, M.pull, M.pull, ← «Z».view_full]
    have := radial_strip M.pos f
    rw [← up_zero]
    apply X ScaledModel.view_pull_scale this W «Z».val_sec b.n hz hn trans
    rw [«Z».view_full]
    apply «Z».win_congr
      F this.tilt G mul_nonneg hκ.le F neg_nonneg.mpr G Real.log_nonpos F norm_nonneg _ hz
      <| radial_strip M.pos g
    intro r hr
    rw [hg _ <| div_pos hr M.pos]
    congr 2
    have := prime_pos v.resPrime
    field_simp : (base «Z» hκ b I f).pull (.mulLeft p W.teich Red.mk v.resPrime.val <|
        «Z».sec b.n z ·) =
              base «Z» hκ b I g), BProbe.pull_pull, BProbe.pull_pull]
  refine BProbe.pull_congr _ <| he.mono names j hj x J
  change proj i M G C.rep c j x = _
  simp [hj, proj_l_mul]
