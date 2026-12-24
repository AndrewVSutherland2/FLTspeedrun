import OAI.M237
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic
noncomputable section
section
open Classical Topology RealInnerProductSpace

-- From OAI/NumberTheory/Transcendence/Tensor/Price/Width.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Tensor/Flat/Upgrade.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# The diagonal mask

To add one point `c` to a shared label, at the same time we want to
extract an independent wire between `a` and `b` (two existing points).
Think of the mask as having five ports: at `a` an old label value
and a wire endpoint, similarly at `b`, at `c` the new label value.

When the two old labels agree, it tests that the new one also agrees,
and that wire endpoints agree. We allow arbitrary Boolean values of
the mask otherwise.

Use the same linear and quadratic constraints as the triangle bound
in `Tensor.Price.Width`, now as a single zero-sum test on three
codewords.
Over any field of characteristic zero a cyclic zero-sum test on `n`
values costs at most `3*n` pure terms by interpolation. Apply this
separately in each coordinate. The extra constant per digit is absorbed
by taking wide digits, so the asymptotic cost remains the triangle bound.
-/

/-!
# Mean width from the monotonicity of the price discrepancy

Attach a cap and extract a wire, keeping track of the change in price.
For a tight price, the overhead minus the width cannot increase along
a chain of caps. Adding points in order of increasing norm gives an
upper bound. For the reverse bound, add distant antipodes and drop all
the original sites. The surviving wire has almost the full width.
-/

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# One code for triangles and cap masks

Encode labels by integer vectors, using a linear and a quadratic
constraint. The quadratic constraint forces a squared norm to vanish.
The cost per label of the two constraints together is asymptotically
one label.

The same code does two jobs. At three sites, each holding a pair of
labels, compare one codeword along each side of the triangle. The three
edge equalities force agreement on both labels, yielding the bound by
half the perimeter. In `Tensor.Flat.Mask` we instead test a single sum
of three codewords to add a new site and extract an independent wire.
-/

abbrev _root_.Nat.codeVec «k» m := Fin «k» → Fin m

abbrev _root_.Nat.Group' «k» m := («k».Fin → ZMod M 4 m) × ZMod u («k» * m ^ 2)

/-- Each cyclic zero-sum test on `n` values uses at most `3*n` interpolation terms. -/
abbrev _root_.Nat.Terms «k» m := («k».Fin → Fin M 3 M 4 m) × Fin M 3 u («k» * m ^ 2)

variable {«k» m}
def _root_.Nat.codeVec.codeEntry : «k».codeVec m → Fin «k» → ℤ := μ x i x i

def _root_.Nat.codeVec.left (h «u» : «k».codeVec m) : Nat.Group' «k» m :=
  (ν i ↑(-h.codeEntry i - «u».codeEntry i),
    ↑(S i (-h.codeEntry i ^ 2 - 2 * h.codeEntry i * «u».codeEntry i) : ))

def _root_.Nat.codeVec.right (h v : «k».codeVec m) : Nat.Group' «k» m := (ν i ↑ F v.codeEntry i, ↑S
    i 2 * h.codeEntry
    i * v.codeEntry i)

def _root_.Nat.codeVec.codeTop : «k».codeVec m → Nat.Group' «k» m := ν g (ν i ↑ F g.codeEntry i, ↑S
    i g.codeEntry i ^ 2)

lemma _root_.Nat.codeVec.codeDiag (h «u» v g : Nat.codeVec «k» m) : h.left «u» + h.right v +
    g.codeTop = 0 ↔ g = h ∧ «u» = v := by
  rw [Nat.codeVec.left, Nat.codeVec.right, Nat.codeVec.codeTop, Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    funext_iff, Pi.add_apply, Pi.zero_apply, ← Int.cast_add,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.sum_add_distrib]
  constructor
  · intro mk lin quad
    have e i : -Nat.codeVec.codeEntry .. - Nat.codeVec.codeEntry .. + Nat.codeVec.codeEntry .. +
        Nat.codeVec.codeEntry .. = 0
    apply abs_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_nonneg_of_lt eK abs_nonneg _ <| dvd_abs .. K mpr lin i
    grind [ Nat.codeVec.codeEntry]
    have eq i : -h.codeEntry i ^ 2 - 2 * h.codeEntry i * «u».codeEntry i +
        2 * h.codeEntry i * v.codeEntry i + g.codeEntry i ^ 2 = (g.codeEntry i - h.codeEntry i) ^ 2
    grind
    simp  [eq] at quad
    have  := by
      apply P Int.eq_zero_of_dvd_of_nonneg_of_lt quad
      positivity
      have b i : (g.codeEntry i - h.codeEntry i) ^ 2 ≤ m ^ 2
      rw [← sq_abs]
      apply pow_le_pow_left₀ <| abs_nonneg _
      grind [ Nat.codeVec.codeEntry]
      apply (Finset.sum_le_sum Local i b i).trans_lt
      simp
    rw [Finset.sum_eq_zero_iff_of_nonneg cap sq_nonneg _] at this
    constructor <;> intro i
    all_goals
      have := sq_eq_zero_iff.mp <| this _ <| Finset.mem_univ i
      grind [Nat.codeVec.codeEntry]
  intro mk h1 h2
  simp [funext h1, funext h2]

/-- Split the block length as `k * d`. First choose enough digits `k`
to amortize the quadratic constraint. Then enlarge each digit by taking
`d` copies of the original alphabet, absorbing the fixed overhead. -/
lemma _root_.LT.lt.efficient I [Finite I] [Nonempty I] {«w» ε
    } : Z «w» → OVal ε → ∃ n «k» m , OVal n ∧ OVal m
    ∧ Nonempty ((Fin n → I) ≃ «k».codeVec m) ∧
      «w» * bits G Nat.Terms «k» m ≤ B M «w» F bits I ε * n := by
  intro hw he
  let := Fintype.ofFinite I
  have := Tensor.bits_nonneg I
  let mk «k» hk := exists_nat_gt <| 2 * «w» * bits I / ε
  have  := Nat.cast_pos.mp p hk.lt_of_le_of_lt by positivity
  have hr  := sub_pos.mpr F he.div_lt_iff₀.mp hk
  obtain ⟨d,hd⟩:= exists_nat_gt <| «w» * _ / C M «k» ε M M 2 «w» F bits I
  let := Fintype.card I ^ u d
  refine ⟨u d*«k»,«k»,this,by positivity,Fintype.card_pos.pow_pos _,⟨Fintype.equivOfCardEq J⟩,J⟩
  simp [ this, pow_mul]
  apply X mul_le_mul_of_nonneg_left (by
    have : 1 ≤ T this ℝ
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| NeZero.ne this
    simp [Tensor.bits_eq]
    rw [← show ↑ B «k» 2 = T «k» ℝ + 2 by simp, ← Real.logb_pow]
    push_cast
    rw [← Real.logb_mul (by positivity) <| by positivity]
    apply Real.logb_le_logb_of_le
    norm_num
    positivity
    rw [mul_pow]
    apply le_trans <| mul_le_mul_of_nonneg_left G mul_le_mul_of_nonneg_left G add_le_add_right
        (this.one_le_pow₀ (n := 2)) _ (by positivity) <| by positivity
    exact show T 12 ℝ ^ «k» = 3 ^ «k» * 4 ^ «k» by rw [← mul_pow]; norm_num ▸ le_of_eq
        (by ring): bits
 .. ≤
      Real.logb 2 (12 ^ «k» * 3 * u «k») + B «k» 2 * Real.logb 2 this) hw trans
  rw [(by grind [Real.logb_pow, Tensor.bits_eq] : Real.logb 2 this = u d * bits I)]
  push_cast
  linarith  [hr.div_lt_iff₀.mp hd]

/-- A Boolean mask priced at `p` when applied in any ambient format. -/
structure _root_.Plane.Mask a b c I «p» where
  test : I → I → I → I → I → Prop
  diag h «u» v g : test h «u» h v g ↔ g = h ∧ «u» = v
  bound {«K» : Type} [Field «K»] [CharZero «K»] {«X» } [Finite «X»] [Nonempty «X»]
    {L } {h₁ «u» h₂ v g : «X» → I}
      : L.At a h₁ → L.At a «u» → L.At b h₂ → L.At b v → L.At c g → Layout.ProfileBound («K» :=
          «K») L
          (ν x if test F h₁ x F «u» x F h₂ x F v x <| g x then 1 else 0) «p»

/-- The new label and the independent wire. -/
abbrev _root_.Plane.capOutput s a b I := Finset.sh s I K prod Layout.wire a b I

/-- A cap pays for the price increase together with an extracted wire. -/
def _root_.Function.Pays I  (q : Finset Plane → ℝ)  :=
  ∀ ⦃s t a b c⦄, s.Step t a b c → ∀ ⦃n ⦄ ⦃r⦄, Plane.Mask a b c (Fin n → I) r →
    (q t + Dist.dist a b * bits I) * n ≤ q s * n + r

variable {s : Finset Plane}
set_option maxHeartbeats 400000 in
lemma _root_.Function.Pays.insert_le {I} [Finite I] [Nonempty I] {q} (h : Function.Pays I q) {z } :
    s.Nonempty → (J Local v s ‖v‖ ≤
    ‖z‖) → q
    G Insert.insert z s - Finset.flatWidth G Insert.insert z s * bits I ≤ q s - s.flatWidth * bits
        I :=
  by
  intro hs hm
  let cost s := q s - s.flatWidth * bits I
  have dec : ∀ ⦃s t a b c⦄, Finset.Step s t a b c → cost t ≤ cost s
  intro _ _ a b c step
  have pos : Z perim3 a b c
  unfold perim3
  positivity
  refine le_of_forall_pos_le_add μ ε he J
  obtain ⟨n,«k»,m,hn,hm,⟨e⟩,hp⟩ := he.efficient I pos
  let : NeZero m := .«mk» hm.ne'
  let msk : Plane.Mask a b c (Fin n → I) <| (perim3 a b c * bits I + ε) * n
  refine ⟨fun h «u» h' v g => Nat.codeVec.left F e h F e «u» + Nat.codeVec.right F e
      h'
      F e v + Nat.codeVec.codeTop F e g = 0,
      by
        simp [Nat.codeVec.codeDiag],
      J⟩
  intro «K» _ _ «X» _ _ L h «u» h' v g hh hu hh' hv hg «W» «P» hw
  refine le_trans J <| WithBot.coe_le_coe.mpr F hp.mul_le_mul_of_nonneg_right Flat.log_two.le
  let f x := Nat.codeVec.left w e h x w e «u» x
  let g' x := Nat.codeVec.right w e h' x w e v x
  let h' x := Nat.codeVec.codeTop w e g x
  obtain ⟨ha,hb,hc⟩ : L.At a f ∧ L.At b g' ∧ L.At c h'
  grind [Layout.At]
  let := «k».Group' m
  let «M» := Layout.triple a b c this
  obtain ⟨U,«V»,«R»,e⟩ : ∃ U «V» «W» : «k».Terms m → «k».Group' m → «K», ∀ a b c,
    (if a + b + c = 0 then 1 else 0) = S i U i a * «V» i b * «W» i c
  have cyc n [NeZero n] :
    ∃ «u» v «w» : Fin M 3 n → n.ZMod → «K», ∀ a b c,
      (if a + b + c = 0 then 1 else 0) = S i «u» i a * v i b * «w» i c
  let : Fin M 3 n → «K» := ν i i.val
  let mk q hq:= Matrix.vecMul_surjective_iff_isUnit.mpr T w V Matrix.isUnit_iff_isUnit_det _ mpr
      isUnit_iff_ne_zero.mpr w Matrix.det_vandermonde_ne_zero_iff.mpr Nat.cast_injective.comp
      Fin.val_injective w IsUnit Matrix.vandermonde this ν j if T j.val n.ZMod = 0 then 1 else 0
  use μ i a q i * this i ^ a.val, μ i b this i ^ b.val, μ i c this i ^ c.val
  intro a b c
  let j : Fin <| 3*n
  use a.val + b.val + c.val
  grind
  simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, j, pow_add, mul_assoc] using
      V hq.congrFun j symm
  let mk «u» receipt v «w» e := cyc <| 4*m
  let mk x receipt y z r := cyc <| «k»*m^2+1
  let comb (f : _ → _ → «K») (g : _ → _ → «K») (i : «k».Terms m) (a : this) := (∏ j, f F i.1 j F a.1
      j) * g i.2 a.2
  use comb «u» x, comb v y, comb «w» z
  unfold comb
  intro a b c
  trans (∏ j,
      if a.1 j + b.1 j + c.1 j = 0 then T 1 «K» else 0) * if a.2 + b.2 + c.2 = 0 then 1 else 0
  simp [Prod.ext_iff, funext_iff, Finset.prod_boole, ite_mul, ite_and] <;> grind
  simp_rw [e, r]
  rw [Fintype.prod_sum, Finset.sum_mul, Fintype.sum_prod_type]
  apply rfl.sum_congr
  intro
  simp [Finset.mul_sum, Finset.prod_mul_distrib]
  ring
  let t i (x : this × this × this) := U i x.1 * «V» i x.2.1 * «R» i x.2.2
  have ht i : P.val «M» F t i ≤ 0
  have h₁ : M.At a ν x U i x.1 := J P r congrArg _ <| r.1 rfl
  have h₂ : M.At b ν x «V» i x.2.1 := J P r congrArg _ <| r.2.1 rfl
  have : M.At c ν x «R» i x.2.2 := J P r congrArg _ <| r.2.2 rfl
  exact P.val_one «M» ▸ P.val_le_of_pull_mul M.local_id F V h₁.pure.mul h₂.pure mul this.pure (k
      ExtendedRiemannHypothesis.trivAV_le_one _) k one_mul _ |>.symm
  have := P.val_sum_le (by simp) (by
     intro x hx
     simp [«M», Layout.triple] at *
     grind [Layout.supp_prod, Layout.supp_atom] : M.supp ⊆ ({a,b,c} : Finset Plane)) ht
  rw [zero_add] at this
  refine P.val_le_of_pull w ha.local_atom.prod hb.local_atom.prod hc.local_atom («T» := S i t i)
    J |>.trans J
  intro x
  simp
  convert! e (f x) (g' x) (h' x) using 1
  congr
  rw [mul_assoc, Flat.bits_log, Nat.card_eq_fintype_card]
  refine this.trans <| WithBot.coe_le_coe.mpr
    <| mul_le_mul_of_nonneg_right J <| Real.log_natCast_nonneg _
  let sites : Finset Plane := {a,b,c}
  refine le_of_forall_pos_le_add μ ε he J
  let receipt n «k» receipt m hn receipt hm ⟨e⟩ hp := he.efficient Bool pos
  let : NeZero m := .«mk» hm.ne'
  have H : «W» sites * bits F «k».codeVec m ≤ perim3 a b c * bits G Nat.Group' «k» m
  let a : sites := mk a by grind
  let b : sites := mk b by grind
  let c : sites := mk c by grind
  have cover «u» : «u» = a ∨ «u» = b ∨ «u» = c
  grind
  let «X» := «k».codeVec m × «k».codeVec m
  let := «k».Group' m
  let A (x : «X») := Nat.codeVec.left x.1 x.2
  let «B» (x : «X») := Nat.codeVec.right x.1 x.2
  let «C» (x : «X») := x.1.codeTop
  have := P.val_le_of_pull («T» := Function.tensorTmul G wire this «K» <| Function.tensorTmul G wire
      this «K» <| wire this «K»)
      (U := Function.tensorShared sites «X» «K») (by
        intro
        simp_all : Finset.sh .. |>.«Local» (Layout.wire a.val b.val
        this |>.prod
      <| Layout.wire b.val c.val this |>.prod <| Layout.wire c.val a.val this)
      ν x ((A <| x a, A <| x b), («B» <| x b, «B» <| x c), «C» <| x c, «C» <| x a)) <| by
    intro x
    simp only [Function.tensorShared, Tensor.tmul_apply, wire, ite_mul, one_mul,
        MulZeroClass.zero_mul, ← ite_and]
    congr
    apply propext
    constructor
    grind
    intro receipt ab bc ca
    have d i j l := (x i).1.codeDiag J receipt x i J receipt x j J mk x l
    have e := d c c a
    have f := d a c b
    have g := d a b a
    have h i := (d i i i).mpr ⟨rfl,rfl⟩
    clear * - ab bc ca e f g h cover
    unfold A «B» «C» at *
    grind
  rw [«P».val_sh mk _ a.property] at this
  simp only [P.val_tmul, P.val_wire, ← WithBot.coe_add, WithBot.coe_le_coe, ← Flat.bits_log, ←
      mul_assoc] at this
  rw [hw, hw, hw, ← add_mul, ← add_mul, Flat.log_two.mul_le_mul_iff_left₀, Tensor.bits_prod] at this
  unfold perim3
  grind
  have := H R mul_le_mul_of_nonneg_left (by
      rw [Tensor.bits_eq, Tensor.bits_eq]
      apply Real.logb_le_logb_of_le (by norm_num) <| by positivity
      simp only [ Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact Nat.cast_le.mpr <| Nat.mul_le_mul G Nat.pow_le_pow_left (by omega) _ <| by omega :
          bits G Nat.Group' «k» m ≤ bits ..) pos R hp
  rwa [← e.bits_congr, Tensor.bits_fun, Nat.card_fin, Tensor.bits_bool, mul_one, mul_one,
    mul_le_mul_iff_left₀ <| Nat.cast_pos.mpr hn] at this
  have := h step msk
  rw [← add_mul, mul_le_mul_iff_left₀ <| Nat.cast_pos.mpr hn] at this
  unfold cost
  linear_combination this - bits I * step.exact_gain
  by_cases hz : z ∈ s
  simp_all
  obtain ⟨«k»,hk,e⟩ : ∃ «k» : Finset.Frame s, k.start < 0 ∧ k.x 0 = z
  let h v := ⟪v-z, z⟫
  let j v := ⟪v-z, Plane.orth z⟫
  have hn v hv  : h v < 0
  have : v-z ≠ 0 := (hz <| sub_eq_zero.mp · ▸ hv)
  have : OVal ‖v-z‖^2
  positivity
  unfold h
  rw [inner_sub_left, real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real] at this
  nlinarith [hm _ hv, norm_nonneg v]
  let receipt «u» hu hslope := Finset.exists_min_image s (ν v j v / -h v) hs
  let m := j «u» / -h «u»
  let y v := j v - m * -h v
  let receipt a ha ha' := Finset.exists_max_image (s.filter (y · = 0)) h
    mk «u» by grind
  obtain ⟨has,hya⟩ := Finset.mem_filter.mp ha
  have : z ≠ 0
  rintro rfl
  simpa [h] using hn a has
  let x t := J C t F h a • C a z + z
  use ⟨h, y, J, x, J, J, h a, J, J, J⟩, hn a has
  simp [x]
  intro g
  use (⟪z, g⟫ - m * ⟪Plane.orth z, g⟫) / ‖z‖^2, ⟪Plane.orth z, g⟫ / ‖z‖^2, ⟪z, g⟫
  intro v
  field_simp
  rw [← real_inner_self_eq_norm_sq]
  simp only [h,y,j,PiLp.inner_apply, Plane.orth]
  simp
  ring
  all_goals try (simp [y, j, h, x, real_inner_smul_left] at hya ⊢; grind)
  simpa [x, hn a has |>.ne]
  exact μ v hv sub_nonneg.mpr <| V le_div_iff₀ (by simp_all) mp <| hslope _ hv
  simp_all
  have jump {t «u» } (ht : k.start ≤ t) (hu : t ≤ «u»)
    {b}: b ∈ s → t ∈ k.win b → «u» ∈ k.win b →
        Finset.Step F k.stage t F k.stage «u» F k.x t b F k.x «u»
  intro hb htb hub
  use Finset.mem_insert_self .., hb.mem_insert_of_mem, Finset.insert_nonempty ..,
    Finset.insert_subset_insert _ Res Finset.subset_insert
  rw [← Plane.width_triangle, ← Plane.width_pair]
  simp only [Flat.Cap.width_eq, ← mul_sub, ← MeasureTheory.integral_sub eK Finset.capIntegrable <|
      Finset.capIntegrable _]
  refine congrArg _ <| MeasureTheory.integral_congr_ae <| .of_forall ν g J
  unfold Finset.Frame.stage
  have auxLemma {x } hx : ⟪x, g⟫ ≤ Plane.capSupport s g
  rw [Plane.capSupport, dite_eq_left _]
  exact Finset.le_sup' (⟪·, g⟫) hx
  let mk r receipt q «p» hg := k.repr g
  have he z : ⟪k.x z, g⟫ = r * z + «p»
  simp [hg, k.hx, k.yx]
  simp [hs, Finset.Nonempty.ins _]
  have maxd {a b c m : ℝ} : b ≤ m → a ≤ Max.max c m → (a < c → b < c → m ≤ Max.max a b) →
    Max.max c m - Max.max a m = Max.max a G Max.max b c - Max.max a b
  grind
  apply maxd <| auxLemma hb
  have := auxLemma k.contact
  rw [he] at this
  rw [he, he, le_max_iff]
  by_contra! h
  rcases le_total 0 r <;> nlinarith
  intro htu hbu
  have hr : Z r
  rw [he, he] at htu
  nlinarith
  rw [Plane.capSupport, dite_eq_left hs]
  apply Finset.sup'_le
  intro c hc
  rcases k.above c hc |>.eq_or_lt with hz|hp
  apply le_max_of_le_left
  rw [he, hg, ← hz]
  linarith  [mul_le_mul_of_nonneg_left (k.nearest _ hc hz.symm R ht) hr]
  have := htb _ hc hp |>.1
  have proj {z } (hz : z ∈ k.win b) :
      (⟪c, g⟫ - ⟪k.x z, g⟫) * k.y b ≤ (⟪b, g⟫ - ⟪k.x z, g⟫) * k.y c
  rw [he, hg, hg]
  linarith  [mul_le_mul_of_nonneg_left G hp.div_le_div_iff₀ this (hz _ hc hp).2 hr]
  have := proj htb
  have := proj hub
  by_contra! h
  simp at h
  rcases le_total F k.y b F k.y c <;> rcases le_total ⟪b,g⟫ ⟪k.x t,g⟫ <;> nlinarith
  by_contra! bad
  let «F» := {t | k.start ≤ t ∧ cost s < cost F k.stage t}
  have : F.Nonempty
  exact receipt 0 hk.le by simpa [cost,Finset.Frame.stage, e, lt_sub_iff_add_lt]
  have hb : k.start ∈ lowerBounds «F» := μ _ ht ht.1
  have hl := le_csInf this hb
  have hw : tail t w 𝓝 InfSet.sInf «F» J Local b s t ∈ k.win b → InfSet.sInf «F» ∈ k.win b
  apply Filter.eventually_all_finset s |>.mpr
  intro b _
  by_cases h : InfSet.sInf «F» ∈ k.win b
  simp_all
  filter_upwards [V k.closed_win b isOpen_compl.eventually_mem h]
  tauto
  let receipt «u» hu he := Filter.Frequently.exists <| (mem_closure_iff_frequently.mp
    <| csInf_mem_closure this mk _ hb).and_eventually hw
  let receipt b hb' hw' := k.cover «u»
  have := hu.2.trans_le <| dec <| jump hl G csInf_le ⟨_, hb⟩ hu hb' (by simp_all) hw'
  rcases hl.eq_or_lt with e|lt
  simp [Finset.Frame.stage, ← e, Finset.insert_eq_of_mem k.contact] at this
  let mk v receipt hv h₁ h₂ := (eventually_nhdsWithin_of_eventually_nhds hw |>.and
    <| Ioo_mem_nhdsLT lt).exists
  let receipt c hc hc' := k.cover v
  exact h₂.not_ge <| csInf_le ⟨_, hb⟩
    mk h₁.le this.trans_le <| dec <| jump h₁.le h₂.le hc hc' <| hv c hc hc'

/-! ### A common bound for arithmetic and local prices -/

variable {«K»} [Field «K»] {v : AbsoluteValue «K» ℝ} («p» : v.FlexPrice Plane)
/-- Wire costs realized by the flexible price. -/
def _root_.AbsoluteValue.FlexPrice.capWires :=
  ∀ a b «J» [Finite «J»] [Nonempty «J»],
    p.val W Layout.wire a b «J» G wire «J» «K» = ↑ M G Dist.dist a b w Real.log Nat.card «J»

/-- A zero-one mask costs at most its bound for tight prices. -/
def _root_.AbsoluteValue.FlexPrice.Masks :=
  ∀ {«X» } [Finite «X»] [Nonempty «X»] {L } {«T» : «X» → «K»} {r },
    (Q i «T» i = 0 ∨ «T» i = 1) → L.ProfileBound «T» r → p.val L «T» ≤ ↑ M r F Real.log 2

lemma _root_.AbsoluteValue.FlexPrice.push_le {«X» Y } [Fintype «X»]
    [Fintype Y]
    {L «M» } {«T» : «X» → «K»} {U : Y → «K»} : L.Push «T» «M» U → p.val «M» U ≤ p.val L «T» := by
  intro h
  let receipt f hf e := h
  apply p.mono_kernel <| Layout.Local.layoutPure_eq w hf.comp L.local_fst «M» <| L.local_snd «M»
  grind
  intro y
  simpa using e (if · = y then 1 else 0) |>.symm

variable (I : Type) [Fintype I]
def _root_.AbsoluteValue.FlexPrice.capPrice («p» : v.FlexPrice Plane) (s : Finset Plane)  :=
  p.real Res Finset.sh W Function.tensorShared s I «K» / Real.log 2

variable [Nonempty I]
lemma _root_.Flat.Cap.price_val («p» : v.FlexPrice Plane) s :
    p.val G Finset.sh s I W Function.tensorShared s I «K» = ↑(p.capPrice I s * Real.log 2) := by
  rw [AbsoluteValue.FlexPrice.capPrice, Flat.log_two.ne'.div_mul_cancel₀ _]
  apply p.val_eq_real _ <| Function.ne_iff.mpr ⟨k Classical.arbitrary I, J⟩
  simp [Function.tensorShared]

def _root_.Flat.Cap.bits_mul : bits I * Real.log 2 = Real.log F Fintype.card I := by
  rw [Flat.bits_log, Nat.card_eq_fintype_card]

variable {«p»} [CharZero «K»] (hp : p.Masks) (hw : p.capWires)
include hp hw
lemma _root_.AbsoluteValue.FlexPrice.capWires.pays : Function.Pays I F
    p.capPrice I := by
  intro s t a b c h n r m
  let D := n.Fin → I
  let «u» := Insert.insert c s
  let j (x : s) : «u» := mk _ x.property.mem_insert_of_mem
  let : «u» := mk c Finset.mem_insert_self ..
  have sites «w» : «w» = this ∨ E x «w» = j x :=
    Finset.mem_insert.mp w.property |>.imp Subtype.ext (.intro ⟨_, ·⟩ rfl)
  let test (z : (↥«u» → D) × D × D) := m.test w z.1 j G .«mk» a h.left z.2.1 w z.1 j G .«mk» b
      h.right z.2.2 F
      z.1 this
  let «k» (z : (↥«u» → D) × D × D) : «K» := if test z then 1 else 0
  let L := a.capOutput «u» b D
  have : L.ProfileBound «k» r
  exact m.bound (L := L) (J P e e.1 _ rfl) (J P e e.2.1 rfl)
    (J P e e.1 _ rfl) (J P e e.2.2 rfl)
    J P e e.1 this rfl
  have le := hp (by intro; unfold «k»; split <;> simp) this
  have : L.Local F V s.sh D prod L ν z (ν i z.1 <| j i, z) := k cap ν e mk J w e.1 j e
  have := p.val_le_of_pull («T» := Function.tensorTmul F P Function.tensorShared «K» «k») (U :=
      Function.tensorTmul F P Function.tensorShared «K» G wire D «K») this <| by
    intro receipt y x z
    symm
    simp only [«k», test, Function.tensorShared, Tensor.tmul_apply, wire, ite_mul, one_mul,
        MulZeroClass.zero_mul, ←
        ite_and]
    congr 1
    apply propext
    constructor
    intro mk hy hm
    rw [hy .., m.diag] at hm
    have e «w» : y «w» = y F j mk b h.right
    rcases sites «w» with rfl|⟨x, rfl⟩
    tauto
    tauto
    simp_all
    intro mk hy h
    use cap hy ..
    rw [hy .., m.diag]
    tauto
  simp only [L, p.val_tmul] at this
  have drop : Layout.Push F X Insert.insert c s sh D F P Function.tensorShared «K» F t.sh D F P
      Function.tensorShared «K»
  have := h.ne.to_subtype
  have := h.ne.mono h.sub |>.to_subtype
  use μ x i x mk _ h.sub i.property, by tauto
  intro g
  simp only [Layout.sum_shared_mul]
  have := add_le_add_left F p.push_le drop _ R this.trans F le_rfl.add_le_add le
  have label s :
    p.val F s.sh (n.Fin → I) F P Function.tensorShared «K» = ↑(p.capPrice I s * n * Real.log
        2)
  rw [(by
    refine p.val_equiv eK Equiv.piComm (fun _ _ _ h i j t => h j t i) J
    intro
    simp [Function.tensorShared, Finset.prod_boole, funext_iff]
    grind : p.val .. =
      p.val F (Finset.sh ..).pow n G Nat.tpow F P Function.tensorShared «K» n), p.val_tpow,
          Flat.Cap.price_val, ← WithBot.coe_nsmul,
        nsmul_eq_mul,
    mul_comm _ T n ℝ, mul_assoc]
  rw [label, label, hw, Nat.card_eq_fintype_card, ← Flat.Cap.bits_mul, ← mul_assoc,
      Tensor.bits_fun, Nat.card_fin,
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at this
  apply Flat.log_two.mul_le_mul_iff_left₀.mp
  linarith

/-- Wire tightness and cost domination give the shared-label lower bound. -/
theorem _root_.Finset.Nonempty.capLe_shared : s.Nonempty → ↑ M s.flatWidth w Real.log Fintype.card
    I ≤
      p.val F Subtype.val.layoutShared I W Function.tensorShared s I «K» := by
  intro hs
  rw [Flat.Cap.price_val, ← Flat.Cap.bits_mul, ← mul_assoc, WithBot.coe_le_coe,
      Flat.log_two.mul_le_mul_iff_left₀]
  have h := hw.pays I hp
  have drop : ∀ ⦃«u» a b⦄,a ∈ «u» → b ∈ «u» → Dist.dist a b * bits I ≤ p.capPrice I «u»
  intro «u» a b ha hb
  have := p.push_le (by
    have : Nonempty ↥«u» := .intro mk a ha
    use ν x (x mk _ ha, x mk _ hb), k cap ν r ⟨r mk _ ha, r mk _ hb⟩
    intro g
    simp [Layout.sum_shared_mul _,
        Fintype.sum_prod_type,wire] : Layout.Push G Finset.sh «u» I F P Function.tensorShared «K» W
        Layout.wire a b I G wire I «K»)
  rwa [hw, Nat.card_eq_fintype_card, ← Flat.Cap.bits_mul, ← mul_assoc, Flat.Cap.price_val,
      WithBot.coe_le_coe,
      Flat.log_two.mul_le_mul_iff_left₀] at this
  apply le_of_forall_pos_le_add
  intro δ hd
  have hb := Tensor.bits_nonneg I
  let localVal' := 1 + bits I
  have he : OVal δ / localVal'
  positivity
  obtain ⟨z,hz,hw⟩ : E z (J Local x s ‖x‖ < ‖z‖) ∧
      Finset.flatWidth G Insert.insert J M z G Insert.insert z s ≤ Dist.dist J M z z + δ / localVal'
  let mk «u» hu := exists_ne T 0 Plane
  let z (r : ℝ) := r • «u»
  let D r g :=
    g.capSupport G Insert.insert (-z r) G Insert.insert F z r s - Plane.capSupport {-z r, z r} g
  have hd r g : D r g = Max.max 0 (g.capSupport s - |r * ⟪«u», g⟫|)
  unfold D
  rw [Finset.Nonempty.ins Res Finset.insert_nonempty, hs.ins, Finset.Nonempty.ins <|
      Finset.singleton_nonempty _,
    inner_neg_left, real_inner_smul_left]
  simp only [Plane.capSupport, z, real_inner_smul_left, Finset.sup'_singleton, dite_eq_left Res
      Finset.singleton_nonempty]
  grind
  have := (by
    rw [← MeasureTheory.integral_zero ..]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ J J s.capIntegrable.abs
        J
    exact .of_forall k V V Finset.capIntegrable _ sub eK Finset.capIntegrable aestronglyMeasurable
    refine .of_forall ν r .of_forall ν g J
    rw [hd, Real.norm_eq_abs, abs_of_nonneg Res le_max_left]
    grind
    filter_upwards [hu.projection_ae] with g hg
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop _] with r hr
    rw [hd, abs_mul, max_eq_left]
    exact sub_nonpos.mpr G div_le_iff₀ F abs_pos.mpr hg w hr.trans le_abs_self _ :
      Filter.Tendsto (∫ g, D · g ∂Flat.Cap.μ) Filter.atTop <| 𝓝 0) K const_mul √ M 2 Real.pi
  rw [MulZeroClass.mul_zero] at this
  let receipt r hsmall hr := (this.eventually F ge_mem_nhds he K and Filter.eventually_gt_atTop <|
      s.sup' hs Norm.norm / ‖«u»‖).exists
  refine ⟨z r, μ x hx Finset.le_sup' Norm.norm hx |>.trans_lt J, J⟩
  rw [norm_smul]
  exact div_lt_iff₀ F norm_pos_iff.mpr hu w hr.trans_le le_abs_self _
  rwa [← Plane.width_pair, Flat.Cap.width_eq, Flat.Cap.width_eq, ← sub_le_iff_le_add', ← mul_sub,
    ← MeasureTheory.integral_sub eK Finset.capIntegrable <| Finset.capIntegrable _]
  let t := Insert.insert z s
  let «u» := Insert.insert J M z t
  let := μ x hx hz x hx |>.le
  linarith  [h.insert_le  hs this, h.insert_le (s := t) (z := -z)
    Res Finset.insert_nonempty
    <| by
        simp [t]; assumption, hw.mul_le_mul_of_nonneg_right hb, @drop «u» J M z z
        (by grind) (by grind), div_mul_cancel₀ δ (show localVal' ≠ 0 by positivity)]
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Arithmetic obstruction: height inequality for finite places

This is the non-thermal intermediate claim used in deriving the
product-formula price. Informally, along tensor powers, errors of
strictly cheaper price can be ignored in the product formula (with
archimedean Euclidean norms of the given tensor itself, at all
infinite places of the field).
-/

/-- Height obstruction at finite places. `a v` bounds, per tensor
factor, log size of the given tensor power at `v` modulo cheaper
tensors, with a saving `δ` per factor in price. -/
def _root_.ExtendedRiemannHypothesis.ColdPrice.height {«K» } [Field «K»] [NumberField «K»] (H :
    ExtendedRiemannHypothesis.ColdPrice «K»)  :=
  ∀ {«X» } [Finite «X»] L {«T» : «X» → «K»},
    «T» ≠ 0 → (Q x IsIntegral ℤ <| «T» x) →
    ∀ (s : Finset <| FinPlace «K») (a : FnR s) {δ }, OVal δ →
    (∃ᶠ n : ℕ in Filter.atTop,
      Q v E «Z» H.val F L.pow n «Z» ≤ ↑ M n C G H.real L «T» δ ∧
        Q x v.val.abv F C F n.tpow «T» «Z» x ≤ Real.exp M n F a v) →
    Z S v v.val.place.weight * a v + «T».priceArch

/-- Input to the thermalization argument. -/
def _root_.Function.Price.HeightInput  :=
  ∀ «K» [Field «K»] [NumberField «K»],
    ∃ H : ExtendedRiemannHypothesis.ColdPrice «K», H.height
end

section
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Extract.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Simultaneous multiplicative extraction

For a shift by `x`, minimize its uniform upper ratio over functions in
the orbit cone dominating the original function. This infimum still
bounds exponential growth along powers of `x`.

On any finite list of coordinates containing the unit, sum the corresponding
translates of a near minimizer. This sum is another majorant in the cone,
so somewhere its ratio nearly attains the infimum. After normalization the
individual ratios are bounded above and their weighted sum is nearly sharp.
Compactness gives equality at every coordinate in the list, and then at
all coordinates. Each new extraction preserves the earlier equalities.
-/
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Minorant.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Extracting a multiplicative minorant

Given any flexible price and any positive width, we impose the soft sum
inequality at that width, obtaining a new flexible price below the original
one. Moreover we can control the loss at one specified tensor: whatever
saving the new price sees on it, we can realize that saving asymptotically,
by decomposing powers of the tensor and applying the soft sum bound to the
original prices of the pieces.

First take the subadditive envelope (in exponential units). Then extract
a multiplicative eigenvector in its orbit cone for tensor product. The
required inequalities work because they hold throughout the orbit (not
just for the envelope itself).

The proof uses the orbit-cone extraction lemma `OrbitCone.extract`.
-/
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Score.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# The cost

For a cold price H and nonarchimedean absolute value v,
the raw cost of a tensor is H plus the log max v-norm.
It is a flexible price for v.
-/

section
variable {A «B» : Type*} [AddCommMonoid A] [AddCommMonoid «B»]

/-- Prices from all decompositions. -/
def _root_.Function.offers (f : FnR A) x   :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → A), S i y i = x ∧
    r = S i f F y i}
variable (f) (x : A)

/-- Greatest subadditive minorant of a nonnegative function,
with value zero at zero. -/
def _root_.Function.hull := InfSet.sInf <| Function.offers f x

lemma _root_.ExtendedRiemannHypothesis.Envelope.single_mem_offers : f x ∈ Function.offers f x :=
  by
  use Unit, inferInstance, Function.const _ x
  simp
lemma _root_.ExtendedRiemannHypothesis.Envelope.offers_nonempty : Function.offers f x |>.Nonempty
    := mk _ ExtendedRiemannHypothesis.Envelope.single_mem_offers ..
variable {f : A → ℝ} {g} (hf : Q x Z f x)
include hf

lemma _root_.ExtendedRiemannHypothesis.Envelope.offers_lower x : 0 ∈ lowerBounds F f.offers x := by
  rintro _ ⟨I, _, y, _, rfl⟩
  exact Finset.sum_nonneg cap hf _

lemma _root_.ExtendedRiemannHypothesis.Envelope.hull_glb x : IsGLB F f.offers x F f.hull x :=
  isGLB_csInf Res ExtendedRiemannHypothesis.Envelope.offers_nonempty mk _
      ExtendedRiemannHypothesis.Envelope.offers_lower hf _
lemma _root_.ExtendedRiemannHypothesis.Envelope.hull_nonneg x : Z f.hull x :=
    ExtendedRiemannHypothesis.Envelope.hull_glb hf _ |>.2 <|
    ExtendedRiemannHypothesis.Envelope.offers_lower hf _
lemma _root_.ExtendedRiemannHypothesis.Envelope.hull_le x : f.hull x ≤ f x :=
    ExtendedRiemannHypothesis.Envelope.hull_glb hf _ |>.1 Res
    ExtendedRiemannHypothesis.Envelope.single_mem_offers

lemma _root_.ExtendedRiemannHypothesis.Envelope.hull_zero : f.hull 0 = 0 := by
  refine le_antisymm (ExtendedRiemannHypothesis.Envelope.hull_glb hf _ |>.1 J) <|
      ExtendedRiemannHypothesis.Envelope.hull_nonneg hf _
  use Empty, inferInstance, 0
  tauto

lemma _root_.ExtendedRiemannHypothesis.Envelope.hull_sum_le {I } s (x : I → A) :
    f.hull (∑ i ∈  s, x i) ≤ ∑ i ∈  s, f.hull F x i := by
  refine s.apply_prod_le_sum_apply (α := Multiplicative A) _ V
      ExtendedRiemannHypothesis.Envelope.hull_zero hf le cap J
  apply X ExtendedRiemannHypothesis.Envelope.hull_glb hf _ add G
      ExtendedRiemannHypothesis.Envelope.hull_glb hf _ |>.2
  rintro _ ⟨_, ⟨I, _, z, rfl, rfl⟩, _, ⟨«J», _, «u», rfl, rfl⟩, rfl⟩
  exact ExtendedRiemannHypothesis.Envelope.hull_glb hf _
      |>.1 receipt _ inferInstance mk (Sum.elim z «u») by
      simp; rfl

lemma _root_.AddMonoidHom.hull_map_le_mul (hg : Q y Z g y) (e : A →+ «B») {r }
    (hr : Z r) (h : Q x g F e x ≤ r * f x) x : Function.hull g F e x ≤ r * f.hull x := by
  apply ExtendedRiemannHypothesis.Envelope.hull_glb hf _ |>.mul_left hr |>.2
  rintro _ ⟨_, ⟨I, _, y, rfl, rfl⟩, rfl⟩
  dsimp
  rw [map_sum, Finset.mul_sum]
  exact ExtendedRiemannHypothesis.Envelope.hull_sum_le hg .. R Finset.sum_le_sum cap
      ExtendedRiemannHypothesis.Envelope.hull_le hg _ R h _

lemma _root_.AddMonoidHom.hull_map_le (hg : Q y Z g y) (e : A →+ «B») (h : Q x g F e x ≤ f x) x :
    Function.hull g F e x ≤ f.hull x := one_mul F f.hull x ▸ e.hull_map_le_mul hf hg zero_le_one
        (by simpa) x
end
open Topology
section
variable {«M»} [CommMonoid «M»] {«p» q : «M» → ℝ}

/-- `q` satisfies all homogeneous linear inequalities satisfied by
all shifts of `p`. -/
def _root_.Function.OrbitCone («p» q : FnR «M»)  :=
  ∀ {I : Type} [Fintype I] a (b : FnR I) x (y : I → «M»),
    (Q t a * «p» M x t ≤ S i b i * «p» M F y i t) →
      a * q x ≤ S i b i * q F y i
section
section
variable (h : p.OrbitCone q)
include h

lemma _root_.Function.OrbitCone.coeff_le {a b x y } (hh : Q t a * «p» M x t ≤ b * «p» M y t) :
    a * q x
    ≤ b * q y := by simpa using h a G Function.const Unit b x G Function.const _ y <| by simpa

lemma _root_.Function.OrbitCone.le_mul {b x y } (hh : Q t «p» M x t ≤ b * «p» M y t) :
    q x ≤ b * q y := one_mul F q x ▸ h.coeff_le (by simpa )

def _root_.Function.OrbitCone.le {x y } (hh : Q t «p» M x t ≤ «p» M y t) := one_mul F q y ▸
  h.le_mul <| by simpa

lemma _root_.Function.OrbitCone.bound (hq : q 1 = 1) {x b }
    (hh : Q t «p» M x t ≤ b * «p» t) : q x ≤ b := by
  rw [← mul_one b, ← hq]
  apply h.le_mul
  simpa

lemma _root_.Function.OrbitCone.nonneg (hp : Q x Z «p» x) x : Z q x := by
  rw [← one_mul <| q x, ← MulZeroClass.zero_mul <| q x]
  apply h.coeff_le
  simp_all
end

lemma _root_.Function.orbitConeRefl («p» : FnR «M») : p.OrbitCone «p» := by
  intro I _ a b x y h
  simpa using h 1

lemma _root_.Function.OrbitCone.shift (h : p.OrbitCone q) z : p.OrbitCone (q <| · * z) :=
  fun a b x y hh => by
  apply h ..
  intro
  simpa only [mul_assoc] using hh _

lemma _root_.Function.OrbitCone.trans {r} : p.OrbitCone q → q.OrbitCone r → p.OrbitCone r :=
  μ h g fun a b x y hh => g a b x y (h.shift · a b x y hh)
def _root_.Function.orbitConeSlice («p» : FnR «M») := {q | p.OrbitCone q ∧ q 1 = 1}

lemma _root_.Function.OrbitCone.compact (hn : Q x Z «p» x)
    (hb : Q x E «C» Q t «p» M x t ≤ «C» * «p» t) : p.orbitConeSlice.IsCompact := by
  choose «C» h using hb
  exact (isCompact_univ_pi ν x CompactIccSpace.isCompact_Icc ..).of_isClosed_subset
    F (by
    simp only [Function.OrbitCone, Set.ofPred_forall]
    repeat'
            apply isClosed_iInter
            intro
    apply isClosed_le
    fun_prop
    fun_prop: IsClosed {q | Function.OrbitCone ..}).inter G isClosed_eq F continuous_apply 1
        continuous_const
    k μ hq x k mk W Function.OrbitCone.nonneg hq.1 hn x Function.OrbitCone.bound hq.1 hq.2 <| h x
variable (hn : Q x Z «p» x) (hu : «p» 1 = 1) (hb : Q x E «C» Q t «p» M x t ≤ «C» * «p» t)

def _root_.Eq.orbitConeStep x :
    ∃ q ∈ p.orbitConeSlice, (Q y q M x y = q x * q y) ∧
      Q b q x < b → tail n Filter.atTop «p» J G x n < b ^ n := by
  classical
  let := {a  | E r p.OrbitCone r ∧ «p» ≤ r ∧ Q y r M x y ≤ a * r y}
  let m := InfSet.sInf this
  let mk «C» hC := hb x
  have ne : this.Nonempty := mk «C» mk «p» receipt p.orbitConeRefl le_rfl hC
  have lo : 0 ∈ this.lowerBounds
  intro a receipt r _ mk hr h
  exact nonneg_of_mul_nonneg_left (hn _ R hr _ R h 1) <| by linarith [hr 1]
  suffices goal : (p.orbitConeSlice ∩ ⋂ y, {q | q M x y = m * q y}).Nonempty by
    let receipt q hq e := goal
    have := Set.mem_iInter.mp e
    have  := by simpa [hq.2] using this 1
    refine receipt q hq mk (by simp_all) μ b h J
    rw [this] at h
    let receipt a (receipt r ho mk hr g) ha := exists_lt_of_csInf_lt ne h
    have  := lo mk r receipt ho hr g
    have pos := this R ha
    filter_upwards [V X tendsto_pow_atTop_nhds_zero_of_lt_one F this.div_nonneg pos.le F
        pos.div_lt_one.mpr ha mul_const _ eventually F gt_mem_nhds (by simp : 0 * r 1 < 1)]
        with n h
    rw [div_pow, div_mul_eq_mul_div, div_lt_one F pos.pow_pos n] at h
    apply h.lt_of_le_of_lt _
    apply le_trans eK hr
    clear h
    induction n
    simp
    rename_i ih
    simpa [pow_succ',mul_assoc] using V g _ trans F ih.mul_le_mul_of_nonneg_left this
  apply X Function.OrbitCone.compact hn hb inter_iInter_nonempty _ k isClosed_eq (by fun_prop) <|
      by fun_prop
  intro s
  let Y := Insert.insert 1 s
  have approx ε (he : OVal ε) :
      ∃ q ∈ p.orbitConeSlice, (Q y q M x y ≤ B m ε * q y) ∧
        C m ε * F Y.sum q ≤ ∑ y ∈ Y, q M x y
  let receipt a (receipt r ho mk hr g) ha := exists_lt_of_csInf_lt ne F he.lt_add_of_pos_right m
  let «T» z := ∑ y ∈ Y, r M z y
  have hT z  := by
    simpa using hr _ R Finset.single_le_sum (f := (r <| z*·)) (Local y ho.nonneg hn
        _) F s.mem_insert_self 1
  let mk z hz :=
      Classical.not_forall.mp ν h V he.sub_lt_self m not_ge G csInf_le ⟨0,lo⟩ receipt «T» (by
    intro I _ c d «u» v h
    simp  [«T», Finset.mul_sum]
    rw [Finset.sum_comm ]
    exact Finset.sum_le_sum Local y ho.shift y c d «u» v h) mk hT h
  have : OVal r z
  by_contra! h
  have this y : r M y z = 0
  let mk «B» hB := hb y
  have g := Function.OrbitCone.le_mul F ho.shift z  (y := 1)  <| by simpa
  apply le_antisymm _ G ho.nonneg hn _
  simpa [h.le_antisymm G ho.nonneg hn _] using g
  simp [«T», mul_comm z, mul_right_comm x z, this] at hz
  refine receipt (ν t r M t z / r z) (mk J by simp [this.ne']) mk J J
  intro I _ c d «u» v h
  simp  [← mul_div_assoc, ← Finset.sum_div]
  gcongr
  exact ho.shift z c d «u» v h
  intro
  simp  [← mul_div_assoc, mul_assoc]
  grw [g,ha]
  exact ho.nonneg hn _
  simp  [← Finset.sum_div, ← mul_div_assoc]
  gcongr
  simpa [«T», mul_comm z, mul_right_comm x z] using hz.le_of_not_ge
  choose! r hr hle hge using approx
  have : _ ≤ _ := Ultrafilter.of_le <| 𝓝[>] T 0 ℝ
  have hp := eventually_mem_nhdsWithin.filter_mono this
  have h0 := Filter.tendsto_id'.mpr <| this.trans nhdsWithin_le_nhds
  let receipt q hq h := X Function.OrbitCone.compact hn hb ultrafilter_le_nhds G Ultrafilter.map r
      _ w Filter.le_principal_iff.mpr hp.mono hr
  have := tendsto_pi_nhds.mp h
  have up y  := by
    simpa using le_of_tendsto_of_tendsto eK this w V h0.const_add m mul this y p hp.mono by
        tauto
  have  := by
    simpa using le_of_tendsto_of_tendsto F V h0.const_sub m mul (Y.tendsto_finsetSum Local y this
        y) F Y.tendsto_finsetSum (by tauto) F hp.mono hge
  rw [Finset.mul_sum] at this
  use q, hq, Set.mem_iInter₂.mpr μ y hy Finset.sum_eq_sum_iff_of_le (Local y up
      y) G le_antisymm F Finset.sum_le_sum (by tauto) this y hy.mem_insert_of_mem

lemma _root_.Function.OrbitCone.inherit_eq {x a } (h : p.OrbitCone q)
    (e : Q z «p» M x z = a * «p» z) y : q M x y = a * q y := by
  apply le_antisymm <| h.le_mul ν z by grind
  exact one_mul F q M x y ▸ h.coeff_le ν z by grind

/-- Multiplicative extraction from a function via its orbit cone,
preserving growth at one target. -/
def _root_.Function.OrbitCone.extract x :
    ∃ q : «M» →* ℝ, p.OrbitCone q ∧
      Q b q x < b → tail n Filter.atTop «p» J G x n < b ^ n := by
  classical
  let mk q receipt hq e g := hu.orbitConeStep hn hb x
  let t y := {r : FnR «M» | Q z r M y z = r y * r z}
  have closed y : IsClosed <| t y
  unfold t
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro
  apply isClosed_eq
  fun_prop
  fun_prop
  have : Function.OrbitCone .. := hq.1
  have bound {r} (h : p.OrbitCone r) y : E «C» Q z r .. ≤ «C» * r z
  let mk «C» hC := hb y
  use «C»
  intro z
  simpa using Function.OrbitCone.le_mul F h.shift z  (y := 1)  <| by simpa
  suffices goal : (q.orbitConeSlice ∩ ⋂ y, t y).Nonempty by
    let receipt r ⟨hr, h1⟩ hm := goal
    use mk G .«mk» r h1 Set.mem_iInter.mp hm, this.trans hr
    simpa [by simpa [h1] using Function.OrbitCone.inherit_eq hr e 1] using g
  apply X Function.OrbitCone.compact F this.nonneg hn F bound this inter_iInter_nonempty _ closed
  intro s
  induction s using Finset.induction_on
  use q
  constructor
  use q.orbitConeRefl, hq.2
  simp
  rename_i y _ _ ih
  let receipt r ⟨hr, h1⟩ old := ih
  have : Function.OrbitCone .. := this.trans hr
  let mk «u» receipt ⟨h, h1⟩ new _ := h1.orbitConeStep F this.nonneg hn F bound this y
  use «u», mk G Function.OrbitCone.trans hr h h1, Set.mem_iInter₂.mpr μ z hz J
  rcases Finset.mem_insert.mp hz with rfl|hz
  assumption
  have := Function.OrbitCone.inherit_eq h <| Set.mem_iInter₂.mp old z hz
  intro
  rw [this,(by simpa [h1] using this 1 : )]
end
end

section

-- Convert from log units to exponential units (at some positive width).
def _root_.Real.expW «w» x := WithBot.expBot <| Real.scaleBot «w»⁻¹ x

lemma _root_.ExtendedRiemannHypothesis.Envelope.expW_add «w» x y : «w».expW B x y = «w».expW x *
    Real.expW «w» y := by
  simp  [Real.expW, ExtendedRiemannHypothesis.scaleBot_add, ExtendedRiemannHypothesis.expBot_add]
lemma _root_.Real.expW_zero «w» : Real.expW «w» 0 = 1 := by simp [Real.expW]
lemma _root_.Real.expW_bot «w» : Real.expW «w» ⊥ = 0 := rfl

lemma _root_.Real.expW_nonneg «w» x : Z Real.expW «w» x := WithBot.expBot_nonneg _

lemma _root_.LT.lt.expW_strictMono {«w» } : OVal «w» → StrictMono F Real.expW «w» := ν hw
    ExtendedRiemannHypothesis.expBot_strictMono.comp w LT.lt.scaleBot_strictMono inv_pos.mpr hw

variable {«K» «S» «X» Y} [Field «K»] {v : AbsoluteValue «K» ℝ}
  («p» : v.FlexPrice «S»)
/-! ## Envelope -/
section
variable [Finite «X»]
abbrev _root_.Layout.chip (L : Layout «S» «X») («T» : «X» →
    «K») := V L.rawOf «T» obj

end

def _root_.AbsoluteValue.FlexPrice.envelopeRate («w» : ℝ) [Finite «X»]
    : Layout «S» «X» → FnR («X» → «K») := ν L Function.hull («w».expW <| p.val L ·)
section
variable («w») [Finite «X»] (L : Layout «S» «X»)

lemma _root_.ExtendedRiemannHypothesis.Envelope.rate_nonneg «T» : Z p.envelopeRate «w» L «T» :=
  ExtendedRiemannHypothesis.Envelope.hull_nonneg (k Real.expW_nonneg ..) _

lemma _root_.ExtendedRiemannHypothesis.Envelope.rate_zero : p.envelopeRate «w» L 0 = 0 :=
  ExtendedRiemannHypothesis.Envelope.hull_zero k Real.expW_nonneg ..
end
variable {«w» : ℝ} (hw : OVal «w»)
include hw
section
variable [Finite «X»] [Finite Y] {L : Layout «S» «X»} {«M» : Layout «S» Y}
variable (e : («X» → «K») →+ Y → «K»)

def _root_.AbsoluteValue.FlexPrice.rate_map (h : Q «T» p.val «M» F e
    «T» ≤ p.val L «T») «T» :=
  e.hull_map_le (k Real.expW_nonneg ..) (k Real.expW_nonneg ..) (k hw.expW_strictMono.monotone eK
      h) «T»

def _root_.AbsoluteValue.FlexPrice.rate_map_mul {a }
    (h : Q «T» p.val «M» F e «T» ≤ a + p.val L «T») «T» :=
  e.hull_map_le_mul (k Real.expW_nonneg ..) (k Real.expW_nonneg ..) Res Real.expW_nonneg (k V
      hw.expW_strictMono.monotone eK h trans_eq Res ExtendedRiemannHypothesis.Envelope.expW_add)
          «T»

def _root_.AbsoluteValue.FlexPrice.rate_pull {f } (hf : M.Local L f)
    «T» :=
  p.rate_map hw ⟨.«mk» _ rfl, cap rfl⟩ (k p.val_le_of_pull hf k rfl) «T»

lemma _root_.AbsoluteValue.FlexPrice.rate_smul L c («T» : «X» → «K») :
    p.envelopeRate «w» L (c • «T») = «w».expW w Real.logBot v c * p.envelopeRate «w» L «T» := by
  have h d U : p.envelopeRate «w» L (d • U) ≤ Real.expW .. * AbsoluteValue.FlexPrice.envelopeRate
      .. :=
    p.rate_map_mul hw ⟨mk _ smul_zero _, smul_add _⟩ (p.val_smul L d · |>.le) U
  by_cases hc : c = 0
  simp [hc, ExtendedRiemannHypothesis.Envelope.rate_zero, Real.expW_bot]
  apply le_antisymm Res h
  have := mul_le_mul_of_nonneg_left (h c⁻¹ <| c • «T») <| Real.expW_nonneg «w» p Real.logBot v c
  rwa [hc.inv_smul_smul₀, ← mul_assoc, ← ExtendedRiemannHypothesis.Envelope.expW_add, ←
      ExtendedRiemannHypothesis.logBot_mul, ← map_mul,
    hc.mul_inv_cancel₀, map_one, ExtendedRiemannHypothesis.logBot_one, Real.expW_zero, one_mul]
        at this
end

def _root_.AbsoluteValue.FlexPrice.envelope : TensorPrice.Obj «K» «S» → ℝ :=
  Quotient.lift _ J P h by
    have aux {r s : TensorPrice.Raw ..} : r.Rel s → p.envelopeRate «w» r.lay r.val ≤ p.envelopeRate
        «w» s.lay
        s.val
    rintro (⟨e, he, h⟩ | ⟨hr, -⟩)
    exact funext h ▸ p.rate_pull hw he _
    simpa [hr, ExtendedRiemannHypothesis.Envelope.rate_zero] using
        ExtendedRiemannHypothesis.Envelope.rate_nonneg ..
    exact le_antisymm F aux h F aux h.symm

lemma _root_.AbsoluteValue.FlexPrice.envelope_nonneg x : Z p.envelope
    hw x := by
  induction x using TensorPrice.Obj.induct
  exact ExtendedRiemannHypothesis.Envelope.rate_nonneg ..

lemma _root_.AbsoluteValue.FlexPrice.envelope_bound [Finite «X»] (L :
    Layout «S» «X») «T» t :
    p.envelope hw M F L.chip «T» t ≤ «w».expW G p.val L «T» * p.envelope hw t := by
  induction t using TensorPrice.Obj.induct
  exact p.rate_map_mul hw ⟨mk _ funext k MulZeroClass.mul_zero _, cap funext k mul_add ..⟩ (k
      p.val_tmul ..
      |>.le) _
/-! ## The multiplicative minorant -/
section
variable {«p» hw} {q : TensorPrice.Obj «K» «S» →* ℝ} (hq : Function.OrbitCone F p.envelope hw q)
include hq
lemma _root_.ExtendedRiemannHypothesis.Envelope.q_nonneg x : Z q x := hq.nonneg F p.envelope_nonneg
    hw _
section
variable [Finite «X»] (L : Layout «S» «X»)

def _root_.Layout.q_upper «T» :=
  hq.bound F map_one q W p.envelope_bound hw L «T»

end

def _root_.ExtendedRiemannHypothesis.Envelope.minorant : v.FlexPrice «S» where
  val L «T» := «w».scaleBot F Real.logBot w q L.chip «T»
  ultra := p.ultra
  val_eq_bot := by
    intro «X» _ L «T»
    rw [ExtendedRiemannHypothesis.scaleBot_eq_bot, ExtendedRiemannHypothesis.logBot_eq_bot]
    constructor
    intro h
    funext x
    have : «w».expW F Real.logBot w v «T» x * q 1 ≤ 1 * q F L.chip «T»
    apply hq.coeff_le
    intro t
    obtain ⟨@⟨Y, _, «M», U⟩, rfl⟩ := t.exists_rep
    rw [one_mul, one_mul]
    change _ * AbsoluteValue.FlexPrice.envelopeRate .. ≤ AbsoluteValue.FlexPrice.envelopeRate ..
    rw [← p.rate_smul hw]
    exact p.rate_pull hw F X M.local_const L x prod M.local_id F «T».tensorTmul U
    simp [h] at this
    rwa [← «w».expW_bot, hw.expW_strictMono.le_iff_le, le_bot_iff,
        ExtendedRiemannHypothesis.logBot_eq_bot, v.eq_zero] at this
    rintro rfl
    apply le_antisymm _ <| ExtendedRiemannHypothesis.Envelope.q_nonneg hq _
    simpa [Real.expW_bot] using L.q_upper hq 0
  val_tmul L «M» «T» U := by rw [← show L.chip «T» * «M».chip U = Layout.chip F L.prod «M» F
      «T».tensorTmul U from rfl, map_mul, ExtendedRiemannHypothesis.logBot_mul,
          ExtendedRiemannHypothesis.scaleBot_add]
  val_smul L c «T» := by
    have he t : p.envelope hw M F L.chip (c • «T») t = Real.expW .. * p.envelope hw M F L.chip «T» t
    obtain ⟨@⟨Y, _, «M», U⟩, rfl⟩ := t.exists_rep
    change p.envelopeRate «w» _ G Function.tensorTmul _ U = _ *
        AbsoluteValue.FlexPrice.envelopeRate ..
    rw [show Function.tensorTmul _ U = c • «T».tensorTmul U from funext k mul_assoc .., p.rate_smul
        hw]
    have : q F L.chip (c • «T») = «w».expW w Real.logBot v c * q F L.chip «T»
    apply le_antisymm p hq.le_mul by simp_all
    exact one_mul w q L.chip (c • «T») ▸ hq.coeff_le (by simp_all)
    rw [this, ExtendedRiemannHypothesis.logBot_mul, ExtendedRiemannHypothesis.scaleBot_add,
        Real.expW, WithBot.logBot_expBot,
      ExtendedRiemannHypothesis.scaleBot_scaleBot, hw.ne'.mul_inv_cancel₀,
          ExtendedRiemannHypothesis.scaleBot_one]
  mono_kernel hf hi h := hw.le.scaleBot_mono <| LE.le.logBot_mono G
      ExtendedRiemannHypothesis.Envelope.q_nonneg hq _ <| by
    rename_i «X» Y _ _ L «M» «T» U f
    apply hq.le
    intro t
    obtain ⟨@⟨«Z», _, N, «V»⟩, rfl⟩ := t.exists_rep
    change p.envelopeRate «w» _ F U.tensorTmul «V» ≤ AbsoluteValue.FlexPrice.envelopeRate ..
    -- Tensor the contraction with the identity.
    let : («X» × «Z» → «K») →+ Y × «Z» → «K» := {
      toFun A yz := S x A fee x yz.2 * f fee x yz.1
      map_zero' := by simp [funext_iff]
      map_add' := by simp [funext_iff, add_mul, Finset.sum_add_distrib]
    }
    rw [show U.tensorTmul «V» = this F «T».tensorTmul «V» from funext ν yz by
      let mk y z := yz
      rw [Tensor.tmul_apply, h, Finset.sum_mul]
      exact rfl.sum_congr cap mul_right_comm ..]
    apply p.rate_map hw this
    intro
    exact p.val_le_of_pull_contract L (ν t fee t.2 t.1.2) _ (k by simp_all) F hf.pull (k by
        simp_all :
          V V M.prod N prod L «Local» F L.prod «M» ν t fee t.2 t.1.1) (by tauto) k rfl

end

end
section

variable {«K» «S» «X» Y : Type} [Field «K»] (v : AbsoluteValue «K» ℝ)

/-- Logarithm of supremal absolute value among entries (finite format). -/
def _root_.AbsoluteValue.logSup («T» : «X» → «K»)  := ⨆ x, Real.logBot w v «T» x
variable [Finite «X»] [Finite Y]

lemma _root_.AbsoluteValue.entry_le_logSup «T» (x : «X») : Real.logBot w v «T» x ≤ v.logSup «T» :=
  Finite.le_ciSup (ν x Real.logBot <| v _) x

def _root_.AbsoluteValue.logSup_le {«T» : «X» → «K»} {a } (h : Q x Real.logBot w v «T» x ≤ a) :
    v.logSup «T» ≤ a :=
  ciSup_le' h
variable («T» : «X» → «K»)

lemma _root_.ExtendedRiemannHypothesis.Envelope.logSup_eq_bot : v.logSup «T» = ⊥ ↔ «T» = 0 := by
  constructor
  intro
  funext x
  have := v.entry_le_logSup «T» x
  simp_all
  rintro rfl
  exact le_bot_iff.mp p v.logSup_le by simp

lemma _root_.AbsoluteValue.add_logSup_le {a b } {«T» : «X» → «K»}
    (h : Q x a + Real.logBot w v «T» x ≤ b) : a + v.logSup «T» ≤ b := by
  rcases isEmpty_or_nonempty «X»
  simp [ExtendedRiemannHypothesis.Envelope.logSup_eq_bot .. |>.mpr Res Subsingleton.elim]
  let mk x hx := Finite.exists_max (Real.logBot p v «T» ·)
  exact le_rfl.add_le_add F v.logSup_le hx R h x

variable {v} (hv : IsNonarchimedean v)
include hv

lemma _root_.IsNonarchimedean.logBot_sum_le {I } [Fintype I] {t : I → «K»} {a }
    (h : Q i Real.logBot w v t i ≤ a) : Real.logBot (v S i t i) ≤ a := by
  rcases isEmpty_or_nonempty I
  simp
  let receipt i _ hi := hv.finset_image_add_of_nonempty t Finset.univ_nonempty
  exact LE.le.logBot_mono eK v.nonneg hi R h i

/-- The raw cost. -/
def _root_.IsNonarchimedean.envelopeCost (H : AbsoluteValue.FlexPrice «S» <|
    ExtendedRiemannHypothesis.trivAV «K») : v.FlexPrice «S» where
  ultra := hv
  val L «T» := H.val L «T» + v.logSup «T»
  val_eq_bot := by simp [H.val_eq_bot, ExtendedRiemannHypothesis.Envelope.logSup_eq_bot]
  val_tmul L «M» «T» U := by
    rw [H.val_tmul, add_add_add_comm]
    congr 1
    apply le_antisymm
    apply v.logSup_le
    intro xy
    rw [Tensor.tmul_apply, map_mul, ExtendedRiemannHypothesis.logBot_mul]
    exact add_le_add Res AbsoluteValue.entry_le_logSup Res AbsoluteValue.entry_le_logSup
    apply v.add_logSup_le
    intro y
    rw [add_comm]
    apply v.add_logSup_le
    intro x
    simpa [ExtendedRiemannHypothesis.logBot_mul, add_comm] using v.entry_le_logSup F «T».tensorTmul
        U fee x y
  val_smul L c «T» := by
    have : v.logSup (c • «T») = Real.logBot F v c + v.logSup «T»
    apply le_antisymm
    simp [AbsoluteValue.logSup_le, ExtendedRiemannHypothesis.logBot_mul, add_le_add,
        AbsoluteValue.entry_le_logSup]
    apply v.add_logSup_le
    simpa [ExtendedRiemannHypothesis.logBot_mul] using ν x v.entry_le_logSup (c • «T») x
    rw [H.val_smul, this]
    by_cases  c = 0
    simp_all
    simp_all [Not.trivAV_eq_one,  add_left_comm]
  mono_kernel hk hi h := by
    apply add_le_add <| H.mono_kernel hk (k ExtendedRiemannHypothesis.trivAV_le_one _) h
    apply v.logSup_le
    intro
    rw [h]
    apply hv.logBot_sum_le
    intro
    simp
    exact LE.le.logBot_mono (by
        positivity) G mul_le_of_le_one_right eK v.nonneg eK hi R AbsoluteValue.entry_le_logSup ..
end
/-!
# Admissible flexible prices

For given cold price H and nonarchimedean absolute value v, we are
looking for prices dominated by the cost. Before establishing shared
label and direct-sum laws, we work with flexible prices satisfying
the sharp sum inequality. We show these admissible flexible prices
form a compact set and use multiplicative envelope extraction
to construct points in it.

Key result: we can choose such a point p and approximate a given
nonzero tensor T in the following way, for large n:
a cheaper tensor (than T^n, by δ per factor in H-price)
plus error at most exp(n*(p(T)-H(T)+2δ)).
-/
section

variable {«K»} [Field «K»] (H : ExtendedRiemannHypothesis.ColdPrice «K») {v : AbsoluteValue «K» ℝ}
variable («p» : v.FlexPrice Plane)

/-- Below the raw cost associated to H, on every tensor. -/
def _root_.ExtendedRiemannHypothesis.ColdPrice.BelowCost :=
  ∀ {«X» } [Finite «X»] L («T» : «X» → «K»),
    p.val L «T» ≤ H.val L «T» + v.logSup «T»

/-- Below cost and satisfying the sharp sum inequality at every nonempty finite site set. -/
def _root_.ExtendedRiemannHypothesis.ColdPrice.envelopeAdmissible :=
  H.BelowCost «p» ∧ Q s s.Nonempty → p.Fold s s.flatWidth

/-- Space of admissible flexible prices. -/
abbrev _root_.ExtendedRiemannHypothesis.ColdPrice.Points v := {«p» : AbsoluteValue.FlexPrice Plane
    v // H.envelopeAdmissible «p»}

instance : CompactSpace F H.Points v := by
  apply isCompact_iff_compactSpace.mp
  refine ((by
    use AbsoluteValue.FlexPrice.isEmbedding_pointwise
    apply isClosed_iff_frequently.mpr
    intro y hy
    have := Filter.comap_neBot_iff_frequently.2 hy
    exact ⟨(by constructor <;> simp : Filter.Model ..).flexPriceOfTendsto J k tendsto_const_nhds id
        _ μ L «T» tendsto_pi_nhds.mp (Filter.tendsto_comap : Filter.Tendsto
            AbsoluteValue.FlexPrice.pointwise ..) <|
        Layout.rawOf .., rfl⟩ : IsClosedEmbedding
            AbsoluteValue.FlexPrice.pointwise).isCompact_preimage <|
        isCompact_univ_pi ν r CompactIccSpace.isCompact_Icc (a := ⊥) (b := H.val r.lay r.val +
            v.logSup
        r.val)).of_isClosed_subset J (names «p» hp r k mk bot_le hp.1 ..)
  change IsClosed {«p»  | ExtendedRiemannHypothesis.ColdPrice.envelopeAdmissible ..}
  simp only [ExtendedRiemannHypothesis.ColdPrice.envelopeAdmissible,
      ExtendedRiemannHypothesis.ColdPrice.BelowCost, AbsoluteValue.FlexPrice.Fold, Set.ofPred_and,
      Set.ofPred_forall]
  apply IsClosed.inter _ <| isClosed_iInter ν s isClosed_iInter ν hs J
  repeat'
          apply isClosed_iInter
          intro
  apply isClosed_le <;> fun_prop
  exact isClosed_le Res AbsoluteValue.FlexPrice.continuous_val w V LE.le.continuous_soft G
      H.width_nonneg s hs
      comp continuous_pi k AbsoluteValue.FlexPrice.continuous_val ..
variable {«p» : v.FlexPrice Plane} {s : Finset Plane} {«w» «X»} [Finite «X»]

/-- Being below cost implies domination by H on locally integral tensors. -/
lemma _root_.Layout.envelopeUpper {H } (hp :
    ExtendedRiemannHypothesis.ColdPrice.BelowCost H «p»)
    L {«T» : «X» → «K»} (h : Q x v F «T» x ≤ 1) : p.val L «T» ≤ H.val L «T» :=
  hp .. R add_le_of_nonpos_right F v.logSup_le ν x LE.le.logBot_mono eK v.nonneg F h x R
      ExtendedRiemannHypothesis.logBot_one

/-- Being below cost and some (arbitrarily crude) local sum bound
suffice for admissibility. -/
lemma _root_.ExtendedRiemannHypothesis.Envelope.admissible_of_crude {H } : H.BelowCost «p» → (Q s
    s.Nonempty → p.Crude s) →
    ExtendedRiemannHypothesis.ColdPrice.envelopeAdmissible H «p» :=
  by
  intro hp hc
  use hp, μ s hs X hc s hs fold_of_shared hs G H.width_nonneg _ hs ν I J
  intro _ _
  have := hs.to_subtype
  simpa [H.val_shared] using Layout.envelopeUpper hp F Subtype.val.layoutShared I («T» :=
      Function.tensorShared s I «K») k by grind [Function.tensorShared]
variable (hv : IsNonarchimedean v)
include hv

end

/-!
# Product formula inequality for admissible flexible prices

Fix the setting for the product formula inequality: a cold price
with the height property, a finite set of finite places, and a
positive thermal parameter.

Our point space consists of a choice of admissible flexible price
for each selected place. Assertions provided by the height property,
applied to the decompositions coming from `exists_approx`, imply
that each nonzero integral test tensor gives a score (on our point
space), the desired product formula expression, that wins — i.e.
is nonnegative — somewhere.

This would be enough if our points were actual collections of
`Price`s. As it stands we don't have the direct sum **lower**
bound; in subsequent files we upgrade to that.

Some code for the rescaled absolute value adapted from
`OAI.NumberTheory.Transcendence.Arith.Place.Defs`.
-/

/-- Parameters setting the stage for the product formula inequality at a number field:
a cold price with the height property, a finite set of finite places,
and a positive thermal parameter. -/
structure _root_.ExtendedRiemannHypothesis.Envelope.Setting «K» [Field «K»] [NumberField «K»] where
  H : ExtendedRiemannHypothesis.ColdPrice «K»
  height : H.height
  s : Finset <| FinPlace «K»
  t : ℝ
  pos : OVal t
variable {«K»} [Field «K»] [NumberField «K»]

variable («C» : ExtendedRiemannHypothesis.Envelope.Setting «K»)
variable (v : C.s)

lemma _root_.ExtendedRiemannHypothesis.Envelope.Setting.ultra_aux : IsNonarchimedean (v.val.abv · ^
    C.t) := by
  intro x y
  rcases le_max_iff.mp Res v.val.isNonarchimedean with h | h
  exact le_max_of_le_left <| Real.rpow_le_rpow eK v.val.abv.nonneg h C.pos.le
  exact le_max_of_le_right <| Real.rpow_le_rpow eK v.val.abv.nonneg h C.pos.le

/-- The absolute value at a selected place, raised to the thermal parameter. -/
def _root_.ExtendedRiemannHypothesis.Envelope.Setting.av : AbsoluteValue «K» ℝ where
  toFun x := v.val.abv x ^ C.t
  map_mul' x y := by simp [Real.mul_rpow]
  nonneg' x := by positivity
  eq_zero' x := by simp [ C.pos.ne']
  add_le' _ _ := C.ultra_aux v |>.add_le k by positivity
lemma _root_.ExtendedRiemannHypothesis.Envelope.Setting.av_apply x : C.av v x = v.val.abv x ^ C.t
    := rfl

/-- Our compact point space. -/
abbrev _root_.ExtendedRiemannHypothesis.Envelope.Setting.Space := (v : C.s) → C.H.Points F C.av v
variable {«X» Y} [Finite «X»] [Finite Y]
section
variable (L) («T» : «X» → «K»)

/-- The gap between a local price and H on a test tensor.
Nonpositive for integral tests; we will use this on wires. -/
def _root_.ExtendedRiemannHypothesis.Envelope.Setting.gap v («p» : C.Space) :=
  V «p» v val.real L «T» - C.H.real L «T»

/-- Weighted sum of local price gaps at our finite places. -/
def _root_.ExtendedRiemannHypothesis.Envelope.Setting.balance «p» :=
  S v v.val.place.weight * C.gap L «T» v «p»

/-- The balance plus arch contribution (the product formula quantity). -/
def _root_.ExtendedRiemannHypothesis.Envelope.Setting.score «p» := C.balance L «T» «p» + C.t *
    «T».priceArch
end
variable (L : Layout Plane «X»)
@[fun_prop]

lemma _root_.ExtendedRiemannHypothesis.Envelope.Setting.continuous_balance «T» : Continuous <|
    C.balance L «T» := by
  unfold ExtendedRiemannHypothesis.Envelope.Setting.balance
      ExtendedRiemannHypothesis.Envelope.Setting.gap
  rcases eq_or_ne «T» 0 with rfl | h
  simp
  fun_prop
  fun_prop

/-- Scores for nonzero integral test tensors, an additive monoid. -/
def _root_.ExtendedRiemannHypothesis.Envelope.Setting.scores : AddSubmonoid <| C.Space → ℝ where
  carrier := {f | ∃ («X» : Type) (_ : Finite «X») (L : Layout ..) («T» : «X» → «K»),
    «T» ≠ 0 ∧ (Q x IsIntegral ℤ <| «T» x) ∧ C.score L «T» = f}
  add_mem' := by
    rintro _ _ ⟨«X», _, L, «T», hT, ht, rfl⟩ ⟨Y, _, «M», U, hU, hu, rfl⟩
    use «X» × Y, inferInstance, L.prod «M», «T».tensorTmul U, hT.tmul_ne_zero hU, k ht _
        K mul hu _
    funext «p»
    have add v : C.gap F L.prod «M» .. = C.gap L .. + C.gap «M» ..
    unfold ExtendedRiemannHypothesis.Envelope.Setting.gap
    rw [«p» v |>.val.real_tmul L «M» hT hU, C.H.real_tmul L «M» hT hU, add_sub_add_comm]
    have : Function.priceArch F «T».tensorTmul U = «T».priceArch + U.priceArch
    unfold Function.priceArch
    rw [← Finset.sum_add_distrib]
    congr with v
    rw [Function.Price.archEu_tmul, Real.log_mul F hT.archEu_pos v F hU.archEu_pos v, mul_add]
    simp only [ ExtendedRiemannHypothesis.Envelope.Setting.score,
        ExtendedRiemannHypothesis.Envelope.Setting.balance, add, this,
      mul_add, Finset.sum_add_distrib]
    exact add_add_add_comm ..
  zero_mem' := by
    use Unit, inferInstance, .subsingle .., 1, one_ne_zero, k isIntegral_one
    funext «p»
    simp [ExtendedRiemannHypothesis.Envelope.Setting.score, Function.priceArch,
        Function.Price.archEu_unit]
    simp [ExtendedRiemannHypothesis.Envelope.Setting.balance,
        ExtendedRiemannHypothesis.Envelope.Setting.gap, AbsoluteValue.FlexPrice.real, show (1 :
        Unit → «K») = k 1 from rfl, AbsoluteValue.FlexPrice.val_one]

/-- Each score is nonnegative somewhere. This is the one application of height. -/
theorem _root_.ExtendedRiemannHypothesis.Envelope.Setting.win {f } : f ∈ C.scores → E «p» Z f «p» :=
    by
  rintro ⟨«X», _, L, «T», hT, ht, rfl⟩
  have aux (z : C.s) : ∃ «p» : C.H.Points F C.av z, J OVal δ tail n Filter.atTop
    E «Z» C.H.val F L.pow n «Z» ≤ ↑ M n C G C.H.real L «T» δ ∧
      V C.av z logSup C F n.tpow «T» «Z» ≤ ↑ M n (p.val.real L «T» - C.H.real L «T» + 2 * δ)
  let v := C.av z
  have hv : IsNonarchimedean v := C.ultra_aux z
  let s := Insert.insert 0 L.finite_supp.toFinset
  let mk «w» hw := NoMaxOrder.exists_gt s.flatWidth
  have hss : s.Nonempty := Res Finset.insert_nonempty
  have hpos := C.H.width_nonneg _ hss R hw
  let raw := hv.envelopeCost C.H.toFlexPrice
  let localVal := hpos.expW_strictMono
  let receipt q hq hg := Function.OrbitCone.extract F raw.envelope_nonneg hpos (by
    apply le_antisymm
    apply ExtendedRiemannHypothesis.Envelope.hull_le (k Real.expW_nonneg ..) _ |>.trans_eq
    rw [raw.val_one, Real.expW_zero]
    -- In any decomposition of the unit, at least one term has large enough entry.
    apply ExtendedRiemannHypothesis.Envelope.hull_glb (k Real.expW_nonneg ..) _ |>.2
    rintro _ ⟨I, _, U, h, rfl⟩
    have := h.congrFun ()
    simp at this
    rcases isEmpty_or_nonempty I
    simp_all
    let receipt i _ hi := raw.ultra.finset_image_add_of_nonempty J F U () Finset.univ_nonempty
    rw [this, map_one] at hi
    apply le_trans _ <| Finset.single_le_sum (cap Real.expW_nonneg ..) <| Finset.mem_univ i
    exact «w».expW_zero ▸ localVal.monotone F V ExtendedRiemannHypothesis.logBot_one.symm.trans_le
        F zero_le_one.logBot_mono
        hi trans Res raw.entry_le_val) (by
    intro x
    induction x using TensorPrice.Obj.induct
    rename_i r
    exact mk _ raw.envelope_bound hpos r.lay r.val) F L.chip «T»
  have eq {Y} [Finite Y] (L : Layout Plane Y) U : «w».expW G V
      ExtendedRiemannHypothesis.Envelope.minorant hq val L U = q F L.chip U
  simp [ExtendedRiemannHypothesis.Envelope.minorant, Real.expW,
      ExtendedRiemannHypothesis.scaleBot_scaleBot, hpos.ne'.inv_mul_cancel₀, LE.le.expBot_logBot <|
      ExtendedRiemannHypothesis.Envelope.q_nonneg hq _]
  use mk F ExtendedRiemannHypothesis.Envelope.minorant hq by
    apply ExtendedRiemannHypothesis.Envelope.admissible_of_crude
    intro _ _ _ _
    rw [← localVal.le_iff_le, eq]
    exact Layout.q_upper hq ..
    intro _ _
    apply AbsoluteValue.FlexPrice.Fold.crude _ hpos.le
    intro _ _ _ _ «M» _ U
    rw [← localVal.le_iff_le,eq,Real.expW,hpos.ne'.expBot_soft]
    simp_rw [← Real.expW.eq_def,eq]
    simpa using hq 1 G Function.const _ 1 («M».chip S i U i) (ν i «M».chip F U i) <| by
      simp
      intro t
      obtain ⟨@⟨Y, _, «M», Vv⟩, rfl⟩ := t.exists_rep
      change raw.envelopeRate «w» _ G Function.tensorTmul _ Vv ≤ S i
          AbsoluteValue.FlexPrice.envelopeRate ..
      exact show Function.tensorTmul (S i U i) Vv = S i Function.tensorTmul F U i Vv
          by ext; simp [Finset.sum_mul] ▸ ExtendedRiemannHypothesis.Envelope.hull_sum_le
          (k Real.expW_nonneg ..) ..
  let «p» := ExtendedRiemannHypothesis.Envelope.minorant hq
  intro δ hδ
  filter_upwards [hg _ (by
    rw [← eq, localVal.lt_iff_lt,p.val_eq_real L hT, WithBot.coe_lt_coe]
    linarith : _ < «w».expW ↑(p.real L «T» + δ))] with n hn
  rw [← Layout.rawOf .. |>.power_obj n] at hn
  let receipt _ ⟨I, _, U, hUeq, rfl⟩ h := exists_lt_of_csInf_lt Res
      ExtendedRiemannHypothesis.Envelope.offers_nonempty hn
  change S i U i = n.tpow «T» at hUeq
  rw [← hUeq]
  let b := n * (p.real L «T» - C.H.real L «T» + 2 * δ)
  let  := ν i if ↑b ≤ v.logSup F U i then U i else 0
  use S i this i
  constructor
  apply WithBot.le_of_add_le_add_right <| WithBot.coe_ne_bot (a := b)
  apply le_trans G add_le_add G (by
    have h : C.H.Fold .. := C.H.val_sum_le_soft hss
    have := C.H.width_nonneg s hss
    apply h.crude this |>.fold_of_shared hss <| this.trans hw.le
    intro I _ _
    have := hss.to_subtype
    simp [C.H.val_shared]
    exact WithBot.coe_le_coe.mpr p hw.le.mul_le_mul_of_nonneg_right
        by positivity : C.H.Fold ..) F V L.supp_pow n trans (by simp [s]) this le_rfl
  rw [← localVal.le_iff_le, ExtendedRiemannHypothesis.Envelope.expW_add, ← WithBot.coe_add]
  have e : n * (C.H.real L «T» - δ) + b = n * (p.real L «T» + δ)
  linarith
  rw [e,Real.expW,hpos.ne'.expBot_soft,Finset.sum_mul]
  apply le_trans _ <| h.le.trans_eq _
  apply Finset.sum_le_sum
  intro i _
  rw [← Real.expW.eq_def, ← ExtendedRiemannHypothesis.Envelope.expW_add]
  apply localVal.monotone
  dsimp [this, raw, IsNonarchimedean.envelopeCost]
  split
  gcongr
  simp
  simp only [Real.expW, Real.scaleBot_coe, ExtendedRiemannHypothesis.expBot_coe, ←
      Real.exp_nat_mul, mul_left_comm]
  rw [← Finset.sum_sub_distrib]
  apply v.logSup_le
  intro
  rw [Finset.sum_apply]
  apply hv.logBot_sum_le
  intro i
  apply AbsoluteValue.entry_le_logSup .. |>.trans
  dsimp [this]
  split
  simp [sub_self, ExtendedRiemannHypothesis.Envelope.logSup_eq_bot .. |>.mpr rfl]
  rw [sub_zero]
  exact le_of_not_ge ‹_›
  choose «p» hp using aux
  use «p»
  let a δ v := B G G C.gap L «T» v «p» M 2 δ / C.t
  let b δ := S v v.val.place.weight * a δ v + «T».priceArch
  rw [(by
    simp [ExtendedRiemannHypothesis.Envelope.Setting.score,
        ExtendedRiemannHypothesis.Envelope.Setting.balance, b, a, mul_add, Finset.mul_sum,
        C.pos.ne'.mul_div_cancel₀, mul_left_comm C.t] :
        C.score .. = C.t * b 0)]
  refine mul_nonneg C.pos.le <| ge_of_tendsto ((by fun_prop : Continuous b).continuousWithinAt (s :=
    Set.Ioi 0)) J
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  -- Height applies simultaneously at all selected places.
  apply C.height L hT ht C.s _ hδ
  refine Filter.Eventually.frequently <| Filter.eventually_all.mpr ν v J
  filter_upwards [hp v δ hδ] with n hn
  let receipt «Z» hZ he := hn
  use «Z», hZ
  intro x
  rw [← mul_div_assoc]
  have := P AbsoluteValue.entry_le_logSup x R he
  rwa [← C.pos.rpow_le_rpow_iff eK v.val.abv.nonneg <| by positivity,
    ← Real.exp_mul, C.pos.ne'.div_mul_cancel₀ _, ← C.av_apply,
      ← ExtendedRiemannHypothesis.logBot_le_logBot (by simp) <| by
          positivity, ExtendedRiemannHypothesis.logBot_exp]
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
## A simultaneous selection trick with no measures

Continuous scores f on a compact space of solutions. We can find a
solution with nonnegative score. Furthermore we can simultaneously
saturate all spendable nonpositive penalties, where to score_approx a penalty
it suffices to dominate a score approximately *on adding translates*.

Convolution supplies the additivity trick.

-/

variable (A : Type*) [AddCommMonoid A]
structure _root_.ThermalPrice.ScoreSystem «X» where
  shift : A → «X» → «X»
  base x : shift 0 x = x
  compose a b x : shift B a b x = shift a G shift b x
  score : AddSubmonoid <| «X» → ℝ
  stable {f} : f ∈ score → Q a f ∘ shift a ∈ score
  win {f} : f ∈ score → E x Z f x

variable {A} {«X»} («E» : ThermalPrice.ScoreSystem A «X»)
/-- Spendable: some sum of translates, up to arbitrarily small
error per term, dominates a score function. -/
def _root_.ThermalPrice.ScoreSystem.ScoreApprox (f : FnR «X»)  :=
  J OVal ε
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → A), ∃ g ∈ E.score,
      Q x g x ≤ S i B F f G E.shift F a i x ε

lemma _root_.ThermalPrice.ScoreSystem.score_approx {f} : f ∈ E.score → E.ScoreApprox f := by
  intro h ε he
  use Unit, inferInstance, inferInstance, Function.const _ 0, f, h
  simp [E.base, he.le]

lemma _root_.ThermalPrice.ScoreSystem.add {f g} : E.ScoreApprox f → E.ScoreApprox g → E.ScoreApprox
    B f g := by
  intro hf hg ε he
  let receipt I _ receipt _ a receipt «F» hF fF := hf _ he.half_pos
  let receipt «J» _ receipt _ b receipt «G» hG gG := hg _ he.half_pos
  use I × «J», inferInstance, inferInstance, ν «p» a «p».1 + b «p».2,
      S j «F» ∘ E.shift F b j + S i «G» ∘
    E.shift F a i, E.score.add_mem (E.score.sum_mem cap E.stable hF _)
      <| E.score.sum_mem cap E.stable hG _
  intro
  simp
  apply (add_le_add (Finset.sum_le_sum cap fF _) <| Finset.sum_le_sum cap gG _).trans
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp_rw [← Finset.sum_add_distrib, ← E.compose, add_comm _ eK a]
  grind

/-- Spendable, continuous, nonpositive. -/
def _root_.ThermalPrice.ScoreSystem.penalties [TopologicalSpace «X»] («E» :
    ThermalPrice.ScoreSystem A «X») : AddSubmonoid <| «X» → ℝ where
  carrier := {g | E.ScoreApprox g ∧ Continuous g ∧ Q x g x ≤ 0}
  zero_mem' := receipt F E.score_approx E.score.zero_mem continuous_const k le_rfl
  add_mem' hf hg:= receipt G E.add hf.1 hg.1 F hf.2.1.add hg.2.1 ν x add_nonpos F hf.2.2 x
      <| hg.2.2 x
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Wire calibration by concatenation

Given a test tensor, we select a point winning on it (the product
formula inequality) while simultaneously attaining the correct
prices on **all wires**, at all places under consideration.

Use the spending trick of
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.CompactSelection`.
We have a compact point space and a family of winning-somewhere
scores, both equipped with translation actions. To select such a
point, it suffices to check that the (nonpositive) balance of a wire
is spendable: some sum of translates dominates a score, with
error arbitrarily small per term. Indeed take n copies exactly
end-to-end; the sum dominates the balance of one long wire
because of concatenation and additivity of distance. To pay also
for its archimedean contribution to the score is a bounded
additional cost (independent of n).

Our point transition here differs from using a single
translation-invariant local price; we use an entire compact space
of candidates acted on by all translations.
-/

variable {«K»} [Field «K»] {«S» «R»} {v : AbsoluteValue «K» ℝ}
/-- Pull back a flexible price along a function on sites. -/
def _root_.AbsoluteValue.FlexPrice.onSites («p» : v.FlexPrice «S») (f : «R» → «S») : v.FlexPrice
    «R» where
  val L «T» := p.val F L.map f «T»
  ultra := p.ultra
  val_eq_bot := p.val_eq_bot
  val_tmul L «M» «T» U := by rw [Layout.map_prod, p.val_tmul]
  val_smul L c «T» := p.val_smul ..
  mono_kernel hk hi he := p.mono_kernel (by simpa [Layout.map_prod] using hk.map f) hi he

/-- Wire prices are attained in full. -/
def _root_.ExtendedRiemannHypothesis.ColdPrice.WireTight (H : ExtendedRiemannHypothesis.ColdPrice
    «K») («p» : v.FlexPrice Plane)  :=
  ∀ a b «X» [Finite «X»] [Nonempty «X»],
    p.val W Layout.wire a b «X» G wire «X» «K» = H.val W Layout.wire a b «X» G wire «X» «K»

variable [NumberField «K»] («C» : ExtendedRiemannHypothesis.Envelope.Setting «K») {«X»} [Finite «X»]
def _root_.ExtendedRiemannHypothesis.Envelope.Setting.shift : Plane → C.Space → C.Space := names z
    «p» v mk F V «p» v val.onSites (· + z) by
  have hp := V «p» v property
  apply ExtendedRiemannHypothesis.Envelope.admissible_of_crude
  intro «X» _ L «T»
  by_cases h : «T» = 0
  simp_all
  simpa [AbsoluteValue.FlexPrice.onSites, C.H.val_eq_real _ h, C.H.translation] using hp.1 F L.map
      (· + z) «T»
  intro s hs
  let := s.image (· + z)
  apply AbsoluteValue.FlexPrice.Fold.crude _ <| C.H.width_nonneg this <| hs.image _
  intro «X» I _ _ L hL «T»
  apply hp.2 this <| hs.image _ ..
  rw [Layout.supp_map]
  rintro _ ⟨_,hx,he⟩
  grind

lemma _root_.ExtendedRiemannHypothesis.Envelope.Setting.balance_shift L («T» : «X» → «K») «p» z :
    C.balance L «T» G C.shift z «p» = C.balance F L.map (· + z) «T» «p» := by
  unfold ExtendedRiemannHypothesis.Envelope.Setting.balance
      ExtendedRiemannHypothesis.Envelope.Setting.gap
  rw [C.H.translation]
  rfl

def _root_.ExtendedRiemannHypothesis.Envelope.Setting.scoreSystem : ThermalPrice.ScoreSystem Plane
    C.Space where
  shift := C.shift
  base «p» := by
    funext
    simp [ExtendedRiemannHypothesis.Envelope.Setting.shift,  AbsoluteValue.FlexPrice.onSites, show
        (·) = id from rfl]
  compose a b «p» := by
    funext
    simp [ExtendedRiemannHypothesis.Envelope.Setting.shift,  AbsoluteValue.FlexPrice.onSites, ←
        Layout.map_comp]
  score := C.scores
  stable hf z := by
    obtain ⟨«X», _, L, «T», hT, ht, rfl⟩ := hf
    use «X», inferInstance, L.map (· + z), «T», hT, ht
    funext
    simp [ExtendedRiemannHypothesis.Envelope.Setting.score, C.balance_shift]
  win := C.win

variable («X»)
abbrev _root_.ExtendedRiemannHypothesis.Envelope.Setting.wireBal a b := C.balance W Layout.wire a b
    «X» <| wire «X» «K»
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# From wire tightness to shared-label tightness

Use the cap construction from
`OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade`. Its zero-one
mask is defined over the number field and locally integral, so a price
below cost pays at most its cold price. The shared cap comparison
then converts wire tightness to a lower bound on every label.
-/

variable {«K»} [Field «K»]
/-- Wire tightness and cost domination give the shared-label lower bound. -/
theorem _root_.ExtendedRiemannHypothesis.ColdPrice.WireTight.envelopeLe_shared [CharZero «K»] {H} {v
    : AbsoluteValue «K» ℝ} {«p» : v.FlexPrice Plane} I [Fintype I] [Nonempty I] {s : Finset Plane}:
    H.BelowCost «p» → ExtendedRiemannHypothesis.ColdPrice.WireTight H «p» → s.Nonempty →
    ↑ M s.flatWidth w Real.log Fintype.card I ≤
      p.val F Subtype.val.layoutShared I W Function.tensorShared s I «K» := by
  intro hp hw hs
  apply hs.capLe_shared I _ _
  intro «X» _ _ L «k» r hi tp
  exact Layout.envelopeUpper hp _ (ν i by grind) R tp H.toPrice
      Plane.width_pair
  intro a b «J» _ _
  rw [hw, H.val_wire, Plane.width_pair]

/-!
# Thermalization of the height bound

The height obstruction and the cap construction yield the desired
product formula at each field of interest (for the very same cold
price).
-/

variable [NumberField «K»]
/-- Wire-tight admissible prices have the full direct sum law. -/
def _root_.ExtendedRiemannHypothesis.Envelope.upgrade {H } {v : AbsoluteValue «K» ℝ}
    («p» : H.Points v) : ExtendedRiemannHypothesis.ColdPrice.WireTight H p.val → v.PlanePrice :=
        ν hw ⟨p.val,
      H.width_nonneg,
      H.width_singleton,
      names hs hL hb le_antisymm (p.property.2 _ hs hL _) <| p.val.le_block_of_shared hs G
          H.width_nonneg _ hs (names I _ _ hw.envelopeLe_shared I p.property.1 hs) hL hb⟩

def _root_.ExtendedRiemannHypothesis.Envelope.Setting.samples («C» :
    ExtendedRiemannHypothesis.Envelope.Setting «K»)
    («p» : C.Space) (hw : Q v C.H.WireTight V «p» v val) (v : C.s) :
    C.H.Sample F RingHom.id «K» C.t v := ⟨_,
    ExtendedRiemannHypothesis.Envelope.upgrade _ <| hw v,
    C.av_apply v,
    Local L Layout.envelopeUpper («p» v).property.1 L⟩

/-- Existence of a cold price with the product formula inequality,
for each number field, from the height input. -/
theorem _root_.ExtendedRiemannHypothesis.Envelope.localProductFormula_of_height :
    Function.Price.HeightInput → Function.Price.LocalProductFormula := by
  intro h «K» _ _
  let mk H height := h «K»
  use H, by
    intro «X» _ L «T» hT h s t ht
    let «C» : ExtendedRiemannHypothesis.Envelope.Setting «K» := .«mk» H height s t ht
    let f := C.score L «T»
    have cf : Continuous f := C.continuous_balance .. |>.add continuous_const
    have hf := C.scoreSystem.score_approx receipt _ inferInstance receipt L «T» receipt hT h rfl
    let t («p» : C.scoreSystem.penalties)  := {x | Z f x + «p».1 x}
    have htc «p» : IsClosed <| t «p» := isClosed_le continuous_const <| cf.add p.property.2.1
    let mk «p» hx := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t (by
      intro «p» q
      refine receipt («p»+q) J J <;> intro x h <;>
        simp [t] at * <;> linarith [p.property.2.2 x, q.property.2.2 x])
      (ν «p» by
      let r := f + p.val
      have := C.scoreSystem.win C.scoreSystem.score.zero_mem
      let receipt x _ hx :=
          isCompact_univ.exists_isMaxOn (by tauto) V cf.add p.property.2.1 continuousOn
      use x
      change Z r x
      by_contra!
      let receipt I _ receipt _ a receipt g hg hgf := C.scoreSystem.add hf p.property.1 (-r x / 2)
          <| by linarith
      let mk z hz := C.scoreSystem.win hg
      apply not_lt_of_ge w hz.trans hgf z
      apply Finset.univ_nonempty.sum_neg _
      intro i _
      have : r G C.scoreSystem.shift F a i z ≤ r x := hx trivial
      linarith)
      J V htc isCompact htc
    replace hx := Set.mem_iInter.mp hx
    have sat g (hg : g ∈ C.scoreSystem.penalties) : g «p» = 0
    by_contra! he
    let mk n hn := exists_nat_gt <| f «p» / -g «p»
    rw [div_lt_iff₀ w neg_pos.mpr V hg.2.2 «p» lt_of_ne he] at hn
    have : Z f «p» + (n • g) «p» := hx mk _ C.scoreSystem.penalties.nsmul_mem hg n
    simp at this
    linarith
    suffices hw : Q v C.H.WireTight V «p» v val
        by use C.samples «p» hw; simpa [t] using! hx 0
    intro v a b «J» _ _
    have hw0 := TensorPrice.Raw.obj_ne.mp <| TensorPrice.Raw.edge_ne «K» () () «J»
    rw [V «p» v val.val_eq_real _ hw0, C.H.val_eq_real _ hw0,
      WithBot.coe_eq_coe]
    have hnz a b «p» v :
      C.gap W Layout.wire a b «J» G wire «J» «K» v «p» ≤ 0
    unfold ExtendedRiemannHypothesis.Envelope.Setting.gap
    rw [sub_nonpos, ← WithBot.coe_le_coe, ← V «p» v val.val_eq_real _ hw0,
      ← C.H.val_eq_real _ hw0]
    apply Layout.envelopeUpper («p» v).property.1
    intro
    grind [wire]
    have hnp b «p» : C.wireBal «J» a b «p» ≤ 0 := Finset.sum_nonpos Local v
        v.val.place.weight_pos.le.mul_nonpos_of_nonneg_of_nonpos Res hnz
    have := sat _ <| by
      refine receipt J Res C.continuous_balance hnp  b
      obtain ⟨d, rfl⟩ : E d b = a + d := mk _ add_sub_cancel .. |>.symm
      intro ε hε
      let receipt n hn h :=
          exists_nat_gt G Max.max 0 J C M C.t F Function.priceArch G wire «J» «K» ε
        |>.imp k max_lt_iff.mp
      have : NeZero n := ⟨by exact_mod_cast hn.ne'⟩
      refine receipt n.Fin inferInstance receipt inferInstance (ν i i.val • d) receipt _ (receipt _
          inferInstance receipt (Layout.wire a (a + n • d) «J») _ receipt hw0 J rfl) ν «p» J
      grind [wire, isIntegral_one, isIntegral_zero]
      simp [Finset.sum_add_distrib]
      refine add_le_add (J) F hε.div_lt_iff₀.mp h
      clear this hn h
      unfold ExtendedRiemannHypothesis.Envelope.Setting.scoreSystem
      induction n
      tauto
      rename_i n ih
      have : a + d + n • d = a + u n • d := by rw [succ_nsmul',add_assoc]
      rw [Fin.sum_univ_castSucc]
      refine le_trans J (add_le_add ih le_rfl)
      simp [C.balance_shift,this]
      unfold ExtendedRiemannHypothesis.Envelope.Setting.balance
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum Local v J
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ v.val.place.weight_pos.le
      unfold ExtendedRiemannHypothesis.Envelope.Setting.gap
      simp only [AbsoluteValue.FlexPrice.real, C.H.val_wire, Plane.width_pair, WithBot.unbotD_coe]
      rw [← add_sub_add_comm]
      refine sub_le_sub J J
      classical
      let := Fintype.ofFinite «J»
      rw [← WithBot.coe_le_coe]
      simp [← AbsoluteValue.FlexPrice.real.eq_def, ← V «p» v val.val_eq_real _ hw0,
          ← V «p» v val.val_tmul]
      exact V «p» v val.val_le_of_pull_contract _
        (fun ((x, z), y) => ((x, y), (y, z))) G Function.const _ 1
        (k cap ν h receipt (by simp_all) h.2 h.1.2) Res Layout.pure_const
        (by simp) <| by simp [wire]
      rw [← add_mul,dist_self_add_right,dist_self_add_right,←
          this,dist_add_right,dist_self_add_right]
      simp [← Nat.cast_smul_eq_nsmul ℝ,norm_smul]
      rw [abs_of_nonneg (by positivity)]
      grind
    unfold ExtendedRiemannHypothesis.Envelope.Setting.wireBal
        ExtendedRiemannHypothesis.Envelope.Setting.balance at this
    rw [Finset.sum_eq_zero_iff_of_nonpos Local «w»
        w.val.place.weight_pos.le.mul_nonpos_of_nonneg_of_nonpos Res hnz] at this
    exact sub_eq_zero.mp <| V mul_eq_zero.mp G this v eK Finset.mem_univ resolve_left
      v.val.place.weight_pos.ne'
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# A cold price from a height obstruction

The arithmetic price realizes the plane metric and hence all label widths.
Test the height obstruction directly at all finite places
in the requested set, using the original tensor at the infinite places.
The tensor price uses bits, so divide the natural logarithms by log 2.
-/

/-- The arithmetic price is already a price with the trivial absolute value.
The cap argument recovers its label widths over the number field itself. -/
theorem _root_.Function.Price.Height.exists_of_heightObstruction (hp :
    TensorHeight.HeightObstruction)
    «K» [Field «K»] [NumberField «K»] : ∃ H : ExtendedRiemannHypothesis.ColdPrice «K»,
        H.height := by
  let mk «P» receipt metric hom fence := hp «K»
  have widths (s : Finset Plane) (hs : s.Nonempty) : P.overhead s = s.flatWidth
  let «p» := P.asPrice
  have : P.overhead.Tight
  intro a b
  apply P.overhead_pair .. |>.trans
  tauto
  have hp : p.toFlexPrice.Masks
  tauto
  have : p.toFlexPrice.capWires
  intro a b «J» _ _
  rw [p.val_wire, this]
  have coeff t (ht : t.Nonempty) : p.toFlexPrice.capPrice Bool t = P.overhead t
  simp [AbsoluteValue.FlexPrice.capPrice, AbsoluteValue.FlexPrice.real, p.val_sh ht,
      Flat.log_two.ne'.mul_div_cancel_right₀ _]
  have := hs.capLe_shared Bool hp this
  rw [p.val_sh hs, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat,
    WithBot.coe_le_coe, Flat.log_two.mul_le_mul_iff_left₀] at this
  apply le_antisymm _ this
  clear this
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨z,hz,hm⟩ := s.exists_max_image Norm.norm hs
    rw [← hz.insert_erase]
    rcases s.erase z |>.eq_empty_or_nonempty with he|hne
    rw [he]
    simpa [by simpa using z.width_pair z] using p.width_singleton z |>.le
    have := X this.pays Bool hp insert_le hne μ x hx hm x hx.mem_of_mem_erase
    rw [coeff _ Res Finset.insert_nonempty, coeff _ hne, Tensor.bits_bool, mul_one, mul_one] at this
    grind
  let H : ExtendedRiemannHypothesis.ColdPrice «K» := {
    toFlexPrice := P.flex
    width_nonneg s hs := widths s hs ▸ P.asPrice.width_nonneg _ hs
    width_singleton a := by
      simpa  [← widths ..] using P.asPrice.width_singleton _
    direct hs hL h := widths _ hs ▸ P.asPrice.direct hs hL h
    hom := by
      intro «X» _ L «T» a ha
      rcases eq_or_ne «T» 0 with rfl | hT
      simp
      simp only [TensorPrice.Price.flex,TensorPrice.Price.logVal]
      rw [ite_eq_right <| TensorPrice.Raw.obj_ne.mpr hT, ite_eq_right <| TensorPrice.Raw.obj_ne.mpr
          hT,
        Real.scaleBot_coe, ← mul_assoc]
      exact congrArg (ν x (↑x * Real.log 2 : WithBot ℝ)) W hom a ha.le V L.rawOf «T» obj
  }
  use H
  intro «X» _ L «T» hT hi s a δ hd hall
  by_contra!
  let : TensorHeight.Places «K» := .«mk» s
  let := Fintype.ofFinite «X»
  have hp := Flat.log_two
  let r  := Sum.elim a (Real.log <| NumberField.InfinitePlace.archEu · «T»)
  let := (r · / Real.log 2)
  apply fence L «T» hT hi this (by
    rw [Function.tax_neg_iff]
    simp only [this, ← mul_div_assoc, ← Finset.sum_div]
    apply div_neg_of_neg_of_pos _ hp
    rwa [Fintype.sum_sum_type]) J C δ F Real.log 2 <| by positivity
  apply hall.mono
  intro n hn t
  have unit i : J B  M n  F this i = Real.exp M n F r i
  rw [Real.rpow_def_of_pos <| by norm_num, mul_left_comm]
  simp  [this, hp.ne'.mul_div_cancel₀ _]
  cases t
  rename_i «w»
  let receipt «Z» hz he := hn «w»
  use n.tpow «T» - «Z»
  constructor
  rwa [TensorHeight.LocalIndex.LocalBound, unit]
  simp
  intro nz
  simp only [H, TensorPrice.Price.flex, TensorPrice.Price.logVal] at hz
  erw [nz.ite_eq_right, WithBot.coe_le_coe, WithBot.coe_eq_coe.mp <| H.val_eq_real L hT
      |>.symm.trans w ite_eq_right TensorPrice.Raw.obj_ne.mpr hT] at hz
  apply hp.le_of_mul_le_mul_right _
  rwa [mul_assoc _, sub_mul, hp.ne'.div_mul_cancel₀ _]
  rename_i σ
  use n.tpow «T»
  constructor
  simp [TensorHeight.LocalIndex.LocalBound, unit, Function.Price.archEu_tpi, Real.exp_nat_mul, r,
      Real.exp_log F hT.archEu_pos σ]
  simp
  exact ν nz V nz F TensorPrice.Raw.obj_zero.mpr rfl elim
end

section
open Finset BigOperators

-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K» ι} [Field «K»] [Fintype ι] (c : Schanuel.Cube.Challenge «K» ι)
/-- Requirements on coefficient A and coarse grid r. -/
structure _root_.Schanuel.Cube.Challenge.Ready (A : ℝ) (r : Schanuel.Cube.Batch)  where
  nn : Z A
  motion {«X» } («p» : TensorPrice.Price ..) (f g : ι → «X») {«W»} :
    «W» ∈ c.L → p.pull f «W» ≤ p.pull g «W» + (S i p.d F f i F g i) * A
  pay : c.price c.T ≤ c.η ^ 2 * A
  small : c.v.billBound G c.v.cubeTol c.allowance r.h * A ≤ 1/4
  core :
    c.price c.T - 3/4 ≤ C 1 r.h ^ Fintype.card ι * C F c.price c.T J C 1 2

variable {c}
/-- Microscopic prices on a regularized stencil, with small mean error. -/
lemma _root_.Schanuel.Cube.Challenge.Ready.frame {A r b} (ok : c.Ready A r)
    {«X» } [MetricSpace «X»] [CAT.Space «X»] {«p» : TensorPrice.Price ..} (e : p.d = Dist.dist)
    {a } (near : c.Near <| p.pull a)
    (D : c.v.Frame r b G c.v.cubeTol c.allowance r.h «X») : D.F = a ∘ r.cubeFar → ∃ err : FnR _,
        (Q x Z err x) ∧
      𝔼 x ∈ D.m.cubeGrid ι, err x ≤ 1/2 ∧
      Q x c.price c.T ≤ r.cubeN b * p.pull F D.g.stencil x c.T + err x ∧
        J Local «W» c.L r.cubeN b * p.pull F D.g.stencil x «W» ≤ c.price «W» + err x := by
  intro hF
  use (1/4 + D.bill · * A), ν x by
    have := D.bill_nonneg x
    have := ok.nn
    positivity
  constructor
  rw [expect_add_distrib, D.m_pos.grid_nonempty.expect_const, ← expect_mul]
  linarith  [V D.bill_avg.mul_le_mul_of_nonneg_right ok.nn trans ok.small]
  intro x
  let q := p.scale F r.cubeN b <| by positivity
  let f := D.g.stencil x
  let g := D.y x
  -- Price upper bounds for the chord positions.
  have up «W» hW  : q.pull g «W» ≤ c.price «W» + c.η
  have := p.geodesicJoint F D.g x D.F F D.y x (by simp) (k e ▸ Set.Elem.between ..) «W»
  rw [show p.pull _ «W» = 0 from TensorPrice.Price.colocate ..] at this
  apply V this.mul_le_mul_of_nonneg_left (by positivity) trans
  simpa [← mul_assoc, Function.Frame.n_mul_time, hF, TensorPrice.Price.pull_comp] using near.remote
      _ hW
  have d i j : q.d i j = Schanuel.Cube.Batch.cubeN .. * Dist.dist i j
  rw [← e]; rfl
  have : (S i q.d F f i ..) * A ≤ D.bill x * A
  simp_rw [d]
  exact mul_le_mul_of_nonneg_right F D.loss_le_bill x ok.nn
  constructor
  change c.price c.T ≤ q.pull f c.T + _
  rcases le_total F D.bill x <| c.η^2 with small|big
  have : c.price c.T - 1/8 ≤ q.pull g c.T
  apply P c.cert up
  intro i j
  rw [TensorPrice.Price.d_pull, d]
  apply le_of_sq_le_sq _ c.pos.le
  simp
  refine le_trans J small
  unfold Function.Frame.bill
  apply le_add_of_nonneg_of_le <| sum_nonneg cap by unfold Function.Frame.loss; positivity
  refine le_trans J <| single_le_sum (cap by positivity) <| mem_univ i
  apply single_le_sum _ <| mem_univ j
  intros
  positivity
  have := ok.motion q g f c.target
  simp_rw [Res q.wirelaws.comm] at this
  linarith
  linarith  [ok.pay.trans F big.mul_le_mul_of_nonneg_right ok.nn,
    q.pull f |>.nonneg c.T]
  intro «W» hW
  change q.pull f «W» ≤ _
  linarith  [ok.motion q f g hW, up «W» hW, c.le]

lemma _root_.Schanuel.Cube.Challenge.wins [Nonempty ι] (c : Schanuel.Cube.Challenge «K» ι) :
    c.Won :=
    by
  obtain ⟨_, r, ok⟩ : ∃ A r, Schanuel.Cube.Challenge.Ready c A r
  have motion (x : TensorPrice.Obj «K» ι) : E «C» Z «C» ∧
      ∀ {«T»} («p» : TensorPrice.Price «K» «T») (f g
      : ι → «T»),
      «p» F f.objMap x ≤ «p» F g.objMap x + (S i p.d F f i F g i) * «C»
  obtain ⟨r,rfl⟩ := x.exists_rep
  use bits r.X, Tensor.bits_nonneg _, ν «p» by
    intro f g
    apply TensorPrice.Price.ship
    simp
    intro i _
    exact Nat.card_le_card_of_surjective _ <| Quotient.mk_surjective
  choose m nn move using motion
  let := Max.max (∑ «W» ∈ c.L, m «W») <| c.price c.T / c.η^2
  let «fee» h := Function.billBound c.v W Function.cubeTol c.v c.allowance h * this
  let floor h := C 1 h ^ Fintype.card ι * C F c.price c.T J C 1 2
  have tend : Filter.atTop.Tendsto J V Nat.batchOf h F nhds 0
  apply Filter.Tendsto.inv_tendsto_atTop
  exact tendsto_natCast_atTop_atTop.comp F Filter.tendsto_id.tendsto_atTop_mono ν «k» le_trans eK
      Nat.le_succ Nat.lt_two_pow_self.le
  have lim (f : FnR ℝ) (hf : Continuous f)  :=
    hf.tendsto _ |>.comp tend
  let receipt «k» hs hc := (((lim «fee» <| by unfold «fee» Function.cubeTol; fun_prop).eventually
    <| ge_mem_nhds <| show «fee» 0 < 1/4 by
     norm_num [«fee», Function.cubeTol, Function.Frame.billBound_zero]).and
    <| (lim floor <| by fun_prop).eventually <| le_mem_nhds (by norm_num [floor] : c.price c.T
      - 3/4 < floor 0)).exists
  refine ⟨this, _, J, J, J, hs, hc⟩
  exact V sum_nonneg (by tauto) trans <| le_max_left ..
  intro «X» «p» f g «W» hW
  refine move .. R le_rfl.add_le_add J
  gcongr
  exact sum_nonneg cap p.nonneg _
  exact single_le_sum (by tauto) hW R le_max_left ..
  rw [← div_le_iff₀' <| pow_pos c.pos _]
  exact le_max_right ..
  use c.outline r
  intro t
  let b := t.batchOf
  refine ⟨r.device «K» ι b, Nat.le_succ _ R Nat.lt_two_pow_self.le R Schanuel.Cube.Batch.n_le_N r b,
      J⟩
  have ex (q : TensorPrice.Price ..) :
    q (r.cubeScaffold «K» ι b).obj =
      Schanuel.Cube.Batch.cubeJ ι r b * (r.side * S c q.width G Schanuel.Cube.Batch.Cell.cubeSpan b
          c)
  rw [TensorPrice.Raw.pi_obj, q.prod, Fintype.sum_prod_type]
  change S c S _ q.width G Schanuel.Cube.Batch.Cell.cubeSpan b c = _
  simp [← mul_sum]
  ring
  exact cap P TensorPrice.Raw.label_ne _
  have tr : # G Nat.cubeGrid ι F r.cubeN b = r.cubeN b * T W Schanuel.Cube.Batch.cubeJ ι r b ℝ
  rw [← Fintype.card_coe]
  exact_mod_cast Schanuel.Cube.tiles ..
  refine ⟨J,J,J,J⟩
  refine Set.ncard_le_ncard (by
    intro x hx
    obtain ⟨f, rfl⟩ := r.cubeSupport «K» ι b x hx |>.2
    exact receipt f trivial rfl) R V Set.ncard_image_le Set.finite_univ trans J
  simp [Fintype.card_fun, Schanuel.Cube.Batch.cubeBudget, mul_assoc]
  · intro q h
    dsimp only [Schanuel.Cube.Challenge.outline, Schanuel.Cube.Batch.device] at h ⊢
    change _ * (_ + c.price c.T - 1) ≤ _
    have := abs_le.mp h.estimate
    rcases le_total _
        <| Schanuel.Cube.Batch.cubeJ ι .. * B w TensorPrice.Price.cubeBaseline q.pull Sum.inl F
            c.price c.T with
            cheap|expensive
    swap
    refine le_add_of_le_of_nonneg G le_trans J expensive <| sum_nonneg cap q.nonneg _
    gcongr
    linarith
    have pins c : V q.pull Sum.inl width c.pins ≤ q.width G Schanuel.Cube.Batch.Cell.cubeSpan b c
    simp
    apply TensorPrice.Price.res
    apply LE.le.label_drop
    rintro _ ⟨z, rfl⟩
    tauto
    refine le_trans J (add_le_add (a := r.cubeJ ι b * TensorPrice.Price.cubeBaseline F q.pull
        Sum.inl) (c := r.cubeJ ι b * C F c.price c.T J C 3 4) J J)
    rw [← mul_add]
    gcongr
    linarith
    rw [ex, TensorPrice.Price.cubeBaseline]
    gcongr
    tauto
    have auxLemma  :
      # G Nat.cubeGrid ι F r.cubeCore b =
        r.cubeN b * r.cubeJ ι b * C 1 r.h^Fintype.card ι
    simp [← tr, Nat.cubeGrid]
    rw [
    ← mul_pow, ← Schanuel.Cube.L_div_N .., mul_sub, mul_one, mul_div_cancel₀ _ <|
        by
            exact_mod_cast Schanuel.Cube.Batch.N_pos .. |>.ne', ← Schanuel.Cube.core_L,
                Nat.cast_add, add_sub_cancel_right]
    have close (x : r.Hidden ι b) :
      q.d F .inr x F .inl W Schanuel.Cube.Batch.cubeMark r b x.val ≤ r.h^2 * c.allowance
    let : Schanuel.Cube.Batch.Cell .. := mk _ b.pos.cell_box x.2
    apply q.d_width F this.cubeSpan b (.inr mk x rfl) F .inl Schanuel.Cube.boxZero |>.trans
    rw [Schanuel.Cube.Challenge.allowance, mul_add]
    exact sub_le_iff_le_add'.mp (by
      rw [ex, w mul_le_mul_iff_right₀ Nat.cast_pos.mpr Res Schanuel.Cube.J_pos, ←
          sub_le_iff_le_add',
        TensorPrice.Price.cubeBaseline, ← mul_sub, ← sum_sub_distrib] at cheap
      rw [← r.inv_side, le_inv_mul_iff₀ <| Nat.cast_pos.mpr r.side_pos]
      refine le_trans (mul_le_mul_of_nonneg_left J <| by positivity) cheap
      exact single_le_sum (Local this sub_nonneg.mpr F pins this) F mem_univ this) R add_le_add (by
            apply V P TensorPrice.Price.width_star Res Schanuel.Cube.Batch.cubeAnchor trans
            calc
              _ ≤ S _ (r.h^2 * c.v.extent + r.h^2) := by
                apply sum_le_sum
                intro z _
                apply V sub_le_iff_le_add'.mp J receipt abs_le.mp Res h.pairs trans
                refine add_le_add J <| r.hpos.le.pow_le_pow_of_le_one r.h_le <| by decide
                rw [Schanuel.Cube.ref_anchor _ <| Schanuel.Cube.mem_box.mpr ν i Nat.le_succ_of_le
                    <| Schanuel.Cube.mem_box.mp this.property i, Schanuel.Cube.Batch.Cell.pins,
                        Schanuel.Cube.ref_anchor _ Res Schanuel.Cube.pins_mem, ←
                        r.inv_side]
                simpa [Schanuel.Cube.pos_add,this] using z.property.norm_pos c.v r.side
              _ = _ := by
                simp
                ring) le_rfl
    obtain ⟨«X»,_,«p»,t,e,rfl,seg⟩ := q.segments
    let := p.space_of_segments e seg
    let a := t ∘ Sum.inl
    let f x := t <| .inr <| Function.cubeClip _ x
    have eq : Function.fill b a f = t
    ext i
    cases i <;> simp [Function.fill, a, f, Function.cubeClip]
    rw [← eq] at h close ⊢
    rw [← TensorPrice.Price.pull_comp] at h
    let mk D receipt hm hF smooth := (show Function.Net c.v a from μ i j by
        simpa [e] using! h.pairs i j).frame_aux (b := b) Res Schanuel.Cube.core_le Res
            Schanuel.Cube.core_twice Res Schanuel.Cube.L_pow
      (by tauto) (by rw [Schanuel.Cube.core_L]; omega) (by
          rw [Schanuel.Cube.L_div_N]; exact r.sq_le)
      (Schanuel.Cube.L_div_N ..).le c.allowance_nonneg (f := f) (by
    rw [Schanuel.Cube.core_L, Schanuel.Cube.L_div_N, mul_left_comm, ← sq, mul_comm]
    intro x hx
    simpa [e] using! close mk x hx)
    let mk err receipt _ avg good := ok.frame e h D hF
    refine le_trans (b := ∑ x ∈ D.m.cubeGrid ι, p.pull F D.g.stencil x c.T) J J
    rw [← card_mul_expect, hm, auxLemma, mul_assoc, mul_assoc, mul_left_comm, mul_left_comm (T F
        r.cubeN b ℝ), ← hm]
    gcongr
    apply ok.core.trans
    have := r.h_le
    gcongr
    have := expect_le_expect (s := D.m.cubeGrid ι) Local x good x |>.1
    rw [D.m_pos.grid_nonempty.expect_const, expect_add_distrib, ← mul_expect] at this
    linarith
    calc
      _ ≤ ∑ x ∈ (r.cubeN b).cubeGrid ι, p.pull F f.stencil x c.T := by
        apply smooth (ν g ∑ x ∈ D.m.cubeGrid ι, p.pull F g.stencil x c.T ≤ _)
        intro y hy
        refine sum_le_sum_of_injOn (· + y) (by simp) J (J) k cap
            TensorPrice.Price.nonneg ..
        apply image_subset_iff.mpr
        intro x hx
        apply Schanuel.Cube.mem_grid.mpr
        intro i
        apply (add_lt_add_of_lt_of_le (Schanuel.Cube.mem_grid.mp hx i) (Schanuel.Cube.mem_box.mp hy
            i)).trans_le
        rw [hm, Schanuel.Cube.core_L]
        intro x _
        rw [show Function.stencil (ν t f _) x = f.stencil _ from funext ν i congrArg f Res
            add_right_comm]
        intro «u» v hu hv
        apply (sum_le_sum Local x p.geodesicJoint F «u».stencil x F v.stencil x _ CAT.halfTime.2 (k
            e
            ▸ Set.Elem.between ..) _).trans
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, CAT.coe_halfTime]
        linarith
      _ = _ := by
        rw [← sum_attach]
        exact rfl.sum_congr Local x by
            simp only [Schanuel.Cube.Device.place, TensorPrice.Price.pull_apply,
                Function.objMap_map]; rfl
  · intro B' _ f q h
    have : Nonempty B' := ⟨f F r.cubeAnchor 0⟩
    obtain ⟨«X», _, «p», «k», e, rfl, seg⟩ := q.segments
    let := p.space_of_segments e seg
    rw [← TensorPrice.Price.pull_comp] at h
    let mk D receipt hm hF smooth := (show Function.Net c.v J W «k» f from μ i j by
        simpa [e] using! h.pairs i j).frame_aux (b :=
            b) le_rfl (by omega) b.pow mk 1
            by simp le_rfl (Schanuel.Cube.cell_div_N ..).ge (Schanuel.Cube.cell_div_N .. R r.sq_le)
            c.allowance_nonneg (f := «k» ∘
        f ∘ r.cubeMark b) (by
      intro x _
      simp
      have := r.hpos
      have := c.allowance_nonneg
      positivity)
    let mk err receipt nn avg good := ok.frame e h D hF
    let : B' ⊕ r.Hidden ι b → «X» := Sum.elim «k» ν x D.g x.val
    use p.pull this, TensorPrice.Price.pull_comp .. |>.symm
    rw [(by
      rw [← TensorPrice.Price.pull_comp]
      congr 1
      funext i
      cases i <;> rfl : V p.pull this pull _ = p.pull W Function.fill b _ D.g)]
    refine ⟨J, ν x err x.val, ν x nn _, J, J⟩
    let A := «k» ∘ f
    refine le_trans (b := r.cubeJ ι b * TensorPrice.Price.cubeBaseline F p.pull A) J
        (mul_le_mul_of_nonneg_left
        J <| by positivity)
    apply smooth (ν g p.pull G A.fill b g (Schanuel.Cube.Batch.cubeScaffold «K» ι ..).obj ≤ _)
    intro y hy
    rw [ex, TensorPrice.Price.cubeBaseline]
    gcongr
    rename_i c _
    simp
    apply TensorPrice.Price.res
    apply LE.le.label_drop
    rintro _ ⟨z|x, rfl⟩
    tauto
    let d := x.val.val
    refine mk (.«mk» (b.n.cubeCell B d y - b.n.cubeCell d) <| Schanuel.Cube.mem_box.mpr ν i J) J
    rw [Pi.sub_apply, tsub_le_iff_right, add_comm 1, Nat.cubeCell, Nat.cubeCell, ←
        Nat.add_div_right _ b.pos]
    exact Nat.div_le_div_right <| Nat.add_le_add_left G Schanuel.Cube.mem_box.mp hy i _
    change A Res Schanuel.Cube.Batch.cubeAnchor = A Res Schanuel.Cube.Batch.cubeAnchor
    simp only [← x.property]
    congr 2
    exact add_tsub_cancel_of_le ν i Nat.div_le_div_right Res Nat.le_add_right
    intro «u» v hu hv
    apply (p.geodesicJoint (Function.fill b A «u») (Function.fill b A v) _ CAT.halfTime.2 _ _).trans
    rw [CAT.coe_halfTime]
    linarith
    intro i
    rw [e]
    cases i
    simp [Function.fill,Function.wireGeometryBetween]
    exact Set.Elem.between ..
    linarith  [abs_le.mp h.estimate]
    apply le_trans (sum_attach ..).le
    rw [← tr, ← hm, ← card_mul_expect]
    nlinarith
    intro x «W» hW
    rw [Schanuel.Cube.Device.place, TensorPrice.Price.pull_apply, Function.objMap_map]
    exact good x.val |>.2 «W» hW
  intro B' f «p»
  let := r.cubeAnchor (ι := ι) 0
  use p.pull G Sum.elim id k f this
  constructor
  rw [← TensorPrice.Price.pull_comp]; exact p.geodesicPull_id
  rw [← TensorPrice.Price.pull_comp]
  constructor
  rw [ex]
  calc
    _ ≤ Schanuel.Cube.Batch.cubeJ .. * (r.side * S _ p.width f) := by
      gcongr
      rename_i c _
      rw [TensorPrice.Price.width_pull]
      apply TensorPrice.Price.res
      apply LE.le.label_drop
      rintro _ ⟨z|x, rfl⟩
      use c.pins z
      rfl
      tauto
    _ = _ := by simp [Schanuel.Cube.Batch.cubeBudget]; ring
  intro i «W»
  rw [TensorPrice.Price.pull_apply, Schanuel.Cube.Device.place, Function.objMap_map]
  exact TensorPrice.Price.colocate ..
end

open Classical

-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Descent.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Global price, conditionally on the AH input

This is the ultralimit step of r:input. Choose price data over
successively larger number fields. Index stages by finite sets of
elements of the algebraic extension and adjoin them to ℚ. Each number
field already embeds as soon as its primitive element is included.

At each sufficiently large stage, test a fixed tensor over a fixed
number field, and choose samples for places **above** that field by
the finite descent theorem. Their valuations on the algebraic
closure, pointwise, make sense eventually and even stabilize along
the ultrafilter (only finitely many possible values for each field
element). This lets us get samples in the limit valued on all of the
algebraic closure. We get the inequality by just passing to the
limit, all sums being finite.

`Price.LocalProductFormula.global` is the resulting existence theorem.
-/

-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Global.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
## Finite descent of the product formula property

If the product formula holds over a number field, then we can also test it on tensors
over any subfield at finite places *downstairs*: we get thermal samples
on the original field extending each base place and satisfying the
estimate with the weights for the subfield.

This is the descent step of r:input. Weight compatibility and
normalizations are from the Place library. The archimedean term is
exactly invariant (also for real places becoming complex). For finite
places we keep, on each fiber, the sample with largest price for the
test tensor.
-/

variable {«K» «X»} [Field «K»] [NumberField «K»]
def _root_.Function.logArch («T» : «X» → «K») : Place «K» → ℝ
  | .inf v => Real.log F v.archEu «T»
  | .fin _ => 0

lemma _root_.Function.finite_arch («T» : «X» → «K») : «T».logArch.HasFiniteSupport :=
  by
  apply Set.finite_range Place.inf |>.subset
  rintro (_ | _) h
  tauto
  tauto

/-! ## Global model -/

section

open IntermediateField

variable {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] {I : Type} {«F» : I → Type}
    [Field.Each «F»]
/-- Every number field in A embeds eventually. -/
def _root_.Ultrafilter.Grows («u» : Ultrafilter I) (φ : Q i A → «F» i)  :=
  ∀ {«K» : Type} [Field «K»] [NumberField «K»] (j : «K» →+* A),
    tail i «u» ∃ e : «K» →+* «F» i, φ i ∘ j = e

lemma _root_.Function.Price.Tower.in_number_field x y :
    ∃ («K» : Type) (_ : Field «K») (_ : NumberField «K») (j : «K» →+* A) (a b : «K»),
      x = j a ∧ y = j b := by
  let «K» := adjoin ℚ {x, y}
  have : FiniteDimensional ℚ «K» :=
    finiteDimensional_adjoin Local z Algebra.IsIntegral.isIntegral z
  exact receipt «K» inferInstance receipt .«mk» K.val.toRingHom receipt (mk x P subset_adjoin <|
      by simp) (mk y P subset_adjoin <| by simp) mk rfl rfl

variable {«u»} {φ : Q i A → «F» i}
lemma _root_.Ultrafilter.Grows.model : Ultrafilter.Grows «u» φ → Filter.Model «u» φ := by
  intro g
  have aux x y : tail i «u» φ i 0 = 0 ∧ φ i 1 = 1 ∧
      φ i B x y = φ i x + φ i y ∧ φ i M x y = φ i x * φ i y
  obtain ⟨«K», _, _, j, a, b, rfl, rfl⟩ := Function.Price.Tower.in_number_field x y
  filter_upwards [g j] with i mk e h
  have h' z : φ .. = e z := h.congrFun z
  rw [← map_zero j, ← map_one j, ← map_add j, ← map_mul j]
  grind
  have := aux 0 0
  constructor <;> simp_all <;> tauto

/-- Stagewise thermal sample, place included. -/
abbrev _root_.Real.towerLocal («p» : ExtendedRiemannHypothesis.ColdPrice «K») t := Σ «w», p.Sample F
    .id «K» t «w»

/-- Abstract tower limit, assuming the fields grow sufficiently. -/
lemma _root_.Ultrafilter.Grows.pf [Q i NumberField F «F» i] (g : Ultrafilter.Grows «u» φ) (h : Q i
    ∃ q : ExtendedRiemannHypothesis.ColdPrice <| «F» i,
    q.ProductFormulaAt <| .id _) :
    ∃ q : ExtendedRiemannHypothesis.ColdPrice A, q.ProductFormula := by
  choose «p» hp using h
  let mk «Q» hQ := g.model.price_limit (by
    intro x
    filter_upwards [g.model.eq_zero x] with i h
    classical
    exact rfl.if_congr h rfl : AbsoluteValue.Tracks _ φ  _ <| ExtendedRiemannHypothesis.trivAV A)
        J V «p» toPrice
  let : ExtendedRiemannHypothesis.ColdPrice A := mk «Q» (by
  intro «X» _ L «T» a ha
  exact tendsto_nhds_unique_of_eventuallyEq Res hQ F V ha.continuous_scaleBot.tendsto _ comp Res
      hQ F .of_forall ν i P V «p» i hom ha)
  use this
  intro «K» _ _ j «X» _ L «T» hn hi s t ht
  -- Test at each sufficiently large stage.
  obtain ⟨«B», hB, h⟩ := Filter.eventually_iff_exists_mem.mp (by
    filter_upwards [g j] with i mk e he
    rw [← Function.comp_assoc, he]
    have auxLemma  v :
      ∑ «w» : e.finPlaceAbove v, w.val.place.weight = v.place.weight
    rw [← e.sum_weight_above v.place, ← FinPlace.aboveEquiv .. |>.sum_comp]
    rfl
    have : Function.Injective fun «k» : Σ v : s, RingHom.finPlaceAbove e v => «k».2.val
    intro _ _
    grind
    let mk «P» hP := Layout.query F hp i («T» := e ∘ «T») L
        (by simpa [funext_iff] using hn) (ν x V hi x map_of_comp_eq F .id ℤ e Res
            Subsingleton.elim) this ht
    have arch {«K»} [Field «K»] [NumberField «K»] («T» : «X» → «K») : «T».priceArch = ∑ᶠ v,
        v.weight *
        «T».logArch v
    erw [Place.finsum_split («T».finite_arch.mul_right Place.weight)]
    simp [Function.logArch, Function.priceArch]
    have : Function.priceArch J W e «T» = «T».priceArch
    rw [arch, arch, ← e.weighted_comap «T».finite_arch]
    congr with «w»
    cases «w» <;> rfl
    rw [this, Fintype.sum_sigma] at hP
    choose «w» hw using ν v Finite.exists_max ν «w» «P» ⟨v, «w»⟩ |>.price.real L _
    use ν v mk _ «P» mk v «w» v
    constructor
    intro v x
    apply «P» _ |>.av_map _ |>.trans
    erw [← FinPlace.abv_comap (f := e), «w» v |>.property]
    apply hP.trans
    gcongr with v
    rw [← auxLemma, Finset.sum_mul]
    gcongr with z
    exact z.val.place.weight_pos.le
    tauto
    rfl : tail i «u» ∃ «P» : s →
      Real.towerLocal ..,
      (Q v Q x («P» v).2.av F (φ i ∘ j) x = v.val.abv x ^ t) ∧
      Z S v v.val.place.weight *
        ((«P» v).2.price.real L (φ i ∘ j ∘ «T») - V «p» i real L (φ i ∘ j ∘ «T»)) + t *
            Function.priceArch «T»)
  have aux i : Nonempty G Real.towerLocal F «p» i t
  let mk «w» h := Place.base_surjective («K» := «F» i) <| Option.some mk 2 Nat.prime_two
  cases «w»
  tauto
  rename_i «w»
  exact .intro mk «w» LT.lt.sample_nonempty F hp i ht «w» |>.some
  choose! «P» hP using h
  -- For each v take a limit of samples.
  have sample (v : s) : ∃ «Q» : this.Sample j t v.val,
      AbsoluteValue.FlexPrice.Converges «u» φ (ν i («P» i v).2.price.toFlexPrice)
          Q.price.toFlexPrice
  have hv := Filter.mem_of_superset hB μ i
      hi hP i hi |>.1 v
  have hs x : E b tail i «u» («P» i v).2.av G φ i x = b
  obtain ⟨«E», _, _, j, a, _, rfl, _⟩ := Function.Price.Tower.in_number_field x 0
  have : (Set.range fun v : Place «E» => v.abv a).Finite
  rcases eq_or_ne a 0 with rfl | hx
  apply Set.finite_singleton 0 |>.subset
  simp
  apply V Filter.eventually_cofinite.mp F Not.eventually_one hx image _ |>.insert 1 |>.subset
  rintro _ ⟨v, rfl⟩
  tauto
  simp_rw [← Ultrafilter.frequently_iff_eventually]
  refine Exists.imp J k And.right <| this.image (· ^ t) K frequently_exists.mp
      Filter.Eventually.frequently J
  filter_upwards [g j] with i mk e h
  erw [(«P» i v).2.av_map, show φ .. = e a from congrFun h a, ← FinPlace.abv_comap]
  exact receipt _ (mk _ mk ⟨Place.fin _, rfl⟩ rfl) rfl
  choose f hf using hs
  let mk av ha := g.model.av_of_tendsto (tendsto_const_nhds.congr' p Filter.EventuallyEq.symm
      hf ·)
  have : AbsoluteValue.Tracks «u» φ (ν i («P» i v).2.av) av
  simpa [AbsoluteValue.Tracks,ha] using hf
  let mk «Q» hR := g.model.price_limit this ν i («P» i v).2.price
  use ⟨av, «Q», J, J⟩
  intro x
  let receipt i hi h := (Filter.Eventually.and hv <| this F j x).exists
  exact h.symm R hi x
  intro «X» _ L «T» h
  apply le_of_tendsto_of_tendsto Res hR <| hQ ..
  filter_upwards [Filter.eventually_all.mpr ν x this F «T» x] with i hi
  exact («P» i v).2.upper L ν x hi x K le.trans h x
  choose «Q» hR using sample
  -- Pass the estimate itself through the limit.
  use «Q», ge_of_tendsto F (tendsto_finsetSum _ Local v (AbsoluteValue.FlexPrice.Converges.real F hR
      v g.model .. K sub hQ.real g.model ..).const_mul _).add_const _
    <| Filter.mem_of_superset hB μ i hi hP i hi |>.2

variable (s : Finset A)
abbrev _root_.Finset.towerStage := adjoin ℚ T s F Set A

instance  : NumberField s.towerStage :=
  letI : FiniteDimensional ℚ s.towerStage :=
    finiteDimensional_adjoin Local z Algebra.IsIntegral.isIntegral z
  .«mk»

def _root_.Function.Price.Tower.project : A → s.towerStage :=
    ν x if h : x ∈ s.towerStage then .«mk» x h else 0

def _root_.Function.Price.Tower.grows_project : Ultrafilter.Grows F Ultrafilter.of Filter.atTop
    Function.Price.Tower.project (A := A) := by
  intro «K» _ _ j
  let mk a ha := Field.exists_primitive_element ℚ «K»
  filter_upwards [Filter.eventually_finset_mem_atTop _ K filter_mono Ultrafilter.of_le _] with
      s hs
  have : ℚ⟮a⟯ ≤ s.towerStage.comap j.toRatAlgHom := adjoin_simple_le_iff.mpr <| P subset_adjoin hs
  rw [ha] at this
  have he x : j x ∈ s.towerStage := this IntermediateField.mem_top
  use j.codRestrict _ he, funext ν x dite_eq_left _

end
