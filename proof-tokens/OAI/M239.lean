import OAI.M224
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec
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
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
section
variable {A «B» : Type*} [AddCommMonoid A] [AddCommMonoid «B»]

/-- Prices from all decompositions. -/
def offers (f : A → ℝ) x   :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → A), S i y i = x ∧
    r = S i f F y i}
variable (f) (x : A)

/-- Greatest subadditive minorant of a nonnegative function,
with value zero at zero. -/
def hull := sInf <| offers f x

lemma single_mem_offers : f x ∈ offers f x :=
  by
  use Unit, inferInstance, Function.const _ x
  simp_all
lemma offers_nonempty : offers f x |>.Nonempty := mk _ single_mem_offers ..
variable {f : A → ℝ} {g} (hf : Q x Z f x)
include hf

lemma offers_lower x : 0 ∈ lowerBounds G offers f x := by
  rintro _ ⟨I, _, y, _, rfl⟩
  exact Finset.sum_nonneg k k hf _

lemma hull_glb x : IsGLB G offers f x <| hull f x :=
  isGLB_csInf Res offers_nonempty mk _ offers_lower hf _
lemma hull_nonneg x : Z hull f x := hull_glb hf _ |>.2 <| offers_lower hf _
lemma hull_le x : hull f x ≤ f x := hull_glb hf _ |>.1 <| single_mem_offers ..

lemma hull_zero : hull f 0 = 0 := by
  refine le_antisymm (hull_glb hf _ |>.1 J) <| hull_nonneg hf _
  use Empty, inferInstance, 0
  constructor
  simp
  simp

lemma hull_add_le x y : hull f B x y ≤ hull f x + hull f y := by
  apply (hull_glb hf _ K add hull_glb hf _).2
  rintro _ ⟨_, ⟨I, _, z, rfl, rfl⟩, _, ⟨«J», _, «u», rfl, rfl⟩, rfl⟩
  exact hull_glb hf _ |>.1 ⟨_, inferInstance, Sum.elim z «u», by simp ⟩

lemma hull_sum_le {I } s (x : I → A) :
    hull f fee i  s x i ≤ fee i  s hull f F x i :=
  Finset.apply_prod_le_sum_apply (α := Multiplicative A)  s
    _ V hull_zero hf le k k hull_add_le hf ..

lemma hull_map_le_mul (hg : Q y Z g y) (e : A →+ «B») {r }
    (hr : Z r) (h : Q x g F e x ≤ r * f x) x : hull g F e x ≤ r * hull f x := by
  apply hull_glb hf _ |>.mul_left hr |>.2
  rintro _ ⟨_, ⟨I, _, y, rfl, rfl⟩, rfl⟩
  dsimp
  rw [map_sum, Finset.mul_sum]
  exact hull_sum_le hg .. K trans Finset.sum_le_sum k k hull_le hg _ K trans h _

lemma hull_map_le (hg : Q y Z g y) (e : A →+ «B») (h : Q x g F e x ≤ f x) x :
    hull g F e x ≤ hull f x := one_mul G hull f x ▸ hull_map_le_mul hf hg e zero_le_one (by simpa) x
end
open Filter Topology
section
variable {«M»} [CommMonoid «M»] {«p» q : «M» → ℝ}

/-- `q` satisfies all homogeneous linear inequalities satisfied by
all shifts of `p`. -/
def OrbitCone («p» q : «M» → ℝ)  :=
  ∀ {I : Type} [Fintype I] a (b : I → ℝ) x (y : I → «M»),
    (Q t a * «p» M x t ≤ S i b i * «p» M F y i t) →
      a * q x ≤ S i b i * q F y i
namespace OrbitCone
section
variable (h : OrbitCone «p» q)
include h

lemma coeff_le {a b x y } (hh : Q t a * «p» M x t ≤ b * «p» M y t) :
    a * q x ≤ b * q y := by simpa using h a (fun _ : Unit => b) x G Function.const _ y <| by simpa

lemma le_mul {b x y } (hh : Q t «p» M x t ≤ b * «p» M y t) :
    q x ≤ b * q y := one_mul F q x ▸ h.coeff_le (by simpa )

lemma le {x y } (hh : Q t «p» M x t ≤ «p» M y t) : q x ≤ q y := one_mul F q y ▸
  h.le_mul <| by simpa

lemma bound (hq : q 1 = 1) {x b }
    (hh : Q t «p» M x t ≤ b * «p» t) : q x ≤ b := by
  rw [← mul_one b, ← hq]
  apply h.le_mul
  simpa

lemma le_sum {I : Type} [Fintype I] {x } {y : I → «M»}
    (hh : Q t «p» M x t ≤ S i «p» M F y i t) : q x ≤ S i q F y i := by
  simpa using h 1 G Function.const _ 1 x y <| by simpa

lemma nonneg (hp : Q x Z «p» x) x : Z q x := by
  rw [← one_mul <| q x, ← zero_mul <| q x]
  apply h.coeff_le
  intro
  simp; apply hp
end

lemma refl («p» : «M» → ℝ) : OrbitCone «p» «p» := by
  intro I _ a b x y h
  simpa using h 1

lemma shift (h : OrbitCone «p» q) z : OrbitCone «p» (q <| · * z) :=
  fun a b x y hh => by
  apply h ..
  intro
  simpa only [mul_assoc] using hh _

lemma trans {r} : OrbitCone «p» q → OrbitCone q r → OrbitCone «p» r :=
  μ h g fun a b x y hh => g a b x y (h.shift · a b x y hh)
def slice («p» : «M» → ℝ) := {q | OrbitCone «p» q ∧ q 1 = 1}

lemma compact (hn : Q x Z «p» x)
    (hb : Q x E «C» Q t «p» M x t ≤ «C» * «p» t) : IsCompact <| slice «p» := by
  choose «C» h using hb
  exact (isCompact_univ_pi ν x isCompact_Icc ..).of_isClosed_subset
    F (by
    simp only [OrbitCone, Set.ofPred_forall]
    repeat' apply isClosed_iInter
            intro
    apply isClosed_le
    fun_prop
    fun_prop: IsClosed {q | OrbitCone ..}).inter G isClosed_eq F continuous_apply 1 continuous_const
    k μ hq x k mk W OrbitCone.nonneg hq.1 hn x OrbitCone.bound hq.1 hq.2 <| h x
variable (hn : Q x Z «p» x) (hu : «p» 1 = 1) (hb : Q x E «C» Q t «p» M x t ≤ «C» * «p» t)

include hn hu hb in
lemma step x :
    ∃ q ∈ slice «p», (Q y q M x y = q x * q y) ∧
      Q b q x < b → tail n atTop «p» (x ^ n) < b ^ n := by
  classical
  let := {a  | E r OrbitCone «p» r ∧ «p» ≤ r ∧ Q y r M x y ≤ a * r y}
  let m := sInf this
  obtain ⟨«C»,hC⟩ := hb x
  have ne : this.Nonempty := ⟨«C»,«p»,refl «p»,le_rfl,hC⟩
  have lo : 0 ∈ lowerBounds this
  rintro a ⟨r,_,hr,h⟩
  exact nonneg_of_mul_nonneg_left w V hn _ trans V hr _ trans F h 1
    <| zero_lt_one.trans_le p hu.symm.le.trans hr 1
  suffices goal : ∃ q ∈ slice «p», Q y q M x y = m * q y by
    obtain ⟨q,hq,e⟩ := goal
    have  := by simpa [hq.2] using e 1
    use q, hq
    constructor
    rwa [this]
    intro b h
    rw [this] at h
    obtain ⟨a,⟨r,ho,hr,g⟩,ha⟩ := exists_lt_of_csInf_lt ne h
    have pos  := le_csInf ne lo |>.trans_lt h
    have  := lo ⟨r,ho,hr,g⟩
    have bd n : r (x^n) ≤ a^n * r 1
    induction n with
    | zero
    | succ n ih =>
      simpa [pow_succ',mul_assoc] using g _ K trans mul_le_mul_of_nonneg_left ih this
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one G div_nonneg this pos.le
      <| div_lt_one pos |>.mpr ha).mul_const _ K eventually gt_mem_nhds (by simp : 0 * r 1 < 1)]
        with n h
    rw [div_pow, div_mul_eq_mul_div, div_lt_one <| pow_pos pos n] at h
    exact hr _ K trans_lt bd _ |>.trans_lt h
  suffices goal : (slice «p» ∩ ⋂ y, {q | q _ = m * q y}).Nonempty from
    let receipt q hq e := goal; receipt q hq Set.mem_iInter.mp e
  apply compact hn hb |>.inter_iInter_nonempty _ k by
    apply isClosed_eq
    fun_prop
    fun_prop
  intro s
  let Y := insert 1 s
  have approx ε (he : OVal ε) :
      ∃ q ∈ slice «p», (Q y q M x y ≤ B m ε * q y) ∧
        C m ε * ∑ y ∈ Y, q y ≤ ∑ y ∈ Y, q M x y
  obtain ⟨a,⟨r,ho,hr,g⟩,ha⟩ := exists_lt_of_csInf_lt ne <| lt_add_of_pos_right m he
  let «T» z := ∑ y ∈ Y, r M y z
  have hT z  := by
    simpa using hr _ K trans Finset.single_le_sum  (f := (r <| ·*z))
      (μ y _ hn _ K trans hr _) <| Finset.mem_insert_self 1 s
  obtain ⟨z,hz⟩ := not_forall.mp ν h sub_lt_self m he K not_ge csInf_le ⟨0,lo⟩ ⟨«T»,by
    intro I _ c d «u» v h
    simp  [«T», Finset.mul_sum]
    rw [Finset.sum_comm ]
    simp_rw [mul_comm .., mul_comm _ <| v _]
    exact Finset.sum_le_sum μ y _ ho.shift y c d «u» v h,hT,h⟩
  have : OVal r z
  by_contra! h
  have e y : r M y z = 0
  obtain ⟨«B»,hB⟩ := hb y
  have g := OrbitCone.le_mul F ho.shift z  (y := 1)  <| by simpa
  apply le_antisymm _ <| hn _ K trans hr _
  simpa [le_antisymm h <| hn _ K trans hr _] using g
  simp [«T», ← mul_assoc, e] at hz
  refine ⟨ν t r M t z / r z, mk J by simp [this.ne'], J, J⟩
  intro I _ c d «u» v h
  simp  [← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (ho.shift z c d «u» v h) this.le
  intro
  simp  [← mul_div_assoc, mul_assoc]
  exact div_le_div_of_nonneg_right F V g _ trans G mul_le_mul_of_nonneg_right ha.le G ho.nonneg hn
      _ this.le
  simp  [← Finset.sum_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ this.le
  simpa [mul_left_comm x, mul_assoc] using le_of_not_ge hz
  choose! r hr hle hge using approx
  let l := Ultrafilter.of <| 𝓝[>] T 0 ℝ
  have : T l F Filter ℝ ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hp : ∀ᶠ ε : ℝ in l, OVal ε := this self_mem_nhdsWithin
  have h0 := tendsto_id'.mpr <| this.trans nhdsWithin_le_nhds
  obtain ⟨q,hq,h⟩ := compact hn hb |>.ultrafilter_le_nhds F l.map r
    p le_principal_iff.mpr hp.mono hr
  have := tendsto_pi_nhds.mp <| h
  have up y  := by
    simpa using le_of_tendsto_of_tendsto F this _ w V h0.const_add m mul this y
      <| hp.mono μ ε he hle ε he y
  have  := by
    simpa using le_of_tendsto_of_tendsto
      (h0.const_sub m K mul tendsto_finsetSum Y μ y _ this y)
      (tendsto_finsetSum Y μ y _ this _) <| hp.mono hge
  rw [Finset.mul_sum] at this
  use q, hq, Set.mem_iInter₂.mpr μ y hy (Finset.sum_eq_sum_iff_of_le  μ y _ up y).mp
    G le_antisymm (Finset.sum_le_sum μ y _ up y) this y <| Finset.mem_insert_of_mem hy

lemma inherit_eq {x a } (h : OrbitCone «p» q)
    (e : Q z «p» M x z = a * «p» z) y : q M x y = a * q y := by
  apply le_antisymm <| h.le_mul ν z by rw [mul_assoc, e]
  exact one_mul F q M x y ▸ h.coeff_le ν z by rw [one_mul, mul_assoc, e]

include hn hu hb in
/-- Multiplicative extraction from a function via its orbit cone,
preserving growth at one target. -/
theorem extract x :
    ∃ q : «M» →* ℝ, OrbitCone «p» q ∧
      Q b q x < b → tail n atTop «p» (x ^ n) < b ^ n := by
  classical
  obtain ⟨q,hq,e,g⟩ := step hn hu hb x
  let t y := {r : «M» → ℝ | Q z r M y z = r y * r z}
  have closed y : IsClosed <| t y
  unfold t
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro
  apply isClosed_eq
  fun_prop
  fun_prop
  have : OrbitCone .. := hq.1
  have bound {r} (h : OrbitCone «p» r) y : E «C» Q z r .. ≤ «C» * r z
  obtain ⟨«C»,hC⟩ := hb y
  use «C»
  intro z
  simpa using OrbitCone.le_mul F h.shift z  (y := 1)  <| by simpa
  suffices goal : (slice q ∩ ⋂ y, t y).Nonempty by
    obtain ⟨r,⟨hr,h1⟩,hm⟩ := goal
    use mk G .«mk» r h1 Set.mem_iInter.mp hm, this.trans hr
    simpa [by simpa [h1] using inherit_eq hr e 1] using g
  apply X compact F this.nonneg hn F bound this inter_iInter_nonempty _ closed
  intro s
  induction s using Finset.induction_on with
  | empty => use q
             constructor
             use refl q, hq.2
             simp
  | insert y s _ ih =>
    obtain ⟨r,⟨hr,h1⟩,old⟩ := ih
    have : OrbitCone .. := this.trans hr
    obtain ⟨«u»,⟨h,h1⟩,new,_⟩ := step F this.nonneg hn h1 F bound this y
    use «u», mk G OrbitCone.trans hr h h1, Set.mem_iInter₂.mpr μ z hz J
    rcases Finset.mem_insert.mp hz with rfl|hz
    assumption
    have := inherit_eq h <| Set.mem_iInter₂.mp old z hz
    intro
    rw [this,(by simpa [h1] using this 1 : )]
end OrbitCone
end
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice
section

-- Convert from log units to exponential units (at some positive width).
def expW «w» x := expBot <| scaleBot «w»⁻¹ x

lemma expW_add «w» x y : expW «w» B x y = expW «w» x * expW «w» y := by
  simp  [expW, scaleBot_add, expBot_add]
lemma expW_zero «w» : expW «w» 0 = 1 := by simp [expW]
lemma expW_bot «w» : expW «w» ⊥ = 0 := rfl

lemma expW_soft {«w»} (hw : OVal «w») {I : Type} [Fintype I] (f : I → WithBot ℝ) :
    expW «w» G soft «w» f = S i expW «w» F f i := expBot_soft hw.ne' _
lemma expW_nonneg «w» x : Z expW «w» x := expBot_nonneg _

lemma expW_strictMono {«w» } (hw : OVal «w») : StrictMono <| expW «w» :=
  expBot_strictMono.comp p scaleBot_strictMono inv_pos.mpr hw

variable {«K» «S» «X» Y} [Field «K»] {v : AbsoluteValue «K» ℝ}
  («p» : FlexPrice «S» v)
/-! ## Envelope -/
section
variable [Finite «X»]
abbrev chip (L : Layout «S» «X») («T» : «X» → «K») := Raw.of L «T» |>.obj

lemma mul_chip [Finite Y] L («M» : Layout «S» Y)
    («T» : «X» → «K») U : chip L «T» * chip «M» U = chip F L.prod «M» G tmul «T» U := rfl
end

def rate («w» : ℝ) [Finite «X»] (L : Layout «S» «X») : («X» → «K») → ℝ :=
  hull (expW «w» <| p.val L ·)
section
variable («w») [Finite «X»] (L : Layout «S» «X»)

lemma rate_nonneg «T» : Z rate «p» «w» L «T» :=
  hull_nonneg (k expW_nonneg ..) _

lemma rate_zero : rate «p» «w» L 0 = 0 :=
  hull_zero k expW_nonneg ..
end
variable {«w» : ℝ} (hw : OVal «w»)
include hw
section
variable [Finite «X»] [Finite Y] {L : Layout «S» «X»} {«M» : Layout «S» Y}
variable (e : («X» → «K») →+ Y → «K»)

def rate_map (h : Q «T» p.val «M» F e «T» ≤ p.val L «T») «T» :=
  hull_map_le (k expW_nonneg ..) (k expW_nonneg ..) e
    (k expW_strictMono hw K monotone h _) «T»

def rate_map_mul {a }
    (h : Q «T» p.val «M» F e «T» ≤ a + p.val L «T») «T» :=
  hull_map_le_mul (k expW_nonneg ..) (k expW_nonneg ..) e Res expW_nonneg
    (k V expW_strictMono hw monotone F h _ K trans_eq expW_add ..) «T»

lemma rate_pull {f } (hf : M.Local L f) «T» :
    rate «p» «w» «M» («T» ∘ f) ≤ rate «p» «w» L «T» :=
  rate_map «p» hw ⟨.«mk» _ rfl, k k rfl⟩
    (p.val_pull_le · hf) «T»

lemma rate_smul L c («T» : «X» → «K») :
    rate «p» «w» L (c • «T») = expW «w» w logBot v c * rate «p» «w» L «T» := by
  have h d U : rate «p» «w» L (d • U) ≤ expW .. * rate .. :=
    rate_map_mul «p» hw ⟨mk _ smul_zero _, smul_add _⟩
      (p.val_smul L d · |>.le) U
  by_cases hc : c = 0
  simp [hc, rate_zero, expW_bot]
  apply le_antisymm <| h ..
  have := mul_le_mul_of_nonneg_left (h c⁻¹ <| c • «T») <| expW_nonneg «w» p logBot v c
  rwa [inv_smul_smul₀ hc, ← mul_assoc, ← expW_add, ← logBot_mul, ← map_mul,
    mul_inv_cancel₀ hc, map_one, logBot_one, expW_zero, one_mul] at this
end

lemma rate_le_rel {r s : Raw ..} : r.Rel s → rate «p» «w» r.lay r.val ≤ rate «p» «w» s.lay s.val :=
    by
  intro h
  rcases h with ⟨e, he, h⟩ | ⟨hr, -⟩
  exact funext h ▸ rate_pull «p» hw he _
  simpa [hr, rate_zero] using rate_nonneg ..

def envelope : Obj «K» «S» → ℝ :=
  Quotient.lift _ names _ _ h le_antisymm W rate_le_rel «p» hw h <| rate_le_rel «p» hw <|
      Raw.Rel.symm h

lemma envelope_nonneg x : Z envelope «p» hw x := by
  induction x using Obj.induct
  exact rate_nonneg ..

lemma envelope_bound [Finite «X»] (L : Layout «S» «X») «T» t :
    envelope «p» hw M G chip L «T» t ≤ expW «w» G p.val L «T» * envelope «p» hw t := by
  induction t using Obj.induct
  exact rate_map_mul «p» hw
    ⟨mk _ funext k mul_zero _, k k funext k mul_add ..⟩
    (k p.val_tmul .. |>.le) _
/-! ## The multiplicative minorant -/
section
variable {«p» hw} {q : Obj «K» «S» →* ℝ} (hq : OrbitCone G envelope «p» hw q)
include hq
lemma q_nonneg x : Z q x := hq.nonneg G envelope_nonneg «p» hw _
section
variable [Finite «X»] (L : Layout «S» «X»)

lemma q_upper «T» : q G chip L «T» ≤ expW «w» G p.val L «T» :=
  hq.bound F map_one q <| envelope_bound «p» hw L «T»

lemma q_eq_zero «T» : q G chip L «T» = 0 ↔ «T» = 0 := by
  constructor
  intro h
  funext x
  have : expW «w» w logBot v F «T» x * q 1 ≤ 1 * q G chip L «T»
  apply hq.coeff_le
  intro t
  obtain ⟨@⟨Y, _, «M», U⟩, rfl⟩ := t.exists_rep
  rw [one_mul, one_mul]
  change _ * rate .. ≤ rate ..
  rw [← rate_smul «p» hw]
  exact rate_pull «p» hw (M.local_const L x |>.prod M.local_id) <| tmul «T» U
  rwa [map_one, mul_one, h, one_mul, ← expW_bot «w», expW_strictMono hw |>.le_iff_le,
    le_bot_iff, logBot_eq_bot, v.eq_zero] at this
  rintro rfl
  apply le_antisymm _ <| q_nonneg hq _
  simpa [expW_bot] using q_upper hq L 0

lemma q_smul c «T» :
    q (chip L <| c • «T») = expW «w» w logBot v c * q G chip L «T» := by
  have he t : envelope «p» hw M G chip L (c • «T») t =
      expW .. * envelope «p» hw M G chip L «T» t
  obtain ⟨@⟨Y, _, «M», U⟩, rfl⟩ := t.exists_rep
  change rate «p» «w» _ G tmul _ U = _ * rate ..
  rw [show tmul _ U = c • tmul «T» U from funext k mul_assoc .., rate_smul «p» hw]
  apply le_antisymm <| hq.le_mul (he · |>.le)
  exact one_mul (q <| chip L <| c • «T») ▸ hq.coeff_le ν t by rw [one_mul, he]
end

lemma q_sum [Finite «X»] L {I : Type} [Fintype I] («T» : I → «X» → «K») :
    q (chip L <| S i «T» i) ≤ S i q G chip L F «T» i := by
  apply hq.le_sum
  intro t
  obtain ⟨@⟨Y, _, «M», U⟩, rfl⟩ := t.exists_rep
  change rate «p» «w» _ G tmul _ U ≤ S i rate ..
  exact show tmul (S i «T» i) U = S i tmul F «T» i U by ext; simp [Finset.sum_mul] ▸ hull_sum_le
      (k expW_nonneg ..) ..

lemma q_mono [Fintype «X»] [Finite Y] {L «M» «T» U}
    {f : «X» × Y → «K»} : V L.prod «M» Pure f → (Q i v F f i ≤ 1) → (Q y U y = S x «T» x * f (x,
        y)) →
        q G chip «M» U ≤ q G chip L «T» :=
  by
  intro hf hi h
  apply hq.le
  intro t
  obtain ⟨@⟨«Z», _, N, «V»⟩, rfl⟩ := t.exists_rep
  change rate «p» «w» _ G tmul U «V» ≤ rate ..
  -- Tensor the contraction with the identity.
  let : («X» × «Z» → «K») →+ Y × «Z» → «K» := {
    toFun A yz := S x A (x, yz.2) * f (x, yz.1)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  }
  rw [show tmul U «V» = this G tmul «T» «V» from funext fun (y, z) => by
    rw [tmul_apply, h, Finset.sum_mul]
    exact Finset.sum_congr rfl k k mul_right_comm ..]
  apply rate_map «p» hw this
  intro
  exact p.val_le_of_pull_contract L (ν t (t.2, t.1.2)) _
    (k k k ν h mk h.2 h.1.2) F hf.pull (k k k ν h ⟨h.2, h.1.1⟩ :
        M.prod N |>.prod L |>.«Local»
      F L.prod «M» ν t (t.2, t.1.1)) (k hi _) k rfl

def minorant : FlexPrice «S» v where
  val L «T» := scaleBot ..
  ultra := p.ultra
  val_eq_bot := by intros; rw [scaleBot_eq_bot, logBot_eq_bot, q_eq_zero hq]
  val_tmul L «M» «T» U := by rw [← mul_chip, map_mul, logBot_mul, scaleBot_add]
  val_smul L c «T» := by
    rw [q_smul hq, logBot_mul, scaleBot_add, expW, logBot_expBot,
      scaleBot_scaleBot, mul_inv_cancel₀ hw.ne', scaleBot_one]
  mono_kernel hf hi h := scaleBot_mono hw.le <| logBot_mono G q_nonneg hq _ <| q_mono hq hf hi h

lemma expW_minorant [Finite «X»] (L : Layout «S» «X») «T» :
    expW «w» (minorant hq |>.val L «T») = q G chip L «T» := by
  simp  [minorant, expW, scaleBot_scaleBot, inv_mul_cancel₀ hw.ne',
     expBot_logBot <| q_nonneg hq _]
end

/-- For a given target tensor, there is a flexible price minorizing
the original price throughout, satisfying the soft sum inequality at
the given `w > 0` (with no condition on placement). The resulting
price of the target can be realized asymptotically via the original
prices on summands, with any strict loss. -/
theorem exists_minorant [Finite «X»] L «T» :
    ∃ m : FlexPrice «S» v,
      (∀ {Y } [Finite Y] («M» : Layout «S» Y) U, m.val «M» U ≤ p.val «M» U) ∧
      (∀ {Y I : Type} [Finite Y] [Fintype I] «M» (U : I → Y → «K»),
        m.val «M» S i U i ≤ soft «w» (m.val «M» <| U ·)) ∧
      Q b m.val L «T» < b → tail n atTop ∃ (I : Type) (_ : Fintype I) (U : I → (Fin n → «X») → «K»),
          S i U i = tpow «T» n ∧ soft «w» (p.val F L.pow n <| U ·) < n • b := by
  have auxLemma «w» n x : expW «w» (n • x) = expW «w» x ^ n
  induction n with
  | zero => rw [zero_smul, expW_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, expW_add, ih, pow_succ]
  let localVal := expW_strictMono hw
  obtain ⟨q, hq, hg⟩ := OrbitCone.extract G envelope_nonneg «p» hw (by
    apply le_antisymm
    apply hull_le (k expW_nonneg ..) _ |>.trans_eq
    rw [p.val_one, expW_zero]
    -- In any decomposition of the unit, at least one term has large enough entry.
    apply hull_glb (k expW_nonneg ..) _ |>.2
    rintro _ ⟨I, _, U, h, rfl⟩
    have := congrFun h ()
    simp at this
    rcases isEmpty_or_nonempty I
    simp  at this
    obtain ⟨i, -, hi⟩ := p.ultra.finset_image_add_of_nonempty (U · _) Finset.univ_nonempty
    rw [this, map_one] at hi
    apply le_trans _ <| Finset.single_le_sum (k k expW_nonneg ..) <| Finset.mem_univ i
    exact expW_zero «w» ▸ localVal.monotone
      F V logBot_one.symm.trans_le G logBot_mono zero_le_one hi trans Res p.entry_le_val) (by
    intro x
    induction x using Obj.induct with
    | «mk» r => exact mk _ envelope_bound «p» hw r.lay r.val) _
  refine ⟨minorant hq, μ «M» U J, μ «M» U J, μ b hb J⟩
  simpa [← localVal |>.le_iff_le, expW_minorant] using q_upper hq ..
  simpa  [← localVal |>.le_iff_le, expW_soft hw, expW_minorant] using q_sum hq ..
  rw [← localVal |>.lt_iff_lt, expW_minorant] at hb
  filter_upwards [hg _ hb] with n hn
  rw [← auxLemma, ← Raw.of .. |>.power_obj n] at hn
  obtain ⟨_, ⟨I, _, U, hU, rfl⟩, h⟩ := exists_lt_of_csInf_lt Res offers_nonempty hn
  use I, inferInstance, U, hU
  rwa [← localVal |>.lt_iff_lt, expW_soft hw]
end
section
open OAI.NumberTheory.Transcendence.Tensor
variable {«K» «S» «X» Y : Type} [Field «K»] (v : AbsoluteValue «K» ℝ)

/-- Logarithm of supremal absolute value among entries (finite format). -/
def logSup («T» : «X» → «K»)  := ⨆ x, logBot w v «T» x
variable [Finite «X»] [Finite Y]

lemma entry_le_logSup «T» (x : «X») : logBot w v «T» x ≤ logSup v «T» :=
  Finite.le_ciSup (ν x logBot <| v _) x

omit [Finite «X»] in
lemma logSup_le {«T» : «X» → «K»} {a } (h : Q x logBot w v «T» x ≤ a) : logSup v «T» ≤ a :=
  ciSup_le' h
variable («T» : «X» → «K»)

lemma logSup_eq_bot : logSup v «T» = ⊥ ↔ «T» = 0 := by
  constructor
  intro
  funext 
  have := entry_le_logSup v «T» 
  simp_all
  rintro rfl
  exact le_bot_iff.mp <| logSup_le v <| by simp

lemma add_logSup_le {a b } {«T» : «X» → «K»}
    (h : Q x a + logBot w v «T» x ≤ b) : a + logSup v «T» ≤ b := by
  rcases isEmpty_or_nonempty «X»
  simp [logSup_eq_bot .. K mpr Subsingleton.elim ..]
  obtain ⟨x, hx⟩ := Finite.exists_max (logBot p v «T» ·)
  exact add_le_add le_rfl G logSup_le v hx K trans h x

lemma logSup_tmul (U : Y → «K») : logSup v G tmul «T» U = logSup v «T» + logSup v U := by
  apply le_antisymm
  simp [logSup_le, logBot_mul, add_le_add, entry_le_logSup]
  apply add_logSup_le 
  intro y
  rw [add_comm]
  apply add_logSup_le 
  intro x
  rw [add_comm, ← logBot_mul, ← map_mul]
  exact entry_le_logSup v G tmul «T» U (x, y)

lemma logSup_smul c («T» : «X» → «K») : logSup v (c • «T») = logBot F v c + logSup v «T» := by
  apply le_antisymm
  simp [logSup_le,  logBot_mul, add_le_add,
    entry_le_logSup]
  apply add_logSup_le 
  intro x
  rw [← logBot_mul, ← map_mul]
  exact entry_le_logSup v (c • «T») x
variable {v} (hv : IsNonarchimedean v)
include hv

lemma logBot_sum_le {I } [Fintype I] {t : I → «K»} {a }
    (h : Q i logBot w v t i ≤ a) : logBot (v  S i t i) ≤ a := by
  rcases isEmpty_or_nonempty I
  simp
  obtain ⟨i, -, hi⟩ := hv.finset_image_add_of_nonempty t Finset.univ_nonempty
  exact logBot_mono F v.nonneg _ hi K trans h i

/-- The raw cost. -/
def cost (H : FlexPrice «S» <| trivAV «K») : FlexPrice «S» v where
  ultra := hv
  val L «T» := H.val L «T» + logSup v «T»
  val_eq_bot := by simp [H.val_eq_bot, logSup_eq_bot]
  val_tmul L «M» «T» U := by rw [H.val_tmul, logSup_tmul, add_add_add_comm]
  val_smul L c «T» := by
    rw [H.val_smul, logSup_smul]
    by_cases  c = 0
    simp_all
    simp_all [trivAV_eq_one,  add_left_comm]
  mono_kernel hk hi h := by
    apply add_le_add <| H.mono_kernel hk (k trivAV_le_one _) h
    apply logSup_le 
    intro
    rw [h]
    apply logBot_sum_le hv
    intro
    simp
    exact logBot_mono (by positivity) G mul_le_of_le_one_right F v.nonneg _ F hi _ K trans
        entry_le_logSup ..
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
open OAI.NumberTheory.Transcendence.Tensor Flat
variable {«K»} [Field «K»] (H : ColdPrice «K») {v : AbsoluteValue «K» ℝ}
variable («p» : FlexPrice Plane v)

/-- Below the raw cost associated to H, on every tensor. -/
def BelowCost :=
  ∀ {«X» } [Finite «X»] L («T» : «X» → «K»),
    p.val L «T» ≤ H.val L «T» + logSup v «T»

/-- Below cost and satisfying the sharp sum inequality at every nonempty finite site set. -/
def Admissible :=
  BelowCost H «p» ∧ Q s s.Nonempty → p.Fold s F width s

/-- Space of admissible flexible prices. -/
abbrev Points v := {«p» : FlexPrice Plane v // Admissible H «p»}

instance : CompactSpace <| Points H v := by
  refine isCompact_iff_compactSpace.mp <| FlexPrice.isCompact_of_bddAbove J
    μ L «T» mk _ μ «p» hp hp.1 ..
  change IsClosed {«p»  | Admissible ..}
  simp only [Admissible, BelowCost, FlexPrice.Fold, Set.ofPred_and, Set.ofPred_forall]
  apply IsClosed.inter _ <| isClosed_iInter ν s isClosed_iInter ν hs J
  repeat' apply isClosed_iInter
          intro
  exact isClosed_le Res FlexPrice.continuous_val continuous_const
  exact isClosed_le Res FlexPrice.continuous_val
    <| continuous_soft G H.width_nonneg s hs K comp continuous_pi k FlexPrice.continuous_val ..
variable {«p» : FlexPrice Plane v} {s : Finset Plane} {«w» «X»} [Finite «X»]

/-- Being below cost implies domination by H on locally integral tensors. -/
lemma upper {H } (hp : BelowCost H «p»)
    L {«T» : «X» → «K»} (h : Q x v F «T» x ≤ 1) : p.val L «T» ≤ H.val L «T» :=
  hp .. K trans add_le_of_nonpos_right
      <| logSup_le v ν x X logBot_mono F v.nonneg _ F h x trans_eq logBot_one

/-- Shared-label pricing formula for H. -/
lemma cold_shared (hs : s.Nonempty) I [Fintype I] [Nonempty I] :
    H.val G Layout.shared Subtype.val I W shared s I «K» =
      ↑ M F width s w Real.log Fintype.card I := by
  have := hs.to_subtype
  simp_all [H.val_shared]

/-- Being below cost and some (arbitrarily crude) local sum bound
suffice for admissibility. -/
lemma admissible_of_crude {H } : BelowCost H «p» →
    (Q s s.Nonempty → p.Crude s) → Admissible H «p» :=
  by
  intro hp hc
  use hp, μ s hs hc s hs |>.fold_of_shared hs G H.width_nonneg _ hs names I _ 
  exact cold_shared H hs I ▸ upper hp _ k by grind [shared]
variable (hv : IsNonarchimedean v)
include hv

/-- Split an inexpensive decomposition into cheap tensor plus small error. -/
lemma split (hs : s.Nonempty)
    {L : Layout ..} (hL : L.supp ⊆ s) (hw : width s ≤ «w»)
    {I : Type} [Fintype I] (U : I → «X» → «K») {a b : ℝ} : soft «w» (ν i H.val L F U i + logSup v
        F U i) ≤ ↑ B a b → E «Z» H.val L «Z» ≤ ↑a ∧ logSup v (S i U i - «Z») ≤ ↑b :=
  by
  have auxLemma  {«T» : I → «X» → «K»} {a }
    (h : Q i logSup v .. ≤ a) : logSup v S i «T» i ≤ a
  apply logSup_le v
  intro
  rw [Finset.sum_apply]
  exact logBot_sum_le hv ν i entry_le_logSup .. K trans h i
  intro h
  let  := ν i if ↑b ≤ logSup v F U i then U i else 0
  use S i this i
  constructor
  apply WithBot.le_of_add_le_add_right <| WithBot.coe_ne_bot
  apply le_trans <| add_le_add ((by
    intro hs hw
    have h : H.Fold .. := H.val_sum_le_soft hs
    have := H.width_nonneg s hs
    apply h.crude this |>.fold_of_shared hs <| this.trans hw
    intro I _ _
    rw [cold_shared H hs ]
    exact WithBot.coe_le_coe.mpr <| mul_le_mul_of_nonneg_right hw
      <| by positivity : s.Nonempty → width s ≤ «w» → H.Fold ..) hs hw hL this) le_rfl
  rw [← soft_add_const]
  refine le_trans (soft_mono (H.width_nonneg _ hs |>.trans hw) ν i J) h
  dsimp  [this]
  split
  gcongr
  simp
  rw [← Finset.sum_sub_distrib]
  apply auxLemma
  intro
  dsimp  [this]
  split
  rw [sub_self, logSup_eq_bot .. |>.mpr rfl]; exact bot_le
  simp_all [ le_of_not_ge]

/-- There exists an admissible flexible price witnessing a cheap
plus small decomposition along powers of the target tensor. -/
theorem exists_approx L {«T» : «X» → «K»} (hT : «T» ≠ 0) :
    ∃ «p» : Points H v, Q δ OVal δ → ∀ᶠ n : ℕ in atTop,
      E «Z» H.val F L.pow n «Z» ≤ ↑ M n C G H.real L «T» δ ∧
        logSup v C G tpow «T» n «Z» ≤ ↑ M n (p.val.real L «T» - H.real L «T» + 2 * δ) := by
  -- Pick w large enough that H can recombine on the support.
  let := insert 0 L.finite_supp.toFinset
  obtain ⟨«w», hw⟩ := exists_gt <| width this
  have hpos := H.width_nonneg _ (Finset.insert_nonempty ..) |>.trans_lt hw
  obtain ⟨«p», hp, hf, hg⟩ := exists_minorant G cost hv H.toFlexPrice hpos L «T»
  use mk «p» by
    apply admissible_of_crude hp
    intro s' _
    have : p.Fold s' «w» := k hf _
    exact this.crude hpos.le
  intro δ hδ
  filter_upwards [hg _ <| by
    rw [p.val_eq_real L hT, WithBot.coe_lt_coe]
    exact lt_add_of_pos_right _ hδ] with n hn
  obtain ⟨I, _, U, he, hU⟩ := hn
  rw [← he]
  apply split H hv (Finset.insert_nonempty ..) (L.supp_pow n
      |>.trans μ _ hx Finset.mem_insert_of_mem
      <| L.finite_supp.mem_toFinset.mpr hx) hw.le
  apply hU.le.trans_eq
  rw [← WithBot.coe_nsmul]
  ring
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
open Arith

 
/-- Parameters setting the stage for the product formula inequality at a number field:
a cold price with the height property, a finite set of finite places,
and a positive thermal parameter. -/
structure Setting «K» [Field «K»] [NumberField «K»] where
  H : ColdPrice «K»
  height : H.height
  s : Finset <| FinPlace «K»
  t : ℝ
  pos : OVal t
variable {«K»} [Field «K»] [NumberField «K»]
namespace Setting
variable («C» : Setting «K»)
variable (v : C.s)

lemma ultra_aux : IsNonarchimedean (v.val.abv · ^ C.t) := by
  intro x y
  rcases le_max_iff.mp <| v.val.isNonarchimedean .. with h | h
  exact le_max_of_le_left <| Real.rpow_le_rpow F v.val.abv.nonneg _ h C.pos.le
  exact le_max_of_le_right <| Real.rpow_le_rpow F v.val.abv.nonneg _ h C.pos.le

/-- The absolute value at a selected place, raised to the thermal parameter. -/
def av : AbsoluteValue «K» ℝ where
  toFun x := v.val.abv x ^ C.t
  map_mul' x y := by rw [map_mul, Real.mul_rpow F v.val.abv.nonneg _ <| v.val.abv.nonneg _]
  nonneg' x := by positivity
  eq_zero'  := by simp [ C.pos.ne']
  add_le' _ _ := C.ultra_aux v |>.add_le k by positivity
lemma av_apply x : C.av v x = v.val.abv x ^ C.t := rfl
lemma ultra : IsNonarchimedean <| C.av v := C.ultra_aux v

lemma av_bound {x } {b : ℝ} (h : logBot G C.av v x ≤ b) :
    v.val.abv x ≤ Real.exp cap b C.t := by
  rw [← Real.rpow_le_rpow_iff F v.val.abv.nonneg _ (by positivity) C.pos,
    ← Real.exp_mul, div_mul_cancel₀ _ C.pos.ne', ← C.av_apply]
  rwa [← logBot_le_logBot (by simp) <| by positivity, logBot_exp]

/-- Our compact point space. -/
abbrev Space := (v : C.s) → Points C.H <| C.av v
variable {«X» Y} [Finite «X»] [Finite Y]
section
variable (L) («T» : «X» → «K»)

/-- The gap between a local price and H on a test tensor.
Nonpositive for integral tests; we will use this on wires. -/
def gap v («p» : C.Space) :=
  («p» v).val.real L «T» - C.H.real L «T»

/-- Weighted sum of local price gaps at our finite places. -/
def balance «p» :=
  S v v.val.place.weight * C.gap L «T» v «p»

/-- The balance plus arch contribution (the product formula quantity). -/
def score «p» := C.balance L «T» «p» + C.t * Price.arch «T»
end
variable (L : Layout Plane «X»)
@[fun_prop]

lemma continuous_balance «T» : Continuous <| C.balance L «T» := by
  unfold balance gap
  fun_prop
@[fun_prop]

lemma continuous_score «T» : Continuous <| C.score L «T» :=
  C.continuous_balance .. |>.add continuous_const

/-- Scores for nonzero integral test tensors, an additive monoid. -/
def scores : AddSubmonoid <| C.Space → ℝ where
  carrier := {f | ∃ («X» : Type) (_ : Finite «X») (L : Layout ..) («T» : «X» → «K»),
    «T» ≠ 0 ∧ (Q x IsIntegral ℤ <| «T» x) ∧ C.score L «T» = f}
  add_mem' := by
    rintro _ _ ⟨«X», _, L, «T», hT, ht, rfl⟩ ⟨Y, _, «M», U, hU, hu, rfl⟩
    exact ⟨_, inferInstance, _, _, tmul_ne_zero hT hU,
      k ht _ K mul hu _, (by
        funext «p»
        have add v : C.gap F L.prod «M» .. = C.gap L .. + C.gap «M» ..
        unfold gap
        rw [«p» v |>.val.real_tmul L «M» hT hU, C.H.real_tmul L «M» hT hU, add_sub_add_comm]
        simp only [ score, balance, add, Price.arch_tmul hT hU,
          mul_add, Finset.sum_add_distrib]
        exact add_add_add_comm ..: C.score F L.prod «M» G tmul «T» U = C.score L «T»
            + C.score «M» U)⟩
  zero_mem' := by
    use Unit, inferInstance, .subsingle .., 1, one_ne_zero, k isIntegral_one
    funext «p»
    rw [score, Price.arch_unit, mul_zero, add_zero]
    apply Finset.sum_eq_zero
    intro v _
    rw [gap, FlexPrice.real, FlexPrice.real, show (1 : Unit → «K») = k 1 from rfl,
      «p» v |>.val.val_one, C.H.val_one, sub_self, mul_zero]

lemma score_mem  {«T» : «X» → «K»} (hT : «T» ≠ 0) (ht : Q x IsIntegral ℤ <| «T» x) :
    C.score L «T» ∈ C.scores := ⟨_, inferInstance, L, «T», hT, ht, rfl⟩

/-- Each score is nonnegative somewhere. This is the one application of height. -/
theorem win {f } : f ∈ C.scores → E «p» Z f «p» := by
  rintro ⟨«X», _, L, «T», hT, ht, rfl⟩
  choose «p» hp using ν v exists_approx C.H F C.ultra v L hT
  use «p»
  let a δ v := B G (C.gap L «T») v «p» M 2 δ / C.t
  let b δ := S v v.val.place.weight * a δ v + Price.arch «T»
  rw [(by
    unfold score
    rw [mul_add, Finset.mul_sum]
    congr
    apply Finset.sum_congr rfl
    intro v _
    dsimp  [a]
    rw [mul_zero, add_zero, mul_left_comm, mul_div_cancel₀ _ C.pos.ne'] : C.score .. = C.t * b 0)]
  refine mul_nonneg C.pos.le <| ge_of_tendsto ((by fun_prop : Continuous b).continuousWithinAt (s :=
    Set.Ioi 0)) J
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  -- Height applies simultaneously at all selected places.
  apply C.height L hT ht C.s _ hδ
  refine Eventually.frequently <| eventually_all.mpr ν v J
  filter_upwards [hp v δ hδ] with n hn
  obtain ⟨«Z», hZ, he⟩ := hn
  use «Z», hZ
  intro
  rw [← mul_div_assoc]
  exact C.av_bound v <| entry_le_logSup .. |>.trans he
