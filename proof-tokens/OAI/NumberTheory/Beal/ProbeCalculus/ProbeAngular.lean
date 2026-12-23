-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.ProbeShift
open scoped PointwiseFamily
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι «u»} {L : Series «u»} {«W» : World L}
  {«X» Y : ι → Type}
variable {I «J» K a b c s t}
variable {x y} [ΣK i Finite «X»] [ΣK i AddCommGroup «X»]
variable [ΣK i Finite Y] [ΣK i AddCommGroup Y]
namespace Probe
open World
variable {«P» «Q» «R» : Probe L I «X»}
section
variable (f : Q i «X» i →+ Y i) («F» «G» : Probe L I Y)
theorem tap_le_pull a : tap a ≤ F.pull a f := le_iff.mpr names _ _ h has_pull.mp h |>.1
theorem pull_tap a : (tap a : Probe L I Y).pull a f = tap a := by
  apply le_antisymm _ <| tap_le_pull f _ a
  intro «W» x hx
  obtain ⟨ht,ha⟩ := has_tap.mp hx
  exact has_pull.mpr mk hx has_tap.mpr mk F ht.map _ ha.map _

theorem pull_sup a : («F» ⊔ «G»).pull a f = F.pull a f ⊔ G.pull a f := by
  apply ext
  intro _ _
  rw [has_pull,has_sup,has_sup,has_pull,has_pull, and_and_and_comm, and_self]

theorem pull_mono {«F» «G» : Probe L I Y} : «F» ≤ «G» → F.pull a f ≤ G.pull a f := by
  intro h
  rw [← sup_eq_right, ← pull_sup, sup_eq_right.mpr h]

theorem shift_pull a b : X F.pull a f shift b = V F.shift b pull B a b f := by
  refine eq_shiftSeq J |>.symm
  intro «W» x
  change (W.shift b).Has .. ↔ _
  rw [has_pull, ← shift_tap, has_shift, has_shift, has_pull]

theorem pull_raise (h : Local r I temp r a ≤ temp r b) : F.pull b f = F.pull a f ⊔ tap b := by
  apply ext
  intro _ _
  rw [has_pull,has_sup,has_pull]
  use ν «k» ⟨mk w «k».1.mono tap_mono h «k».2,«k».1⟩, ν «k» mk «k».2 «k».1.2

theorem has_pull_send :
    W.Has G F.pull a f x ↔
      W.Has (tap a : Probe L I «X») x ∧ W.Has «F» G W.send f x := has_pull

theorem has_transfer_send :
    W.Has G F.transfer f «P» y ↔
      E x W.Has «P» x ∧ W.Has «F» C y G W.send f x := has_transfer

theorem transfer_le «P»: F.transfer f «P»
    ≤ «F»:= names _ _ hx has_transfer_send .. |>.mpr receipt 0 has_zero by simpa

section
variable (h : tap a ≤ «P»)
include h
theorem len_transfer : X F.transfer f «P» len = F.len - X F.pull a f defect «P» := by
  rw [transfer, defect, (by
    apply ext
    intro «W» x
    rw [has_sup, has_pull_send, has_ask le_rfl]
    use ν «k» mk «k».2 «k».1.2,ν «k» ⟨mk F «k».1.mono h «k».2,«k».1⟩: F.pull .. ⊔ «P»
        = P.ask «F» f),
      sub_sub_eq_add_sub, eq_sub_iff_add_eq, add_comm, len_ask_add_tr _ _ _ le_rfl, add_comm]

theorem pull_transfer : X F.transfer f «P» pull a f = «P» ⊓ F.pull a f := by
  apply ext
  intro «W» x
  rw [has_pull_send, has_transfer_send, has_inf]
  constructor
  rintro ⟨hx,z,hz,hf⟩
  use z, hz
  rw [has_pull_send, map_sub]
  use hx.sub <| hz.mono h
  rintro ⟨z,hz,hg⟩
  rw [has_pull_send,map_sub] at hg
  exact ⟨by simpa using hg.1.add <| hz.mono h, z, hz, hg.2⟩

theorem le_transfer_iff : «G» ≤ F.transfer f «P» ↔ «G» ≤ «F» ∧ G.pull a f ≤ «P» := by
  constructor
  intro «k»
  use k.trans <| transfer_le f «F» «P», pull_mono f «k» |>.trans J
  exact pull_transfer f «F» h ▸ inf_le_left
  rintro ⟨h₁,h₂⟩
  intro «W» y
  rw [has_transfer_send]
  rintro ⟨x,hx,hy⟩
  have «k» := hx.mono h₂
  rw [has_pull_send] at «k»
  simpa using hy.mono h₁ |>.add «k».2
end

theorem exists_pull_interval: «F» ≤ «G» → F.pull a f ≤ «P» → «P» ≤ G.pull a f → E H «F» ≤ H ∧ H
    ≤ «G»
    ∧ H.pull a f = «P» :=
  by
  intro h hp hq
  have ht := tap_le_pull f «F» a |>.trans hp
  use G.transfer f «P», le_transfer_iff f «G» «F» ht |>.mpr mk h hp, transfer_le f «G» «P»
  rw [pull_transfer f «G» ht, inf_eq_left.mpr hq]

theorem defect_pull_le a : X F.pull a f defect G G.pull a f ≤ F.defect «G» := by
  have ht := tap_le_pull f «G» a
  have «k» := len_mono <| le_transfer_iff f «F» _ ht |>.mpr mk inf_le_left pull_mono f inf_le_right
  rw [len_transfer f «F» ht, le_sub_comm] at «k»
  rwa [defect_eq_sub_inf «F» «G»]

section
variable (h : tap a ≤ «F»)
include h
theorem cap_pull_le : X F.pull a f «cap» a ≤ F.cap a := by
  rw [← defect_tap_right <| tap_le_pull f «F» a, ← defect_tap_right h, ← pull_tap  f a]
  exact defect_pull_le _ _ _ _

theorem cap_pull_of_surjective (hf : tail i «u» Function.Surjective <| f i) :
    X F.pull a f «cap» a = F.cap a := by
  have «k» := len_transfer f «F» (a := a) le_rfl
  rw [(by
    apply le_antisymm _ <| le_transfer_iff f «F» _ le_rfl |>.mpr mk h pull_tap .. |>.le
    intro «W» y hy
    rw [has_transfer]
    let g := (Function.invFun <| f ·)
    obtain ⟨ht,ha⟩ := has_tap.mp hy
    refine receipt _ (has_tap.mpr mk F ht.map g ha.map g) has_zero.congr J
    filter_upwards [hf] with i hi
    funext
    rw [Function.rightInverse_invFun hi, sub_self]
    rfl : ), defect_tap_right <| tap_le_pull f «F» a] at «k»
  change _ = F.len - V tap a len
  rw [«k», sub_sub_cancel]
end

theorem defect_pull_interval (h : X G.pull a f len - X F.pull a f len = G.len - F.len)
    {U «V»}: «F» ≤ U → U ≤ «G» → «F» ≤ «V» → «V» ≤ «G» → X U.pull a f defect G V.pull a f
        = U.defect «V»:= by
  intro hu₀ hu₁ hv₀ hv₁
  have constant {«T»} (h₀ : «F» ≤ «T») (h₁ : «T» ≤ «G») :
      X T.pull a f len - T.len = X F.pull a f len - F.len
  have lo := defect_pull_le f «T» «F» a
  have hi := defect_pull_le f «G» «T» a
  rw [defect_of_ge <| pull_mono f h₀, defect_of_ge h₀] at lo
  rw [defect_of_ge <| pull_mono f h₁, defect_of_ge h₁] at hi
  grind
  rw [defect, ← pull_sup, defect]
  have := constant F hu₀.trans le_sup_left <| sup_le hu₁ hv₁
  grind
end

/-! ### Restriction to a subsector -/

section
variable («P» : Probe L I «X»)
@[simp] theorem res_self : P.res I = «P» := mk_rep «P»
theorem res_res (h : «J» ≤ I) («k» : K ≤ «J») : V P.res «J» res K = P.res K := by
  apply ext
  intro _ _
  rw [has_res «k», has_res h, has_res <| k.trans h]
  use ν x mk x.1 x.2.2, ν x receipt x.1 F x.1.mono «k» x.2
end

theorem res_mono : «J» ≤ I → «P» ≤ «Q» → P.res «J» ≤ Q.res «J» := by
  intro h hle «W» x
  rw [has_res h, has_res h]
  exact ν hx mk hx.1 hx.2.mono hle

theorem res_tapSeq s (h : «J» ≤ I) : (tapSeq s : Probe L I «X»).res «J» = tapSeq s :=
  mk_res _ h |>.symm
theorem res_tap a : «J» ≤ I → (tap a : Probe L I «X»).res «J» = tap a := res_tapSeq _
section
variable («P» «Q» : Probe L I «X») (h : «J» ≤ I)
include h
theorem defect_res_le :
    V P.res «J» defect F Q.res «J» ≤ P.defect «Q» := by
  obtain ⟨«P»,rfl⟩ := mk_surjective «P»
  obtain ⟨«Q»,rfl⟩ := mk_surjective «Q»
  rw [← mk_res _ h, ← mk_res _ h, defect_mk]
  exact Ctx.inc_le_defect (Q.typed_port «J» |>.mono μ _ ht ht.mono h) <| Q.supplies_port «J»

theorem res_sup : («P» ⊔ «Q»).res «J» = P.res «J» ⊔ Q.res «J» := by
  apply ext
  intro «W» x
  rw [has_res h, has_sup, has_sup, has_res h, has_res h]
  tauto
end

section
variable («P» : Probe L I «X»)
theorem res_shiftSeq s : «J» ≤ I → V P.shiftSeq s res «J» = V P.res «J» shiftSeq s := by
  intro h
  obtain ⟨«P»,rfl⟩ := mk_surjective «P»
  rw [← mk_shift, ← mk_res _ h, ← mk_res _ h, mk_shift]

theorem res_shift a : «J» ≤ I → V P.shift a res «J» = V P.res «J» shift a :=
  res_shiftSeq «P» _
theorem res_ask («Q» : Probe L I Y) f : «J» ≤ I → X P.ask «Q» f res «J» = V P.res «J» ask
    F Q.res «J» f :=
  by
  intro h
  apply ext
  intro «W» x
  rw [has_res h, has_ask le_rfl, has_ask le_rfl, has_res h, has_res h]
  use ν h ⟨mk h.1 h.2.1, h.1.send _, h.2.2⟩, ν h receipt h.1.1 h.1.2 h.2.2
end

theorem res_pull («Q» : Probe L I Y) a (f : Q i «X» i →+ Y i) : «J» ≤ I → X Q.pull a f res «J» =
    V Q.res «J» pull a f :=
  by
  intro h
  simp [pull, res_ask _ _ _ h, res_tap _ h]

/-! ### Additivity on sectors -/

open MeasureTheory Topology

/-- Use the separator to charge the J-cost and K-cost to successive stages. -/
theorem add_defect_le: «P» ≤ «Q» → I.Split «J» K → V Q.res «J» defect F P.res «J» + V Q.res K defect
    F P.res K ≤ Q.defect «P» :=
  by
  have auxLemma («P» «Q»: Probe L I «X») (h : I.Split «J» K) ε : OVal ε → E s V P.res «J» shiftSeq s
    ≤ P.res «J» ∧
      V Q.res K defect (P.res K |>.shiftSeq s) ≤ Asymptotic.const «u» ε
  have auxLemma (h : I.Split «J» K) p q «M» ε (hε : OVal ε) :
    E a (Local r «J» temp r a ≤ 0) ∧
      K.width (ν r max C q B p G temp r a 0) * «M» ≤ ε
  let a (n : ℕ)  := T n ℝ • !₂[1,-K.lo]
  have ht n r : temp r F a n = n * C r K.lo
  rw [temp_smul]
  simp [temp, sub_eq_add_neg]
  let f n r := max C q B p G temp r F a n 0
  obtain ⟨n,hn⟩ := ((by
    rw [← integral_zero ..]
    apply tendsto_integral_of_dominated_convergence (k max C q p 0) (ν n show
      Continuous _ by fun_prop |>.aestronglyMeasurable) <| integrable_const _
    intro n
    filter_upwards [ae_restrict_mem K.measurableSet] with r hr
    rw [Real.norm_of_nonneg <| le_max_right .., ht]
    have hb : Z n * C r K.lo :=
      mul_nonneg F Nat.cast_nonneg _ <| sub_nonneg.mpr hr.1
    apply max_le_max _ le_rfl
    linarith
    filter_upwards [ae_restrict_mem K.measurableSet, ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ r
      ∂slopeVol, r ≠ K.lo)] with r hr ne
    apply tendsto_const_nhds.congr'
    filter_upwards [w V tendsto_natCast_atTop_atTop.atTop_mul_const F sub_pos.mpr G lt_of_le_of_ne
        hr.1 ne.symm eventually eventually_ge_atTop C q p]

    grind : Tendsto (K.width <| f ·) atTop <| 𝓝 0).mul_const «M» |>.eventually <| ge_mem_nhds
      <| by simpa ).exists
  refine ⟨_, μ r hr J,hn⟩
  rw [ht]
  exact mul_nonpos_of_nonneg_of_nonpos F Nat.cast_nonneg _ <| sub_nonpos.mpr <| hr.2.trans h.2.1.le
  intro hε
  obtain ⟨p,hp⟩ := P.res K |>.exists_tapSeq_le
  obtain ⟨q,hq⟩ := Q.res K |>.exists_le_tapSeq
  choose s hs hd using ν i auxLemma h _ _ _ ε hε
  refine receipt s J X defect_mono hq F shiftSeq_le_shiftSeq_iff.mpr hp trans J
  apply le_trans _ V shiftSeq_zero _ le
  exact shiftSeq_mono _ <| .of_forall names i r hr by simpa using hs i r hr
  rw [shiftSeq_tapSeq, defect_tapSeq]
  apply Asymptotic.monotone_mk
  intro i
  simpa using hd i
  intro hle h
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  obtain ⟨s,hj,hk⟩ := auxLemma «P» «Q» h ε hε
  let localVal := Q.shiftSeq s
  rw [(by
    have h : localVal.defect «Q» = V P.shiftSeq s defect «P» :=
      le_antisymm W displacement_le _ _ _ <| displacement_le _ _ _
    unfold defect at *
    rw [sup_left_comm «Q», sup_eq_left.mpr hle, sup_left_comm _,
      sup_eq_left.mpr <| shiftSeq_le_shiftSeq_iff.mpr hle,
      sup_comm .., sup_comm «Q» <| localVal]
    linear_combination (norm := abel) -h : Q.defect «P» = Q.defect (P.shiftSeq s ⊔ «P») +
      localVal.defect («Q» ⊔ P.shiftSeq s)), add_assoc]
  apply add_le_add
  simpa  [res_sup _ _ h.left_le, res_shiftSeq _ _ h.left_le, sup_eq_right.mpr hj]
    using defect_res_le «Q» (P.shiftSeq s ⊔ «P») h.left_le
  apply le_trans _ <| add_le_add W defect_res_le _ _ h.right_le hk
  rw [← defect_shiftSeq .., res_sup _ _ h.right_le,
    res_shiftSeq _ _ h.right_le, res_shiftSeq _ _ h.right_le]
  apply le_trans <| defect_triangle _ _ _
  rw [defect_of_ge le_sup_right]
  rfl

theorem len_split («P»: Probe L I «X»): I.Split «J» K → P.len = V P.res «J» len + V P.res K len:= by
  intro h
  let d («Q» : Probe L I «X») := Q.len - B V Q.res «J» len V Q.res K len
  have hm : Monotone d
  intro «P» «Q» hle
  unfold d
  have hadd := add_defect_le hle h
  rw [defect_of_ge hle, defect_of_ge <| res_mono h.left_le hle,
    defect_of_ge <| res_mono h.right_le hle] at hadd
  linear_combination (norm := (abel_nf; rfl)) hadd
  have hz s : d F tapSeq s = 0
  rw [sub_eq_zero, res_tapSeq _ h.left_le, res_tapSeq _ h.right_le]
  simp only [len_tapSeq,  Asymptotic.mk_add, h.dot, add_mul]
  obtain ⟨s,hs⟩ := P.exists_tapSeq_le
  obtain ⟨t,ht⟩ := P.exists_le_tapSeq
  exact sub_eq_zero.mp <| le_antisymm (hm ht |>.trans V hz _ le) <| hz _ |>.ge.trans <| hm hs

def len_bisect («P» : Probe L I «X») (h : I.Bisect «J» K) :=
  h.elim F len_split _ ν s len_split «P» s |>.trans <| add_comm ..

theorem defect_partition («P» «Q» : Probe L I «X») {p } (h : I.Partition p) :
    P.defect «Q» = ∑ «J» ∈ p, V P.res «J» defect F Q.res «J» := by
  have auxLemma («P» : Probe L I «X») {p } (h : I.Partition p) :
    P.len = ∑ «J» ∈ p, V P.res «J» len
  obtain ⟨«P»,rfl⟩ := mk_surjective «P»
  exact (h.sum («mk» · «P» |>.len)
    fun _ _ _ s => by rw [len_split _ s,  mk_res _ s.left_le,  mk_res _ s.right_le]).trans
      <| Finset.sum_congr rfl μ _ hj by rw [ mk_res _ <| h.le hj]
  rw [defect, auxLemma _ h, auxLemma «Q» h, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro _ hj
  rw [res_sup _ _ <| h.le hj]
  rfl

theorem le_partition {p } (h : I.Partition p) :
    «P» ≤ «Q» ↔ Local «J» p P.res «J» ≤ Q.res «J» := by
  simp  [← defect_eq_zero]
  rw [defect_partition _ _ h]
  exact Finset.sum_eq_zero_iff_of_nonneg k k defect_nonneg _ _

theorem le_split (h : I.Split «J» K) : «P» ≤ «Q» ↔ P.res «J» ≤ Q.res «J» ∧ P.res K ≤ Q.res K := by
  rw [le_partition h.bisect.pair]
  simp

section
variable (h : «J» ≤ I)
include h
/-- If identical outside J, the defect is all in J. -/
theorem defect_local (hout : ∀ K ≤ I, J.Apart K → P.res K ≤ Q.res K) :
    P.defect «Q» = V P.res «J» defect F Q.res «J» := by
  induction h using Sector.subsector_induction with
  | self => simp
  | @split I I' K s h _ ih =>
    rw [defect_partition _ _ s.pair, Finset.sum_pair s.apart.ne,
      defect_eq_zero.mpr <| hout K s.right_le <| s.apart.mono h le_rfl, add_zero, ih,
      res_res _ s.left_le h, res_res _ s.left_le h]
    intro U hu ha
    simpa [res_res _ s.left_le hu] using hout U F hu.trans s.left_le ha

/-- Test on a subsector and its exterior. -/
theorem le_of_res (h₁ : P.res «J» ≤ Q.res «J»)
    (h₂ : ∀ K ≤ I, J.Apart K → P.res K ≤ Q.res K) : «P» ≤ «Q» := by
  rwa [← defect_eq_zero, defect_local h h₂, defect_eq_zero]

def eq_of_res (h₁ : P.res «J» = Q.res «J»)
    (h₂ : ∀ K ≤ I, J.Apart K → P.res K = Q.res K) := le_antisymm
    (le_of_res h h₁.le names K «k» a h₂ K «k» a |>.le)
    <| le_of_res h h₁.ge names K «k» a h₂ K «k» a |>.ge
end

/-! ### Splicing -/

theorem res_patch «P» («Q»: Probe L I «X») : «J» ≤ I → V P.patch «Q» res «J» = «P» ⊓ Q.res «J» := by
  intro h
  apply ext
  intro «W» x
  rw [has_res h, has_patch h, has_inf]
  simp only [has_res h]
  constructor
  exact fun ⟨ht,y,hp,hq⟩ => ⟨y,hp,ht.sub hp.typed,hq⟩
  exact fun ⟨y,hp,ht,hq⟩ => ⟨by simpa using ht.add hp.typed, y,hp,hq⟩

section
variable («P» : Probe L «J» «X»)
theorem res_patch_bisect («Q» : Probe L I «X») : I.Bisect «J» K → V P.patch «Q» res K
    = Q.res K :=
  by
  intro h
  apply eq_of_len <| res_mono h.right_le names _ _ hx has_patch h.left_le |>.mpr receipt 0
      has_zero by
    simpa
  have add := len_ask_add_tr «P» «Q» (k .id _) h.left_le
  rw [(by
    apply ext
    intro «W» x
    rw [has_ask_id h.left_le, has_sup, has_res h.left_le]
    use ν hx receipt hx.1 hx.1.typed hx.2, ν hx ⟨hx.1,hx.2.2⟩ : P.ask .. = «P» ⊔ Q.res «J»), ←
      patch, len_bisect _ h, len_bisect «Q» h, res_patch _ _ h.left_le] at add
  linear_combination (norm := abel) add - len_sup_add_len_inf «P» _

theorem splice «P» «Q»: I.Bisect «J» K → ∃ «R» : Probe L I «X»,R.res «J» = «P» ∧ R.res K = «Q» := by
  intro h
  obtain ⟨«P»,rfl⟩ := mk_surjective «P»
  obtain ⟨«Q»,rfl⟩ := mk_surjective «Q»
  rw [mk_res _ h.left_le, mk_res _ h.right_le]
  let «P» := «mk» I «P»
  let «Q» := «mk» I «Q»
  use P.res «J» |>.patch <| Q.res K |>.patch <| «P» ⊔ «Q»
  constructor
  rw [res_patch _ _ h.left_le, res_patch_bisect _ _ h.symm]
  exact inf_eq_left.mpr <| res_mono h.left_le le_sup_left
  rw [res_patch_bisect _ _ h, res_patch _ _ h.right_le]
  exact inf_eq_left.mpr <| res_mono h.right_le le_sup_right

/-- Surgery on an arbitrary subsector. -/
theorem surgery «P» («Q»: Probe L I «X»): «J» ≤ I → ∃ «R»: Probe L I «X»,R.res «J» = «P» ∧ ∀ K
    ≤ I,J.Apart K →
    R.res K = Q.res K :=
  by
  intro h
  induction h using Sector.subsector_induction with
  | self => use «P», res_self _, names _ «k» ha ha.symm.not_le «k» |>.elim
  | @split I I' K s h he ih =>
    obtain ⟨«R»,rj,rk⟩ := ih _
    obtain ⟨«S»,si,sk⟩ := splice «R» _ s
    use «S»
    constructor
    rw [← res_res _ s.left_le h, si, rj]
    intro U hu ha
    rcases he U hu ha with hu' | hu'
    rw [← res_res _ s.left_le hu', si, rk _ hu' ha, res_res _ s.left_le hu']
    rw [← res_res _ s.right_le hu', sk, res_res _ s.right_le hu']

theorem res_inf («P» «Q»: Probe L I «X»): «J» ≤ I → («P» ⊓ «Q»).res «J» = P.res «J» ⊓ Q.res «J»:= by
  intro h
  apply le_antisymm <| le_inf G res_mono h inf_le_left <| res_mono h inf_le_right
  obtain ⟨«R»,rj,rk⟩ := surgery (P.res «J» ⊓ Q.res «J») _ h
  exact rj ▸ res_mono h (le_inf
    (le_of_res h F rj.le.trans inf_le_left names K «k» ha rk K «k» ha |>.le.trans
        <| res_mono «k» inf_le_left)
    <| le_of_res h F rj.le.trans inf_le_right names K «k» ha rk K «k» ha |>.le.trans
        <| res_mono «k» inf_le_right)

/-! ### Focus on a subsector -/

def focus I (a : Plane)  :=
  if h : «J» ≤ I then (surgery «P» F tap a h).choose else tap a
theorem res_focus a : «J» ≤ I → X P.focus I a res «J» = «P» := by
  intro h
  rw [focus, dite_eq_left h]
  exact (surgery «P» _ h).choose_spec.1

theorem res_focus_apart a : «J» ≤ I → K ≤ I → J.Apart K → X P.focus I a res K
    = tap a :=
  by
  intro h «k» hk
  rw [focus, dite_eq_left h]
  exact (surgery «P» _ h).choose_spec.2 K «k» hk |>.trans <| res_tap _ «k»
end

@[simp] theorem focus_self («P» : Probe L I «X») a : P.focus I a = «P» :=
  res_self _ |>.symm.trans <| res_focus _ _ le_rfl
theorem eq_focus {«P» } (h : «J» ≤ I)
    (hj : Q.res «J» = «P») (hk : ∀ K ≤ I, J.Apart K → Q.res K = tap a) : «Q» = P.focus I a :=
  eq_of_res h F hj.trans (res_focus _ _ h).symm names K «k» ha hk K «k» ha |>.trans
      (res_focus_apart _ _ h «k» ha).symm

theorem focus_focus («P»: Probe L K «X») a: K ≤ «J» → «J» ≤ I → X P.focus «J» a focus I a
    = P.focus I a :=
  by
  intro «k» h
  symm
  apply eq_focus h
  exact eq_focus «k» (res_res _ h «k» |>.trans <| res_focus _ _
      <| k.trans h) names _ l ha res_res _ h l |>.trans
      <| res_focus_apart _ _ F k.trans h F l.trans h ha
  exact names _ l ha res_focus_apart _ _ F k.trans h l <| ha.mono «k» le_rfl

theorem defect_focus («P» «Q» : Probe L «J» «X») a : «J» ≤ I → X P.focus I a defect G Q.focus I a
    = P.defect «Q» :=
  by
  intro h
  rw [defect_local h, res_focus _ _ h, res_focus _ _ h]
  intro K «k» ha
  rw [res_focus_apart _ _ h «k» ha, res_focus_apart _ _ h «k» ha]

theorem focus_mono {«P» «Q»: Probe L «J» «X»}: «J» ≤ I → «P» ≤ «Q» → P.focus I a ≤ Q.focus I a := by
  intro h hle
  rwa [← defect_eq_zero, defect_focus _ _ _ h, defect_eq_zero]

theorem focus_le_iff {«P» } (h : «J» ≤ I) (hq : tap a ≤ «Q») :
    P.focus I a ≤ «Q» ↔ «P» ≤ Q.res «J» :=
  by
  use ν hp res_focus _ _ h |>.ge.trans <| res_mono h hp
  intro hp
  apply le_of_res h <| res_focus _ _ h |>.le.trans hp
  intro _ «k» ha
  rw [res_focus_apart _ _ h «k» ha, ← res_tap _ «k»]
  exact res_mono «k» hq

theorem focus_tap a (h : «J» ≤ I) : (tap a : Probe L «J» «X»).focus I a = tap a :=
  (eq_focus h G res_tap _ h names _ «k» _ res_tap _ «k»).symm
section
variable («P» : Probe L «J» «X»)
theorem cap_focus a : «J» ≤ I → X P.focus I a «cap» a = P.cap a := by
  intro h
  rw [«cap», ← focus_tap _ h, ← defect_sub_defect, defect_focus _ _ _ h,
    defect_focus _ _ _ h, defect_sub_defect]
  rfl

theorem focus_sup («P» «Q»: Probe L «J» «X») a: «J» ≤ I → («P» ⊔ «Q»).focus I a
    = P.focus I a ⊔ Q.focus I a :=
  by
  intro h
  symm
  apply eq_focus h
  rw [res_sup _ _ h, res_focus _ _ h, res_focus _ _ h]
  intro K «k» ha
  rw [res_sup _ _ «k», res_focus_apart _ _ h «k» ha, res_focus_apart _ _ h «k» ha, sup_idem]

theorem shift_focus a b : «J» ≤ I → X P.focus I a shift b = V P.shift b focus I
    B a b :=
  by
  intro h
  apply eq_focus h
  rw [res_shift _ _ h, res_focus _ _ h]
  intro K «k» ha
  rw [res_shift _ _ «k», res_focus_apart _ _ h «k» ha, shift_tap]

theorem pull_focus («Q»: Probe L «J» Y) a (f: Q i «X» i →+ Y i) : «J» ≤ I → X Q.focus I a pull a f =
    X Q.pull a f focus I a :=
  by
  intro h
  apply eq_focus h
  rw [res_pull _ _ _ h, res_focus _ _ h]
  intro K «k» ha
  rw [res_pull _ _ _ «k», res_focus_apart _ _ h «k» ha, pull_tap]

theorem focus_raise : «J» ≤ I → (Local r I temp r a ≤ temp r b) →
    P.focus I a ⊔ tap b = («P» ⊔ tap b).focus I b :=
  by
  intro h hab
  apply eq_focus h
  rw [res_sup _ _ h, res_focus _ _ h, res_tap _ h]
  intro K «k» ha
  rw [res_sup _ _ «k», res_focus_apart _ _ h «k» ha, res_tap _ «k»]
  exact sup_eq_right.mpr <| tap_mono μ r hr hab r <| «k» hr
end

/-! ## Masks -/

def mask («J» : Sector) (a b : Plane)  := (tap b : Probe L «J» «X»).focus I a
@[simp] theorem mask_self a b : (mask I a b : Probe L I «X») = tap b := focus_self ..
theorem res_mask a b : «J» ≤ I → (mask «J» a b : Probe L I «X»).res «J» = tap b := res_focus _ _
theorem res_mask_apart a b: «J» ≤ I → K ≤ I → J.Apart K → (mask «J» a b: Probe L I «X»).res K
    = tap a :=
  res_focus_apart _ _
section
variable (h : «J» ≤ I)
include h
theorem mask_mono (hbc : Local r «J» temp r b ≤ temp r c) :
    (mask «J» a b : Probe L I «X») ≤ mask «J» a c := focus_mono h <| tap_mono hbc
theorem tap_le_mask (hab : Local r «J» temp r a ≤ temp r b) :
    (tap a: Probe L I «X») ≤ mask «J» a b:= focus_tap _ h |>.ge.trans <| focus_mono h
        <| tap_mono hab
theorem mask_le_tap (hab : Local r I temp r a ≤ temp r b) :
    (mask «J» a b : Probe L I «X») ≤ tap b := X focus_le_iff h F tap_mono hab mpr X res_tap _ h ge
end
theorem shift_mask a b c: «J» ≤ I → (mask «J» a b: Probe L I «X»).shift c
    = mask «J» B a c B b c:= by
  intro h
  rw [mask, mask, shift_focus _ _ _ h, shift_tap]
end Probe

/-! ### Testing masks -/

namespace World
open Probe
theorem Has.mask_map (hx : W.Has (Probe.mask «J» a b : Probe L I «X») x)
    (h : «J» ≤ I) (f : Q i «X» i →+ Y i) :
    W.Has (Probe.mask «J» a b : Probe L I Y) μ i «w» f i <| x i «w» := (has_ask le_rfl |>.mp <| (by
    apply eq_of_res h
    rw [res_ask _ _ _ h, res_mask _ _ h, res_mask _ _ h]
    exact pull_tap ..
    intro K «k» ha
    rw [res_ask _ _ _ «k», res_mask_apart _ _ h «k» ha, res_mask_apart _ _ h «k» ha]
    exact pull_tap .. : (mask ..).ask (mask «J» a b : Probe L ..) f = mask «J» a b).symm ▸ hx).2

theorem has_mask_of_injective (h : «J» ≤ I) (f : Q i «X» i →+ Y i)
    (hf : tail i «u» Function.Injective <| f i)
    (hx : W.Has (Probe.mask «J» a b : Probe L I Y) μ i «w» f i <| x i «w») :
    W.Has (Probe.mask «J» a b : Probe L I «X») x := by
  have ht  := hx.typed.of_factors <| hf.mono fun _ hi _ _ e => hi e
  obtain ⟨«P»,hp⟩ : E «P» W.Has «P» x
  obtain ⟨_,ha⟩ := ht.1.exists_at
  exact mk _ has_tapSeq.mpr mk ht ha
  -- Now test by asking for P and also for the masked image.
  have key {K} («Q» : Probe L K «X») c : tap c ≤ Q.ask (tap c : Probe L K Y) f
  intro «W» z hz
  obtain ⟨hq,hc⟩ := has_ask le_rfl |>.mp hz
  exact has_tap.mpr mk hq.typed (has_tap.mp hc).2.of_factors <| hf.mono fun _ hi _ _ e => hi e
  exact (by
    apply le_of_res h
    simpa  [res_ask _ _ _ h, res_mask _ _ h] using key _ _
    intro K «k» ha
    simpa [res_ask _ _ _ «k»,res_mask_apart _ _ h «k» ha] using key _ _ : mask .. ≤ P.ask ..) _ _ <|
      has_ask le_rfl |>.mpr mk hp hx

theorem has_mask_pi {κ : Type} [Finite κ] {«X» : κ → ι → Type}
    [R j i Finite <| «X» j i] [R j i AddCommGroup <| «X» j i]
    (h : «J» ≤ I) (x : W.Val ν i Q j «X» j i) :
    W.Has (Probe.mask «J» a b : Probe L I _) x ↔
      Q j W.Has (Probe.mask «J» a b : Probe L I <| «X» j) μ i «w» x i «w» j := by
  constructor
  · exact μ hx j hx.mask_map h k Pi.evalAddMonoidHom _ j
  · intro hx
    let := Fintype.ofFinite κ
    have e : x = S j (μ i «w» Pi.single j <| x i «w» j) := by
      funext i «w»
      rw [Finset.sum_apply, Finset.sum_apply, Finset.univ_sum_single]
    rw [e]
    exact has_sum μ j _ hx j |>.mask_map h (ν i AddMonoidHom.single («X» · i) j)
