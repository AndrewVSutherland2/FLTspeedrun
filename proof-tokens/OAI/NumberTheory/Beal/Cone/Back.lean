-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.Ordinary
import OAI.NumberTheory.Beal.Gauss.Diagonal
import OAI.NumberTheory.Beal.Cone.Rear

noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
section
variable {L «X» t} {b₀ b₁ bm : Body L «X»}
abbrev mix (t : ℝ) (a : Plane × Plane) := C 1 t • a.1 + t • a.2

theorem slide_ord [Finite «X»] : Slide t b₀ b₁ bm → t ∈ Set.Icc 0 1 → bm.ord ≤ C 1 t * b₀.ord + t
    * b₁.ord :=
  by
  intro hs ht
  let localVal := 1-t
  obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,n₀,n₁,h⟩ : ∃ (I : Type) (_ : Finite I) (D :
      Layout ..)
    (u₀ u₁ um : «X» → I → L.K) (d₀ d₁ : I → L.K),
    b₀.Gen ⟨I, D.map Prod.fst, u₀⟩ ∧ b₁.Gen ⟨I, D.map Prod.snd, u₁⟩ ∧
    bm.Gen ⟨I, D.map <| mix t, um⟩ ∧
    (R x i u₀ x i = um x i * d₀ i) ∧ (R x i u₁ x i = um x i * d₁ i) ∧
    D.Pure d₀ ∧ D.Pure d₁ ∧ (Q i d₀ i ≠ 0) ∧ (Q i d₁ i ≠ 0) ∧
    Q i localVal * Real.log w L.av d₀ i + t * Real.log w L.av d₁ i = 0
  induction hs with
  | refl b =>
    let α := b.out.coeff
    let diag (a : Plane) := (a,a)
    refine ⟨_,inferInstance,b.out.lay.map diag,α,α,α,Function.const _ 1,Function.const _ 1,J,J,J,
      by simp,by simp,Layout.pure_const ..,Layout.pure_const ..,by simp,by simp,by simp⟩
    simpa [← Layout.map_comp, show Prod.fst ∘ diag = id from rfl] using b.out_gen
    simpa [← Layout.map_comp, show Prod.snd ∘ diag = id from rfl] using b.out_gen
    simpa  [← Layout.map_comp, (by funext ; simp [mix,diag, ← add_smul] : mix t ∘ diag = id)] using
      b.out_gen
  | add _ _ ih₁ ih₂ =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,n₀,n₁,h⟩ := ih₁
    obtain ⟨«J»,_,D',u₀',u₁',um',d₀',d₁',g₀',g₁',gm',e₀',e₁',h₀',h₁',n₀',n₁',h'⟩ := ih₂
    refine ⟨_,inferInstance,_,ν x tmul F u₀ x <| u₀' x,
      ν x tmul F u₁ x <| u₁' x, ν x tmul F um x <| um' x,
      _,_,J,J,J,J,J,h₀.tmul h₀',h₁.tmul h₁',
      ν i mul_ne_zero F n₀ _ <| n₀' _,ν i mul_ne_zero F n₁ _ <| n₁' _,J⟩
    simp; exact g₀.add g₀'
    simp; exact g₁.add g₁'
    simp; exact gm.add gm'
    intro x i; simp  [tmul_apply,e₀,e₀']; exact mul_mul_mul_comm ..
    intro x i; simp  [tmul_apply,e₁,e₁']; exact mul_mul_mul_comm ..
    intro i
    simp
    rw [Real.log_mul w L.av.ne_zero n₀ _ <| L.av.ne_zero <| n₀' _,
        Real.log_mul w L.av.ne_zero n₁ _ <| L.av.ne_zero <| n₁' _]
    linear_combination h i.1 + h' i.2
  | comap _ f ih =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h⟩ := ih
    exact ⟨I,inferInstance,D,_,_,_,d₀,d₁,g₀.comap f,g₁.comap f,gm.comap f,
      ν x e₀ _, ν x e₁ _, h⟩
  | shift _ a p ih =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,h⟩ := ih
    let f (x : Plane × Plane) := (x.1+a,x.2+p)
    refine ⟨I,inferInstance,_,u₀,u₁,um,d₀,d₁,J,J,J,e₀,e₁,h₀.map f,h₁.map f,h⟩
    simpa  [Body.shift, Fam.map, ← Layout.map_comp, Function.comp_def] using g₀.map _
    simpa  [Body.shift, Fam.map, ← Layout.map_comp, Function.comp_def] using g₁.map _
    simpa  [Body.shift, Fam.map, ← Layout.map_comp, Function.comp_def, f,
      mix, add_add_add_comm] using gm.map _
  | @leg «X» I _ _ _ _ f c₀ c₁ cm a p n₀ n₁ nm g₀ g₁ gm h =>
    let «u» (c : I → L.K) x i := c i * f i x
    have e c x i : «u» c x i = «u» cm x i * (c i / cm i)
    grind
    refine ⟨I,inferInstance,.atom (a,p) _,_,_,_,_,_,J,J,J,e c₀,e c₁,
      Layout.at_atom _ _ |>.pure,Layout.at_atom _ _ |>.pure,
      ν i div_ne_zero F n₀ _ <| nm _,ν i div_ne_zero F n₁ _ <| nm _,J⟩
    simp; exact g₀.atSite a
    simp; exact g₁.atSite p
    simp; exact gm.atSite _
    intro i
    simp
    rw [Real.log_div w L.av.ne_zero n₀ i <| L.av.ne_zero <| nm i,
        Real.log_div w L.av.ne_zero n₁ i <| L.av.ne_zero <| nm i]
    linear_combination -h i
  let := Fintype.ofFinite «X»
  rw [ord_eq gm,ord_eq g₀,ord_eq g₁]
  let «T» («u» : «X» → I → L.K) i := ∑ᶠ x, «u» x i
  have et {«u» d } (e : R x i «u» x i = um x i * d i) : «T» «u» = «T» um * d
  funext ; simp only [«T»,e,Pi.mul_apply,finsum_eq_sum_of_fintype,Finset.sum_mul]
  change L.price.real .. ≤ localVal * L.price.real _ F «T» u₀ + t * L.price.real _ F «T» u₁
  rw [et e₀, et e₁]
  exact L.core.diag D _ _ _ ht h₀ h₁ n₀ n₁ h
end

variable {L «X» Y «Z»}
section
section
variable {b c : Body L «X»}
variable {t «u»}
/-- Feed through a tensor `A`: if a family available from body `c` gets converted
to body `b` upon contraction with `A`, the price of using `b` instead of `c` is
at most the price of `A`. -/
theorem frame_contract [Fintype u.idx]
    (ht : b.Gen t) (hu : c.out.Sim L.int «u») A
    (e : R x j t.coeff x j = S i u.coeff x i * A (i,j))
    {d : ℝ} : L.price.val F u.lay.prod t.lay A ≤ ↑d → b.FrameLE c d := by
  intro hd Y _ _ f s hs
  rw [← WithBot.coe_le_coe, WithBot.coe_add,
    ← val_ord w s.out_gen.add ht.comap f <| hs.add_right _,
    ← val_ord w s.out_gen.add c.out_gen.comap f <| hs.add_right _]
  apply le_trans _ <| add_le_add w val_le_of_sim V Fam.sim_refl s.out tmul F hu.comap f hd
  rw [← L.price.val_tmul]
  refine L.price.val_le_of_pull_contract u.lay
    (ν p ((p.1.1,p.2),(p.2,p.1.2))) _ J Res Layout.pure_const
    (k map_one _ |>.le) J
  exact fun _ _ _ h => receipt ⟨h.1.1,h.2⟩ h.2 h.1.2
  intro
  let := Fintype.ofFinite Y
  simp only [mul_one,tmul_apply,Fam.total_apply, Fam.tmul,Fam.comap, e,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

/-- A separating body is powerful enough to produce anything for finite cost. -/
theorem exists_frame [Finite «X»] (hc : c.Sep) (b : Body ..) : E d b.FrameLE c d := by
  obtain ⟨«V»,hV,hs⟩ := sep_sim_view c.out_gen hc
  let := Fintype.ofFinite V.Space
  refine mk _ frame_contract b.out_gen hs (Fam.view .. |>.tmul b.out).total J
    <| L.price.val_le_real ..
  simp [ Fam.total_view_tmul_encode b.out hV .., Fam.view,Fam.basis]

theorem frame_shift {d } (h : b.FrameLE c d) a :
    b.shift a |>.FrameLE F c.shift a d := by
  intro Y _ _ f s hs
  have «k» := h f _ <| hs.shift <| -a
  rw [← ord_shift _ a, ← ord_shift B _ F c.comap f a] at «k»
  simpa using «k»

theorem frame_sum {I } s {b c : I → Body L «X»} {d : I → ℝ}
    (h : Local i s V b i FrameLE F c i <| d i) :
    ∑ i ∈ s, b i |>.FrameLE (∑ i ∈ s, c i) <| ∑ i ∈ s, d i := by
  induction s using Finset.induction_on with
  | empty => simp [FrameLE]
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (h i <| by simp).add <| ih μ j hj by
      apply h j
      simp [hj]
end

section
variable {I}
  {«M» N : Leg L «X»} {f g : I → «X» → L.K} {a p}

/-- Simulate leg M at p if its generators are multiples of
observables of leg N. Pay just wire cost. -/
theorem send [Fintype I] (hf : M.Gen f) (d : I → L.K)
    (hg : Q i g i ∈ N.space) (e : R i x f i x = g i x * d i)
    {r : ℝ} (hr : soft G dist a p (logBot <| L.av <| d ·) ≤ ↑r) :
    M.atSite p |>.FrameLE F N.atSite a r := by
  have hLocal : L.price.val W Layout.wire a p I (ν v if v.1 = v.2 then d v.1 else 0) =
    soft G dist a p (logBot <| L.av <| d ·)
  rw [(by
    funext mk x y
    simp [ite_and, eq_comm] : (ν v if v.1 = v.2 then d v.1 else 0) =
      S i d i • (if · = (i,i) then 1 else 0)), L.price.direct (s := {a,p}) <| by simp]
  simp [L.price.val_smul,L.price.val_delta,Flat.Cap.width_pair]
  exact Layout.supp_prod .. |>.trans <| Set.union_subset
    (Layout.supp_atom .. |>.trans <| by simp)
    <| Layout.supp_atom .. |>.trans <| by simp
  intro c hc i j v «w» h hv hw
  have ev : v = (i,i) := Classical.byContradiction ν h by
    apply hv
    simp [h]
  have ew : «w» = (j,j) := Classical.byContradiction ν h by
    apply hw
    simp [h]
  subst v «w»
  simp at hc
  exact hc.elim h.1 h.2
  apply frame_contract F hf.atSite p (by
    obtain ⟨_,_,h⟩ := N.exists_gen
    exact N.atSite a |>.out_gen.sim V h.atSite a mem |>.trans <| h.sim a hg) _ _
        <| hLocal.trans_le hr
  simp [Fam.atom,e]

theorem leg_discount a «u» (hu : «u» ≠ 0) (h : Local f M.space «u» • f ∈ N.space) :
    M.atSite a |>.FrameLE F N.atSite a <| -Real.log F L.av «u» := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  apply send hf _ (h _ <| hf.mem ·)
  intro i x; rw [Pi.smul_apply, smul_eq_mul,mul_right_comm,mul_inv_cancel₀ hu,one_mul]
  rw [dist_self,soft_zero,map_inv₀,
    logBot_of_ne_zero <| inv_ne_zero <| L.av.ne_zero hu, Real.log_inv]
  exact Finset.sup_le μ _ _ le_rfl

variable [Finite «X»]
theorem wire [Fintype I] (hg : M.Gen f) (v : «X» → Y)
    (hv : R x x' v x = v x' → Q i f i x = f i x')
    (s : I → ℝ) (hs : R i x L.av G f i x ≤ Real.exp (-s i)) (hne : a ≠ p) :
    tap L a v + M.atSite p |>.FrameLE W tap L a v
      <| dist a p * Real.log (S i Real.exp (-s i / dist a p)) := by
  suffices h : V M.atSite p FrameLE (Leg.tap L v |>.atSite a)
      _ by
    simpa using h.add_left <| tap L a v
  choose d hd using ν i L.core.onto _ <| Real.exp_pos _
  apply send hg d (g := μ i x f i x / d i)
  refine ν i ⟨ν x L.core.mem_int.mpr J, by
    intro x y h
    simp  [hv x y h]⟩
  simpa [hd] using V div_le_one F Real.exp_pos _ mpr <| hs ..
  intro i x; rw [div_mul_cancel₀]
  apply L.av.ne_zero_iff.mp
  rw [hd]; positivity
  simp only [hd,logBot_exp]
  cases isEmpty_or_nonempty I
  rw [soft_empty]; exact bot_le
  exact (by
    simp only [soft, ite_eq_right <| dist_ne_zero.mpr hne, scaleBot_coe,expBot_coe,div_eq_inv_mul]
    rw [logBot_of_ne_zero <| by positivity,scaleBot_coe] : soft _ (ν i ↑((-s ·) i))
        = ↑(_ * Real.log (S i Real.exp ((-s ·) i / _)))).le

theorem frame_tap [Finite Y] [Nonempty Y] (v : «X» → Y) a p :
    tap L p v |>.FrameLE W tap L a v <| dist a p * Real.log F Nat.card Y := by
  let := Fintype.ofFinite Y
  rw [← Leg.tap_atSite, ← Leg.tap_atSite]
  apply send Leg.gen_tap G Function.const _ 1 Leg.gen_tap.mem
  simp
  simp [soft_const,Nat.card_eq_fintype_card]
end

section
variable {b c d : Body L «X»}
/-- `b` holds `c`, i.e., absorbs a copy. -/
def Holds (b c : Body L «X»)  := b+c ≤ b
section
variable (h : Holds b c)
include h
theorem Holds.eq : b+c = b := le_antisymm h <| b.le_add c
theorem Holds.mono (hd : d ≤ c) : Holds b d := add_le_add le_rfl hd |>.trans h

theorem Holds.left d : Holds B d b c := by rw [Holds,add_assoc,h.eq]
theorem Holds.right d : Holds B b d c := by
  rw [add_comm]; exact h.left _

theorem Holds.comap (f : Y → «X») : Holds F b.comap f <| c.comap f := by
  rw [Holds,← comap_add,h.eq]

theorem Holds.shift p : Holds F b.shift p <| c.shift p := by
  rw [Holds,← add_shift,h.eq]
end

variable [Finite «X»] {p «S»} {f : «X» → Y}
theorem holds_view {«V»: View Plane «X»}: Holds G view L «V» <| view L «V» := view_add_self .. |>.le
theorem holds_tap : Holds W tap L p f <| tap L p f := holds_view
theorem holds_taps : Holds W taps L «S» f <| taps L «S» f := holds_view
theorem Holds.sep : Holds b c → c.Sep → b.Sep := μ h hc h.eq ▸ hc.add_left _

theorem Holds.union {«T» } (h : Holds b <| taps L «S» f) («k» : Holds b <| taps L «T» f) :
    Holds b <| taps L («S» ∪ «T») f := by
  rw [taps_union]; rwa [Holds,← add_assoc,h.eq]

section
variable {g g' : «X» → «Z»}
/-- On-site interchange under side information. -/
theorem Holds.swap (h : Holds b <| taps L «S» f)
    (he : R x y f x = f y → (g x = g y ↔ g' x = g' y)) : b + taps L «S» g = b + taps L «S» g' := by
  rw [← h.eq, add_assoc, add_assoc]
  simp only [taps, ← view_sup]
  apply congrArg (b + view L ·)
  ext p x y
  simp  [View.rel_sup, View.rel_copies, ← imp_and]
  exact imp_congr_right k and_congr_right <| he x y

theorem Holds.swap_tap (h : Holds b <| tap L p f)
    (he : R x y f x = f y → (g x = g y ↔ g' x = g' y)) : b + tap L p g = b + tap L p g' := by
  rw [← taps_singleton] at h
  simpa using h.swap he
end

theorem taps_congr {g: «X» → «Z»} (he: R x y f x = f y ↔ g x = g y) : taps L «S» f = taps L «S» g :=
  le_antisymm (taps_mono _ Finset.Subset.rfl μ x y he .. |>.mpr)
    <| taps_mono _ Finset.Subset.rfl μ x y he .. |>.mp

theorem taps_split {I : Type} [Fintype I] {«Z» : I → Type} (g : Q i «X» → «Z» i)
    (h : R x y f x = f y ↔ Q i g i x = g i y) : taps L «S» f = S i taps L «S» F g i := by
  simp  [taps, ← view_join]
  apply congrArg
  ext
  simpa only [View.rel_copies,h,View.rel_join] using forall_comm

theorem taps_insert p «S» (f : «X» → Y) :
    taps L G insert p «S» f = tap L p f + taps L «S» f := by
  rw [← Finset.singleton_union,taps_union,taps_singleton]
end

open Filter Topology
variable [Finite «X»] [Nonempty «X»] {b : Body L «X»}
variable {a}
section
variable [Finite Y] [AddCommGroup Y] {c : Body L Y}
abbrev mixed (b : Body L «X») (c : Body L Y) (f : «X» → Y) (p : Plane)  :=
  b.comap Prod.fst + c.comap Prod.snd + tap L p ν x x.2 - f x.1

section
variable (hb : b.Sep) (hc : Holds c <| tap L a id) (f)
include hb hc
/-- When the second body is shifted so its assignment tap ends at `p`, we
can unravel the mixed price as an independent product. -/
theorem anchor
    {p z } : a + z = p → (mixed b F c.shift z f p).ord = (b + tap L p f).ord + c.ord := by
  intro e
  have h := hc.shift z
  rw [shift_tap,e] at h
  have «k» := h.comap Prod.snd |>.left <| b.comap Prod.fst
  rw [comap_tap,Function.id_comp] at «k»
  rw [mixed,k.swap_tap (g' := f ∘ Prod.fst), add_right_comm, ← comap_tap, ← comap_add,
    ord_prod F hb.add_right _ <| h.sep <| sep_tap _, ord_shift]
  intro x y he; simp [he]

/-- With two anchors beyond the shifted coincidence along a line
(one exactly at the interpolation), convexity forces a lower bound. -/
theorem two_anchors
    {p } {r : ℝ} : 1 < r → G Holds c W tap L (p - r • C p a) id → (b + tap L p f).ord + c.ord ≤
        (mixed b c f p).ord :=
  by
  intro hr hc'
  let t := r⁻¹
  have hr0  := one_pos.trans hr
  have ht  := inv_lt_one_of_one_lt₀ hr
  have h := slide_ord (by
    have «k» := Slide.refl c (t := t).shift 0 <| r • C p a
    rw [shift_zero,smul_zero,zero_add, inv_smul_smul₀ hr0.ne'] at «k»
    exact V V Slide.refl _ add F k.comap Prod.snd add <| .refl _ : Slide t _ _ <| mixed b _ f p)
      mk V inv_pos.mpr hr0 le ht.le
  rw [anchor hb hc f <| by abel, anchor hb hc' f <| sub_add_cancel ..] at h
  nlinarith

/-- Supply a nearby second anchor at arbitrarily low cost. -/
theorem one_anchor p :
    (b + tap L p f).ord + c.ord ≤ (mixed b c f p).ord := by
  have kc := hc.sep <| sep_tap _
  let q (r : ℝ) := p - r • C p a
  let localVal := mixed b c f p
  have ht' := (tendsto_const_nhds (x := a).dist <| by
    simpa [q] using (by fun_prop : Continuous q).continuousWithinAt (x := 1) (s := Set.Ioi 1)
      |>.tendsto).mul_const w Real.log Nat.card Y
    |>.const_add localVal.ord
  rw [dist_self,zero_mul,add_zero] at ht'
  apply ge_of_tendsto ht'
  filter_upwards [self_mem_nhdsWithin] with r hr
  let d := tap L F q r (id : Y → Y)
  apply X add_le_add le_rfl G ord_mono kc F c.le_add d trans
  apply (two_anchors hb F hc.right d f hr <| holds_tap.left _).trans
  have e v :
      localVal + v.comap Prod.snd = mixed b B c v f p
  unfold mixed
  rw [comap_add, add_right_comm _, add_assoc <| b.comap Prod.fst]
  have «k» := frame_tap id a F q r Prod.snd _ (hb.prod kc |>.add_right _ : localVal |>.Sep)
  rwa [e,e,hc.eq] at «k»

/-- Extra tap cost on first body is bounded by the cost of shearing a
second body and tapping the second coordinate. -/
theorem mixing p :
    (b + tap L p f).ord + c.ord ≤
      (b.comap Prod.fst + c.comap (fun x : «X» × Y => f x.1 + x.2) + tap L p Prod.snd).ord := by
  let e  := Equiv.prodCongrRight (Equiv.addLeft <| f ·)
  have h := one_anchor hb hc f p
  rw [← ord_equiv _ e] at h
  simpa [mixed, e, Function.comp_def] using h
end

theorem ord_tap_group {f : «X» → Y} {«S» } (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b <| taps L «S» f) p :
    (b + tap L p f).ord ≤
      b.ord + (Flat.width G insert p «S» - Flat.width «S») * Real.log F Nat.card Y := by
  obtain ⟨a,ha⟩ := hs
  have h' := mixing hb F holds_taps.mono W tap_le_taps _ _ ha f p
  have «k» := h.comap (Prod.fst : «X» × Y → «X»)
  simp at «k»
  have hi := Finset.insert_nonempty p «S»
  rw [ord_taps L Y mk a ha, comap_taps, k.swap (g' := Prod.snd) <| by grind, add_assoc, add_comm <|
    taps .., ← taps_insert,
    ← Function.id_comp <| @Prod.snd «X» Y, ← comap_taps, ord_prod hb <| sep_taps hi,
    ord_taps L Y hi] at h'
  linear_combination h'
end

variable {f : «X» → Y} {«S»}
/-- Width increment bound. With a nonempty set S of sites already tapping f,
adding copies on T costs at most the width increase times log alphabet size. -/
theorem ord_taps_le [Finite Y] (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b <| taps L «S» f) «T» :
    (b + taps L «T» f).ord ≤
      b.ord + (Flat.width («S» ∪ «T») - Flat.width «S») * Real.log F Nat.card Y := by
  have : Nonempty Y := ⟨f <| Classical.arbitrary «X»⟩
  let := Fintype.ofFinite Y
  let := Fintype.equivFin Y |>.addCommGroup
  induction «T» using Finset.induction_on with
  | empty => simp
  | insert p «T» _ ih =>
    rw [taps_insert,add_comm <| tap ..,← add_assoc,Finset.union_insert]
    linear_combination ord_tap_group F hb.add_right _ F hs.mono Finset.subset_union_left w V
        h.right _ union holds_taps.left _ p + ih

theorem ord_taps_image (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b <| taps L «S» f) «T» :
    (b + taps L «T» f).ord ≤
      b.ord + (Flat.width («S» ∪ «T») - Flat.width «S») * Real.log w Nat.card Set.range f := by
  have e «T» : taps L «T» f = taps L «T» F Set.rangeFactorization f
  apply taps_congr
  intro _ _
  rw [Subtype.ext_iff]; rfl
  rw [e] at h ⊢
  exact ord_taps_le hb hs h «T»
end

section
variable {«M» : Type*} [AddCommMonoid «M»] (price : «M» → ℝ) (b) {ι } [Fintype ι] {v : ι → «M»}
/-- Add several increments successively. The hypothesis allows an extra summand
during each increase (e.g., already includes earlier increments). -/
theorem price_add_sum {d : ι → ℝ}
    (h : R i c price B B b c F v i ≤ price B b c + d i) :
    price (b + S i v i) ≤ price b + S i d i := by
  generalize T Finset.univ F Finset ι = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm <| v i,← add_assoc,
      add_comm <| d i,← add_assoc]
    exact h .. |>.trans <| add_le_add ih le_rfl

theorem price_free_sum (h : R i c price B B b c F v i ≤ price B b c) :
    price (b + S i v i) ≤ price b := by
  simpa using price_add_sum price b  (d := Function.const _ 0) μ i c by simpa using h ..
end

theorem taps_le_sum [Finite «X»] {ι : Type} [Fintype ι] {«Z» : ι → Type} {f : «X» → Y}
    (g : Q i «X» → «Z» i) (h : R x y (Q i g i x = g i y) → f x = f y) «S» :
    taps L «S» f ≤ S i taps L «S» F g i := by
  simp  [taps, ← view_join]
  exact view_mono L fun _ _ _ «k» ha => h _ _ («k» · ha)

abbrev coord («R» : Rows «X») i x := R.equiv x i

variable [Finite «X»]
theorem back_sum L («R» : Rows «X») r :
    view L F R.backs r = S i taps L G «tail» F R.tag i r G coord «R» i := by
  rw [Rows.backs,← map_view,view_join,sum_map]
  exact Finset.sum_congr rfl μ _ _ map_taps ..

theorem holds_back L («R» : Rows «X») r i :
    Holds G view L F R.backs r <| taps L G «tail» F R.tag i r <| coord «R» i := by
  rw [back_sum,
    ← Finset.add_sum_erase _ _ <| Finset.mem_univ i]; exact holds_taps.right _

variable [Nonempty «X»]
/-- Exact price of full taps with backs. -/
theorem ord_backed_taps L («R» : Rows «X») «S» r :
    (taps L «S» id |>.backed «R» r).ord =
      S i Flat.width («S» ∪ «tail» F R.tag i r) * Real.log w Nat.card R.α i := by
  let «T» i := «S» ∪ «tail» F R.tag i r
  let c i := taps L F «T» i (id : R.α i → _)
  have ht i : «T» i |>.Nonempty := tail_ne .. |>.mono Finset.subset_union_right
  rw [(by
    rw [backed,taps_split F coord «R» (f:= id) μ x y R.equiv.injective.eq_iff.symm.trans funext_iff,
      back_sum, ← Finset.sum_add_distrib, comap_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← taps_union]
    simp  [c,comap_taps]; rfl : (taps ..).backed .. =
      (S i V c i comap (· i)).comap R.equiv),ord_equiv,ord_pi  (sep_taps <| ht ·)]
  exact Finset.sum_congr rfl μ i _ ord_taps _ _ <| ht i

theorem ord_std L («R» : Rows «X») {r } : Z r → (tap L 0 id |>.backed «R» r).ord = r * R.base := by
  intro hr
  rw [← taps_singleton,ord_backed_taps,Rows.base,Finset.mul_sum]
  simp only [Finset.singleton_union,width_zero_tail hr,mul_assoc]

section
variable {b : Body L «X»} [Finite Y] {«R» : Rows Y} {r}
/-- A typed rear tap is free with backs, retaining this freedom
under arbitrary assignment change and additions. -/
theorem free_rear {f } (hr : Z r) (hb : b.Sep) (h : Holds b <| X view L F R.backs r comap f)
    {I } {g : Y → «Z»} : R.env.Typed I g → (b + taps L G «tail» I r (g ∘ f)).ord ≤ b.ord := by
  intro hg
  let v (i : {i // R.tag i ≤ I}) := coord «R» i ∘ f
  apply X ord_mono F hb.add_right _ G add_le_add le_rfl W taps_le_sum v
      (names _ _ «k» hg μ i hi «k» mk i hi) _ trans
  apply price_free_sum ..
  intro i c
  have «k» := (h.mono <| le_add_of_nonneg_left (view L F R.backs r |>.comap f).nonneg |>.trans
      <| holds_back L «R» r i |>.comap f).right c
  simp at «k»
  simpa [width_tail_union hr i.2] using ord_taps_image F hb.add_right c Res tail_ne «k»
      <| «tail» I r
end

variable [Finite Y] [Nonempty Y] {«R» : Rows «X»} {R' : Rows Y}
  {e : «X» ≃ Y} {r : ℝ}
variable (he : R.env.IsIso R'.env e) (b : Body L Y)
include he in
omit [Nonempty Y] in
theorem le_iso : Z r → X b.backed R' r ord ≤
    (b.comap e |>.backed «R» r).ord :=
  by
  intro hr
  let d := X view L F R'.backs r comap e
  rw [← ord_equiv _ e]
  apply ord_mono (sep_backed .. |>.comap e.injective) (by
    rw [backed,comap_add]; exact add_le_add Res le_add le_rfl: (b.backed ..).comap e
        ≤ V b.comap e backed «R» r + d) |>.trans
  simp only [d,back_sum,comap_sum,comap_taps]
  apply price_free_sum ..
  intro i s
  have hg : R.env.Typed _ <| coord R' i ∘ e := names _ _ «k» he.local «k» i le_rfl
  simpa   using free_rear hr (sep_backed .. |>.add_right s) (by
    simp
    exact holds_view.left _ |>.right s : Holds _ <| view .. |>.comap id) hg

/-- The stage at scale r. -/
def stage (b : Body L «X») «R» r := X b.backed «R» r ord - r * R.base
include he in
theorem stage_iso : Z r → stage F b.comap e «R» r
    = stage b R' r :=
  by
  have auxLemma (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : Z r) :
    (b.comap e |>.backed «R» r).ord = X b.backed R' r ord
  apply le_antisymm _ <| le_iso he b hr
  simpa using le_iso he.symm F b.comap e hr
  intro hr
  rw [stage,stage, auxLemma he b hr, ← ord_std L «R» hr, ← (by
    rw [comap_tap,← taps_singleton,← taps_singleton]
    exact taps_congr μ _ _ e.injective.eq_iff : (tap L 0 id).comap e
        = tap ..), auxLemma he _ hr, ord_std _ _ hr]
