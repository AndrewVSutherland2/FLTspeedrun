-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.Ordinary
import OAI.NumberTheory.Beal.Gauss.Diagonal
import OAI.NumberTheory.Beal.Cone.Rear

noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
section
variable {L : PriceModel} {X : Type} {t : ℝ} {b₀ b₁ bm : Body L X}
abbrev mix (t : ℝ) (a : Plane × Plane) := (1-t) • a.1 + t • a.2

/-- Three bodies have representatives with sites and diagonal penalties interpolating
simultaneously. -/
theorem slide_witness (hs : Slide t b₀ b₁ bm) :
    ∃ (I : Type) (_ : Finite I) (D : Layout ..)
      (u₀ u₁ um : X → I → L.K) (d₀ d₁ : I → L.K),
      b₀.Gen ⟨I, D.map Prod.fst, u₀⟩ ∧ b₁.Gen ⟨I, D.map Prod.snd, u₁⟩ ∧
      bm.Gen ⟨I, D.map <| mix t, um⟩ ∧
      (∀ x i, u₀ x i = um x i * d₀ i) ∧ (∀ x i, u₁ x i = um x i * d₁ i) ∧
      D.Pure d₀ ∧ D.Pure d₁ ∧ (∀ i, d₀ i ≠ 0) ∧ (∀ i, d₁ i ≠ 0) ∧
      ∀ i, (1-t) * Real.log (L.av <| d₀ i) + t * Real.log (L.av <| d₁ i) = 0 := by
  induction hs with
  | refl b =>
    let α := b.out.coeff
    let diag (a : Plane) := (a,a)
    refine ⟨_,inferInstance,b.out.lay.map diag,α,α,α,fun _ => 1,fun _ => 1,?_,?_,?_,
      by simp,by simp,Layout.pure_const ..,Layout.pure_const ..,by simp,by simp,by simp⟩
    simpa [← Layout.map_comp, show Prod.fst ∘ diag = id from rfl] using b.out_gen
    simpa [← Layout.map_comp, show Prod.snd ∘ diag = id from rfl] using b.out_gen
    simpa  [← Layout.map_comp, (by funext ; simp [mix,diag, ← add_smul] : mix t ∘ diag = id)] using
      b.out_gen
  | add _ _ ih₁ ih₂ =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,n₀,n₁,h⟩ := ih₁
    obtain ⟨J,_,D',u₀',u₁',um',d₀',d₁',g₀',g₁',gm',e₀',e₁',h₀',h₁',n₀',n₁',h'⟩ := ih₂
    refine ⟨_,inferInstance,_,fun x => tmul (u₀ x) <| u₀' x,
      fun x => tmul (u₁ x) <| u₁' x, fun x => tmul (um x) <| um' x,
      _,_,?_,?_,?_,?_,?_,h₀.tmul h₀',h₁.tmul h₁',
      fun i => mul_ne_zero (n₀ _) <| n₀' _,fun i => mul_ne_zero (n₁ _) <| n₁' _,?_⟩
    simp; exact g₀.add g₀'
    simp; exact g₁.add g₁'
    simp; exact gm.add gm'
    intro x i; simp  [tmul_apply,e₀,e₀']; exact mul_mul_mul_comm ..
    intro x i; simp  [tmul_apply,e₁,e₁']; exact mul_mul_mul_comm ..
    intro i
    simp
    rw [Real.log_mul (L.av.ne_zero <| n₀ _) <| L.av.ne_zero <| n₀' _,
        Real.log_mul (L.av.ne_zero <| n₁ _) <| L.av.ne_zero <| n₁' _]
    linear_combination h i.1 + h' i.2
  | comap _ f ih =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h⟩ := ih
    exact ⟨I,inferInstance,D,_,_,_,d₀,d₁,g₀.comap f,g₁.comap f,gm.comap f,
      fun x => e₀ _, fun x => e₁ _, h⟩
  | shift _ a p ih =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,h⟩ := ih
    let f (x : Plane × Plane) := (x.1+a,x.2+p)
    refine ⟨I,inferInstance,_,u₀,u₁,um,d₀,d₁,?_,?_,?_,e₀,e₁,h₀.map f,h₁.map f,h⟩
    simpa  [Body.shift, Fam.map, ← Layout.map_comp, Function.comp_def] using g₀.map _
    simpa  [Body.shift, Fam.map, ← Layout.map_comp, Function.comp_def] using g₁.map _
    simpa  [Body.shift, Fam.map, ← Layout.map_comp, Function.comp_def, f,
      mix, add_add_add_comm] using gm.map _
  | @leg X I _ _ _ _ f c₀ c₁ cm a p n₀ n₁ nm g₀ g₁ gm h =>
    let u (c : I → L.K) x i := c i * f i x
    have e c x i : u c x i = u cm x i * (c i / cm i)
    grind
    refine ⟨I,inferInstance,.atom (a,p) _,_,_,_,_,_,?_,?_,?_,e c₀,e c₁,
      (Layout.at_atom _ _).pure,(Layout.at_atom _ _).pure,
      fun i => div_ne_zero (n₀ _) <| nm _,fun i => div_ne_zero (n₁ _) <| nm _,?_⟩
    simp; exact g₀.atSite a
    simp; exact g₁.atSite p
    simp; exact gm.atSite _
    intro i
    simp
    rw [Real.log_div (L.av.ne_zero <| n₀ i) <| L.av.ne_zero <| nm i,
        Real.log_div (L.av.ne_zero <| n₁ i) <| L.av.ne_zero <| nm i]
    linear_combination -h i

theorem slide_ord [Finite X] (hs : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1) :
    bm.ord ≤ (1-t) * b₀.ord + t * b₁.ord := by
  obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,n₀,n₁,h⟩ := slide_witness hs
  let := Fintype.ofFinite X
  rw [ord_eq gm,ord_eq g₀,ord_eq g₁]
  let T (u : X → I → L.K) i := ∑ᶠ x, u x i
  have et {u } {d } (e : ∀ x i, u x i = um x i * d i) : T u = T um * d
  funext ; simp only [T,e,Pi.mul_apply,finsum_eq_sum_of_fintype,Finset.sum_mul]
  change L.price.real .. ≤ (1-t) * L.price.real _ (T u₀) + t * L.price.real _ (T u₁)
  rw [et e₀, et e₁]
  exact L.core.diag D _ _ _ ht h₀ h₁ n₀ n₁ h
end

variable {L : PriceModel} {X Y Z : Type}
section
section
variable {b c : Body L X}
variable {t u : Fam L.K X}
/-- Feed through a tensor `A`: if a family available from body `c` gets converted
to body `b` upon contraction with `A`, the price of using `b` instead of `c` is
at most the price of `A`. -/
theorem frame_contract [Fintype u.idx]
    (ht : b.Gen t) (hu : c.out.Sim L.int u) A
    (e : ∀ x j, t.coeff x j = ∑ i, u.coeff x i * A (i,j))
    {d : ℝ} (hd : L.price.val (u.lay.prod t.lay) A ≤ ↑d) : b.FrameLE c d := by
  intro Y _ _ f s hs
  rw [← WithBot.coe_le_coe, WithBot.coe_add,
    ← val_ord (s.out_gen.add <| ht.comap f) <| hs.add_right _,
    ← val_ord (s.out_gen.add <| c.out_gen.comap f) <| hs.add_right _]
  apply le_trans _ <| add_le_add (val_le_of_sim <| (Fam.sim_refl s.out).tmul <| hu.comap f) hd
  rw [← L.price.val_tmul]
  refine L.price.val_le_of_pull_contract u.lay
    (fun p => ((p.1.1,p.2),(p.2,p.1.2))) _ ?_ (Layout.pure_const ..)
    (fun _ => (map_one _).le) ?_
  exact fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.2,h.1.2⟩
  intro 
  let := Fintype.ofFinite Y
  simp only [mul_one,tmul_apply,Fam.total_apply, Fam.tmul,Fam.comap, e,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

/-- A separating body is powerful enough to produce anything for finite cost. -/
theorem exists_frame [Finite X] (hc : c.Sep) (b : Body ..) : ∃ d, b.FrameLE c d := by
  obtain ⟨V,hV,hs⟩ := sep_sim_view c.out_gen hc
  let := Fintype.ofFinite V.Space
  refine ⟨_,frame_contract b.out_gen hs ((Fam.view ..).tmul b.out).total ?_
    <| L.price.val_le_real ..⟩
  simp [ Fam.total_view_tmul_encode b.out hV .., Fam.view,Fam.basis]

theorem frame_shift {d } (h : b.FrameLE c d) a :
    (b.shift a).FrameLE (c.shift a) d := by
  intro Y _ _ f s hs
  have k := h f _ <| hs.shift <| -a
  rw [← ord_shift _ a, ← ord_shift (_ + c.comap f) a] at k
  simpa using k

theorem frame_sum {I } s {b c : I → Body L X} {d : I → ℝ}
    (h : ∀ i ∈ s, (b i).FrameLE (c i) <| d i) :
    (∑ i ∈ s, b i).FrameLE (∑ i ∈ s, c i) <| ∑ i ∈ s, d i := by
  induction s using Finset.induction_on with
  | empty => simp [FrameLE]
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (h i <| by simp).add <| ih fun j hj => by
      apply h j
      simp [hj]
end

section
variable {I : Type}
variable {M N : Leg L X} {f g : I → X → L.K} {a p : Plane}
theorem sim_atSite [Finite I] a (hg : ∀ i, g i ∈ M.space) :
    (M.atSite a).out.Sim L.int <| Fam.atom a g := by
  obtain ⟨_,_,h⟩ := M.exists_gen
  exact ((M.atSite a).out_gen.sim (h.atSite a).mem).trans <| h.sim a hg

theorem diag [Fintype I] [DecidableEq I] a p (d : I → L.K) :
    L.price.val (Layout.wire a p I) (fun v => if v.1 = v.2 then d v.1 else 0) =
      soft (dist a p) fun i => logBot <| L.av <| d i := by
  rw [(by
    funext ⟨x,y⟩
    simp [ite_and, eq_comm] : (fun v  => if v.1 = v.2 then d v.1 else 0) =
      ∑ i, d i • fun v => if v = (i,i) then 1 else 0), L.price.direct (s := {a,p}) <| by simp]
  simp [L.price.val_smul,L.price.val_delta,Flat.Cap.width_pair]
  exact (Layout.supp_prod ..).trans <| Set.union_subset
    ((Layout.supp_atom ..).trans <| by simp)
    <| (Layout.supp_atom ..).trans <| by simp
  intro c hc i j v w h hv hw
  have ev : v = (i,i) := Classical.byContradiction fun h => by
    apply hv
    simp [h]
  have ew : w = (j,j) := Classical.byContradiction fun h => by
    apply hw
    simp [h]
  subst v w
  simp at hc
  exact hc.elim h.1 h.2

theorem soft_real [Fintype I] [Nonempty I] {D } (h : D ≠ 0) (s : I → ℝ) :
    soft D (fun i => ↑(s i)) = ↑(D * Real.log (∑ i, Real.exp (s i / D))) := by
  simp only [soft, ite_eq_right h, scaleBot_coe,expBot_coe,div_eq_inv_mul]
  rw [logBot_of_ne_zero <| by positivity,scaleBot_coe]

/-- Simulate leg M at p if its generators are multiples of
observables of leg N. Pay just wire cost. -/
theorem send [Fintype I] (hf : M.Gen f) (d : I → L.K)
    (hg : ∀ i, g i ∈ N.space) (e : ∀ i x, f i x = g i x * d i)
    {r : ℝ} (hr : soft (dist a p) (fun i => logBot <| L.av <| d i) ≤ ↑r) :
    (M.atSite p).FrameLE (N.atSite a) r := by
  apply frame_contract (hf.atSite p) (sim_atSite a hg) _ _ <| (diag ..).trans_le hr
  simp [Fam.atom,e]

theorem leg_discount a u (hu : u ≠ 0) (h : ∀ f ∈ M.space, u • f ∈ N.space) :
    (M.atSite a).FrameLE (N.atSite a) <| -Real.log (L.av u) := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  apply send hf _ fun i => h _ <| hf.mem i
  intro i x; rw [Pi.smul_apply, smul_eq_mul,mul_right_comm,mul_inv_cancel₀ hu,one_mul]
  rw [dist_self,soft_zero,map_inv₀,
    logBot_of_ne_zero <| inv_ne_zero <| L.av.ne_zero hu, Real.log_inv]
  exact Finset.sup_le fun _ _ => le_rfl

theorem wire [Finite X] [Fintype I] (hg : M.Gen f) (v : X → Y)
    (hv : ∀ x x', v x = v x' → ∀ i, f i x = f i x')
    (s : I → ℝ) (hs : ∀ i x, L.av (f i x) ≤ Real.exp (-s i)) (hne : a ≠ p) :
    (tap L a v + M.atSite p).FrameLE (tap L a v)
      <| dist a p * Real.log (∑ i, Real.exp (-s i / dist a p)) := by
  suffices h : (M.atSite p).FrameLE ((Leg.tap L v).atSite a)
      _ by
    simpa using h.add_left <| tap L a v
  choose d hd using fun i => L.onto _ <| Real.exp_pos _
  apply send hg d (g := fun i x => f i x / d i)
  refine fun i => ⟨fun x => L.mem_int.mpr ?_, fun x y h => by simp  [hv x y h]⟩
  simpa [hd] using (div_le_one <| Real.exp_pos _).mpr <| hs ..
  intro i x; rw [div_mul_cancel₀]
  apply L.av.ne_zero_iff.mp
  rw [hd]; positivity
  simp only [hd,logBot_exp]
  cases isEmpty_or_nonempty I
  rw [soft_empty]; exact bot_le
  exact (soft_real (dist_ne_zero.mpr hne) _).le

theorem frame_tap [Finite X] [Finite Y] [Nonempty Y] (v : X → Y) a p :
    (tap L p v).FrameLE (tap L a v) <| dist a p * Real.log (Nat.card Y) := by
  let := Fintype.ofFinite Y
  rw [← Leg.tap_atSite, ← Leg.tap_atSite]
  apply send Leg.gen_tap (fun _ => 1) Leg.gen_tap.mem
  simp
  simp [soft_const,Nat.card_eq_fintype_card]
end

section
variable {b c d : Body L X}
/-- `b` holds `c`, i.e., absorbs a copy. -/
def Holds (b c : Body L X)  := b+c ≤ b
theorem Holds.eq (h : Holds b c) : b+c = b := le_antisymm h <| b.le_add c
theorem Holds.mono (h : Holds b c) (hd : d ≤ c) : Holds b d := (add_le_add le_rfl hd).trans h
theorem Holds.add (h : Holds b c) (k : Holds b d) : Holds b <| c+d := by
  rwa [Holds,← add_assoc,h.eq]

theorem Holds.left (h : Holds b c) d : Holds (d+b) c := by rw [Holds,add_assoc,h.eq]
theorem Holds.right (h : Holds b c) d : Holds (b+d) c := by
  rw [add_comm]; exact h.left _

theorem Holds.comap (h : Holds b c) (f : Y → X) : Holds (b.comap f) <| c.comap f := by
  rw [Holds,← comap_add,h.eq]

theorem Holds.shift (h : Holds b c) p : Holds (b.shift p) <| c.shift p := by
  rw [Holds,← add_shift,h.eq]

theorem Holds.in_sum {I } {s } {v : I → Body ..}
    {i } (h : Holds (v i) c) (hi : i ∈ s) : Holds (∑ i ∈ s, v i) c := by
  rw [← Finset.add_sum_erase _ _ hi]; exact h.right _

variable [Finite X] {p : Plane} {S : Finset Plane} {f : X → Y}
theorem holds_view {V : View Plane X} : Holds (view L V) <| view L V := (view_add_self ..).le
theorem holds_tap : Holds (tap L p f) <| tap L p f := holds_view
theorem holds_taps : Holds (taps L S f) <| taps L S f := holds_view
theorem Holds.sep (h : Holds b c) (hc : c.Sep) : b.Sep := h.eq ▸ hc.add_left _

theorem Holds.at_mem (h : Holds b <| taps L S f) (hp : p ∈ S) :
    Holds b <| tap L p f := h.mono <| tap_le_taps _ _ hp
theorem Holds.union {T } (h : Holds b <| taps L S f) (k : Holds b <| taps L T f) :
    Holds b <| taps L (S ∪ T) f := by
  rw [taps_union]; exact h.add k

/-- On-site interchange under side information. -/
theorem Holds.swap {g g' : X → Z} (h : Holds b <| taps L S f)
    (he : ∀ x y, f x = f y → (g x = g y ↔ g' x = g' y)) : b + taps L S g = b + taps L S g' := by
  rw [← h.eq, add_assoc, add_assoc]
  simp only [taps, ← view_sup]
  apply congrArg fun V => b + view L V
  ext p x y
  simp  [View.rel_sup, View.rel_copies, ← imp_and]
  exact imp_congr_right fun _ => and_congr_right <| he x y

theorem Holds.swap_tap {g g' : X → Z} (h : Holds b <| tap L p f)
    (he : ∀ x y, f x = f y → (g x = g y ↔ g' x = g' y)) : b + tap L p g = b + tap L p g' := by
  rw [← taps_singleton] at h
  simpa using h.swap he

theorem taps_congr {g : X → Z} (he : ∀ x y, f x = f y ↔ g x = g y) : taps L S f = taps L S g :=
  le_antisymm (taps_mono _ Finset.Subset.rfl fun x y => (he ..).mpr)
    <| taps_mono _ Finset.Subset.rfl fun x y => (he ..).mp

theorem taps_split {I : Type} [Fintype I] {Z : I → Type} (g : ∀ i, X → Z i)
    (h : ∀ x y, f x = f y ↔ ∀ i, g i x = g i y) : taps L S f = ∑ i, taps L S (g i) := by
  simp  [taps, ← view_join]
  apply congrArg
  ext 
  simpa only [View.rel_copies,h,View.rel_join] using forall_comm

theorem taps_insert p S (f : X → Y) :
    taps L (insert p S) f = tap L p f + taps L S f := by
  rw [← Finset.singleton_union,taps_union,taps_singleton]
end

open Filter Topology
variable [Finite X] [Nonempty X] {b : Body L X}
variable {a : Plane}
section
variable [Finite Y] [AddCommGroup Y] {c : Body L Y}
abbrev mixed (b : Body L X) (c : Body L Y) (f : X → Y) (p : Plane)  :=
  b.comap Prod.fst + c.comap Prod.snd + tap L p fun x => x.2 - f x.1

/-- When the second body is shifted so its assignment tap ends at `p`, we
can unravel the mixed price as an independent product. -/
theorem anchor (hb : b.Sep) (hc : Holds c <| tap L a id) f
    {p z } (e : a + z = p) :
    (mixed b (c.shift z) f p).ord = (b + tap L p f).ord + c.ord := by
  have h := hc.shift z
  rw [shift_tap,e] at h
  have k := (h.comap Prod.snd).left <| b.comap Prod.fst
  rw [comap_tap,Function.id_comp] at k
  rw [mixed,k.swap_tap (g' := f ∘ Prod.fst), add_right_comm, ← comap_tap, ← comap_add,
    ord_prod (hb.add_right _) <| h.sep <| sep_tap _, ord_shift]
  intro x y he; simp [he]

/-- With two anchors beyond the shifted coincidence along a line
(one exactly at the interpolation), convexity forces a lower bound. -/
theorem two_anchors (hb : b.Sep) (hc : Holds c <| tap L a id) f
    {p } {r : ℝ} (hr : 1 < r) (hc' : Holds c <| tap L (p - r • (p-a)) id) :
    (b + tap L p f).ord + c.ord ≤ (mixed b c f p).ord := by
  let t := r⁻¹
  have hr0  := one_pos.trans hr
  have ht  := inv_lt_one_of_one_lt₀ hr
  have h := slide_ord (by
    have k := Slide.refl c (t := t).shift 0 <| r • (p-a)
    rw [shift_zero,smul_zero,zero_add, inv_smul_smul₀ hr0.ne'] at k
    exact ((Slide.refl _).add <| k.comap Prod.snd).add <| .refl _ : Slide t _ _ <| mixed b _ f p)
      ⟨(inv_pos.mpr hr0).le,ht.le⟩
  rw [anchor hb hc f <| by abel, anchor hb hc' f <| sub_add_cancel ..] at h
  nlinarith

/-- Supply a nearby second anchor at arbitrarily low cost. -/
theorem one_anchor (hb : b.Sep) (hc : Holds c <| tap L a id) f p :
    (b + tap L p f).ord + c.ord ≤ (mixed b c f p).ord := by
  have kc := hc.sep <| sep_tap _
  let q (r : ℝ) := p - r • (p-a)
  have ht' := (tendsto_const_nhds (x := a).dist <| by
    simpa [q] using (by fun_prop : Continuous q).continuousWithinAt (x := 1) (s := Set.Ioi 1)
      |>.tendsto).mul_const (Real.log <| Nat.card Y)
    |>.const_add (mixed b c f p).ord
  rw [dist_self,zero_mul,add_zero] at ht'
  apply ge_of_tendsto ht'
  filter_upwards [self_mem_nhdsWithin] with r hr
  let d := tap L (q r) (id : Y → Y)
  apply (add_le_add le_rfl <| ord_mono kc <| c.le_add d).trans
  apply (two_anchors hb (hc.right d) f hr <| holds_tap.left _).trans
  have e v :
      mixed b c f p + v.comap Prod.snd = mixed b (c+v) f p
  unfold mixed
  rw [comap_add, add_right_comm _, add_assoc <| b.comap Prod.fst]
  have k := frame_tap id a (q r) Prod.snd _ ((hb.prod kc).add_right _ : (mixed b c f p).Sep)
  rwa [e,e,hc.eq] at k

/-- Extra tap cost on first body is bounded by the cost of shearing a
second body and tapping the second coordinate. -/
theorem mixing (hb : b.Sep) (hc : Holds c <| tap L a id) f p :
    (b + tap L p f).ord + c.ord ≤
      (b.comap Prod.fst + c.comap (fun x : X × Y => f x.1 + x.2) + tap L p Prod.snd).ord := by
  let e  := Equiv.prodCongrRight fun x => Equiv.addLeft <| f x
  have h := one_anchor hb hc f p
  rw [← ord_equiv _ e] at h
  simpa [mixed, e, Function.comp_def] using h

theorem ord_tap_group {f : X → Y} {S } (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b <| taps L S f) p :
    (b + tap L p f).ord ≤
      b.ord + (Flat.width (insert p S) - Flat.width S) * Real.log (Nat.card Y) := by
  obtain ⟨a,ha⟩ := hs
  have h' := mixing hb (holds_taps.at_mem ha) f p
  have k := h.comap (Prod.fst : X × Y → X)
  simp at k
  have hi := Finset.insert_nonempty p S
  rw [ord_taps L Y ⟨a,ha⟩, comap_taps, k.swap (g' := Prod.snd) <| by grind, add_assoc, add_comm <|
    taps .., ← taps_insert,
    ← Function.id_comp <| @Prod.snd X Y, ← comap_taps, ord_prod hb <| sep_taps hi,
    ord_taps L Y hi] at h'
  linear_combination h'
end

variable {f : X → Y} {S : Finset Plane}
/-- Width increment bound. With a nonempty set S of sites already tapping f,
adding copies on T costs at most the width increase times log alphabet size. -/
theorem ord_taps_le [Finite Y] (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b <| taps L S f) T :
    (b + taps L T f).ord ≤
      b.ord + (Flat.width (S ∪ T) - Flat.width S) * Real.log (Nat.card Y) := by
  have : Nonempty Y := ⟨f <| Classical.arbitrary X⟩
  let := Fintype.ofFinite Y
  let := (Fintype.equivFin Y).addCommGroup
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T _ ih =>
    rw [taps_insert,add_comm <| tap ..,← add_assoc,Finset.union_insert]
    linear_combination ord_tap_group (hb.add_right _) (hs.mono <| Finset.subset_union_left
      ) ((h.right _).union <| holds_taps.left _) p + ih

theorem ord_taps_image (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b <| taps L S f) T :
    (b + taps L T f).ord ≤
      b.ord + (Flat.width (S ∪ T) - Flat.width S) * Real.log (Nat.card <| Set.range f) := by
  have e T : taps L T f = taps L T (Set.rangeFactorization f)
  apply taps_congr
  intro _ _
  rw [Subtype.ext_iff]; rfl
  rw [e] at h ⊢
  exact ord_taps_le hb hs h T
end

theorem Holds.trans {b c d : Body L X} (h : Holds b c) (k : Holds c d) : Holds b d :=
  h.mono <| (le_add_of_nonneg_left c.nonneg).trans k

/-- Add several increments successively. The hypothesis allows an extra summand
during each increase (e.g., already includes earlier increments). -/
theorem price_add_sum {M : Type*} [AddCommMonoid M] (price : M → ℝ)
    b {ι } [Fintype ι] {v : ι → M} {d : ι → ℝ}
    (h : ∀ i c, price (b+c + v i) ≤ price (b+c) + d i) :
    price (b + ∑ i, v i) ≤ price b + ∑ i, d i := by
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm <| v i,← add_assoc,
      add_comm <| d i,← add_assoc]
    exact (h ..).trans <| add_le_add ih le_rfl

theorem price_free_sum {M : Type*} [AddCommMonoid M] (price : M → ℝ)
    b {ι } [Fintype ι] {v : ι → M} (h : ∀ i c, price (b+c + v i) ≤ price (b+c)) :
    price (b + ∑ i, v i) ≤ price b := by
  simpa using price_add_sum price b  (d := fun _ => 0) fun i c => by simpa using h ..

theorem taps_le_sum [Finite X] {ι : Type} [Fintype ι] {Z : ι → Type} {f : X → Y}
    (g : ∀ i, X → Z i) (h : ∀ x y, (∀ i, g i x = g i y) → f x = f y) S :
    taps L S f ≤ ∑ i, taps L S (g i) := by
  simp  [taps, ← view_join]
  exact view_mono L fun _ _ _ k ha => h _ _ fun i => k i ha

abbrev coord (R : Rows X) i x := R.equiv x i

variable [Finite X]
theorem back_sum L (R : Rows X) r :
    view L (R.backs r) = ∑ i, taps L (tail (R.tag i) r) (coord R i) := by
  rw [Rows.backs,← map_view,view_join,sum_map]
  exact Finset.sum_congr rfl fun _ _ => map_taps ..

theorem holds_back L (R : Rows X) r i :
    Holds (view L <| R.backs r) <| taps L (tail (R.tag i) r) <| coord R i := by
  rw [back_sum]
  exact Holds.in_sum  
    holds_taps <| Finset.mem_univ i

variable [Nonempty X]
/-- Exact price of full taps with backs. -/
theorem ord_backed_taps L (R : Rows X) S r :
    ((taps L S id).backed R r).ord =
      ∑ i, Flat.width (S ∪ tail (R.tag i) r) * Real.log (Nat.card <| R.α i) := by
  let T i := S ∪ tail (R.tag i) r
  let c i := taps L (T i) (id : R.α i → _)
  have ht i : (T i).Nonempty := (tail_ne ..).mono Finset.subset_union_right
  rw [(by
    rw [backed,taps_split (coord R) (f := id) fun x y =>
      R.equiv.injective.eq_iff.symm.trans funext_iff,
      back_sum, ← Finset.sum_add_distrib, comap_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← taps_union]
    simp  [c,comap_taps]; rfl : (taps ..).backed .. =
      (∑ i, (c i).comap fun x  => x i).comap R.equiv),ord_equiv,ord_pi  fun i => sep_taps <| ht i]
  exact Finset.sum_congr rfl fun i _ => ord_taps _ _ <| ht i

theorem ord_std L (R : Rows X) {r } (hr : 0 ≤ r) :
    ((tap L 0 id).backed R r).ord = r * R.base := by
  rw [← taps_singleton,ord_backed_taps,Rows.base,Finset.mul_sum]
  simp only [Finset.singleton_union,width_zero_tail hr,mul_assoc]

section
variable {b : Body L X} [Finite Y] {R : Rows Y} {r : ℝ}
/-- A typed rear tap is free with backs, retaining this freedom
under arbitrary assignment change and additions. -/
theorem free_rear {f } (hr : 0 ≤ r) (hb : b.Sep) (h : Holds b <| (view L <| R.backs r).comap f)
    {I } {g : Y → Z} (hg : R.env.Typed I g) :
    (b + taps L (tail I r) (g ∘ f)).ord ≤ b.ord := by
  let v (i : {i // R.tag i ≤ I}) := coord R i ∘ f
  apply (ord_mono (hb.add_right _) <| add_le_add le_rfl
    <| taps_le_sum v (fun _ _ k => hg fun i hi => k ⟨i,hi⟩) _).trans
  apply price_free_sum ..
  intro i c
  have k := (h.trans <| (holds_back L R r i).comap f).right c
  simp at k
  simpa [width_tail_union hr i.2] using ord_taps_image (hb.add_right c) (tail_ne ..) k <| tail I r
end

variable [Finite Y] [Nonempty Y] {R : Rows X} {R' : Rows Y}
variable {e : X ≃ Y} {r : ℝ}
omit [Nonempty Y] in
theorem le_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    (b.backed R' r).ord ≤ ((b.comap e).backed R r).ord := by
  let d := (view L <| R'.backs r).comap e
  rw [← ord_equiv _ e]
  apply (ord_mono ((sep_backed ..).comap e.injective) (by
    rw [backed,comap_add]; exact add_le_add (le_add ..) le_rfl : (b.backed ..).comap e ≤ (b.comap
      e).backed R r + d)).trans
  simp only [d,back_sum,comap_sum,comap_taps]
  apply price_free_sum ..
  intro i s
  have hg : R.env.Typed _ <| coord R' i ∘ e := fun _ _ k => he.local k i le_rfl
  simpa   using free_rear hr ((sep_backed ..).add_right s) (by
    simp
    exact (holds_view.left _).right s : Holds _ <| (view ..).comap id) hg

theorem ord_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    ((b.comap e).backed R r).ord = (b.backed R' r).ord := by
  apply le_antisymm _ <| le_iso he b hr
  simpa using le_iso he.symm (b.comap e) hr

/-- The stage at scale r. -/
def stage (b : Body L X) R r := (b.backed R r).ord - r * R.base
theorem stage_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    stage (b.comap e) R r = stage b R' r := by
  rw [stage,stage, ord_iso he b hr, ← ord_std L R hr, ← (by
    rw [comap_tap,← taps_singleton,← taps_singleton]
    exact taps_congr fun _ _ => e.injective.eq_iff : (tap L 0 id).comap e = tap ..), ord_iso he _
      hr, ord_std _ _ hr]
end OAI.NumberTheory.Beal.Cone.Proof
