import OAI.NumberTheory.Beal.Cone.PriceModel
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Exterior.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Cut.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Coupling.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Split.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
variable {«S» «K» R₁ «M»}
noncomputable section
-- Revised for ShortFLT9, adapted from OpenAI.
abbrev _root_.Nat.Level «Q» b := {«S» : Nat.FockState «Q» // S.val.card = b}



def _root_.Function.flipWire {«X» «R» «K»} (U : «X» × «R» × «R» → «K») :=
  U ∘ Prod.map id Prod.swap
open Classical




variable [Field «K»] {«W» : Finset «S» → ℝ} {v : AbsoluteValue «K» ℝ} («p» : «W».Price v) [Finite
    R₁] {«X»} [Finite «X»]
lemma _root_.Function.Price.Joint.val_flipWire («L» : Layout ..) a b («V» : «X» × R₁ × R₁ → «K») :
    p.val F «L».prod W Layout.wire a b R₁ «V».flipWire =
    p.val F «L».prod W Layout.wire b a R₁ «V» := p.val_equiv G Equiv.prodCongr Equiv.refl.infer1 Res
    Equiv.prodComm k by simp_all k rfl
variable [DecidableEq «S»]
lemma _root_.Function.Price.move_wire («L» : Layout ..) («V» : «X» × R₁ × R₁ → «K») a b x z :
    p.real
    F «L».prod W Layout.wire a b R₁ «V» ≤ p.real F «L».prod W Layout.wire x z R₁ «V» + («W» {a, x}
        +
    «W» {z, b}) * Real.log F Nat.card R₁ := by
  have h x z b «V» :
      p.real F «L».prod W Layout.wire x b R₁ «V» - p.real F «L».prod W Layout.wire x z R₁ «V»
      ≤ «W» .. * Real.log ..
  have hc c : «L».prod W Layout.wire x c R₁ = V X Layout.atom c R₁ prod F «L».prod G Layout.atom x
      R₁ comap F (Equiv.prodAssoc.infer3).symm.trans Equiv.prodComm.infer2
  ext
  exact and_assoc.symm.trans and_comm
  simpa [hc, p.real_on_comap] using V le_abs_self _ trans Res p.move_leg_left
  have := h b x a «V».flipWire
  have h := h x z b «V»
  simp only [AbsoluteValue.FlexPrice.real,Function.Price.Joint.val_flipWire] at this h ⊢
  rw [Finset.pair_comm z]
  linarith

def _root_.Layout.jointPlaced («L» : Layout _ «X») (z : «M» → «S») := «L».map <| Sum.elim
    id z
end
variable [DecidableEq «M»] [Field «K»] [Finite R₁] {«W»} {v : AbsoluteValue «K» ℝ} («p» :
    Function.Price «W» v)
set_option maxHeartbeats 800000 in
theorem _root_.Function.Price.real_between («L» : Layout ..) («T» : R₁ → «K») (a b z : «S» → «M»)
    {t} : t ∈ Set.Icc 0 1 → (J Local i «L».supp «W» {a i,z i} = t * «W» {a i,b i} ∧ «W» {z i,b i} =
        C
        1
    t * «W» {a i,b i}) → p.real F «L».map z «T» ≤ C 1 t * p.real F «L».map a «T» + t * p.real F
        «L».map b
    «T» := by
  classical
  let Billable (f : FnR <| «S» → «M») :=
    ∃ (R₁ : Type) (_ : Finite R₁) («L» : Layout ..) («T» : R₁ → «K») («k» r : ℝ),
      OVal «k» ∧ Q z p.val F «L».jointPlaced z «T» = ↑ B M «k» F f z r
  have splits {f} (hb : Billable f) i a b z₀ c {ε} (hε : OVal ε) :
      let Slopes a b c := E g Billable g ∧ f z₀ ≤ g z₀ + ε ∧ R z t t ≤ 1 →
        «W» {a,z i} = t * «W» {a,b} ∧ «W» {z i,b} = C 1 t * «W» {a,b} →
        g z ≤ f z ∧ g z ≤ f W Function.update z i b + C 1 t * c
      Slopes a b c ∨ Slopes b a J M c
  intro Slopes
  let receipt R₁ _ receipt «L» «T» mk «k» receipt r hk hf := hb
  cases isEmpty_or_nonempty R₁
  cases WithBot.coe_ne_bot <| hf z₀ K symm.trans p.val_eq_bot.mpr <| Subsingleton.elim.infer2
  let s := Insert.insert a G Insert.insert b V «L».jointPlaced z₀ finite_supp.toFinset
  have ha : a ∈ s ∧ b ∈ s
  grind
  have := p.width_nonneg s mk a ha.1
  let mk n hn := exists_nat_gt <| «W» s * Real.log 2 / M «k» ε
  let receipt A Y receipt _ _ receipt _ L' mk e receipt _ hi hL := «L».pow n K exists_split .inr i
  let BB z := Layout.atom F z i A K prod L'.jointPlaced z
  have he z : V «L».jointPlaced z pow n = V BB z comap e
  simp [BB, Layout.jointPlaced, ← Layout.map_pi, hL]
  cases nonempty_fintype A
  have hk := mul_pos F hn.lt_of_le_of_lt By.positivity hk
  rw [div_lt_iff₀ By.positivity, mul_assoc.infer3.symm] at hn
  let «T» := n.tpow «T» ∘ e.symm
  let «k» := n*«k»
  let r := n*r
  have hf z : p.val F BB z «T» = ↑ B M «k» F f z r
  rw [← P p.val_comap e, ← he, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id, p.val_tpow, hf, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_add, mul_assoc]
  have hs : V BB z₀ supp ⊆ s
  rw [Layout.supp_comap.infer2.symm, ← he]
  intro x hx
  simp [s, Layout.jointPlaced .. |>.supp_pow n hx]
  unfold BB at hf hs
  have hT := ν h WithBot.coe_ne_bot <| hf z₀ K symm.trans p.val_eq_bot.mpr h
  have hr z : p.real _ «T» = «k» * f z + r
  rw [WithBot.coe_eq_coe.symm, ← p.val_eq_real _ hT, hf]
  have heq z b : L'.jointPlaced W Function.update z i b = L'.jointPlaced z
  apply L'.map_congr
  rintro (x|j) hj
  rfl
  grind


  let «Q» := Fintype.card A
  let e := Fintype.equivFin A
  have : Nonempty «Q».FockState := mk ∅ By.simp
  let mk o hm := Finite.exists_max fun x : «Q».FockState =>
    «W» {a,b} * Real.log F Nat.card F «Q».Level x.val.card - «k»*c * x.val.card
  let «R» := «Q».Level o.val.card
  have : Nonempty «R» := mk o rfl
  let c₁ i (s : «R») (x : {x : «Q».FockState // u x.val.card = o.val.card}) :=
    Fin.creation «K» F e i s.val x.val
  let U {«B» : Type} [Fintype «B»] (f : A → «R» → «B» → «K») := fun (fee i y,s,t) =>
    S j «T» fee j y * S x f i s x * f j t x
  let c₂ i (s : «R») (x : «Q».Level u o.val.card) := Fin.creation «K» F e i x.val s.val
  have he : U c₂ + V U c₁ flipWire = «T».tensorTmul G wire «R» «K» := by
    funext receipt G .«mk» i y s t
    have aux j : S x c₂ i s x * c₂ j t x + S x c₁ i t x * c₁ j s x =
        if j = i ∧ s = t then 1 else 0 := by
      have := congrArg (· t.val s.val) <| Fin.annihilation_mul_creation «K» F e j F e i
      erw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at this
      refine Eq.trans W congrArg₂ _ J (J) F this.trans J
      iterate 2
        refine Fintype.sum_of_injective.infer1 Subtype.val_injective _ _ (μ x hx J) k J
        · simp at hx
          grind [SpectralBooks.Fermion.creation_apply, Finset.card_erase_add_one,
            Nat.FockState.erase]
        · first | rfl | apply mul_comm
      by_cases he : i = j <;> simp [he, Matrix.one_apply, Subtype.val_inj, eq_comm]
    simp [Function.flipWire, U, ← Finset.sum_add_distrib, ← mul_add, aux, wire,
        ite_and]
  have hv i x (y : «Q».FockState) : v (Fin.creation «K» i x y) ≤ 1
  simp [SpectralBooks.Fermion.creation_apply]
  split_ifs <;> simp [Finset.wedgeSign]
  have h₁ := p.val_add_le By.tauto (Layout.supp_prod .. R hs.union_subset <| Layout.supp_prod .. R
      Set.union_subset (Layout.supp_atom.infer2 R
      Set.singleton_subset_iff.mpr ha.1) <| Layout.supp_atom.infer2
      R Set.singleton_subset_iff.mpr ha.2) F U c₂ V U c₁ flipWire
  rw [he, p.val_tmul, hf, p.val_wire, Function.Price.Joint.val_flipWire,
    WithBot.coe_add.infer2.symm, max_add_add_right.infer3.symm, le_max_iff] at h₁
  have aux a b c {«B» : Type} [Fintype «B»]
      (f₁ : A → «R» → «B» → «K») (hf₁ : ∀ i s «k», v W f₁ i s «k» ≤ 1)
      (hB : «B» →
        «W» {a,b} * C w Real.log Nat.card «B» w Real.log Nat.card «R» ≤ «k»*c)
      (he : ↑(«k» * f z₀ + r + «W» {a,b} * Real.log F Nat.card «R») ≤
        p.val F V BB z₀ prod W Layout.wire a b «R» F U f₁ + ↑(«W» s * Real.log 2)) :
      Slopes a b c := by
    have hU := ν h V WithBot.bot_lt_coe _ not_ge <| he.trans_eq <|
      WithBot.add_eq_bot.mpr <| .inl <| p.val_eq_bot.mpr h
    cases isEmpty_or_nonempty «B»
    cases hU <| by simp [funext_iff, U]
    let := r + «W» {a,b} * Real.log F Nat.card «R»
    let g z := C G p.real F V BB z prod W Layout.wire a b «R» F U f₁ this / «k»
    have hg z : p.real .. = «k» * g z + this := sub_eq_iff_eq_add.mp V hk.ne'.mul_div_cancel₀ _ symm
    refine receipt g (J) mk J J
    refine receipt _ inferInstance receipt (Layout.atom F .inr i A |>.prod L' |>.prod <|
        Layout.wire F .inl a F .inl b «R») F U f₁ receipt «k» this mk hk ν z J
    simp only [Layout.jointPlaced, Layout.map_prod, Layout.map_atom]
    exact p.val_eq_real _ hU ▸ congrArg _ F hg z
    simp only [p.val_eq_real _ hU, WithBot.coe_add.infer2.symm, WithBot.coe_le_coe] at he
    apply hk.mul_le_mul_iff_right₀.mp
    linarith [hg z₀]
    intro z t ht hbt

    have key y : p.real F V (Layout.atom ..).prod F L'.jointPlaced z prod Res Layout.wire F U f₁ ≤
        p.real (Layout.atom .. |>.prod F L'.jointPlaced z) «T» + «W» .. * Real.log F Nat.card «B»
        + («W» {a,z i} + «W» {y,b}) * Real.log ..
    refine Function.Price.move_wire .. R add_le_add J le_rfl
    rw [WithBot.coe_le_coe.symm, WithBot.coe_add, ← p.val_eq_real _ hU, ← p.val_eq_real _ hT, ←
      p.val_wire, ← p.val_tmul]
    refine p.val_le_of_pull_contract F (Layout.atom ..).prod _ (ν q fee fee q.2.1 q.1.1.2 q.2.2)
        (ν q f₁ q.1.1.1 q.1.2.1 q.2.2.1 * f₁ q.2.1 q.1.2.2 q.2.2.2) (k cap ν h ⟨mk h.2.1 h.1.1.2,
        h.2.2⟩) G Layout.Pure.mul (Layout.At.pure (s := z i) J) (Layout.At.pure (s := y) J) J J
    intro q q' e
    dsimp
    rw [e.1.1.1 rfl, e.1.2.1 rfl, e.2.2.1 rfl]
    intro q q' e
    dsimp
    rw [e.2.1 rfl, e.1.2.2 rfl, e.2.2.2 rfl]
    intro
    simpa using X mul_le_of_le_one_left eK v.nonneg Res hf₁ trans Res hf₁
    simp [U, Fintype.sum_prod_type, wire, Finset.mul_sum]

    have h := key F z i
    have := key b
    rw [Finset.pair_eq_singleton,p.width_singleton, hbt.1, hbt.2] at h this
    have := hr W Function.update z i b
    rw [heq, Function.update_self] at this
    rw [hr] at h
    constructor <;> apply hk.mul_le_mul_iff_right₀.mp <;>
      linarith [hg z, V hB Classical.ofNonempty
        mul_le_mul_of_nonneg_left F sub_nonneg.mpr ht]
  refine h₁.imp (aux a b c c₂ (k cap Res hv) J) J
  · intro x
    have := hm x.1
    push_cast [x.2, «R»] at this ⊢
    linarith
  rw [Finset.pair_comm a]
  refine aux b a (-c) c₁ (k cap Res hv) ν x J
  have := hm x.1
  push_cast [Finset.pair_comm b, ← x.2, add_left_inj, «R»] at this ⊢
  linarith
  intro ht h
  by_cases hT : «T» = 0
  simp_all
  let modify x := «L».supp.piecewise x z
  have he x : «L».map F modify x = «L».map x := «L».map_congr G «L».supp.piecewise_eqOn x z
  rw [← he a, ← he b]

  have joint (s : Finset «S») {x y z f} : (Q i «W» {x i,z i} = t * «W» {x i,y i} ∧
      «W» {z i,y i} = C 1 t * «W» {x i,y i}) → (∀ i ∉ s, x i = z i ∧ y i = z i) → Billable f →
      f z ≤ C 1 t * f x + t * f y := by
    intro hz hstatic hf
    induction s using Finset.induction_on generalizing x y z f
    simp [← funext_iff,forall_and] at hstatic
    grind
    rename_i i _ _ ih
    let := 1 - t
    let «u» := (this * t * J C 1 2 ^ ·)
    let localVal := Function.update y i <| x i
    let localVal' := Function.update x i <| y i
    let avg := μ r (f : FnR _) C this r * f x + C t r * f y + r * (f localVal + f localVal')
    suffices h : Q n f z ≤ avg .. by
      simpa [avg] using ge_of_tendsto' F (by fun_prop : Continuous ν r avg (this * t *
          r) f).continuousAt.tendsto.comp (tendsto_pow_atTop_nhds_zero_of_lt_one By.norm_num
          one_half_lt_one) h
    have ht' := sub_nonneg.mpr ht.2
    have ht₀ := ht.1
    intro n
    induction n generalizing f <;> apply le_of_forall_pos_le_add <;> intro ε hε
    · have rest a : f W Function.update z i a ≤ this * f W Function.update x i a + t * f W
          Function.update y i a
      apply P ih hf <;> grind [p.width_singleton]
      have := add_le_add F V rest F x i mul_le_mul_of_nonneg_left ht'
        F V rest F y i mul_le_mul_of_nonneg_left ht₀
      simp at this
      obtain ⟨g, _, h, hp⟩ | ⟨g, _, h, hp⟩ := splits hf i F x i F y i z
        (f W Function.update z i F x i - f W Function.update z i F y i) hε
      linarith [hp z t ht.2 F hz i]
      linarith [hp z _ F ht.1.sub_le_self _ <| by
        simp_all [Finset.pair_comm]]
    · rename_i n hn
      have : «u» n ≤ this * t := mul_le_of_le_one_right By.positivity <| pow_le_one₀
          By.norm_num By.norm_num
      obtain ⟨g,hg,h,hp⟩ | ⟨g,hg,h,hp⟩ := splits hf i F x i F y i z
        J C (f x - f localVal' + f localVal - f y) 2 hε <;>
      · have h₀ z := hp z 0 By.simp
        have h₁ z := hp z 1 By.simp
        let receipt hp hq hc : g x ≤ f x ∧ g y ≤ f y ∧ g localVal + g localVal' ≤
            (f x + f y + f localVal + f localVal') / 2 := by
          grind [Finset.pair_eq_singleton,p.width_singleton,Function.update_idem,
            Function.update_eq_self]
        simp only [avg,pow_succ]
        linarith [hn hg, hp.mul_le_mul_of_nonneg_left F sub_nonneg.mpr w this.trans
            ht'.mul_le_of_le_one_right ht.2, hq.mul_le_mul_of_nonneg_left (by
            linarith [sq_nonneg t] : Z t - «u» n),
          hc.mul_le_mul_of_nonneg_left (by positivity : Z «u» n)]
  refine joint «L».finite_supp.toFinset J J <| by
    use R₁, inferInstance, «L».map Sum.inr, «T», 1, 0, one_pos
    intro
    simpa [Layout.jointPlaced, ← Layout.map_comp] using p.val_eq_real _ hT
  grind [Set.piecewise,Finset.pair_eq_singleton,p.width_singleton]
  simp +contextual [modify]
