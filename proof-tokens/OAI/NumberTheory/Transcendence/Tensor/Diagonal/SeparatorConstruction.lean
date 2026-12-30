import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
open Finset
variable {M₁} (Q₁ : ℕ)
section
abbrev _root_.Separator.Trial := Fin 1024
variable («w» : Fin M₁ → ℕ) {«V»} [Fintype «V»] («G») («p» : «V» → M₁.Fin) («Q») (f : W M₁.Fin) (i
    : Fin M₁)
def _root_.Fin.Hit («k» : Separator.Trial) d x below mass := (d = 0 → x =
    i) ∧ (tail d → 1024 * below ≤ k.val * d ∧ k.val * d < 1024 * B below mass)
def _root_.Function.separatorBelow x := S j if j < x then «w» j else 0
theorem _root_.Separator.below_plus x : «w».separatorBelow x + «w» x = S j if j ≤ x then «w» j else
    0 := by
  rw [Function.separatorBelow, show «w» x = S j W j x F «w» j
      by simp, Finset.sum_add_distrib.symm]
  grind
theorem _root_.Function.separatorHit i «k» : ∃! x, Fin.Hit i «k» (S j «w» j) x F «w».separatorBelow
    x F «w» x := by
  have {x y} (h : x < y) : _ + «w» x ≤ «w».separatorBelow y
  rw [Separator.below_plus]
  apply sum_le_sum
  grind
  by_cases hd : K S j «w» j
  simp [Fin.Hit, hd]
  obtain ⟨x, hx, hx'⟩ := Separator.Parent.window.infer2 <| by
    rw [Finset.mul_sum.infer3.symm]
    exact Nat.mul_lt_mul_of_pos_right k.isLt hd.pos_of_ne_zero
  simp only [mul_ite_zero.infer1.infer2.symm, Finset.mul_sum.infer3.symm, mul_add.infer3.symm,
      Function.separatorBelow.eq_def.infer2.symm] at hx hx'
  use x, ⟨By.tauto, .intro hx hx'⟩
  intro y hy
  obtain := hy.2
  rcases lt_trichotomy y x with lt|eq|gt
  grind
  assumption
  grind
def _root_.Fin.quantile  «k» := «w».separatorHit i «k» |>.exists.choose
theorem _root_.Separator.hit_iff  «k» x : i.Hit «k» (S j «w» j) x F «w».separatorBelow x F «w» x ↔
    x = Fin.quantile «w» i «k» := by
  have := «w».separatorHit i «k»
  exact mk (ν h this.unique h this.exists.choose_spec) ν e e.symm ▸ this.exists.choose_spec
def _root_.Fin.Pick (q : Separator.Trial → M₁.Fin) («P» : FnP Separator.Trial) x := (Q «k» ¬«P»
  «k») ∧ x = i ∨ E «k» «P» «k» ∧ x = q «k» ∧ J Q l «P» «k» ≤ l
abbrev _root_.Fin.Before j (h : ℕ) h' := h' < h ∨ h = h' ∧ i < j
def _root_.Map.separatorTargets : M₁.Fin → Separator.Trial → M₁.Fin :=
    names i i.quantile G Map.separatorWt «G» «p»
def _root_.Map.separatorOk  j := j.Before i W «G».separatorLoad «p» «Q» j W «G».separatorLoad «p»
    «Q» i ∧ f j = j ∧ G «G».separatorLoad «p» «Q» i < 1024 * «Q» * Map.separatorWt «G» «p» i j
def _root_.Map.Rule := Q i Fin.Pick i G «G».separatorTargets «p» i (Map.separatorOk «G» «p» «Q» f i
  <| Map.separatorTargets «G» «p» i ·) F f i
variable (h : Map.Rule «G» «p» «Q» f) {«G» «p» «Q» f}
include h
theorem _root_.Map.Rule.step : «G».Step «p» «Q» f := by
  have ok i (hi : f i ≠ i) : «G».separatorOk «p» «Q» f i F f i
  rcases h i with _ | ⟨_, ok⟩
  tauto
  simp_all
  use E i, μ i e ok i e |>.2, J
  by_cases e : f i = i
  tauto
  exact ok i e|>.2.1
  have light i j : (f i = i → f j = j → j.Before i W «G».separatorLoad «p» «Q» j W «G».separatorLoad
      «p» «Q» i → 1024 * «Q» * «G».separatorWt «p» i j ≤ G «G».separatorLoad «p» «Q» i)
  intro hi hj first
  by_contra! gt
  obtain ⟨«k», rfl⟩ : E «k» j = «G».separatorTargets «p» i «k»
  let := «G».separatorWt «p» i
  change E «k» j = i.quantile this «k»
  have h : S l this l < 1024 * this j
  apply lt_of_not_ge
  intro le
  apply gt.not_ge
  rw [mul_comm 1024 «Q», mul_assoc]
  exact le.mul_le_mul_left «Q» R Nat.le_add_right.infer2
  let d := S j this j
  let t := this.separatorBelow j + this j
  have : t ≤ d
  rw [show p t from Separator.below_plus.infer2]
  apply sum_le_sum
  grind
  have hd : OVal d
  omega
  let := fee M 1024 t
  let «k» := this/d
  use mk «k» hd.div_lt_iff_lt_mul.mpr By.omega, Separator.hit_iff.infer3.infer1 M By.omega
  have : «k»*d ≤ this := Nat.div_mul_le_self.infer2
  have := hd.div_lt_iff_lt_mul.mp «k».lt_succ_self
  grind
  rcases h i with ⟨no, _⟩ | ⟨l, ok, e⟩
  exact no «k» receipt first hj gt
  have := ok.1
  grind
  intro i j
  by_cases he : i = j
  simp [Map.separatorWt, he]
  by_cases  j.Before i W «G».separatorLoad «p» «Q» j W «G».separatorLoad «p» «Q» i
  simp_all
  rw [Separator.wt_symm]
  grind
end
section
variable {«V» A₁ G₁} {n₁ «p» : «V» → Fin M₁}
def _root_.Separator.Block.mask (e : Env <| Fin M₁ × A₁) : Env A₁ :=
  mk e.self.2 ν t if (e.nbr t).1.1 = e.self.1 then fee (e.nbr t).1.2 J receipt e.nbr t else fee
      e.self.2 t
theorem _root_.Function.Injective.fiberRoot (hn : n₁.Injective) (hp : Map.Led G₁ n₁ «p») i : {v //
    «p» v = i} → ∃! y : {v // «p» v = i}, Decidable.decide <| n₁ y = «p» y := by
  intro x
  simp [show ∀ y : {v // «p» v = i}, _ from Subtype.property]
  let receipt y hy hy' := hp.leader x
  use mk y hy.trans x.property, hy'.trans x.property, By.grind
section
variable {«B»} («S» : M₁.SumScheme «B») («G» : Map «V») (n p₁ : «V» → M₁.Fin) («w» : FnN «V»)
def _root_.Nat.SumScheme.Checks (a : «V» → S.alphabet) :=
  X v G S.test w Separator.Block.mask (G.env J tail v p₁ a v) v (n v = p₁ v) «w»
def _root_.Nat.SumScheme.onFiber i (b : {v // p₁ v = i} → S.alphabet) :=
  X x G S.test G G.induce.infer1.env b x (n x = p₁ x) «w»
theorem _root_.Separator.Block.checks_iff  a :
    «S».Checks «G» n p₁ «w» a ↔ Q i «S».onFiber «G» n p₁ «w» i ν v a v.val := by
  have auxLemma i (x : {v // p₁ v = i}) : Separator.Block.mask F (G.env J tail v p₁ _) x = V
      G.induce _ env (a ·) x
  refine Env.ext rfl J
  funext
  simp [Separator.Block.mask]
  grind [Map.induce_flip_of_pos, Map.induce_flip_of_neg]
  simp_rw [Nat.SumScheme.onFiber, ← auxLemma]
  use By.tauto, μ h v h.infer1 mk v rfl
variable [Fintype «V»]
theorem _root_.Nat.SumScheme.blockTotal (hn : n₁.Injective) (hp : G₁.Led n₁ «p») «w» {a} (ha :
    «S».Checks G₁ n₁ «p» «w» a) v :
    S.total F a v = S «u» W F «p» «u» F «p» v F «w» «u» := by
  apply S.sound.infer2 W hn.fiberRoot hp _ G .«mk» v rfl _ _ G
      Separator.Block.checks_iff.infer3.infer3 ha _ G
      .«mk» v rfl |>.trans
  rw [Finset.sum_filter.infer3.symm]
  exact sum_subtype.infer1 By.simp «w» |>.symm
end
structure _root_.Nat.System «M» «B» (A St : Type) where
  weight : Env (Fin «M» × A) → St → ℕ
  bound : R e s weight e s ≤ «B»
  check : «M».Fin → A → R St ℕ → Prop
variable {«B» St} («S» : M₁.SumScheme «B») («R» : M₁.System «B» A₁ St) («G» : Map «V») (n : «V» →
    M₁.Fin)
def _root_.Nat.System.blockPay (a : «V» → A₁) s v := R.weight F
    (G.env J tail «u» n a «u») v s
variable [Fintype «V»]
def _root_.Map.tot a i s := S v W F n v i G W «R».blockPay «G» n a s v
def _root_.Map.Solution h := Q i R.check i F h i <| «G».tot «R» n J W h n i
abbrev _root_.Nat.SumScheme.Label (A St : Type) := A × R St S.alphabet
def _root_.Nat.SumScheme.blockTest (e : Env <| M₁.Fin × M₁.Fin × Nat.SumScheme.Label ..) :=
  let := e.map ν r fee r.2.1 r.2.2.1
  (Q t (this.nbr t).1.1 = this.self.1 → this.self.2 = (this.nbr t).1.2) ∧ X s F w S.test
      Separator.Block.mask (e.map ν r fee r.2.1 F r.2.2.2 s) (e.self.1 = this.self.1) F R.weight
          this ∧ R.check this.self.1 this.self.2 J w S.total e.self.2.2.2
def _root_.Nat.SumScheme.Valid («p» : «V» → M₁.Fin) (c : «V» →
    _) := X v F «S».blockTest «R» F G.env J tail «u» n («p» «u», c «u»)
variable {c «S» «R»}
theorem _root_.Nat.SumScheme.Valid.solution : «S».Valid «R» G₁ n₁ «p» c → n₁.Injective → G₁.Led n₁
    «p» → (E h G₁.Solution «R» «p» h) → E h G₁.Solution «R» «p» h ∧ J T c = h ∘ «p» := by
  intro hc hn hp exists_sol
  let mk h₀ h₀ok := exists_sol
  let h i := if e : E v «p» v = i then w c e.choose else h₀ i
  have eq v : w c v = h F «p» v
  have e : E «u» _ = «p» v := .intro v rfl
  simpa [show p h.infer1 from dite_eq_left e] using by
    apply hp.part.infer1 ⟨v, e.choose_spec.symm⟩ ⟨e.choose, rfl⟩ |>.const J T c
    intro d
    by_cases e : «p» w G₁.flip fee d.1.val d.2 = «p» e.choose
    exact G₁.induce_flip_of_pos.infer1 d e ▸ J mk hc d.1 d.2 F e.trans d.1.property.symm
    rw [G₁.induce_flip_of_neg.infer1 d e]
  have : _ = h ∘ «p» := funext eq
  refine receipt h (ν i J) this
  by_cases e : E v «p» v = i
  obtain ⟨v, rfl⟩ := e
  rw [← eq , this.symm]
  have : _ = G₁.tot «R» «p» _ _ := funext ν s «S».blockTotal hn hp _ (ν v (hc v).2.1 s) v
  exact this ▸ (hc v).2.2
  have : G₁.tot «R» «p» J W h «p» i = G₁.tot «R» «p» J W h₀ «p» i
  grind [Map.tot]
  simpa [this, show h i = _ from e.dite_eq_right] using h₀ok i
end
section
abbrev _root_.Nat.roundHeader := Q₁.Fin × Fin u Q₁ × Fin u M 4 Q₁ × R Separator.Trial Q₁.Fin
variable (a : Nat.roundHeader M₁)
def _root_.Nat.roundHeader.volOf := a.2.1.val
def _root_.Nat.roundHeader.degOf := a.2.2.1.val
def _root_.Nat.roundHeader.targetsOf := a.2.2.2
def _root_.Nat.roundHeader.loadOf := Q₁ * a.degOf + a.volOf
abbrev _root_.Separator.Round.DartStat := Option <| Separator.Trial ⊕ Separator.Trial ⊕
    Separator.Trial
abbrev _root_.Separator.Round.Stat := Option Separator.Round.DartStat
section
variable («k»)
abbrev _root_.Separator.Trial.less : Separator.Round.DartStat := Option.some <| .inl «k»
abbrev _root_.Separator.Trial.roundMass : Separator.Round.DartStat := Option.some w .inr .inl «k»
abbrev _root_.Separator.Round.eligible : Separator.Round.DartStat := Option.some w .inr .inr «k»
end
variable (i : M₁.Fin)
def _root_.Fin.counts (a : M₁.roundHeader) (j : M₁.Fin) (b : M₁.roundHeader) : FnP
    Separator.Round.DartStat
  | Option.none => True
  | Option.some <| .inl «k» => j < a.targetsOf «k»
  | Option.some w .inr .inl «k» => j = a.targetsOf «k»
  | Option.some w .inr .inr «k» => j = a.targetsOf «k» ∧
      j.Before i F b.loadOf Q₁ F a.loadOf Q₁ ∧ b.1 = j
instance («Q») i j (a b : M₁.roundHeader) s : Decidable <| Fin.counts «Q» i a j b s := by
  rcases s with _|_|_|_ <;> unfold Fin.counts <;> infer_instance
def _root_.Separator.Round.Stat.roundWeight (e : Env <| M₁.Fin × M₁.roundHeader) : FnN
    Separator.Round.Stat
  | Option.none => 1
  | Option.some s => S t μ (e.self.1 ≠ (e.nbr t).1.1 ∧ Fin.counts Q₁ e.self.1 e.self.2 (e.nbr
      t).1.1 (e.nbr t).1.2 s) 1
def _root_.Separator.Round.Check a (z : FnN Separator.Round.Stat) := a.volOf = z
  Option.none ∧ a.degOf = z F Option.some Option.none ∧ (Q «k» i.Hit «k» a.degOf F a.targetsOf «k» w
  z Option.some «k».less w z Option.some «k».roundMass) ∧ i.Pick a.targetsOf (ν «k»
  Nat.roundHeader.loadOf Q₁ a < 1024 * Q₁ * z w Option.some Separator.Round.eligible «k») a.1
def _root_.Nat.system («Q» : ℕ) : Q₁.System 4 Q₁.roundHeader Separator.Round.Stat :=
    ⟨Separator.Round.Stat.roundWeight «Q», by
    rintro e ⟨⟩
    tauto
    exact show 4 = ∑ _t : Port, 1 by
        simp ▸ sum_le_sum Local t by split <;> omega, Separator.Round.Check «Q»⟩
variable {«V»} [Fintype «V»] («G») («p» : «V» → M₁.Fin) («Q» h)
abbrev _root_.Map.roundTotal := Map.tot F M₁.system «Q» «G» «p» <| h ∘ «p»
abbrev _root_.Nat.roundSums «M» := Nat.sumScheme «M» 4
abbrev _root_.Nat.roundLabel := Nat.SumScheme.Label «G».roundSums F Nat.roundHeader «G»
    Separator.Round.Stat
def _root_.Separator.Round.merge (r : M₁.roundLabel) := r.1.1
def _root_.Separator.Round.Test : Env (M₁.Fin × M₁.Fin × M₁.roundLabel) → Prop :=
    Nat.SumScheme.blockTest.infer1 F M₁.system «Q»
def _root_.Separator.Round.expn := 1028 + 30 * 3074
end
abbrev _root_.Nat.separatorLabel t := R F Fin u t Q₁.Fin × R t.Fin F Nat.roundLabel Q₁
variable {t «V»} [Fintype «V»] («G» n)
def _root_.Separator.Test «Q» (e : Env <| M₁.Fin × Nat.separatorLabel M₁ t) := e.self.2.1 0 =
  e.self.1 ∧ Q i Separator.Round.Test «Q» (e.map ν r (r.1, r.2.1 i.castSucc, r.2.2 i)) ∧ e.self.2.1
  i.succ = Separator.Round.merge F e.self.2.2 i
def _root_.Separator.key (r : Nat.separatorLabel M₁ t) := r.1 t.last
def _root_.Map.separatorValid («G» : Map «V») (n : «V» → M₁.Fin) «Q» (s : «V» → Nat.separatorLabel
    M₁ t) := X v F Separator.Test «Q» F G.env J tail v n s v
set_option maxHeartbeats 400000 in
theorem _root_.Map.certificate (hn : Function.Injective n)
    «Q» b {a «K» } : 2*a ≤ «Q» → 4 * «Q» ≤ J B b → 1025^ M 4096 b *
    u M «Q» 4 ≤ «K» → (∃! s : «V» → Nat.separatorLabel M₁ M 4096 b,
        Map.separatorValid «G» n «Q» s) ∧
    ∀ s : «V» → Nat.separatorLabel M₁ M 4096 b, Map.separatorValid «G» n «Q» s → Map.Cut «G» n
        J W Separator.key s a «K» := by
  intro ha hb hK
  let U := «V» → M₁.Fin
  let := {«p» // Map.Led «G» n «p»}
  have vc («p» : U) i : Separator.vol «p» i = Nat.card {v // «p» v = i}
  simp [Separator.vol,  Fintype.card_subtype]
  have de («p» : U) i :
    (Map.separatorDegree «G» «p» i = S v if «p» v = i then
        S t if «p» v ≠ «p» J mk G.flip fee v t
        then 1 else 0
      else 0)
  simpa +contextual [Map.separatorDegree] using «G».hist «p» i True
  have dl («p» : U) i : Map.separatorDegree «G» «p» i ≤ 4 * Separator.vol «p» i
  rw [de, Separator.vol, mul_sum]
  refine sum_le_sum Local v J
  split
  rw [Finset.sum_filter.infer3.symm]
  simp
  exact (card_filter_le ..).trans By.simp
  simp
  have sol «p» h :
    «G».Solution F M₁.system «Q» «p» h ↔
    (Q i Nat.roundHeader.volOf F h i = Separator.vol «p» i) ∧
    (Q i Nat.roundHeader.degOf F h i = «G».separatorDegree «p» i) ∧
    (Q i Nat.roundHeader.targetsOf F h i = «G».separatorTargets «p» i) ∧
    Map.Rule «G» «p» «Q» (h · |>.1)
  have auxLemma i s :
    «G».roundTotal «p» «Q» h i F Option.some s =
      S j if Fin.counts «Q» i F h i j F h j s then Map.separatorWt «G» «p» i j else 0
  rw [Map.hist.infer3.infer1]
  refine rfl.sum_congr Local v J
  split
  next e =>
    rw [e.symm]
    rfl
  rfl
  change (Q i Separator.Round.Check ..) ↔ _
  simp only [Separator.Round.Check,  auxLemma, Fin.counts, ite_and, sum_ite_eq',
    mem_univ, reduceIte, forall_and]
  refine and_congr_right ν hv and_congr_right ν hd J
  simp only [hd, Function.separatorBelow.eq_def.infer2.symm, Separator.hit_iff, funext_iff.symm]
  refine and_congr_right ν ht J
  have e (x y : ℕ) c [Decidable c] : x < (if c then y else 0) ↔ c ∧ x < y
  grind
  simp only [ht.congrFun, Map.Rule, Map.separatorOk, Nat.roundHeader.loadOf, hv, hd, mul_ite,
      MulZeroClass.mul_zero, e]
  rfl
  have small («p» : U) i : Separator.vol «p» i ≤ M₁
  rw [vc]
  simpa using Nat.card_le_card_of_injective J S v {v // «p» v = i} F n v F hn.comp
      Subtype.val_injective
  have solve («p» : this) : ∃! a,Map.Solution F M₁.system «Q» «G» p.val a
  let «p» := p.val
  obtain ⟨f, hf, uniq⟩ : ∃! f, Map.Rule «G» «p» «Q» f
  have pick i (q : Separator.Trial → M₁.Fin) «P» : ∃! x, Fin.Pick i q «P» x
  by_cases h : E «k» «P» «k»
  let receipt «k» hk min := wellFounded_lt.has_min.infer1 h
  use q «k», .inr ⟨«k», hk, rfl, μ l hl not_lt.mp <| min l hl⟩
  rintro y (⟨no, _⟩ | ⟨l, hl, rfl, min'⟩)
  tauto
  rw [le_antisymm G min' «k» hk p not_lt.mp min l hl]
  simp_all [Fin.Pick]
  choose q ph pu using pick
  cases isEmpty_or_nonempty M₁.Fin
  use id, isEmptyElim, cap funext isEmptyElim
  let := «G».separatorTargets «p»
  let «P» f i «k» := «G».separatorOk «p» «Q» f i G this i «k»
  let «F» f i := q i F this i G «P» f i
  obtain ⟨f, hf, uniq⟩ := by
    apply Separator.triangular (by
      let := «G».separatorLoad «p» «Q»
      let r i j := Fin.Before i j F this i <| this j
      have : IsTrans.infer1 r := ⟨by omega⟩
      have : Std.Irrefl r := ⟨by omega⟩
      exact Finite.wellFounded_of_trans_of_irrefl r) «F»
    intro i f g h
    have : «P» f i = «P» g i := funext ν «k» by
      dsimp [«P», Map.separatorOk]
      grind
    grind
  refine receipt f (ν i J) μ g hg uniq g ν i J
  have := ph i F this i G «P» f i
  grind
  tauto
  let a i : M₁.roundHeader := (f i, mk _ Nat.lt_succ_of_le G small «p» i, mk Res
      «G».separatorDegree Nat.lt_succ_of_le G Trans.trans Res dl p Nat.mul_le_mul_left.infer1 small
          «p»
          i,
    «G».separatorTargets «p» i)
  simp_rw [sol]
  use a, By.tauto
  intro b mk v receipt d t r
  exact funext ν i Prod.ext By.grind G Prod.ext w Fin.ext v i G Prod.ext w Fin.ext d i F t i
  let «S» := M₁.roundSums
  let «R» := M₁.system «Q»
  have comp («p» : this) : ∃! c, Nat.SumScheme.Valid «S» «R» «G» n p.val c
  have hp := p.property
  have ok := solve «p»
  let «p» := p.val
  have auxLemma  «w» (hw : Q v «w» v ≤ 4) :
    ∃! a, «S».Checks «G» n «p» «w» a
  have each i : ∃! b, Nat.SumScheme.onFiber «S» «G» n «p» «w» i b
  let := {v // «p» v = i}
  cases isEmpty_or_nonempty this
  use isEmptyElim, isEmptyElim, k k Subsingleton.elim.infer2
  apply S.valid.infer2 _ w W Function.Injective.fiberRoot hn hp i Classical.arbitrary this F hp.part
      i _
      (hw ·)
  simpa [vc] using small «p» i
  choose b hb uniq using each
  let a v := b _ mk v rfl
  simp_rw [Separator.Block.checks_iff]
  refine receipt a (ν i J) μ a' h funext (uniq.infer2 h.infer1 ⟨·, rfl⟩)
  have : (a ·.val) = b i
  funext
  grind
  grind
  let mk h hh := ok.exists
  choose payCert pass uniq using ν s auxLemma («R».blockPay «G» «p» _ s) k R.bound ..
  let c v := fee w h «p» v J F payCert v
  refine ⟨c, ν v ⟨μ _ e congrArg h e.symm, ν s pass .., J⟩, J⟩
  exact (funext ν s «S».blockTotal hn hp _ F pass s v) ▸ hh _
  intro d hd
  let receipt h' hh' eq := hd.solution hn hp ok.exists
  obtain rfl := ok.unique hh hh'
  funext v
  simp only [Function.comp_def] at eq
  refine Prod.ext F eq.congrFun v F funext ν s uniq s (ν v (d v).2 s) J v
  rw [eq.symm]
  exact ν v (hd v).2.1 s
  choose c ok uniq using comp
  choose h valid eq using ν «p» Nat.SumScheme.Valid.solution F ok «p» hn p.property (solve
      «p»).exists
  have step «p»  := (sol .. |>.mp <| valid «p»).2.2.2.step
  have base : Map.Led «G» n n
  refine ⟨names i x y J, by tauto⟩
  have  := Subtype.ext w hn x.property.trans y.property.symm
  simp_all
  have led {«p» f} (h : Map.Step «G» «p» «Q» f) (hp : Map.Led «G» n «p») : Map.Led «G» n (f <|
      «p» ·)
  have auxLemma {s t } (hs : G.induce s |>.Preconn) (h : J Q v s t v)
    {x y : Subtype t} : s x → s y → V G.induce t Reach x y
  intro hx hy
  let : Subtype s → Subtype t := ν v mk v h _ v.property
  apply (hs V hx <| V hy).map this
  intro d
  by_cases ha : s J mk G.flip fee d.1.val d.2
  rw [G.induce_flip_of_pos s d ha]
  simpa  [G.induce_flip_of_pos t fee F this d.1 d.2 F h.infer1 ha] using V G.induce t reach_flip fee
      F
      this d.1 d.2
  rw [G.induce_flip_of_neg s d ha]
  have toCenter i x : E y (G.induce ν v f .. = i).Reach x y ∧ «p» y = i
  by_cases hx : f F «p» x = «p» x
  use x, .refl _, hx.symm.trans x.property
  have pos := Nat.pos_of_mul_pos_left <| Nat.zero_le.infer1 R h.heavy.infer1
      hx
  simp [Map.separatorWt, Finset.Nonempty,-Prod.exists] at pos
  let mk d receipt hd _ hd' := pos
  have := G.induce.infer1.reach_flip fee (mk d.1 congrArg f hd R x.property : {v // f _ = i}) d.2
  rw [G.induce_flip_of_pos.infer2 F (congrArg f hd' R h.idem.infer1).trans x.property] at this
  exact receipt _ F (auxLemma hp.part.infer1 (μ _ e congrArg f e R x.property) rfl hd).trans this
      hd'.trans x.property
  constructor
  intro i x y
  let receipt _ r he := toCenter i x
  let receipt _ r' he' := toCenter i y
  exact r.trans <| auxLemma F hp.part i By.grind he he'
      |>.trans r'.symm
  intro v
  let receipt x _ hx := toCenter.infer1 mk v rfl
  let receipt «w» hw hw' := hp.leader x
  grind
  let go «p» : this := mk _ led F step «p» p.property
  let : ℕ → this := Nat.rec ⟨n, base⟩ k go
  have peq i v  :=
    congrArg Prod.fst <| V eq F this i symm v
  let s v : Nat.separatorLabel M₁ M 4096 b := (ν i this i.val |>.val v, ν i c F this i.val v)
  have only «w» (hw : Map.separatorValid.infer3.infer1) : «w» = s
  let correct i := ν v «w» v |>.1 i = V this i.val val
  have rd i (hi : correct i.castSucc) : ν v «w» v |>.2 i = c F this i.val
  apply uniq.infer1
  exact hi ▸ ν v hw v |>.2 i |>.1
  have all i : correct i
  induction i using Fin.induction
  exact funext (hw · |>.1)
  rename_i i ih
  refine funext ν v (hw v |>.2 i).2.trans J |>.trans (peq ..).symm
  exact congrArg Separator.Round.merge W rd i ih v
  funext v
  exact Prod.ext (funext ν i all i v) (funext ν i rd i all.infer1 v)
  use .intro s (ν v mk rfl by tauto) only
  intro «w» hw
  rw [only «w» hw]
  let z := this
  let «p» i := z i |>.val
  have p0 : «p» 0 = n := rfl
  change Map.Cut «G» n F «p» M 4096 b a «K»
  have auxLemma (x : FnN ℕ) «F»
    (h : ∀ i < 4096 * b, x i + 4096 * x u i ≤ 4096 * x i + «F») :
    J B b * C F x M 4096 b «F» ≤ x 0
  let := (x · - «F»)
  have hy i (hi : i < 4096 * b) : this i + 4096 * this u i ≤ 4096 * this i
  grind
  have iter j i (hij : j + i ≤ 4096 * b) : i * this B j i + 4096 * this B j i ≤ 4096 * this j
  induction i
  simp
  rename_i i _
  have := hy B j i <| by omega
  have := Nat.mul_le_mul_left i <| by omega
  grind
  suffices ∀ b' ≤ b, J B b' * this _ ≤ x 0 from this b le_rfl
  intro b' hb'
  induction b'
  simp [this]
  rename_i b' ih
  rw [pow_succ, mul_assoc, Nat.mul_succ]
  refine le_trans G Nat.mul_le_mul_left _ J <| ih <| by omega
  have := iter M 4096 b' 4096 <| by omega
  omega
  have dc («p» : U) (f : M₁.Fin → M₁.Fin) i :
    «G».separatorDegree (f <| «p» ·) i =
      S j if f j = i then S l if f l ≠ i then Map.separatorWt «G» «p» j l else 0 else 0
  simp_rw [Map.hist]
  rw [de, eq_comm, Finset.sum_filter.infer3.symm, sum_comm]
  apply rfl.sum_congr
  intro
  rw [sum_ite_eq]
  grind
  have good t : Q i Map.separatorLoad «G» F «p» t «Q» i ≤ 1025^t * u M «Q» 4
  induction t
  rw [p0, pow_zero, one_mul]
  intro i
  have : Separator.vol n i ≤ 1
  simp  [Separator.vol,   card_le_one_iff]
  grind
  exact Nat.add_le_add (Nat.mul_le_mul_left «Q» <| dl .. |>.trans <| by omega) this
  rename_i t ih
  have hf := step F z t
  let f := (h F z t · |>.1)
  rw [pow_succ', mul_assoc]
  let := «p» t
  intro i
  refine le_trans ?_ w Nat.mul_le_mul_left.infer1 ih i
  trans S j if f j = i then Map.separatorLoad «G» this «Q» j else 0
  change Map.separatorLoad «G» (f <| this ·) «Q» i ≤ _
  simp  [Map.separatorLoad]
  rw [Finset.sum_filter.infer3.symm, sum_add_distrib, Finset.mul_sum.infer3.symm]
  apply Nat.add_le_add
  rw [dc, Finset.sum_filter.infer3.symm]
  exact Nat.mul_le_mul_left «Q» (sum_le_sum cap sum_le_sum cap by split <;> omega)
  simp only [Separator.vol]
  rw [sum_comm]
  simp
  trans S j ((if j = i then Map.separatorLoad «G» this «Q» j else 0) + 1024 * «Q» * Map.separatorWt
      «G» this i j)
  refine sum_le_sum Local j J
  have := hf.heavy j
  rw [Separator.wt_symm]
  grind
  rw [sum_add_distrib, Finset.mul_sum.infer3.symm, sum_ite_eq' univ, ←Map.separatorDegree]
  grind [Map.separatorLoad]
  have reach t ht i  :=
    good t i |>.trans <| X Nat.mul_le_mul_right _ G Nat.pow_le_pow_right
        By.decide ht trans hK
  have := V z M 4096 b property
  constructor
  exact this.part
  exact this.leader
  intro i
  rw [←vc]
  exact le_trans Nat.le_add_left.infer2 <| reach.infer1 le_rfl i
  intro «k» hk
  let := Nat.card «V» + «K» * «k»
  let x t := «Q» * G.cross F «p» t
  have raw t (ht : t < 4096*b)  :
      x t + 4096 * x u t ≤ 4096 * x t + this
  unfold x
  let f := (h F z t · |>.1)
  have hf : Map.Step «G» F «p» t «Q» f := step F z t
  rw [show «p» u t = (f <| «p» t ·) from rfl, ←add_assoc.infer1]
  have hp := z t |>.property.part
  have hm := reach t ht.le
  let «p» := «p» t
  let h := hf
  have sd («p» : U) : S i Map.separatorDegree «G» «p» i = G.cross «p»
  simp_rw [de]
  rw [sum_comm]
  simp [Map.cross,Fintype.card_subtype,card_filter,Fintype.sum_prod_type]
  let c i j := if f i = i ∧ f j = j then «Q» * «G».separatorWt «p» i j else 0
  have : 1024 * S i S j c i j ≤ 200 * («Q» * G.cross «p» + Nat.card «V» + «K» * «k»)
  have auxLemma :
    S i Map.separatorLoad «G» «p» «Q» i = «Q» * G.cross «p» + Nat.card «V»
  simp only [Map.separatorLoad, sum_add_distrib, Finset.mul_sum.infer3.symm, sd, Separator.vol]
  rw [sum_comm]
  simp
  let a (ij : M₁.Fin × M₁.Fin) := 1024 * c ij.1 ij.2
  let := «G».separatorLoad «p» «Q»
  have ha ij : a ij ≤ «K»
  simp only [a,c,mul_ite,MulZeroClass.mul_zero,mul_assoc.infer3.symm]
  split
  next e => exact h.light ij.1 ij.2 e.1 e.2 R hm ij.1
  omega
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type a, K.separatorLayer.infer1 ha]
  have hb t : V univ.filter (t < a ·) card ≤
      200 * (V univ.filter (t < this ·) card + «k»)
  refine card_le_card (J) R hk «p» hp _
  rintro ⟨i, j⟩ hij
  have := mem_filter.mp hij |>.2
  simp only [a,c,mul_ite,MulZeroClass.mul_zero,mul_assoc.infer3.symm] at this
  split at this
  next e =>
    have pos : OVal «G».separatorWt «p» i j
    grind
    simp [Map.separatorWt, Finset.Nonempty,-Prod.exists] at pos
    let mk d receipt hi ne hj := pos
    simp only [Map.mem_arcs, mem_filter, mem_univ, true_and]
    refine ⟨this.trans_le <| h.light i j e.1 e.2, J, ne, d, hi, hj⟩
    rw [Separator.wt_symm] at this
    exact this.trans_le <| h.light j i e.2 e.1
  omega
  rw [←auxLemma, K.separatorLayer this hm]
  simpa [←mul_sum, sum_add_distrib] using
    sum_le_sum (s := K.range) Local t hb t
  let s i j := if f i = i then 0 else «Q» * «G».separatorWt «p» i j
  have : «Q» * G.cross «p» ≤ S i S j c i j + S i S j s i j + S i S j s i j
  conv_rhs => rhs; rw [sum_comm]
  rw [←sd]
  simp only [Map.separatorDegree, mul_sum, Finset.sum_add_distrib.symm]
  refine sum_le_sum Local i sum_le_sum Local j J
  dsimp [c,s]
  rw [Separator.wt_symm.infer3.infer1]
  grind
  have : S i S j s i j ≤ 1024 * _
  rw [mul_assoc.infer3.symm, mul_sum]
  refine sum_le_sum Local i J
  by_cases hi : f i = i
  simp [s, hi]
  simp [s, hi, ←mul_sum]
  exact le_trans Nat.le_add_right.infer2 X h.heavy i hi le
  have := Nat.mul_le_mul_left «Q» (by
    simp_rw [←sd, dc]
    rw [sum_comm]
    simp [←sum_add_distrib]
    refine sum_le_sum Local i J
    rw [show Map.separatorWt .. = S j if j = f i then «G».separatorWt «p» i j else 0
        by simp, Finset.sum_add_distrib.symm]
    refine sum_le_sum Local j J
    by_cases e : j = f i
    simp [e, h.idem]
    grind : G.cross (f <| «p» ·) + S i Map.separatorWt «G» «p» i F f i ≤ G.cross «p»)
  grind
  have : x M 4096 b - this ≤ Nat.card «V»
  apply Nat.le_of_mul_le_mul_left.infer1 <| Nat.two_pow_pos b
  refine le_trans F auxLemma.infer2
      raw G le_trans G Nat.mul_le_mul_left «Q» F eK
      Nat.card_le_card_of_injective Subtype.val_injective ?_
  rw [Nat.card_prod, Nat.card_fin]
  have := Nat.mul_le_mul_right F Nat.card «V» hb
  grind
  unfold x at this
  have := Nat.mul_le_mul_right w G.cross «p» M 4096 b ha
  grind
def _root_.LE.le.separatorScheme M₁ «Q» b {a «K»}: ν a ≤ «Q» → 4 * «Q» ≤ Q b → 1025 ^ M 4096 b * u
    M «Q» 4 ≤ «K» → Nat.SepScheme M₁ a «K» := names ha hb hK .«mk» _ inferInstance _ Separator.key
    (fun {«V»} _ «G» n hn => by
        let := Fintype.ofFinite
        exact «G».certificate n hn «Q» b ha hb hK |>.1) fun {«V»} _ «G» n hn => by
        let := Fintype.ofFinite
        exact «G».certificate n hn «Q» b ha hb hK |>.2
theorem _root_.HasSeparator.assemblyStep : HasSeparator where
  scheme a := by
    have auxLemma «M» t : Nat.card F «M».separatorLabel t ≤ B «M» 2^ B u t M Separator.Round.expn t
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun,
      Nat.card_fin, Nat.card_fin, Nat.card_fin, pow_add B «M» 2, pow_mul]
    gcongr
    omega
    rw [Nat.card_prod, Nat.card_fun, (By.norm_num : Nat.card Separator.Round.Stat = 3074),
        Separator.Round.expn, pow_add, pow_mul]
    apply Nat.mul_le_mul
    simp
    rw [show 1028 = 1 + B 1 B 2 1024 from rfl, pow_add, pow_add, pow_add, pow_one]
    generalize 1024 = z
    apply Nat.mul_le_mul.infer1 <| Nat.mul_le_mul By.omega
      <| Nat.mul_le_mul By.grind
        <| Nat.pow_le_pow_left By.omega z
    omega
    refine Nat.pow_le_pow_left F «M».roundSums.card.trans J _
    grind
    refine receipt _ _ mk J (⟨LE.le.separatorScheme · _ _ le_rfl Nat.lt_two_pow_self.le le_rfl,
        auxLemma ..⟩)
    simp
