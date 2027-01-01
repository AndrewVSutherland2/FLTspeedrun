-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
open Finset
variable {M₁} (Q₁ : ℕ)
section
abbrev _root_.Separator.Trial :=
  Fin 1024
variable (w : Fin M₁ → ℕ) {V} [Fintype V] (G) (p : V → M₁.Fin) (Q)
  (f : M₁.Fin → M₁.Fin) (i : Fin M₁)
def _root_.Fin.Hit (k : Separator.Trial) d x below mass :=
  (d = 0 → x = i) ∧ (d ≠ 0 → 1024 * below ≤ k.val * d ∧ k.val * d < 1024 * (below + mass))
def _root_.Function.separatorBelow x :=
  ∑ j, if j < x then w j else 0
theorem _root_.Separator.below_plus x :
    w.separatorBelow x + w x = ∑ j, if j ≤ x then w j else 0 := by
  rw [Function.separatorBelow, show w x = ∑ j, if j
      = x then w j else 0 by simp, sum_add_distrib.symm]
  grind
theorem _root_.Function.separatorHit i k :
    ∃! x, Fin.Hit i k (∑ j, w j) x (w.separatorBelow x) (w x) := by
  have {x y} (h : x < y) : _ + w x ≤ w.separatorBelow y
  rw [Separator.below_plus]
  apply sum_le_sum
  grind
  by_cases hd : ∑ j, w j = 0
  simp [Fin.Hit, hd]
  obtain ⟨x, hx, hx'⟩ :=
    Separator.Parent.window.infer2 <| by
      rw [← mul_sum]
      exact Nat.mul_lt_mul_of_pos_right k.isLt hd.pos_of_ne_zero
  simp only [← mul_ite_zero, ← mul_sum, mul_add.infer3.symm,
    Function.separatorBelow.eq_def.infer2.symm] at hx hx'
  refine ⟨x, ⟨fun e => (hd e).elim, fun _ => .intro hx hx'⟩, fun y hy => ?_⟩
  obtain := hy.2
  rcases lt_trichotomy y x with lt | eq | gt
  grind
  assumption
  grind
def _root_.Fin.quantile k :=
  w.separatorHit i k |>.exists.choose
theorem _root_.Separator.hit_iff k x :
    i.Hit k (∑ j, w j) x (w.separatorBelow x) (w x) ↔ x = Fin.quantile w i k := by
  have := w.separatorHit i k
  exact
    ⟨fun h => this.unique h this.exists.choose_spec, fun e => e.symm ▸ this.exists.choose_spec⟩
def _root_.Fin.Pick (q : Separator.Trial → M₁.Fin) (P : FnP Separator.Trial) x :=
  (∀ k, ¬P k) ∧ x = i ∨ ∃ k, P k ∧ x = q k ∧ ∀ l, P l → k ≤ l
abbrev _root_.Fin.Before j (h : ℕ) h' :=
  h' < h ∨ h = h' ∧ i < j
def _root_.Map.separatorTargets (i : M₁.Fin) := i.quantile <| Map.separatorWt G p i
def _root_.Map.separatorOk j :=
  j.Before i (G.separatorLoad p Q j) (G.separatorLoad p Q i) ∧
    f j = j ∧ G.separatorLoad p Q i < 1024 * Q * Map.separatorWt G p i j
def _root_.Map.Rule :=
  ∀ i,
    Fin.Pick i (G.separatorTargets p i)
      (Map.separatorOk G p Q f i <| Map.separatorTargets G p i ·) (f i)
variable (h : Map.Rule G p Q f) {G p Q f}
include h
theorem _root_.Map.Rule.step : G.Step p Q f := by
  have ok i (hi : f i ≠ i) : G.separatorOk p Q f i (f i)
  rcases h i with _ | ⟨_, ok⟩
  tauto
  simp_all
  use fun i => ?_, fun i e => ok i e |>.2, ?_
  by_cases e : f i = i
  tauto
  exact ok i e |>.2.1
  have light i j :
    f i = i →
      f j = j →
        j.Before i (G.separatorLoad p Q j) (G.separatorLoad p Q i) →
          1024 * Q * G.separatorWt p i j ≤ (G.separatorLoad p Q) i
  intro hi hj first
  by_contra! gt
  obtain ⟨k, rfl⟩ : ∃ k, j = G.separatorTargets p i k
  let := G.separatorWt p i
  change ∃ k, j = i.quantile this k
  have h : ∑ l, this l < 1024 * this j
  refine lt_of_not_ge fun le => gt.not_ge ?_
  rw [mul_comm 1024 Q, mul_assoc]
  exact Trans.trans (le.mul_le_mul_left Q) Nat.le_add_right.infer2
  let d := ∑ j, this j
  let t := this.separatorBelow j + this j
  have : t ≤ d := (show t = _ from Separator.below_plus.infer2) ▸ sum_le_sum (by grind)
  have hd : 0 < d := by omega
  let := 1024 * t - 1
  let k := this / d
  use ⟨k, hd.div_lt_iff_lt_mul.mpr (by omega)⟩, (Separator.hit_iff ..) ⟨by omega, ?_⟩
  have : k * d ≤ this := Nat.div_mul_le_self.infer2
  grind [hd.div_lt_iff_lt_mul.mp k.lt_succ_self]
  rcases h i with ⟨no, _⟩ | ⟨l, ok, e⟩
  exact no k ⟨first, hj, gt⟩
  have := ok.1
  grind
  intro i j
  by_cases he : i = j
  simp [Map.separatorWt, he]
  by_cases j.Before i (G.separatorLoad p Q j) (G.separatorLoad p Q i)
  simp_all
  rw [Separator.wt_symm]
  grind
end
section
variable {V A₁ G₁} {n₁ p : V → Fin M₁}
def _root_.Separator.Block.mask (e : Env <| Fin M₁ × A₁) : Env A₁ :=
  .mk e.self.2 fun t =>
    if (e.nbr t).1.1 = e.self.1 then ((e.nbr t).1.2, (e.nbr t).2) else (e.self.2, t)
theorem _root_.Function.Injective.fiberRoot (hn : n₁.Injective) (hp : Map.Led G₁ n₁ p) i (x :
    { v // p v = i }) : ∃! y : { v // p v = i }, Decidable.decide <| n₁ y = p y := by
  simp [show ∀ y : { v // p v = i }, _ from Subtype.property]
  let ⟨y, hy, hy'⟩ := hp.leader x
  use ⟨y, hy.trans x.property⟩, hy'.trans x.property, by grind
section
variable {B} (S : M₁.SumScheme B) (G : Map V) (n p₁ : V → M₁.Fin) (w : FnN V)
def _root_.Nat.SumScheme.Checks (a : V → S.alphabet) :=
  ∀ v, S.test (Separator.Block.mask ((G.env fun v => (p₁ v, a v)) v)) (n v = p₁ v) <| w v
def _root_.Nat.SumScheme.onFiber i (b : { v // p₁ v = i } → S.alphabet) :=
  ∀ x, S.test ((G.induce _).env b x) (n x = p₁ x) <| w x
theorem _root_.Separator.Block.checks_iff a :
    S.Checks G n p₁ w a ↔ ∀ i, S.onFiber G n p₁ w i fun v => a v.val := by
  have auxLemma i (x : { v // p₁ v = i }) :
    Separator.Block.mask ((G.env fun v => (p₁ v, _)) x) = (G.induce _).env (a ·) x
  refine Env.ext rfl ?_
  funext
  simp [Separator.Block.mask]
  grind [Map.induce_flip_of_pos, Map.induce_flip_of_neg]
  simp_rw [Nat.SumScheme.onFiber, auxLemma.infer2.symm]
  use by solve_by_elim, fun h v => h.infer1 <| .mk v rfl
variable [Fintype V]
theorem _root_.Nat.SumScheme.blockTotal (hn : n₁.Injective) (hp : G₁.Led n₁ p) w {a}
    (ha : S.Checks G₁ n₁ p w a) v :
    S.total (a v) = ∑ u, if p u = p v then w u else 0 := by
  apply
    S.sound _ _ (hn.fiberRoot hp _ (.mk v rfl)) _ _ ((Separator.Block.checks_iff ..) ha _)
        (.mk v rfl) |>.trans
  simpa [sum_filter.infer3.symm] using sum_subtype.infer1 (by simp) w |>.symm
end
structure _root_.Nat.System M B (A St : Type) where
  weight : Env (Fin M × A) → St → ℕ
  bound : ∀ e s, weight e s ≤ B
  check : M.Fin → A → (St → ℕ) → Prop
variable {B St} (S : M₁.SumScheme B) (R : M₁.System B A₁ St) (G : Map V)
  (n : V → M₁.Fin)
def _root_.Nat.System.blockPay (a : V → A₁) s v :=
  R.weight ((G.env fun u => (n u, a u)) v) s
variable [Fintype V]
def _root_.Map.tot a i s :=
  ∑ v, if n v = i then R.blockPay G n a s v else 0
def _root_.Map.Solution h :=
  ∀ i, R.check i (h i) <| G.tot R n (h ∘ n) i
abbrev _root_.Nat.SumScheme.Label (A St : Type) :=
  A × (St → S.alphabet)
def _root_.Nat.SumScheme.blockTest (e : Env <| M₁.Fin × M₁.Fin × Nat.SumScheme.Label ..) :=
  let := e.map fun r => (r.2.1, r.2.2.1)
  (∀ t, (this.nbr t).1.1 = this.self.1 → this.self.2 = (this.nbr t).1.2) ∧
    (∀ s,
        (S.test (Separator.Block.mask (e.map fun r => (r.2.1, r.2.2.2 s))))
            (e.self.1 = this.self.1) <|
          (R.weight this) s) ∧
      R.check this.self.1 this.self.2 fun xc => S.total (e.self.2.2.2 xc)
def _root_.Nat.SumScheme.Valid (p : V → M₁.Fin) (c : V → _) :=
  ∀ v, S.blockTest R <| (G.env fun u => (n u, (p u, c u))) v
variable {c S R}
theorem _root_.Nat.SumScheme.Valid.solution :
    S.Valid R G₁ n₁ p c →
      n₁.Injective →
        G₁.Led n₁ p →
          (∃ h, G₁.Solution R p h) → ∃ h, G₁.Solution R p h ∧ (c · |>.1) = h ∘ p :=
              fun hc hn hp ⟨h₀, h₀ok⟩ => by
            let h i := if e : ∃ v, p v = i then c e.choose |>.1 else h₀ i
            have eq v : (c v |>.1) = h (p v)
            have e : ∃ u, _ = p v := .intro v rfl
            simpa [show h.infer1 = _ from dite_eq_left e] using
              (hp.part.infer1 ⟨v, e.choose_spec.symm⟩ ⟨e.choose, rfl⟩ |>.const
                  (c · |>.1)) fun d => by
                by_cases e : p (G₁.flip (d.1.val, d.2) |>.1) = p e.choose
                exact G₁.induce_flip_of_pos.infer1 d e ▸ (hc d.1).1 d.2 (e.trans d.1.property.symm)
                rw [G₁.induce_flip_of_neg.infer1 d e]
            have : _ = h ∘ p := funext eq
            refine ⟨h, fun i => ?_, this⟩
            by_cases e : ∃ v, p v = i
            obtain ⟨v, rfl⟩ := e
            rw [eq.infer1.symm, this.symm]
            have : _ = G₁.tot R p _ _ :=
              funext fun s => S.blockTotal hn hp _ (fun v => (hc v).2.1 s) v
            exact this ▸ (hc v).2.2
            have : G₁.tot R p (h ∘ p) i = G₁.tot R p (h₀ ∘ p) i := by grind [Map.tot]
            simpa [this, show h i = _ from e.dite_eq_right] using h₀ok i
end
section
abbrev _root_.Nat.roundHeader :=
  Q₁.Fin × Fin (Q₁ + 1) × Fin (4 * Q₁ + 1) × (Separator.Trial → Q₁.Fin)
variable (a : Nat.roundHeader M₁) (i : M₁.Fin)
def _root_.Nat.roundHeader.volOf :=
  a.2.1.val
def _root_.Nat.roundHeader.degOf :=
  a.2.2.1.val
def _root_.Nat.roundHeader.targetsOf :=
  a.2.2.2
def _root_.Nat.roundHeader.loadOf :=
  Q₁ * a.degOf + a.volOf
abbrev _root_.Separator.Round.DartStat :=
  Option <| Separator.Trial ⊕ Separator.Trial ⊕ Separator.Trial
abbrev _root_.Separator.Round.Stat :=
  Option Separator.Round.DartStat
section
variable (k)
abbrev _root_.Separator.Trial.less : Separator.Round.DartStat :=
  Option.some <| .inl k
abbrev _root_.Separator.Trial.roundMass : Separator.Round.DartStat :=
  Option.some (.inr (.inl k))
abbrev _root_.Separator.Round.eligible : Separator.Round.DartStat :=
  Option.some (.inr (.inr k))
end
def _root_.Fin.counts (a : M₁.roundHeader) (j : M₁.Fin) (b : M₁.roundHeader) :
    FnP Separator.Round.DartStat
  | Option.none => True
  | Option.some <| .inl k => j < a.targetsOf k
  | Option.some (.inr (.inl k)) => j = a.targetsOf k
  | Option.some (.inr (.inr k)) =>
    j = a.targetsOf k ∧ j.Before i (b.loadOf Q₁) (a.loadOf Q₁) ∧ b.1 = j
instance (Q) i j (a b : M₁.roundHeader) s : Decidable <| Fin.counts Q i a j b s := by
  rcases s with _ | _ | _ | _ <;> unfold Fin.counts <;> infer_instance
def _root_.Separator.Round.Stat.roundWeight (e : Env <| M₁.Fin × M₁.roundHeader) :
    FnN Separator.Round.Stat
  | Option.none => 1
  | Option.some s =>
    ∑ t,
      if
          e.self.1 ≠ (e.nbr t).1.1 ∧
            Fin.counts Q₁ e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then
        1
      else 0
def _root_.Separator.Round.Check a (z : FnN Separator.Round.Stat) :=
  a.volOf = z Option.none ∧
    a.degOf = z (Option.some Option.none) ∧
      (∀ k,
          i.Hit k a.degOf (a.targetsOf k) (z (Option.some k.less))
            (z (Option.some k.roundMass))) ∧
        i.Pick a.targetsOf
          (fun k =>
            Nat.roundHeader.loadOf Q₁ a <
              1024 * Q₁ * z (Option.some (Separator.Round.eligible k)))
          a.1
def _root_.Nat.system (Q : ℕ) : Q₁.System 4 Q₁.roundHeader Separator.Round.Stat :=
  .mk (Separator.Round.Stat.roundWeight Q) (by
    rintro e ⟨⟩
    tauto
    exact show 4 = ∑ _t : Port, 1 by simp ▸ sum_le_sum fun t _ => by split <;> omega)
    <| Separator.Round.Check Q
variable {V} [Fintype V] (G) (p : V → M₁.Fin) (Q h)
abbrev _root_.Map.roundTotal :=
  Map.tot (M₁.system Q) G p <| h ∘ p
abbrev _root_.Nat.roundSums M :=
  Nat.sumScheme M 4
abbrev _root_.Nat.roundLabel :=
  Nat.SumScheme.Label G.roundSums (Nat.roundHeader G) Separator.Round.Stat
def _root_.Separator.Round.merge (r : M₁.roundLabel) :=
  r.1.1
def _root_.Separator.Round.Test : Env (M₁.Fin × M₁.Fin × M₁.roundLabel) → Prop :=
  Nat.SumScheme.blockTest.infer1 (M₁.system Q)
def _root_.Separator.Round.expn :=
  1028 + 30 * 3074
end
abbrev _root_.Nat.separatorLabel t :=
  (Fin (t + 1) → Q₁.Fin) × (t.Fin → Nat.roundLabel Q₁)
variable {t V} [Fintype V] (G n)
def _root_.Separator.Test Q (e : Env <| M₁.Fin × Nat.separatorLabel M₁ t) :=
  e.self.2.1 0 = e.self.1 ∧
    ∀ i,
      Separator.Round.Test Q (e.map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) ∧
        e.self.2.1 i.succ = Separator.Round.merge (e.self.2.2 i)
def _root_.Separator.key (r : Nat.separatorLabel M₁ t) :=
  r.1 t.last
def _root_.Map.separatorValid (G : Map V) (n : V → M₁.Fin) Q
    (s : V → Nat.separatorLabel M₁ t) :=
  ∀ v, Separator.Test Q <| (G.env fun v => (n v, s v)) v
theorem _root_.Map.certificate (hn : Function.Injective n) Q b {a K} :
    2 * a ≤ Q →
      4 * Q ≤ 2 ^ b →
        1025 ^ (4096 * b) * (Q * 4 + 1) ≤ K →
          (∃! s : V → Nat.separatorLabel M₁ (4096 * b), Map.separatorValid G n Q s) ∧
            ∀ s : V → Nat.separatorLabel M₁ (4096 * b),
              Map.separatorValid G n Q s → Map.Cut G n (Separator.key ∘ s) a K := by
  intro ha hb hK
  let U := V → M₁.Fin
  let := { p // Map.Led G n p }
  have vc (p : U) i : Separator.vol p i = Nat.card { v // p v = i }
  simp [Separator.vol, Fintype.card_subtype]
  have de (p : U) i :
    Map.separatorDegree G p i =
      ∑ v, if p v = i then ∑ t, if p v ≠ p (G.flip (v, t)).1 then 1 else 0 else 0
  simpa +contextual [Map.separatorDegree] using G.hist p i True
  have dl (p : U) i : Map.separatorDegree G p i ≤ 4 * Separator.vol p i
  rw [de, Separator.vol, mul_sum]
  refine sum_le_sum fun v _ => ?_
  split
  rw [← sum_filter]
  simp
  exact (card_filter_le ..).trans (by simp)
  simp
  have sol p h :
    G.Solution (M₁.system Q) p h ↔
      (∀ i, Nat.roundHeader.volOf (h i) = Separator.vol p i) ∧
        (∀ i, Nat.roundHeader.degOf (h i) = G.separatorDegree p i) ∧
          (∀ i, Nat.roundHeader.targetsOf (h i) = G.separatorTargets p i) ∧
            Map.Rule G p Q (h · |>.1)
  have auxLemma i s :
    G.roundTotal p Q h i (Option.some s) =
      ∑ j, if Fin.counts Q i (h i) j (h j) s then Map.separatorWt G p i j else 0
  rw [Map.hist ..]
  refine rfl.sum_congr fun v _ => ?_
  split
  next e =>
    exact e ▸ rfl
  rfl
  change (∀ i, Separator.Round.Check ..) ↔ _
  simp only [Separator.Round.Check, auxLemma, Fin.counts, ite_and, sum_ite_eq', mem_univ,
    reduceIte, forall_and]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  simp only [hd, Function.separatorBelow.eq_def.infer2.symm, Separator.hit_iff, funext_iff.symm]
  refine and_congr_right fun ht => ?_
  have e (x y : ℕ) c [Decidable c] : x < (if c then y else 0) ↔ c ∧ x < y := by grind
  simp only [ht.congrFun, Map.Rule, Map.separatorOk, Nat.roundHeader.loadOf, hv, hd, mul_ite,
    MulZeroClass.mul_zero, e]
  rfl
  have small (p : U) i : Separator.vol p i ≤ M₁
  rw [vc]
  simpa using
    Nat.card_le_card_of_injective (fun v : { v // p v = i } => n v)
      (hn.comp Subtype.val_injective)
  have solve (p : this) : ∃! a, Map.Solution (M₁.system Q) G p.val a
  let p := p.val
  obtain ⟨f, hf, uniq⟩ : ∃! f, Map.Rule G p Q f
  have pick i (q : Separator.Trial → M₁.Fin) P : ∃! x, Fin.Pick i q P x
  by_cases h : ∃ k, P k
  let ⟨k, hk, min⟩ := wellFounded_lt.has_min _ h
  use q k, .inr ⟨k, hk, rfl, fun l hl => not_lt.mp <| min l hl⟩
  rintro y (⟨no, _⟩ | ⟨l, hl, rfl, min'⟩)
  tauto
  rw [le_antisymm (min' k hk) (not_lt.mp (min l hl))]
  simp_all [Fin.Pick]
  choose q ph pu using pick
  cases isEmpty_or_nonempty M₁.Fin
  use id, isEmptyElim, fun _ _ => funext isEmptyElim
  let := G.separatorTargets p
  let P f i k := G.separatorOk p Q f i (this i k)
  let F f i := q i (this i) (P f i)
  obtain ⟨f, hf, uniq⟩ := by
    apply
      Separator.triangular
        (by
          let := G.separatorLoad p Q
          let r i j := Fin.Before i j (this i) <| this j
          have : IsTrans _ r := ⟨by omega⟩
          have : Std.Irrefl r := ⟨by omega⟩
          exact Finite.wellFounded_of_trans_of_irrefl r)
        F
    intro i f g h
    have : P f i = P g i :=
      funext fun k => by
        dsimp [P, Map.separatorOk]
        grind
    grind
  refine ⟨f, fun i => ?_, fun g hg => uniq g fun i => ?_⟩
  have := ph i (this i) (P f i)
  grind
  tauto
  let a i : M₁.roundHeader :=
    (f i, .mk _ <| Nat.lt_succ_of_le (small p i),
      ⟨G.separatorDegree ..,
        Nat.lt_succ_of_le (Trans.trans (dl ..) (Nat.mul_le_mul_left _ (small p i)))⟩,
      G.separatorTargets p i)
  simp_rw [sol]
  use a, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩
  intro b ⟨v, ⟨d, t, r⟩⟩
  exact
    funext fun i =>
      Prod.ext (by grind) (Prod.ext (Fin.ext (v i)) (Prod.ext (Fin.ext (d i)) (t i)))
  let S := M₁.roundSums
  let R := M₁.system Q
  have comp (p : this) : ∃! c, Nat.SumScheme.Valid S R G n p.val c
  have hp := p.property
  have ok := solve p
  let p := p.val
  have auxLemma w (hw : ∀ v, w v ≤ 4) : ∃! a, S.Checks G n p w a
  have each i : ∃! b, Nat.SumScheme.onFiber S G n p w i b
  let := { v // p v = i }
  cases isEmpty_or_nonempty this
  use isEmptyElim, isEmptyElim, fun _ _ => Subsingleton.elim.infer2
  apply
    S.valid _ _ _ (Function.Injective.fiberRoot hn hp i (Classical.arbitrary this))
      (hp.part i) _ (hw ·)
  simpa [vc] using small p i
  choose b hb uniq using each
  let a v := b _ <| .mk v rfl
  simp_rw [Separator.Block.checks_iff]
  refine ⟨a, fun i => ?_, fun a' h => funext (uniq _ _ (h _) ⟨·, rfl⟩)⟩
  have : (a ·.val) = b i := funext fun _ => by grind
  grind
  let ⟨h, hh⟩ := ok.exists
  choose payCert pass uniq using fun s =>
    auxLemma (R.blockPay G p _ s) fun _ => R.bound ..
  let c v := (h (p v), fun xc => payCert xc v)
  refine ⟨c, fun v => ⟨fun _ e => congrArg h e.symm, fun s => pass .., ?_⟩, ?_⟩
  exact (funext fun s => S.blockTotal hn hp _ (pass s) v) ▸ hh _
  intro d hd
  let ⟨h', hh', eq⟩ := hd.solution hn hp ok.exists
  obtain rfl := ok.unique hh hh'
  funext v
  simp only [Function.comp_def] at eq
  refine Prod.ext (eq.congrFun v) (funext fun s => uniq s (fun v => (d v).2 s) ?_ v)
  exact eq ▸ fun v => (hd v).2.1 s
  choose c ok uniq using comp
  choose h valid eq using fun p =>
    Nat.SumScheme.Valid.solution (ok p) hn p.property (solve p).exists
  have step p := (sol .. |>.mp <| valid p).2.2.2.step
  have base : Map.Led G n n
  refine ⟨fun i x y => ?_, by tauto⟩
  have := Subtype.ext (hn (x.property.trans y.property.symm))
  simp_all
  have led {p f} (h : Map.Step G p Q f) (hp : Map.Led G n p) :
    Map.Led G n (f <| p ·)
  have auxLemma {s t} (hs : G.induce s |>.Preconn) (h : ∀ v, s v → t v) {x y : Subtype t} :
    s x → s y → (G.induce t).Reach x y
  intro hx hy
  let : Subtype s → Subtype t := fun v => .mk v <| h _ v.property
  exact (hs ⟨_, hx⟩ <| .mk _ hy).map this fun d => by
    by_cases ha : s (G.flip (d.1.val, d.2)).1
    rw [G.induce_flip_of_pos s d ha]
    simpa [G.induce_flip_of_pos t (this d.1, d.2) (h _ ha)] using
      (G.induce t).reach_flip (this d.1, d.2)
    rw [G.induce_flip_of_neg s d ha]
  have toCenter i x : ∃ y, (G.induce fun v => f .. = i).Reach x y ∧ p y = i
  by_cases hx : f (p x) = p x
  use x, .refl _, hx.symm.trans x.property
  have pos := Nat.pos_of_mul_pos_left <| Trans.trans Nat.zero_le.infer1 (h.heavy _ hx)
  simp [Map.separatorWt, Finset.Nonempty, -Prod.exists] at pos
  let ⟨d, ⟨hd, _, hd'⟩⟩ := pos
  have :=
    (G.induce _).reach_flip
      ((⟨d.1, Trans.trans (congrArg f hd) x.property⟩ : { v // f _ = i }), d.2)
  rw [G.induce_flip_of_pos _ _
      ((Trans.trans (congrArg f hd') (h.idem _)).trans x.property)] at this
  exact
    ⟨_,
      (auxLemma (hp.part _) (fun _ e => Trans.trans (congrArg f e) x.property) rfl hd).trans this,
      hd'.trans x.property⟩
  constructor
  intro i x y
  let ⟨_, r, he⟩ := toCenter i x
  let ⟨_, r', he'⟩ := toCenter i y
  exact r.trans <| auxLemma (hp.part i) (by grind) he he' |>.trans r'.symm
  intro v
  let ⟨x, _, hx⟩ := toCenter _ <| .mk v rfl
  let ⟨w, hw, hw'⟩ := hp.leader x
  grind
  let go p : this := .mk _ <| led (step p) p.property
  let : ℕ → this := Nat.rec ⟨n, base⟩ fun _ => go
  have peq i v := congrArg Prod.fst <| (eq (this i)).symm v
  let s v : Nat.separatorLabel M₁ (4096 * b) :=
    (fun i => this i.val |>.val v, fun i => c (this i.val) v)
  have only w (hw : Map.separatorValid ..) : w = s
  let correct i := fun v => w v |>.1 i = (this i.val).val
  have rd i (hi : correct i.castSucc) : fun v => w v |>.2 i = c (this i.val)
  apply uniq _
  exact hi ▸ fun v => hw v |>.2 i |>.1
  have all i : correct i
  induction i using Fin.induction
  exact funext (hw · |>.1)
  rename_i i ih
  refine funext fun v => (hw v |>.2 i).2.trans ?_ |>.trans (peq ..).symm
  exact congrArg Separator.Round.merge (rd i ih v)
  funext v
  exact Prod.ext (funext fun i => all i v) (funext fun i => rd i (all _) v)
  refine ⟨.intro s (fun v => ⟨rfl, by tauto⟩) only, fun w hw => only w hw ▸ ?_⟩
  let z := this
  let p i := z i |>.val
  have p0 : p 0 = n := rfl
  change Map.Cut G n (p (4096 * b)) a K
  have auxLemma (x : FnN ℕ) F (h : ∀ i < 4096 * b, x i + 4096 * x (i + 1) ≤ 4096 * x i + F) :
    2 ^ b * (x (4096 * b) - F) ≤ x 0
  let := (x · - F)
  have hy i (hi : i < 4096 * b) : this i + 4096 * this (i + 1) ≤ 4096 * this i := by grind
  have iter j i (hij : j + i ≤ 4096 * b) : i * this (j + i) + 4096 * this (j + i) ≤ 4096 * this j
  induction i
  simp
  rename_i i _
  have := hy (j + i) <| by omega
  have := Nat.mul_le_mul_left i <| by omega
  grind
  suffices ∀ b' ≤ b, 2 ^ b' * this _ ≤ x 0 from this b le_rfl
  intro b' hb'
  induction b'
  simp [this]
  rename_i b' ih
  rw [pow_succ, mul_assoc, Nat.mul_succ]
  refine le_trans (Nat.mul_le_mul_left _ ?_) <| ih <| by omega
  have := iter (4096 * b') 4096 <| by omega
  omega
  have dc (p : U) (f : M₁.Fin → M₁.Fin) i :
    G.separatorDegree (f <| p ·) i =
      ∑ j, if f j = i then ∑ l, if f l ≠ i then Map.separatorWt G p j l else 0 else 0
  simp_rw [Map.hist]
  rw [de, eq_comm, ← sum_filter, sum_comm]
  exact rfl.sum_congr fun _ => by
    rw [sum_ite_eq]
    grind
  have good t : ∀ i, Map.separatorLoad G (p t) Q i ≤ 1025 ^ t * (Q * 4 + 1)
  induction t
  rw [p0, pow_zero, one_mul]
  intro i
  have : Separator.vol n i ≤ 1
  simp [Separator.vol, card_le_one_iff]
  grind
  exact Nat.add_le_add (Nat.mul_le_mul_left Q <| dl .. |>.trans <| by omega) this
  rename_i t ih
  have hf := step (z t)
  let f := (h (z t) · |>.1)
  rw [pow_succ', mul_assoc]
  let := p t
  refine fun i => le_trans ?_ (Nat.mul_le_mul_left _ (ih i))
  trans ∑ j, if f j = i then Map.separatorLoad G this Q j else 0
  change Map.separatorLoad G (f <| this ·) Q i ≤ _
  simp [Map.separatorLoad]
  rw [← sum_filter, sum_add_distrib, ← mul_sum]
  apply Nat.add_le_add
  rw [dc, ← sum_filter]
  exact Nat.mul_le_mul_left Q (sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> omega)
  simp only [Separator.vol]
  rw [sum_comm]
  simp
  trans
    ∑ j,
      ((if j = i then Map.separatorLoad G this Q j else 0) +
        1024 * Q * Map.separatorWt G this i j)
  refine sum_le_sum fun j _ => ?_
  have := hf.heavy j
  rw [Separator.wt_symm]
  grind
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq' univ, ← Map.separatorDegree]
  grind [Map.separatorLoad]
  have reach t ht i :=
    good t i |>.trans <| (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht)).trans hK
  have := (z (4096 * b)).property
  constructor
  exact this.part
  exact this.leader
  intro i
  simpa only [← vc] using le_trans Nat.le_add_left.infer2 <| reach _ le_rfl i
  intro k hk
  let := Nat.card V + K * k
  let x t := Q * G.cross (p t)
  have raw t (ht : t < 4096 * b) : x t + 4096 * x (t + 1) ≤ 4096 * x t + this
  unfold x
  let f := (h (z t) · |>.1)
  have hf : Map.Step G (p t) Q f := step (z t)
  rw [show p (t + 1) = (f <| p t ·) from rfl, ← add_assoc.infer1]
  have hp := z t |>.property.part
  have hm := reach t ht.le
  let p := p t
  let h := hf
  have sd (p : U) : ∑ i, Map.separatorDegree G p i = G.cross p
  simp_rw [de]
  rw [sum_comm]
  simp [Map.cross, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  let c i j := if f i = i ∧ f j = j then Q * G.separatorWt p i j else 0
  have : 1024 * ∑ i, ∑ j, c i j ≤ 200 * (Q * G.cross p + Nat.card V + K * k)
  have auxLemma : ∑ i, Map.separatorLoad G p Q i = Q * G.cross p + Nat.card V
  simp only [Map.separatorLoad, sum_add_distrib, ← mul_sum, sd, Separator.vol]
  rw [sum_comm]
  simp
  let a (ij : M₁.Fin × M₁.Fin) := 1024 * c ij.1 ij.2
  let := G.separatorLoad p Q
  have ha ij : a ij ≤ K
  simp only [a, c, mul_ite, MulZeroClass.mul_zero, mul_assoc.infer3.symm]
  split
  next e => exact Trans.trans (h.light ij.1 ij.2 e.1 e.2) (hm ij.1)
  omega
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type a, K.separatorLayer _ ha]
  have hb t : (univ.filter (t < a ·)).card ≤ 200 * ((univ.filter (t < this ·)).card + k)
  refine Trans.trans (card_le_card (fun ⟨i, j⟩ hij => ?_)) (hk p hp _)
  have := mem_filter.mp hij |>.2
  simp only [a, c, mul_ite, MulZeroClass.mul_zero, mul_assoc.infer3.symm] at this
  split at this
  next e =>
    have pos : 0 < G.separatorWt p i j := by grind
    simp [Map.separatorWt, Finset.Nonempty, -Prod.exists] at pos
    let ⟨d, ⟨hi, ne, hj⟩⟩ := pos
    simp only [Map.mem_arcs, mem_filter, mem_univ, true_and]
    refine ⟨this.trans_le <| h.light i j e.1 e.2, ?_, ne, d, hi, hj⟩
    rw [Separator.wt_symm] at this
    exact this.trans_le <| h.light j i e.2 e.1
  omega
  rw [← auxLemma, K.separatorLayer this hm]
  simpa [← mul_sum, sum_add_distrib] using sum_le_sum (s := K.range) fun t _ => hb t
  let s i j := if f i = i then 0 else Q * G.separatorWt p i j
  have : Q * G.cross p ≤ ∑ i, ∑ j, c i j + ∑ i, ∑ j, s i j + ∑ i, ∑ j, s i j := by
    conv_rhs => rhs; rw [sum_comm]
    rw [← sd]
    simp only [Map.separatorDegree, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    dsimp [c, s]
    rw [Separator.wt_symm ..]
    grind
  have : ∑ i, ∑ j, s i j ≤ 1024 * _
  rw [mul_assoc.infer3.symm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : f i = i
  simp [s, hi]
  simp [s, hi, ← mul_sum]
  exact le_trans Nat.le_add_right.infer2 (h.heavy i hi).le
  have :=
    Nat.mul_le_mul_left Q
      (by
        simp_rw [← sd, dc]
        rw [sum_comm]
        simp [← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        rw [show Map.separatorWt .. = ∑ j, if j = f i then G.separatorWt p i j else 0 by simp,
          ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        by_cases e : j = f i
        simp [e, h.idem]
        grind : G.cross (f <| p ·) + ∑ i, Map.separatorWt G p i (f i) ≤ G.cross p)
  grind
  have : x (4096 * b) - this ≤ Nat.card V
  apply Nat.le_of_mul_le_mul_left _ <| Nat.two_pow_pos b
  refine
    le_trans (auxLemma _ _ raw)
      (le_trans
        (Nat.mul_le_mul_left Q (Nat.card_le_card_of_injective _ Subtype.val_injective)) ?_)
  rw [Nat.card_prod, Nat.card_fin]
  have := Nat.mul_le_mul_right (Nat.card V) hb
  grind
  unfold x at this
  have := Nat.mul_le_mul_right (G.cross (p (4096 * b))) ha
  grind
def _root_.LE.le.separatorScheme M₁ Q b {a K} :
    2 * a ≤ Q →
      4 * Q ≤ 2 ^ b → 1025 ^ (4096 * b) * (Q * 4 + 1) ≤ K → Nat.SepScheme M₁ a K :=
  fun ha hb hK =>
  .mk _ inferInstance _ Separator.key
    fun {V} _ G n hn => by
      let := Fintype.ofFinite
      exact G.certificate n hn Q b ha hb hK |>.1
    fun {V} _ G n hn => by
    let := Fintype.ofFinite
    exact G.certificate n hn Q b ha hb hK |>.2
theorem _root_.HasSeparator.assemblyStep : HasSeparator where
  scheme
    a := by
    have auxLemma M t :
      Nat.card (M.separatorLabel t) ≤ (M + 2) ^ (t + 1 + Separator.Round.expn * t)
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_fin,
      pow_add (M + 2), pow_mul]
    gcongr
    omega
    rw [Nat.card_prod, Nat.card_fun, (by norm_num : Nat.card Separator.Round.Stat = 3074),
      Separator.Round.expn, pow_add, pow_mul]
    apply Nat.mul_le_mul
    simp
    rw [show 1028 = 1 + (1 + (2 + 1024)) from rfl, pow_add, pow_add, pow_add, pow_one]
    generalize 1024 = z
    apply
      Nat.mul_le_mul.infer1 <|
        Nat.mul_le_mul (by omega) <| Nat.mul_le_mul (by grind) <| Nat.pow_le_pow_left (by omega) z
    omega
    exact Nat.pow_le_pow_left (M.roundSums.card.trans (by grind)) _
    refine
      .intro _ <| .intro _
        <| .intro ?_ (⟨LE.le.separatorScheme · _ _ le_rfl Nat.lt_two_pow_self.le le_rfl, auxLemma
            ..⟩)
    simp
