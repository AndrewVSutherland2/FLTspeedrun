-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M40
set_option maxRecDepth 5000
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
attribute [local simp] Fintype.sum_prod_type
variable (site : ℕ)
section
  -- Revised for ShortFLT9, adapted from OpenAI.
/-!# Bitonic sorting

Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g.  is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.
-/
/-!# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/
abbrev _root_.Nat.batcherWires (α : Type*) :=
  Fin (2 ^ site) → α
def _root_.Nat.partner x :=
  x ^^^ 2 ^ site
theorem _root_.Batcher.partner_partner x : Nat.partner site (site.partner x) = x :=
  Nat.xor_xor_cancel_right.infer2
theorem _root_.LT.lt.partner_local {h j off} (ho : off < 2 ^ h) (hj : j < h) : j.partner (site
    * 2 ^ h + off) = site * 2 ^ h + j.partner off := by
  have : _ < 2 ^ h := Nat.pow_lt_pow_right (by decide) hj
  exact Nat.div_add_mod' (Nat.partner ..) (2 ^ h) ▸ by
    simp [Nat.xor_div_two_pow, Nat.xor_mod_two_pow, site.mul_comm, Nat.mul_add_div, ho.div_eq_of_lt,
    ho.mod_eq_of_lt, this.div_eq_of_lt, this.mod_eq_of_lt, Nat.partner]
structure _root_.Nat.Layer b where
  j : Fin b
  a : ℕ
  lt : j.val < a
variable {α} [LinearOrder α] {b} (x : Nat.batcherWires b α)
def _root_.Fin.xorBit : b.Fin → Fin (2 ^ b) → Fin (2 ^ b) := fun j i =>
  .mk _ <| Nat.xor_lt_two_pow i.isLt <| Nat.pow_lt_pow_right (by decide) j.isLt
def _root_.Nat.Layer.minSel (l : Nat.Layer b) (i : ℕ) :=
  i.testBit l.j == i.testBit l.a
def _root_.Nat.batcherWires.advance : b.batcherWires α → Nat.Layer b → b.batcherWires α :=
  fun x l i =>
  let a := x i
  let := x (l.j.xorBit i)
  if l.minSel i then Min.min a this else Max.max a this
def _root_.Nat.strides b a : (k : ℕ) → k ≤ b → k ≤ a → List b.Layer
  | 0, _, _ => []
  | k + 1, h, ha => .mk ⟨k, h⟩ a ha :: Nat.strides b a k (by omega) (by omega)
def _root_.Nat.phases b : (a : ℕ) → a ≤ b → List b.Layer
  | 0, _ => []
  | a + 1, h => Nat.phases b a (by omega) ++ b.strides _ _ h le_rfl
def _root_.Batcher.act (x : ℕ → α) (l : Nat.Layer b) i :=
  if l.minSel i then Min.min (x i) (x (Nat.partner l.j i))
  else Max.max (x i) (x (Nat.partner l.j i))
def _root_.Nat.layers b :=
  Nat.phases b b le_rfl
def _root_.Function.sort :=
  b.layers.foldl Nat.batcherWires.advance x
theorem _root_.Function.sort_perm : (List.ofFn x.sort).Perm (List.ofFn x) := by
  unfold Function.sort
  generalize b.layers = l
  induction l generalizing x
  rfl
  rename_i l ls ih
  exact
    (ih.infer1).trans
      (by
        let := l.j.xorBit
        have pinv i : this (this i) = i := Fin.ext Batcher.partner_partner.infer2
        have flip i : l.minSel (this i) = !l.minSel i
        simp [this, Nat.Layer.minSel, Fin.xorBit, l.lt.ne]
        grind
        let f i := if x.advance l i = x i then i else this i
        have pair i (hi : x.advance l i ≠ x i) :
          x.advance l i = x (this i) ∧ x.advance l (this i) ≠ x (this i)
        grind [Nat.batcherWires.advance]
        have : f.Involutive := fun _ => by
          grind
        exact
          (funext fun i => by
            change _ = x (f i)
            grind : Nat.batcherWires.advance x l = _) ▸
            this.toPerm.ofFn_comp_perm x)
def _root_.Batcher.pulse shift ones i :=
  Decidable.decide <| (i + shift) % site < ones
def _root_.Nat.ordered (up : Bool) k i :=
  if up then Decidable.decide <| 2 ^ site - k ≤ i else i < k
theorem _root_.LE.le.sort_monotone : Monotone x.sort := by
  have md {x n} (h : x < 2 * n) : _ = if x < n then x else _
  split
  exact Nat.mod_eq_of_lt ‹_›
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have lb k site : 2 * site * 2 ^ k = site * 2 ^ (k + 1) := by ring
  have right {n i} s (h : ¬i < 2 ^ n) : s * 2 ^ (n + 1) + i = (2 * s + 1) * 2 ^ n + (i - 2 ^ n) :=
    by grind [Nat.succ_mul]
  have go a k h ha site x up s t :
    t ≤ 2 ^ k →
      (∀ i < 2 ^ k, (site * 2 ^ k + i).testBit a = !up) →
        (∀ i < 2 ^ k, x (site * 2 ^ k + i) = Batcher.pulse (2 ^ k) s t i) →
          ∀ i < 2 ^ k,
            (b.strides a k h ha).foldl Batcher.act x (site * 2 ^ k + i) =
              k.ordered up t i := by
    have auxLemma b k i :
      let x := Batcher.pulse (2 ^ (b + 1)) s k i
      let := Batcher.pulse (2 ^ (b + 1)) s k (i + 2 ^ b)
      Min.min x this = Batcher.pulse (2 ^ b) s (k - 2 ^ b) i ∧
        Max.max x this = Batcher.pulse (2 ^ b) s (Min.min k (2 ^ b)) i
    simp [Batcher.pulse, pow_succ', ← Bool.decide_and, ← Bool.decide_or, add_right_comm i _ s]
    have := b.two_pow_pos
    generalize i + s = a
    generalize 2 ^ b = n at *
    let r := a % (2 * n)
    have : r < 2 * n := Nat.mod_lt _ (by omega)
    rw [← Nat.mod_mod_of_dvd a (dvd_mul_left n 2), Nat.mod_add_mod.infer3.symm, md this,
      md <| show r + n < 2 * (2 * n) by omega]
    split_ifs <;> omega
    intro ht hd hx
    induction k generalizing site x t
    intro i hi
    rw [Nat.strides, List.foldl_nil, hx i hi]
    cases up <;> simp [Nat.ordered, Batcher.pulse] <;> omega
    rename_i k ih
    have lo {i} (hi : i < 2 ^ k) : k.partner i = i + 2 ^ k
    exact Nat.div_add_mod' (Nat.partner ..) (2 ^ k) ▸ by
      simp [Nat.partner, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, hi.div_eq_of_lt, hi.mod_eq_of_lt,
      Nat.add_comm]
    have bit i hi : (site * 2 ^ (k + 1) + i).testBit k = i.testBit k
    rw [site.mul_comm, Nat.testBit_two_pow_mul_add _ hi, ite_eq_left Nat.lt_succ_self.infer1]
    intro i hi
    rw [Nat.strides, List.foldl_cons]
    by_cases h : i < 2 ^ k
    case' pos =>
      rw [← lb,
        ((ih _ _) _ _) (if up then t - 2 ^ k else Min.min t (2 ^ k)) _
          (fun i hi => by
            rw [lb]
            apply hd
            omega)
          (fun i hi => by
            have : i < 2 ^ (k + 1) := by omega
            rw [Batcher.act, Nat.Layer.minSel, lb, this.partner_local site k.lt_succ_self,
              lo hi, hd i this, bit i this, hi.testBit_lt_two_pow, hx i this, hx _ (by omega)]
            cases up <;> simp [auxLemma.infer1])
          i h]
    case' neg =>
      rw [right _ h,
        ((ih _ _) _ _) (if up then Min.min t (2 ^ k) else t - 2 ^ k) _
            (fun i hi => by
              rw [Nat.succ_mul, lb, Nat.add_assoc]
              apply hd
              omega)
            (fun i hi => by
              have : i + 2 ^ k < 2 ^ (k + 1) := by omega
              rw [Batcher.act, Nat.Layer.minSel, Nat.succ_mul (2 * site), lb, Nat.add_assoc,
                Nat.add_comm (2 ^ k) i, this.partner_local site k.lt_succ_self,
                (by rw [← lo hi, Batcher.partner_partner] : Nat.partner k .. = i), hd _ this,
                bit _ this, hx _ this, hx i (by omega), i.add_comm, Nat.testBit_two_pow_add_eq,
                hi.testBit_lt_two_pow]
              cases up <;> simp [min_comm.infer1, max_comm.infer1, Nat.add_comm.infer1,
                  auxLemma.infer1])
            _ <|
          (by omega)]
    all_goals cases up <;> simp [Nat.ordered] <;> omega
  have auxLemma a h site x :
    ∃ k ≤ 2 ^ a,
      ∀ i < 2 ^ a,
        (Nat.phases b a h).foldl Batcher.act x (site * 2 ^ a + i) =
          a.ordered (Decidable.decide (site % 2 = 0)) k i
  induction a generalizing site
  use if x site then 1 else 0
  simp [Nat.phases, Nat.ordered]
  grind
  rename_i a ih
  obtain ⟨k, hk, hL⟩ := ih ..
  obtain ⟨t, ht, hR⟩ := ih ..
  simp [Nat.phases]
  use k + t, by omega, (go.infer2 _ _) _ _ _ (2 ^ a + k) _ (by omega) ?_ ?_
  exact fun i hi => by
    simp [Nat.testBit_eq_decide_div_mod_eq, site.mul_comm, Nat.mul_add_div.infer1, hi.div_eq_of_lt,
    ← decide_not]
  intro i hi
  conv => rhs; unfold Batcher.pulse; rw [pow_succ', md (by omega)]
  by_cases h : i < 2 ^ a
  case' pos => rw [← lb, hL i h]
  case' neg => rw [right _ h, hR _ (by omega)]
  all_goals try simp [Nat.ordered] <;> split <;> omega
  intro i
  let cut := (Decidable.decide <| x.sort i ≤ ·)
  let y n := if hn : n < 2 ^ b then cut <| x ⟨n, hn⟩ else Bool.false
  let ⟨k, _, hbits⟩ := auxLemma b le_rfl 0 y
  have hm t : cut (x.sort t) = Decidable.decide (2 ^ b - k ≤ t.val)
  have : Monotone cut := by grind [Monotone, Bool.le_iff_imp]
  refine
    Eq.trans
      (List.foldl_rel (a := x) (r := fun x y => ∀ i, cut (x i) = y i) (g := Batcher.act) (b := y)
        (by grind) ?_ t)
      ?_
  intro _ _ _ _ h _
  simp [Nat.batcherWires.advance, apply_ite cut, this.map_min, this.map_max, h]
  rfl
  simpa [Nat.layers, Nat.ordered] using hbits _ t.isLt
  grind
def _root_.Nat.batcherWires.logbook (i : Fin (b.layers.length + 1)) :=
  Nat.layers b |>.take i |>.foldl Nat.batcherWires.advance x
theorem _root_.Batcher.logbook_first : x.logbook 0 = x :=
  rfl
theorem _root_.Batcher.logbook_succ i :
    x.logbook i.succ = Nat.batcherWires.advance (x.logbook i.castSucc) (b.layers.get i) := by
  grind [Nat.batcherWires.logbook, List.take_succ_eq_append_getElem]
end
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostNetwork.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCargo.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostPacket.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostSimulate.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (s s₁ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)
section
variable (α₁ : Type) {h₁}
abbrev _root_.Nat.Pos :=
  Fin (2 ^ site)
abbrev _root_.Nat.Block :=
  Nat.Pos site → α₁
variable {α₁}
abbrev _root_.Nat.blockCodec h (c : Codec α₁) : Codec <| Nat.Block h α₁ :=
  Function.Each.codecPi c
def _root_.LE.le.hostTestBit_hi (i : Nat.Pos h₁) {j} (hj : h₁ ≤ j) :=
  Nat.testBit_lt_two_pow (i.isLt.trans_le (hj.pow_le_pow_right (by decide)))
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pos_ext
    {i i' : Nat.Pos h₁} (e : ∀ j < h₁, i.val.testBit j = i'.val.testBit j) : i = i' :=
  Fin.ext
    (Nat.eq_of_testBit_eq fun j =>
      lt_or_ge .. |>.elim e.infer1 fun hj => by simp [hj.hostTestBit_hi])
def _root_.Nat.bitEquiv : site.Pos ≃ (Fin site → Bool) :=
  Equiv.ofBijective (fun i j => i.val.testBit j.val)
    (Fintype.bijective_iff_injective_and_card.infer1.mpr
      ⟨fun _ _ e =>
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pos_ext fun j hj =>
          e.congrFun <| .mk j hj,
        by simp⟩)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSite : s.pid ≃ s.L.Pos :=
  Nat.bitEquiv.infer1.symm
variable {s}
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.site_testBit p j hj :
    (s.hostSite p).val.testBit j = p ⟨j, hj⟩ :=
  s.hostSite.symm_apply_apply p ⟨j, hj⟩
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot h :
    s₁.pid × h.Pos ≃ Nat.Pos (s₁.L + h) :=
  ((s₁.hostSite.prodCongr (.refl _)).trans finProdFinEquiv).trans (finCongr (by grind))
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.slot_val p i :
    s.hostSlot h₁ (p, i) = (s.hostSite p).val * 2 ^ h₁ + i.val := by
  rw [mul_comm, add_comm.infer1 i.val]
  rfl
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostFlatten
    (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) h :
    (s.pid → h.Block α₁) ≃ Nat.Block (s.L + h) α₁ :=
  (Equiv.curry.infer3).symm.trans
    ((OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot ..).arrowCongr (.refl _))
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot
    (x : s.pid → Nat.Block h₁ α₁) p i : s.hostFlatten h₁ x (s.hostSlot h₁ (p, i)) = x p i :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostFlatten .. |>.symm_apply_apply x p i
variable {σ w k} {S : Signals σ} (p : s.pid)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Dir :=
  Option s₁.L.Fin
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.look : s.Dir → s.pid :=
  (Option.elim · p <| s.neighbor p)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.look_none :
    p.look Option.none = p :=
  rfl
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.hostStar (x : s.pid → α₁)
    p :=
  x ∘ OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.look p
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.partnerIndex s h₁ : Fin (s.L
    + h₁) → h₁.Pos → OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Dir s × h₁.Pos :=
  fun j i =>
  if hj : j.val < h₁ then (Option.none, Fin.xorBit ⟨_, hj⟩ <| i)
  else (Option.some ⟨j.val - h₁, by omega⟩, i)
structure _root_.Nat.Net b α where
  depth : ℕ
  dir : depth.Fin → Fin b
  upd : depth.Fin → b.Pos → α → α → α
  run : Nat.Block .. → Fin (depth + 1) → Nat.Block ..
  zero x : run x 0 = x
  succ x t i :
    run x t.succ i = upd t i (run x t.castSucc i) (run x t.castSucc (Fin.xorBit (dir t) i))
def _root_.Nat.Net.output (N : Nat.Net h₁ α₁) x :=
  N.run x Fin.last.infer1
variable (N : Nat.Net (s.L + h₁) α₁)
abbrev _root_.Nat.Net.Trace :=
  Fin (N.depth + 1) → h₁.Block α₁
abbrev _root_.Nat.Net.traceCodec : Codec α₁ → Codec N.Trace := fun c =>
  Function.Each.codecPi fun _ => h₁.blockCodec c
def _root_.Nat.Net.trace (x : s.pid → h₁.Block α₁) : s.pid → N.Trace := fun p t i =>
  N.run (s.hostFlatten h₁ x) t (s.hostSlot h₁ (p, i))
def _root_.Nat.Net.Check p (x : Nat.Block ..) (v : s.Dir → N.Trace) :=
  (∀ i, v Option.none 0 i = x i) ∧
    ∀ t i,
        let := s.partnerIndex h₁ (N.dir t) i
        v Option.none t.succ i =
          N.upd t (s.hostSlot h₁ (p, i)) (v Option.none t.castSucc i)
            (v this.1 t.castSucc this.2)
theorem _root_.Nat.Net.trace_check x p : N.Check p (x p) (p.hostStar (N.trace x)) := by
  have auxLemma i j :
    j.xorBit (s.hostSlot h₁ (p, i)) =
      s.hostSlot h₁ (p.look (s.partnerIndex h₁ j i |>.1), s.partnerIndex h₁ j i |>.2)
  have auxLemma j : s.hostSite (s.neighbor p j) = j.xorBit (s.hostSite p)
  apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pos_ext
  grind [Fin.xorBit, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.site_testBit,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor]
  refine Fin.ext (?_ : Nat.partner .. = _)
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.slot_val]
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.partnerIndex
  split
  rename_i hj
  exact i.isLt.partner_local.infer1 hj
  rename_i hj
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.look, auxLemma]
  have := le_of_not_gt hj
  rw [← Nat.div_add_mod' (Nat.partner ..) (2 ^ h₁)]
  simp [Nat.xor_div_two_pow, Nat.xor_mod_two_pow, Nat.mul_comm, Nat.mul_add_div,
    i.isLt.mod_eq_of_lt, Nat.pow_div this, Nat.mod_eq_zero_of_dvd (this.pow_dvd_pow 2),
    Nat.partner, Fin.xorBit]
  constructor <;>
    simp_all [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.look_none, Nat.Net.trace,
      N.succ, N.zero, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot]
theorem _root_.Nat.Net.check_iff x v :
    (∀ p, N.Check p (x p) (p.hostStar v)) ↔ v = N.trace x := by
  refine
    ⟨fun hv => ?_, by
      rintro rfl
      apply N.trace_check⟩
  funext p t i
  induction t using Fin.induction generalizing p i
  exact Trans.trans ((hv p).1 i) (N.trace_check.infer2 |>.1 i |>.symm)
  exact Trans.trans (hv.infer1.2 ..) (Eq.trans (by simp_all) (N.trace_check.infer2 |>.2 ..).symm)
def _root_.Nat.Net.last (v : N.Trace) :=
  v Fin.last.infer1
theorem _root_.Nat.Net.last_trace x p i :
    N.last (N.trace x p) i = N.output (s.hostFlatten h₁ x) (s.hostSlot h₁ (p, i)) :=
  rfl
def _root_.Nat.Net.Quick (c : Codec α₁) w S (p : σ → s.pid) k j :=
  ∀ t i f g,
    c.Easy w S k f →
      c.Easy w S k g →
        c.Easy w S j fun x => N.upd t (s.hostSlot h₁ (p x, i)) (f x) <| g x
def _root_.Nat.sorter α [LinearOrder α] : Nat.Net site α :=
  .mk site.layers.length _ (fun t i x y => if (site.layers.get t).minSel i then _ else _)
    Nat.batcherWires.logbook Batcher.logbook_first fun x t i => Batcher.logbook_succ.infer2 i
variable [LinearOrder α₁]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sorter_output x :
    (Nat.sorter h₁ α₁).output x = x.sort := by
  simp [Nat.Net.output, Nat.sorter, Nat.batcherWires.logbook, Function.sort]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sorter_depth α
    [LinearOrder α] : (Nat.sorter site α).depth ≤ site ^ 2 := by
  have h a k h ha : (site.strides a k h ha).length = k
  induction k <;> simp [Nat.strides, *]
  suffices ∀ a h, (site.phases a h).length ≤ a ^ 2 from this.infer2
  exact fun a => by induction a <;> grind [Nat.phases]
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.CheckSorted
    (x : Nat.Block h₁ α₁) v :=
  (Nat.sorter ..).Check p x v ∧ ∀ i, (Nat.sorter ..).last (v Option.none) i = x i
def _root_.Fin.prev {n} : n.Fin → Fin n := fun i => ⟨if i.val
    = 0 then n - 1 else i.val - 1, by split <;> omega⟩
def _root_.Nat.Owe j :=
  ∀ t < j, site.testBit t = Bool.false
def _root_.Nat.Pos.shiftSource t (i : Nat.Pos h₁) :=
  h₁.bitEquiv.symm fun j => i.val.testBit j.val ^^ j.val < t ∧ Nat.Owe i j.val
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_test t
    (i : h₁.Pos) {j} :
    j < h₁ → (i.shiftSource t).val.testBit j = (i.val.testBit j ^^ j < t ∧ Nat.Owe i j) :=
  fun hj => h₁.bitEquiv.apply_symm_apply.infer1 <| .mk j hj
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_succ
    (t : Fin h₁) i :
    Nat.Pos.shiftSource (t.val + 1) i =
      if Nat.Owe i t then Nat.Pos.shiftSource t (t.xorBit i) else i.shiftSource t :=
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pos_ext fun j => by
        have (h : j ≤ t.val) : Nat.Owe (t.xorBit i) j ↔ Nat.Owe i j
        apply forall_congr'
        grind [Fin.xorBit]
        grind [Fin.xorBit,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_test]
open Classical in
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.shift α : Nat.Net site α
    where
  depth := site
  dir t := t
  upd t i a y := if Nat.Owe i t then y else a
  run x t i := x (i.shiftSource t)
  zero
    x := funext fun _ => by
      exact
      congrArg x <|
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pos_ext fun j hj => by
          simp_all [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_test]
  succ x t
    i := by grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_succ]
end
set_option exponentiation.threshold 6000
section
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSpan :=
  s.B <| 10 ^ 610
instance (s : Scale) : BoundCore.Unfold s.hostSpan (s.B (10^610)) := ⟨rfl⟩
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ch :=
  (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap / 20) *
    s.T
instance (s : Scale) : BoundCore.Unfold s.ch ((peak-gap/20)*s.T) := ⟨rfl⟩
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostLabel :=
  FnB s.hostSpan.Fin
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.labelCodec :
    Codec s.hostLabel :=
  Codec.word.infer1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox :=
  Bool × s.hostLabel
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.boxCodec : Codec s.hostBox :=
  Codec.bool.prod s.labelCodec
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr :=
  s.hostBox ⊕ s.pid
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.addrCodec : Codec s.Addr :=
  s.boxCodec.sum s.pidCodec
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Amt :=
  s.hostSpan.Signed
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.amtCodec : Codec s.Amt :=
  Nat.codecSigned.infer1
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Letter where
  addr : s.Addr
  amt : s.Amt
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.letterEquiv :
    s.Letter ≃ s.Addr × s.Amt where
  toFun l := (l.addr, l.amt)
  invFun p := .mk p.1 p.2
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.letterCodec :=
  (s.addrCodec.prod s.amtCodec).equiv s.letterEquiv
variable (l : s.Letter) {s}
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostThreshold : FnB s.Addr
  | .inl p => p.1
  | .inr _ => Bool.false
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostLimit : s.Addr → ℤ :=
  fun d => d.hostThreshold.toNat
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge d :=
  l.amt.val.postAt l.addr d
def _root_.Function.hostFits (x : s.pid → s.ch.Block s.Letter) :=
  ∀ d,
    ∑ p, ∑ i, d.hostCharge (x p i) ≤
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostLimit d
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Letter.rank :=
  toLex (s.addrCodec.encNat l.addr, s.amtCodec.encNat l.amt)
instance : LinearOrder s.Letter :=
  LinearOrder.lift' OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Letter.rank fun _ _ h =>
    let := Prod.mk.inj h
    s.letterEquiv.injective
      ((Prod.ext (s.addrCodec.encNat.injective this.1)) (s.amtCodec.encNat.injective this.2))
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cargoB :=
  s₁.L + OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ch s₁
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.accBits :=
  s₁.cargoB + OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSpan s₁
instance (s : Scale) : BoundCore.Unfold s.accBits (s.cargoB+s.hostSpan) := ⟨rfl⟩
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Acc :=
  Nat.Signed <| OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.accBits s₁
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.accCodec :
    Codec <| OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Acc s₁ :=
  Nat.codecSigned.infer1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bundle :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Letter s₁ × s₁.Acc
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.bundleCodec :
    Codec <| OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bundle s₁ :=
  s₁.letterCodec.prod s₁.accCodec
def _root_.Nat.Pos.cargoCut (i : s.cargoB.Pos) (l m : s.Letter) :=
  i.val = 0 ∨ l.addr ≠ m.addr
def _root_.Nat.Pos.cargoStep i (curr before : s.Bundle) :=
  curr.2.val = curr.1.amt.val + (if Nat.Pos.cargoCut i curr.1 before.1 then 0 else before.2.val) ∧
    (i.cargoCut curr.1 before.1 → before.2.val ≤ before.1.addr.hostLimit)
def _root_.Nat.Block.running (a : s.cargoB.Block s.Letter) (i : s.cargoB.Pos) : s.Acc := by
  use
    ∑ j ∈ Finset.Iic i,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge (a j) (a i).addr
  apply Int.natAbs_sum_le.infer2.trans
  apply Finset.sum_le_sum (g := 2 ^ s.hostSpan) _ |>.trans
  simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.accBits, pow_add] using i.isLt
  intro j
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge, Diagonal.postAt_apply]
  split <;> simp [a j |>.amt.property]
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.sortNet s :=
  Nat.sorter (s.L + s.ch) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Letter s)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shiftNet s :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.shift (s.L + s.ch)
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bundle s)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.CargoBlock :=
  Nat.Block s₁.ch (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Letter s₁)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.AccBlock :=
  Nat.Block s₁.ch (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Acc s₁)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cargoCert :=
  s₁.sortNet.Trace ×
    s₁.AccBlock × (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shiftNet s₁).Trace
def _root_.Fin.bundle : s.sortNet.Trace → s.AccBlock → s.ch.Block s.Bundle := fun t z i =>
  (s.sortNet.last t i, z i)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.cargoCheck p
    (x : s.CargoBlock) (v : s.Dir → s.cargoCert) :=
  let := Fin.bundle (v Option.none).1 (v Option.none).2.1
  s.sortNet.Check p x (v · |>.1) ∧
    s.shiftNet.Check p this (v · |>.2.2) ∧
      ∀ i,
        Nat.Pos.cargoStep ((s.hostSlot _) (p, i)) (this i) <|
          s.shiftNet.last (v Option.none).2.2 i
variable (x : s.pid → s.CargoBlock)
def _root_.Function.cargoSorted :=
  s.sortNet.output (s.hostFlatten _ x)
def _root_.Function.cargoTotals :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostFlatten .. |>.symm
    x.cargoSorted.running
def _root_.Function.message (z : s.pid → s.AccBlock) p :=
  Fin.bundle (s.sortNet.trace x p) (z p)
def _root_.Function.cargoCert : s.pid → s.cargoCert := fun p =>
  (s.sortNet.trace x p, x.cargoTotals p, s.shiftNet.trace (x.message x.cargoTotals) p)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Cargo.check_iff v :
    (∀ p,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.cargoCheck p (x p)
          (p.hostStar v)) ↔
      v = x.cargoCert ∧ x.hostFits := by
  have sh {b α} x i :
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.shift b α).output x i = x i.prev
  refine congrArg x (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pos_ext fun j hj =>
      ?_ : i.shiftSource b = _)
  by_cases hi : i.val = 0
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_test, hj, Fin.prev,
    hi, Nat.Owe]
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Shift.source_test.infer2 hj, hj,
    Fin.prev, hi]
  generalize i.val = x at *
  have : Nat.Owe .. ↔ 2 ^ j ∣ x
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  intro h
  apply Nat.eq_of_testBit_eq
  simpa
  exact fun h i hi => by simpa [hi] using congrArg (·.testBit i) h
  obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  grind [Nat.succ_div]
  have hp z :
    (∀ p i,
          Nat.Pos.cargoStep (s.hostSlot _ (p, i)) (x.message z p i)
            (s.shiftNet.last (s.shiftNet.trace (x.message z) p) i)) ↔
      z = x.cargoTotals ∧ x.hostFits
  have sum d :
    ∑ i, d.hostCharge (x.cargoSorted i) =
      ∑ p, ∑ i, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge (x p i) d
  apply Eq.trans (b := ∑ i, d.hostCharge (s.hostFlatten _ x i))
  simpa [Function.cargoSorted,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sorter_output, List.sum_ofFn] using
    (s.hostFlatten _ x |>.sort_perm.map fun xc =>
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge xc d) |>.sum_eq
  simp [← OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot.infer2.sum_comp,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot]
  have msg i : s.hostFlatten _ (x.message z) i = (x.cargoSorted i, s.hostFlatten _ z i)
  obtain ⟨⟨⟩, rfl⟩ :=
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot .. |>.surjective i
  simp only [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot]
  rfl
  simp only [Function.hostFits, ← sum, Function.cargoTotals,
    ← OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostFlatten .. |>.injective.eq_iff,
    Equiv.apply_symm_apply]
  let a := x.cargoSorted
  have ha : Monotone a := by
    simp [Function.cargoSorted,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sorter_output,
      LE.le.sort_monotone, a]
  generalize hz : s.hostFlatten _ z = b
  apply Iff.trans (b := ∀ i, Nat.Pos.cargoStep i (a i, b i) (a i.prev, b i.prev))
  subst b
  simp [←
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot.infer2.forall_congr_right]
  congr! 2 with p i
  rw [Nat.Net.last_trace, sh, msg,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot]
  rfl
  clear hz
  have mid {i j l} (e : (a i).addr = (a l).addr) (h : i ≤ j) (g : j ≤ l) :=
    s.addrCodec.encNat.injective <| le_antisymm (ha h).monotone_fst <| e ▸ (ha g).monotone_fst
  have cut {i} :
    Nat.Pos.cargoCut i (a i) (a i.prev) →
      a.running i.prev =
        ∑ j,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge (a j)
            (a i.prev).addr
  exact fun hc => Finset.sum_subset Finset.subset_univ.infer1 fun j _ hj => ite_eq_right fun e =>
      by grind [Fin.prev, Nat.Pos.cargoCut]
  have auxLemma i :
    a.running i =
      (a i).amt.val + if i.cargoCut (a i) (a i.prev) then 0 else (a.running i.prev).val
  dsimp [Nat.Block.running]
  rw [Finset.Iic_eq_cons_Iio, Finset.sum_cons,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge, Diagonal.postAt_apply,
    if_pos rfl]
  congr
  split
  refine Finset.sum_eq_zero fun j hj => ite_eq_right ?_
  grind [Fin.prev, Nat.Pos.cargoCut]
  next hn =>
    simp [Nat.Pos.cargoCut] at hn
    rw [hn.2, (by grind [Fin.prev] : Finset.Iio i = Finset.Iic (Fin.prev i))]
  constructor
  intro h
  have : b = a.running
  funext i
  induction i using WellFoundedLT.induction
  rename_i i ih
  refine Subtype.ext <| (h i).1.trans ?_
  rw [auxLemma]
  split
  rfl
  rw [ih i.prev <| by grind only [Fin.prev, Nat.Pos.cargoCut]]
  use this
  subst b
  intro d
  by_cases hd : ∃ j, d = (a j).addr
  obtain ⟨i, hc, rfl⟩ : ∃ i, Nat.Pos.cargoCut i (a i) (a i.prev) ∧ d = (a i.prev).addr
  obtain ⟨j, hj, hmax⟩ :=
    Finset.univ.filter _ |>.exists_max_image Fin.val <| by simpa [Finset.Nonempty]
  have := Finset.mem_filter.mp hj |>.2
  by_cases hl : j.val + 1 < 2 ^ (s.L + s.ch)
  let i := (.mk _ hl : Nat.Pos.infer1)
  exact ⟨i, by
    use
    Or.inr fun h =>
      j.val.not_succ_le_self
        (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ.infer1, this.trans h.symm⟩)),
    this⟩
  use 0, Or.inl rfl
  rwa [(Fin.ext <| by simp [Fin.prev]; omega : Fin.prev 0 = j)]
  simpa [cut hc] using h i |>.2 hc
  refine
    le_trans (le_of_eq (Finset.sum_eq_zero fun j _ => ite_eq_right (by solve_by_elim)))
      Int.natCast_nonneg.infer1
  rintro ⟨rfl, h⟩ i
  use auxLemma i, fun hc => cut hc |>.le.trans h.infer1
  constructor
  intro h
  have ht := s.sortNet.check_iff x (v · |>.1) (h · |>.1)
  let z p := v p |>.2.1
  have ey p : Fin.bundle _ _ = x.message z p :=
    congrArg (fun xc => Fin.bundle xc _) (ht.congrFun p)
  have := s.shiftNet.check_iff _ (v · |>.2.2) fun p => ey p ▸ (h p).2.1
  let ⟨ez, hf⟩ :=
    hp z fun p i => by
      rw [this.symm, ey.infer1.symm]
      exact h p |>.2.2 i
  rw [ez] at this
  use
    funext fun p => Prod.ext (ht.congrFun p) (Prod.ext (ez.congrFun p) (this.congrFun p))
  rintro ⟨rfl, hf⟩ p
  use s.sortNet.trace_check.infer2, s.shiftNet.trace_check.infer2, hp.infer1.mpr ⟨rfl, hf⟩ p
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_word_fin n :
    (Codec.word n.Fin).Fast site n := by simpa using Codec.fast_word n.Fin
variable (w s)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_addr :
    s.addrCodec.Fast w (s.B (10 ^ 612)) := by
  apply
    ((Codec.fast_bool.prod
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_word_fin.infer2).sum
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_word_fin.infer2).mono
  exact diag_bound s rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_amt :
    s.amtCodec.Fast w (s.B (10 ^ 612)) := Codec.fast_signed.infer1.mono <| diag_bound s rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_letter :
    s.letterCodec.Fast w (s.B (10 ^ 613)) := by
  apply
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_addr.infer2.prod
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_amt.infer2 |>.equiv
        _ |>.mono
  exact diag_bound s rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_bundle :
    s.bundleCodec.Fast w (s.B (10 ^ 614)) := by
  apply
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_letter.infer2 |>.prod
        Codec.fast_signed.infer1 |>.mono
  exact diag_bound s rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.sort_depth :
    s.sortNet.depth ≤ s.cargoB ^ 2 :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sorter_depth ..
end
section
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Weight :=
  Nat.Signed 0
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostArity :=
  s.B <| 10 ^ 600
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.noteSlots :=
  s.B <| 10 ^ 605
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Notes :=
  s.noteSlots.Fin → s.hostBox × s.Amt
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.notesCodec : Codec s.Notes :=
  Function.Each.codecPi fun _ => s.boxCodec.prod s.amtCodec
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Payload :=
  s.hostLabel × OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Weight × s.Notes
variable (p₁ : s.Payload) {s}
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Payload.label :=
  p₁.1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Payload.wt :=
  p₁.2.1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Payload.notes :=
  p₁.2.2
variable (s)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.payloadCodec :
    Codec s.Payload :=
  s.labelCodec.prod ((Nat.codecSigned 0).prod s.notesCodec)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostData :=
  Option s.Header × s.Payload
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.dataCodec : Codec s.hostData :=
  s.headerCodec.option.prod s.payloadCodec
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.testBudget :=
  s.B <| 10 ^ 700
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.arityGate :=
  s.B 30000
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostScript :=
  s.testBudget.jointPairsScript s.arityGate
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Packet :=
  s.Payload × s.hostScript
variable (u : s.Packet) {s}
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Packet.body :=
  u.1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Packet.script :=
  u.2
variable (s)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPacketCodec :
    Codec s.Packet :=
  s.payloadCodec.prod (Function.Each.codecPi fun _ => Codec.word _)
instance : Finite s.Packet :=
  s.hostPacketCodec.finite_dom
instance : LinearOrder s.Packet :=
  s.hostPacketCodec.order
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_payload w :
    s.payloadCodec.Fast w (s.B (10 ^ 615)) :=
  let :=
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_word_fin.infer2 |>.prod
      ((Codec.fast_signed 0).prod
        (Codec.Fast.pi fun _ =>
          (Codec.fast_bool.prod
                (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_word_fin ..)).prod
            (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_amt ..)))
  this.mono <| by simp; exact diag_bound s rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_packet w :
    s.hostPacketCodec.Fast w (s.B (10 ^ 710)) :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_payload .. |>.prod
        (Codec.Fast.pi fun _ =>
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_word_fin ..) |>.mono <|
    by
    simpa using!
      diag_bound s rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_data w :
    s.dataCodec.Fast w (s.B (10 ^ 620)) := by
  apply
    (s.fast_headerCodec.option.prod
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.fast_payload.infer2).mono
  exact diag_bound s rfl
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostRequests :=
  s.dataCodec.jointPairsCount s.testBudget
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.requests_le :
    s.hostRequests ≤ s.B (10 ^ 710) := by
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostRequests, Codec.jointPairsCount]
  have := (s.fast_data 0).len_le
  unfold Codec.len at this
  haveI := diag_hint s this; exact diag_bound s rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostWidth_le :
    s.dataCodec.jointPairsWidth s.testBudget s.arityGate ≤ s.L := by
  change Nat.clog 2 s.hostRequests + _ ≤ _
  haveI := diag_hint s (by
      rw [Nat.clog_le_iff_le_pow (by decide)]
      haveI := diag_hint s s.requests_le; exact diag_bound s rfl :
      Nat.clog 2 s.hostRequests ≤ s.B 1); exact diag_bound s rfl
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.qh :=
  (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap / 10) *
    s.T
instance (s : Scale) : BoundCore.Unfold s.qh ((peak-gap/10)*s.T) := ⟨rfl⟩
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pow_qh :
    2 ^ s.qh =
      s.B
        (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap / 10) :=
  s.B_eq.infer1.symm
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Seat :=
  Option s.qh.Pos
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.seat_card :
    Fintype.card s.Seat =
      s.B
          (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap / 10) +
        1 :=
  by simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pow_qh]
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPlan :=
  s.Seat → s.Packet
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Plans :=
  s.pid → s.hostPlan
variable (v₁ : s.Plans) (x₂ : s.Input) (h : s.Header) (u₁ : s.hostPlan) {s}
def _root_.Fin.hostRequest : Option s.Header → s.Packet → s.hostRequests.Fin → s.pid :=
  fun h u => s.hostWidth_le.jointPairsRequest (h, u.body) u.script
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostAllowed h u :=
  ∀ i, x₂ <| Fin.hostRequest h u i
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt (t : s.Notes)
    b :=
  ∑ j, Int.postAt (t j).1 (t j).2.val b
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHeader :
    s.Input → s.Pin → s.pid → s.Header := fun x i p => (p, (x p, i))
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Seat.hostTag :
    s.Seat → Option s.Header
  | Option.none => h
  | Option.some _ => Option.none
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.ordinary :
    s.hostPlan → s.qh.Block s.Packet := fun u j => u j
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Plans.queue :=
  s.hostFlatten _ <| OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.ordinary ∘ v₁
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPlan.hostWeight :=
  ∏ a, (u₁ a).body.wt.val
section
variable (x₁) (i₁ : s.Pin)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.Permitted (v₁ : s.Plans) :=
  ∀ p a,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostAllowed x₁
        (a.hostTag (x₁.hostHeader i₁ p)) (v₁ p a)
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.Admissible x i
    (v : s.Plans) where
  permitted : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.Permitted x i v
  sorted : Monotone v.queue
  box b :
    ∑ p,
        ∑ a,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt
            (v p a).body.notes b ≤
      b.1.toNat
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostScore :=
  ∑ᶠ v₁ :
    { v₁ // OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.Admissible x₁ i₁ v₁ },
    ∏ p, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPlan.hostWeight (v₁.val p)
end
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt : s.Amt :=
  .mk 0 Nat.zero_le.infer1
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.credit : s.Amt :=
    ⟨-(2 ^ s.hostSpan :), by simp⟩
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPosts :=
  s₁.noteSlots.Fin ⊕ Fin (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostRequests s₁)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPosts.hostPost
    (t : Option s.Header) (u : s.Packet) : s.hostPosts → s.Letter
  | .inl j => ⟨.inl (u.body.notes j).1, u.body.notes j |>.2⟩
  | .inr j =>
    ⟨.inr (j.hostRequest t u), .mk 1 Nat.one_le_two_pow⟩
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.give :
    s.Header → s.Letter := fun h =>
  ⟨.inr h.1,
    if h.2.1 then OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.credit
    else OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt⟩
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.AllPosts :=
  Option <| s₁.Seat × OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPosts s₁
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostRaw :
    s.AllPosts → s.Letter
  | Option.none => h.give
  | Option.some (a, j) => j.hostPost (a.hostTag h) (u₁ a)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.allot :
    s₁.AllPosts ↪ Nat.Pos (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ch s₁) :=
  Classical.choice
    (Function.Embedding.nonempty_of_card_le
      (by
        rw [Fintype.card_option, Fintype.card_prod,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.seat_card]
        simp
        haveI := diag_hint s₁ s₁.requests_le; exact diag_bound s₁ rfl))
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters :
    s.Header → s.hostPlan → s.CargoBlock := fun h u =>
  Function.extend s.allot (h.hostRaw u) fun _ =>
    ⟨.inr Bool.false, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt⟩
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.cargo x i (v : s.Plans)
    p :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters
      (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHeader x i p) <|
    v p
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostBalance i v d :=
  ∑ p,
    ∑ k,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge (x₂.cargo i v p k)
        d
variable (x i) (v : s.Plans)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.req
    (r : s.pid × s.Seat × s.hostRequests.Fin) :=
  r.2.2.hostRequest
    (r.2.1.hostTag
      (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHeader x i r.1))
    (v r.1 r.2.1)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHits q :=
  Finset.univ.filter (q = OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.req x i v ·)
end
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.queueNet :=
  Nat.sorter (s.L + s.qh) <| s.Packet
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState :=
  s.hostPlan × s.queueNet.Trace × s.cargoCert
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.stateCodec :
    Codec s.hostState :=
  (Function.Each.codecPi s.hostPacketCodec).prod
    ((s.queueNet.traceCodec s.hostPacketCodec).prod
      ((s.sortNet.traceCodec s.letterCodec).prod
        ((Nat.blockCodec _ s.accCodec).prod (s.shiftNet.traceCodec s.bundleCodec))))
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Star :=
  s.Dir → s.hostState
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site :=
  s.Header × s.Star
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.siteCodec : Codec s.Site :=
  s.headerCodec.prod (Function.Each.codecPi s.stateCodec)
variable (a₁) (i₁ : s.Pin) {s}
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostCheck h (z : s.Star) :=
  h.1.CheckSorted
      (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.ordinary (z Option.none).1)
      (z · |>.2.1) ∧
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.cargoCheck h.1
      (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters h
        (z Option.none).1)
      (z · |>.2.2)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sign (a : s.Site) :=
  if a.1.hostCheck a.2 then
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPlan.hostWeight
      (a.2 Option.none |>.1)
  else 0
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostStates :=
  s₁.pid → OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState s₁
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.Passed (z : s.hostStates) :=
  ∀ p,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostCheck
      (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHeader a₁ i₁ p)
      (p.hostStar z)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.certify :
    s.Plans → s.hostStates := fun v p =>
  (v p,
    s.queueNet.trace (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.ordinary ∘ v) p,
    Function.cargoCert (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.cargo a₁ i₁ v)
      p)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.transport {α β : Type}
    [Finite α] [Finite β] {f : FnZ α} {g : FnZ β} e :
    e.Injective →
      (∀ a, g (e a) = f a) → (∀ b, g b ≠ 0 → b ∈ Set.range e) → ∑ᶠ b, g b = ∑ᶠ a, f a := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  grind [finsum_eq_sum_of_fintype, Fintype.sum_of_injective]
section
variable (w s)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_state :
    s.stateCodec.Fast w
      (s.B
        (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap / 40)) := by
  have : s.queueNet.depth ≤ _ :=
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sorter_depth.infer2
  apply
    ((Codec.Fast.pi fun _ =>
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_packet.infer2) |>.prod
        ((Codec.Fast.pi fun _ =>
              Codec.Fast.pi fun _ =>
                OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_packet.infer2).prod
          ((Codec.Fast.pi fun _ =>
                Codec.Fast.pi fun _ =>
                  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_letter.infer2).prod
            ((Codec.Fast.pi fun _ => Codec.fast_signed.infer1) |>.prod
              (Codec.Fast.pi fun _ =>
                Codec.Fast.pi fun _ =>
                  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_bundle.infer2))))).mono
  simp [Scale.Host.pow_qh, show s.shiftNet.depth = s.L + s.ch from rfl,
    show 2 ^ s.ch = _ from s.B_eq.infer1.symm]
  haveI := diag_hint s this; haveI := diag_hint s s.sort_depth; exact diag_bound s rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.length_ok :
    2 * s.stateCodec.len < s.n := by
  haveI := diag_hint s (s.fast_state 0).len_le; exact diag_bound s rfl
end
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair b
    (j : s.n.Fin) :=
  if hj : j.val < s.stateCodec.len then s.stateCodec.val a₁ (s.stateCodec.pos.symm <| .mk _ hj)
  else
    if hj : j.rev.val < s.stateCodec.len then s.stateCodec.val b (s.stateCodec.pos.symm <| .mk _ hj)
    else Bool.false
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_rev b
    (j : s.n.Fin) :
    a₁.hostPair b j =
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair b a₁ j.rev := by
  grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.length_ok]
def _root_.Codec.idx.hostIndex : s.stateCodec.idx → s.n.Fin := fun k => by
  use s.stateCodec.pos k
  have := s.length_ok
  omega
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_index b k :
    a₁.hostPair b k.hostIndex = s.stateCodec.val a₁ k := by
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair,
    Codec.idx.hostIndex, dite_eq_left Fin.isLt.infer1]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_rev_index b k :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair a₁ b
        k.hostIndex.rev =
      s.stateCodec.val b k := by
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_rev.infer3.symm,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_index]
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Star.hostPack :
    s.Star → s.Cables := fun z d =>
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair (z Option.none)
    (z (Option.some d))
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site.encode : s.Site → s.Invoc :=
  fun a => (a.1, a.2.hostPack)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.easy_decode w :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.siteCodec a₁ |>.Easy w
      (a₁.invocCodec.ofFn OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site.encode) 0
      id := by
  have :=
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site.encode.from_input a₁.invocCodec
      (w := w) (k := 0)
  refine Codec.easy_prod_iff.mpr ⟨this.fst, Codec.easy_pi_iff.mpr ?_⟩
  rintro (_ | d) k
  exact
    this.snd.apply ⟨0, a₁.L_pos⟩ _ |>.congr fun _ =>
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_index ..
  exact
    this.snd.apply.infer2 |>.congr fun _ =>
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_rev_index ..
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.emptyWire : s₁.Wiring :=
  .mk Bool.false fun _ _ _ => rfl
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.normal : FnZ s.Invoc :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site.encode.extend
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sign fun _ => 0
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.verifier :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host a₁ := fun p b i c =>
  if i.2 then if i.1 = 0 ∧ c = a₁.emptyWire.val p then 1 else 0
  else OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.normal ((p, (b, i)), c)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.verifier_fast :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.verifier a₁ |>.Fast := by
  let w := a₁.B 50
  have hu := a₁.siteCodec.easyId (w := w) (k := 0)
  have auxLemma :
    a₁.invocCodec.Easy w a₁.siteCodec.src 0
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site.encode
  refine Codec.easy_prod_iff.mpr ⟨hu.fst, Codec.easy_pi_iff.mpr fun d j => ?_⟩
  change
    Nat.Bit _ _ _ fun a : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site a₁ =>
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair ..
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair
  split_ifs
  all_goals try exact hu.snd.apply ..
  exact Bool.bitConst.infer1
  constructor
  intro p b i c
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.verifier
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.normal Function.extend
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sign
  split_ifs <;> try simp
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPlan.hostWeight, Finset.abs_prod]
  apply Finset.prod_le_one₀ fun _ _ => abs_nonneg.infer1
  grind
  have h := a₁.invocCodec.easyId (w := w) (k := 0)
  have :
    a₁.siteCodec.Fast w
      (a₁.B
        (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap / 50))
  apply
    (a₁.fast_headerCodec.prod
        (Codec.Fast.pi fun _ =>
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_state.infer2)).mono
  simp
  exact diag_bound a₁ rfl
  have hb := a₁.easy_decode w
  have hsign :
    Signals.Digits w a₁.siteCodec.src (a₁.B (10 ^ 1100))
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sign
  classical
  have hn := hu.snd.apply Option.none |>.fst
  have hw j := Codec.easy_signed_iff.mp (hn.apply j).fst.snd.fst
  apply
    (Nat.Test.digitsIte
          (by
            have tf {n k} {R : Fin n → FnP a₁.Site}
              (h : ∀ i, Nat.Test w a₁.siteCodec.src k <| R i) :=
              Nat.card_fin n ▸ Nat.Test.all h
            have bs {p h k} (hp : a₁.pidCodec.Easy w a₁.siteCodec.src k p) i j :
              Nat.Bit w a₁.siteCodec.src k fun x => a₁.hostSlot h (p x, i) |>.val.testBit j
            simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.slot_val,
              mul_comm.infer2, Nat.testBit_two_pow_mul_add.infer1]
            by_cases hj : j < h
            simp [hj]
            exact Bool.bitConst.infer1
            simp [hj]
            by_cases hj' : j - h < a₁.L
            simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.site_testBit _ _
                  hj']
            tauto
            simpa [LE.le.hostTestBit_hi.infer1 <| le_of_not_gt hj'] using Bool.bitConst.infer1
            have sq {p j h k α} {c : Codec α} [LinearOrder α] :
              a₁.pidCodec.Easy w a₁.siteCodec.src k p →
                (∀ x y,
                      c.Easy w a₁.siteCodec.src k x →
                        c.Easy w a₁.siteCodec.src k y →
                          Nat.Test w a₁.siteCodec.src j fun a => x a ≤ y a) →
                  (Nat.sorter (a₁.L + h) α).Quick c w a₁.siteCodec.src p k (4 * k + j + 3)
            intro hp hle t i f g hf hg
            let := Nat.layers.infer1 |>.get t
            apply
              ((hf.ite (((bs hp i this.j).eq (bs hp i this.a)).map₂ (hle _ _ hf hg) Iff)
                      hg).mono
                  (by omega)).congr
            exact fun _ => by grind [Nat.sorter, Nat.Layer.minSel]
            have dl {d} :
              a₁.addrCodec.Easy w a₁.siteCodec.src 1 d →
                Signals.Digits w a₁.siteCodec.src 2 fun xc =>
                  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostLimit (d xc) :=
              fun hd i =>
              ((hd (.inl (.inr (.inl ())))).congr fun a => by cases d a <;> rfl).map fun b =>
                b.toNat.testBit i
            have nt {h α} (N : Nat.Net (a₁.L + h) α) {p x c j k}
              {v : a₁.Site → a₁.Dir → N.Trace} :
              N.Quick c w a₁.siteCodec.src p k j →
                (h.blockCodec c).Easy w a₁.siteCodec.src k x →
                  (∀ d, N.traceCodec c |>.Easy w a₁.siteCodec.src k fun xc => v xc d) →
                    Nat.Test w a₁.siteCodec.src
                      (2 ^ h * (c.len * (k + k + 2) + 1) +
                          N.depth * (2 ^ h * (c.len * (k + j + 2) + 1) + 1) +
                        1)
                      fun a => N.Check (p a) (x a) <| v a
            intro hu hx hv
            have he d t i := hv d |>.apply t |>.apply i
            exact
              (tf fun i => (he Option.none 0 i).eq (hx.apply i)).and
                (tf fun t => tf fun i => he.infer3.eq (by solve_by_elim))
            have hp := hu.fst.fst.mono (Nat.zero_le 1)
            have hv d := hu.snd.apply d |>.snd.snd.mono (Nat.zero_le 1)
            let v (a : a₁.Site) d := a.2 d |>.2.2
            have hx :
              (Nat.blockCodec _ a₁.letterCodec).Easy w a₁.siteCodec.src 1 fun a =>
                OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters a.1
                  (a.2 Option.none).1
            exact Codec.easy_pi_iff.mpr fun i => by
              by_cases hi : i ∈ Set.range a₁.allot
              swap
              simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters,
                Function.extend_apply' _ _ i hi]
              exact Codec.idx.const.infer1
              obtain ⟨j, rfl⟩ := hi
              simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters,
                a₁.allot.injective.extend_apply]
              rcases j with _ | ⟨a, j⟩
              exact
                Codec.easy_prod_iff.mpr
                  ⟨hp.inr,
                    Codec.Easy.ite (hu.fst.snd.fst ()).test
                        (Codec.idx.const (k := 0)
                          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.credit) <|
                      Codec.idx.const (k := 0) <|
                        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt⟩
              apply Codec.Easy.mono _ (Nat.zero_le 1)
              apply Codec.easy_prod_iff.mpr
              rcases j with j | j
              have := hn.apply a |>.fst.snd.snd.apply j
              use this.fst.inl, this.snd
              have hx :
                a₁.dataCodec.Easy w a₁.siteCodec.src 0 fun b =>
                  (a.hostTag b.1, ((b.2 Option.none).1 a).body)
              apply Codec.Easy.prod _ (hn.apply a).fst
              cases a
              exact hu.fst.some
              exact Codec.idx.const.infer1
              have := hn.apply a |>.snd.apply
              refine
                .intro (Codec.Easy.patch
                        (Codec.Easy.prod Codec.idx.const.infer1 (Codec.Easy.prod ?_ ?_))
                      _).inr
                  Codec.idx.const.infer1
              cases (a₁.dataCodec.jointPairsPair a₁.testBudget j).fst <;> tauto
              cases (a₁.dataCodec.jointPairsPair a₁.testBudget j).snd <;> tauto
            have hx2 := Codec.easy_pi_iff.mpr fun j => hn.apply (Option.some j)
            have hv2 d := hu.snd.apply d |>.snd.fst
            have hn := hv Option.none
            have :=
              Codec.easy_pi_iff.mpr fun i =>
                hn.fst.apply (Fin.last _) |>.apply i |>.prod <| hn.snd.fst.apply i
            have owe i t :
              Nat.Test w a₁.siteCodec.src (t * 3) fun a =>
                Nat.Owe (a₁.hostSlot a₁.ch (a.1.1, i)) t
            exact
              (tf fun j => bs hp i j.val |>.eq (Bool.false.bitConst (k := 0))).congr
                (fun a => by simp [Nat.Owe, Fin.forall_iff])
            refine
              ((nt _ (sq hu.fst.fst fun _ _ => Codec.Easy.order_le) hx2
                          hv2).and
                      (tf fun i =>
                        (((hv2 Option.none).apply Fin.last.infer1).apply i).eq <|
                          hx2.apply i) |>.and
                    (nt a₁.sortNet (sq hp (j := a₁.B <| 10 ^ 615) ?_) hx (hv · |>.fst) |>.and
                      ((nt a₁.shiftNet (c := a₁.bundleCodec) (j := a₁.cargoB * 3 + 1 + 1 + 1) ?_
                            this (hv · |>.snd.snd)).and
                        (tf (k := a₁.B <| 10 ^ 620) ?_)) |>.mono (k' := a₁.B (10 ^ 1020)) ?_)).mono
                ?_
            intro f g hf hg
            apply
              ((hf.fst.order_lt hg.fst).or
                      ((hf.fst.eq hg.fst).and (hf.snd.order_le hg.snd))).congr
                  .. |>.mono
            haveI := diag_hint a₁ (a₁.fast_addr w).len_le
            haveI := diag_hint a₁ (a₁.fast_amt w).len_le; exact diag_bound a₁ rfl
            refine fun a => (?_ : _ ↔ (f a).rank ≤ (g a).rank)
            simp [Prod.Lex.le_iff,
              OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Letter.rank]
            rfl
            intro t i f g hf hg
            apply hg.ite ((owe i t).mono (t.isLt.le.mul_le_mul_right 3)) hf
            intro i
            have hx := this.apply i
            have hy := hn.snd.snd.apply Fin.last.infer1 |>.apply i
            let x a := Fin.bundle (v a Option.none).1 (v a Option.none).2.1 i
            let y a := a₁.shiftNet.last (v a Option.none).2.2 i
            let C a := Nat.Pos.cargoCut (a₁.hostSlot _ (a.1.1, i)) (x a).1 (y a |>.1)
            have : Nat.Test w a₁.siteCodec.src (a₁.B (10 ^ 615)) C
            refine
              (Nat.Test.or (k := a₁.cargoB * 3) ?_ (hx.fst.fst.eq hy.fst.fst).not).mono ?_
            refine
              (owe i _).congr
                fun a =>
                  ⟨fun h' =>
                    congrArg Fin.val <|
                      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pos_ext (i' := 0)
                        ?_,
                    ?_⟩
            exact fun j hj => by simp [h' j hj]
            exact fun e _ _ => by simp [e]
            haveI := diag_hint a₁ (a₁.fast_addr w).len_le; exact diag_bound a₁ rfl
            have hbd a :
              ((x a).1.amt.val + if C a then 0 else (y a).2.val).natAbs ≤ 2 ^ (a₁.accBits + 1)
            apply Int.natAbs_add_le.infer2.trans
            rw [pow_succ, mul_two]
            apply Nat.add_le_add
            apply (x a).1.amt.property.trans
            gcongr
            exact Nat.le_add_left.infer2
            grind
            apply
              (Codec.easy_signed_iff.mp hx.snd).eq
                    ((Codec.easy_signed_iff.mp hx.fst.snd).add
                      (this.digitsIte (Int.digitsConst (k := 0) 0)
                        (Codec.easy_signed_iff.mp hy.snd))
                      _ hbd)
                    _ (by grind) hbd |>.and
                  (this.imp
                    ((dl hy.fst.fst).lt (Codec.easy_signed_iff.mp hy.snd) a₁.accBits
                        fun _ =>
                          by
                          unfold
                            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostLimit
                          cases
                              Scale.Addr.hostThreshold
                                _ <;>
                            simp [Nat.one_le_two_pow]
                        (fun a => (y a).2.property) |>.not.congr
                      fun _ => not_lt)) |>.mono
            exact diag_bound a₁ rfl
            simp only [show a₁.shiftNet.depth = a₁.cargoB from rfl,
              show 2 ^ a₁.ch = _ from a₁.B_eq.infer1.symm]
            haveI := diag_hint a₁ a₁.sort_depth
            haveI := diag_hint a₁ (a₁.fast_letter w).len_le
            haveI := diag_hint a₁ (a₁.fast_bundle w).len_le; exact diag_bound a₁ rfl
            simp only [Scale.Host.pow_qh]
            haveI := diag_hint a₁ (Scale.Host.sorter_depth (a₁.L + a₁.qh) a₁.Packet)
            haveI := diag_hint a₁ (a₁.fast_packet w).len_le; exact diag_bound a₁ rfl :
            Nat.Test w a₁.siteCodec.src (a₁.B <| 10 ^ 1030) ..)
          (Finset.univ.prod_sign (by solve_by_elim) (by grind)) <|
        Int.digitsConst (k := 0) 0).mono
  simp
  exact diag_bound a₁ rfl
  have he :
    Signals.Digits w a₁.invocCodec.src _
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.normal
  intro i
  refine
    (Nat.Test.bit (this.test_image_exists auxLemma hb (hsign i).test |>.congr ?_)).congr fun _ =>
      Bool.decide_eq_true
  intro y
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.normal
  by_cases hy : ∃ x, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site.encode x = y
  obtain ⟨x, rfl⟩ := hy
  simp [hb.injective.extend_apply, hb.injective.eq_iff]
  simp [not_exists.mp hy]
  exact Nat.zero_testBit.infer1
  apply
    (Nat.Test.digitsIte (h.fst.snd.snd.snd.eq_const Bool.true)
        (Nat.Test.digitsIte ((h.fst.snd.snd.fst.eq_const 0).and h.snd.eq_const.infer1)
          (Int.digitsConst (k := 0) 1) (Int.digitsConst (k := 0) 0))
        he).mono
  simp only [Nat.mul_zero, Codec.len_bool]
  have := a₁.pin_len
  rw [Codec.len_prod, Codec.len_bool, Nat.succ_le_succ_iff] at this
  haveI := diag_hint a₁ this; haveI := diag_hint a₁ a₁.cables_len.le
  haveI := diag_hint a₁ (a₁.fast_invocCodec (w := 0)).len_le; exact diag_bound a₁ rfl
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.wire :
    s.hostStates → s.Wiring := by
  refine fun z => ⟨fun p =>
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Star.hostPack
        (p.hostStar z), fun p d j => ?_⟩
  change
    _ =
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostState.hostPair _
        (z (s.neighbor _ d)) j.rev
  rw [s.neighbor_neighbor]
  exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_rev.infer3
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim (A : s.Soup) where
  small : A.SmallB
  data : A.FastData s.arityGate s.hostArity
variable {A : s.Soup} (S : A.Sim)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.publicCodec :=
  S.data.coord.sum Codec.bool.option
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.public_len :
    S.publicCodec.len ≤ s.hostSpan := S.data.coord_fast.sum Codec.fast_bool.option
        |>.len_le.trans <| diag_bound s rfl
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.box :
    A.Public → s.hostBox := fun c =>
  (A.publicThreshold c, S.publicCodec.patch (S.publicCodec.intoFin S.public_len) c)
variable {σ D} {q : σ → FnZ A.Public}
  (r : S.publicCodec.Emissions s.arityGate D s.noteSlots q s.noteSlots.Fin)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.notes : σ → s.Notes :=
  fun a j =>
  (S.box (r.dst j a),
    ⟨_, Trans.trans (r.small j a) (Nat.pow_le_pow_right (by decide) <| diag_bound s rfl)⟩)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.notes_box a c :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt (S.notes r a)
        (S.box c) =
      q a c := by
  have : S.box.Injective := fun _ _ h => Eq.patch_injective.infer1 <| congrArg Prod.snd h
  rw [r.apply]
  exact rfl.sum_congr <| by grind [Diagonal.postAt_apply,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.notes]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.easy_notes :
    s.notesCodec.Easy s.arityGate D (s.B (10 ^ 615)) (S.notes r) := by
  refine Codec.easy_pi_iff.mpr fun j => Codec.easy_prod_iff.mpr ⟨?_, Codec.easy_signed_iff.mpr ?_⟩
  refine Codec.easy_prod_iff.mpr ⟨Codec.easy_bool_iff.mpr ?_, ?_⟩
  have : Nat.Bit.infer1 S.publicCodec.src .. :=
    S.data.threshold_easy.sumElim (Bool.false.bitConst (k := 0))
  apply (this.comp r.dst_easy.infer1).mono
  haveI := diag_hint s S.public_len; exact diag_bound s rfl
  exact r.dst_easy j |>.patch _ |>.mono <| diag_bound s rfl
  exact r.amount_easy j |>.mono <| diag_bound s rfl
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Public.fromHeader :
    s.Header → FnZ A.Public := fun h =>
  let : ℤ := h.2.2.1.val
  Sum.elim (A.extCharge h.1 h.2.1) (s.once (Int.recutExtra (-A.cap) this (-this)) h.1)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.rowEm :
    S.publicCodec.Emissions s.arityGate S.data.row.src s.noteSlots A.publicRow
      s.noteSlots.Fin := by
  have := Nat.one_le_two_pow.emits_extra 1 S.data.exp_easy S.data.exp_small
  exact Classical.choice ((S.data.charge_emits.sumElim this).mono (diag_bound s rfl)).pad
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.extEm :
    S.publicCodec.Emissions s.arityGate s.headerCodec.src s.noteSlots
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Public.fromHeader
      s.noteSlots.Fin := by
  have h := s.headerCodec.easyId (w := s.arityGate) (k := 0)
  have : (-(A.cap : ℤ)).natAbs ≤ 2 ^ s.hostArity := by
    simpa using S.small.trans <| diag_bound s rfl
  have :=
    this.emits_extra _ ((Codec.easy_fin_iff.mp h.snd.snd.fst).cast.mono Nat.zero_le.infer1) fun a =>
      a.2.2.1.isLt.le.trans <| diag_bound s rfl
  have ext := S.data.ext_emits.comp (h.fst.prod h.snd.fst)
  have := this.ite (h.fst.eq_const Bool.false) (.zero (k := 0))
  exact
    Classical.choice
      ((ext.sumElim this).mono
          (by
            simpa using!
              diag_bound s rfl)).pad
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.unit :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Weight :=
  .mk 1 le_rfl
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.simBlank :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Payload a₁ :=
  (Function.const _ Bool.false,
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.unit, fun _ =>
      ((Bool.false, Function.const _ Bool.false),
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt)))
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.blank_notes :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt s.simBlank.notes a₁ =
      0 := by
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.simBlank,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt]
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.row :
    A.Row → s.Payload := fun r =>
  (S.data.row.patch (S.data.row.intoFin (S.data.row_fast.len_le.trans (diag_bound s rfl))) r,
    ⟨A.weight r, by have := abs_le.mp <| A.weight_bound r; omega⟩, S.notes S.rowEm r)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.padded
    (a : Option A.Row) :=
  a.elim s.simBlank S.row
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.exterior :
    s.Header → s.Payload := fun h =>
  (Function.const.infer1 Bool.false,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.unit, S.notes S.extEm h)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Legal : FnP s.hostData
  | (Option.none, b) => b ∈ Set.range S.padded
  | (Option.some h, b) => S.exterior h = b
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.test_legal :
    s.arityGate.Test s.dataCodec.src s.testBudget S.Legal := by
  let f r : s.hostData := (Option.none, S.row r)
  let g h := (Option.some h, S.exterior h)
  refine
    (s.dataCodec.easyId (k := 0) |>.eq_const (Option.none, s.simBlank) |>.or <|
            (S.data.row_fast.test_image_exists (r := 0) (p := s.B <| 10 ^ 620) (f := f) (d :=
                  s.dataCodec)
                  (Codec.easy_prod_iff.mpr
                    <| .intro Codec.idx.const.infer1
                      <| Codec.easy_prod_iff.mpr
                        ⟨S.data.row.easyId.patch.infer1,
                          Codec.easy_prod_iff.mpr
                            ⟨Codec.easy_signed_iff.mpr
                                (S.data.weight_easy.mono (diag_bound s rfl)),
                              (S.easy_notes S.rowEm).mono (diag_bound s rfl)⟩⟩)
                  (fun i =>
                    f.from_input.infer1 |>.snd.fst _ |>.congr fun _ =>
                      Function.Embedding.patch_apply .. :
                    S.data.row.Easy _ _ 0 id)
                  (.const True)).or <|
              s.fast_headerCodec.test_image_exists (r := 0) (p := s.B <| 10 ^ 630) (f := g)
                (d := s.dataCodec)
                (Codec.easy_prod_iff.mpr
                  ⟨Codec.easyId.infer1.some,
                    Codec.easy_prod_iff.mpr
                      ⟨Codec.idx.const.infer1,
                        Codec.easy_prod_iff.mpr
                          ⟨Codec.idx.const.infer1,
                            (S.easy_notes S.extEm).mono (diag_bound s rfl)⟩⟩⟩)
                (Codec.Easy.of_some g.from_input.infer1.fst : s.headerCodec.Easy _ _ 0 id)
                (.const True)).congr
        ?_ |>.mono
      ?_
  rintro ⟨_ | h, b⟩ <;>
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Legal, f, g,
      Option.exists, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.padded,
      eq_comm]
  simp only [Nat.mul_zero]
  haveI := diag_hint s (s.fast_data 0).len_le; exact diag_bound s rfl
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session where
  input : s.Input
  scripts : s.hostData → s.hostScript
  ok t u :
    input.hostAllowed t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script
variable (J : S.Session) (i : s.Pin) {S}
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.ord :
    Option A.Row → s.Packet := fun a => ⟨S.padded a, J.scripts (Option.none, S.padded a)⟩
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.ext :
    s.Header → s.Packet := fun h => ⟨S.exterior h, J.scripts (h, S.exterior h)⟩
theorem
  _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.ord_injective :
    J.ord.Injective := by
  have row_ne r : S.row r ≠ s.simBlank := fun h => by
    have :=
      congrArg
        (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt ·.notes
          (S.box (.inr Option.none)))
        h
    change
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt
            (S.notes S.rowEm r)
          _ =
        _ at this
    rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.notes_box,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.blank_notes] at this
    exact one_ne_zero this
  intro a b h
  have := congrArg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Packet.body h
  cases a <;> cases b
  rfl
  tauto
  tauto
  exact
    congrArg.infer1
      (Eq.patch_injective.infer1
        (congrArg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Payload.label this))
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Tape (A : s.Soup) :=
  Nat.Block (s.L + s.qh) <| Option A.Row
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.plans :
    s.Pin → A.Tape → s.Plans := fun i a p => fun
  | Option.none => J.ext (J.input.hostHeader i p)
  | Option.some j => J.ord (a ((s.hostSlot _) (p, j)))
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.Pinned m :=
  A.Valid J.input m ∧ A.exponent m = -i.1.val
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.Good :=
  { a : A.Tape // Monotone (J.ord ∘ a) ∧ J.Pinned i a.contents }
theorem
  _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.score_pinCounts :
    J.input.hostScore i = A.pinCounts J.input i.1.val := by
  have hp a {M} [CommMonoid M] (f : s.Payload → M) :
    f s.simBlank = 1 →
      ∏ p, ∏ k, f (J.plans i a p k).body =
        (a.contents.map (f ∘ S.row)).prod * ∏ p, f (S.exterior (J.input.hostHeader i p)) :=
            fun h => by
    simp [Finset.prod_mul_distrib]
    rw [mul_comm, Recut.prod_contents, ←
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot .. |>.prod_comp _,
      Fintype.prod_prod_type]
    apply congrArg₂ _ _ rfl
    congr with p
    congr with j
    change f (S.padded _) = _
    cases a _
    assumption
    rfl
  have hq a :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Plans.queue (J.plans i a) = J.ord ∘ a
  funext k
  obtain ⟨_, rfl⟩ :=
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot .. |>.surjective k
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Plans.queue,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot]
  rfl
  have hn u : J.input.hostAllowed Option.none u ↔ ∃ a, J.ord a = u
  simp [J.ok, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Legal,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.ord]
  cases u
  grind
  have hsome h u : J.input.hostAllowed (Option.some h) u ↔ J.ext h = u
  cases u
  grind [J.ok, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Legal,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.ext]
  have ok a :
    J.input.Admissible i (J.plans i a) ↔ Monotone (J.ord ∘ a) ∧ J.Pinned i a.contents
  let cost c :=
    ∑ p,
      ∑ k,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt
          (J.plans i a p k).body.notes (S.box c)
  rw [← hq, ←
    (by
      have hb c :
        cost c = A.publicSum a.contents c + ∑ p, c.fromHeader (J.input.hostHeader i p)
      apply
        hp (M := Multiplicative ℤ) a
            (fun y => OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt ..)
            (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.blank_notes _) |>.trans
      congr 1
      apply
        Eq.trans _ (map_multiset_sum (Pi.evalAddMonoidHom ..) (a.contents.map A.publicRow)).symm
      simp
      congr 2
      exact funext fun r => S.notes_box.infer3
      congr with p
      apply S.notes_box
      simp [hb, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicSum_eq,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.box,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicThreshold,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Public.fromHeader,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHeader, Option.forall,
        Bool.forall_bool]
      simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.once, ite_apply, Int.recutExtra]
      grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.Pinned,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Valid] :
      (∀ c, cost c ≤ (S.box c).1.toNat) ↔ J.Pinned ..)]
  use fun h => .intro h.sorted fun _ => h.box.infer1, fun ⟨hs, h⟩ => .mk ?_ hs fun b => ?_
  rintro p (_ | j)
  exact hsome.infer2 |>.mpr rfl
  exact hn.infer1 |>.mpr ⟨_, rfl⟩
  by_cases hb : b ∈ Set.range S.box
  grind
  refine le_trans (le_of_eq (Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_))
      <| Int.natCast_nonneg.infer1
  cases k
  swap
  change b.notesAmt S.padded.infer1.notes = 0
  cases a _
  exact b.blank_notes
  all_goals try exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hb <| .intro _ h.symm
  let := LinearOrder.lift' J.ord J.ord_injective
  apply Eq.trans (b := ∑ᶠ a : J.Good i, A.weights a.val.contents)
  apply
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.transport fun a =>
      .mk _ <| ok.infer1.mpr a.property
  intro a b e
  have :=
    congrArg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Plans.queue <|
      congrArg Subtype.val e
  simp [hq] at this
  exact Subtype.ext <| funext (J.ord_injective <| congrFun this ·)
  refine fun a => hp a.val (·.wt.val) rfl |>.trans ?_
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.exterior,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.unit]
  rfl
  rintro ⟨v, hv⟩ -
  choose u hu using fun p j => hn.infer1 (hv.permitted p (Option.some j))
  have : J.plans i (s.hostFlatten _ u) = v
  funext p j
  cases j
  exact hsome.infer2 (hv.permitted p Option.none)
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Sim.Session.plans,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot]
  tauto
  subst v
  exact .intro ⟨_, ok.infer1 hv⟩ rfl
  symm
  apply
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.transport fun a =>
      .mk _ a.property.2.1
  exact fun a b e => Subtype.ext (a.property.1.contents_inj b.property.1 (congrArg Subtype.val e))
  exact fun a => ite_eq_left a.property.2.2
  rintro ⟨m, hm⟩ hn
  let ⟨a, ha, he⟩ :=
    m.exists_contents_eq (I := Nat.Pos (s.L + s.qh)) <|
      by
      simp [pow_add, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pow_qh]
      exact hm.size.trans S.small
  subst m
  use ⟨a, ha, ⟨hm, by simp_all⟩⟩
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.assemblyStep :
    Diagonal.HostDiagonal := by
  refine fun s => ⟨s.verifier, s.verifier_fast, fun A h ⟨d⟩ => ?_⟩
  have hp x : A.val x = ∑ i : Fin (s.D + 1), (2 : ℝ) ^ (-(i.val : ℤ)) * A.pinCounts x i.val
  let := Fintype.ofFinite <| A.Config x
  simp only [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.val,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.pinCounts, finsum_eq_sum_of_fintype,
    Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr with m
  obtain ⟨i, hi⟩ : ∃ i : Fin (s.D + 1), A.exponent m.val = -i.val
  have := m.property.hi
  have := m.property.lo
  use ⟨-A.exponent m.val |>.toNat, by omega⟩
  simp_all
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.term, hi, Fin.val_inj]
  let S : A.Sim := .mk h d
  have : Max.max 4 s.arityGate ≤ s.arityGate := diag_bound s rfl
  classical
  obtain ⟨H, hH⟩ := this.helpers S.test_legal.bit _
  let allow r :=
    Decidable.decide <|
      ∃ (x : s.hostData) (i : Fin.infer1), S.Legal x ∧ s.hostWidth_le.jointPairsRequest x (H x) i
          = r
  have ok x y :
    (∀ i, allow (s.hostWidth_le.jointPairsRequest x y i) = Bool.true) ↔ S.Legal x ∧ H x = y
  refine ⟨fun ha => ?_, ?_⟩
  let E j :=
    {t | S.Legal t ∧ s.dataCodec.jointPairsView t (H t) j = s.dataCodec.jointPairsView x y j}
  have hE j l : E j ∩ E l |>.Nonempty
  let ⟨i, hi⟩ := Codec.jointPairsPair.infer2 |>.surjective (j, l)
  obtain ⟨t, i', ht, he⟩ := of_decide_eq_true <| ha i
  unfold LE.le.jointPairsRequest at he
  obtain ⟨rfl, he⟩ := (he.patch_injective _).inj
  rw [hi] at he
  use t, .intro ht he.inj.1, ht, he.inj.2
  let ⟨he, hs⟩ :=
    hH E hE x
      (by
        rintro _ (⟨i, rfl⟩ | ⟨b, rfl⟩)
        use .inl i, fun _ ht => ht.2.congrFun ⟨0, by omega⟩
        tauto)
      y fun l => ⟨.inr l, fun _ ht => ht.2⟩
  let ⟨i, hi⟩ := hs _ rfl
  let ⟨t, ht, _⟩ := hE i i
  use decide_eq_decide.mp (hi t ht) ht.1
  exact fun ⟨hx, rfl⟩ i => decide_eq_true ⟨x, i, hx, rfl⟩
  let J : S.Session := .mk allow H fun t u => ok.infer2
  use J.input
  have hv x i :
    s.verifier.pinCounts x (i, Bool.true) + s.verifier.pinCounts x (i, Bool.false) =
      (if i.val = 0 then 1 else 0) + x.hostScore (i, Bool.false)
  have auxLemma i :
    ∑ᶠ c : s.Wiring,
        ∏ p,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.normal
            (x.hostHeader i p, c.val p) =
      x.hostScore i
  have pass z : x.Passed i z ↔ x.Admissible i (Prod.fst ∘ z) ∧ z = x.certify i (Prod.fst ∘ z)
  have hs h u (d : s.Addr) :
    ∑ k, d.hostCharge (h.hostLetters u k) =
      d.hostCharge h.give +
        ∑ a,
          ∑ j,
            d.hostCharge
              (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPosts.hostPost
                (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Seat.hostTag h a) (u a) j)
  trans ∑ j, d.hostCharge (h.hostRaw u j)
  exact .symm <| Fintype.sum_of_injective s.allot s.allot.injective _ _ fun k hk => by
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters,
    Function.extend_apply'.infer2 k hk,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt] fun _ => by
    rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostLetters,
    s.allot.injective.extend_apply]
  simp
  rfl
  have had v : x.Admissible i v ↔ Monotone v.queue ∧ Function.hostFits (x.cargo i v)
  change
    _ ↔
      _ ∧
        ∀ d,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostBalance .. ≤
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostLimit d
  have bb b : x.hostBalance i v (.inl b) = ∑ p, ∑ a, b.notesAmt (v p a).body.notes
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostBalance,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.cargo, hs]
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.give,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPosts.hostPost,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge, Diagonal.postAt_apply,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostBox.notesAmt]
  grind
  simp only [Sum.forall, bb]
  have : x.Permitted i v ↔ ∀ q, x.hostBalance i v (.inr q) ≤ 0
  have eq q : x.hostBalance i v (.inr q) ≤ 0 ↔ ∀ r, q = x.req i v r → x q = Bool.true
  have :
    x.hostBalance i v (.inr q) =
      (if x q then -((2 ^ s.hostSpan :) : ℤ) else 0) + x.hostHits.infer3.card
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostBalance,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.cargo, hs]
  rw [Finset.sum_add_distrib]
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.give,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHeader,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge, Diagonal.postAt_apply,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.credit,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.zeroAmt, apply_ite]
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHits, Finset.card_filter,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostPosts.hostPost,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Addr.hostCharge, Diagonal.postAt_apply,
    -Finset.sum_boole]
  rfl
  rw [this]
  by_cases hx : x q = Bool.true
  simp [hx]
  norm_cast
  apply
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHits .. |>.card_le_univ.trans
  simp only [Fintype.card_prod,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.seat_card, Fintype.card_fin]
  haveI := diag_hint s s.requests_le; haveI := diag_hint s (show Fintype.card s.pid ≤ s.N by
      simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N]); exact diag_bound s rfl
  simp [hx, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHits]
  simp [eq, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.Permitted,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostAllowed,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.req]
  use fun h => ⟨h.sorted, h.box, this.mp h.permitted⟩, fun ⟨hs, hb, hq⟩ => .mk (this.mpr hq) hs hb
  simp [had, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.Passed,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostCheck, forall_and]
  have st x : s.queueNet.output x = x ↔ Monotone x
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sorter_output]
  refine .intro (· ▸ fun _ _ h => h.sort_monotone.infer1) fun hx => ?_
  exact
    List.ofFn_injective
      (x.sort_perm.eq_of_pairwise'
          (List.pairwise_ofFn.mpr fun _ _ h => h.le.sort_monotone.infer1) <|
        List.pairwise_ofFn.mpr fun _ _ h => hx h.le)
  erw [st.infer1.symm, funext_iff, ←
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.hostSlot .. |>.forall_congr_right,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Cargo.check_iff.infer1 (z · |>.2.2)]
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid.CheckSorted
  erw [forall_and, Nat.Net.check_iff.infer2 (z · |>.2.1)]
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.certify
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.cargo
  simp only [Prod.forall, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Plans.queue,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.flatten_slot,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.queueNet, ← Nat.Net.last_trace,
    funext_iff (α := s.pid), Prod.ext_iff, Function.comp_def,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.look_none]
  grind
  have inj := (s.easy_decode 0).injective
  apply
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.transport fun v =>
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.wire _
  intro v w e
  ext p : 2
  exact
    congrArg (fun ξ₁ => ξ₁.2 Option.none |>.1)
      (inj (Prod.ext rfl (congrArg Subtype.val e p)) :
        (_, p.hostStar (x.certify i v.val)) =
          (x.hostHeader i p, p.hostStar (x.certify i w.val)))
  intro v
  have := (pass (x.certify i v.val)).mpr <| .intro v.property rfl
  exact
    rfl.prod_congr fun p _ =>
      Trans.trans
        (inj.extend_apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sign _
          (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Input.hostHeader.infer3,
            p.hostStar.infer1))
        (ite_eq_left (this p))
  intro c hc
  have this p :
    ∃ y,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Star.hostPack y = c.val p ∧
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header.hostCheck ..
  have := Finset.prod_ne_zero_iff.mp hc p Finset.mem_univ.infer1
  by_cases he :
    (x.hostHeader i p, c.val p) ∈
      Set.range OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Site.encode
  let ⟨⟨this, y⟩, e⟩ := he
  obtain ⟨rfl, hy⟩ := e.inj
  refine ⟨y, hy, by_contra fun bad => this ?_⟩
  rw [e.symm, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.normal, inj.extend_apply]
  exact bad.ite_eq_right
  exact
    (this
        ((Function.extend_apply' OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.sign)
            _ _
          he)).elim
  choose y ey hy using this
  let z p := y p Option.none
  have he p : p.hostStar z = y p
  funext r
  rcases r with _ | d
  rfl
  exact s.stateCodec.inj <| funext fun k => by
    simpa only [Fin.rev_rev, ← ey,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Star.hostPack,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_rev_index,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pair_index] using!
        (c.property p d k.hostIndex.rev).symm
  let ⟨ha, eq⟩ := pass.infer1 fun p => he p ▸ hy p
  use .mk _ ha,
    Trans.trans (congrArg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.wire eq.symm)
      ?_
  exact
    Subtype.ext
      (funext fun p =>
        Trans.trans
          (congrArg OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Star.hostPack (he p))
          (ey p))
  apply congrArg₂ _ _ auxLemma.infer1
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pinCounts,
    finsum_eq_sum_of_fintype, Finset.sum_eq_single_of_mem s.emptyWire Finset.mem_univ.infer1]
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.verifier]
  intro c _ hc
  let ⟨p, hp⟩ := Function.ne_iff.mp (hc.mt Subtype.ext)
  apply Finset.prod_eq_zero <| Finset.mem_univ p
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.verifier, hp]
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.val, hp]
  simp [mul_add.infer3.symm, Int.cast_add.infer2.symm, hv, J.score_pinCounts, mul_add,
    Finset.sum_add_distrib]
