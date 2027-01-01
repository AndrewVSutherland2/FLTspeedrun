-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M40
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBRows.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBOutput.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
set_option maxRecDepth 5000
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
variable {s} {A : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter s}
section
section
variable (A : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter s)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Field (n : s.Index') :=
  A.Key × (n.recutSlots → A.Packet)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Guess n :=
  A.Field n × A.Vec
variable (n) (g : A.Guess n)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.codec :
    Codec <| A.Guess n :=
  (A.data.key.prod (Function.Each.codecPi A.packetCodec)).prod
    (Function.Each.codecPi A.data.row.option)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.job : A.Job :=
  .mk g.1.1 n g.1.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.lab : FnB n.Terminals :=
  A.bits <| A.job n g
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.wt :=
  if A.Pass (A.job n g) g.2 then A.weights g.2.contents else 0
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Index'.slots_card :
    Nat.card n.recutSlots ≤ s.packetLimit :=
  by simp
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.wt_bound :
    |A.wt n g| ≤ 1 := by
  have small m : |A.weights m| ≤ 1
  induction m using Multiset.induction_on
  rfl
  rename_i r _ ih
  simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.weights] using Trans.trans
      (mul_le_of_le_one_left abs_nonneg.infer1 A.weight_bound.infer1) ih
  grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.wt]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.sum_mask {I M}
    [Fintype I] [AddCommMonoid M] p [DecidablePred p] (f : I → M) :
    (∑ i, if p i then f i else 0) = ∑ᶠ i : { i // p i }, f i.val := by
  rw [finsum_eq_sum_of_fintype, Finset.sum_filter.infer3.symm]
  apply Finset.sum_subtype
  simp
end
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage
    (A : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter s) where
  S : (n : s.Index') → Nat.Slab _
  spec j : (S j.index).value (A.bits j) = A.factor j
  C : s.Compression Recut.recutIndex 10000 S
variable (E : A.Stage) (p : A.Profile)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.kit n :=
  E.C.kit n
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.gate :=
  E.C.costGate
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.bundle :=
  E.gate.bundleValue (fun j : p => E.kit j.val.index) (A.bits ·) (A.temperature p)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.value x :=
  ∑ᶠ p : { p // A.Allowed x p }, E.bundle p.val
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.State j :=
  (E.kit j.index).Cfg (A.bits j)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.cost
    (v : E.State.jobsChoices p) :=
  ∑ j : p, (E.kit j.val.index).cost (v j).rows
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Accept v :=
  E.gate.Accept (A.temperature p) <| E.cost p v
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.exponent v :=
  E.gate.exponent (A.temperature p) <| E.cost p v
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.term v :=
  2 ^ E.exponent p v * ((∏ j : p, (E.kit j.val.index).weight (v j).rows :) : ℝ)
variable (s₁ A)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutFirst :
    Fin <| OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutTape s₁ :=
  .mk 0 s₁.B_pos.infer1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Worker :=
  A.Key × s.Index'
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.worker :
    A.Job → A.Worker := fun j => (j.key, j.index)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.blank : A.Packet :=
  (A.hot, ⟨0, Nat.zero_le.infer1⟩)
variable {A}
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Tile :=
  Σ n, (E.kit n).R
variable (t : E.Tile)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.tileBit :=
  E.kit t.1 |>.bit t.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.label :=
  E.kit t.1 |>.terminal t.2 |>.map (Fin.recutTerminal _).symm
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.slot :=
  E.label t |>.elim 0 Prod.fst
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.position :=
  E.label t |>.map Prod.snd
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.slot_position i
    b :
    E.slot t = i ∧ E.position t = Option.some b ↔
      (E.kit t.1).terminal t.2 = Fin.recutTerminal _ (i, b) := by
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.slot
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.position
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.label
  cases E.kit.infer1.terminal t.2 <;> simp [← Equiv.symm_apply_eq, Prod.ext_iff]
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Anchor :=
  E.position t = s.recutFirst
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Raw :=
  (A.Key × E.Tile) × A.Packet
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Allowed
    (r : E.Raw) :=
  ¬E.Anchor r.1.2 → r.2 = A.blank
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Row :=
  { r // E.Allowed r }
variable (r : E.Row)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.key :=
  r.val.1.1
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.tile :=
  r.val.1.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.packet :=
  r.val.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.tag : A.Worker :=
  (E.key r, E.tile r |>.1)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.decorate
    (j : A.Job) : E.kit j.index |>.R → E.Row := fun r =>
  let := .mk j.index r
  ⟨((j.key, this), if E.Anchor this then j.packets <| E.slot this else A.blank),
    (ite_eq_right ·)⟩
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.emit j
    (v : E.State j) :=
  v.rows.map <| E.decorate j
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.emit_ne v :
    E.emit s₁ v ≠ 0 := fun _ => by
      have := v.valid.roots
      simp_all [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.emit,
        Nat.Knit.roots]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.faithful :
    Jobs.Faithful A.worker E.tag E.emit := by
  have ht j v : ∀ r ∈ E.emit j v, E.tag r = A.worker j := fun r hr => by
    obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr
    rfl
  have hi n : Function.Injective fun r => (.mk n r : E.Tile) := fun x y h => by simp_all
  refine .mk ht E.emit_ne ?_ ?_
  intro i j v w e
  let ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero <| E.emit_ne i v
  have := (ht i v r hr).symm.trans (ht j w r <| e ▸ hr)
  let ⟨k, n, f⟩ := i
  let ⟨k', m, g⟩ := j
  cases this
  have := congrArg (Multiset.map E.tile) e
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.emit,
    Multiset.map_map] at this
  have :=
    (v.valid.bal.existsUnique_valid v.valid.roots.le
            (by
              simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.emit] using
                E.emit_ne _ v)).unique
        v.valid <|
      Multiset.map_injective (hi n) this ▸ w.valid
  have read i :=
    Eq.patch_injective.infer1
      (funext fun b => by
        simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.bits,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.word] using
          this.congrFun (n.recutTerminal (i, b)))
  congr
  grind
  intro j v w this
  exact
    Nat.Knit.Cfg.ext <|
      Multiset.map_injective (f := E.decorate j)
        (fun _ _ this => hi j.index <| congrArg E.tile this) this
variable {n} {x : Fin.Terminals n → Bool} (j) {V : Type} {M : Type}
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.each
    [Finite V] f (h : E.kit n |>.Valid x <| Function.multisetTab f) (i : n.recutSlots) b :
    ∃! a : V, E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = Option.some b := by
  let ⟨G, hm⟩ := h.exists_match rfl
  simp_rw [E.slot_position]
  exact (h.sound rfl hm).2.each _
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.position_sum {m}
    (h : E.kit n |>.Valid x m) [AddCommMonoid M] b (q : n.recutSlots → Bool → M) :
    (m.map fun r =>
          if E.position ⟨n, r⟩ = Option.some b then q (E.slot <| .mk n r) ((E.kit n).bit r)
          else 0).sum =
      ∑ i, q i (x (n.recutTerminal (i, b))) := by
  obtain ⟨V, _, f, rfl⟩ := m.exists_tab
  simp [Multiset.sum_tab, Finset.sum_filter.infer3.symm]
  apply Finset.sum_bij.infer1 fun _ _ => Finset.mem_univ.infer1
  intro a ha c hc e
  exact E.each f h .. |>.unique ⟨e, Finset.mem_filter.mp ha⟩ ⟨rfl, Finset.mem_filter.mp hc |>.2⟩
  intros
  obtain ⟨a, ⟨ea, eb⟩, -⟩ := E.each f h ..
  use a, Finset.mem_filter.mpr <| .intro Finset.mem_univ.infer1 eb
  exact fun a ha => by
    rw [Nat.Knit.exposes_tab.mp h.exposes a _
    (E.slot_position.infer3 ⟨rfl, Finset.mem_filter.mp ha |>.2⟩)]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.anchor_sum v
    [AddCommMonoid M] (g : A.Packet → M) :
    Function.jobsTotal (fun r => if E.Anchor (E.tile r) then g (E.packet r) else 0)
        (E.emit s₁ v) =
      ∑ i, g (s₁.packets i) := by
  apply Eq.trans.infer1 (E.position_sum v.valid s.recutFirst fun i _ => _)
  change (v.rows.map.infer1.map _).sum = _
  simp
  simp_rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.packet,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.tile,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.decorate,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Anchor]
  grind
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.stageQuery :=
  Fin (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutTape s₁) × Bool
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Token :=
  s₁.Index' × OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.stageQuery s₁
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.addressEmb
    (n : s.Index') : n.recutSlots ↪ s.Index' :=
  Fin.castLEEmb n.isLt
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.address :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.addressEmb.infer1 <|
    E.slot t
def _root_.Bool.vote (z a : Bool) : ℤ :=
  if z = a then 1 else 0
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.ballot
    (q : s.stageQuery) :=
  (if E.position (E.tile j) = q.1 then q.2.vote (E.tileBit (E.tile j)) else 0) -
    if E.Anchor (E.tile j) then q.2.vote (((A.word (E.key j)) (E.packet j)) q.1) else 0
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.token
    (q : s.Token) :=
  if q.1 = E.address (E.tile j) then E.ballot j q.2 else 0
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.TokensPass :=
  ∀ q, Function.jobsTotal (fun xc => E.token xc q) j ≤ 0
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.tokens_iff {x m}
    (h : E.kit j.index |>.Valid x m) : E.TokensPass (m.map (E.decorate j)) ↔ x = A.bits j := by
  have auxLemma _ k b z :
    (Function.jobsTotal (fun xc => E.token xc (k, (b, z))) (m.map (E.decorate j)) =
      ∑ i,
        if
            k =
              (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.addressEmb _)
                i then
          z.vote (x (Fin.recutTerminal.infer1 (i, b))) -
            z.vote (A.bits j (Fin.recutTerminal.infer1 (i, b)))
        else 0)
  apply
    Eq.trans.infer1
      ((congrArg₂ (· - ·)
            (E.position_sum h b fun i z' =>
              if
                  k =
                    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.addressEmb
                        _
                      i then
                z.vote z'
              else 0)
            (E.position_sum h s.recutFirst fun i _ =>
              if
                  k =
                    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.addressEmb
                        _
                      i then
                z.vote (A.bits j (Fin.recutTerminal.infer1 (i, b)))
              else 0)).trans
        ..)
  simp only [Jobs.total_apply, Multiset.map_map, ← Multiset.sum_map_sub]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp_apply, Scale.Starter.Stage.token,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.ballot,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.decorate,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.packet,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.tile,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.key,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.tileBit,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Anchor,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.bits, Equiv.symm_apply_apply]
  simp only [Scale.Starter.Stage.address]
  grind
  rw [Finset.sum_sub_distrib.infer2.symm]
  grind
  constructor
  refine fun hpass => funext fun t => ?_
  obtain ⟨⟨i, b⟩, rfl⟩ := Fin.recutTerminal.infer1 |>.surjective t
  have :=
    hpass
      (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.addressEmb _ i,
        (b, x (Fin.recutTerminal _ (i, b))))
  rw [auxLemma h] at this
  by_contra hn
  simp [Bool.vote, hn] at this
  exact fun e q => by simp [auxLemma h, e]
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.tint n :
    Socket (E.kit n).K → Socket (Σ n, (E.kit n).K) := fun o => (⟨n, o.1⟩, ⟨n, o.2⟩)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.paint
    (d : E.Tile × Port × Bool) :=
  let := E.tint.infer1 <| E.kit d.1.1 |>.sock d.1.2 d.2.1
  if d.2.2 then this.1 else this.2
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Color :=
  Set.range E.paint
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.socket :
    E.Tile → Port → Socket E.Color := fun t p =>
  (Set.rangeFactorization E.paint (t, (p, Bool.true)),
    Set.rangeFactorization E.paint (t, (p, Bool.false)))
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.root : ℤ :=
  if (E.kit t.1).terminal t.2 = Option.some ⟨0, (E.kit t.1).pos⟩ then 1 else 0
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.roots :=
  Function.jobsTotal fun xc => E.root (E.tile xc)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Balanced :=
  Multiset.Bal <| E.socket ∘ E.tile
variable [Fintype V] (g) (f : V → (E.kit n).R)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.bal_iff
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.Balanced (Function.multisetTab g) ↔ f.multisetTab.Bal (E.kit n).sock := by
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Balanced, Multiset.Bal,
    Multiset.Bal, Diagonal.sockets_tab, Diagonal.sockets_tab, ←
    inBal_map E.tint.infer1 fun _ => rfl, ←
    (inBal_map (Prod.map.infer1 Subtype.val) fun _ => rfl) <|
      Subtype.val_injective.prodMap Subtype.val_injective]
  simp [Function.onPorts, he]
  rfl
  rintro ⟨⟩ _ e
  cases e
  rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.roots_eq
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.roots (Function.multisetTab g) = (E.kit n).roots (Function.multisetTab f) := by
  simp [Nat.Knit.roots, Multiset.count_tab, Fintype.card_subtype]
  change (Function.multisetTab.infer1.map _).sum = _
  simp [Multiset.sum_tab, he]
  simp_all [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.root]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.structural :
    E.Balanced (E.emit j g) ∧ E.roots (E.emit j g) = 1 := by
  let ⟨m, h⟩ := g
  obtain ⟨V, _, f, rfl⟩ := m.exists_tab
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.emit]
  rw [E.bal_iff.infer1 f fun _ => rfl, E.roots_eq.infer1 f fun _ => rfl, h.roots]
  exact .intro h.bal rfl
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Local :=
  Socket E.Color ⊕ s.Token
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.check :
    FnZ E.Local :=
  Sum.elim (Function.socketCharge (E.socket ∘ E.tile) j) <| E.token j
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Good :=
  ∀ c, Function.jobsTotal (fun xc => E.check xc c) j ≤ 0
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.good_iff :
    E.Good j ↔ E.Balanced j ∧ E.TokensPass j := by
  simp [← socketCharge_le_iff,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Good,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.check,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.TokensPass,
    Jobs.total_apply, Pi.multiset_sum_apply]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.good_emit :
    E.Good <| E.emit j g :=
  E.good_iff.infer1.mpr ⟨(E.structural ..).1, (E.tokens_iff j g.valid).mpr rfl⟩
end
set_option exponentiation.threshold 6000
variable (E : A.Stage) (r) (t : E.Tile) (p v)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.post :=
  if E.Anchor (E.tile r) then Int.postAt (E.packet r).1 (E.packet r).2.val else 0
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.unitCharge : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.fee :=
  E.kit t.1 |>.charge t.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.score :=
  E.kit t.1 |>.wt t.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.mix d a :=
  E.fee (E.tile r) d + a * E.post r A.hot
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.aggregate :=
  Finset.jobsAggregate E.emit
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.total_unit :
    E.unitCharge.jobsTotal (E.aggregate p v) = p.capsuleVolume := by
  simpa [Finset.jobsAggregate] using rfl.sum_congr fun _ => by simpa using! E.anchor_sum _ _ fun _
      => (1 : ℤ)
local instance
  _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.colorFinite :
    Finite E.Color :=
  Set.finite_range.infer1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Small :=
  Option E.C.D
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.Coord :=
  A.Public ⊕ E.Small ⊕ A.Key ⊕ A.Worker × E.Local
variable (d : E.Small)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.tax :=
  d.elim (E.unitCharge r) fun a => E.mix r a <| E.gate.slope a
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.offset :=
  -d.elim (s.recutQuota : ℤ) E.gate.limit
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.perKey :=
  Int.postAt (E.key r) (E.root (E.tile r))
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.perWorker
    (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.output :
    s.Soup :=
  .mk E.Row E.Coord A.Key (fun r =>
    Sum.elim (E.post r) ((Sum.elim (E.tax r)) ((Sum.elim (E.perKey r)) (E.perWorker r))))
    (fun a b => Sum.elim (A.publicExt a b) ((Sum.elim (s.once E.offset a)) 0))
    (Sum.elim A.publicThreshold (Sum.elim Bool.false (Sum.elim Bool.true Bool.false))) (fun r =>
    E.mix r E.gate.τ 1) (fun r => E.score _) (fun r => (E.kit _).cheap (E.tile r).2)
    (s.recutVolume * s.B 1) E.key
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.ChargesOK
    (x : s.Input) (m : Multiset E.Row) :=
  ∀ c,
    E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤ (E.output.threshold c).toNat
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.value_eq :
    E.output.val r = E.value r := by
  have hta {X C} (q : X → FnZ C) m c :
    q.jobsTotal m c = Function.jobsTotal (fun xc => q xc c) m
  simp [Jobs.total_apply, Pi.multiset_sum_apply]
  have tw m w c :
    Function.jobsTotal (fun xc => E.perWorker xc (w, c)) m =
      Function.jobsTotal (fun xc => E.check xc c) (E.tag.jobsFiber m w)
  simp [Jobs.total_apply, Function.jobsFiber, Diagonal.sum_filter_post,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.perWorker, eq_comm]
  have hpost p v c :
    Function.jobsTotal (fun xc => E.post xc c) (E.aggregate p v) = A.net p c
  rw [← hta, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.aggregate,
    Finset.jobsAggregate, map_sum]
  exact congrFun (rfl.sum_congr fun j _ => E.anchor_sum _ _ fun a => a.2.val.postAt a.1) c
  have blend p v d a :
    Function.jobsTotal (E.mix · d a) (E.aggregate p v) =
      E.cost p v d + a * A.temperature p
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.temperature, ← hpost p v,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.mix, Jobs.total_apply,
    Multiset.sum_map_mul_left]
  simp [Jobs.total_apply.infer2.symm, ← hta, Finset.jobsAggregate]
  simp [Jobs.total_apply, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.emit,
    ← Finset.sum_apply]
  rfl
  have ae p v : E.output.exponent (E.aggregate p v) = E.exponent p v
  apply blend .. |>.trans
  rw [one_mul, add_comm]
  rfl
  refine
    (E.faithful.tally _ _ (A.Allowed r) E.Accept ?_
          (fun p h _ _ e => h.distinct <| congrArg Prod.fst e) fun p hd v =>
          by
          have :
            (∀ k, Function.jobsTotal (fun xc => E.perKey xc k) (E.aggregate p v) ≤ 1) ↔
              Nat.Capsule.key.Distinct p
          have hh k j t :
            Function.jobsTotal (fun xc => E.perKey xc k) (E.emit j t) =
              if k = j.key then 1 else 0
          rw [← E.structural j t |>.2]
          by_cases hk : k = j.key <;>
            simp [Jobs.total_apply,
              OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.perKey,
              Diagonal.postAt_apply,
              OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.emit,
              Function.comp_def,
              OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.key,
              OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.decorate, hk]
          simp only [Finset.jobsAggregate, map_sum, hh,
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one,
            Finset.card_le_one_iff, Finset.mem_filter, Finset.mem_univ, true_and]
          use fun h _ _ => h _ rfl, fun h _ _ _ e f => h <| e.symm.trans f

          have : E.ChargesOK r (E.aggregate p v) ↔ A.Allowed r p ∧ E.Accept p v
          change (∀ c, E.output.charge.jobsTotal _ c + _ ≤ _) ↔ _
          rw [Sum.forall]
          conv_lhs => rhs; rw [Sum.forall]; rhs; rw [Sum.forall]
          simp [hta, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.once, ite_apply, this,
            -Sum.forall, -Prod.forall, Option.forall,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.tax,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.offset, blend,
            hpost]
          simp only [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.total_unit,
            Int.ofNat_le]
          use fun ⟨a, .intro vol h, d, _⟩ => .intro (.mk d vol a) h, fun ⟨hp, h⟩ =>
            ⟨hp.admits, .intro hp.volume h, hp.distinct,
              by
              rintro ⟨w, c⟩
              rw [tw]
              by_cases h : ∃ j : p, A.worker j.val = w
              obtain ⟨j, rfl⟩ := h
              simpa [E.faithful.read hd] using E.good_emit.infer3
              simp [E.faithful.grouped, not_exists.mp h]⟩
          refine ⟨fun hv => this hv.charges, fun h => ?_⟩
          let ⟨hs, hl, hu⟩ :=
            (E.C.near _ (A.sum_terminals h.1) _ _
                  (by
                    simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.temperature,
                      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.hot,
                      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.publicExt,
                      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.once, ite_apply,
                      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.offsets,
                      Int.recutExtra,
                      Scale.Soup.publicThreshold] using
                      h.1.admits (.inr (Option.some Bool.true)))).2
              v h.2
          exact ⟨by
            simpa [Finset.jobsAggregate,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.emit], Trans.trans
                hl ae.infer2.symm, Trans.trans ae.infer2 hu, this.mpr h⟩).trans
      ?_
  intro m h w hne
  have := h.charges
  change ∀ c, E.output.charge.jobsTotal m c + _ ≤ _ at this
  simp [hta, -Prod.forall] at this
  let ⟨_, _, hk, hw⟩ := this
  have :
    E.roots (E.tag.jobsFiber m w) ≤ Function.jobsTotal (fun xc => E.perKey xc w.1) m
  simp [Jobs.total_apply, Function.jobsFiber, Diagonal.sum_filter_post,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.perKey,
    Diagonal.postAt_apply]
  exact Multiset.sum_map_le_sum_map _ _ fun x _ => by
    grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.tag,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.root]
  have hr := this.trans (hk w.1)
  have hg : E.Good (E.tag.jobsFiber m w) := fun c => tw.infer3 ▸ hw.infer1
  have : ∀ x ∈ E.tag.jobsFiber m w, E.tag x = w := fun _ hr =>
    by
    simp [Function.jobsFiber] at hr
    tauto
  generalize E.tag.jobsFiber m w = m at *
  let ⟨k, n⟩ := w
  obtain ⟨V, _, g, rfl⟩ := m.exists_tab
  let ⟨hb, ht⟩ := E.good_iff _ hg
  have htag a := this.infer1 <| Multiset.mem_tab.mpr <| .intro a rfl
  choose f hf using
    show ∀ a, ∃ x, E.tile (g a) = .mk n x from
      fun a => by
        have : (E.tile _ |>.1) = n := congrArg Prod.snd <| htag a
        subst n
        tauto
  rw [E.roots_eq g f hf] at hr
  obtain ⟨r, hx⟩ :=
    (Multiset.Bal.existsUnique_valid (E.bal_iff g f hf hb) (by omega) <| by
        simpa [← Multiset.card_eq_zero] using hne).exists
  choose pick _ hpick using (E.each f hx · _)
  let j : A.Job := .mk k n fun ξ₁ => E.packet (g (pick ξ₁))
  have : f.multisetTab.map (E.decorate j) = g.multisetTab
  simp
  refine
    congrArg Function.multisetTab <|
      funext fun a =>
        Subtype.ext <| Prod.ext (Prod.ext (congrArg Prod.fst (htag a)).symm (hf a).symm) ?_
  change (if E.Anchor _ then E.packet _ else A.blank) = E.packet _
  split
  rename_i ha
  rw [← hpick _ a <| .intro rfl ha]
  exact .symm <| (g a).property (by grind : ¬E.Anchor E.tile.infer1)
  have := E.tokens_iff j hx <| by rwa [this]
  subst r
  use j, rfl, .mk _ hx, this
  refine finsum_congr fun p => ?_
  let : DecidableEq p.val := fun _ _ => propDecidable.infer1
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.bundle
    CostGate.bundleValue
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.sum_mask]
  refine finsum_congr fun v => (?_ : E.output.term (E.aggregate ..) = E.term ..)
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.term, ae,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.aggregate,
    Finset.jobsAggregate, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.weights,
    Multiset.coe_mapAddMonoidHom.infer1.symm, map_sum, Multiset.prod_sum]
  simp_rw [Multiset.coe_mapAddMonoidHom,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.emit, Multiset.map_map]
  rfl
variable (s)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.stageW :=
  s.B 30000
variable {s}
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.rawCodec :
    Codec E.Raw :=
  (A.data.key.prod (Codec.tiny E.Tile)).prod A.packetCodec
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.rowCodec :
    Codec E.Row :=
  E.rawCodec.subtype E.Allowed
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.workerCodec
    (A : s.Starter) :=
  A.data.key.prod (Codec.tiny s.Index')
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.localCodec :
    Codec E.Local :=
  ((Codec.tiny E.Color).prod (Codec.tiny E.Color)).sum ((Codec.tiny _).prod (Codec.tiny _))
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.coordCodec :
    Codec E.Coord :=
  A.publicCodec.sum
    ((Codec.tiny E.Small).sum (A.data.key.sum (A.workerCodec.prod E.localCodec)))
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.tile_easy :
    (Codec.tiny E.Tile).Easy s.stageW E.rowCodec.src 0 E.tile :=
  E.rowCodec.easyId.val.fst.snd
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.fast :
    E.output.FastB := by
  let b j := s.B <| 10 ^ j
  have wd : s.recutWidth ≤ s.stageW := diag_bound s rfl
  let := Fintype.ofFinite E.C.D
  have sc : Fintype.card E.Small ≤ s.B 2
  simp [← Nat.card_eq_fintype_card]
  haveI := diag_hint s E.C.dim; exact diag_bound s rfl
  have hh {X} [Finite X] :
    Nat.card X ≤ 2 ^ s.B 20000 → (Codec.tiny X).Fast s.stageW (s.B 21000)
  refine fun h => (Codec.fast_fin.infer1.equiv _).mono ?_
  haveI := diag_hint s (Nat.clog_le_of_le_pow h); exact diag_bound s rfl
  have tc : Nat.card E.Tile ≤ 2 ^ s.B 19999
  grw [Nat.card_sigma, Finset.sum_le_sum fun n _ => E.C.tiny n |>.records]
  simpa using!
    diag_bound s rfl
  have tf := hh (tc.trans (by exact diag_bound s rfl))
  have tl : _ ≤ Max.max 4 s.stageW := tf.len_le.trans <| by exact diag_bound s rfl
  have up {α j} {c : Codec α} (h : c.Fast s.recutWidth j) : c.Fast s.stageW j :=
    .mk h.len_le <| h.test.weaken wd Set.subset_union_left le_rfl Set.subset_union_left
  have once {X} [Fintype X] {c : Codec X} f :
    (∀ x, (f x).natAbs ≤ 2 ^ b 200) →
      Fintype.card X ≤ s.B 2 →
        c.Emits s.stageW s.inputCodec.src (b 220) fun p => s.once f p.1 := fun hf hc => by
    apply
      Codec.Emits.ite ((Codec.easyId _).fst.eq_const _)
          (.dense (fun _ => Int.digitsConst.infer1) (Function.const _ hf) <| by
              haveI := diag_hint s hc; exact diag_bound s rfl :
            (c.Emits _ _) _ fun _ => f)
          Codec.Emits.zero |>.mono
    all_goals try exact 0
    simpa using!
      diag_bound s rfl
  have amt := E.tile_easy.gate_digits tl
  simp at amt
  have ht {α} {c : Codec α} (f : E.Tile → α) : c.Easy _ _ 1 fun xc => f (E.tile xc) :=
    fun j => E.tile_easy.gate tl fun a => c.val (f a) j
  have : (A.workerCodec.prod E.localCodec).Emits s.stageW E.rowCodec.src _ E.perWorker
  apply
    (by apply
          ((le_rfl.emits_socketCharge fun p => ht fun xc => E.socket xc p).sumElim
              (by
                apply
                  (by refine
                        .dense ?_ ?_ <| by
                          simpa using!
                            diag_bound s rfl
                      intro q
                      refine
                        ((E.tile_easy.prod
                                  (Codec.easy_bool_iff.mpr
                                    ((E.rowCodec.easyId.val.fst.fst.prod
                                            E.rowCodec.easyId.val.snd).patch
                                        _
                                      q.1))).gate_digits
                              ?_ fun p =>
                              (if E.position p.1 = q.1 then q.2.vote (E.tileBit p.1)
                                else 0) -
                                if E.Anchor p.1 then q.2.vote p.2 else 0).mono
                          s.B_pos.infer1
                      rw [Codec.len_prod, Codec.len_bool]
                      haveI := diag_hint s tf.len_le; exact diag_bound s rfl
                      grind [Scale.Starter.Stage.ballot,
                        Bool.vote] :
                      ((Codec.tiny _).Emits _ _) (b 250) E.ballot) |>.embed
                    (fun ξ₁ => Prod.mk (E.address (E.tile ξ₁))) fun _ =>
                    Prod.mk_right_injective.infer1
                exact fun _ => ((ht E.address).mono s.B_pos.infer1).prod
                all_goals
                  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.token]
                grind)).mono
        exact diag_bound s rfl : (E.localCodec.Emits _ _) (b 260) E.check) |>.embed
      (Prod.mk <| E.tag ·) fun _ => Prod.mk_right_injective.infer1
  exact fun _ => ((E.rowCodec.easyId.val.fst.fst.prod (ht Sigma.fst)).mono s.B_pos.infer1).prod
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.perWorker]
  rintro x ⟨⟩
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.perWorker]
  grind
  have post : A.publicCodec.Emits s.stageW E.rowCodec.src (b 250) E.post
  apply
    Codec.Emits.ite (E.tile_easy.gate_test tl E.Anchor)
        (E.rowCodec.easyId.val.snd.fst.single
          (Codec.easy_signed_iff.mp E.rowCodec.easyId.val.snd.snd) (fun r => r.val.2.2.property)
          (s.B_pos _))
        Codec.Emits.zero |>.mono
  all_goals try exact 0
  simpa using!
    diag_bound s rfl
  have mix d {a : ℤ} (ha : |a| ≤ 1) := by
    have hm r : (a * E.post r A.hot).natAbs ≤ 2 ^ b 260
    rw [Int.natAbs_mul]
    haveI := diag_hint s (show a.natAbs ≤ 1 by linarith)
    haveI := diag_hint s (post.bound_two r A.hot); exact diag_bound s rfl
    have h r : (E.mix r d a).natAbs ≤ 2 ^ b 270
    apply Int.natAbs_add_le.infer2.trans
    apply Nat.add_le_add (b := 2 ^ s.B 1) ?_ (hm r) |>.trans
    exact diag_bound s rfl
    apply Int.ofNat_le.mp
    simpa using! E.C.tiny.infer1 |>.charge ..
    apply
      And.intro
        (((amt fun xc => E.fee xc d).add
              (a.digitsConst.mul (post.eval (Codec.idx.const A.hot)) _ hm) _ h).mono
          (?_ : _ ≤ b 300))
        h
    all_goals try exact 0
    haveI := diag_hint s A.public_fast.len_le; exact diag_bound s rfl
  have kf := up A.data.key_fast
  have e := mix E.gate.τ (a := 1) (of_decide_eq_true rfl)
  exact
    ⟨E.rowCodec, A.data.key, E.coordCodec,
      by
      apply
        (((kf.prod tf).prod (up A.packet_fast)).subtype
            ((E.rawCodec.easyId.fst.snd.gate_test tl E.Anchor).not.imp
              (E.rawCodec.easyId.snd.eq_const A.blank))).mono
      all_goals try exact 0
      rw [Nat.mul_zero]
      haveI := diag_hint s A.packet_fast.len_le; exact diag_bound s rfl,
      kf.mono <| by exact diag_bound s rfl,
      by
      have C :=
        hh <|
          (Finite.card_range_le E.paint).trans <|
            by
            simp
            haveI := diag_hint s tc; exact diag_bound s rfl
      refine
        ((up A.public_fast).sum
              ((hh ?_).sum
                (kf.sum
                  ((kf.prod (hh ?_)).prod ((C.prod C).sum ((hh ?_).prod (hh ?_))))))).mono
          ?_
      haveI := diag_hint s (Nat.card_eq_fintype_card.trans_le sc); exact diag_bound s rfl
      all_goals try simp
      all_goals exact diag_bound s rfl, E.rowCodec.easyId.val.fst.fst,
      by
      apply
        Nat.Bit.mono
          ((Nat.Bit.sumElim
              ((Nat.Bit.sumElim
                  ((A.data.threshold_easy.weaken wd Set.subset_union_left le_rfl)
                    Set.subset_union_left))
                (Bool.bitConst _)))
            (Nat.Bit.sumElim (Bool.bitConst _)
              (Nat.Bit.sumElim Bool.bitConst.infer1 Bool.bitConst.infer1)))
      all_goals try exact 0
      exact diag_bound s rfl, (amt E.score).mono s.B_pos.infer1, fun r =>
      e.2 r |>.trans <| diag_bound s rfl, e.1.mono <| by exact diag_bound s rfl,
      (post.sumElim
            (((by refine .dense ?_ ?_ ?_
                  rintro (_ | d)
                  exact (amt fun ξ₁ => if E.Anchor ξ₁ then 1 else 0).mono s.B_pos.infer1
                  exact mix d (E.C.slope d) |>.1
                  rintro r (_ | d)
                  grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.tax,
                    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.unitCharge]
                  exact mix d (E.C.slope d) |>.2 r |>.trans <| diag_bound s rfl
                  haveI := diag_hint s sc; exact diag_bound s rfl :
                Codec.tiny.infer1.Emits _ _ (b 300) E.tax)).sumElim
              ((E.rowCodec.easyId.val.fst.fst.single (amt E.root)
                    (by
                      grind [Scale.Starter.Stage.root])
                    le_rfl).sumElim
                this))).mono <|
        by exact diag_bound s rfl,
      by
      refine
        (Codec.Emits.mono
            (Codec.Emits.sumElim
                (Codec.Emits.sumElim (?_ : (A.data.coord.Emits _ _) s.recutFuel _)
                  ((once A.offsets) ?_ ?_)) <|
              Codec.Emits.sumElim (once E.offset ?_ sc) (Codec.Emits.zero (k := 0))))
          ?_
      let ⟨I, ⟨_, hI, ⟨r⟩⟩⟩ := A.data.ext_emits
      exact
        .intro I <| .intro _
          <| .intro hI
            ⟨{
                r with
                dst_easy i
                  j :=
                  r.dst_easy i j |>.weaken wd Set.subset_union_left le_rfl Set.subset_union_left
                amount_easy i
                  j :=
                  r.amount_easy i j |>.weaken wd Set.subset_union_left le_rfl
                    Set.subset_union_left }⟩
      rintro (_ | _ | _) <;>
          simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.offsets,
            Int.recutExtra] <;>
        (haveI := diag_hint s A.small.cap; exact diag_bound s rfl)
      simpa using!
        diag_bound s rfl
      rintro ⟨⟩ <;>
        simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.offset]
      exact diag_bound s rfl
      trans s.D
      apply Int.ofNat_le.mp
      simpa using E.C.limit.infer1
      exact diag_bound s rfl
      exact diag_bound s rfl⟩
theorem _root_.Recut.assemblyStep : Diagonal.HasCompression → PhaseB := by
  intro h
  let ⟨T, hT⟩ := h (10 ^ 1400) Recut.recutIndex 10000 <| by decide
  use T
  rintro s hs A small ⟨f⟩
  have ve (A : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter s) x :
    A.val x =
      ∑ᶠ p : { p // A.Allowed x p },
        2 ^ A.temperature p.val * ((∏ j : p.val, A.factor j.val :) : ℝ)
  have aux {t} (m : Multiset A.Row) (f : FnZ A.Row) (h : ∀ r, (f r).natAbs ≤ t) :
    (m.map f).sum.natAbs ≤ m.card * t
  apply Multiset.le_sum_of_subadditive _ le_rfl Int.natAbs_add_le _ |>.trans
  simpa using Multiset.sum_map_le_sum_map _ (f := Int.natAbs ∘ f) fun r _ => h r
  have load m : Function.diagonalLoad (A.publicSum m) ≤ Function.diagonalLoad (A.charges m) + 3
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicSum_eq,
    Diagonal.load_sum_elim]
  exact
    Nat.add_le_add_left (Subtype.val_injective.card_le_card_of_injective _ |>.trans <| by simp)
      _
  have agg (p : A.Profile) v : A.publicSum (p.jobsAggregate A.emit v) = A.net p
  simp [Finset.jobsAggregate]
  exact rfl.sum_congr fun j _ => (v j).property.2.2.2
  have auxLemma (p : A.Profile) (hd : Nat.Capsule.key.Distinct p) v :
    A.Valid x (p.jobsAggregate A.emit v) ↔ A.Allowed x p
  let m := p.jobsAggregate A.emit v
  have hm : A.Valid x m ↔ A.Admits x (A.publicSum m)
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Admits, Option.forall,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.publicExt,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.once, ite_apply,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.offsets, Int.recutExtra,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicThreshold,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicSum_eq, neg_le]
  exact ⟨fun h => ⟨h.charges, h.size, h.lo, h.hi⟩, fun ⟨c, s, l, h⟩ => ⟨s, l, h, c⟩⟩
  rw [agg] at hm
  use fun h => ⟨hd, ?_, hm.mp h⟩, fun h => hm.mpr h.admits
  let := Fintype.ofFinite A.Key
  have : ∑ k, Function.diagonalLoad (A.publicSum (A.group m k)) ≤ s.recutQuota
  suffices ∑ k, Function.diagonalLoad _ ≤ 3 * A.sparsity m from
    this.trans <| Nat.mul_le_mul_left.infer1 <| A.small.sparse x m h
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.sparsity,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    split
    rename_i e
    simp [e, Diagonal.load_zero]
    apply load.infer1 |>.trans
    grind [Function.diagonalLoad]
  let e : p ↪ A.Key := .mk _ hd
  have := Trans.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map e))) this
  rw [Finset.sum_map] at this
  have hread j : A.group m (e j) = A.emit .. := A.faithful.read hd ..
  simpa only [hread, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.emit,
    fun j => (v j).property.2.2.2, fun j => A.sorted_load (v j).property.1] using this
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.val
  rw [A.faithful.tally A.term _ (A.Allowed x) (fun _ => True)
        fun m h k hk => by
          let g := A.key.jobsFiber m k
          have hm : g.card ≤ s.recutBlock := A.small.group x m h k
          have h1 : 0 < Function.diagonalLoad (A.publicSum g)
          rw [Function.diagonalLoad, Nat.card_pos_iff]
          exact
            ⟨.intro
                ⟨.inr Option.none,
                  (by
                    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicSum_eq,
                      Int.recutExtra, g, hk])⟩,
              inferInstance⟩
          have : Function.diagonalLoad (A.publicSum g) ≤ s.packetLimit
          apply (load g).trans
          have h : Function.diagonalLoad (A.charges g) ≤ g.card * s.recutFuel
          apply
            (Multiset.le_sum_of_subadditive _ Diagonal.load_zero.le load_add_le <|
                g.map A.charge).trans
          simpa using
            Multiset.sum_map_le_sum_map (g := s.recutFuel) (f := Function.diagonalLoad ∘ A.charge)
              fun r _ => by
              let ⟨I, ⟨_, hI, ⟨r⟩⟩⟩ := A.data.charge_emits
              choose f hf using fun a : { a // A.charge .. ≠ 0 } => r.hit a.property
              apply Nat.card_le_card_of_injective f .. |>.trans
              simpa
              exact fun a b he => by grind
          haveI := diag_hint s hm; haveI := diag_hint s h; exact diag_bound s rfl
          have h3 : ∀ a, (A.publicSum g a).natAbs ≤ 2 ^ s.amountFuel
          rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicSum_eq]
          have : (A.exponent g).natAbs ≤ 2 ^ s.amountFuel
          apply (aux g A.exp A.data.exp_small).trans
          haveI := diag_hint s hm; exact diag_bound s rfl
          rintro (a | _ | _ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr, Int.recutExtra]
          rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.charges,
            Pi.multiset_sum_apply, Multiset.map_map]
          apply (aux g _ fun r => A.data.charge_emits.bound.infer2).trans
          haveI := diag_hint s hm; exact diag_bound s rfl
          simp
          haveI := diag_hint s hm; exact diag_bound s rfl
          simpa
          assumption
          let n : s.Index'
          exact ⟨Function.diagonalLoad (A.publicSum g) - 1, by omega⟩
          let := A.publicCodec.order
          let q := A.publicSum g
          let := Fintype.ofFinite A.Public
          let :=
            Fintype.orderIsoFinOfCardEq.infer1 <|
              Nat.card_eq_fintype_card.symm.trans h1.sub_add_cancel.symm
          let f i := ((this i).val, (⟨q (this i), h3.infer1⟩ : s.amountFuel.Signed))
          have hf : Function.Sorted f := ⟨(this · |>.property), this.strictMono⟩
          have e : f.sparseSummary = q
          funext a
          by_cases ha : q a ≠ 0
          let ⟨i, hi⟩ := this.surjective ⟨a, ha⟩
          simpa [f, hi] using hf.read i
          simp [Function.sparseSummary, Diagonal.postAt_apply]
          rw [not_ne_iff.mp ha]
          exact Finset.sum_eq_zero fun i _ => by
            have := hf.1 i
            grind
          let := A.data.row.option.order
          obtain ⟨v, hv, ev⟩ := g.exists_contents_eq (I := Fin _) (by simpa)
          use .mk k n f, rfl,
            ⟨v, hf, ⟨hv, fun r hr => Multiset.mem_filter.mp <| ev ▸ hr, ev ▸ e.symm⟩⟩, ev
        (fun _ this => this.distinct) <|
      by simpa using auxLemma]
  refine finsum_congr fun p => ?_
  let (j : A.Job) := Fintype.ofFinite <| A.State j
  simp only [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.factor,
    finsum_eq_sum_of_fintype, Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  exact (Fintype.sum_equiv <| Equiv.subtypeUnivEquiv fun _ => trivial) _ _ fun v => by
    rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.term,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.temperature, agg.infer2.symm,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicSum_eq, Finset.jobsAggregate,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.weights,
      Multiset.coe_mapAddMonoidHom.infer1.symm, map_sum, Multiset.prod_sum]
    rfl
  let B' : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter s := .mk A small f
  have ht := (B'.data.row.option.easyId (w := s.recutWidth) (k := 0)).isSome.test
  have hw :
    Signals.Digits s.recutWidth B'.data.row.option.src (s.recutFuel + 1) fun x =>
      x.elim 1 B'.weight
  intro j
  apply ht.bitBy_cases (l := s.recutFuel) (m := 0) ?_ ?_ |>.mono
  simp
  apply ((B'.data.weight_easy.comp Diagonal.get_present j).mono (by simp)).congr
  simp [Option.forall]
  apply (Int.digitsConst 1 j).congr
  simp
  have hm :
    B'.data.key.option.Easy s.recutWidth B'.data.row.option.src (s.recutFuel + 1)
      (Option.map B'.key)
  intro j
  apply ht.bitBy_cases (l := s.recutFuel) (m := 0) ?_ ?_ |>.mono
  simp
  apply ((B'.data.key_easy.some.comp Diagonal.get_present j).mono (by simp)).congr
  simp [Option.forall]
  apply (Codec.idx.const Option.none j).congr
  simp
  have he n : (B'.codec n).Easy s.recutWidth (B'.codec n).src 0 fun g => g := Codec.easyId.infer1
  have hp n i := (he n).fst.snd.apply i
  have hl n : (Codec.word _).Easy s.recutWidth (B'.codec n).src 0 (B'.lab n) := fun t =>
    ((he n).fst.fst.prod (hp n (n.recutTerminal.symm t).1)).patch _ (n.recutTerminal.symm t).2
  have hr n i := (he n).snd.apply i
  choose S sm value using fun n =>
    (by     apply
              (B'.data.key_fast.prod (.pi fun _ => B'.packet_fast) |>.prod
                  (.pi fun _ => B'.data.row_fast.option)).mono
            rw [Nat.card_fin <| OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutBlock s]
            haveI := diag_hint s (Scale.Index'.slots_card n); exact diag_bound s rfl :
            B'.codec n |>.Fast s.recutWidth <| s.B <| 10 ^ 1100).slab
        ((hl n).mono Nat.zero_le.infer1)
        (by
          unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.wt
          simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.weights,
            Recut.prod_contents]
          let localVal' := B'.codec n
          refine
            (Nat.Test.digitsIte
                    (by
                      let := s.B <| 10 ^ 980
                      have hLocal :
                        Nat.Test s.recutWidth localVal'.src this fun g => B'.Sorted <| B'.job n g
                      refine
                        ((Nat.Test.all fun i =>
                                    (hp n i |>.snd.eq_const ⟨0, Nat.zero_le.infer1⟩).not).and
                                (Nat.Test.all fun i =>
                                  Nat.Test.all fun j =>
                                    (Nat.Test.const (k := 0) <| i < j).imp <|
                                      hp n i |>.fst.order_lt (hp n j).fst)).mono
                            ?_ |>.congr
                          fun g => ?_
                      rw [Codec.len_signed]
                      haveI := diag_hint s (Scale.Index'.slots_card n)
                      haveI := diag_hint s B'.public_fast.len_le; exact diag_bound s rfl
                      simp [Subtype.ext_iff]
                      rfl
                      have hLocal' :
                        Nat.Test s.recutWidth localVal'.src this fun g => B'.Pure g.1.1 g.2
                      refine
                        (Nat.Test.all fun i =>
                                (hr n i).isSome.test.imp <|
                                  (hm.comp (hr n i)).eq (he n).fst.fst.some).mono
                            ?_ |>.congr
                          fun g => ?_
                      simp
                      haveI := diag_hint s B'.data.row_fast.len_le
                      haveI := diag_hint s B'.data.key_fast.len_le; exact diag_bound s rfl
                      simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Pure,
                        Function.contents]
                      rw [forall_comm]
                      exact forall_congr' fun i => by cases g.2 i <;> simp
                      have hLocal'' :
                        B'.publicCodec.Emits s.recutWidth localVal'.src this fun g =>
                          B'.publicSum <| Function.contents g.2
                      simp_rw [Recut.total_contents]
                      have hb :
                        B'.publicCodec.Emits s.recutWidth B'.data.row.option.src
                          (s.B (10 ^ 260) + 1) fun x => x.elim 0 B'.publicRow
                      apply ht.emitsBy_cases (l := s.B (10 ^ 260)) (m := 0) .. |>.mono
                      simp
                      apply
                        (((B'.data.charge_emits.sumElim <|
                                    LE.le.emits_extra 1 Nat.one_le_two_pow B'.data.exp_easy
                                      B'.data.exp_small).comp
                                Diagonal.get_present).mono <|
                            by
                            simp
                            exact diag_bound s rfl).congr
                      rintro ⟨_ | x, h⟩ _
                      tauto
                      rfl
                      apply Codec.Emits.zero.congr
                      simp
                      apply (Codec.Emits.sum fun i => hb.comp <| hr n i).mono
                      simp
                      exact diag_bound s rfl
                      have hLocal''' :
                        Nat.Test s.recutWidth localVal'.src this fun g => B'.Ordered g.2
                      apply
                        (Nat.Test.all fun i =>
                            Nat.Test.all fun j =>
                              Nat.Test.const (k := 0) _ |>.imp
                                ((hr n i).order_le (hr n j))).mono
                      simp
                      haveI := diag_hint s B'.data.row_fast.len_le; exact diag_bound s rfl
                      have hn :
                        B'.publicCodec.Emits s.recutWidth localVal'.src this fun g =>
                          -B'.summary (B'.job n g)
                      refine
                        ((Codec.Emits.sum fun i =>
                                  (Codec.Easy.single ((hp n i).fst.mono Nat.zero_le.infer1))
                                      ((Codec.easy_signed_iff.mp (hp n i).snd).neg s.amountFuel
                                        (by grind))
                                    ?_ ?_).mono
                              ?_).congr
                          fun g a => ?_
                      intro g
                      simp
                      exact
                        g.1.2.infer1.2.property.trans <|
                          Nat.pow_le_pow_right (by decide) (by grind)
                      grind
                      rw [Nat.card_eq_fintype_card.symm]
                      haveI := diag_hint s (Scale.Index'.slots_card n)
                      exact diag_bound s rfl
                      simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.summary,
                        Function.sparseSummary, Diagonal.postAt_apply,
                        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.job,
                        ← Finset.sum_neg_distrib]
                      congr with i
                      grind
                      apply
                        (hLocal.and
                            (hLocal'''.and
                              (hLocal'.and
                                (((hLocal''.add hn).mono (k' := s.B <| 10 ^ 990) <| by
                                      exact diag_bound s rfl).test_zero.congr
                                  fun _ => sub_eq_zero)))).mono
                      haveI := diag_hint s B'.public_fast.len_le; exact diag_bound s rfl :
                      Nat.Test s.recutWidth localVal'.src (s.B
                          <| 10 ^ 1000) fun g => B'.Pass.infer2)
                    (Finset.prod_sign _ (fun i _ => hw.comp <| hr n i) ?_) <|
                  Int.digitsConst (k := 0) 0).mono
              ?_
          intro i _ g
          cases g.2 i with
          | none
          | some r => simpa [← Int.ofNat_le] using B'.weight_bound r
          simp
          exact diag_bound s rfl) <|
      B'.wt_bound n
  obtain ⟨C⟩ :=
    hT s hs S Recut.terminals_pos
      fun n => (sm n).mono (by haveI := diag_hint s n.isLt; exact diag_bound s rfl) <|
        by exact diag_bound s rfl
  have spec j : (S j.index).value (B'.bits j) = B'.factor j
  apply value.infer2.trans
  let := Fintype.ofFinite <| B'.Field j.index
  let := Fintype.ofFinite B'.Vec
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem (j.key, j.packets) Finset.mem_univ.infer1]
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.lab,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.job,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.wt]
  exact OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.sum_mask.infer3
  refine fun _ _ h => Finset.sum_eq_zero fun v _ => ite_eq_right fun e => ?_
  change B'.bits ⟨_, j.index, _⟩ = _ at e
  have read i :=
    Eq.patch_injective.infer1
      (funext fun b => by
        simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.bits,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.word] using
          e.congrFun (j.index.recutTerminal (i, b)))
  have := read 0
  exact h <| Prod.ext (by grind) (by grind)
  let E : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage B' :=
    .mk S spec C
  refine ⟨E.output, (diag_bound s rfl : s.recutVolume * s.B 1 ≤ _), E.fast, fun x => ?_⟩
  rw [E.value_eq]
  let := Fintype.ofFinite B'.Job
  rw [Nat.diagonalErr_two, ve B',
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Stage.value,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine
    Real.Near.sum_budget (k := s.recutVolume) (n := s.recutVolume * s.B 1) ?_
        (by
          rw [Finset.card_univ, Nat.card_eq_fintype_card.symm]
          have auxLemma {C} {c : Codec C} {w k} (h : c.Fast w k) :
            Nat.card C ≤ 2 ^ k
          have := c.encNat.injective.card_le_card_of_injective _
          simp at this
          exact this.trans <| h.len_le.pow_le_pow_right (by decide)
          let R := B'.Key × s.packetLimit.Fin × s.packetLimit.Fin × B'.Packet
          let code (p : B'.Profile) : Multiset R :=
            ∑ j : p, ∑ i, {(j.val.key, j.val.index, i.castLE j.val.index.isLt, j.val.packets i)}
          have sub (p q : { p // B'.Allowed x p }) (he : code p = code q) :
            p.val ⊆ q.val
          rintro ⟨k, n, v⟩ hp
          have mem i : (k, n, i.castLE n.isLt, v i) ∈ code q
          rw [he.symm]
          simp [code, -Subtype.exists, -Prod.mk.injEq]
          exact ⟨.mk _ hp, i, rfl⟩
          simp [code, -Subtype.exists] at mem
          let ⟨⟨⟨l, m, w⟩, hq⟩, d, e⟩ := mem 0
          cases d
          cases e.1
          have eq i : v i = w i
          let ⟨j, a, e⟩ := mem i
          have := q.property.distinct a.symm
          subst j
          simpa using e.2
          rwa [funext eq]
          let tgt := { m : Multiset R // m.card ≤ s.recutQuota }
          let : Finite tgt := s.recutQuota.finite_of_cardBound fun _ h => h
          let enc (p : { p // B'.Allowed x p }) : tgt
          exact ⟨code p.val, by simpa [code, Finset.capsuleVolume] using p.property.volume⟩
          apply
            (Nat.card_le_card_of_injective enc fun p q e =>
                Subtype.ext <|
                  Finset.Subset.antisymm (sub p q (congrArg Subtype.val e)) <|
                    sub q p (congrArg Subtype.val e.symm)).trans
          apply
            Nat.card_le_card_of_injective _
                (Multiset.encoderOfCardBound s.recutQuota fun _ h => h).injective |>.trans
          let := Fintype.ofFinite B'.Key
          let := Fintype.ofFinite B'.Packet
          simp [R]
          simp only [Nat.card_eq_fintype_card.symm]
          haveI := diag_hint s (auxLemma B'.data.key_fast)
          haveI := diag_hint s (auxLemma B'.packet_fast); exact diag_bound s rfl) <|
      by exact diag_bound s rfl
  intro p _
  simp_rw [E.spec.infer1.symm]
  exact
    (E.C.near _ (B'.sum_terminals p.property) _ _
        (by
          simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.temperature,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.hot,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.publicExt,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.once, ite_apply,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.offsets, Int.recutExtra,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicThreshold] using
            p.property.admits (.inr (Option.some Bool.true)))).1
