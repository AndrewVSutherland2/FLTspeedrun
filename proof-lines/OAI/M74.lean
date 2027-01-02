-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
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
variable {S K R₁ M}
noncomputable section
  -- Revised for ShortFLT9, adapted from OpenAI.
abbrev _root_.Nat.Level Q b :=
  { S : Nat.FockState Q // S.val.card = b }
def _root_.Function.flipWire {X R K} (U : X × R × R → K) :=
  U ∘ Prod.map id Prod.swap
open Classical
variable [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : W.Price v)
  [Finite R₁] {X} [Finite X]
variable (L : Layout ..)
lemma _root_.Function.Price.Joint.val_flipWire a b (V : X × _ → K) :
    p.val (L.prod (Layout.wire a b R₁)) V.flipWire =
      p.val (L.prod (Layout.wire b a R₁)) V :=
  p.val_equiv (Equiv.prodCongr Equiv.refl.infer1 (Equiv.prodComm ..)) fun _ => by simp_all
    fun _ => rfl
variable [DecidableEq S]
lemma _root_.Function.Price.move_wire (V : X × _ → K) a b x z :
    p.real (L.prod (Layout.wire a b R₁)) V ≤
      p.real (L.prod (Layout.wire x z R₁)) V +
        (W { a, x } + W { z, b }) * Real.log (Nat.card R₁) := by
  have h x z b V :
    p.real (L.prod (Layout.wire x b R₁)) V - p.real (L.prod (Layout.wire x z R₁)) V ≤
      _
  have hc c :
    L.prod (Layout.wire x c R₁) =
      ((Layout.atom c R₁).prod (L.prod _)).comap
        (Equiv.prodAssoc.infer3.symm.trans Equiv.prodComm.infer2)
  ext
  exact and_assoc.symm.trans and_comm
  simpa [hc, p.real_on_comap] using (le_abs_self _).trans (p.move_leg_left ..)
  have := h b x a V.flipWire
  have := h x z b
  grind [AbsoluteValue.FlexPrice.real, Function.Price.Joint.val_flipWire, Finset.pair_comm]
def _root_.Layout.jointPlaced (L : Layout _ X) (z : M → S) :=
  L.map <| Sum.elim id z
end
variable [DecidableEq M] [Field K] [Finite R₁] {W} {v : AbsoluteValue K ℝ}
  (p : Function.Price W v)
theorem _root_.Function.Price.real_between (L : Layout ..) (T : R₁ → K) (a b z : S → M)
    {t} :
    t ∈ Set.Icc 0 1 →
      (∀ i ∈ L.supp,
          W {a i, z i} = t * W {a i, b i} ∧ W {z i, b i} = (1 - t) * W {a i, b i}) →
        p.real (L.map z) T ≤
          (1 - t) * p.real (L.map a) T + t * p.real (L.map b) T := by
  classical
  let Billable (f : FnR <| S → M) :=
    ∃ (R₁ : Type) (_ : Finite R₁) (L : Layout ..) (T : R₁ → K) (k r : ℝ),
      0 < k ∧ ∀ z, p.val (L.jointPlaced z) T = ↑(k * f z + r)
  have splits {f} (hb : Billable f) i a b z₀ c {ε} (hε : 0 < ε) :
    let Slopes a b c :=
      ∃ g,
        Billable g ∧
          f z₀ ≤ g z₀ + ε ∧
            ∀ z t,
                t ≤ 1 →
                  W {a, z i} = t * W { a, b } ∧ W {z i, b} = (1 - t) * W { a, b } →
                    g z ≤ f z ∧ g z ≤ f (Function.update z i b) + (1 - t) * c
    Slopes a b c ∨ Slopes b a (-c)
  intro Slopes
  let ⟨R₁, _, ⟨L, T, ⟨k, ⟨r, hk, hf⟩⟩⟩⟩ := hb
  cases isEmpty_or_nonempty R₁
  cases WithBot.coe_ne_bot <| (hf z₀).symm.trans (p.val_eq_bot.mpr <| Subsingleton.elim.infer2)
  let s := Insert.insert a (Insert.insert b (L.jointPlaced z₀).finite_supp.toFinset)
  have ha : a ∈ s ∧ b ∈ s := by grind
  have := p.width_nonneg s <| .intro a ha.1
  let ⟨n, hn⟩ := exists_nat_gt <| W s * Real.log 2 / (k * ε)
  let ⟨A, Y, ⟨_, _, ⟨_, L', ⟨e, ⟨_, hi, hL⟩⟩⟩⟩⟩ := (L.pow n).exists_split (.inr i)
  let BB z := (Layout.atom (z i) A).prod (L'.jointPlaced z)
  have he z : (L.jointPlaced z).pow n = (BB z).comap e
  simp [BB, Layout.jointPlaced, ← Layout.map_pi, hL]
  cases nonempty_fintype A
  have hk := mul_pos (hn.lt_of_le_of_lt (by positivity)) hk
  rw [div_lt_iff₀ (by positivity), mul_assoc.infer3.symm] at hn
  let T := n.tpow T ∘ e.symm
  let k := n * k
  let r := n * r
  have hf z : p.val (BB z) T = ↑(k * f z + r)
  rw [← p.val_comap.infer2 e, he.infer1.symm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id,
    p.val_tpow, hf, WithBot.coe_nsmul.infer2.symm, nsmul_eq_mul, mul_add, mul_assoc]
  have hs : (BB z₀).supp ⊆ s
  rw [Layout.supp_comap.infer2.symm, he.infer1.symm]
  exact fun x hx => by simp [s, Layout.jointPlaced.infer2 |>.supp_pow n hx]
  unfold BB at hf hs
  have hT := fun h => WithBot.coe_ne_bot <| (hf z₀).symm.trans (p.val_eq_bot.mpr h)
  have hr z : p.real _ T = k * f z + r
  rw [WithBot.coe_eq_coe.symm, ← p.val_eq_real _ hT, hf]
  have heq z b : L'.jointPlaced (Function.update z i b) = L'.jointPlaced z
  apply L'.map_congr
  rintro (x | j) hj
  rfl
  grind
  let Q := Fintype.card A
  let e := Fintype.equivFin A
  have : Nonempty Q.FockState := ⟨∅, by simp⟩
  let ⟨o, hm⟩ :=
    Finite.exists_max fun x : Q.FockState =>
      W { a, b } * Real.log (Nat.card (Q.Level x.val.card)) - k * c * x.val.card
  let R := Q.Level o.val.card
  have : Nonempty R := ⟨o, rfl⟩
  let c₁ i (s : R) (x : { x : Q.FockState // x.val.card + 1 = o.val.card }) :=
    Fin.creation K (e i) s.val x.val
  let U {B : Type} [Fintype B] (f : A → R → B → K) := fun ((i, y), s, t) =>
    ∑ j, T (j, y) * ∑ x, f i s x * f j t x
  let c₂ i (s : R) (x : Q.Level (o.val.card + 1)) := Fin.creation K (e i) x.val s.val
  have he : U c₂ + (U c₁).flipWire = T.tensorTmul (wire R K) := by
    funext ⟨.mk i y, s, t⟩
    have aux j :
      ∑ x, c₂ i s x * c₂ j t x + ∑ x, c₁ i t x * c₁ j s x = if j = i ∧ s = t then 1 else 0 := by
      have := congrArg (· t.val s.val) <| Fin.annihilation_mul_creation K (e j) (e i)
      erw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at this
      refine Eq.trans (congrArg₂ _ ?_ ?_) (this.trans ?_)
      iterate 2

        refine
          Fintype.sum_of_injective.infer1 Subtype.val_injective _ _ (fun x hx => ?_) fun _ => ?_
        · simp at hx
          grind [SpectralBooks.Fermion.creation_apply, Nat.FockState.erase]
        ·
          first
          | rfl
          | apply mul_comm
      by_cases he : i = j <;> simp [he, Matrix.one_apply, Subtype.val_inj, eq_comm]
    simp [Function.flipWire, U, ← Finset.sum_add_distrib, ← mul_add, aux, wire, ite_and]
  have hv i x (y : Q.FockState) : v (Fin.creation K i x y) ≤ 1
  simp [SpectralBooks.Fermion.creation_apply]
  split_ifs <;> simp [Finset.wedgeSign]
  have h₁ :=
    p.val_add_le (by exact .intro a ha)
      (Trans.trans Layout.supp_prod.infer2
        (hs.union_subset <|
          Trans.trans Layout.supp_prod.infer2
            (Set.union_subset
                (Trans.trans Layout.supp_atom.infer2 (Set.singleton_subset_iff.mpr ha.1)) <|
              Trans.trans Layout.supp_atom.infer2 (Set.singleton_subset_iff.mpr ha.2))))
      (U c₂) (U c₁).flipWire
  rw [he, p.val_tmul, hf, p.val_wire, Function.Price.Joint.val_flipWire,
    WithBot.coe_add.infer2.symm, max_add_add_right.infer3.symm, le_max_iff] at h₁
  have aux a b c {B : Type} [Fintype B] (f₁ : A → R → B → K)
    (hf₁ : ∀ i s k, v (f₁ i s k) ≤ 1)
    (hB : B → W { a, b } * (Real.log (Nat.card B) - Real.log (Nat.card R)) ≤ k * c)
    (he :
      ↑(k * f z₀ + r + W { a, b } * Real.log (Nat.card R)) ≤
        p.val ((BB z₀).prod (Layout.wire a b R)) (U f₁) + ↑(W s * Real.log 2)) :
    Slopes a b c := by
    have hU := fun h =>
      WithBot.bot_lt_coe.infer1.not_ge <|
        he.trans_eq <| WithBot.add_eq_bot.mpr <| .inl <| p.val_eq_bot.mpr h
    cases isEmpty_or_nonempty B
    cases hU <| by simp [funext_iff, U]
    let := r + W { a, b } * Real.log (Nat.card R)
    let g z := (p.real ((BB z).prod (Layout.wire a b R)) (U f₁) - this) / k
    have hg z : p.real .. = k * g z + this :=
      sub_eq_iff_eq_add.mp hk.ne'.mul_div_cancel₀.infer1.symm
    refine .intro g <| .intro ?_ <| .intro ?_ ?_
    refine
      .intro _ <| .intro inferInstance
        <| .intro (Layout.atom (.inr i) A |>.prod L' |>.prod <| Layout.wire (.inl a) (.inl b) R)
            <| .intro (U f₁)
          ⟨k, this, .intro hk fun z => ?_⟩
    simp only [Layout.jointPlaced, Layout.map_prod, Layout.map_atom]
    exact p.val_eq_real _ hU ▸ congrArg _ (hg z)
    simp only [p.val_eq_real _ hU, WithBot.coe_add.infer2.symm, WithBot.coe_le_coe] at he
    apply hk.mul_le_mul_iff_right₀.mp
    linarith [hg z₀]
    intro z t ht hbt
    have key y :
      p.real (((Layout.atom ..).prod (L'.jointPlaced z)).prod (Layout.wire ..)) (U f₁) ≤
        p.real (Layout.atom .. |>.prod (L'.jointPlaced z)) T +
            W .. * Real.log (Nat.card B) +
          (W {a, z i} + W { y, b }) * Real.log ..
    refine Trans.trans (Function.Price.move_wire ..) (add_le_add ?_ le_rfl)
    rw [WithBot.coe_le_coe.symm, WithBot.coe_add, ← p.val_eq_real _ hU, ← p.val_eq_real _ hT,
      ← p.val_wire, ← p.val_tmul]
    refine
      p.val_le_of_pull_contract ((Layout.atom ..).prod _) (fun q => ((q.2.1, q.1.1.2), q.2.2))
        (fun q => f₁ q.1.1.1 q.1.2.1 q.2.2.1 * f₁ q.2.1 q.1.2.2 q.2.2.2)
        (fun _ => fun _ _ => fun h => .intro ⟨h.2.1, h.1.1.2⟩ h.2.2)
        (Layout.Pure.mul (Layout.At.pure (s := z i) ?_) (Layout.At.pure (s := y) ?_)) ?_ ?_
    intro q q' e
    dsimp
    rw [e.1.1.1 rfl, e.1.2.1 rfl, e.2.2.1 rfl]
    intro q q' e
    dsimp
    rw [e.2.1 rfl, e.1.2.2 rfl, e.2.2.2 rfl]
    exact fun _ => by simpa using (mul_le_of_le_one_left (v.nonneg _) (hf₁ ..)).trans (hf₁ ..)
    simp [U, Fintype.sum_prod_type, wire, Finset.mul_sum]
    have h := key (z i)
    have := key b
    rw [Finset.pair_eq_singleton, p.width_singleton, hbt.1, hbt.2] at h this
    have := hr (Function.update z i b)
    simp [heq] at this
    rw [hr] at h
    constructor <;> apply hk.mul_le_mul_iff_right₀.mp <;>
      linarith [hg z, (hB Classical.ofNonempty).mul_le_mul_of_nonneg_left (sub_nonneg.mpr ht)]
  refine h₁.imp (aux a b c c₂ (fun _ => fun _ _ => hv ..) ?_) ?_
  · intro x
    have := hm x.1
    push_cast [x.2] at this ⊢
    linarith
  rw [Finset.pair_comm a]
  refine aux b a (-c) c₁ (fun _ => fun _ _ => hv ..) fun x => ?_
  have := hm x.1
  push_cast [Finset.pair_comm b, ← x.2, R] at this ⊢
  linarith
  intro ht h
  by_cases hT : T = 0
  simp_all
  let modify x := L.supp.piecewise x z
  have he x : L.map (modify x) = L.map x := L.map_congr (L.supp.piecewise_eqOn x z)
  rw [← he a, ← he b]
  have joint (s : Finset S) {x y z f} :
    (∀ i, W {x i, z i} = t * W {x i, y i} ∧ W {z i, y i} = (1 - t) * W {x i, y i}) →
      (∀ i ∉ s, x i = z i ∧ y i = z i) → Billable f → f z ≤ (1 - t) * f x + t * f y :=
          fun hz hstatic hf => by
        induction s using Finset.induction_on generalizing x y z f
        simp [← funext_iff, forall_and] at hstatic
        grind
        rename_i i _ _ ih
        let := 1 - t
        let u := (this * t * (1 / 2) ^ ·)
        let localVal := Function.update y i <| x i
        let localVal' := Function.update x i <| y i
        let avg := fun r (f : FnR _) =>
          (this - r) * f x + (t - r) * f y + r * (f localVal + f localVal')
        suffices h : ∀ n, f z ≤ avg .. by
          simpa [avg] using
            ge_of_tendsto'
              (((by fun_prop) : Continuous fun r => avg (this * t * r) f).continuousAt.tendsto.comp
                (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) one_half_lt_one))
              h
        have ht' := sub_nonneg.mpr ht.2
        have ht₀ := ht.1
        intro n
        induction n generalizing f <;> apply le_of_forall_pos_le_add <;> intro ε hε
        · have rest a :
            f (Function.update z i a) ≤
              this * f (Function.update x i a) + t * f (Function.update y i a)
          apply (ih _ _) hf <;> grind [p.width_singleton]
          have :=
            add_le_add ((rest (x i)).mul_le_mul_of_nonneg_left ht')
              ((rest (y i)).mul_le_mul_of_nonneg_left ht₀)
          simp at this
          obtain ⟨g, _, h, hp⟩ | ⟨g, _, h, hp⟩ :=
            splits hf i (x i) (y i) z (f (Function.update z i (x i)) - f (Function.update z i
                (y i)))
              hε
          grind
          linarith [hp z _ (ht.1.sub_le_self _) <| by simp_all [Finset.pair_comm]]
        · rename_i n hn
          have : u n ≤ this * t :=
            mul_le_of_le_one_right (mul_nonneg ht' ht₀) <| pow_le_one₀ (by norm_num) (by norm_num)
          obtain ⟨g, hg, h, hp⟩ | ⟨g, hg, h, hp⟩ :=
              splits hf i (x i) (y i) z ((f x - f localVal' + f localVal - f y) / 2) hε <;>
            · have h₀ z := hp z 0 (by simp)
              have h₁ z := hp z 1 (by simp)
              let ⟨hp, hq, hc⟩ :
                g x ≤ f x ∧
                  g y ≤ f y ∧ g localVal + g localVal'
                    ≤ (f x + f y + f localVal + f localVal') / 2 := by
                grind [Finset.pair_eq_singleton, p.width_singleton, Function.update_idem,
                  Function.update_eq_self]
              simp only [avg, pow_succ]
              linarith [hn hg,
                hp.mul_le_mul_of_nonneg_left
                  (sub_nonneg.mpr (this.trans (ht'.mul_le_of_le_one_right ht.2))),
                hq.mul_le_mul_of_nonneg_left (by linarith [sq_nonneg t] : 0 ≤ t - u n),
                hc.mul_le_mul_of_nonneg_left ((by positivity) : 0 ≤ u n)]
  refine
    joint L.finite_supp.toFinset ?_ ?_ <|
      by
      use R₁, inferInstance, L.map Sum.inr, T, 1, 0, one_pos
      intro
      simpa [Layout.jointPlaced, ← Layout.map_comp] using p.val_eq_real _ hT
  grind [Set.piecewise, Finset.pair_eq_singleton, p.width_singleton]
  simp +contextual [modify]
