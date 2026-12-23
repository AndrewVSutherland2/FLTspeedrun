import OAI.NumberTheory.Transcendence.Tensor.Flat.Profile
-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Extraction
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Energy

/-! # Wire geometry from prices with the trivial absolute value

The shifted crossing decomposes a pair of wires as two cuts. To price
a cut, first place both pairs of endpoints at the two cut locations,
where the price is bounded by the cost of the connecting wire. Move the
endpoints back using the general movement estimate for prices.

Joint convexity for wire distances is the two-site case of the same
placement theorem used for arbitrary tensors. Both arguments work over
any field, since the spectral crossing identity has integral coefficients.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Filter Topology
variable {«K»} [Field «K»]
abbrev «W» «K» «X» [Field «K»] := wire «X» «K»
abbrev wl {«S» } := @Layout.wire «S»
abbrev Quad («X» Y : Type) := («X» × «X») × Y × Y
def rev {«X» Y } (q : Quad «X» Y) : Quad «X» Y := (q.1, q.2.swap)

variable {«X» Y «R» R'}
structure Cut («K» «X» Y «R» : Type) where
  left : «X» → Y → «R» → «K»
  right : «X» → Y → «R» → «K»

section
variable [Fintype «R»]
def Cut.eval (f : Cut «K» «X» Y «R») (q : Quad ..)  :=
  S r f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r
def Works [Fintype R'] (f : Cut «K» «X» Y «R») (g : Cut «K» «X» Y R') :=
  tmul G «W» «K» «X» G «W» «K» Y = f.eval + g.eval ∘ rev
end

/-! ## The shifted decomposition -/

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
/-- Predicate on dimension rates and scale, with all the types existential. -/
def CutSizes «K» [Field «K»] x y r r' (n : ℕ) :=
  ∃ («X» Y «R» R' : Type) (_ : Fintype «X») (_ : Fintype Y) (_ : Fintype «R») (_ : Fintype R')
    (f : Cut «K» «X» Y «R») (g : Cut «K» «X» Y R'),
    bits «X» = x * n ∧ bits Y = y * n ∧ bits «R» = r * n ∧ bits R' = r' * n ∧ Works f g

theorem shifted «K» [Field «K»] t «u» δ: OVal t → OVal «u» → -(t^2 + «u»^2) < δ → δ < t^2 + «u»^2 →
    ∃ x y r r' ,
      Tendsto x atTop F 𝓝 t ∧ Tendsto y atTop F 𝓝 «u» ∧
      Tendsto r atTop w 𝓝 Real.sqrt (t^2 + «u»^2 + δ) ∧
      Tendsto r' atTop w 𝓝 Real.sqrt (t^2 + «u»^2 - δ) ∧
      tail n atTop CutSizes «K» F x n F y n F r n F r' n n := by
  intro ht hu hl hr
  obtain ⟨H,«E»,s, _, hx,hy,hp,hm⟩ := exists_scaled_dimensions t «u» δ ht hu hl hr
  refine ⟨_,_,_,_, hx,hy,hp,hm, J⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨«B»,hB⟩ := pairing_left_inverse _
  obtain ⟨«F»,hF⟩:= exists_integral_factors w coefficientIdentity_of_truncated
      truncatedIdentity_of_laurent (by
        have auxLemma' i b : wordWeight G fieldWord b i = weight i
        simp  [wordWeight, fieldWord]
        change X Multiset.map _ (i.sort _ : Multiset ℕ) sum = _
        simp
        rfl
        have auxLemma I «J»  : J.card = I.card → fullContractions
          (μ f g kernelNumerator f.2 g.2)
            G fieldWord false I G fieldWord true «J» = pairing I «J»
        have auxLemma («S» : Finset ℕ) {n } (h : S.card = n) :
          S.sort .. = List.ofFn F S.orderEmbOfFin h
        apply List.ext_getElem <;> simp [h, Finset.orderEmbOfFin_apply]
        intro h
        rw [fieldWord, fieldWord, auxLemma .., auxLemma ..,
          List.map_ofFn, List.map_ofFn, fullContractions_eq_det]
        let  :=
          Matrix.of μ i j (I.orderEmbOfFin rfl i + J.orderEmbOfFin h j |>.choose
            <| I.orderEmbOfFin rfl i : ℤ)
        let v i  := (-1) ^ I.orderEmbOfFin rfl i
        change _ * (Matrix.of μ i j v i * this ..).det = _
        rw [Matrix.det_mul_column, pairing, stateMinor, dite_eq_left h, pairingSign, pow_add,
          Finset.prod_pow_eq_pow_sum, (by
          conv_rhs => rw [← I.map_orderEmbOfFin_univ rfl]
          rw [Finset.sum_map]; rfl : S i I.orderEmbOfFin rfl i = fee i  I i), mul_assoc]
        intro i j a b hi hij _ s
        have htag x c : Local f G fieldWord c x f.1 = c
        intro f hf
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
        rfl
        filter_upwards [eventually_all.mpr
          fun «p» : Matching .. =>
            p.eventually_clear_term (by
          rw [auxLemma', auxLemma']
          exact_mod_cast two_mul_order_add hi hij) G htag i false G htag j true ..] with N hN
        intro α β ha hb
        rw [(by
          let l := fieldWord false i
          let r := fieldWord true j
          let n := normal F LaurentPolynomial ℤ F creationField N <| annihilationField N
          have := congrArg (· α β) <| P wickSum_reverse _
            F annihilationField_creationField N F creationField_anticommute N l r
          simp  [ show l.length = i.card by simp [l, fieldWord],
            show r.length = j.card by simp [r, fieldWord]] at this
          change (n l * n r) α β - _ * (n r * n l) α β = _
          rw [← this, finite_normal_mul_normal ..]
          simp  [wickSum, Matrix.sum_apply,  normal_matrix_apply, sub_mul, l, r] : (fieldMatrix N
              false i
                 * fieldMatrix N true j) α β -
              (-1) ^ M i.card j.card *
                (fieldMatrix N true j * fieldMatrix N false i) α β =
            ∑ «p» : Matching G fieldWord false i <| fieldWord true j,
              (p.weight F contractionPolynomial N - p.weight μ x y -contractionPolynomial N y x) *
                mixedNormal p.residual α.val β.val), ← auxLemma i j hij.symm]
        simp only [ha, hb, fullContractions, Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub,
          AddMonoidAlgebra.coeff_sum, 
            Finsupp.finsetSum_apply]
        exact Finset.sum_congr rfl μ «p» _ hN «p»)
    (names i j hij by simp [pairing, stateMinor, Ne.symm hij]) F H n F «E» n F s n «B» hB
  refine ⟨_,_,_,_, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨names i a «k» F.plusLeft i a «k», names j b «k» F.plusRight j b «k»⟩,
    ⟨names i a «k» F.minusLeft i a «k», names j b «k» F.minusRight j b «k»⟩,
    J, J, J, J, J⟩
  all_goals try rw [bits_eq, div_mul_cancel₀ _ (by positivity)]
  simp
  · rw [card_channel, Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · funext ⟨mk i j,a,b⟩
    by_cases he : a = b <;> by_cases he' : i = j <;>
      simpa [«W», wire, Cut.eval, rev, Factors.entry,  he'] using
        congrArg (Int.cast : ℤ → «K») (hF i j a b).symm

theorem nonempty_of_bits_eq {x } {n : ℕ} : OVal n → OVal x → bits «X» = x * n → Nonempty «X» := by
  intro hn hx he
  by_contra!
  rw [bits_subsingleton] at he
  exact (mul_pos hx <| by positivity).ne he

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {«S»} [DecidableEq «S»] {Ω : Finset «S» → ℝ} («P» : Price Ω F trivAV «K»)
def cost (Ω : Finset «S» → ℝ) x y z «w» «p» p' t «u» v :=
  t * (Ω {x,«p»} + Ω {y,p'}) + «u» * (Ω {z,«p»} + Ω {«w»,p'}) + v * Ω {«p»,p'}

include «P»
/-- The two local maps of a cut are free at their respective endpoints. -/
lemma cut [Fintype «X»] [Fintype Y] [Fintype «R»] [Nonempty «R»]
    (f: Cut «K» «X» Y «R») x y z «w» «p» p' :
    P.val (wl x y «X» K prod wl z «w» Y) f.eval ≤
      ↑(cost Ω x y z «w» «p» p' F bits «X» F bits Y F bits «R» * Real.log 2) := by
  classical
  by_cases hf : f.eval = 0
  simp_all
  let := wl «p» p' Y
  have col : P.val (wl .. K prod this) f.eval ≤ P.val W wl «p» p' «R» G «W» «K» «R»
  refine P.mono_kernel
    (f := ν t f.left t.2.1.1 t.2.2.1 t.1.1 * f.right t.2.1.2 t.2.2.2 t.1.2)
    (Layout.Pure.mul (Layout.At.pure (s := «p») J) <| Layout.At.pure (s := p') J)
    (k trivAV_le_one _) J
  intro a b h; dsimp
  rw [h.2.1.1 rfl, h.2.2.1 rfl, h.1.1 rfl]
  intro a b h; dsimp
  rw [h.2.1.2 rfl, h.2.2.2 rfl, h.1.2 rfl]
  simp [Fintype.sum_prod_type, Cut.eval,  wire]
  have swap a b :
      P.real (this K prod wl a b «X») (f.eval ∘ Prod.swap) =
        P.real (wl a b «X» K prod this) f.eval
  unfold FlexPrice.real
  congr 1
  apply P.val_equiv <| Equiv.prodComm ..
  intro
  simp_all
  simp
  have hX := Price.Joint.move_wire «P» this (f.eval ∘ Prod.swap) x y «p» p'
  have := Price.Joint.move_wire «P» W wl x y «X» f.eval z «w» «p» p'
  rw [P.val_eq_real _ hf, P.val_wire, WithBot.coe_le_coe, ← Flat.bits_log] at col
  rw [swap, swap, Finset.pair_comm p' y, ← Flat.bits_log] at hX
  rw [Finset.pair_comm p' «w», ← Flat.bits_log] at this
  rw [P.val_eq_real _ hf, WithBot.coe_le_coe, cost]
  linarith

lemma real_wire a b : P.real W wl a b Bool G «W» «K» Bool = Ω {a,b} * Real.log 2 := by
  simp [FlexPrice.real,  P.val_wire]

/-- The width on pairs obeys the wire laws. -/
theorem price_laws : WireLaws μ a b Ω {a,b} where
  self := ν x by simpa using P.width_singleton x
  comm := μ x y congrArg Ω <| Finset.pair_comm ..
  triangle := by
    intro a b c
    have := (abs_sub_le_iff.mp <| P.move_leg_left G .atom c Bool G «W» «K» Bool a b).1
    rw [real_wire, real_wire, ← Flat.bits_log, bits_bool] at this
    apply le_of_mul_le_mul_right _ Flat.log_two
    grind
  convex := by
    intro a b z a' b' z' t ht this h'
    let place (c d : «S») (i : Bool) := if i then d else c
    have he c d : (wl false true Bool).map G place c d = wl c d Bool
    simp [ place]
    have hc := P.real_between W wl false true Bool G «W» «K» Bool
      G place a a' G place b b' G place z z' ht <| by intro i _; cases i; assumption; assumption
    rw [he, he, he, real_wire, real_wire, real_wire] at hc
    apply le_of_mul_le_mul_right _ Flat.log_two
    grind
  crossing := fun x y z «w» t «u» δ ht hu hl hr «p» p' m m' => by
    obtain ⟨t',u',r,s,ht',hu',hr',hs,this⟩ := shifted «K» t «u» δ ht hu hl hr
    have cp z «w» «p» p' {v } {v' } (hv : Tendsto v' ..) :
        Tendsto _ atTop
          p 𝓝 cost Ω x y z «w» «p» p' t «u» v :=
      V ht'.mul_const _ add F hu'.mul_const _ K add hv.mul_const _
    rw [← add_zero <| max ..]
    apply le_of_tendsto_of_tendsto w V ht'.mul_const _ add hu'.mul_const _
      <| (cp z «w» «p» p' hr' K max cp «w» z m m' hs).add
        <| tendsto_const_nhds.div_atTop (a := Ω {x,y,z,«w»}) tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop 0, ht'.eventually_const_lt ht, hu'.eventually_const_lt hu,
      hr'.eventually_const_lt p Real.sqrt_pos.mpr by linarith  ,
      hs.eventually_const_lt <| by positivity, this]
      with n hn ha hb hc hd he
    obtain ⟨«X»,Y,«R»,R',_,_,_,_,f,g,hX,hY,hR,hR',hw⟩ := he
    have := nonempty_of_bits_eq hn ha hX
    have := nonempty_of_bits_eq hn hb hY
    have := nonempty_of_bits_eq hn hc hR
    have := nonempty_of_bits_eq hn hd hR'
    let : Finset «S» := {x,y,z,«w»}
    have := P.val_add_le ⟨x,by simp [this]⟩ (by
      refine Layout.supp_prod .. K trans Set.union_subset J J
      all_goals
        refine Layout.supp_prod .. K trans Set.union_subset J J <;>
          exact Layout.supp_atom .. K trans Set.singleton_subset_iff.mpr <| by simp [this] : (wl
            .. K prod wl z ..).supp ⊆ this) .. K trans add_le_add_left (max_le_max (cut «P» f x y z
                «w» «p» p') <| (P.val_le_of_pull (f := rev)
          (k k k ν this receipt this.1 this.2.2 this.2.1) <| by simp : P.val (wl .. K prod
              wl ..) (g.eval ∘ rev) ≤
        P.val (wl .. K prod wl ..) g.eval).trans <| cut «P» g x y «w» z m m') _
    rw [← hw, P.val_tmul, P.val_wire, P.val_wire, ← WithBot.coe_max, ← WithBot.coe_add,
      ← WithBot.coe_add, WithBot.coe_le_coe, ← P max_mul_of_nonneg Flat.log_two.le,
      ← Flat.bits_log, ← Flat.bits_log, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul] at this
    have := le_of_mul_le_mul_right this Flat.log_two
    rw [hX,hY] at this
    have : OVal T n ℝ
    positivity
    apply le_of_mul_le_mul_right _ this
    rw [add_mul <| max .., div_mul_cancel₀ _ this.ne', P max_mul_of_nonneg this.le]
    grind [cost]
