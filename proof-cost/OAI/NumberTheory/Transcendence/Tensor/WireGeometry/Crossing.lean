module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology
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

variable {K : Type} [Field K]

abbrev W (K X : Type) [Field K] := wire X K
abbrev wl {S : Type} := @Layout.wire S
abbrev Quad (X Y : Type) := (X × X) × (Y × Y)
def rev {X Y : Type} (q : Quad X Y) : Quad X Y := (q.1, q.2.swap)

variable {X Y R R' : Type}

structure Cut (K X Y R : Type) where
  left : X → Y → R → K
  right : X → Y → R → K

def Cut.eval [Fintype R] (f : Cut K X Y R) (q : Quad X Y) : K :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r

def Works [Fintype R] [Fintype R'] (f : Cut K X Y R) (g : Cut K X Y R') :=
  tmul (W K X) (W K Y) = f.eval + g.eval ∘ rev

/-! ## The shifted decomposition -/

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-- A decomposition by two cuts with prescribed dimensions at scale n. -/
inductive CutSizes (K : Type) [Field K] (x y r s : ℝ) (n : ℕ) : Prop where
  | mk (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
      (f : Cut K X Y R) (g : Cut K X Y R')
      (hX : bits X = x * n) (hY : bits Y = y * n)
      (hR : bits R = r * n) (hR' : bits R' = s * n) (hw : Works f g)

/-- The four rates have the desired limits and admit a common cut decomposition
at every sufficiently large scale. -/
inductive Shifted (K : Type) [Field K] (t u δ : ℝ) : Prop where
  | mk (x y r s : ℕ → ℝ)
      (hx : Tendsto x atTop (𝓝 t)) (hy : Tendsto y atTop (𝓝 u))
      (hr : Tendsto r atTop (𝓝 (Real.sqrt (t^2 + u^2 + δ))))
      (hs : Tendsto s atTop (𝓝 (Real.sqrt (t^2 + u^2 - δ))))
      (h : ∀ᶠ n in atTop, CutSizes K (x n) (y n) (r n) (s n) n)

theorem shifted (K : Type) [Field K] (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hl : -(t^2 + u^2) < δ) (hr : δ < t^2 + u^2) : Shifted K t u δ := by
  obtain ⟨H,E,s, _, hx,hy,hp,hm⟩ := exists_scaled_dimensions t u δ ht hu hl hr
  refine ⟨_,_,_,_, hx,hy,hp,hm, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨B,hB⟩ := pairing_left_inverse (H n)
  have h := coefficientIdentity_of_truncated (truncatedIdentity_of_laurent laurentCrossingIdentity)
  obtain ⟨F,hF⟩ := exists_integral_factors h
    (fun i j hij => by simp [pairing, stateMinor, Ne.symm hij]) (H n) (E n) (s n) B hB
  refine ⟨_,_,_,_, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun i a k => F.plusLeft i a k, fun j b k => F.plusRight j b k⟩,
    ⟨fun i a k => F.minusLeft i a k, fun j b k => F.minusRight j b k⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [bits_eq, div_mul_cancel₀ _ (by positivity)]
  · rw [Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · funext ⟨⟨i,j⟩,a,b⟩
    -- The product of the two wire indicators is the indicator of both equalities.
    by_cases he : i = j <;>
      simpa [W, wire, Cut.eval, rev, Factors.entry, he] using
        congrArg (Int.cast : ℤ → K) (hF i j a b).symm

theorem nonempty_of_bits_eq {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 < x)
    (he : bits X = x * n) : Nonempty X := by
  by_contra! he'
  rw [bits_subsingleton] at he
  exact (mul_pos hx (by exact_mod_cast hn)).ne he


open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S : Type} [DecidableEq S] {Ω : Finset S → ℝ} (P : Price Ω (trivAV K))

private lemma log_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_card (A : Type) : Real.log (Nat.card A) = bits A * Real.log 2 := by
  rw [bits, Real.logb, div_mul_cancel₀ _ log_pos.ne']

def cost (Ω : Finset S → ℝ) (x y z w p p' : S) (t u v : ℝ) :=
  t * (Ω {x,p} + Ω {y,p'}) + u * (Ω {z,p} + Ω {w,p'}) + v * Ω {p,p'}

include P

/-- The two local maps of a cut are free at their respective endpoints. -/
lemma cut [Fintype X] [Fintype Y] [Fintype R] [Nonempty R] (f : Cut K X Y R) (x y z w p p' : S) :
    P.val ((wl x y X).prod (wl z w Y)) f.eval ≤
      ↑(cost Ω x y z w p p' (bits X) (bits Y) (bits R) * Real.log 2) := by
  classical
  by_cases hf : f.eval = 0
  · simp [hf]
  have col : P.val ((wl p p' X).prod (wl p p' Y)) f.eval ≤ P.val (wl p p' R) (W K R) := by
    refine P.mono_kernel
      (f := fun t => f.left t.2.1.1 t.2.2.1 t.1.1 * f.right t.2.1.2 t.2.2.2 t.1.2)
      (Layout.Pure.mul (Layout.At.pure (s := p) ?_) (Layout.At.pure (s := p') ?_))
      (fun _ => trivAV_le_one _) ?_
    · intro a b h; dsimp only
      rw [h.2.1.1 rfl, h.2.2.1 rfl, h.1.1 rfl]
    · intro a b h; dsimp only
      rw [h.2.1.2 rfl, h.2.2.2 rfl, h.1.2 rfl]
    · intro q; simp [Fintype.sum_prod_type, Cut.eval, W, wire]
  have swap (a b : S) :
      P.real ((wl p p' Y).prod (wl a b X)) (f.eval ∘ Prod.swap) =
        P.real ((wl a b X).prod (wl p p' Y)) f.eval := by
    unfold FlexPrice.real
    congr 1
    exact P.val_equiv (Equiv.prodComm ..) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => rfl)
  have hX := Price.Joint.move_wire P (wl p p' Y) (f.eval ∘ Prod.swap) x y p p'
  have hY := Price.Joint.move_wire P (wl x y X) f.eval z w p p'
  unfold wl W at col
  rw [P.val_eq_real _ hf, P.val_wire, WithBot.coe_le_coe, log_card] at col
  rw [swap, swap, Finset.pair_comm p' y, log_card] at hX
  rw [Finset.pair_comm p' w, log_card] at hY
  rw [P.val_eq_real _ hf, WithBot.coe_le_coe, cost]
  -- Add the two movement charges to the cost of the connecting wire.
  rw [add_mul, add_mul, add_comm (_ + _), ← add_assoc, mul_comm (bits X),
    mul_comm (bits Y), mul_comm (bits R), mul_assoc, mul_assoc, mul_assoc]
  exact hY.trans (add_le_add (hX.trans (add_le_add col le_rfl)) le_rfl)

theorem crossing (x y z w : S) (t u δ : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hl : -(t^2+u^2) < δ) (hr : δ < t^2+u^2) (p p' m m' : S) :
    t * Ω {x,y} + u * Ω {z,w} ≤
      max (cost Ω x y z w p p' t u (Real.sqrt (t^2+u^2+δ)))
          (cost Ω x y w z m m' t u (Real.sqrt (t^2+u^2-δ))) := by
  obtain ⟨t',u',r,s,ht',hu',hr',hs,h⟩ := shifted K t u δ ht hu hl hr
  have cp (z w p p' : S) {v : ℝ} {v' : ℕ → ℝ} (hv : Tendsto v' atTop (𝓝 v)) :
      Tendsto (fun n => cost Ω x y z w p p' (t' n) (u' n) (v' n)) atTop
        (𝓝 (cost Ω x y z w p p' t u v)) :=
    ((ht'.mul_const _).add (hu'.mul_const _)).add (hv.mul_const _)
  rw [← add_zero (max _ _)]
  apply le_of_tendsto_of_tendsto ((ht'.mul_const _).add (hu'.mul_const _))
    (((cp z w p p' hr').max (cp w z m m' hs)).add
      (tendsto_const_nhds.div_atTop (a := Ω {x,y,z,w}) tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop 0, ht'.eventually_const_lt ht, hu'.eventually_const_lt hu,
    hr'.eventually_const_lt (Real.sqrt_pos.mpr (neg_lt_iff_pos_add'.mp hl)),
    hs.eventually_const_lt (Real.sqrt_pos.mpr (sub_pos.mpr hr)), h]
    with n hn ha hb hc hd he
  obtain ⟨X,Y,R,R',_,_,_,_,f,g,hX,hY,hR,hR',hw⟩ := he
  have := nonempty_of_bits_eq hn ha hX
  have := nonempty_of_bits_eq hn hb hY
  have := nonempty_of_bits_eq hn hc hR
  have := nonempty_of_bits_eq hn hd hR'

  let s₀ : Finset S := {x,y,z,w}
  have hs : ((wl x y X).prod (wl z w Y)).supp ⊆ s₀ := by
    refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    all_goals
      refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_) <;>
        exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (by simp [s₀]))
  have hr : P.val ((wl x y X).prod (wl z w Y)) (g.eval ∘ rev) ≤
      P.val ((wl x y X).prod (wl w z Y)) g.eval :=
    P.val_le_of_pull (f := rev) (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩) (fun _ => rfl)
  have hq := (P.val_add_le ⟨x,by simp [s₀]⟩ hs f.eval (g.eval ∘ rev)).trans
    (add_le_add_left (max_le_max (cut P f x y z w p p') (hr.trans (cut P g x y w z m m'))) _)
  rw [← hw, P.val_tmul] at hq
  unfold W wl at hq
  rw [P.val_wire, P.val_wire, ← WithBot.coe_max, ← WithBot.coe_add,
    ← WithBot.coe_add, WithBot.coe_le_coe, ← max_mul_of_nonneg _ _ log_pos.le,
    log_card, log_card, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul] at hq
  have hv := le_of_mul_le_mul_right hq log_pos
  rw [hX,hY,hR,hR'] at hv
  have hnp : 0 < (n : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ hnp
  rw [add_mul (max _ _), div_mul_cancel₀ _ hnp.ne', max_mul_of_nonneg _ _ hnp.le]
  -- Cost is homogeneous in all three rates. Scale them back to dimensions.
  have scale (z w p p' : S) (v : ℝ) :
      cost Ω x y z w p p' (t' n) (u' n) v * n =
      cost Ω x y z w p p' (t' n * n) (u' n * n) (v * n) := by
    unfold cost
    rw [add_mul, add_mul, mul_right_comm (t' n), mul_right_comm (u' n), mul_right_comm v]
  rw [scale, scale, add_mul, mul_assoc (t' n), mul_assoc (u' n),
    mul_left_comm (t' n), mul_left_comm (u' n)]
  exact hv

private lemma real_wire (a b : S) : P.real (wl a b Bool) (W K Bool) = Ω {a,b} * Real.log 2 := by
  simp [FlexPrice.real, wl, W, P.val_wire]

/-- The width on pairs obeys the wire laws. -/
public theorem price_laws : WireLaws (fun a b => Ω {a,b}) where
  self := fun x => by simpa using P.width_singleton x
  comm := fun x y => congrArg Ω (Finset.pair_comm x y)
  triangle := by
    intro a b c
    have h := (abs_sub_le_iff.mp (P.move_leg_left (.atom c Bool) (W K Bool) a b)).1
    change P.real (wl a c Bool) _ - P.real (wl b c Bool) _ ≤ _ at h
    rw [real_wire, real_wire, log_card, bits_bool, one_mul] at h
    apply le_of_mul_le_mul_right _ log_pos
    rw [add_mul]
    exact sub_le_iff_le_add.mp h
  convex := by
    intro a b z a' b' z' t ht h h'
    let place (c d : S) (i : Bool) := if i then d else c
    have he (c d) : (wl false true Bool).map (place c d) = wl c d Bool := by
      simp [wl, Layout.wire, place]
    have hc := P.real_between (wl false true Bool) (W K Bool)
      (place a a') (place b b') (place z z') ht (by intro i _; cases i; exact h; exact h')
    rw [he, he, he, real_wire, real_wire, real_wire] at hc
    apply le_of_mul_le_mul_right _ log_pos
    rwa [add_mul, mul_assoc, mul_assoc]
  crossing := crossing P

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
