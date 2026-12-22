module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Span

import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-!
# Span bounds for restrictions of tensor powers

A local expansion can use different summands at different places. To restrict
a tensor by a kernel, we need a single decomposition of the kernel that works
at every place. At the finite places integrality suffices. For the infinite
places we scale all local summands to norm at most one, then stack them as
the rows of one matrix. The sign construction applies to this whole matrix.

The price cut below is compatible with multiplication because both the
integer weight and the budget add. The same calculation underlies the
submonoid construction in `Weights`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice Arith NumberField
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [NumberField K] [Places K] [Fintype X] [Fintype Y]

/-- Overhead for polynomially many terms. -/
def charge (d n : ℕ) : ℝ := d * bits (Fin (n+1))

theorem charge_nonneg (d n) : 0 ≤ charge d n := mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)

theorem charge_add (d e n) : charge (d+e) n = charge d n + charge e n := by
  rw [charge, charge, charge, Nat.cast_add, add_mul]

theorem two_charge (d n) : (2:ℝ) ^ charge d n = ↑(n+1 : ℕ) ^ d := by
  rw [charge, mul_comm, Real.rpow_mul_natCast (by norm_num), rpow_bits, Fintype.card_fin]

open Filter in
theorem eventually_charge_le (d) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, charge d n ≤ ε * n := by
  filter_upwards [eventually_poly_le d hε] with n hn
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp ((two_charge d n).le.trans hn)

private def act (d : X × Y → ℤ) (v : X → K) (y : Y) : K := ∑ x, v x * d (x, y)

variable {σ : InfinitePlace K}

omit [NumberField K] [Places K] [Fintype Y] in
private theorem entry_act (d : X × Y → ℤ) (v : X → K) (z : ℂ) (y) :
    z * σ.embedding (act d v y) = ∑ x, (z * σ.embedding (v x)) * d (x, y) := by
  simp [act, map_sum, map_intCast, mul_assoc, Finset.mul_sum]

omit [Fintype Y] in
private theorem fits_act_fin {w : ↥(Places.selected (K:=K))}
    (d : X × Y → ℤ) {v : X → K} {a}
    (h : LocalBound (.inl w) v a) : LocalBound (.inl w) (act d v) a := by
  intro y
  refine finite_sum w.val (fun x => ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_right (w.val.abv.nonneg _)
    (w.val.abv_le_one ⟨(d (x,y) : K),isIntegral_intCast _⟩)).trans (h x)

private theorem fits_scaled {v : X → K} (a g : ℝ) :
    LocalBound (.inr σ) v (g+a) ↔
      ∑ x, ‖↑((2:ℝ)^(-a)) * σ.embedding (v x)‖ ^ 2 ≤ ((2:ℝ)^g) ^ 2 := by
  rw [LocalBound.arch_iff]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [Real.rpow_neg (by norm_num), inv_pow, inv_mul_le_iff₀ (by positivity), two_add,
    mul_pow, mul_comm (((2:ℝ)^g) ^ 2)]

variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {W : WeightTest K S}

private theorem liquid_power [Fintype S] [Nonempty X] (res : L.Res v M z) :
    ∃ d, ∀ (n : ℕ) (a b : ℝ) (W : WeightTest K S),
      0 ≤ b →
      (∀ r s j, Obj.Res r s → W r j → s ≠ 0 → W s j) →
      LocalExpansion (L.pow n) (tpow v n) a b W →
      HasSpanBound ((Raw.of M z).obj ^ n)
        (a + (bits (InfinitePlace K) + b)) (b + charge d n) W := by
  obtain ⟨m, hm, hz⟩ := (Layout.res_iff _ _ _ _).mp res
  refine ⟨Fintype.card (X × Y) + Fintype.card X * Fintype.card S, fun n a b W hb stable h => ?_⟩
  rw [←Raw.power_obj]
  obtain ⟨hv, u, hu, h⟩ := h
  choose I tI hi w j eq g using h
  let E := Σ σ : InfinitePlace K, I (.inr σ)
  let wt (e : E) : ℝ := u (.inr e.1) + j (.inr e.1) e.2
  let f (e : E) (x : Fin n → X) : ℂ := ↑((2:ℝ)^(-wt e)) * e.1.embedding (w (.inr e.1) e.2 x)
  -- One decomposition works at all the archimedean places simultaneously.
  obtain ⟨B, tB, hB, p, d, em, h⟩ := benign_power hm n f
  let r := bits (InfinitePlace K) + b
  let extra := bits (Fin n → Y) + r
  have he : 0 ≤ extra := add_nonneg (bits_nonneg _) (add_nonneg (bits_nonneg _) hb)
  -- Each row costs at most one, and each place contributes at most 2^b rows.
  have cost : ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ (2:ℝ) ^ r := by
    have little (e : E) : ∑ x, ‖f e x‖ ^ 2 ≤ 1 := by
      have a := (fits_scaled (σ:=e.1) (wt e) 0 (v:=w (.inr e.1) e.2))
      rw [zero_add, Real.rpow_zero, one_pow] at a
      exact a.mp (g _ _).1
    refine (Finset.sum_le_sum fun e _ => little e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    unfold E r
    rw [Fintype.card_sigma, Nat.cast_sum, two_add, rpow_bits,
      ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun σ _ => hi _
  have cost' : ↑(Fintype.card (Fin n → Y)) * ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ ((2:ℝ)^extra)^2 := by
    refine le_trans ?_ (le_self_pow₀ (Real.one_le_rpow (by norm_num) he) (by decide))
    unfold extra
    rw [two_add]
    exact mul_le_mul_of_nonneg (card_le_rpow_bits _) cost (by positivity) (by positivity)
  apply SpanBound.liquid (L := M.pow n) (v := tpow z n)
  refine ⟨B, tB, ?_, p, (fun i => act (d i) (tpow v n)), fun y => ?_, fun i => ?_⟩
  · refine le_trans ?_ (two_mono (le_add_of_nonneg_left hb))
    rw [two_charge]
    exact_mod_cast hB
  · rw [tpow_apply]
    simp_rw [hz, Fintype.prod_sum, Finset.prod_mul_distrib, em, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [act, Finset.mul_sum, tpow_apply]
    -- Exchange the kernel coefficient and the corresponding input entry.
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
  refine ⟨fun y => IsIntegral.sum _ (fun x _ => (hv x).mul (isIntegral_intCast _)),
    (fun t => extra + u t), ?_, fun t => ?_⟩
  · rw [tax_add, tax_const]
    rw [add_comm, show extra = r + bits (Fin n → Y) from add_comm .., ← add_assoc]
    exact add_le_add_left (add_le_add_left hu _) _
  refine ⟨I t, tI t, (hi t).trans (two_mono (le_add_of_nonneg_right (charge_nonneg ..))),
    (fun k => act (d i) (w t k)), j t, fun y => ?_, fun k => ⟨?_, fun hn => ?_⟩⟩
  · simpa only [act, eq t, Finset.sum_mul] using Finset.sum_comm
  · rw [add_assoc]
    cases t with
    | inl => exact (fits_act_fin _ (g _ k).1).mono (le_add_of_nonneg_left he)
    | inr σ =>
      rw [fits_scaled]
      simp_rw [entry_act]
      refine le_trans ?_ ((h i).2.trans cost')
      have e (x) : ↑((2:ℝ)^(-(u (.inr σ)+ j (.inr σ) k))) *
          σ.embedding (w (.inr σ) k x) = f ⟨σ, k⟩ x := rfl
      simp_rw [e]
      exact Finset.single_le_sum (f:=fun e =>
        ∑ y, ‖∑ x, f e x * d i (x, y)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ (⟨σ, k⟩:E))
  · have rel : Obj.Res (Raw.of (L.pow n) (w t k)).obj (Raw.of (M.pow n) (act (d i) (w t k))).obj :=
      Obj.res_obj.mpr ((Layout.res_iff _ _ _ _).mpr
        ⟨_, (h i).1.hom (Int.castRingHom K), fun _ => rfl⟩)
    exact stable _ _ _ rel ((g t k).2 (rel.ne hn)) hn

/-! ### Bonds and their liquidity -/

universe u

/-- Prices on the working site set, with slopes. -/
structure WeightedPrices (K S : Type) [Field K] (I : Type u) where
  price : I → Price K S
  slope : I → ℝ
  nonneg : ∀ i, 0 ≤ slope i

variable {I : Type u}

/-- Price cut: allowable given a bill at each price. -/
def WeightedPrices.within (P : WeightedPrices K S I) (b : I → ℝ) : WeightTest K S :=
  fun x j => ∀ i, P.price i x + P.slope i * j ≤ b i

omit [NumberField K] [Places K] in
/-- The weighted bill is subadditive when tensors are multiplied. -/
lemma WeightedPrices.add_bills (P : WeightedPrices K S I) {i : I}
    {x y : Obj K S} {j k : ℤ} {a b : ℝ}
    (hx : P.price i x + P.slope i * j ≤ a) (hy : P.price i y + P.slope i * k ≤ b) :
    P.price i (x*y) + P.slope i * (j + (k:ℝ)) ≤ a+b := by
  rw [mul_add]
  refine (add_le_add_left ((P.price i).mul_le x y) _).trans ?_
  rw [add_add_add_comm]
  exact add_le_add hx hy

/-- A bond: if nonzero, comes by restriction from a tensor with vaults
for its powers, at mass per copy `a`, logarithmic overhead and bill
per copy `b`. -/
def PowerBound (P : WeightedPrices K S I) (x : Obj K S) (a : ℝ) (b : I → ℝ) : Prop :=
  x ≠ 0 →
  ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (v : X → K),
    Obj.Res (Raw.of L v).obj x ∧
    ∃ d, ∀ n : ℕ, LocalExpansion (L.pow n) (tpow v n) (n*a) (charge d n)
      (P.within (fun i => n * b i))

namespace PowerBound

variable {P : WeightedPrices K S I} {x y : Obj K S} {a a' : ℝ} {b b' : I → ℝ}

/-- Fix one representative with local expansions for all its powers. -/
private lemma use_powers {Q : Prop} (h : PowerBound P x a b) (hx : x ≠ 0)
    (k : ∀ (X : Type) [Fintype X] (L : Layout S X) (v : X → K),
      Obj.Res (Raw.of L v).obj x →
      ∀ d, (∀ n : ℕ, LocalExpansion (L.pow n) (tpow v n) (n*a) (charge d n)
        (P.within (fun i => n * b i))) → Q) : Q := by
  obtain ⟨X, tX, L, v, rel, d, g⟩ := h hx
  exact k X L v rel d g

lemma mono (h : PowerBound P x a b) (ha : a ≤ a') (hb : ∀ i, b i ≤ b' i) :
    PowerBound P x a' b' := by
  intro hx
  refine h.use_powers hx ?_
  intro X tX L v rel d g
  exact ⟨X, tX, L, v, rel, d, fun n => (g n).mono
    (by gcongr) le_rfl (fun _ _ h i => (h i).trans
      (mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg _)))⟩

lemma res (h : PowerBound P x a b) (rel : x.Res y) : PowerBound P y a b := by
  intro hy
  refine h.use_powers (rel.ne hy) ?_
  intro X tX L v r d g
  exact ⟨X, tX, L, v, r.trans rel, d, g⟩

private theorem via_obj {α β} (eq : (Raw.of L v).obj = (Raw.of M z).obj) (ne : (Raw.of L v).obj ≠ 0)
    (h : LocalExpansion M z α β W) : LocalExpansion L v α β W := by
  obtain ⟨e, he, eq⟩ := Raw.iso_of eq ne
  exact (show v = z ∘ e from funext eq).symm ▸ h.comap e he

lemma mul (hx : PowerBound P x a b) (hy : PowerBound P y a' b') :
    PowerBound P (x*y) (a+a') (fun i => b i + b' i) := by
  intro hn
  refine hx.use_powers (left_ne_zero_of_mul hn) ?_
  intro X tX L v r c g
  refine hy.use_powers (right_ne_zero_of_mul hn) ?_
  intro Y tY M z s d h
  refine ⟨X × Y, inferInstance, L.prod M, tmul v z, r.mul s, c+d, fun n => ?_⟩
  rw [charge_add, mul_add]
  refine via_obj ?_ ?_ ((g n).prod (h n) ?_)
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj =
      ((Raw.of L v).power n).obj * ((Raw.of M z).power n).obj
    rw [Raw.power_obj, Raw.power_obj, Raw.power_obj, Raw.prod_obj, mul_pow]
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj ≠ 0
    simpa [Raw.power_obj, Raw.prod_obj] using pow_ne_zero _ ((r.mul s).ne hn)
  · intro x j y k hx hy _ i
    dsimp only
    rw [mul_add, Int.cast_add]
    exact P.add_bills (hx i) (hy i)

lemma of_fits (hv : IntegralEntries v) (g : ∀ t, LocalBound t v a) :
    PowerBound P (Raw.of L v).obj a (fun i => P.price i (Raw.of L v).obj) := by
  intro _
  refine ⟨X, inferInstance, L, v, .refl _, 0, fun n => ?_⟩
  rw [charge, Nat.cast_zero, zero_mul]
  refine LocalExpansion.trivial (hv.pow _) (fun t => (g t).pow _) fun i => ?_
  rw [Int.cast_zero, mul_zero, add_zero]
  change P.price i ((Raw.of L v).power n).obj ≤ _
  rw [Raw.power_obj, (P.price i).pow]

lemma one : PowerBound P (1 : Obj K S) 0 (fun _ => 0) := by
  refine (of_fits (L:=(Raw.one K S).lay) (v:=(Raw.one K S).val)
    (fun _ => isIntegral_one) (fun _ => LocalBound.unit _)).mono le_rfl fun i => ?_
  exact (P.price i).one.le

lemma prod {J : Type*} (t : Finset J) (x : J → Obj K S) (a : J → ℝ) (b : J → I → ℝ)
    (h : ∀ j ∈ t, PowerBound P (x j) (a j) (b j)) :
    PowerBound P (∏ j ∈ t, x j) (∑ j ∈ t, a j) (fun i => ∑ j ∈ t, b j i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (one (P:=P))
  | insert j t hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).mul (ih fun _ hk => h _ (Finset.mem_insert_of_mem hk))

/-- Crude bound on a fixed object after arbitrary site relabeling. -/
theorem crude (x : Obj K S) :
    ∃ a, ∀ {T : Type} {J : Type u} (P : WeightedPrices K T J) (f : S → T),
      PowerBound P (Obj.map f x) a (fun i => P.price i (Obj.map f x)) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨z, hz, h⟩ := clear r.val
  obtain ⟨a, ha⟩ := h.fits
  refine ⟨a, fun {T J} P f => ?_⟩
  let L := r.lay.map f
  let x := (Raw.of L r.val).obj
  let y := (Raw.of L (z • r.val)).obj
  have scale (w : r.X → K) (a : K) : (Raw.of L w).obj.Res (Raw.of L (a • w)).obj := by
    apply Obj.res_obj.mpr
    simpa only [Pi.smul_def, smul_eq_mul, mul_comm] using Layout.res_mul w (L.pure_const a)
  have inv : y.Res x := by simpa only [inv_smul_smul₀ hz] using scale (z • r.val) z⁻¹
  exact ((of_fits (L:=L) h ha).res inv).mono le_rfl fun i => (P.price i).res (scale r.val z)

private theorem liquidity_core [Fintype S] (h : PowerBound P x a b) (hx : x ≠ 0) :
    ∃ d, ∀ n : ℕ,
      let e := bits (InfinitePlace K) + charge d n
      HasSpanBound (x^n) (n*a + e) e (P.within (fun i => n * b i)) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  refine h.use_powers hx ?_
  intro X tX L v rel c g
  have : Nonempty X := ⟨(Raw.exists_ne (rel.ne hx)).choose⟩
  obtain ⟨d, p⟩ := liquid_power (Obj.res_obj.mp rel)
  refine ⟨c+d, fun n => ?_⟩
  dsimp only
  rw [charge_add]
  have transfer : ∀ r s j, Obj.Res r s → P.within (fun i => n * b i) r j →
      s ≠ 0 → P.within (fun i => n * b i) s j :=
    fun _ _ _ rs hr _ i => (add_le_add_left ((P.price i).res rs) _).trans (hr i)
  refine (p n _ _ _ (charge_nonneg ..) transfer (g n)).mono
    ?_ (le_add_of_nonneg_left (bits_nonneg _)) (fun _ _ => id)
  exact add_le_add_right (add_le_add_right (le_add_of_nonneg_right (charge_nonneg d n)) _) _

open Filter in
/-- One witness at finite cost and a positive power meeting a given rate. -/
lemma liquid [Finite S] (h : PowerBound P x a b) {ε : ℝ} (he : 0 < ε) :
    (∃ e, HasSpanBound x (a+e) e (P.within b)) ∧
    ∃ n : ℕ, 0 < n ∧
      HasSpanBound (x^n) (n*a + ε*n) (ε*n) (P.within (fun i => n * b i)) := by
  by_cases hx : x = 0
  · rw [hx]
    exact ⟨⟨0, HasSpanBound.zero⟩, 1, by decide, by rw [pow_one]; exact HasSpanBound.zero⟩
  let := Fintype.ofFinite S
  obtain ⟨d, g⟩ := h.liquidity_core hx
  refine ⟨⟨bits (InfinitePlace K) + charge d 1, by simpa using g 1⟩, ?_⟩
  have big := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (bits (InfinitePlace K) / (ε/2)))
  obtain ⟨n, np, hn, cn⟩ := ((eventually_gt_atTop 0).and
    (big.and (eventually_charge_le d (half_pos he)))).exists
  have le : bits (InfinitePlace K) + charge d n ≤ ε*n := by
    rw [← add_halves ε, add_mul]
    exact add_le_add ((div_le_iff₀ (half_pos he)).mp hn |>.trans_eq (mul_comm ..)) cn
  exact ⟨n, np, (g n).mono (by gcongr) le (fun _ _ => id)⟩

end PowerBound

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
