module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Price.Width

import OAI.Arithmetic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

@[expose] public noncomputable section

/-!
# The diagonal mask

To add one point `c` to a shared label, at the same time we want to
extract an independent wire between `a` and `b` (two existing points).
Think of the mask as having five ports: at `a` an old label value
and a wire endpoint, similarly at `b`, at `c` the new label value.

When the two old labels agree, it tests that the new one also agrees,
and that wire endpoints agree. We allow arbitrary Boolean values of
the mask otherwise.

Use the same linear and quadratic constraints as the triangle bound
in `Tensor.Price.Width`, now as a single zero-sum test on three
codewords.
Over any field of characteristic zero a cyclic zero-sum test on `n`
values costs at most `3*n` pure terms by interpolation. Apply this
separately in each coordinate. The extra constant per digit is absorbed
by taking wide digits, so the asymptotic cost remains the triangle bound.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open OAI.NumberTheory.ExtendedRiemannHypothesis Filter
open scoped Classical

namespace Cap

open Code

variable {K : Type} [Field K] [CharZero K]

/-- A cyclic zero-sum test only depends on the ordinary integer sum
of three representatives, an exponent strictly below `3*n`. -/
private lemma cyclic (n : ℕ) [NeZero n] :
    ∃ u v w : Fin (3*n) → ZMod n → K, ∀ a b c,
      (if a + b + c = 0 then (1 : K) else 0) = ∑ i, u i a * v i b * w i c := by
  let x : Fin (3*n) → K := fun i => i.val
  have inj : Function.Injective x := Nat.cast_injective.comp Fin.val_injective
  have unit : IsUnit (Matrix.vandermonde x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr inj))
  obtain ⟨q, hq⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr unit
    (fun j => if (j.val : ZMod n) = 0 then 1 else 0)
  refine ⟨fun i a => q i * x i ^ a.val, fun i b => x i ^ b.val, fun i c => x i ^ c.val,
    fun a b c => ?_⟩
  let j : Fin (3*n) := ⟨a.val + b.val + c.val, by
    have := a.val_lt
    have := b.val_lt
    have := c.val_lt
    omega⟩
  have h : (∑ i, q i * x i ^ j.val) = if (j.val : ZMod n) = 0 then 1 else 0 := congrFun hq j
  simpa [j, pow_add, mul_assoc] using h.symm

private lemma decompose (k m : ℕ) [NeZero m] :
    ∃ U V W : Terms k m → Group' k m → K, ∀ a b c,
      (if a + b + c = 0 then (1 : K) else 0) = ∑ i, U i a * V i b * W i c := by
  obtain ⟨u,v,w,e⟩ := cyclic (K := K) (4*m)
  obtain ⟨x,y,z,r⟩ := cyclic (K := K) (k*m^2+1)
  refine ⟨fun i a => (∏ j, u (i.1 j) (a.1 j)) * x i.2 a.2,
          fun i b => (∏ j, v (i.1 j) (b.1 j)) * y i.2 b.2,
          fun i c => (∏ j, w (i.1 j) (c.1 j)) * z i.2 c.2, fun a b c => ?_⟩
  have h : (if a + b + c = 0 then (1 : K) else 0) =
      (∏ j, if a.1 j + b.1 j + c.1 j = 0 then (1 : K) else 0) *
      (if a.2 + b.2 + c.2 = 0 then 1 else 0) := by
    by_cases h : a.2 + b.2 + c.2 = 0 <;> simp [Prod.ext_iff, funext_iff, Finset.prod_boole, h]
  rw [h, r]
  simp_rw [e]
  rw [Fintype.prod_sum, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.prod_mul_distrib]
  grind only

lemma bound_zero_sum {X : Type} [Finite X] [Nonempty X] {k m : ℕ} [NeZero m]
    {L : Layout Plane X} {a b c : Plane} {f g h : X → Group' k m}
    (ha : L.At a f) (hb : L.At b g) (hc : L.At c h) :
    ProfileBound (K := K) L (fun x => if f x + g x + h x = 0 then 1 else 0)
      (perim3 a b c * bits (Terms k m)) := by
  intro W P hw
  let G := Group' k m
  let M := Layout.triple a b c G
  have sub : M.supp ⊆ ({a, b, c} : Set Plane) :=
    (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_prod _ _).trans (Set.union_subset
        ((Layout.supp_atom _ _).trans (by simp))
        ((Layout.supp_atom _ _).trans (by simp)))))
  obtain ⟨U,V,R,e⟩ := decompose (K := K) k m
  let t (i : Terms k m) (x : G × G × G) := U i x.1 * V i x.2.1 * R i x.2.2
  have ht (i) : P.val M (t i) ≤ 0 := by
    have h₁ : M.At a (fun x => U i x.1) := fun _ _ r => congrArg _ (r.1 rfl)
    have h₂ : M.At b (fun x => V i x.2.1) := fun _ _ r => congrArg _ (r.2.1 rfl)
    have h₃ : M.At c (fun x => R i x.2.2) := fun _ _ r => congrArg _ (r.2.2 rfl)
    rw [← P.val_one M]
    exact P.val_le_of_pull_mul M.local_id ((h₁.pure.mul h₂.pure).mul h₃.pure)
      (fun _ => trivAV_le_one _) (fun _ => (one_mul _).symm)
  have sub' : M.supp ⊆ ({a,b,c} : Finset Plane) := by simpa using sub
  have wt := P.val_sum_le (by simp) sub' ht
  rw [zero_add] at wt
  have hl : L.Local M (fun x => (f x, g x, h x)) :=
    ha.local_atom.prod (hb.local_atom.prod hc.local_atom)
  refine (P.val_le_of_pull hl (T := ∑ i, t i) ?_).trans ?_
  · intro x
    simpa [Finset.sum_apply] using e _ _ _
  rw [mul_assoc, bits_log, Nat.card_eq_fintype_card]
  exact wt.trans (WithBot.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_right (hw.triangle P ..) (Real.log_natCast_nonneg _)))

/-- A Boolean mask priced at `p` when applied in any ambient format. -/
structure Mask (a b c : Plane) (I : Type) (p : ℝ) where
  test : I → I → I → I → I → Prop
  diag (h u v g) : test h u h v g ↔ g = h ∧ u = v
  bound {K : Type} [Field K] [CharZero K] {X : Type} [Finite X] [Nonempty X]
    {L : Layout Plane X} {h₁ u h₂ v g : X → I}
      (hh₁ : L.At a h₁) (hu : L.At a u) (hh₂ : L.At b h₂) (hv : L.At b v) (hg : L.At c g) :
    ProfileBound (K := K) L (fun x => if test (h₁ x) (u x) (h₂ x) (v x) (g x) then 1 else 0) p

namespace Code

variable {k m : ℕ}

lemma exists_mask (a b c : Plane) [NeZero m] {I : Type} (e : I ↪ Vec k m)
    {p : ℝ} (hp : perim3 a b c * bits (Terms k m) ≤ p) : Nonempty (Mask a b c I p) := by
  refine ⟨{ test := fun h u h' v g => left (e h) (e u) + right (e h') (e v) + top (e g) = 0
            diag := fun h u v g => by simp [diag]
            bound := ?_ }⟩
  intro K _ _ X _ _ L h u h' v g hh hu hh' hv hg W P hw
  have hl : L.At a (fun x => left (e (h x)) (e (u x))) :=
    fun x y r => by dsimp; rw [hh x y r, hu x y r]
  have hr : L.At b (fun x => right (e (h' x)) (e (v x))) :=
    fun x y r => by dsimp; rw [hh' x y r, hv x y r]
  convert! (bound_zero_sum hl hr (hg.then_apply (fun z => top (e z))) P hw).trans
    (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hp log_two.le)) using 3
  exact ite_cond_congr rfl

end Code

theorem exists_mask (a b c : Plane) (I : Type) [Finite I] [Nonempty I] {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (Mask a b c (Fin n → I) ((perim3 a b c * bits I + ε) * n)) := by
  obtain ⟨n,k,m,hn,hm,⟨e⟩,hp⟩ := Code.efficient I (w := perim3 a b c)
    (by unfold perim3; positivity) he
  let : NeZero m := ⟨hm.ne'⟩
  exact ⟨n,hn,Code.exists_mask a b c e.toEmbedding hp⟩

end Cap

/-!
# Mean width from the monotonicity of the price discrepancy

Attach a cap and extract a wire, keeping track of the change in price.
For a tight price, the overhead minus the width cannot increase along
a chain of caps. Adding points in order of increasing norm gives an
upper bound. For the reverse bound, add distant antipodes and drop all
the original sites. The surviving wire has almost the full width.
-/

namespace Cap

variable {s t : Finset Plane} {a b c : Plane} {I : Type}

/-- The new label and the independent wire. -/
abbrev output (s : Finset Plane) (a b : Plane) (I : Type) := (sh s I).prod (Layout.wire a b I)

/-- Copy the old label locally into the output layout, and multiply
by a zero-one mask. The interpolation proof works over any characteristic-zero field. -/
theorem Step.attach [Finite I] [Nonempty I] (h : Step s t a b c) {p : ℝ} (m : Mask a b c I p)
    {K : Type} [Field K] [CharZero K] :
    let U := (↥(insert c s) → I) × I × I
    let L := output (insert c s) a b I
    ∃ (d : U → (↥s → I) × U) (k : U → K),
      L.Local ((sh s I).prod L) d ∧
      (∀ x, k x = 0 ∨ k x = 1) ∧ ProfileBound L k p ∧
      ∀ x, tmul (shared _ _ K) (wire I K) x = tmul (shared _ _ K) k (d x) := by
  let u := insert c s
  let j (x : s) : u := ⟨_, Finset.mem_insert_of_mem x.property⟩
  let ia : s := ⟨a, h.left⟩
  let ib : s := ⟨b, h.right⟩
  let ic : u := ⟨c, Finset.mem_insert_self ..⟩
  have sites (w : u) : w = ic ∨ ∃ x, w = j x :=
    (Finset.mem_insert.mp w.property).imp Subtype.ext (fun h => ⟨⟨_, h⟩, rfl⟩)
  let test (z : (↥u → I) × I × I) := m.test (z.1 (j ia)) z.2.1 (z.1 (j ib)) z.2.2 (z.1 ic)
  refine ⟨fun z => (fun i => z.1 (j i), z), fun z => if test z then 1 else 0,
    fun _ _ _ e => ⟨fun i => e.1 (j i), e⟩, fun z => (ite_eq_or_eq (test z) 1 0).symm, ?_, ?_⟩
  · exact m.bound (L := output u a b I) (fun _ _ e => e.1 (j ia) rfl) (fun _ _ e => e.2.1 rfl)
      (fun _ _ e => e.1 (j ib) rfl) (fun _ _ e => e.2.2 rfl)
      (fun _ _ e => e.1 ic rfl)
  rintro ⟨y, x, z⟩
  symm
  simp only [test, shared, tmul_apply, wire, ite_mul, one_mul, zero_mul, ← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hy, hm⟩
    rw [hy ib ia, m.diag] at hm
    have e (w) : y w = y (j ia) := by
      rcases sites w with rfl|⟨x, rfl⟩
      · exact hm.1
      · exact hy x ia
    exact ⟨fun x z => (e x).trans (e z).symm, hm.2⟩
  · rintro ⟨hy, h⟩
    refine ⟨fun _ _ => hy _ _, ?_⟩
    rw [hy (j ib) (j ia), m.diag]
    exact ⟨hy _ _, h⟩

/-- A cap pays for the price increase together with an extracted wire. -/
def Pays (I : Type) (q : Finset Plane → ℝ) : Prop :=
  ∀ ⦃s t a b c⦄, Step s t a b c → ∀ ⦃n : ℕ⦄ ⦃r⦄, Mask a b c (Fin n → I) r →
    (q t + dist a b * bits I) * n ≤ q s * n + r

variable [Finite I] [Nonempty I] {q : Finset Plane → ℝ}

lemma Pays.insert_le (h : Pays I q) {z : Plane} (hs : s.Nonempty)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) :
    q (insert z s) - width (insert z s) * bits I ≤ q s - width s * bits I := by
  refine chain (fun s => q s - width s * bits I) hs hm fun _ _ a b c step =>
    le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨n, hn, m⟩ := exists_mask a b c I he
  have hb := h step m.some
  rw [← add_mul, mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hn)] at hb
  linear_combination (norm := grind only) hb - bits I * step.exact_gain

/-- Add distant antipodes, then delete the original sites. A surviving
wire already costs nearly the full width. -/
lemma Pays.lower (h : Pays I q) (drop : ∀ ⦃u a b⦄, a ∈ u → b ∈ u → dist a b * bits I ≤ q u)
    (hs : s.Nonempty) : width s * bits I ≤ q s := by
  refine le_of_forall_pos_le_add fun δ hd => ?_
  have hb := bits_nonneg I
  let ε := δ / (1 + bits I)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1 + bits I) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z, hz, hw⟩ := far hs he
  let t := insert z s
  let u := insert (-z) t
  have c1 := h.insert_le (z := z) hs (fun x hx => (hz x hx).le)
  have c2 := h.insert_le (s := t) (z := -z) (Finset.insert_nonempty ..)
    (by simp [t]; exact fun x hx => (hz x hx).le)
  change width u ≤ _ at hw
  have hl : dist (-z) z * bits I ≤ q u := drop (by simp [u]) (by simp [u,t])
  linarith_grobner only [c1, c2, mul_le_mul_of_nonneg_right hw hb, hl, he, hm]


/-! ### A common bound for arithmetic and local prices -/

section
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {p : FlexPrice Plane v}

/-- Wire costs realized by the flexible price. -/
def Wires (p : FlexPrice Plane v) : Prop :=
  ∀ a b (J : Type) [Finite J] [Nonempty J],
    p.val (Layout.wire a b J) (wire J K) = ↑(dist a b * Real.log (Nat.card J))

/-- A zero-one mask costs at most its bound for tight prices. -/
def Masks (p : FlexPrice Plane v) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → K} {r : ℝ},
    (∀ i, T i = 0 ∨ T i = 1) → ProfileBound L T r → p.val L T ≤ ↑(r * Real.log 2)

private lemma push_le (p : FlexPrice Plane v) {X Y : Type} [Fintype X] [Fintype Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T : X → K} {U : Y → K} (h : Push L T M U) :
    p.val M U ≤ p.val L T := by
  classical
  obtain ⟨f,hf,e⟩ := h.formula
  exact p.val_le_of_push hf (fun y => by simpa only [mul_ite, mul_one, mul_zero] using e y)

variable (I : Type) [Fintype I] [Nonempty I]

def price (p : FlexPrice Plane v) (s : Finset Plane) : ℝ :=
  p.real (sh s I) (shared s I K) / Real.log 2

private lemma price_val (p : FlexPrice Plane v) (s : Finset Plane) :
    p.val (sh s I) (shared s I K) = ↑(price I p s * Real.log 2) := by
  rw [price, div_mul_cancel₀ _ log_two.ne']
  apply p.val_eq_real _ (Function.ne_iff.mpr ⟨(fun _ => Classical.arbitrary I), ?_⟩)
  simp [shared]

private lemma label_pow (p : FlexPrice Plane v) (s : Finset Plane) (n : ℕ) :
    p.val (sh s (Fin n → I)) (shared _ _ K) = ↑(price I p s * n * Real.log 2) := by
  classical
  have e : p.val (sh s (Fin n → I)) (shared _ _ K) =
      p.val ((sh s I).pow n) (tpow (shared _ _ K) n) := by
    refine p.val_equiv (Equiv.piComm _) (fun _ _ _ h i j t => congrFun (h j t) i) ?_
    intro x
    simp [shared, Finset.prod_boole, funext_iff]
    exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl
  rw [e, p.val_tpow, price_val, ← WithBot.coe_nsmul, nsmul_eq_mul,
    mul_comm (price I p s) (n:ℝ), mul_assoc]

omit [Nonempty I] in
private lemma bits_mul : bits I * Real.log 2 = Real.log (Fintype.card I) := by
  rw [bits_log, Nat.card_eq_fintype_card]

private lemma edge_price (hw : Wires p) (a b : Plane) :
    p.val (Layout.wire a b I) (wire I K) = ↑(dist a b * bits I * Real.log 2) := by
  rw [hw, mul_assoc, bits_mul, Nat.card_eq_fintype_card]

variable [CharZero K] (hp : Masks p) (hw : Wires p)
include hp hw

lemma pays : Pays I (price I p) := by
  intro s t a b c h n r m
  obtain ⟨d, k, hd, hi, tp, e⟩ := h.attach (K := K) m
  have bound := hp hi tp
  have pull := p.val_le_of_pull hd e
  rw [p.val_tmul, p.val_tmul] at pull
  have drop := push_le p (Push.sh_drop (I := Fin n → I) h.sub h.ne)
  have cmp := (add_le_add_left drop _).trans (pull.trans (add_le_add le_rfl bound))
  rw [label_pow, label_pow I p s, edge_price _ hw, bits_fun, Nat.card_fin,
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at cmp
  apply (mul_le_mul_iff_left₀ log_two).mp
  rwa [add_mul, add_mul, add_mul, mul_assoc (dist _ _) (bits I), mul_comm (bits I)]

/-- Wire tightness and cost domination give the shared-label lower bound. -/
theorem le_shared (hs : s.Nonempty) :
    ↑(width s * Real.log (Fintype.card I)) ≤
      p.val (Layout.shared (Subtype.val : s → Plane) I) (shared s I K) := by
  change _ ≤ p.val (sh s I) _
  rw [price_val, ← bits_mul, ← mul_assoc, WithBot.coe_le_coe, mul_le_mul_iff_left₀ log_two]
  change width s * bits I ≤ price I p s
  apply (pays I hp hw).lower _ hs
  intro u a b ha hb
  have g := push_le p (Push.sh_wire (I := I) ha hb)
  rwa [edge_price _ hw, price_val, WithBot.coe_le_coe, mul_le_mul_iff_left₀ log_two] at g


end

end Cap

open Cap

/-- The wire distances determine all nonempty label prices. -/
theorem Tight.overhead {K : Type} [Field K] [CharZero K] {W : Finset Plane → ℝ} (hw : Tight W)
    (P : Price W (trivAV K)) {s : Finset Plane} (hs : s.Nonempty) : W s = width s := by
  have hp : Masks P.toFlexPrice := fun _ h => h P hw
  have hc : Wires P.toFlexPrice := by
    intro a b J _ _
    rw [P.val_wire, hw]
  have coeff (t : Finset Plane) (ht : t.Nonempty) : price Bool P.toFlexPrice t = W t := by
    simp [price, FlexPrice.real, val_sh P ht, mul_div_cancel_right₀ _ log_two.ne']
  have low := le_shared Bool hp hc hs
  rw [val_sh P hs, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat,
    WithBot.coe_le_coe, mul_le_mul_iff_left₀ log_two] at low
  refine le_antisymm ?_ low
  clear low
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨z, hz, hm⟩ := Finset.exists_max_image s norm hs
    rw [← Finset.insert_erase hz]
    rcases (s.erase z).eq_empty_or_nonempty with he|hne
    · have eq : width {z} = 0 := by simpa using width_pair z z
      rw [he]
      simpa [eq] using (P.width_singleton z).le
    have hu := (pays Bool hp hc).insert_le (z := z) hne
      (fun x hx => hm x (Finset.mem_of_mem_erase hx))
    rw [coeff _ (Finset.insert_nonempty ..), coeff _ hne, bits_bool, mul_one, mul_one] at hu
    exact sub_nonpos.mp (hu.trans (sub_nonpos.mpr (ih _ (Finset.erase_ssubset hz) hne)))

end OAI.NumberTheory.Transcendence.Tensor.Flat
