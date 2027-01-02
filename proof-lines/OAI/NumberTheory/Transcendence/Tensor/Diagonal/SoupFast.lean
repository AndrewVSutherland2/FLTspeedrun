-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
set_option maxRecDepth 5000
set_option exponentiation.threshold 6000
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {D₁ : Type}
section
open Finset
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Real.Near ε (x : ℝ) y :=
  ∃ z : ℤ, |x - y - 2 * z| ≤ ε
def _root_.Nat.diagonalErr n :=
  ((2 : ℝ) ^ n)⁻¹
theorem _root_.Diagonal.err_anti : Antitone Nat.diagonalErr := fun _ _ h =>
  inv_anti₀ (by positivity) <| pow_le_pow_right₀ one_le_two h
theorem _root_.Nat.two_pow_mul_err_add m n : 2 ^ m * Nat.diagonalErr (m + n) = n.diagonalErr := by
  simp [Nat.diagonalErr, pow_add, mul_comm (2 ^ m : ℝ), ← mul_assoc]
theorem _root_.Real.Near.refl x : Real.Near 0 x x := ⟨0, by simp⟩
variable {ε δ x y z} [Fintype D₁] (B L w N : ℕ) (d : ℤ) (e : FnZ D₁)
theorem _root_.Real.Near.mono (h : ε.Near x y) (he : ε ≤ δ) : Real.Near δ x y :=
    ⟨h.choose, by grind⟩
theorem _root_.Real.Near.trans : ε.Near x y → δ.Near y z → Real.Near (ε + δ) x z := fun h g =>
  ⟨h.choose + g.choose, by grind⟩
theorem _root_.Real.Near.sum_budget {f g : FnR ε} {n m k} :
    (∀ i ∈ δ, n.diagonalErr.Near (f i) (g i)) →
      δ.card ≤ 2 ^ k → k + m ≤ n → m.diagonalErr.Near (∑ i ∈ δ, f i) (∑ i ∈ δ, g i) :=
          fun h hcard hcost => by
        choose! z hz using h
        use ∑ i ∈ δ, z i
        simp only [Int.cast_sum, Finset.mul_sum, Finset.sum_sub_distrib.infer2.symm]
        apply (Trans.trans Finset.abs_sum_le_sum_abs.infer2 (Finset.sum_le_sum hz)).trans
        simp
        apply le_trans.infer1 k.two_pow_mul_err_add.infer1.le
        have : 0 ≤ n.diagonalErr := inv_nonneg.mpr (by positivity)
        gcongr
        norm_cast
        exact Diagonal.err_anti hcost
def _root_.Nat.Clip :=
  -L * w * N ≤ d ∧ B * #{i | 2 * e i ≤ -L * w} ≤ N ∧ d + ∑ i, e i ≤ 0
instance : Decidable <| Nat.Clip B L w N d e :=
  inferInstanceAs (Decidable (_ ∧ _))
variable {B L w N d e}
theorem _root_.Nat.clip_prod [DecidableEq D₁] {J : TyOn D₁} [Fintype.Each J] B C L w N
    d (e v : (i : D₁) → J i → ℤ) (x : FnR D₁) :
    0 < B →
      0 < w →
        8 * B * (C + 2) ≤ L →
          d ≤ 0 →
            Fintype.card D₁ ≤ N →
              (∀ i, Fintype.card (J i) ≤ 2 ^ (C * w)) →
                (∀ i, |x i| ≤ 2 ^ (C * w)) →
                  (∀ i j, |v i j| ≤ 2 ^ (C * w)) →
                    (∀ i, x i = ∑ j, 2 ^ e i j * (v i j : ℝ)) →
                      Real.Near (Nat.diagonalErr (C * w * N)) (2 ^ d * ∏ i, x i)
                        (∑ j : ∀ i, J i with B.Clip L w N d fun i => e i <| j i,
                          2 ^ (d + (∑ i, e i (j i))) * ∏ i, v i (j i)) := by
  have omit1 s (e v : FnZ (∀ i, J i)) :
    Real.Near 0 (∑ i ∈ s, 2 ^ e i * v i) <| ∑ i ∈ s with e i ≤ 0, 2 ^ e i * v i := by
    rw [sum_filter]
    use ∑ i ∈ s, if e i ≤ 0 then 0 else 2 ^ (e i - 1).toNat * v i
    simp only [Int.cast_sum, mul_sum, ← sum_sub_distrib, abs_nonpos_iff]
    exact sum_eq_zero fun i _ => by
      split_ifs
      simp
      rw [show e i = (e i - 1).toNat + 1 by omega]
      simp [zpow_add_one₀]
      ring
  have hs {D₁} {s} {f : FnR D₁} {e} (h : ∀ i ∈ s, |f i| ≤ 2 ^ e) {b : ℕ} (hc : s.card ≤ 2 ^ b)
    {m : ℤ} (hm : b + e ≤ m) : |∑ i ∈ s, f i| ≤ 2 ^ m :=
    (abs_sum_le_sum_abs.infer2.trans (sum_le_sum h)).trans <| by
      simp only [sum_const, nsmul_eq_mul]
      refine le_trans ?_ (zpow_le_zpow_right₀ one_le_two hm)
      rw [zpow_add₀ two_ne_zero]
      gcongr
      exact_mod_cast hc
  have hp s (e : FnZ D₁) : ∏ i ∈ s, (2 : ℝ) ^ e i = 2 ^ ∑ i ∈ s, e i :=
    Finset.induction_on s (prod_empty.trans ((sum_empty (f := e)).symm ▸ (zpow_zero _).symm))
      fun a s ha ih => by
      simp [prod_insert ha, sum_insert ha, ih, zpow_add₀]
  have hm {y : ℝ} {a b c : ℤ} (hy : |y| ≤ 2 ^ b) (hc : a + b ≤ c) : |2 ^ a * y| ≤ 2 ^ c := by
    rw [abs_mul, abs_of_pos (zpow_pos two_pos _)]
    exact (hy.mul_le_mul_of_nonneg_left (zpow_pos two_pos _).le).trans <|
      (zpow_add₀ (two_ne_zero (α := ℝ)) a b).symm.trans_le (zpow_le_zpow_right₀ one_le_two hc)
  intro hB hw hL hd hI hJ hx hv he
  let keep (S : Finset D₁) := -L * w * N ≤ d ∧ B * S.card ≤ N
  let good (j : ∀ i, J i) := keep {i | 2 * e i (j i) ≤ -L * w}
  have := omit1 (univ.filter good) (fun j => d + ∑ i, e i (j i)) fun j => ∏ i, v i (j i)
  refine
    add_zero (Nat.diagonalErr _) ▸ Real.Near.trans ?_ <| by
      simpa only [filter_filter, Nat.Clip, good, keep, and_assoc] using this
  let f i j := 2 ^ e i j * (v i j : ℝ)
  use 0
  simp only [Int.cast_zero, MulZeroClass.mul_zero, sub_zero, he, Fintype.prod_sum,
    zpow_add₀ (two_ne_zero (α := ℝ)), ← hp, ← prod_mul_distrib, Int.cast_prod,
    mul_assoc (2 ^ d : ℝ), ← mul_sum, mul_sub.infer3.symm]
  rw [← univ.sum_filter_add_sum_filter_not good, add_sub_cancel_left, Nat.diagonalErr,
    zpow_natCast.infer2.symm, zpow_neg.infer2.symm]
  apply hm.infer1 (le_of_eq add_sub_cancel.infer2)
  let low i j := 2 * e i j ≤ -L * w
  let omitSet := (¬keep ·)
  let a := (C : ℤ) * w + 1
  let «fee» := 2 * (B : ℤ) * (C + 2) * w
  let b := -(C * w * N) - d
  have hcost S (hS : omitSet S) : Fintype.card D₁ * (a + 1) - S.card * «fee» ≤ b := by
    unfold a «fee» b
    have : (Fintype.card D₁ : ℤ) ≤ N := by omega
    by_cases deep : -L * w * N ≤ d
    · have : (N : ℤ) ≤ B * S.card := by omega
      nlinarith [show 0 ≤ (C + 2) * w by positivity]
    · have := this.mul_le_mul_of_nonneg_right <| show 0 ≤ (C : ℤ) * w + 1 + 1 by positivity
      have := by
        exact_mod_cast
          Nat.mul_le_mul_right N <|
            Nat.mul_le_mul_right w <|
              Trans.trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 8 * B)) hL
      nlinarith [show 0 ≤ _ * (C + 2) * w by positivity]
  let Ls (j : ∀ i, J i) : Finset D₁ := {i | low i <| j i}
  change |∑ j with omitSet (Ls j), ∏ i, f i (j i)| ≤ 2 ^ b
  rw [← sum_fiberwise_of_maps_to (g := Ls) fun j hj =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩]
  refine hs (e := b - Fintype.card D₁) (fun S hS => ?_) (by simpa using univ.card_filter_le omitSet)
    (le_of_eq (add_sub_cancel _ _))
  have := mem_filter.mp hS |>.2
  rw [show (univ.filter fun j => omitSet <| Ls j).filter (Ls · = S) = univ.filter (Ls · = S)
      by grind]
  apply le_trans _ <| zpow_le_zpow_right₀ one_le_two
    (by simpa using by grind : ∑ i, (a - if i ∈ S then «fee» else 0) ≤ b - Fintype.card D₁)
  rw [←
    (by simp [sum_filter, Fintype.prod_sum, Fintype.prod_ite_zero, Finset.ext_iff, Ls] :
      ∏ i, ∑ j with low i j ↔ i ∈ S, f i j = ∑ j with Ls j = S, ∏ i, f.infer2),
    ← hp]
  refine le_trans (map_prod absHom (∑ j with low .. ↔ · ∈ S, f ..) _).le <|
      (prod_le_prod₀ fun _ _ => abs_nonneg.infer1) fun i _ => ?_
  unfold low a «fee» f
  have hi := he i
  have hL' : 8*(B:ℤ)*(C+2)*w ≤ L*w := by exact_mod_cast hL.mul_le_mul_right w
  have hBw : (C : ℤ) * w ≤ B * (C + 2) * w := one_mul (C : ℤ) ▸ by gcongr <;> omega
  have :
    |∑ j with 2 * e i j ≤ -L * w, 2 ^ e i j * (v i j : ℝ)| ≤
      2 ^ (-(2 * (B : ℤ) * (C + 2) * w)) :=
    hs (b := C * w) (e := -3 * B * (C + 2) * w)
      (fun j hj => hm (b := (C * w : ℕ)) (by rw [zpow_natCast]; exact_mod_cast hv i j)
        (by have hj := (mem_filter.mp hj).2; push_cast; linarith only [hj, hBw, hL']))
      (card_filter_le.infer2.trans (by simpa using hJ i)) (by push_cast; linarith only [hBw])
  by_cases hh : i ∈ S <;> simp only [hh, iff_true, iff_false, if_true, if_false, sub_zero]
  · exact this.trans (zpow_le_zpow_right₀ one_le_two (by grind))
  · rw [← univ.sum_filter_add_sum_filter_not (2 * e i · ≤ -L * w)] at hi
    rw [← sub_eq_of_eq_add' hi, zpow_add_one₀ two_ne_zero, mul_two]
    exact Trans.trans abs_sub.infer2
      ((hx i).add_le_add (this.trans <| zpow_le_zpow_right₀ one_le_two <| by grind))
end
variable {I₂ X₁ : Type*} {β : Type}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {J X : Type*} (f : I₂ → X₁)
def _root_.Function.multisetTab [Finite I₂] (f : I₂ → X₁) :=
  let := Fintype.ofFinite I₂
  Finset.univ.val.map f
section
variable [Fintype I₂]
theorem _root_.Multiset.tab_def : f.multisetTab = Finset.univ.val.map f := by
  rw [Function.multisetTab]
  congr!
theorem _root_.Multiset.tab_eq_sum : f.multisetTab = ∑ i, {f i} := by
  rw [Multiset.tab_def]
  symm
  convert Multiset.sum_map_singleton.infer1
  simp
theorem _root_.Multiset.sum_tab [AddCommMonoid X₁] : f.multisetTab.sum = ∑ i, f i := by
  norm_num [Multiset.tab_def]
end
variable [Finite I₂] [Finite J]
theorem _root_.Multiset.map_tab (g : X₁ → X) :
    f.multisetTab.map g = Function.multisetTab fun xc => g (f xc) :=
  Multiset.map_map.infer3
theorem _root_.Multiset.mem_tab {f : I₂ → X₁} {x} : x ∈ f.multisetTab ↔ ∃ i, f i = x := by
  simp [Function.multisetTab]
theorem _root_.Function.card_tab : f.multisetTab.card = Nat.card I₂ := by
  let := Fintype.ofFinite I₂
  simp [Multiset.tab_def]
variable (e : I₂ ≃ J) (g : J → X₁) {f}
theorem _root_.Multiset.nodup_tab : f.multisetTab.Nodup ↔ f.Injective := by
  let := Fintype.ofFinite I₂
  simp [Multiset.tab_def, Multiset.nodup_map_iff_inj_on Finset.univ.nodup, Function.Injective]
theorem _root_.Multiset.count_tab [DecidableEq X₁] (f : I₂ → X₁) x :
    f.multisetTab.count x = Nat.card { i // f i = x } := by
  let := Fintype.ofFinite I₂
  simp [Multiset.tab_def, Multiset.count_map, Fintype.card_subtype, eq_comm]
  rfl
theorem _root_.Function.tab_reindex : (Function.multisetTab fun i => g (e i)) = g.multisetTab := by
  let := Fintype.ofFinite
  let := Fintype.ofFinite
  rw [Multiset.tab_eq_sum, Multiset.tab_eq_sum]
  grind [e.sum_comp]
variable {g}
theorem _root_.Multiset.tab_eq_iff :
    Function.multisetTab f = g.multisetTab ↔ ∃ e : I₂ ≃ J, ∀ i, f i = g (e i) := by
  constructor
  intro
  classical
  use
    @Equiv.ofFiberEquiv _ _ _ f g fun x =>
      Classical.choice (Finite.card_eq.mp (by simp_all [Multiset.count_tab.infer2.symm])),
    fun i => Equiv.ofFiberEquiv_map.infer2 |>.symm
  exact fun ⟨e, h⟩ => funext h ▸ Function.tab_reindex.infer2
universe u
theorem _root_.Multiset.exists_tab {Z : Type u} m :
    ∃ (I : Type u) (_ : Fintype I) (f : I → Z), f.multisetTab = m := by
  classical
  exact ⟨m, inferInstance, (·), by simp [Multiset.tab_def]⟩
attribute [simp] Multiset.map_tab Multiset.mem_tab Function.card_tab
theorem _root_.Eq.exists_tab_of_map_eq {p m} {f : I₂ → X₁} (h : m.map p = f.multisetTab) : ∃ g :
    I₂ → X, g.multisetTab = m ∧ ∀ i, p (g i) = f i := by
  obtain ⟨J, _, g, rfl⟩ := m.exists_tab
  simp at h
  let ⟨e, he⟩ := Multiset.tab_eq_iff.mp h.symm
  use fun xc => g (e xc), Function.tab_reindex.infer2
  grind
theorem _root_.Function.Injective.tab_ext (hf : Function.Injective f) {p : X → X₁}
    {g k : I₂ → X} :
    (∀ i, p (g i) = f i) →
      (∀ i, p (k i) = f i) → g.multisetTab = k.multisetTab → g = k :=
  by grind [Multiset.tab_eq_iff]
theorem _root_.Multiset.tab_sigma {K : I₂ → _} [Finite.Each K] (f : Sigma K → X₁) :
    f.multisetTab =
      (Function.multisetTab fun i => Function.multisetTab fun ξ₁ => f <| .mk i ξ₁).sum := by
  let := Fintype.ofFinite I₂
  let := fun i => Fintype.ofFinite <| K i
  simp_rw [Multiset.sum_tab, Multiset.tab_eq_sum, Fintype.sum_sigma]
theorem _root_.Multiset.filter_tab p [DecidablePred p] (f : I₂ → X₁) :
    f.multisetTab.filter p = Function.multisetTab fun i : { i // p <| f i } => f i := by
  let := Fintype.ofFinite
  rw [Multiset.tab_def, Multiset.filter_map]
  exact Finset.univ_val_map_subtype_restrict.infer2 |>.symm
abbrev _root_.Socket K :=
  K × K
def _root_.Multiset.InBal (s : Multiset <| Socket X₁) :=
  s.map Prod.swap = s
section
variable (sock : X → Port → Socket X₁) (m : Multiset X)
def _root_.Function.sockets :=
  m.bind fun xc => Function.multisetTab (sock xc)
def _root_.Multiset.Bal :=
  Multiset.InBal (sock.sockets m)
abbrev _root_.Function.onPorts (sock : X → Port → X₁) (f : D₁ → X) (d : Dart D₁) :=
  sock (f d.1) d.2
def _root_.Map.Match (G : Map D₁) (s : _ → Socket X₁) :=
  ∀ d, s (G.flip d) = (s d).swap
theorem _root_.inBal_map {s} (f : Socket X₁ → Socket X)
    (hf : ∀ k, f (Prod.swap k) = (f k).swap) (hi : f.Injective) :
    Multiset.InBal (s.map f) ↔ Multiset.InBal s := by
  rw [Multiset.InBal, Multiset.map_map, (by grind : Prod.swap ∘ f = f ∘ Prod.swap),
    Multiset.map_map.infer3.symm]
  exact (Multiset.map_injective hi).eq_iff
theorem _root_.inBal_tab (p : I₂ → Socket X₁) :
    p.multisetTab.InBal ↔ ∃ g, Function.Involutive g ∧ ∀ i, p (g i) = (p i).swap := by
  simp [Multiset.InBal]
  constructor
  intro h
  classical
  have hc x : Nat.card { i // p i = x } = Nat.card _
  rw [← Multiset.count_tab p x.swap, h.symm, Multiset.count_tab]
  simp
  let e :=
    (Equiv.sigmaFiberEquiv p).symm.trans (Equiv.sigmaCongrRight fun x => Finite.equivFin.infer1)
  have fst i : (e i |>.1) = p i := rfl
  let := (x : _) × Fin (Nat.card { i // p i = x })
  let flip (q : this) : this := .mk _ <| q.2.cast hc.infer1
  refine ⟨fun ξ₁ => e.symm (flip (e ξ₁)), ?_, ?_⟩
  intro i
  simp
  exact e.symm_apply_apply i
  grind
  exact fun ⟨g, hg, h⟩ => Multiset.tab_eq_iff.mpr ⟨hg.toPerm, by simp_all⟩
variable [Finite D₁]
theorem _root_.Diagonal.sockets_tab (f : D₁ → X) :
    sock.sockets f.multisetTab = Function.multisetTab (sock.onPorts f) := by
  let := Fintype.ofFinite D₁
  simp [Function.sockets, Multiset.bind, Multiset.tab_eq_sum sock.onPorts.infer1,
    Fintype.sum_prod_type]
  exact Eq.trans Multiset.sum_tab.infer1 <| by simp_rw [Multiset.tab_eq_sum]
variable {sock}
theorem _root_.bal_tab {f} :
    f.multisetTab.Bal sock ↔ ∃ G : Map D₁, G.Match (sock.onPorts f) := by
  rw [Multiset.Bal, Diagonal.sockets_tab, inBal_tab]
  exact ⟨fun ⟨g, h, e⟩ => .intro ⟨g,h⟩ e, fun ⟨G,h⟩ => ⟨_,G.involutive,h⟩⟩
end
variable {G : Map D₁}
theorem _root_.Map.Match.unique {s : _ → Socket X₁} {H} :
    G.Match s → H.Match s → s.Injective → G = H := by
  intro hG hH hi
  ext d : 2
  exact hi <| Trans.trans (by solve_by_elim) (hH d)
def _root_.Env.sock : Env β → Port → Socket (Dart β) := fun e i => ((e.self, i), e.nbr i)
theorem _root_.Map.match_env {e : D₁ → Env β} :
    G.Match (Env.sock.onPorts e) ↔ ∀ v, e v = G.env (e · |>.self) v := by
  refine ⟨fun h v => Env.ext rfl <| funext fun i => congrArg Prod.fst (h (v, i)).symm, ?_⟩
  intro h d
  unfold Function.onPorts
  rw [h, h]
  simp [Env.sock]
end
variable {G₁ : Map β} {Y : Type} [Fintype Y]
section
open Classical
  -- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.Nat.Knit b (D : Type) where
  R : Type
  [finite : Finite R]
  terminal : R → Option _
  bit : R → Bool
  K : Type
  sock : R → Port → Socket K
  pos : 0 < b
  sound {V} [Finite V] (hne : Nonempty V) (G : Map V) f
    : (G.Match <| Function.onPorts sock f) → (Function.multisetTab f |>.map terminal).count
        (Option.some ⟨0, pos⟩) ≤ 1 → Function.Injective (Function.onPorts sock f) ∧ G.Panel
        (terminal ∘ f)
  charge : R → D → ℤ
  heat : R → ℕ
attribute [instance] Nat.Knit.finite
variable {b₁} (L : Nat.Knit b₁ D₁) (m₁ : Multiset L.R)
def _root_.Nat.Knit.roots :=
  (m₁.map L.terminal).count (Option.some <| .mk 0 L.pos)
def _root_.Nat.Knit.Exposes (x : FnB b₁.Fin) (m : Multiset L.R) :=
  ∀ r ∈ m, ∀ i, L.terminal r = Option.some i → L.bit r = x i
structure _root_.Nat.Knit.Valid x m where
  bal : Multiset.Bal L.sock m
  roots : L.roots m = 1
  exposes : L.Exposes x m
@[ext]
structure _root_.Nat.Knit.Cfg x where
  rows : Multiset L.R
  valid : L.Valid x rows
def _root_.Nat.Knit.cost :=
  m₁.map L.charge |>.sum
variable {x₁ m L} [Finite β]
theorem _root_.Nat.Knit.exposes_tab {f : β → L.R} :
    L.Exposes x₁ f.multisetTab ↔
      ∀ v i, L.terminal (f v) = Option.some i → L.bit (f v) = x₁ i :=
  by simp [Nat.Knit.Exposes]
section
variable (h : L.Valid x₁ m) {f : β → L.R}
include h
theorem _root_.Nat.Knit.Valid.nonempty : f.multisetTab = m → Nonempty β := by
  rintro rfl
  by_contra!
  simpa [Nat.Knit.roots] using h.roots
theorem _root_.Nat.Knit.Valid.sound (hf : f.multisetTab = m) {G : Map β} :
    G.Match (L.sock.onPorts f) →
      Function.Injective (L.sock.onPorts f) ∧ G.Panel (L.terminal ∘ f) := fun hm => by
        subst m
        exact L.sound (h.nonempty rfl) G f hm h.roots.le
def _root_.Nat.Knit.Valid.exists_match (_ : f.multisetTab = m) := by
      subst m
      exact bal_tab.mp h.bal
theorem _root_.Nat.Knit.Valid.sock_inj (hf : f.multisetTab = m) : Function.Injective
    (L.sock.onPorts f) := by
  exact (h.exists_match hf).elim fun _ hm =>
    h.sound hf hm |>.1
theorem _root_.Nat.Knit.Valid.inj : f.multisetTab = m → f.Injective := fun hf v w h' =>
  congrArg Prod.fst (h.sock_inj hf <| (by grind) : (v, (0 : Port)) = (w, 0))
theorem _root_.Nat.Knit.Valid.nodup : m.Nodup := by
  grind [m.exists_tab, Multiset.nodup_tab.mpr, h.inj]
end
instance : Fintype <| L.Cfg x₁ := by
  have : Finite <| L.Cfg x₁ :=
    Finite.of_injective (fun c => .mk c.rows c.valid.nodup) fun _ _ h =>
      Nat.Knit.Cfg.ext <| congrArg Finset.val h
  exact Fintype.ofFinite.infer1
theorem _root_.Map.Panel.roots_eq_of_panel {f} (hp : G₁.Panel <| L.terminal ∘ f) :
    L.roots f.multisetTab = 1 := by
  simp [Nat.Knit.roots, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  let ⟨v, hv, huniq⟩ := hp.each <| .mk 0 L.pos
  grind [Subsingleton]
theorem _root_.Multiset.Bal.existsUnique_valid :
    m.Bal L.sock → L.roots m ≤ 1 → m ≠ 0 → ∃! x, L.Valid x m := by
  intro hb hroot hne
  obtain ⟨V, _, f, rfl⟩ := m.exists_tab
  let ⟨G, hm⟩ := bal_tab.mp hb
  let ⟨_, hp⟩ := L.sound (by simpa using Multiset.exists_mem_of_ne_zero hne) G f hm hroot
  refine .intro (fun ξ₁ => L.bit (f (hp.root ξ₁))) (.mk hb hp.roots_eq_of_panel ?_) ?_
  grind [Nat.Knit.exposes_tab, hp.eq_root]
  exact fun x hx => funext fun i => Nat.Knit.exposes_tab.mp hx.exposes _ i hp.terminal_root.infer1
      |>.symm
structure _root_.Nat.Kit b D extends Nat.Knit b D where
  wt : R → ℤ
  cheap : ∀ r, |wt r| ≤ 1
def _root_.Nat.Kit.weight (L : Nat.Kit b₁ D₁) (m : Multiset L.R) :=
  m.map L.wt |>.prod
structure _root_.CostGate (D : Type) where
  (slope limit : FnZ D)
  τ : D
variable (C : CostGate D₁) (j) (cost : FnZ D₁)
def _root_.CostGate.Accept :=
  ∀ d, cost d + C.slope d * j ≤ C.limit d
def _root_.CostGate.exponent :=
  j + cost C.τ
def _root_.CostGate.bundleValue {b : FnN Y} (bundle : ∀ i, Nat.Kit (b i) D₁) (C : CostGate D₁)
    (x : ∀ i, _ → Bool) j :=
  ∑ c : ∀ i, (bundle i).Cfg (x i),
    let := ∑ i, (bundle i).cost (c i).rows
    if C.Accept j this then
      2 ^ C.exponent j this * ((∏ i, (bundle i).weight (c i).rows :) : ℝ)
    else 0
/-!## Disk compression for the crossing obstruction
This part adapts the framed-map compression and diagonal theorem in
*Exponential approximate stabilizer rank and Pauli tests for product states*.
Compare the earlier planar-map architecture under
`OAI/LinearAlgebra/SpectralBooks`. Two changes:
* The patch rule is modular here (numerics adapted from
  *Robust Euclidean tensor costs and coefficient lower bounds for arithmetic circuits*).
* We use a grammar generating open disk maps via balanced multisets of finite local
  records. This gives a particularly simple interface on the computation side,
  without isomorphism classes or multiplicity factors.
This file states the compression theorem. It is a pointwise statement, for any tuple
of small disk maps ("slabs") and any setting of all their terminal bits, and for *one*
external dyadic factor on the whole tuple. It applies even if the tuple is assembled
from terms in some larger sum. The compressed data works for all such evaluations
(only a bound on the total number of terminals is fixed).
-/
structure _root_.Nat.Slab b where
  V : Type
  [finite : Finite V]
  G : Map V
  terminal : V → Option (Fin b)
  panel : G.Panel terminal
  rule : V → LocalRule
  bit : (v : V) → (rule v).state → Bool
attribute [instance] Nat.Slab.finite
variable {b : ℕ} (s₁ : b.Slab)
structure _root_.Nat.Slab.Small n w where
  size : Nat.card s₁.V ≤ n
  small v : s₁.rule v |>.Small w
theorem _root_.Nat.Slab.Small.mono {s₁ : b.Slab} {n w n' w'} :
    s₁.Small n w → n ≤ n' → w ≤ w' → s₁.Small n' w' := fun h hn hw =>
  ⟨h.size.trans hn, fun v => h.small.infer1.mono hw⟩
def _root_.Nat.Slab.value (x₁ : FnB b.Fin) :=
  ∑ᶠ u,
    if
        s₁.G.Match (s₁.rule.messages u) ∧
          ∀ v i, s₁.terminal v = Option.some i → s₁.bit v u.infer1 = x₁ i then
      ∏ᶠ v, (s₁.rule v).wt u.infer1
    else 0
structure _root_.Nat.Kit.Tiny (L : Nat.Kit b₁ D₁) width height where
  records : Nat.card L.R ≤ 2 ^ width
  charge r d : |L.charge r d| ≤ 2 ^ height
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Compression
    (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) z t {A : Type} {b : FnN A}
    (S : ∀ a, Nat.Slab _) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  costGate : CostGate D
  slope d : |costGate.slope d| ≤ 1
  limit d : |costGate.limit d| ≤ s.D
  kit a : Nat.Kit ..
  tiny a : Nat.Kit.Tiny (kit a) (s.B (t + 100)) <| s.B 1
  near {I : Type} [Fintype I] (a : I → A) (h : ∑ i, b (a i) ≤ s.N * s.B z)
    (x : ∀ i, Fin (b _) → Bool) j (hj : j ≤ 0) :
    Real.Near (Nat.diagonalErr (s.N * s.B z * s.B 1)) (2 ^ j * ∏ i, (S _).value (x i))
        (costGate.bundleValue (kit <| a ·) x j) ∧
      ∀ (c : ∀ i, kit _ |>.Cfg <| x i),
        let cost := ∑ i, (kit (a i)).cost (c i).rows
        costGate.Accept j cost →
          ∑ i, (c i).rows.card ≤ s.N * s.B z * s.B 1 ∧
            -s.D ≤ costGate.exponent j cost ∧ costGate.exponent j cost ≤ 0
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Compression.finite
def _root_.Diagonal.HasCompression :=
  ∀ p z t,
    100 ≤ t →
      ∃ T,
        ∀ s,
          T ≤ s.T →
            ∀ {A} {b : FnN A} (S : Nat.Slab.Each b) (_ : ∀ a, 0 < b a)
              (_ : ∀ a, S a |>.Small (s.B p) <| s.B t),
              Nonempty <|
                OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Compression s z t S
end
section
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarProject.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarZipper.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {b₁}
section
def _root_.Nat.Knit.mass (L : Nat.Knit b₁ D₁) (base : ℕ) (m : Multiset L.R) :=
  m.map (base ^ L.heat ·) |>.sum
structure _root_.Nat.Knit.Proj (U L : Nat.Knit b₁ D₁) where
  forget : U.R → L.R
  terminal r : L.terminal (forget r) = U.terminal r
  bit r : L.bit (forget r) = U.bit r
  charge r : L.charge (forget r) = U.charge r
  heat r : L.heat (forget r) = U.heat r
  compatible {r s i j} :
    U.sock r i = (U.sock s j).swap → L.sock (forget r) i = (L.sock (forget s) j).swap
section
variable {U L : Nat.Knit b₁ D₁} (p : U.Proj L) {x} (c : U.Cfg x)
theorem _root_.Nat.Knit.Proj.cost_map m : L.cost (m.map p.forget) = U.cost m := by
  simp [Nat.Knit.cost, p.charge]
theorem _root_.Nat.Knit.Proj.valid_iff {m} :
    U.Valid x m ↔ m.Bal U.sock ∧ L.Valid x (m.map p.forget) := by
  constructor
  intro (.mk h hr he)
  use h
  constructor
  obtain ⟨W, _, f, rfl⟩ := m.exists_tab
  all_goals simp_all [bal_tab, Nat.Knit.roots, Nat.Knit.Exposes, p.terminal, p.bit]
  exact .intro _ fun xc => p.compatible (h.choose_spec xc)
  exact fun h ⟨_, hr, he⟩ => by constructor <;> simp_all
      [Nat.Knit.roots, Nat.Knit.Exposes, p.terminal, p.bit]
def _root_.Nat.Knit.Proj.cfg : L.Cfg x :=
  .mk _ (p.valid_iff.mp c.valid).2
theorem _root_.Nat.Knit.Proj.rows_cfg : (p.cfg c).rows = c.rows.map p.forget :=
  rfl
theorem _root_.Nat.Knit.Proj.equiv_fiber [Finite β] c {f} (hf : Function.multisetTab f = c.rows)
    {G : Map β} :
    G.Match (Function.onPorts L.sock f) →
      ∃ e :
        { g // (∀ v, p.forget (g v) = f v) ∧ G.Match (Function.onPorts U.sock g) } ≃
          { u : U.Cfg x // p.cfg u = c },
        ∀ g, (e g).1.rows = Function.multisetTab g.1 := fun hm => by
          have hv g (hg : ∀ v, p.forget (g v) = f v) : U.Valid x (Function.multisetTab g)
              ↔ G.Match ..
          simp [p.valid_iff, hg, hf, c.valid, bal_tab]
          refine .intro ?_ (by solve_by_elim)
          exact fun ⟨H, h⟩ => by rwa [hm.unique (funext hg ▸ fun xc => p.compatible (h xc) : H.Match
              (L.sock.onPorts f)) <| c.valid.sock_inj hf]
          use Equiv.ofBijective (fun g => .mk ⟨_, hv.infer1 g.2.1 |>.mpr g.2.2⟩ ?_) ?_, fun _ => rfl
          apply Nat.Knit.Cfg.ext
          change Function.multisetTab.infer1.map _ = _
          simp [g.2.1, hf]
          refine ⟨fun g g' h => Subtype.ext <| Function.Injective.tab_ext
            (c.valid.inj hf) g.2.1 g'.2.1 (by grind), ?_⟩
          intro ⟨u, hu⟩
          let ⟨g, hg, hf'⟩ := Eq.exists_tab_of_map_eq
              <| congrArg Nat.Knit.Cfg.rows hu |>.trans hf.symm
          use ⟨g, hf', (hv.infer1 hf').mp (hg.symm ▸ u.valid)⟩, by simp_all
end
structure _root_.Nat.Kit.Refines (U L : Nat.Kit b₁ D₁) extends U.toKnit.Proj L.toKnit where
  wt r : L.wt (forget r) = U.wt r
  bijective x : Function.Bijective <| toProj.cfg (x := x)
def _root_.Function.SameMatches (s : D₁ → Port → Socket β) (t : D₁ → Port → Socket ℕ) :=
  ∀ {x i y j}, s x i = (s y j).swap ↔ t x i = (t y j).swap
theorem _root_.Function.recode [Finite D₁] (s : D₁ → Port → Socket β) (P : FnP D₁) :
    ∃ t,
      s.SameMatches t ∧
        (∀ x i, Max.max (t x i).1 (t x i).2 < Nat.card D₁ * 16) ∧
          ∀ x, P x → ∀ i, Max.max (t x i).1 (t x i).2 < Nat.card { x // P x } * 8 := by
  have auxLemma {D₁ Y} [Finite D₁] [Finite Y] f (g : Y → β) :
    ∃ enc, Set.InjOn enc (Set.range f) ∧ (∀ x, enc (f x) < _) ∧ ∀ y, enc (g y) < Nat.card Y
  classical
  let := (Equiv.sumCongr (Finite.equivFin Y) (Finite.equivFin D₁)).trans finSumFinEquiv
  let P k n := ∃ i, i.elim g f = k ∧ (this i).val = n
  let enc k := if h : ∃ n, P k n then Nat.find h else 0
  have first i : P.infer1 (enc _) ∧ enc _ ≤ _
  have : P .. := ⟨i, rfl, rfl⟩
  unfold enc
  rw [dif_pos (.intro _ this)]
  use Nat.find_spec _, Nat.find_min' _ this
  refine
    ⟨enc, ?_, fun x => first (.inr x) |>.2.trans_lt (this _).isLt, fun y =>
      first (.inl y) |>.2.trans_lt (Finite.equivFin Y y).isLt⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ he
  let ⟨i, hi, ei⟩ := first (.inr x) |>.1
  let ⟨j, hj, ej⟩ := first (.inr y) |>.1
  obtain := this.injective (Fin.ext (ei.trans (he.trans ej.symm)))
  simp_all
  let (z : D₁ × Port × Bool) := if z.2.2 then s z.1 z.2.1 |>.1 else s z.1 z.2.1 |>.2
  let ⟨enc, hi, ha, he⟩ := auxLemma this fun z : Subtype P × _ => this (z.1, z.2)
  simp_all
  refine ⟨fun x i => (enc (s x i).1, enc (s x i |>.2)), ?_, ?_, ?_⟩
  intro
  have h x i : _ ∈ Set.range this := .intro (x, (i, Bool.true)) rfl
  have g x i : _ ∈ Set.range this := .intro (x, (i, Bool.false)) rfl
  grind [Set.InjOn]
  have : Nat.card (Subtype P) ≤ _ := Subtype.val_injective.card_le_card_of_injective
  grind
  grind
def _root_.Socket.pair : Socket D₁ → Socket β → Socket (D₁ × β) := fun s t =>
  ((s.1, t.1), (s.2, t.2))
theorem _root_.Socket.pair_swap {K} {a c : Socket K} {b d : Socket ℕ} :
    a.pair b = (c.pair d).swap ↔ a = c.swap ∧ b = d.swap := by
  simp [Prod.ext_iff]
  tauto
structure _root_.Nat.Deck b D extends Nat.Knit b D where
  rule : R → LocalRule
  cheap r s : |(rule r).wt s| ≤ 1
variable (L : Nat.Deck b₁ D₁)
def _root_.Nat.Deck.full : b₁.Kit D₁
    where
  R := (r : L.R) × (L.rule r).state
  terminal w := L.terminal w.1
  bit w := L.bit w.1
  K := _
  sock w i := Socket.pair (L.sock w.1 i) <| L.rule w.1 |>.msg w.2 i
  pos := L.pos
  sound := by
    intro V _ hne G f hm hr
    let g v := f v |>.1
    let ⟨hi, hp⟩ :=
      L.sound hne G g (fun d => (Socket.pair_swap.mp (hm d)).1) <| by simpa using hr
    exact ⟨fun d e h => hi (congrArg (fun p => (p.1.1, p.2.1)) h), by assumption⟩
  charge w := L.charge w.1
  heat w := L.heat w.1
  wt w := L.rule w.1 |>.wt w.2
  cheap w := L.cheap ..
def _root_.Nat.Deck.proj : L.full.toKnit.Proj L.toKnit :=
  ⟨fun w => w.1, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h =>
    Socket.pair_swap.mp h⟩
variable {V x}
def _root_.Nat.Deck.weight (c : L.Cfg x) :=
  ∑ᶠ u : { u // L.proj.cfg u = c }, L.full.weight u.1.rows
open Classical in
theorem _root_.Nat.Deck.weight_eq [Finite V] (c : L.Cfg x) {f} (hf : f.multisetTab = c.rows)
    {G : Map V} : G.Match (L.sock.onPorts f) → L.weight c =
      ∑ᶠ s,
        if G.Match (Function.messages (L.rule∘f) s) then ∏ᶠ v, (L.rule (f v)).wt (s v) else 0 :=
            fun hm => by
          let ⟨e, he⟩ := L.proj.equiv_fiber c hf hm
          let lift (s : { s // G.Match <| Function.messages _ s }) :
            { g // (∀ v, L.proj.forget (g v) = f v) ∧ G.Match (L.full.sock.onPorts g) }
          use fun v => ⟨f v, s.1 v⟩
          exact ⟨fun _ => rfl, fun d => Socket.pair_swap.mpr ⟨hm d, s.2 d⟩⟩
          let := Fintype.ofFinite
          simp only [Nat.Deck.weight, ←
            finsum_comp_equiv
              ((Equiv.ofBijective _
                    (by
                      constructor
                      intro s t h
                      ext v
                      exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h v))
                      intro ⟨g, hg, h⟩
                      obtain ⟨s, rfl⟩ : ∃ s : ∀ v, (L.rule (f v)).state, g = fun ξ₁ => ⟨_, s ξ₁⟩ :=
                        funext hg ▸ .intro (fun v => (g v).2) rfl
                      exact .intro ⟨s, fun d => Socket.pair_swap.mp (by solve_by_elim) |>.2⟩ rfl :
                      Function.Bijective lift)).trans
                e),
            finsum_eq_if.symm, finsum_subtype_eq_finsum_cond.infer1.symm]
          congr with
          erw [he, Nat.Kit.weight, Multiset.map_tab, finprod_eq_prod_of_fintype]
          rfl
open Classical
variable [Fintype β] {X Y₁ : TyOn β} [Fintype.Each X] [Fintype.Each Y₁]
theorem _root_.Grammar.sum_pi_fiber [AddCommMonoid I₂] (π : ∀ i, Y₁ i → _) (g : _ → I₂) :
    ∑ y, g y = ∑ x : ∀ i, X i, ∑ y : ∀ i, { y // π i y = x i }, g (y · |>.1) := by
  rw [← (Equiv.sigmaFiberEquiv fun y i => π i y.infer1).sum_comp, Fintype.sum_sigma]
  congr with
  exact
    Fintype.sum_equiv
      ⟨fun y i => .mk _ <| y.2.congrFun i, fun y => .mk _ <| funext
          (y · |>.2), fun _ => rfl, fun _ =>
        rfl⟩
      _ _ fun _ => rfl
def _root_.CostGate.coeff : CostGate D₁ → ℤ → FnR (FnZ D₁) := fun C j q =>
  if C.Accept j q then 2 ^ C.exponent j q else 0
attribute [simp] Nat.Knit.exposes_tab Nat.Knit.Proj.cost_map Nat.Knit.Proj.rows_cfg
theorem _root_.Nat.Deck.bundle_eq {b : FnN β} (L : ∀ i, Nat.Deck ..) (C : CostGate D₁)
    (x : ∀ i, Fin (b i) → Bool) j :
    C.bundleValue (L · |>.full) x j =
      ∑ c : ∀ i, (L i).Cfg (x i),
        C.coeff j (∑ i, (L i).cost (c i).rows) * ∏ i, (L i).weight (c i) := by
  rw [CostGate.bundleValue, Grammar.sum_pi_fiber (L · |>.proj.cfg)]
  congr with
  simp_rw [Nat.Deck.weight, finsum_eq_sum_of_fintype, Fintype.prod_sum, Int.cast_sum,
    Finset.mul_sum]
  congr with u
  simp_all [CostGate.coeff, (u _).2.symm]
end
variable {T I : Type} {k₁ : FnN I} {n} (W : Nat.Window b₁ n) (w₁ : ∀ i, b₁.Window (k₁ i))
theorem _root_.Map.Match.transfer [Finite β] [Finite I] {H : Map I}
    {sock : T → Port → Socket D₁} {f g} (hf : G₁.Match (sock.onPorts f))
    (hg : H.Match (sock.onPorts g)) (he : f.multisetTab = g.multisetTab)
    {terminal : T → Option (Fin b₁)} (hi : Function.Injective (sock.onPorts f)) (hp : G₁.Panel
        (terminal ∘ f)) : Function.Injective (sock.onPorts g) ∧ H.Panel (terminal ∘ g) := by
  let ⟨e, he⟩ := Multiset.tab_eq_iff.mp he.symm
  obtain rfl := funext he
  have : Function.Injective <| _ ∘ Function.onDart e
  exact hi.comp <| fun _ => by simp
  refine
    hg.unique
        (by
          intro d
          simpa [Map.rename, Function.onDart] using hf (e d.1,d.2) :
          (G₁.rename e.symm).Match <| _ ∘ Function.onDart e)
        this ▸
      ⟨this, .mk ?_ (fun i => ⟨e.symm (hp.root i), ?_, ?_⟩) ?_ ?_⟩
  simp [Map.Preconn, e.symm.surjective.forall]
  intros
  apply hp.preconn.infer2 |>.map
  intro d
  simpa [Map.rename] using (G₁.rename e.symm).reach_flip (e.symm d.1, d.2)
  simpa using hp.terminal_root i
  exact fun w hw => by simp [← hp.eq_root hw]
  exact fun w hw => by simp [Map.rename, hp.stub.infer1 hw]
  intro r hr
  have hd := hp.disk_of.infer1 hr
  intro u hu
  have : Function.totalArea (u ∘ Function.onDart e.symm) = u.totalArea :=
    finsum_comp_equiv e.symm (f := u.vertexArea)
  simpa [this.symm, Function.comp_def, Function.onDart] using
    hd (u ∘ Function.onDart e.symm)
      <| .mk (fun v => hu.sum.infer1) fun d hd => by
        simpa [Map.rename] using hu.neg (e.symm d.1, d.2) (by grind)
theorem _root_.Multiset.Bal.count_eq [DecidableEq T] {sock : T → Port → Socket D₁} {m}
    (h : Multiset.Bal sock m) {x y p q} :
    (∀ z i, sock z i = sock x p → z = x ∧ i = p) →
      (∀ z i, sock z i = sock y q → z = y ∧ i = q) →
        sock y q = (sock x p).swap → m.count x = m.count y := fun hx hy he => by
          classical
          obtain ⟨V, _, f, rfl⟩ := m.exists_tab
          have aux {x p} (hx : ∀ y q, sock y q = sock x p → y = x ∧ q = p) :
            (sock.sockets f.multisetTab).count (sock x p) = f.multisetTab.count x
          simp only [Diagonal.sockets_tab, Multiset.count_tab]
          exact
            Nat.card_congr
              { toFun d := ⟨d.1.1, by grind⟩
                invFun i := ⟨(i.1, p), by grind⟩
                left_inv := by grind }
          simpa [aux hx, ← aux hy, he, show _ = _ from h] using
            (sock.sockets f.multisetTab).count_map_eq_count' Prod.swap Prod.swap_injective
              (sock x p).swap
def _root_.Function.diagonalFits (φ : I → I) (s : I → Socket D₁) :=
  ∀ i, s (φ i) = (s i).swap
def _root_.Nat.Window.Inside (s : _ → Socket D₁) :=
  ∀ d ∉ Set.range W.stub, s (W.G.flip d) = (s d).swap
theorem _root_.Nat.Window.flip_out {d} :
    d ∉ Set.range W.stub → W.G.flip d ∉ Set.range W.stub := fun hd ⟨s, h⟩ =>
  hd ⟨s, by simpa [W.fixed] using congrArg W.G.flip h⟩
abbrev _root_.Function.Stubs (k : FnN I) :=
  (i : I) × Fin (k i)
abbrev _root_.Nat.Window.Vert :=
  (i : I) × (w₁ i).V
abbrev _root_.Dart.windowInc i : Dart (w₁ i).V → Dart (Nat.Window.Vert w₁) :=
  Dart.embedDart (V := (w₁ · |>.V)) i
theorem _root_.Nat.Window.embedStub_injective : Function.Injective <| Sigma.windowEmbedStub w₁ := by
  rintro ⟨i⟩ ⟨j⟩ h
  cases congrArg (·.1.1) h
  grind [w₁ i |>.inj, Sigma.mapEmbedStub]
theorem _root_.Nat.Window.stub_bijective {p : Dart (Nat.Window.Vert w₁) → Prop}
    (hp : ∀ i d, p d.embedDart ↔ d ∈ Set.range (w₁ i).stub) :
    ∃ e : k₁.Stubs ≃ Subtype p, ∀ s, ↑(e s) = Sigma.windowEmbedStub w₁ s := by
  use (Equiv.ofBijective fun s => .mk s.windowEmbedStub.infer1
      <| hp.infer2 |>.mpr ⟨_, rfl⟩) ?_, fun _ =>
    rfl
  refine ⟨fun _ _ h => Nat.Window.embedStub_injective w₁
      <| congrArg Subtype.val h, fun ⟨⟨⟨i, v⟩, p'⟩, h⟩ => ?_⟩
  let ⟨s, he⟩ := hp i (v, p') h
  use .mk i s
  grind [Sigma.mapEmbedStub]
theorem _root_.Multiset.InBal.inBal_boundary [Finite I]
    {s : Dart (Nat.Window.Vert w₁) → Socket D₁} (p : Socket D₁ → Prop) : (∀ k₁, p k₁.swap ↔ p k₁) →
        (∀ i d, p (s (d.embedDart i)) ↔ d ∈ Set.range (w₁ i).stub) → s.multisetTab.InBal →
        Multiset.InBal (Function.multisetTab (s ∘ Sigma.windowEmbedStub w₁)) :=
  fun hp h hb => by classical
    have : Multiset.InBal <| s.multisetTab.filter p
    rw [Multiset.InBal]
    nth_rw 2 [hb.symm]
    rw [Multiset.filter_map]
    simp_all [Prod.swap]
    rw [Multiset.filter_tab] at this
    let ⟨e, he⟩ := Nat.Window.stub_bijective w₁ (p := p ∘ s) h
    convert this
    exact Multiset.tab_eq_iff.mpr ⟨e, by simp_all⟩
theorem _root_.Nat.Window.match_glue_iff (φ : k₁.Stubs → k₁.Stubs) (hinv : φ.Involutive)
    (s : Dart (Nat.Window.Vert w₁) → Socket D₁) :
    (hinv.windowGlue w₁ φ).Match s ↔
      (∀ i, (w₁ i).Inside (s ∘ Dart.windowInc w₁ i)) ∧
        φ.diagonalFits (s ∘ Sigma.windowEmbedStub w₁) := by
  constructor
  refine fun h => ⟨fun i d hd => by simpa
      [Function.Involutive.flip_other _ _ _ _ _ hd] using h d.embedDart, ?_⟩
  intro
  simpa [Function.Involutive.windowGlue, Map.join_flip_stub] using h Sigma.windowEmbedStub.infer2
  refine fun ⟨hi, hf⟩ => Map.stub_cases (w₁ · |>.stub) (by simpa
      [Function.Involutive.windowGlue, Map.join_flip_stub]) ?_
  simp_all [Function.Involutive.flip_other _ _ _ _ _ _, Nat.Window.Inside]
variable {k : FnN T} (w : ∀ t, Nat.Window b₁ (k t)) (edge : ∀ t, Fin (k t) → Socket D₁)
  (f : I → T)
def _root_.Grammar.Zipper.rows (t : T) : Multiset <| Nat.Window.Vert w :=
  Function.multisetTab <| Sigma.mk t
abbrev _root_.Grammar.Zipper.Key (K : Type) :=
  Dart (Nat.Window.Vert w) ⊕ K
def _root_.Grammar.Zipper.external (s : Socket D₁) : Socket <| Grammar.Zipper.Key w D₁ :=
  (.inr s.1, .inr s.2)
open Classical in
def _root_.Dart.zipperSocket t d :=
  if h : d ∈ Set.range (w t).stub then Grammar.Zipper.external w <| edge t h.choose
  else (.inl d.windowInc, .inl (Dart.windowInc w t <| w t |>.G.flip d))
def _root_.Nat.Window.Vert.zipperSock (r : Nat.Window.Vert w) p :=
  Dart.zipperSocket w edge r.1 (r.2, p)
theorem _root_.Dart.zipperInside t : (w t).Inside (Dart.zipperSocket w edge t) :=
    fun d hd => by simp [Dart.zipperSocket, hd, w.infer1.flip_out]
def _root_.Grammar.Zipper.leader : T → Nat.Window.Vert w := fun t =>
  .mk t Classical.ofNonempty
open Classical in
def _root_.Multiset.zipperPack (m : Multiset <| _) :=
  (m.filter fun r => Grammar.Zipper.leader w r.1 = r).map Sigma.fst
open Classical
theorem _root_.Grammar.Zipper.count_pack m t :
    (Multiset.zipperPack w m).count t = m.count (Grammar.Zipper.leader w t) := by
  rw [Multiset.zipperPack, Multiset.count_map, Multiset.filter_filter,
    Multiset.count_eq_card_filter_eq]
  grind [Multiset.filter_congr, Grammar.Zipper.leader]
theorem _root_.Multiset.count_flat (m : Multiset T) r :
    (m.bind <| Grammar.Zipper.rows w).count r = m.count r.1 := by
  induction m using Multiset.induction_on
  simp
  simp_all [add_comm, Multiset.count_cons, Grammar.Zipper.rows, Multiset.count_tab]
  obtain ⟨s,v⟩ := r
  split
  rename_i h
  subst h
  simp
  simp_all [ne_comm]
theorem _root_.Grammar.Zipper.flat_pack {m} :
    Multiset.Bal (Nat.Window.Vert.zipperSock w edge) m →
      (m.zipperPack w).bind (Grammar.Zipper.rows w) = m := by
  have auxLemma {n} (w : Nat.Window ..) {P : _ → Prop} (hs : P.Each w.stub)
    (ho : ∀ d ∉ Set.range w.stub, P d) d : P d
  grind
  intro h
  ext ⟨t⟩
  rw [Multiset.count_flat, Grammar.Zipper.count_pack]
  apply w t |>.conn .. |>.const fun v => m.count.infer1
  refine auxLemma.infer1 (fun i => by rw [w.infer1.fixed]) fun d hd => ?_
  have := w t |>.flip_out hd
  refine h.count_eq ?_ ?_ <| d.zipperInside w edge t hd
  all_goals grind [Dart.zipperSocket, Nat.Window.Vert.zipperSock, Grammar.Zipper.external]
abbrev _root_.Grammar.Zipper.windows i :=
  w <| f i
abbrev _root_.Grammar.Zipper.present (v : Nat.Window.Vert <| Grammar.Zipper.windows w f) :
    Nat.Window.Vert w :=
  .mk _ v.2
theorem _root_.Grammar.Zipper.tab_present [Finite I] :
    Function.multisetTab (Grammar.Zipper.present w f) =
      f.multisetTab.bind (Grammar.Zipper.rows w) := by
  simp [Multiset.tab_sigma, Multiset.bind]
  rfl
abbrev _root_.Sigma.zipperStubs (s : Function.Stubs fun i => k _) :=
  edge (f s.1) s.2
theorem _root_.Grammar.Zipper.sock_stub s :
    Function.onPorts (Nat.Window.Vert.zipperSock w edge) (Grammar.Zipper.present w f)
        (Sigma.windowEmbedStub _ s) =
      Grammar.Zipper.external w (s.zipperStubs edge f) := by
  let := f s.1
  change Dart.zipperSocket w edge this (w.infer1.stub s.2) = _
  grind [Dart.zipperSocket, w this |>.inj]
theorem _root_.Function.Involutive.matches_glue {φ} (hinv : φ.Involutive) (hφ :
    Function.diagonalFits φ (Sigma.zipperStubs edge f)) : (hinv.windowGlue _ φ).Match
        (Function.onPorts (Nat.Window.Vert.zipperSock w edge) (Grammar.Zipper.present w f)) := by
  rw [Nat.Window.match_glue_iff]
  refine ⟨fun i => Dart.zipperInside w edge _, fun s => ?_⟩
  simp [Grammar.Zipper.sock_stub, hφ s]
  rfl
open Classical
abbrev _root_.Nat.Boundary (_φ : k₁.Stubs → k₁.Stubs) l :=
  k₁.Stubs → Fin (2 ^ l)
def _root_.Nat.Boundary.get {φ : k₁.Stubs → k₁.Stubs} (y : Nat.Boundary φ b₁) i
    (s : Fin <| k₁ i) : Socket ℕ :=
  (y <| .mk i s, y <| φ <| .mk i s)
def _root_.Nat.Window.part (r : W.V → LocalRule) : FnZ <| n.Fin → Socket ℕ :=
  W.G.partition r W.stub
variable [Fintype I] (L : Nat.Knit b₁ D₁) {x} (m : Multiset T)
theorem _root_.Function.Involutive.windowFactor {φ} (hinv : φ.Involutive) {l}
    (r : Nat.Window.Vert w₁ → LocalRule) (h : ∀ v, r v |>.Small l) :
    (∑ᶠ s : (v : Nat.Window.Vert w₁) → r v |>.state,
        if (hinv.windowGlue w₁ φ).Match (Function.messages r s) then ∏ᶠ v, (r v).wt (s v)
        else 0) =
      ∑ y : l.Boundary φ, ∏ i, (w₁ i).part (fun ξ₁ => r <| .mk i ξ₁) (y.get i) := by
  have auxLemma s (hsmall : ∀ d, (s d |>.1) < _) (r : ℤ) :
    ((if (hinv.windowGlue w₁ φ).Match s then r else 0) =
      ∑ y : Nat.Boundary ..,
        if (∀ i, w₁.infer1.G.Matched w₁.infer1.stub (y.get i) <| s ∘ Dart.windowInc w₁ i) then r
        else 0)
  let : l.Boundary φ := (fun ξ₁ => .mk _ <| hsmall (Sigma.windowEmbedStub w₁ ξ₁))
  rw [Fintype.sum_eq_single this]
  · congr
    simp [Nat.Window.match_glue_iff]
    constructor
    · rintro ⟨hi, hf⟩ i
      exact ⟨hi i, fun j => Prod.ext rfl (congrArg Prod.fst <| hf <| .mk i j).symm⟩
    · intro h
      refine
        .intro (h · |>.flip) fun d =>
          Trans.trans (h.infer1.leg _)
            (by
              simp [Nat.Boundary.get, hinv d]
              exact congrArg Prod.swap ((h d.1).leg d.2).symm)
  ·
    exact fun z hz =>
      ite_eq_right fun h =>
        hz (funext fun d => Fin.ext (congrArg Prod.fst ((h d.1).leg d.2)).symm)
  let (i : I) := Fintype.ofFinite (w₁ i).V
  let (v : _) := Fintype.ofFinite (r v).state
  simp_rw [finsum_eq_sum_of_fintype, fun s => auxLemma (r.messages s) fun d => h d.1 |>.fst ..]
  rw [Finset.sum_comm]
  congr with
  simp_rw [Nat.Window.part, Map.partition_eq, Fintype.prod_sum]
  apply Fintype.sum_equiv <| Equiv.piCurry fun i v => r ⟨i, v⟩ |>.state
  intro
  rw [Fintype.prod_ite_zero, finprod_eq_prod_of_fintype, Fintype.prod_sigma]
  rfl
def _root_.Nat.Knit.terms (m : Multiset L.R) :=
  ∑ i, Multiset.count (Option.some i) (m.map L.terminal)
theorem _root_.Nat.Knit.exposes_bind f :
    L.Exposes x (m.bind f) ↔ ∀ i ∈ m, L.Exposes x <| f i := by
  grind [Nat.Knit.Exposes, Multiset.mem_bind]
variable [Finite T]
theorem _root_.Grammar.finite_card_list {f : D₁ → List T} (hf : Function.Injective f) {n}
    (hn : ∀ y, (f y).length ≤ n) : Finite D₁ ∧ Nat.card D₁ ≤ (Nat.card T + 1) ^ n := by
  let read y (i : n.Fin) := (f y)[i.val]?
  have : read.Injective
  refine fun y z h => hf <| List.ext_getElem? fun i => ?_
  by_cases he : i < n
  exact h <| .mk i he
  grind
  exact ⟨Finite.of_injective.infer1 this, by simpa
      [Nat.card_fun] using Nat.card_le_card_of_injective.infer1 this⟩
theorem _root_.Grammar.card_soups {Z : TyOn I} [Finite.Each Z]
    (hm : ∀ i, Nat.card (Z i) ≤ b₁) {f : D₁ → Multiset.Each Z} (hf : f.Injective) {n}
    (hn : ∀ y, ∑ i, (f y i).card ≤ n) : Nat.card D₁ ≤ (b₁ + 2) ^ (n + Fintype.card I) := by
  let key i := Finite.equivFin.infer1 |>.toEmbedding.trans (Fin.castLEEmb (hm i))
  let := fun y i => ((f y i).map (key i)).toList
  let enc (is : List I) y := is.flatMap fun i => (this y i).map Option.some ++ [Option.none]
  have read is y z (h : enc is y = enc is z) : ∀ i ∈ is, this y i = this z i
  induction is
  simp
  simp [enc] at h
  have aux {a b : List b₁.Fin} {c d} :
    a.map Option.some ++ Option.none :: c = b.map Option.some ++ Option.none :: d → a = b ∧ c = d
  induction a generalizing b <;> cases b <;> grind
  rename_i i is ih
  simpa using And.intro (aux h).1 (ih (aux h).2)
  refine
    show b₁ + 2 = Nat.card (Option b₁.Fin) + 1 by simp ▸
      (Grammar.finite_card_list
          (fun y z h =>
            (by intro y z h
                refine hf <| funext fun i => Multiset.map_injective key.infer1.injective ?_
                simpa [this] using congrArg Multiset.ofList (h.congrFun i) : this.Injective) <|
              funext fun i => read _ y z h i (by simp) : (enc Finset.univ.toList).Injective)
          ?_).2
  simp_all [this, enc, Finset.sum_add_distrib]
end
variable {I₁ : Type}
section
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarReplace.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarReset.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarExpand.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
section
open Classical
structure _root_.Nat.CutDeck b D rate «cap» extends Nat.Deck b D where
  Id : Type
  (name part : R → Id)
  peer : K → Id
  own r p : peer (sock r p).fst = part r
  guarantee {V} [Finite V] {x f} (hv : toKnit.Valid x f.multisetTab) {G : Map V} :
    G.Match (sock.onPorts f) →
      Function.Injective (name ∘ f) ∧ G.Cut (name ∘ f) (part ∘ f) rate «cap»
section
variable {b rate «cap» x} (L : Nat.CutDeck b D₁ rate «cap»)
def _root_.Nat.CutDeck.outer (s : Socket L.K) :=
  L.peer s.1 ≠ L.peer s.2
theorem _root_.Nat.CutDeck.outer_iff {V} {G : Map V} {f}
    (hm : G.Match (L.sock.onPorts f)) d :
    L.outer (L.sock.onPorts f d) ↔ L.part (f d.1) ≠ L.part (f (G.flip d |>.1)) := by
  simp [Nat.CutDeck.outer, show (L.sock.onPorts ..).2 = _ from congrArg Prod.fst hm.infer1.symm,
    L.own]
structure _root_.Nat.CutDeck.Layout where
  k : ℕ
  W : b.Window k
  row : W.V → L.R
  id : L.Id
  part v : L.part (row v) = id
  leader : ∃ v, L.name (row v) = id
  term v : W.terminal v = L.terminal (row v)
  small : Nat.card W.V ≤ «cap»
  cross d : L.outer (L.sock.onPorts row d) ↔ d ∈ Set.range W.stub
  inside : W.Inside (L.sock.onPorts row)
  lift : W.G.OpenLift <| List.ofFn W.stub
  pos : (∀ v, W.terminal v = Option.none) → 0 < k
@[ext]
structure _root_.Nat.CutDeck.Desc where
  rows : Multiset L.R
  spec : ∃ a : L.Layout, a.row.multisetTab = rows
variable (d₁ : L.Desc) {L}
def _root_.Nat.CutDeck.Desc.layout :=
  d₁.spec.choose
abbrev _root_.Nat.CutDeck.Desc.k :=
  d₁.layout.k
abbrev _root_.Nat.CutDeck.Desc.W : b.Window d₁.k :=
  d₁.layout.W
variable (v₁ : d₁.W.V)
abbrev _root_.Nat.CutDeck.Desc.row :=
  d₁.layout.row v₁
theorem _root_.Nat.CutDeck.Desc.tab_row : d₁.row.multisetTab = d₁.rows :=
  d₁.spec.choose_spec
def _root_.Nat.CutDeck.Desc.edge s :=
  L.sock.onPorts d₁.row (d₁.W.stub s)
abbrev _root_.Nat.CutDeck.Desc.rule :=
  L.rule <| d₁.row v₁
abbrev _root_.Nat.CutDeck.Desc.size :=
  d₁.rows.card
abbrev _root_.Nat.CutDeck.Desc.terms :=
  L.terms d₁.rows
abbrev _root_.Nat.CutDeck.Desc.mass q :=
  L.mass q d₁.rows
abbrev _root_.Nat.CutDeck.Desc.cost :=
  L.cost d₁.rows
theorem _root_.Nat.CutDeck.Desc.card : Nat.card d₁.W.V = d₁.size := by
  grind [d₁.tab_row, Function.card_tab]
def _root_.Nat.CutDeck.Desc.small :=
  d₁.card ▸ d₁.layout.small
def _root_.Nat.CutDeck.Desc.size_pos :=
  d₁.card ▸ Nat.card_pos
theorem _root_.Nat.CutDeck.Desc.terms_zero : d₁.terms = 0 → ∀ v, d₁.W.terminal v = Option.none := by
  simp [Nat.Knit.terms, d₁.tab_row.symm, d₁.layout.term]
  exact fun h v => by cases he : L.terminal _ <;> grind
instance : Finite L.Desc :=
  Grammar.finite_card_list
      ((Function.LeftInverse.injective (g := (↑)) fun _ => (by simp) :
            Multiset.toList.Injective).comp
        fun _ _ => Nat.CutDeck.Desc.ext)
      (by simpa using Nat.CutDeck.Desc.small) |>.1
def _root_.Multiset.cutDeckFlat (p : Multiset L.Desc) :=
  p.bind Nat.CutDeck.Desc.rows
section
variable (d : I₁ → L.Desc)
abbrev _root_.Function.cutDeckArity i :=
  d i |>.k
abbrev _root_.Function.cutDeckWindows i : b.Window (d.cutDeckArity i) :=
  d i |>.W
abbrev _root_.Function.cutDeckPresent (v : Nat.Window.Vert d.cutDeckWindows) :=
  d v.1 |>.row v.2
theorem _root_.Nat.CutDeck.tab_present [Finite I₁] :
    d.cutDeckPresent.multisetTab = d.multisetTab.cutDeckFlat := by
  simp [Multiset.tab_sigma, Multiset.cutDeckFlat, Multiset.bind, (d · |>.tab_row)]
  rfl
abbrev _root_.Function.cutDeckStubs (s : d.cutDeckArity.Stubs) :=
  d s.1 |>.edge s.2
def _root_.Function.cutDeckCross i p :=
  d i |>.layout.cross p
theorem _root_.Function.glue_match {φ} (hinv : φ.Involutive) :
    Function.diagonalFits φ d.cutDeckStubs →
      (hinv.windowGlue _ φ).Match (L.sock.onPorts d.cutDeckPresent) :=
  fun hφ => Nat.Window.match_glue_iff .. |>.mpr ⟨(d · |>.layout.inside), hφ⟩
variable [Finite I₁] (hv : L.Valid x d.multisetTab.cutDeckFlat)
theorem _root_.Function.bal_flat :
    d.multisetTab.cutDeckFlat.Bal L.sock ↔ d.cutDeckStubs.multisetTab.InBal := by
  rw [Nat.CutDeck.tab_present.infer1.symm]
  constructor
  simpa [Multiset.Bal, Diagonal.sockets_tab] using fun h => h.inBal_boundary _ L.outer
      (fun _ => ne_comm) d.cutDeckCross
  intro h
  exact (inBal_tab.infer1 h).elim fun φ ⟨hinv, hφ⟩ =>
    bal_tab.mpr ⟨_, d.glue_match hinv hφ⟩
include hv
theorem _root_.Nat.Knit.Valid.id_injective : Function.Injective (d · |>.layout.id) := by
  rw [Nat.CutDeck.tab_present.infer1.symm] at hv
  let ⟨G, hm⟩ := hv.exists_match rfl
  intro i j he
  let ⟨u, hu⟩ := d i |>.layout.leader
  let ⟨v, hw⟩ := d j |>.layout.leader
  exact
    congrArg Sigma.fst (L.guarantee hv hm |>.1 <| by grind : Sigma.mk i u = Sigma.mk j v)
theorem _root_.Nat.Knit.Valid.desc_injective : d.Injective := fun _ _ h =>
  hv.id_injective d (by solve_by_elim)
end
structure _root_.Nat.CutDeck.Exhibit (L : b.CutDeck D₁ rate «cap») (c : L.Cfg x) where
  I : Type
  [finite : Fintype I]
  d : I → L.Desc
  rows : d.multisetTab.cutDeckFlat = c.rows
  φ : _ → _
  inv : φ.Involutive
  fits : φ.diagonalFits d.cutDeckStubs
attribute [instance] Nat.CutDeck.Exhibit.finite
theorem _root_.Nat.CutDeck.exhibit [HasOpenLift] (c : L.Cfg x) : Nonempty <| L.Exhibit c := by
  let ⟨m, hv⟩ := c
  obtain ⟨V, _, f, rfl⟩ := m.exists_tab
  let pid := L.part ∘ f
  choose d hd using fun i : Set.range pid =>
    (by
      let ⟨G, hm⟩ := hv.exists_match rfl
      rcases hv.sound rfl hm |>.2, L.guarantee hv hm |>.2 with ⟨hp, cut⟩
      let p v := pid v = i
      let H := G.induce p
      have := cut.part i
      let g (v : Subtype p) := f v.1
      have fixed d hd : H.flip d = d := (G.induce_flip_of_neg _ _) hd
      let ⟨k, stub, ⟨inj, range, lift⟩⟩ :=
        HasOpenLift.order H this (fun d => ¬p (G.flip (d.1, d.2) |>.1)) fixed
      have sep v (ht : L.terminal (g v) ≠ Option.none) : p (G.flip (v, 0)).1
      simpa [hp.stub v.1 ht] using v.2
      let ⟨v, hv⟩ := i.2
      refine
        .intro
          ⟨_,
            .mk k
              (.mk _ inferInstance (by solve_by_elim) H this stub inj
                (fun s => fixed.infer1 (range _ (by simp))) _
                (by grind [G.induce_flip_of_pos, hp.stub]) fun u ht h =>
                range.infer1 h (sep u ht))
              g i Subtype.property ?_ (by simp) (cut.small i) ?_ ?_ lift ?_,
            rfl⟩
          rfl
      use ⟨(cut.leader v).choose, by grind⟩, by grind
      exact fun ⟨u, j⟩ => Trans.trans (L.outer_iff hm (u, j)) (Iff.trans
          (by grind) range.infer1.symm)
      rintro _ hd
      exact
        G.induce_flip_of_pos _ _ (Classical.not_not.mp fun h => hd <| range.infer1.mpr h) ▸
          by solve_by_elim
      refine fun he => by_contra fun hk => ?_
      have :=
        (hp.preconn v (hp.root <| .mk 0 L.pos)).induct hv <|
          fun u j hu => by
            by_contra hc
            exact hk ((range (.mk u hu, j)).mpr hc).choose.pos
      cases Trans.trans hp.terminal_root.infer1.symm (he <| .mk _ this) :
      ∃ d : L.Desc, d.rows = Function.multisetTab _)
  have hp : d.multisetTab.cutDeckFlat = f.multisetTab
  simp [Multiset.cutDeckFlat, Multiset.bind, hd,
    ←
      f.tab_reindex
        ((Equiv.sigmaCongrRight fun i =>
              Equiv.subtypeEquivRight fun _ => Subtype.ext_iff.symm).trans
          (Equiv.sigmaFiberEquiv (Set.rangeFactorization pid))),
    Multiset.tab_sigma.infer1]
  rfl
  exact (inBal_tab.infer1 (d.bal_flat.mp (hp.symm ▸ hv.bal))).elim fun φ ⟨hinv, hφ⟩ =>
    ⟨_, d, hp, φ, hinv, hφ⟩
variable {c : L.Cfg x} (P : L.Exhibit c)
def _root_.Nat.CutDeck.Exhibit.valid :=
  P.rows.symm ▸ c.valid
def _root_.Nat.CutDeck.Exhibit.inj :=
  P.valid.desc_injective
def _root_.Nat.CutDeck.Exhibit.tab :=
  Nat.CutDeck.tab_present.infer1 |>.trans P.rows
theorem _root_.Nat.CutDeck.Exhibit.tab_unique {p} :
    p.cutDeckFlat = c.rows → p = P.d.multisetTab := by
  have auxLemma p (hv : L.Valid x p.cutDeckFlat) r :
    r ∈ p ↔ (Multiset.cutDeckFlat p).filter (L.part · = r.layout.id) = r.rows
  obtain ⟨I, _, d, rfl⟩ := p.exists_tab
  have eq i : d.multisetTab.cutDeckFlat.filter (L.part · = _) = d.infer1.rows
  rw [← Nat.CutDeck.tab_present, Multiset.filter_tab, ← d.infer1.tab_row]
  symm
  refine
    Multiset.tab_eq_iff.mpr
      ⟨(Equiv.ofBijective fun v => ⟨.mk .., d i |>.layout.part v⟩) ?_, fun _ => rfl⟩
  refine ⟨fun v w h => by simp_all, fun ⟨⟨j, v⟩, he⟩ => ?_⟩
  have := hv.id_injective d <| d j |>.layout.part v |>.symm.trans he
  subst j
  exact .intro v rfl
  simp
  constructor
  exact fun ⟨i, h⟩ => h ▸ eq i
  intro he
  let ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp r.size_pos
  simp [he.symm, ← Nat.CutDeck.tab_present] at ha
  obtain ⟨⟨i, v, rfl⟩, ha⟩ := ha
  use i, Nat.CutDeck.Desc.ext ?_
  rw [eq.infer1.symm, d i |>.layout.part v |>.symm.trans ha, he]
  intro hp
  have := hp.symm ▸ c.valid
  obtain ⟨I, _, d, rfl⟩ := p.exists_tab
  simp_all [Multiset.Nodup.ext, Multiset.nodup_tab.mpr, this.desc_injective, P.inj, P.rows]
abbrev _root_.Nat.CutDeck.Exhibit.disk : Map (Nat.Window.Vert P.d.cutDeckWindows) :=
  P.inv.windowGlue.infer1
def _root_.Nat.CutDeck.Exhibit.realized :=
  P.d.glue_match P.inv P.fits
def _root_.Nat.CutDeck.Exhibit.panel :=
  ((funext fun v => Nat.CutDeck.Desc.layout.infer1 |>.term v.2 :
        Sigma.windowTerminals _ = L.terminal ∘ P.d.cutDeckPresent) ▸
      c.valid.sound P.tab P.realized).2
theorem _root_.Nat.CutDeck.Exhibit.size : ∑ i, (P.d i).size = c.rows.card := by
  simp [P.rows.symm, Multiset.cutDeckFlat, Multiset.sum_tab]
theorem _root_.Nat.CutDeck.Exhibit.parts : Fintype.card P.I ≤ c.rows.card := by
  simpa [P.size] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => show 1 ≤ _ from (P.d i).size_pos
theorem _root_.Nat.CutDeck.Exhibit.terms : ∑ i, (P.d i).terms = b := by
  trans L.terms c.rows
  simpa [P.rows.symm, Multiset.cutDeckFlat, Nat.Knit.terms, Multiset.map_bind,
    Multiset.count_bind, Multiset.sum_tab] using Finset.sum_comm
  let ⟨m, hv⟩ := c
  obtain ⟨V, _, f, rfl⟩ := m.exists_tab
  unfold Nat.Knit.terms
  suffices _ = ∑ _i : b.Fin, 1 by simpa
  congr with i
  rw [Multiset.count_tab, Nat.card_eq_one_iff_unique]
  let ⟨v, hv, hu⟩ := (hv.sound rfl (hv.exists_match rfl).choose_spec).2.each i
  use ⟨by simp_all⟩
  tauto
def _root_.Nat.CutDeck.Desc.value (d : L.Desc) :=
  d.W.part d.rule
structure _root_.Nat.CutDeck.Desc.Alt (d : L.Desc) where
  W : _
  subs : d.W.Subs W
  bit : W.V → Bool
  roots : (Function.multisetTab W.terminal).count (Option.some <| .mk 0 L.pos) = L.roots d.rows
  exposes x : (∀ v i, W.terminal v = Option.some i → bit v = x i) ↔ L.Exposes x d.rows
  heat : W.V → ℕ
  rule : W.V → LocalRule
  cheap v s : |(rule v).wt s| ≤ 1
  e : ℤ
variable {d₂ : L.Desc} (a : d₂.Alt)
def _root_.Nat.CutDeck.Desc.Alt.size :=
  Nat.card a.W.V
def _root_.Nat.CutDeck.Desc.Alt.mass (q : ℕ) :=
  Function.multisetTab (q ^ a.heat ·) |>.sum
def _root_.Nat.CutDeck.Desc.Alt.value :=
  a.W.part a.rule
structure _root_.Nat.CutDeck.Catalog (L : b.CutDeck D₁ rate «cap») (E : Type) where
  count : L.Desc → ℕ
  alt : ∀ d, Fin (count d) → d.Alt
  charge : ∀ d, Fin (count d) → E → ℤ
variable (C : L.Catalog β)
abbrev _root_.Nat.CutDeck.Catalog.J d :=
  Fin <| C.count d
abbrev _root_.Nat.CutDeck.Catalog.Tag :=
  (d : L.Desc) × C.J d
variable (t : C.Tag) (p : Multiset C.Tag)
abbrev _root_.Nat.CutDeck.Catalog.win :=
  C.alt t.1 t.2 |>.W
abbrev _root_.Nat.CutDeck.Catalog.edge :=
  t.1.edge
abbrev _root_.Nat.CutDeck.Catalog.R :=
  Nat.Window.Vert C.win
variable (r : C.R) (p : Multiset C.Tag)
def _root_.Nat.CutDeck.Catalog.bit :=
  C.alt .. |>.bit r.2
def _root_.Nat.CutDeck.Catalog.terminal :=
  C.win r.1 |>.terminal r.2
abbrev _root_.Nat.CutDeck.Catalog.sock :=
  Nat.Window.Vert.zipperSock C.win C.edge
def _root_.Nat.CutDeck.Catalog.before :=
  Multiset.cutDeckFlat <| p.map Sigma.fst
def _root_.Nat.CutDeck.Catalog.after :=
  p.bind <| Grammar.Zipper.rows C.win
abbrev _root_.Nat.CutDeck.Catalog.pack :=
  Multiset.zipperPack C.win
theorem _root_.Nat.CutDeck.Catalog.bal_after :
    Multiset.Bal C.sock (C.after p) ↔ Multiset.Bal L.sock (C.before p) := by
  obtain ⟨I, _, f, rfl⟩ := p.exists_tab
  simp [Nat.CutDeck.Catalog.after, Nat.CutDeck.Catalog.before, Function.bal_flat,
    ← Grammar.Zipper.tab_present]
  constructor
  rw [Multiset.Bal, Diagonal.sockets_tab]
  intro h
  let (s : Socket <| Grammar.Zipper.Key C.win L.K) := s.1.isRight ∧ s.2.isRight
  have hstub i d : this (d.zipperSocket C.win C.edge _) ↔ d ∈ Set.range (C.win _).stub
  grind [Dart.zipperSocket, Grammar.Zipper.external]
  rw [←
    (inBal_map (Grammar.Zipper.external C.win) fun _ => rfl) <| by
      simp [Function.Injective, Grammar.Zipper.external],
    Multiset.map_tab, ← funext <| Grammar.Zipper.sock_stub C.win C.edge f]
  exact
    h.inBal_boundary _ (s := Function.onPorts Nat.Window.Vert.zipperSock.infer2 _) this
      (fun _ => and_comm) hstub
  intro h
  exact (inBal_tab.infer1 h).elim fun φ ⟨hinv, hφ⟩ =>
    bal_tab.mpr ⟨_, hinv.matches_glue C.win C.edge f hφ⟩
theorem _root_.Nat.CutDeck.Catalog.roots_after :
    (C.after p |>.map C.terminal).count (Option.some <| .mk 0 L.pos) =
      L.roots (C.before p) := by
  simp [Nat.CutDeck.Catalog.after, Nat.Knit.roots, Nat.CutDeck.Catalog.before,
    Multiset.cutDeckFlat, Multiset.bind_map, Multiset.map_bind, Multiset.count_bind]
  congr
  funext
  simp [Grammar.Zipper.rows]
  exact C.alt.infer2 |>.roots
theorem _root_.Nat.CutDeck.Catalog.pack_after : C.pack (C.after p) = p := by
  rw [@Multiset.ext _ Classical.typeDecidableEq.infer1]
  exact fun t => Trans.trans Grammar.Zipper.count_pack.infer3 p.count_flat.infer2
theorem _root_.Nat.CutDeck.Catalog.sound {V} [Finite V] (hne : Nonempty V) (G : Map V)
    (g : V → C.R) :
    G.Match (Function.onPorts C.sock g) →
      (Function.multisetTab g |>.map C.terminal).count (Option.some <| .mk 0 L.pos) ≤ 1 →
        Function.Injective (Function.onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  intro hm hr
  have := bal_tab.mpr (by solve_by_elim)
  let ⟨p, hp⟩ : ∃ p, C.after p = Function.multisetTab g :=
    .intro _ <| Grammar.Zipper.flat_pack _ _ this
  simp [hp.symm, C.bal_after, C.roots_after] at this hr
  obtain ⟨I, _, f, rfl⟩ := p.exists_tab
  let d i := f i |>.1
  simp [Nat.CutDeck.Catalog.after, ← Grammar.Zipper.tab_present,
    Nat.CutDeck.Catalog.before] at hp this hr
  let ⟨x, hv, _⟩ :=
    Multiset.Bal.existsUnique_valid this hr <|
      by
      let ⟨e, _⟩ := Multiset.tab_eq_iff.mp hp
      rw [Nat.CutDeck.tab_present.infer1.symm, Multiset.card_pos.symm, Function.card_tab,
          Nat.card_pos_iff]
      exact .intro ⟨.mk (e.symm hne.some).1 <| Classical.arbitrary.infer1⟩ inferInstance
  let ⟨φ, hinv, hφ⟩ := inBal_tab.infer1 <| d.bal_flat this
  let P : L.Exhibit ⟨_, hv⟩ := .mk I d rfl φ hinv hφ
  apply Map.Match.transfer (Function.Involutive.matches_glue C.win C.edge f hinv hφ) hm hp
  have := P.inj.of_comp (f := Sigma.fst)
  let :=
    Function.onPorts (Nat.Window.Vert.zipperSock C.win C.edge) <|
      Grammar.Zipper.present C.win f
  have internal i d (hd : d ∉ Set.range (C.win (f i)).stub) e
      (he : this e = this (Dart.windowInc _ i d)) : e = Dart.windowInc _ i d := by
    grind [Dart.zipperSocket, Nat.Window.Vert.zipperSock, Grammar.Zipper.external]
  refine Map.stub_cases _ (fun _ => Map.stub_cases _ (fun y he => ?_) (by solve_by_elim))
      <| fun i d h e he => internal i d h e he.symm
  simp [Grammar.Zipper.sock_stub, Grammar.Zipper.external] at he
  rw [(hv.sock_inj P.tab).comp Nat.Window.embedStub_injective.infer1 (Prod.ext he.1 he.2)]
  let W := Function.cutDeckWindows d
  let W' i := C.win (f i)
  have h i := C.alt _ (f i).snd |>.subs
  have := P.panel
  have each t : ∃! v, Sigma.windowTerminals W' v = Option.some t
  obtain ⟨⟨i, v⟩, hv, hu⟩ := this.each t
  obtain ⟨w, hw⟩ := h i |>.exists_iff t |>.mpr (by solve_by_elim)
  use .mk i w, hw
  rintro ⟨j, y⟩ hy
  let ⟨x, hx⟩ := (h j).exists_iff t (by solve_by_elim)
  cases hu ⟨j, x⟩ hx
  congr
  apply h i |>.unique _ y w hy hw
  intro a b ha hb
  simpa using Trans.trans (hu ⟨i, a⟩ ha) (hu ⟨i, b⟩ hb).symm
  use
    ((Map.join_preconn_iff.infer2 _ _) _ _ (W' · |>.conn)).mpr
      ((Map.join_preconn_iff.infer2 _ _) _ _ (W · |>.conn) this.preconn),
    each, fun ⟨i, v⟩ hv => by
    simpa [W' i |>.term_fixed v hv] using hinv.flip_other W' φ i _ ((W' i).sep v hv)
  intro r hr u hu
  let x t := u (r t, 0)
  have hm' := hinv.windowFlow_iff W' φ r each hr _ _ <| .intro hu rfl
  choose v hadm hstub harea using fun i => (h i).pull (hm'.1 i)
  let u' (d : Dart <| Σ i, (W i).V) := v d.1.1 (d.1.2, d.2)
  have same s : u' (Sigma.windowEmbedStub W s) = u (Sigma.windowEmbedStub W' s) := hstub s.1 s.2
  let ⟨hu', hx⟩ :=
    hinv.windowFlow_iff W φ this.root this.each this.terminal_root u' x |>.mpr
      ⟨hadm, by simp_all⟩
  trans u'.totalArea
  let : Fintype.Each (W · |>.V) := fun _ => Fintype.ofFinite.infer1
  let : Fintype.Each (W' · |>.V) := fun _ => Fintype.ofFinite.infer1
  simp [Map.totalArea_eq, Fintype.sum_sigma] at harea ⊢
  exact rfl.sum_congr fun i _ => harea i |>.symm
  rw [this.disk u' hu', List.map_ofFn, List.map_ofFn, Function.comp_def, hx]
  rfl
def _root_.Nat.CutDeck.Catalog.output : b.Deck β
    where
  R := C.R
  terminal := C.terminal
  bit := C.bit
  K := _
  sock := C.sock
  pos := L.pos
  sound := C.sound
  charge r := if r.2 = Classical.ofNonempty then C.charge r.1.1 r.1.2 else 0
  heat r := C.alt .. |>.heat r.2
  rule r := _
  cheap r := C.alt .. |>.cheap r.2
theorem _root_.Nat.CutDeck.Catalog.valid_after :
    C.output.Valid x (C.after p) ↔ L.Valid x (C.before p) := by
  have : C.output.Exposes x (C.after p) ↔ L.Exposes x (C.before p)
  erw [Nat.CutDeck.Catalog.before, Multiset.cutDeckFlat, Multiset.bind_map, Nat.Knit.exposes_bind,
    Nat.Knit.exposes_bind]
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  erw [Nat.Knit.exposes_tab]
  exact C.alt.infer2 |>.exposes _
  use fun h => ⟨C.bal_after p h.1, C.roots_after.infer1.symm.trans h.2, this.mp h.3⟩,
    fun h => ⟨C.bal_after p |>.mpr h.1, Trans.trans (C.roots_after p) h.2, this.mpr h.3⟩
def _root_.Nat.CutDeck.Catalog.back : C.output.Cfg x → L.Cfg x := fun u =>
  .mk _ <| C.valid_after _ (Grammar.Zipper.flat_pack.infer2 u.valid.bal ▸ u.valid)
variable {c : L.Cfg x} (P : L.Exhibit c)
abbrev _root_.Nat.CutDeck.Catalog.Choices :=
  (i : P.I) → C.J <| P.d i
abbrev _root_.Nat.CutDeck.Catalog.tag : C.Choices P → P.I → C.Tag := fun j i => .mk _ <| j i
abbrev _root_.Nat.CutDeck.Catalog.tags j :=
  Function.multisetTab <| C.tag P j
def _root_.Nat.CutDeck.Catalog.expand : C.Choices P → C.output.Cfg x := fun j => ⟨C.after
    <| C.tags P j, by simpa [C.valid_after, Nat.CutDeck.Catalog.before, P.rows] using c.valid⟩
theorem _root_.Nat.CutDeck.Catalog.surj u : C.back u = c → ∃ j, C.expand P j = u := by
  rintro rfl
  let ⟨g, hj, hg⟩ := Eq.exists_tab_of_map_eq (P.tab_unique rfl)
  obtain ⟨j, rfl⟩ : ∃ j : ∀ i, C.J <| P.d i, g = fun ξ₁ => ⟨_, j ξ₁⟩ :=
    funext hg ▸ .intro (fun v => (g v).2) rfl
  use j,
    Nat.Knit.Cfg.ext
      ((congrArg C.after hj).trans (Grammar.Zipper.flat_pack.infer2 u.valid.bal))
def _root_.Nat.CutDeck.Catalog.equiv : C.Choices P ≃ { u // C.back u = c } := by
  refine
    Equiv.ofBijective
      (fun j =>
        .mk _ <| Nat.Knit.Cfg.ext (by simp [C.pack_after, Nat.CutDeck.Catalog.before, P.rows] :
            C.before.infer1 = _))
      <| .intro ?_ fun u => C.surj P u.1 u.2 |>.imp fun _ => Subtype.ext
  intro j k h
  exact
    funext fun i =>
      eq_of_heq
        (Sigma.mk.inj <|
            P.inj.tab_ext (p := Sigma.fst) (fun _ => rfl) (fun _ => rfl)
              (by
                rw [← C.pack_after (C.tags ..), ← C.pack_after <| C.tags P k]
                exact congrArg (C.pack ·.val.rows) h : C.tags .. = C.tags ..)
              i).2
end
section
variable {b D rate₁ K₁ w₁ Z₁ n₁}
structure _root_.Nat.Kit.Well (U : Nat.Kit ..) (K w Z n : ℕ) where
  size {x : Fin b → Bool} (c : U.Cfg x) : c.rows.card ≤ n
  heat r : U.heat r ≤ K
  charge r (d : D) : |U.charge r d| ≤ Z
  records h : Nat.card { r // U.heat r ≤ h } ≤ 2 ^ ((h + 1) * w)
structure _root_.Nat.CutDeck.Ready (L : Nat.CutDeck b D rate₁ K₁) (w Z n : ℕ) where
  size {x} (c : L.Cfg x) : c.rows.card ≤ n
  heat r : L.heat r ≤ K₁
  charge r d : |L.charge r d| ≤ Z
  vocabulary : (Nat.card L.R + 2) ^ K₁ ≤ 2 ^ w
  small r : (L.rule r).Small ((K₁ + 1) * (2 * w))
  clean r : L.heat r = 0 → (L.rule r).Small (2 * w)
  states r : Nat.card (L.rule r).state ≤ 2 ^ ((L.heat r + 1) * w)
def _root_.Nat.grammarOverhead K e n Z d :=
  let := (n + 1) * (2 * ((K + 1) * (2 * Z + 1) ^ d)) * ((n + n + 2) ^ 1000 * (n + 2) ^ e)
  (this * (this * 4) ^ 4 + 2) ^ K
section
variable [NeZero b] {U : Nat.Kit b D}
structure _root_.Nat.Kit.Reset (U : b.Kit D) rate K w Z n where
  well : U.Well K w Z n
  cert : n.PanelCert b
  sep : n.SepScheme rate K
  send : U.R → Port → Socket ℕ
  same : U.sock.SameMatches send
  max_send r p : Max.max (send r p).fst (send r p).snd < 2 ^ ((K + 1) * (2 * w))
  max_clean r (h : U.heat r = 0) p : Max.max (send r p).fst (send r p).snd < 2 ^ (2 * w)
variable (p : U.Reset rate₁ K₁ w₁ Z₁ n₁)
abbrev _root_.Nat.resetProfile b (D : Type) K (Z : ℕ) :=
  Option (Fin b) × Bool × Fin (K + 1) × (D → Finset.Icc (-(Z : ℤ)) Z)
def _root_.Nat.Kit.Reset.profile : U.R → b.resetProfile D K₁ Z₁ := fun r =>
  (U.terminal r,
    (U.bit r, ⟨_, Nat.lt_succ_of_le (p.well.heat r)⟩, fun d =>
      ⟨_, Finset.mem_Icc.mpr (abs_le.mp (p.well.charge r d))⟩))
abbrev _root_.Nat.Kit.Reset.Label :=
  b.resetProfile D K₁ Z₁ × p.cert.alphabet × p.sep.alphabet
def _root_.Nat.Kit.Reset.test (e : Env p.Label) :=
  p.cert.test (e.map fun l => (l.1.1, l.2.1)) ∧
    p.sep.test (e.map fun l => (p.cert.name l.2.1, l.2.2))
abbrev _root_.Nat.Kit.Reset.Tile :=
  { e // p.test e }
variable (r : p.Tile)
abbrev _root_.Nat.Kit.Reset.data :=
  r.1.self.1
def _root_.Nat.Kit.Reset.terminal :=
  p.data r |>.1
def _root_.Nat.Kit.Reset.name :=
  p.cert.name r.1.self.2.1
def _root_.Nat.Kit.Reset.part :=
  p.sep.key r.1.self.2.2
abbrev _root_.Nat.Kit.Reset.sock :=
  r.1.sock
def _root_.Nat.Kit.Reset.rule : LocalRule :=
  .mk { s // p.profile s = p.data r } (fun s => p.send s.1) fun s => U.wt s.1
variable {V} {G : Map V} {f} (hm : G.Match (p.sock.onPorts f))
def _root_.Nat.Kit.Reset.realize v :=
  Map.match_env (e := (f · |>.1)) hm v
def _root_.Nat.Kit.Reset.pass v :=
  p.realize hm v ▸ (f v).2
variable [Finite V]
theorem _root_.Nat.Kit.Reset.sound (hne : Nonempty V) {G} {f : V → p.Tile} :
    G.Match (Function.onPorts p.sock f) →
      (Function.multisetTab f |>.map p.terminal).count (Option.some 0) ≤ 1 →
        (Function.Injective (Function.onPorts p.sock f) ∧ G.Panel (p.terminal ∘ f)) ∧
          Function.Injective (p.name ∘ f) ∧
            Map.Cut G (p.name ∘ f) (p.part ∘ f) rate₁ K₁ ∧ Nat.card V ≤ n₁ := fun hm hr => by
              let := p.terminal ∘ f
              let c v := f v |>.1.self.2.1
              have hc v := p.pass hm v |>.1
              let ⟨v, hv⟩ := p.cert.rooted G this c hc hne.some
              simp [Multiset.count_tab, Finite.card_le_one_iff_subsingleton] at hr
              let ⟨hp, hi, hs⟩ :=
                p.cert.sound G this ⟨v, hv, fun u hu => congrArg Subtype.val
                    (hr.1 ⟨u, hu⟩ <| .mk v hv)⟩
                  c hc
              use ⟨?_, hp⟩, hi, p.sep.cut G _ hi _ (p.pass hm · |>.2)
              intro d e h; simp_all [Function.onPorts, Prod.ext_iff]; tauto
variable [Finite D]
def _root_.Nat.Kit.Reset.deck : b.CutDeck D rate₁ K₁
    where
  R := p.Tile
  terminal := p.terminal
  bit r := p.data r |>.2.1
  K := _
  sock := p.sock
  pos := U.pos
  sound hne _ _ hm hr := p.sound hne hm hr
  charge r d := (p.data r).2.2.2 d
  heat r := (p.data r).2.2.1
  rule := p.rule
  cheap _ s := U.cheap s.1
  Id := n₁.Fin
  name := p.name
  part := p.part
  peer k := p.sep.key k.1.2.2
  own _ _ := rfl
  guarantee := by
    intro _ _ _ _ hv _ hm
    obtain := p.sound (hv.nonempty rfl) hm hv.roots.le
    tauto
def _root_.Nat.Kit.Reset.proj : p.deck.full.toKnit.Proj U.toKnit
    where
  forget r := r.2.1
  terminal r := congrArg Prod.fst r.2.2
  bit r := congrArg (·.2.1) r.2.2
  charge r := congrArg (fun a d => a.2.2.2 d |>.1) r.2.2
  heat r := congrArg (·.2.2.1.val) r.2.2
  compatible h := p.same.mpr (Socket.pair_swap.mp h).2
def _root_.Nat.Kit.Reset.refines : p.deck.full.Refines U
    where
  toProj := p.proj
  wt _ := rfl
  bijective
    x := by
    rw [Function.bijective_iff_existsUnique]
    intro u
    let ⟨V, _, f, hf⟩ := u.rows.exists_tab
    let ⟨G, hm⟩ := u.valid.exists_match hf
    let ⟨e, _⟩ := p.proj.equiv_fiber u hf hm
    have hv := hf.symm ▸ u.valid
    have := p.well.size <| .mk _ hv
    simp [← Nat.card_eq_fintype_card] at this
    let ⟨t, ⟨ha, ht⟩, hu⟩ :=
      (by
        have hp := hv.sound rfl hm |>.2
        let a := p.profile ∘ f
        let t v := a v |>.1
        obtain ⟨c, hc, uc⟩ := p.cert.valid G t this hp
        obtain ⟨s, hcert, us⟩ := p.sep.valid G _ (p.cert.sound G t (hp.each 0) c hc).2.1
        let l v := (a v, c v, s v)
        use fun v => ⟨G.env l v, hc v, hcert v⟩,
          ⟨fun _ => rfl, Map.match_env.mpr (by simp)⟩
        rintro f ⟨ha, hm⟩
        have :=
          uc _ fun v => by
            unfold t a
            rw [funext ha]
            exact p.pass hm v |>.1
        exact
          funext fun v =>
            Subtype.ext <|
              Trans.trans (p.realize hm v)
                (by
                  rw [(funext fun v =>
                        Prod.ext (ha v).symm
                          (Prod.ext (this.congrFun v)
                            (us _
                              fun v => by
                                rw [← this]
                                exact p.pass hm v |>.2
                              v)) :
                      _ = l)]) :
        ∃! g, (∀ v, (p.profile ∘ f) v = p.data (g v)) ∧ G.Match (p.sock.onPorts g))
    let g := (⟨_, _, ha ·⟩ : _ → p.deck.full.R)
    have := fun d => Socket.pair_swap.mpr ⟨ht d, p.same (hm d)⟩
    refine ⟨e ⟨g, fun _ => rfl, this⟩, e _ |>.2, fun y hy => ?_⟩
    let ⟨g', hg'⟩ := e.surjective <| .mk y hy
    refine congrArg Subtype.val (hg'.symm.trans (congrArg.infer1 (Subtype.ext ?_)))
    let ⟨g, hf, this⟩ := g'
    have :=
      hu.infer1
        <| .intro (@fun v => by
          simp [← hf]
          exact g v |>.2.2) fun d => Socket.pair_swap.mp (by solve_by_elim) |>.1
    subst t
    exact funext fun v => congrArg Sigma.mk.infer1 (Subtype.ext (hf v))
theorem _root_.Nat.Kit.Reset.deck_heat r : p.deck.heat r ≤ K₁ :=
  Nat.le_of_lt_succ (p.data r).2.2.1.isLt
theorem _root_.Nat.Kit.Reset.states r :
    Nat.card (p.deck.rule r).state ≤ 2 ^ ((p.deck.heat r + 1) * w₁) := by
  apply le_trans.infer1 p.well.records.infer1
  apply Nat.card_le_card_of_injective fun s => .mk s.1 <| p.proj.heat ⟨r, s⟩ |>.le
  exact fun _ _ h => Subtype.ext <| Subtype.mk.inj h
theorem _root_.Nat.Kit.Reset.ready {e} :
    b ≤ n₁ →
      Nat.card p.sep.alphabet ≤ (n₁ + 2) ^ e →
        K₁.grammarOverhead e n₁ Z₁ (Nat.card D) ≤ 2 ^ w₁ → p.deck.Ready w₁ Z₁ n₁ :=
  fun hb hsep hc =>
  ⟨by
    intro x ⟨m, hv⟩
    obtain ⟨V, _, f, rfl⟩ := m.exists_tab
    let ⟨G, hm⟩ := hv.exists_match rfl
    simpa using p.sound (hv.nonempty rfl) hm hv.roots.le |>.2.2.2, p.deck_heat, fun r d =>
    abs_le.mpr <| Finset.mem_Icc.mp (p.data.infer1.2.2.2 d).2,
    Trans.trans
      (by
        let :=
          (n₁ + 1) * (2 * ((K₁ + 1) * ((2 * Z₁ + 1) ^ Nat.card D))) *
            ((n₁ + n₁ + 2) ^ 1000 * (n₁ + 2) ^ e)
        have : Nat.card p.Label ≤ this
        simp only [Nat.Kit.Reset.Label, this, Nat.card_prod, show Nat.card (Option b.Fin) = b
            + 1 by simp, Nat.card_fin,
          Nat.card_fun,
          (by grind [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc] :
              Nat.card (Finset.Icc (-(Z₁ : ℤ)) Z₁) = 2 * Z₁ + 1),
          show Nat.card Bool = 2 by simp]
        gcongr
        apply p.cert.card.trans
        gcongr
        change _ ≤ _ ^ K₁
        have : Nat.card p.deck.R ≤ Nat.card _ :=
          Subtype.val_injective.card_le_card_of_injective _
        rw [Nat.card_congr Env.equiv, Nat.card_prod, Nat.card_fun, Nat.card_prod p.Label Port,
          Nat.card_fin] at this
        gcongr
        exact this.trans <| by gcongr)
      hc,
    fun this =>
    ⟨Trans.trans (p.states this)
        (by
          have := p.deck_heat this
          apply Nat.pow_le_pow_right _ <| Nat.mul_le_mul (by omega) (by omega)
          decide),
      fun s i => Trans.trans (le_max_left ..) (p.max_send ..), fun s i =>
      Trans.trans (le_max_right ..) (p.max_send ..), p.deck.cheap this⟩,
    fun this h =>
    .mk ((p.states this).trans (h ▸ Nat.pow_le_pow_right Nat.zero_lt_two (by omega))) (fun s i =>
      Trans.trans (le_max_left ..) (p.max_clean s.1 ((p.proj.heat <| .mk this s).trans h) i))
      (fun s i =>
      Trans.trans (le_max_right ..) (p.max_clean s.1 ((p.proj.heat ⟨this, s⟩).trans h) i))
      <| p.deck.cheap this,
    p.states⟩
end
theorem _root_.LE.le.card_semidirect [Finite D₁] {Y : TyOn D₁} [Finite.Each Y] :
    Nat.card D₁ ≤ b → (∀ i, Nat.card (Y i) ≤ rate₁) → Nat.card (Sigma Y) ≤ b * rate₁ := by
  intro hm hn
  let := Fintype.ofFinite
  rw [Nat.card_sigma]
  apply le_trans <| Finset.sum_le_sum fun i _ => hn i
  simpa using hm.mul_le_mul_right rate₁
variable (S : Nat.Slab b) {V} (hb) {n u : ℕ} (hs : S.Small n u)
def _root_.Nat.Slab.initSocket : S.V → Port → Socket (Dart S.V) := fun v i =>
  ((v, i), S.G.flip (v, i))
theorem _root_.Nat.Slab.socket_match : S.G.Match (S.initSocket.onPorts id) := fun _ => by simp
    [Nat.Slab.initSocket]
abbrev _root_.Nat.Slab.initR :=
  (v : S.V) × (S.rule v).state
def _root_.Nat.Slab.initSock (r : S.initR) i :=
  Socket.pair (S.initSocket r.1 i) ((S.rule r.1).msg r.2 i)
theorem _root_.Nat.Slab.canonical_of [Finite V] (hne : Nonempty V) r {G : Map V} {f} :
    G.Match (S.initSock.onPorts f) →
      (f.multisetTab.map fun r => S.terminal r.1).count (Option.some r) ≤ 1 →
        (Function.multisetTab f).map Sigma.fst = id.multisetTab := fun hm hr => by
  have hne' : (Function.multisetTab f).map Sigma.fst ≠ 0 := by
    simpa [Multiset.card_eq_zero.symm] using Nat.card_pos.ne'
  have hbal : Multiset.Bal (Nat.Slab.initSocket S) ((Function.multisetTab f).map Sigma.fst) := by
    simpa using bal_tab.mpr <| .intro G fun d => Socket.pair_swap.mp (by solve_by_elim)
  have hconst u v : ((Function.multisetTab f).map Sigma.fst).count u =
      ((Function.multisetTab f).map Sigma.fst).count v := by
    have {x i} y j (e : Nat.Slab.initSocket .. = Nat.Slab.initSocket S ..) : y = x ∧ j = i :=
      Prod.mk.inj <| congrArg Prod.fst e
    exact (S.panel.preconn u v).const ((Function.multisetTab f).map Sigma.fst).count
      fun d => hbal.count_eq this this (Nat.Slab.socket_match S d)
  let ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hne'
  let ⟨v, hv, _⟩ := S.panel.each r
  have hr' :
      (((Function.multisetTab f).map Sigma.fst).map S.terminal).count (Option.some r) ≤ 1 := by
    simpa [Multiset.map_map] using hr
  ext a
  simp only [Multiset.count_tab, id_eq, Nat.card_unique]
  exact le_antisymm
    (le_trans (hconst a v).le <| by
      rw [Multiset.count_map] at hr'
      simpa [hv] using le_trans (Multiset.count_le_card v _) hr')
    (le_trans (Multiset.count_pos.mpr hw) (hconst w a).le)
def _root_.Nat.Slab.initKit : b.Kit Unit
    where
  R := S.initR
  terminal r := _
  bit r := S.bit r.1 r.2
  K := _
  sock := S.initSock
  pos := hb
  sound hne _ f hm
    hr := by
    have := S.canonical_of hne _ hm hr
    simp at this
    let ⟨hi, hp⟩ :=
      S.socket_match.transfer (fun d => Socket.pair_swap.mp (hm d) |>.1) this.symm
        (fun _ _ => congrArg Prod.fst) S.panel
    exact ⟨fun _ _ e => hi <| (congrArg fun p => (p.1.1, p.2.1)) e, by assumption⟩
  charge _ := 0
  heat _ := 0
  wt r := _
  cheap r := hs.small r.1 |>.wt r.2
variable {x₁} (c : (S.initKit hb hs).Cfg x₁) [Fintype I₁] {b₁ : FnN I₁}
  {x : ∀ i, Fin (b₁ i) → Bool} {L : ∀ i, Nat.Knit _ D} {L₁ : ∀ i, Nat.Knit (b₁ i) D}
  (p : ∀ i, (L i).Proj (L₁ i))
theorem _root_.Grammar.Init.rows_map : c.rows.map Sigma.fst = id.multisetTab := by
  let ⟨m, hv⟩ := c
  obtain ⟨V, _, f, rfl⟩ := m.exists_tab
  exact S.canonical_of (hv.nonempty rfl) _ (hv.exists_match rfl).choose_spec hv.roots.le
abbrev _root_.Nat.Slab.Assignment :=
  (v : S.V) → S.rule v |>.state
abbrev _root_.Nat.Slab.initTile : S.Assignment → S.V → S.initR := fun a v => .mk v <| a v
def _root_.Nat.Slab.initGood (x : FnB b.Fin) (a : S.Assignment) :=
  S.G.Match (S.rule.messages a) ∧
    ∀ v i, S.terminal v = Option.some i → S.bit v a.infer1 = x i
theorem _root_.Grammar.Init.value x :
    S.value x = ∑ c : Nat.Slab.initKit .. |>.Cfg x, (S.initKit hb hs).weight c.rows := by
  have auxLemma a :
    Nat.Slab.initGood .. ↔ (Nat.Slab.initKit ..).Valid x (Function.multisetTab (S.initTile a))
  constructor
  rintro ⟨hm, hx⟩
  refine
    .mk (bal_tab.mpr <| .intro S.G (Socket.pair_swap.mpr ⟨Nat.Slab.socket_match .., hm ·⟩))
      S.panel.roots_eq_of_panel <| Nat.Knit.exposes_tab.mpr hx
  intro hv
  obtain ⟨G, hm⟩ := hv.exists_match rfl
  have : G.Match <| Function.onPorts.infer1 id := fun d => Socket.pair_swap.mp (hm d) |>.1
  obtain rfl := this.unique S.socket_match fun _ _ => congrArg Prod.fst
  use fun d => Socket.pair_swap.mp (hm d) |>.2, Nat.Knit.exposes_tab.mp hv.exposes
  let := Fintype.ofFinite
  rw [Nat.Slab.value, finsum_eq_sum_of_fintype]
  trans ∑ a, if S.initGood x a then ∏ᶠ v, (S.rule v).wt (a v) else 0
  congr!
  simp [← Finset.sum_filter, Finset.sum_subtype (p := S.initGood x)]
  let (a : { a // _ }) : Nat.Slab.initKit .. |>.Cfg x := .mk _ <| auxLemma.infer1 a.2
  apply
    Fintype.sum_equiv <|
      Equiv.ofBijective this <| by
        refine ⟨fun a c h => Subtype.ext (funext fun v => by grind
            [Multiset.tab_eq_iff]), fun c => ?_⟩
        obtain ⟨g, hg, h⟩ := Eq.exists_tab_of_map_eq (Grammar.Init.rows_map ..)
        obtain ⟨a, rfl⟩ : ∃ a : ∀ i, (S.rule (id i)).state, g = (fun ξ₁ => .mk _ <| a ξ₁) :=
          funext h ▸ .intro (fun v => (g v).2) rfl
        use ⟨a, (auxLemma ..).mpr (hg.symm ▸ c.valid)⟩, Nat.Knit.Cfg.ext hg
  intro
  erw [Nat.Kit.weight, Multiset.map_tab, finprod_eq_prod_of_fintype]
  rfl
theorem _root_.Nat.Slab.initSize : c.rows.card ≤ n := by
  erw [Multiset.card_map.infer2.symm, Grammar.Init.rows_map, Function.card_tab]
  exact hs.size
theorem _root_.LE.le.initWell (h : n * 2 ^ u ≤ 2 ^ w₁) :
    Nat.Kit.Well (S.initKit hb hs) K₁ w₁ Z₁ n
    where
  size := S.initSize hb hs
  heat _ := Nat.zero_le.infer1
  charge := by solve_by_elim
  records
    t :=
    Trans.trans Subtype.val_injective.card_le_card_of_injective
      (Trans.trans (hs.size.card_semidirect (hs.small · |>.card))
        (Trans.trans h (Nat.pow_le_pow_right (of_decide_eq_true rfl) (by grind))))
def _root_.Grammar.Init.gate : CostGate Unit :=
  ⟨Function.const _ 1, Function.const _ 0, ()⟩
def _root_.Nat.grammarVolume q (c : ∀ i, (L i).Cfg (x i)) :=
  ∑ i, (L i).mass q (c i).rows
def _root_.Grammar.bill (c : ∀ i, (L i).Cfg (x i)) :=
  ∑ i, (L i).cost (c i).rows
theorem _root_.LT.lt.size_le_volume (hq : 0 < b) (c : ∀ i, (L i).Cfg (x i)) :
    ∑ i, (c i).rows.card ≤ b.grammarVolume c := Finset.sum_le_sum fun i => by
      unfold Nat.Knit.mass
      induction (c i).rows using Multiset.induction_on
      simp
      grind [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
theorem _root_.Grammar.volume_proj q (u : ∀ i, (L i).Cfg (x i)) :
    q.grammarVolume (fun i => (p i).cfg (u i)) = Nat.grammarVolume q u := by
  simp [Nat.grammarVolume, Nat.Knit.mass, fun i => (p i).heat]
theorem _root_.Grammar.bill_proj (u : ∀ i, (L i).Cfg (x i)) :
    Grammar.bill (fun i => (p i).cfg (u i)) = Grammar.bill u := by simp [Grammar.bill]
def _root_.CostGate.Budgeted (U : ∀ i, Nat.Kit (b₁ i) D) (G : CostGate D) (x : ∀ i, _) j q N
    (P : FnP _) :=
  ∀ c : ∀ i, (U i).Cfg (x i),
    G.Accept j (Grammar.bill c) →
      Nat.grammarVolume q c ≤ N ∧ P (G.exponent j (Grammar.bill c))
theorem _root_.Nat.Kit.Well.tiny {U : Nat.Kit b D} (h : U.Well K₁ w₁ Z₁ n₁) {width height}
    (hr : (K₁ + 1) * w₁ ≤ width) (hz : Z₁ ≤ 2 ^ height) : U.Tiny width height
    where
  records :=
    Trans.trans
      (le_trans (Nat.card_le_card_of_injective (fun r => .mk r <| h.heat r) fun _ _ => by simp)
        h.records.infer1)
      (hr.pow_le_pow_right (by decide))
  charge r d := (h.charge ..).trans (by linarith)
end
structure _root_.Grammar.Params where
  (a K M : ℕ)
  apos : 0 < a
  kpos : 0 < K
def _root_.Nat.patchBits w :=
  2 * w
variable (p : Grammar.Params) (b β) (e : ℤ)
def _root_.Grammar.Params.rate :=
  12 * p.a
def _root_.Grammar.Params.q :=
  4 * p.a * p.K
def _root_.Grammar.Params.damage :=
  48 * p.a * p.K * p.q ^ p.K
def _root_.Grammar.Params.B :=
  2 * p.damage
def _root_.Grammar.Params.F :=
  1000 * (p.K + 1)
def _root_.Grammar.Params.C :=
  p.F * (12 * p.K) + p.F + 4
def _root_.Grammar.Params.L :=
  Max.max (8 * p.B * (p.C + 2)) (2 * p.M + 1)
def _root_.Grammar.Params.H :=
  2 * p.B * p.L
def _root_.Grammar.Params.bits :=
  p.F * Nat.patchBits b
theorem _root_.Grammar.Params.qpos : 0 < p.q :=
  Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos
theorem _root_.Grammar.Params.bpos : 0 < p.B :=
  Nat.mul_pos (of_decide_eq_true rfl) <|
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos) <| Nat.pow_pos p.qpos
theorem _root_.Grammar.Params.rate_pos : 0 < p.rate :=
  Nat.mul_pos (by decide) p.apos
theorem _root_.Grammar.Params.ML : 2 * p.M < p.L :=
  Nat.lt_of_succ_le le_max_right.infer2
def _root_.Grammar.Params.lpos :=
  Trans.trans Nat.zero_le.infer1 p.ML
theorem _root_.Grammar.Params.LH : p.L ≤ p.H :=
  Nat.le_mul_of_pos_left.infer1 <| Nat.mul_pos (by decide) p.bpos
def _root_.Grammar.Params.low :=
  if 2 * e ≤ -p.L * Nat.patchBits b then 1 else 0
def _root_.Grammar.Params.high :=
  if 2 * p.B * p.L * Nat.patchBits b ≤ e then 1 else 0
structure _root_.Nat.GateOK (G : CostGate D₁) (S : ℕ) where
  slope d : |G.slope d| ≤ 1
  limit d : |G.limit d| ≤ S
  top : G.slope G.τ = 1
  zero : G.limit G.τ = 0
abbrev _root_.Grammar.Extended :=
  β ⊕ Fin 4
def _root_.Function.four (old : FnZ D₁) (v n l e : ℤ) : Grammar.Extended D₁ → ℤ :=
  Sum.elim old ![v, n, l, e]
def _root_.Grammar.Params.gate (w N : ℕ) (G : CostGate D₁) :
    CostGate <| Grammar.Extended D₁ :=
  ⟨G.slope.four 0 (-1) 0 1, G.limit.four N (p.L * w.patchBits * N) N 0, .inr 3⟩
def _root_.Grammar.Params.tariff w (G : CostGate D₁) old (m : ℕ) e :=
  Function.four old m (-old G.τ) (p.B * p.low w e) <| old G.τ + e
def _root_.Grammar.Params.depth N :=
  2 * p.L * Nat.patchBits b * N
theorem _root_.Grammar.Params.gate_ok {w N S} {G : CostGate D₁} :
    S.GateOK G → 0 < w → p.depth w N ≤ S → S.GateOK (p.gate w N G) := by
  intro h hw hd
  have := le_trans (Nat.mul_le_mul_right.infer1 (Nat.mul_le_mul_right.infer1 (by linarith))) hd
  have :=
    Trans.trans
      (Nat.le_mul_of_pos_left.infer1 (Nat.mul_pos p.lpos (Nat.mul_pos (by decide) hw))) this
  refine (.mk ?_ ?_ rfl rfl) <;>
    simp [Grammar.Params.gate, Function.four, Fin.forall_fin_succ, h.slope, h.limit]
  grind
section
variable {I : Type} [Fintype I] (w N G j) (old : I → FnZ D₁) (m : FnN I) (e : FnZ I)
theorem _root_.Grammar.Params.exponent_sum :
    (p.gate w N G).exponent j (∑ i, p.tariff w G (old i) (m i) (e i)) =
      G.exponent j (∑ i, old i) + ∑ i, e i := by
  simp [CostGate.exponent, Grammar.Params.gate, Grammar.Params.tariff, Function.four,
    Finset.sum_add_distrib, add_assoc]
theorem _root_.Grammar.Params.accept_sum :
    (p.gate w N G).Accept j (∑ i, p.tariff w G (old i) (m i) (e i)) ↔
      G.Accept j (∑ i, old i) ∧
        ∑ i, m i ≤ N ∧
          Nat.Clip p.B p.L (Nat.patchBits w) N (G.exponent j (∑ i, old i)) e := by
  simp [Fin.forall_fin_succ, Grammar.Params.gate, Grammar.Params.tariff, Function.four,
    Finset.sum_add_distrib, CostGate.Accept, Nat.Clip, CostGate.exponent, Int.ofNat_le.symm,
    Grammar.Params.low, Finset.sum_filter.infer3.symm]
  grind
end
variable {U₁ : Nat.CutDeck b D₁ p.rate p.K} {w₁ Z₁ k b} (d₂ : U₁.Desc)
def _root_.Grammar.Params.allowance w e :=
  d₂.mass p.q + 4 * p.a * p.K * d₂.terms + p.rate * d₂.k +
    p.damage * (p.low w e + p.high w e)
structure _root_.Grammar.Params.AltBounds w {d : U₁.Desc} (a : d.Alt) where
  lower : -p.L * Nat.patchBits w ≤ a.e
  upper : a.e ≤ (p.H + p.M) * w.patchBits
  size : a.size ≤ 12 * d.size
  heat v : a.heat v ≤ p.K
  small v : a.rule v |>.Small <| p.bits w
  states v : Nat.card (a.rule v).state ≤ 2 ^ (1000 * (a.heat v + 1) * w.patchBits)
  shrink : 4 * p.a * a.mass p.q ≤ p.allowance d w a.e
theorem _root_.Grammar.Params.wide (h : U₁.Ready w₁ Z₁ k) r : (U₁.rule r).Small (p.bits w₁) :=
  (h.small r).mono (Nat.mul_le_mul_right.infer1 (Nat.le_mul_of_pos_left.infer1 (by decide)))
def _root_.Grammar.Params.cooled : d₂.Alt :=
  .mk d₂.W .refl _ (by simp [Nat.Knit.roots, ← d₂.tab_row, funext d₂.layout.term])
    (by
    intro
    rw [← d₂.tab_row, Nat.Knit.exposes_tab, funext d₂.layout.term]) (fun v =>
    U₁.heat (d₂.row v) - 1) d₂.rule (fun v => U₁.cheap.infer1) 0
theorem _root_.Grammar.Params.mass_le (g : FnN d₂.W.V) {k} (h : ∀ v, g v ≤ k) :
    (Function.multisetTab (p.q ^ g ·)).sum ≤ p.K * p.q ^ k := by
  let := Fintype.ofFinite d₂.W.V
  apply (Finset.sum_le_sum fun v _ => p.qpos.pow_le_pow_right h.infer1).trans
  simpa [d₂.card.symm] using d₂.small.mul_le_mul_right ?_
theorem _root_.Grammar.Params.cooled_bounds (h : U₁.Ready w₁ Z₁ k) d
    (hf : 0 < d.terms ∨ ∃ v, 0 < U₁.heat (d.row v)) : p.AltBounds w₁ (p.cooled d) :=
  ⟨by
    simp
    exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _),
    d.card.trans_le <| by omega,
    fun v => Trans.trans (Nat.sub_le ..) h.heat.infer1, fun v => p.wide h _,
    fun _ => by
      refine
        Trans.trans h.states.infer1
          (Nat.pow_le_pow_right (by solve_by_elim) <|
            Nat.mul_le_mul ?_ <| Nat.le_mul_of_pos_left.infer1 <| of_decide_eq_true rfl)
      change _ ≤ 1000 * (_ - 1 + 1)
      omega,
    ((by  let := Fintype.ofFinite
          let g v := U₁.heat <| d.row v
          let ⟨v, hv, hmax⟩ := Finset.univ.exists_max_image g Finset.univ_nonempty
          apply
            (Nat.mul_le_mul_left.infer1
                (p.mass_le d _ fun u => Nat.sub_le_sub_right (hmax u (by simp)) 1)).trans
          rw [mul_assoc.infer3.symm]
          by_cases h : g v = 0
          simp_all
          exact Trans.trans (Nat.le_mul_of_pos_right _ (by grind)) Nat.le_add_left.infer2
          change p.q * _ ≤ _
          rw [pow_succ'.infer2.symm, h.pos_of_ne_zero.sub_add_cancel]
          apply le_trans.infer1 Nat.le_add_right.infer2
          simp [Nat.Knit.mass, d.tab_row.symm]
          exact hv.single_le_sum (f := (p.q ^ g ·)) (by simp) :
          4 * p.a * (Grammar.Params.cooled p d).mass p.q ≤
            d.mass p.q + 4 * p.a * p.K * d.terms)).trans
      (by
        unfold Grammar.Params.allowance
        omega)⟩
variable (d₁ : U₁.Desc) (hd) (t₁ : d₁.k.Piece)
  (ht : t₁.Bounds p.K p.M p.L p.H (Nat.patchBits w₁))
def _root_.Grammar.Params.fresh : d₁.Alt :=
  .mk (.mk t₁.V inferInstance ⟨t₁.leg ⟨0, d₁.layout.pos (d₁.terms_zero hd)⟩ |>.1⟩ t₁.G t₁.preconn
        t₁.leg t₁.inj t₁.fixed (fun _ => Option.none) (by simp) <|
      by simp)
    (.replace _ (d₁.terms_zero hd) (by simp) d₁.layout.lift t₁.disk) Bool.false (by
    simp [Nat.Knit.roots, ← d₁.tab_row, ← d₁.layout.term, d₁.terms_zero hd]) (by
    simp [← d₁.tab_row, ← d₁.layout.term, d₁.terms_zero hd]) (fun _ =>
    if p.low w₁ t₁.e + p.high w₁ t₁.e = 0 then 0 else p.K) t₁.rule (fun v =>
    ht.wide v |>.wt) t₁.e
theorem _root_.Grammar.Params.fresh_size : Nat.card t₁.V ≤ 12 * d₁.size := by
  grind [t₁.size, d₁.card, d₁.W.inj.card_le_card_of_injective, Nat.card_prod, Nat.card_fin]
def _root_.Grammar.Params.CanPatch :=
  p.K.CanExpand p.M p.L p.H (Nat.patchBits hd)
structure _root_.Grammar.Params.Correct w Z n G (A : U₁.Catalog _) where
  ready : U₁.Ready w Z n
  count d : A.count d ≤ 2 ^ (2 * w.patchBits)
  alt d (i : A.J d) : p.AltBounds w <| A.alt d i
  exact_expansion d y : d.value y = ∑ i : A.J d, (2 : ℝ) ^ (A.alt d i).e * (A.alt d i).value y
  charge d (i : A.J d) : A.charge d i = p.tariff w G d.cost (d.mass p.q) (A.alt d i).e
theorem _root_.Grammar.Params.catalog (h : U₁.Ready w₁ Z₁ k) (patch : p.CanPatch w₁) G :
    ∃ A : U₁.Catalog _, p.Correct w₁ Z₁ k G A := by
  have auxLemma d :
    ∃ (c : ℕ) (a : c.Fin → Nat.CutDeck.Desc.Alt d),
      c ≤ 2 ^ _ ∧
        (∀ i, p.AltBounds w₁ <| a i) ∧ ∀ y, d.value y = ∑ i, (2 : ℝ) ^ (a i).e * (a i).value y
  by_cases hf : 0 < d.terms ∨ ∃ v, 0 < U₁.heat (d.row v)
  use 1, fun _ => Grammar.Params.cooled .., (by grind), p.cooled_bounds h d hf
  intro y
  change _ = ∑ _i, (2 : ℝ) ^ 0 * d.value y
  simp
  have : d.terms = 0 := by omega
  have hc v := h.clean (d.row v) (by simp_all)
  let ⟨c, t, ⟨hc, ht, he⟩⟩ :=
    patch (d.card.trans_le d.small) d.W.G d.rule hc (d.layout.pos (d.terms_zero this)) d.W.stub
      d.W.inj d.W.fixed
  use c, (p.fresh d this _ <| ht ·), hc, fun i =>
    by
    let ht := ht i
    exact
      ⟨ht.lower, ht.upper, Grammar.Params.fresh_size .., by grind [Grammar.Params.fresh], ht.wide,
        fun v => by
          change _ ≤ 2 ^ (1000 * ((if _ then _ else _) + 1) * w₁.patchBits)
          split_ifs
          simp [Grammar.Params.low, Grammar.Params.high] at *
          refine ht.narrow (by linarith [p.ML.le.mul_le_mul_right w₁.patchBits]) ?_ v |>.card
          tauto
          exact ht.wide v |>.card,
        by
        unfold Grammar.Params.allowance Nat.CutDeck.Desc.Alt.mass
        dsimp [Grammar.Params.fresh]
        let := Fintype.ofFinite
        rw [Multiset.sum_tab, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
          smul_eq_mul]
        split_ifs with he
        rw [pow_zero, mul_one]
        apply le_trans ((t i).size.mul_le_mul_left _)
        unfold Grammar.Params.rate
        grind
        apply le_trans _ Nat.le_add_left.infer2
        apply le_trans _ (he.pos_of_ne_zero.le_mul_of_pos_right p.damage)
        apply
          (Nat.mul_le_mul_left _
              (Nat.mul_le_mul_right _
                (Trans.trans (Grammar.Params.fresh_size ..) d.small.mul_le_mul_left.infer1))).trans
        grind [Grammar.Params.damage]⟩,
    he
  choose c a hc ha he using auxLemma
  use .mk c a fun d i => p.tariff w₁ G d.cost (d.mass p.q) (a d i).e, h, hc, ha, he,
    by simp
def _root_.Grammar.Params.buffer :=
  p.K * p.q ^ p.K + p.B + (p.H + p.M) * Nat.patchBits hd
section
variable {G p} {A : U₁.Catalog (Grammar.Extended D₁)} (h : p.Correct w₁ Z₁ k G A)
include h
theorem _root_.Grammar.Params.Correct.well [HasOpenLift] (hw : 12 * p.K ≤ w₁)
    (hz : p.buffer w₁ ≤ Z₁) :
    Nat.Kit.Well A.output.full p.K (4096 * w₁) ((p.K + 2) * Z₁) (12 * k)
    where
  size
    c := by
    simpa using
      (by
        obtain ⟨P⟩ := Nat.CutDeck.exhibit.infer1
        let ⟨j, hj⟩ := A.surj P (A.output.proj.cfg c) rfl
        refine hj.symm ▸ (?_ : A.after.infer1.card ≤ _)
        simp [Nat.CutDeck.Catalog.after, Multiset.sum_tab, Grammar.Zipper.rows]
        apply le_trans <| Finset.sum_le_sum fun i _ => h.alt.infer2.size
        simp_all [Finset.mul_sum.infer3.symm, P.size, h.ready.size] :
        (A.output.proj.cfg c).rows.card ≤ _)
  heat r := h.alt .. |>.heat r.1.2
  charge r
    f := by
    simp [Nat.Deck.full, Nat.CutDeck.Catalog.output]
    split
    · let ⟨⟨⟨d, i⟩, v⟩, s⟩ := r
      have auxLemma f : |d.cost f| ≤ p.K * Z₁
      let := Fintype.ofFinite d.W.V
      simp [Nat.Knit.cost, ← d.tab_row, Multiset.sum_tab]
      refine Finset.abs_sum_le_sum_abs.infer2.trans <| (le_trans
          <| Finset.sum_le_sum fun _ _ => h.ready.charge.infer2) ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, d.card]
      exact_mod_cast d.small.mul_le_mul_right Z₁
      unfold Grammar.Params.buffer at hz
      rw [h.charge, add_mul]
      have : 0 ≤ p.K * Z₁ := by positivity
      cases f
      exact auxLemma.infer1.trans (by omega)
      rename_i j
      fin_cases j <;> simp [Grammar.Params.tariff, Function.four]
      have : d.mass p.q ≤ _
      simpa [Nat.Knit.mass, ← d.tab_row] using p.mass_le.infer2 fun _ => h.ready.heat _
      omega
      grind
      unfold Grammar.Params.low
      grind
      exact
        Trans.trans abs_add_le.infer2
          (add_le_add (by solve_by_elim) <|
            ((by  have : (p.H + p.M) * w₁.patchBits ≤ Z₁ := by omega
                  refine abs_le.mpr ⟨le_trans ?_ h.alt.infer2.lower, h.alt.infer2 |>.upper.trans ?_⟩
                  simp
                  exact_mod_cast
                    (Nat.mul_le_mul_right _ (p.LH.trans Nat.le_add_right.infer2)).trans this
                  linarith : |A.alt.infer2.e| ≤ Z₁)).trans (by omega))
    tauto
  records := fun t =>
    by
    have hs r hr : Nat.card (A.output.rule r).state ≤ 2 ^ (1000 * (t + 1) * w₁.patchBits) :=
      Trans.trans (h.alt.infer2.states r.2)
        (Nat.pow_le_pow_right Nat.zero_lt_two
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hr))))
    have hc : Nat.card A.output.R ≤ 2 ^ (6 * w₁) := by
      have hv t : Nat.card (A.win t).V ≤ _ :=
        h.alt.infer2.size.trans
          (Trans.trans (t.1.small.mul_le_mul_left _) (hw.trans Nat.lt_two_pow_self.le))
      apply
        (LE.le.card_semidirect
            (LE.le.card_semidirect
              ((Grammar.finite_card_list
                        ((Function.LeftInverse.injective (g := (↑)) fun _ => by simp :
                              Multiset.toList.Injective).comp
                          fun _ _ => Nat.CutDeck.Desc.ext) <|
                      by simp_all [Nat.CutDeck.Desc.small]).2.trans
                (Trans.trans (Nat.pow_le_pow_left (by omega) _) h.ready.vocabulary))
              fun d => Trans.trans Nat.card_fin.infer1 (h.count d))
            hv).trans
      simp [pow_add.infer3.symm]
      grind [Nat.patchBits]
    let f (r : { r // A.output.full.heat r ≤ t }) :
        (r : { r // A.output.heat r ≤ t }) × (A.output.rule r.1).state := .mk ⟨r.1.1, r.2⟩ r.1.2
    let g (s : (r : { r // A.output.heat r ≤ t }) × (A.output.rule r.1).state) :
        A.output.full.R := .mk s.1.1 s.2
    apply
      ((Nat.card_le_card_of_injective f fun _ _ h => Subtype.ext <| congrArg g h).trans
        (LE.le.card_semidirect ((Subtype.val_injective.card_le_card_of_injective _).trans hc)
          fun r => hs r.1 r.2)).trans
    rw [pow_add.infer3.symm]
    refine Nat.pow_le_pow_right (by decide) ?_
    unfold Nat.patchBits
    grind
omit h in
theorem _root_.Nat.Window.factor_bound {s} (W : b.Window s) r
    (hs : ∀ v, (r v).Small (p.bits w₁)) (hc : Nat.card W.V ≤ 12 * p.K) y :
    |W.part r y| ≤ 2 ^ (p.C * w₁.patchBits) := by
  trans 2 ^ (p.bits w₁ * Nat.card W.V)
  let := Fintype.ofFinite
  rw [Nat.Window.part, Map.partition_eq]
  trans ∑ _s : ∀ v, r v |>.state, 1
  refine Trans.trans Finset.abs_sum_le_sum_abs.infer2 (Finset.sum_le_sum fun s _ => ?_)
  split
  exact LocalRule.abs_prod_wt hs s
  simp
  simp
  simp only [Fintype.card_eq_nat_card]
  exact_mod_cast LocalRule.card_states hs
  apply pow_le_pow_right₀ (by decide)
  rw [Grammar.Params.bits, mul_right_comm]
  exact
    Nat.mul_le_mul_right.infer1 <|
      (hc.mul_le_mul_left p.F).trans
        (by
          unfold Grammar.Params.C
          omega)
end
section
variable {I : Type} {b₁ : FnN I} {L : ∀ i, Nat.CutDeck (b₁ i) D₁ p.rate p.K}
  (A : ∀ i, (L i).Catalog (Grammar.Extended D₁)) {x : ∀ i, Fin (b₁ i) → Bool}
  {c : ∀ i, (L i).Cfg (x i)} (P : ∀ i, (L i).Exhibit (c i)) {p}
abbrev _root_.Grammar.Step.Fiber (c : ∀ i, (L i).Cfg (x i)) :=
  (i : I) → { u // (A i).back u = c i }
abbrev _root_.Grammar.Step.Parts :=
  (i : I) × (P i).I
abbrev _root_.Grammar.Step.Parts.desc (s : Grammar.Step.Parts P) :=
  P s.1 |>.d s.2
abbrev _root_.Grammar.Step.Parts.stepJ s :=
  (A s.1).J (Grammar.Step.Parts.desc P s)
abbrev _root_.Grammar.Step.Choices :=
  ∀ s, Grammar.Step.Parts.stepJ A P s
abbrev _root_.Grammar.Step.Parts.stepAlt s (t : Grammar.Step.Parts.stepJ A P s) :=
  A s.1 |>.alt _ t
def _root_.Grammar.Step.equiv : Grammar.Step.Choices A P ≃ Grammar.Step.Fiber A c :=
  (Equiv.piCurry fun i s => Grammar.Step.Parts.stepJ A P ⟨i, s⟩).trans
    (Equiv.piCongrRight fun i => (A i).equiv _)
abbrev _root_.Grammar.Step.Choices.nextTuple (z : Grammar.Step.Choices ..) i :=
  A i |>.expand (P i) fun ξ₁ => z ⟨i, ξ₁⟩
variable {w Z n G j A} [Fintype I] (h : ∀ i, p.Correct w Z n G (A i))
theorem _root_.Grammar.Step.parts_le :
    Fintype.card (Grammar.Step.Parts P) ≤ p.q.grammarVolume c := by
  simp [Trans.trans (Finset.sum_le_sum fun i _ => P i |>.parts) (p.qpos.size_le_volume c)]
variable {P} in
theorem _root_.Grammar.Step.sum_mass :
    ∑ s, (Grammar.Step.Parts.desc P s).mass p.q = p.q.grammarVolume c ∧
      ∑ s, (Grammar.Step.Parts.desc P s).cost = Grammar.bill c := by
  constructor
  all_goals
    rw [Fintype.sum_sigma]
    congr with i
    simp [← (P i).rows, Multiset.cutDeckFlat, Nat.Knit.mass, Nat.Knit.cost, Multiset.map_bind,
      Multiset.sum_tab]
theorem _root_.Grammar.Step.arity [SparseGenus] :
    p.rate * ∑ s, (Grammar.Step.Parts.desc P s).k ≤ p.q.grammarVolume c := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Trans.trans (Finset.sum_le_sum fun i => ?_) (p.qpos.size_le_volume c)
  let P := P i
  let L := L i
  let := c i
  let pid := L.part ∘ P.d.cutDeckPresent
  simp [P.tab.symm]
  apply
    le_trans.infer1
      ((L.guarantee (P.tab.symm ▸ this.valid) P.realized).2.bound 0 <|
        SparseGenus.sparse
          <| .intro 0 fun u hu _ => by
            rw [P.panel.disk u ⟨hu.sum, by simp_all [hu.neg]⟩,
              (by
                rw [List.eq_replicate_iff]
                use List.length_map ..
                intro x hx
                obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
                apply hu.zero _ _ <| by simp at hd; obtain ⟨j, rfl⟩ := hd; simp
                simp : List.map u _ = _),
              Map.area_replicate_zero])
  let ⟨e, _⟩ :=
    Nat.Window.stub_bijective _ (p := fun d => pid d.1 ≠ pid (P.disk.flip d |>.1)) fun i d =>
      L.outer_iff P.realized _ |>.symm.trans Function.cutDeckCross.infer3
  rw [Map.cross, ← Nat.card_congr e]
  simp
  rfl
include h
theorem _root_.Grammar.Step.Choices.bill_next z :
    Grammar.bill (Grammar.Step.Choices.nextTuple A P z) =
      ∑ s,
        p.tariff w G (s.desc P).cost ((s.desc P).mass p.q)
          (Grammar.Step.Parts.stepAlt A P s (z s)).e := by
  rw [Fintype.sum_sigma]
  exact Fintype.sum_congr _ _ fun i => by
    erw [Nat.Knit.cost, Multiset.map_bind, Multiset.sum_bind, Multiset.map_tab, Multiset.sum_tab]
    simp_all [Grammar.Zipper.rows, Function.multisetTab, Nat.CutDeck.Catalog.output,
      Fintype.sum_eq_single Classical.ofNonempty, (h i).charge]
variable [HasOpenLift] [SparseGenus]
theorem _root_.LT.lt.stepBounds (hw : 0 < w) (ht₁ : 4 * p.a * p.K * ∑ i, b₁ i ≤ b)
    (u : Grammar.Step.Fiber A c)
    (ha : p.gate w b G |>.Accept j <| Grammar.bill (u · |>.1)) :
    p.a * p.q.grammarVolume (u · |>.1) ≤ b ∧
      -p.depth w b ≤ (p.gate w b G).exponent j (Grammar.bill (u · |>.1)) := by
  let P i := Classical.choice (Nat.CutDeck.exhibit (c i))
  obtain ⟨z, rfl⟩ := Grammar.Step.equiv A P |>.surjective u
  change _ ∧ _ ≤ (p.gate ..).exponent j (Grammar.bill z.nextTuple)
  erw [z.bill_next P h, p.accept_sum, Grammar.Step.sum_mass.1, Grammar.Step.sum_mass.2] at ha
  obtain ⟨-, hv, hclip⟩ := ha
  rw [(by
      rw [Fintype.sum_sigma]
      apply rfl.sum_congr
      intros
      erw [Nat.Knit.mass, Multiset.map_bind, Multiset.sum_bind, Multiset.map_tab,
        Multiset.sum_tab]
      congr with
      erw [Multiset.map_tab]
      rfl : Nat.grammarVolume .. = ∑ s, (Grammar.Step.Parts.stepAlt A P s _).mass p.q),
    Grammar.Step.Choices.bill_next P h, p.exponent_sum, Grammar.Step.sum_mass.2]
  let e s := (Grammar.Step.Parts.stepAlt A P s (z s)).e
  have hi : -2 * (p.L : ℤ) * w.patchBits * b ≤ G.exponent j (Grammar.bill c) + ∑ s, e s ∧
      p.B * (Finset.univ.filter fun s => 2 * (p.B : ℤ) * p.L * w.patchBits ≤ e s).card ≤ b := by
    let bit := 2 * (p.B : ℤ) * p.L * w.patchBits
    have hsum : (∑ s, if bit ≤ e s then bit else 0) ≤ ∑ s, (e s + p.L * w.patchBits) :=
      Finset.sum_le_sum fun s _ => by have := (h s.1).alt _ (z s) |>.lower; grind
    simp only [← Finset.sum_filter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ] at hsum
    have := mul_le_mul_of_nonneg_left
      (show (Fintype.card (Grammar.Step.Parts P) : ℤ) ≤ b by
        exact_mod_cast (Grammar.Step.parts_le P).trans hv)
      (by positivity : 0 ≤ (p.L : ℤ) * w.patchBits)
    constructor
    · have : 0 ≤ (Finset.univ.filter fun s => bit ≤ e s).card * bit := by positivity
      linarith [hclip.1, hsum]
    · simp [Int.ofNat_le.symm]
      apply le_of_mul_le_mul_left.infer1 <| show 0 < (p.L : ℤ) * w.patchBits by
        exact mul_pos (Nat.cast_pos.mpr p.lpos) (by unfold Nat.patchBits; positivity)
      linarith [hclip.1, hclip.2.2, hsum]
  constructor
  have := hclip.2.1
  rw [Grammar.Params.B] at this hi
  have := Grammar.Step.arity P
  have := Finset.sum_le_sum (s := Finset.univ) fun s _ => ((h s.1).alt _ (z s)).shrink
  simp [Grammar.Params.B, ← neg_mul, Grammar.Params.allowance, Grammar.Params.low,
    Grammar.Params.high, Finset.sum_add_distrib, ← Finset.mul_sum,
    (by simpa [Fintype.sum_sigma] using rfl.sum_congr fun i _ => P i |>.terms :
        ∑ s, (Grammar.Step.Parts.desc P s).terms = ∑ i, b₁ i), Grammar.Step.sum_mass.1] at this
  grind
  grind [Grammar.Params.depth]
theorem _root_.LT.lt.stepNear {P} :
    0 < w →
      ∑ i, b₁ i ≤ b →
        Nat.GateOK G w₁ →
          CostGate.Budgeted (L · |>.full) G x j p.q b P →
            Real.Near (Nat.diagonalErr (2 * b)) (G.bundleValue (L · |>.full) x j)
              (CostGate.bundleValue (A · |>.output.full) (p.gate w b G) x j) := by
  intro hw ht hg hb
  rw [Nat.Deck.bundle_eq, Nat.Deck.bundle_eq, Grammar.sum_pi_fiber (A · |>.back)]
  let B :=
    Finset.univ.filter fun c : ∀ i, (L i).Cfg (x i) =>
      G.Accept j (Grammar.bill c) ∧ Nat.grammarVolume p.q c ≤ b
  rw [B.subset_univ.sum_subset.infer1.symm, B.subset_univ.sum_subset.infer1.symm]
  apply Real.Near.sum_budget (n := 4 * w.patchBits * b) (k := 2 * w * b)
  intro c hc
  let ⟨ha, hv⟩ := (Finset.mem_filter.mp hc).2
  · let P i := Classical.choice (Nat.CutDeck.exhibit (c i))
    rw [← Grammar.Step.equiv A P |>.sum_comp]
    change
      Real.Near _ _
        (∑ z,
          (p.gate ..).coeff j (Grammar.bill (Grammar.Step.Choices.nextTuple A P z)) *
            ∏ i, A.infer1.output.weight (Grammar.Step.Choices.nextTuple ..))
    simp_rw [Grammar.Step.Choices.bill_next P h, fun i j =>
      (A i).output.weight_eq ((A i).expand _ j) Grammar.Zipper.tab_present.infer2
          ((P i).inv.matches_glue _ _ ((A i).tag _ j) (P i).fits) ▸
        (P i).inv.windowFactor _ _ fun v => (h i).alt .. |>.small _,
      fun i =>
      (L i).toDeck.weight_eq _ (P i).tab (P i).realized ▸
        (P i).inv.windowFactor _ _ fun v => p.wide (h i).ready _,
      Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine
      Real.Near.sum_budget (k := _ * b) (n := p.C * w.patchBits * b) ?_
        (by
          simp [pow_mul, Finset.prod_pow_eq_pow_sum]
          apply Nat.pow_le_pow_right (by positivity)
          simpa [Fintype.sum_sigma] using
            Trans.trans p.rate_pos.le_mul_of_pos_left.infer1
              (Trans.trans (Grammar.Step.arity P) hv))
        ?_
    intro y _
    unfold Grammar.bill at ha
    simpa only [Finset.sum_filter, CostGate.coeff, Grammar.Params.accept_sum,
      Grammar.Params.exponent_sum, Grammar.Step.sum_mass, ha, hv, true_and, ite_mul,
      MulZeroClass.zero_mul, Grammar.bill, Fintype.prod_sigma, Int.cast_prod] using!
      p.B.clip_prod p.C p.L w.patchBits b _ _ _ _ p.bpos
        (by
          unfold Nat.patchBits
          omega)
        le_max_left.infer2 (by simpa [CostGate.exponent, hg.top, hg.zero, add_comm] using ha G.τ)
        ((Grammar.Step.parts_le P).trans hv)
        fun s => by
          simp
          exact
            Trans.trans ((h s.1).count _)
              (Nat.pow_le_pow_right (of_decide_eq_true rfl) <|
                Nat.mul_le_mul_right.infer1 <| by
                  unfold Grammar.Params.C
                  omega)
        fun s => by
          let := Grammar.Step.Parts.desc P s
          exact_mod_cast
            this.W.factor_bound this.rule (fun _ => p.wide (h s.1).ready _)
              ((this.card.trans_le this.small).trans (by omega)) ((y s.1).get s.2)
        (fun s t =>
          Nat.Window.factor_bound _ _ ((h s.1).alt ..).small
            (((h s.1).alt ..).size.trans
              ((Grammar.Step.Parts.desc P s).small.mul_le_mul_left _))
            ((y s.1).get s.2))
        fun s => h s.1 |>.exact_expansion ..
    unfold Grammar.Params.C Grammar.Params.bits
    grind
  have hc i :=
    Nat.le_sub_of_add_le <| Trans.trans (Nat.le_self_pow p.kpos.ne' _) (h i).ready.vocabulary
  have count :=
    Grammar.card_soups hc (fun _ _ e => Subtype.ext <| funext (Nat.Knit.Cfg.ext <| congrFun e ·))
      fun c : B => Trans.trans (p.qpos.size_le_volume c.1) (Finset.mem_filter.mp c.2).2.2
  have := Finset.sum_le_sum (s := Finset.univ) fun i _ => Nat.succ_le_of_lt (L i).pos
  simp [Nat.le_self_pow hw.ne', pow_mul.infer3.symm] at count this
  refine count.trans <| Nat.pow_le_pow_right (of_decide_eq_true rfl) ?_
  nlinarith
  unfold Nat.patchBits
  nlinarith
  intro c _ hc
  let P i := Classical.choice (Nat.CutDeck.exhibit (c i))
  rw [← Grammar.Step.equiv A P |>.sum_comp]
  refine Finset.sum_eq_zero fun z _ => (?_ : (p.gate ..).coeff j (Grammar.bill z.nextTuple) * _ = 0)
  simp [CostGate.coeff, Grammar.Step.Choices.bill_next P h, p.accept_sum,
    Grammar.Step.sum_mass]
  grind
  intro c _ hc
  erw [CostGate.coeff]
  split
  rename_i ha
  change G.Accept j (Grammar.bill c) at ha
  by_contra hz
  simp [B, ha, Finset.prod_eq_zero_iff] at hz hc
  have H i : ∃ u, (L i).proj.cfg u = c i
  rw [nonempty_subtype.symm]
  by_contra!
  exact hz i finsum_of_isEmpty.infer1
  choose u hu using H
  obtain rfl := funext hu
  simp [Grammar.bill_proj, Grammar.volume_proj] at ha hc
  exact hc.not_ge (hb u ha)
  simp
end
def _root_.Nat.paramsArea (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) r :=
  12 ^ r * s.B hd
variable (t₂) (s₁ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) (m₁ z₁ t₃)
  (s₂ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) {X : Type} {b₁ : FnN X}
  (S : Nat.Slab.Each b₁)
def _root_.Nat.paramsWidth r :=
  4096 ^ r * s₁.B (t₂ + 1)
def _root_.Grammar.Params.cap r :=
  (p.K + 2) ^ r * s₁.B (t₂ + 50)
def _root_.Nat.paramsDim :=
  1 + 4 * hd
def _root_.Nat.paramsTerminals :=
  s₁.N * s₁.B hd
def _root_.Grammar.Params.quota r :=
  p.a ^ (t₂.T - r) * (Nat.paramsTerminals hd t₂ * t₂.B 1)
structure _root_.Grammar.Params.Plan m z t
    (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) e where
  shrink : p.a = 2 ^ (m + 1)
  reserve : 4 * p.a * p.K ≤ s.B 1
  initial : s.B m * 2 ^ s.B t ≤ 2 ^ s.B (t + 1)
  basic_width r : 12 * p.K ≤ t.paramsWidth s r
  buffer_le_cap {r} : r ≤ s.T → p.buffer (t.paramsWidth s r) ≤ p.cap t s r
  depth_ok {r} : r ≤ s.T → p.depth (t.paramsWidth s r) (p.quota z s r) ≤ s.D
  labels_ok {r d} :
    r ≤ s.T →
      d ≤ r.paramsDim →
        p.K.grammarOverhead e (m.paramsArea s r) (p.cap t s r) d ≤ 2 ^ t.paramsWidth s r
  patch r : p.CanPatch (t.paramsWidth s r)
  dimensions : s.T.paramsDim ≤ s.B 1
  final_width : (p.K + 1) * t.paramsWidth s s.T ≤ s.B (t + 100)
  final_cap : p.cap t s s.T ≤ 2 ^ s.B 1
structure _root_.Grammar.Params.Stage r where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ Nat.paramsDim r
  G : CostGate D
  ok : s₂.D.GateOK G
  U : ∀ x, Nat.Kit ..
  well x :
    Nat.Kit.Well (U x) p.K (t₃.paramsWidth s₂ r) (p.cap t₃ s₂ r) (Nat.paramsArea m₁ s₂ r)
  invariant {I} [Fintype I] (a : I → X) (ha : ∑ i, b₁ (a i) ≤ z₁.paramsTerminals s₂) x j :
    j ≤ 0 →
      Real.Near (Nat.diagonalErr (p.quota z₁ s₂ r)) (2 ^ j * ∏ i, (S _).value (x i))
          (G.bundleValue (fun i => U <| a i) x j) ∧
        G.Budgeted (fun i => U _) x j p.q (p.quota z₁ s₂ r)
          (if r = 0 then True else fun v => -s₂.D ≤ v)
attribute [instance] Grammar.Params.Stage.finite
end
open Classical
theorem _root_.PatchImpliesCompression.assemblyStep [HasPanelCert] [HasOpenLift] [SparseGenus]
    [HasSeparator] : Diagonal.PatchRule → Diagonal.HasCompression := @fun patch m z t _ => by
  let ⟨K, ⟨e, hK, sep⟩⟩ := HasSeparator.scheme (12 * 2 ^ (m + 1))
  let ⟨M, _, exp⟩ := patch K
  let p : Grammar.Params := .mk (2 ^ (m + 1)) K M (by simp) hK
  let ⟨w, hw⟩ := Filter.eventually_atTop.mp <| exp p.L p.H p.ML <| p.ML.trans_le p.LH
  use m + t + 50 + z + e + p.a + p.L + w + 4 * p.a * p.K + 12 * p.K + p.buffer 1
  intro s hs
  unfold Grammar.Params.buffer Nat.patchBits at hs
  have π : p.Plan m z t s e
  have hm : m ≤ s.T := by omega
  have ht : t + 50 ≤ s.T := by omega
  have hK : p.K ≤ s.T := by omega
  have : s.T ≤ s.B 1 := diag_bound s rfl
  have hlo r : s.B 1 ≤ t.paramsWidth s r :=
    Trans.trans (s.B_mono (Nat.le_add_left 1 t)) (Nat.le_mul_of_pos_left.infer1 <| by positivity)
  have slack C Z (h : Z + C ≤ s.B 1) {r} (hr : r ≤ s.T) :
    Z + C * t.paramsWidth s r ≤ s.B (t + 14)
  rw [show t + 14 = 1 + (12 + (t + 1)) by omega, s.B_add]
  apply le_trans _ h.mul_le_mul_right.infer1
  rw [add_mul]
  gcongr
  exact Nat.le_mul_of_pos_right _ s.B_pos.infer1
  rw [s.B_add, s.B_eq 12, pow_mul]
  exact Nat.mul_le_mul_right _ (hr.pow_le_pow_right (by norm_num))
  refine .mk rfl (by omega) ?_ (by grind) ?_ ?_ ?_ ?_
    (by simpa [Nat.paramsDim] using diag_bound s rfl) ?_ ?_
  rw [s.B_eq m, pow_add.infer3.symm, s.B_add]
  apply Nat.pow_le_pow_right (of_decide_eq_true rfl)
  apply le_trans.infer1 <| Nat.mul_le_mul_left _
    (hm.diag s <| diag_bound s rfl : m * s.T + 1 ≤ _)
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ s.B_pos.infer1) _
  intro r hr
  rw [Grammar.Params.buffer, Nat.patchBits, mul_assoc.infer3.symm]
  exact
    Trans.trans (slack _ _ (by omega) hr)
      (Trans.trans (s.B_mono (by omega)) (Nat.le_mul_of_pos_left.infer1 <| by positivity))
  intro r hr
  rw [Grammar.Params.depth, Nat.paramsWidth, Grammar.Params.quota, Nat.paramsTerminals,
    mul_assoc s.N, mul_left_comm.infer1 s.N, mul_left_comm.infer1, s.B_eq.infer1, s.B_eq z]
  unfold Nat.patchBits
  exact hr.diag s <| (Nat.le_of_add_right_le ht).diag s <| (show p.L ≤ s.T by omega).diag s <|
    (show p.a ≤ s.T by omega).diag s <| (show z ≤ s.T by omega).diag s <| diag_bound s rfl
  intro r d hr hd
  apply le_trans.infer1 <| Nat.pow_le_pow_right (of_decide_eq_true rfl) <| hlo r
  rw [Grammar.Params.cap, Nat.paramsArea, s.B_eq, s.B_eq.infer1]
  unfold Nat.paramsDim at hd
  unfold Nat.grammarOverhead
  exact hm.diag s <| ht.diag s <| (show e ≤ s.T by omega).diag s <| hK.diag s <| hr.diag s <|
    hd.diag s <|
      (fun {x : ℕ} (hx : x ≤ 2 ^ s.T ^ 8) => (hx.diag s <| diag_bound s rfl :
        (x * (x * 4) ^ 4 + 2) ^ p.K ≤ 2 ^ s.B 1)) (diag_bound s rfl)
  intro r
  exact hw.infer1 <|
    (le_trans (by omega) (hlo r)).trans (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)
  simpa using Trans.trans (slack _ 0 (by omega) le_rfl) (s.B_mono (by omega))
  rw [Grammar.Params.cap, s.B_eq]
  exact hK.diag s <| ht.diag s <| diag_bound s rfl
  intro _ b S hb hs
  suffices h : ∀ r ≤ s.T, Nonempty <| p.Stage m z t s S r
  let ⟨u⟩ := h s.T le_rfl
  refine
    ⟨.mk u.D (u.dim_le.trans π.dimensions) u.G u.ok.slope u.ok.limit u.U
        (fun x => u.well x |>.tiny π.final_width π.final_cap) ?_⟩
  refine @fun I _ a ha x j hj =>
    ⟨by simpa [Grammar.Params.quota, Nat.paramsTerminals] using u.invariant a ha x j hj |>.1,
      fun c => (?_ : _ → _)⟩
  intro h
  have := u.invariant a ha x j hj |>.2
  simp [s.T_pos.ne', Grammar.Params.quota] at this
  let ⟨hv, hd⟩ := this c h
  use Trans.trans (p.qpos.size_le_volume c) hv, hd, by
    simpa [CostGate.exponent, u.ok.top, u.ok.zero, add_comm] using h u.G.τ
  intro r hr
  induction r
  refine
    ⟨Unit, by simp [Nat.paramsDim], Grammar.Init.gate,
      ⟨by solve_by_elim, by solve_by_elim, rfl, rfl⟩,
      fun x => Nat.Slab.initKit _ (hb x) <| hs x,
      fun x =>
        { size := fun c => by
            simpa [Nat.paramsWidth, Nat.paramsArea] using (S x).initSize (hb x) (hs x) c
          heat := fun _ => Nat.zero_le.infer1
          charge := by solve_by_elim
          records := fun t =>
            Subtype.val_injective.card_le_card_of_injective.trans
              (((hs x).size.card_semidirect ((hs x).small · |>.card)).trans
                (π.initial.trans (Nat.pow_le_pow_right Nat.zero_lt_two
                  (by grind [Nat.paramsWidth, Nat.paramsArea])))) }, ?_⟩
  intro I _ a ha x j hj
  constructor
  simp [CostGate.bundleValue, Nat.Knit.cost, Nat.Slab.initKit, CostGate.Accept, Grammar.Init.gate,
    hj]
  simpa [fun i => Grammar.Init.value _ (by solve_by_elim) (hs (a i)), Fintype.prod_sum,
    Finset.mul_sum,
    CostGate.exponent] using!
    Real.Near.refl.infer1.mono
      (by
        unfold Nat.diagonalErr
        positivity)
  intro c _
  use le_trans ?_ ((ha.mul_le_mul_right (s.B m)).trans ?_)
  simp
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i => by
    simp [Nat.Knit.mass, Nat.Slab.initKit]
    exact Trans.trans (Nat.Slab.initSize _ _ _ <| c i) (Nat.le_mul_of_pos_left.infer1 <|
        by solve_by_elim)
  simp [Grammar.Params.quota, π.shrink, pow_mul.infer3.symm, ← s.B_eq, mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [s.B_add.infer2.symm]
  apply s.B_mono
  omega
  rename_i r ih
  change r < s.T at hr
  let ⟨u⟩ := ih hr.le
  let ⟨sep, hsep⟩ := sep (m.paramsArea s r)
  have hb : ∀ x, b x ≤ m.paramsArea s r := fun x => by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (of_decide_eq_true rfl)))
    apply le_trans _ (hs x).size
    simpa using Nat.card_le_card_of_injective.infer1 (S x).panel.root_injective
  have hw := π.basic_width r
  have := p.kpos
  have hpos : 0 < t.paramsWidth s r := by omega
  have reset x : ∃ L, Nonempty (L.full.Refines (u.U x)) ∧ Nat.CutDeck.Ready L ..
  have h := u.well x
  have : NeZero <| b x := .mk (by grind)
  let ⟨cert⟩ := HasPanelCert.scheme (m.paramsArea s r) (b x)
  obtain ⟨send, hs, h₁, h₂⟩ := (u.U x).sock.recode _
  let : Nat.Kit.Reset .. :=
    .mk h cert sep send hs
        (fun r i => by
          refine
            Trans.trans (by solve_by_elim)
              (((le_trans
                        (Nat.card_le_card_of_injective (fun r => .mk r <| h.heat r) fun _ _ =>
                          by simp)
                        (h.records p.K)).mul_le_mul_right
                    _).trans
                ?_)
          rw [show 16 = 2 ^ 4 by decide, pow_add.infer3.symm]
          apply Nat.pow_le_pow_right (of_decide_eq_true rfl)
          grind) <|
      @fun r hr i => by
      refine Trans.trans (h₂ r hr.le i) ((Nat.mul_le_mul_right _ (h.records 0)).trans ?_)
      rw [show 8 = 2 ^ 3 by decide, pow_add.infer3.symm]
      gcongr <;> omega
  exact ⟨this.deck, ⟨this.refines⟩, this.ready (by grind) hsep <| π.labels_ok hr.le u.dim_le⟩
  choose L ref ready using reset
  choose A h using fun x => p.catalog (ready x) (π.patch r) u.G
  let refines x := Classical.choice <| ref x
  refine ⟨_, ?_, _, p.gate_ok u.ok hpos <| π.depth_ok hr.le, (A · |>.output.full), ?_, ?_⟩
  simpa [Nat.paramsDim, Nat.mul_add, ← Nat.add_assoc] using u.dim_le
  intro x
  simpa [Nat.paramsWidth, Grammar.Params.cap, Nat.paramsArea, pow_succ', mul_assoc]
    using h x |>.well hw <| π.buffer_le_cap hr.le
  intro I _ a ha x j hj
  let ⟨hn, hb⟩ := u.invariant a ha x j hj
  have eq : p.quota z s r = p.a * p.quota z s (r + 1)
  simp [Grammar.Params.quota, show s.T - r = s.T - (r + 1) + 1 by omega, pow_succ', mul_assoc]
  have ht : 4 * p.a * p.K * ∑ i, b (a i) ≤ p.quota z s r
  rw [mul_comm]
  exact Trans.trans (Nat.mul_le_mul ha π.reserve) (Nat.le_mul_of_pos_left.infer1 <| by positivity)
  constructor
  rw [←
    show u.G.bundleValue _ x j = u.G.bundleValue _ x j
      by
      apply
        Fintype.sum_equiv
          (Equiv.piCongrRight fun i => Equiv.ofBijective _ ((refines (a i)).bijective _))
      simp [Nat.Kit.weight, Nat.Kit.Refines.wt]] at hn
  let := p.quota z s (r + 1)
  have hlt : this < p.quota ..
  exact
    eq ▸
        lt_mul_of_one_lt_left
          (Nat.mul_pos (by positivity)
            (Nat.mul_pos (Nat.mul_pos s.N_pos (s.B_pos _)) (s.B_pos _))) <|
      by grind
  apply
    ((hn.mono (Diagonal.err_anti hlt)).trans
        ((hpos.stepNear (fun i => h.infer1) ((Nat.le_mul_of_pos_left _ (by positivity)).trans ht)
                u.ok <|
              by
              intro
              rw [← Grammar.volume_proj, ← Grammar.bill_proj (fun i => (refines (a i)).toProj)]
              exact hb _).mono
          (Diagonal.err_anti (by omega : this < _)))).mono
  simpa [two_mul, Nat.add_comm] using Nat.two_pow_mul_err_add 1 this |>.le
  have := π.depth_ok hr.le
  intro
  rw [← Grammar.volume_proj, ← Grammar.bill_proj (fun i => A (a i) |>.output.proj)]
  intro ha
  let ⟨hv, he⟩ := hpos.stepBounds (fun i => h _) ht (fun i => .mk _ rfl) ha
  use Nat.le_of_mul_le_mul_left (hv.trans eq.le) p.apos, le_trans (by omega) he
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open Classical
variable {S : Signals D₁} {w k l m n}
def _root_.Function.lowBits : ℕ → FnZ D₁ → Signals D₁ := fun n x =>
  Set.range fun i : Fin n => fun s => x s |>.testBit i
def _root_.Nat.Low w (S : Signals D₁) k n x :=
  Nat.Makes w S k <| Function.lowBits n x
section
variable {x y : FnZ D₁} (h : Nat.Low w S k n x)
theorem _root_.Nat.Low.mono : w.Low S k n x → k ≤ l → Nat.Low w S l n x :=
  fun h hk => Nat.Makes.mono h hk
def _root_.Nat.Low.congr (he : ∀ s, x s = y s) :=
  funext he ▸ h
theorem _root_.LE.le.lowInput : x.lowBits n ⊆ S → w.Low S k n x := fun hx =>
  Nat.Makes.stop <| by solve_by_elim
theorem _root_.Nat.Low.const a : w.Low S k n <| fun _ => a := by
  apply Nat.Makes.stop
  rintro _ ⟨i, rfl⟩
  exact .inr <| .intro _ rfl
def _root_.Nat.Low.bit {i} hi :=
  Nat.Makes.bit h ⟨.mk i hi, rfl⟩
theorem _root_.Nat.Low.of_bit (h : ∀ i < n, w.Bit S k fun s => x s |>.testBit i) :
    Nat.Low w S (n * k) n x := by
  simpa [Nat.Low, Function.lowBits] using Nat.Makes.range fun i : Fin n => by simp_all
theorem _root_.Nat.Low.cons :
    w.Bit S l m →
      w.Low S k n x → Nat.Low w S (l + k) (n + 1) fun s => Int.bit (m s) <| x s := by
  refine fun ha h => Nat.Makes.sub (ha.union h) ?_
  rintro _ ⟨⟨_ | i, hi⟩, rfl⟩
  simp
  exact .inr ⟨.mk i hi.lt_of_succ_lt_succ, by simp⟩
section
variable (h₃ : Nat.Low w S k (n + 1) x)
include h₃
def _root_.Nat.Low.bodd := (h₃.bit Nat.zero_lt_succ.infer1).congr fun s => by
  let := x s
  simpa [Int.bit_decomp] using this.div2.testBit_bit_zero this.bodd
theorem _root_.Nat.Low.div2 : w.Low S k n <| (x · |>.div2) := by
  apply h₃.sub
  rintro _ ⟨i, rfl⟩
  use i.succ,
    funext fun s => by
      let := x s
      simpa [Int.bit_decomp] using this.div2.testBit_bit_succ i this.bodd
end
variable (a b c)
def _root_.Bool.lowCarry :=
  a && b || (a || b) && c
def _root_.Bool.parity :=
  Bool.xor (Bool.xor a b) c
section
variable (g : Nat.Low w S l n y)
include h g
theorem _root_.Nat.Low.add_carry {a} (ha : w.Bit S m a) : w.Low S (k + l + m + 2
    * n) n fun s => x s + y s + (a s).toNat := by
  induction n generalizing S k l m x y a
  exact Nat.Makes.stop fun _ ⟨i, _⟩ => i.elim0
  rename_i n ih
  let := x.lowBits (n + 1) ∪ y.lowBits (n + 1) ∪ { a }
  have h' : w.Low this 0 .. := LE.le.lowInput (by solve_by_elim)
  have g' : w.Low this 0 .. :=
    LE.le.lowInput <| Set.subset_union_right.trans Set.subset_union_left
  have : w.Bit this 0 a := .input (.inr Set.mem_singleton.infer1)
  apply Nat.Makes.trans ((h.union g).union ha)
  apply
    ((Nat.Low.cons (h'.bodd.map₃ g'.bodd this Bool.parity)
            (ih h'.div2 g'.div2 (h'.bodd.map₃ g'.bodd this Bool.lowCarry))).congr
        (by grind [Int.bit_val, Bool.parity, Bool.lowCarry, Int.bodd_add_div2])).mono
  omega
theorem _root_.Nat.Low.add : w.Low S (k + l + 2 * n) n fun s => x s + y s := by
  simpa using h.add_carry g (Bool.false.bitConst (k := 0))
end
theorem _root_.Nat.Low.mul :
    w.Low S k n x →
      w.Low S l n y → Nat.Low w S (k + l + 3 * n * n) n fun s => x s * y s := by
  have auxLemma u v : (Int.bit Bool.false (u * v.div2) + if v.bodd then u else 0) = u * v
  conv_rhs => rw [v.bodd_add_div2.symm, mul_add, mul_left_comm]
  grind [Int.bit_val]
  intro h g
  induction n generalizing S k l y
  exact Nat.Makes.stop fun _ ⟨i, _⟩ => i.elim0
  rename_i n ih
  let T := x.lowBits (n + 1) ∪ y.lowBits (n + 1)
  have : w.Low T 0 .. := Set.subset_union_right.lowInput
  apply Nat.Makes.trans (h.union g)
  have hm : w.Low T (0 + (n + 1)) (n + 1) fun s => if (y s).bodd then x s else 0
  apply Nat.Makes.trans (Set.subset_union_left.lowInput.union this.bodd)
  apply Nat.Low.of_bit (k := 1) .. |>.mono
  omega
  intro i hi
  exact
    ((Nat.Bit.input (Or.inr Set.mem_singleton.infer1)).map₂
        (.input (k := 0) <| Or.inl <| .intro ⟨i, hi⟩ rfl)
        fun b t => if b then t else Int.testBit 0 i).congr
      fun s => by cases (y s).bodd <;> rfl
  apply
    (((Nat.Low.cons Bool.false.bitConst
                (ih
                  (LE.le.lowInput <| by
                    rintro _ ⟨i, rfl⟩
                    exact .inl <| .intro i.castSucc rfl)
                  this.div2)).add
            hm).congr
        (by solve_by_elim)).mono
  linarith
end
section
variable {x y} (h : S.Digits w k x) (g : S.Digits w l y)
theorem _root_.Signals.Digits.low (h : S.Digits w k x) n : w.Low S (n * k) n x :=
  .of_bit (by solve_by_elim)
theorem _root_.Signals.Digits.of_small
    (h : ∀ i < n + 2, w.Bit S k fun s => x s |>.testBit i)
    (hx : ∀ s, (x s).natAbs ≤ 2 ^ n) : S.Digits w k x := fun i => by
      by_cases i < n + 2
      grind
      apply (h.infer1 <| by solve_by_elim).congr
      grind [testBit_hi]
def _root_.Signals.Digits.of_low (h : Nat.Low w S k (n + 2) x) hx :=
  Signals.Digits.of_small (fun _ => h.bit) hx
def _root_.Signals.Digits.add n (bd : ∀ s, (x s + y s).natAbs ≤ 2 ^ n) :
    S.Digits w ((n + 2) * (k + l + 2)) fun s => x s + y s := by
  simpa [Nat.mul_add, Nat.mul_add, Nat.mul_comm.infer1 2] using Signals.Digits.of_low
      (h.low.infer1.add g.low.infer1) bd
def _root_.Signals.Digits.sub n (bd : ∀ s, (x s - y s).natAbs ≤ 2 ^ n) :
    S.Digits w ((n + 2) * (k + l + 3)) <| fun s => x s - y s := by
  rw [Nat.mul_add, Nat.mul_add]
  refine Signals.Digits.of_low ?_ bd
  let := n + 2
  apply
    (((h.low this).add_carry
            (Nat.Makes.trans g.low.infer1 <| by
              apply
                (Nat.Low.of_bit fun _ hi =>
                    (Set.Subset.rfl.lowInput : w.Low.infer1 0 ..).bit hi |>.not.congr
                      (by simp)).mono
              omega : Nat.Low w S (_ + this) this (y · |>.lnot))
            (Bool.true.bitConst (k := 0))).congr
        fun s => by cases y s <;> simp [Int.lnot] <;> omega).mono
  unfold this
  omega
def _root_.Signals.Digits.mul n (bd : ∀ s, (x s * y s).natAbs ≤ 2 ^ n) :
    S.Digits w ((n + 2) * (k + l + 3 * (n + 2))) fun s => x s * y s := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm.infer1 (3 * _)]
  exact Signals.Digits.of_low (h.low.infer1.mul g.low.infer1) bd
theorem _root_.Signals.Digits.neg (h : S.Digits w k x) n (bd : ∀ s, (x s).natAbs ≤ 2 ^ n) :
    S.Digits w ((n + 2) * (k + 3)) (-x ·) := by
  simpa using Int.digitsConst (k := 0) 0 |>.sub h n (by simp_all)
def _root_.Signals.Digits.lt n (hx : ∀ s, (x s).natAbs ≤ 2 ^ n) (hy : ∀ s, (y s).natAbs ≤ 2 ^ n) :
    w.Test S ((n + 3) * (k + l + 3)) <| fun s => x s < y s := by
  have bd s : (x s - y s).natAbs ≤ 2 ^ (n + 1) := by grind
  exact (h.sub g _ bd (n + 2)).test.congr fun s => by
    rw [testBit_hi (bd s) (by omega)]
    simp
variable (t) {z : β → FnZ D₁}
theorem _root_.Finset.prod_sign (h : ∀ i ∈ t, S.Digits w k (z i))
    (bd : ∀ i ∈ t, ∀ s, (z i s).natAbs ≤ 1) :
    S.Digits w (t.card * (2 * (k + 6))) (∏ i ∈ t, z i ·) := by
  apply Signals.Digits.of_low (n := 0)
  induction t using Finset.induction_on
  exact Nat.Low.const 1
  rename_i i t hi ih
  simp [hi.prod_insert, hi.card_insert_of_notMem]
  apply (((h i (Finset.mem_insert_self ..)).low _).mul
    (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => bd j (Finset.mem_insert_of_mem hj)))).mono
  linarith
  intro
  simp
  exact Finset.prod_le_one (by solve_by_elim)
end
@[simp]
theorem _root_.Codec.len_signed n : n.codecSigned.len = n + 2 := by
  simp [Nat.codecSigned, Codec.len]
variable {x} (c : Codec β)
theorem _root_.Codec.easy_signed_iff :
    (Nat.codecSigned n).Easy w S k x ↔ S.Digits w k (x · |>.val) :=
  ⟨fun h => (Signals.Digits.of_small fun i hi => h <| .mk i hi) fun s => (x s).2,
    fun h i => h i.1⟩
theorem _root_.Signals.Digits.eq {y} (h : S.Digits w k m) (g : S.Digits w l y) n
    (hx : ∀ s, (m s).natAbs ≤ 2 ^ n) (hy : ∀ s, (y s).natAbs ≤ 2 ^ n) :
    w.Test S ((n + 2) * (k + l + 2)) fun s => m s = y s := by
  simpa using
    Codec.Easy.eq (x := fun ξ₁ => ⟨_, hx ξ₁⟩) (y := fun ξ₁ => ⟨_, hy ξ₁⟩)
      (Codec.easy_signed_iff.mpr h) (by solve_by_elim)
def _root_.Nat.NDigits w S k (x : FnN D₁) :=
  Signals.Digits w S k (x ·)
section
variable {y} (h : Nat.NDigits w S k x) (g : Nat.NDigits w S l y)
include h in
theorem _root_.Nat.NDigits.cast : S.Digits w k (x ·) :=
  h
include h g
theorem _root_.Nat.NDigits.lt n :
    (∀ s, x s ≤ 2 ^ n) →
      (∀ s, y s ≤ 2 ^ n) → w.Test S ((n + 3) * (k + l + 3)) fun s => x s < y s :=
  fun hx hy => by simpa using h.cast.lt g.cast n hx hy
end
@[simp]
theorem _root_.Codec.len_fin m : m.codecFin.len = Nat.clog 2 m := by
  change Nat.card Fin.infer1 = _
  simp
@[simp]
theorem _root_.Codec.len_tiny α [Finite α] : (Codec.tiny α).len = Nat.clog 2 (Nat.card α) :=
  Codec.len_fin.infer1
theorem _root_.Codec.easy_fin_iff :
    (Nat.codecFin m).Easy w S k x ↔ w.NDigits S k (x · |>.val) := by
  refine ⟨fun h i => ?_, by solve_by_elim⟩
  cases lt_or_ge i _
  rename_i hi
  exact h <| .mk i hi
  rename_i hi
  exact Bool.false.bitConst.congr fun s => hi.finBit_hi.infer1.symm
theorem _root_.Nat.NDigits.ofBits_iff {a : D₁ → Fin n → Bool} :
    (w.NDigits S k fun xc => Nat.ofBits (a xc)) ↔
      ∀ i, Nat.Bit w S k fun xc => a xc i := by
  refine ⟨fun h i => h.infer1.congr fun _ => Nat.testBit_ofBits_lt.infer3, fun h i => ?_⟩
  change w.Bit S k fun s => Nat.ofBits.infer1 |>.testBit i
  by_cases i < n
  simp_all
  simp_all [Bool.false.bitConst]
theorem _root_.Codec.fast_fin m : (Nat.codecFin m).Fast w ((Nat.clog 2 m + 3) * 3) := by
  constructor
  simp
  omega
  exact
    ((Nat.NDigits.ofBits_iff.mpr .coord).lt (Int.digitsConst (k := 0) m) _
          (Nat.ofBits_lt_two_pow · |>.le) fun _ => Nat.le_pow_clog (of_decide_eq_true rfl) m).congr
      fun u =>
      by
        refine ⟨fun h => ⟨.mk _ h, funext fun _ => Nat.testBit_ofBits_lt.infer3⟩, ?_⟩
        rintro ⟨x, rfl⟩
        exact Trans.trans Nat.ofBits_testBit.infer2 (Trans.trans Nat.mod_le.infer2 x.isLt)
theorem _root_.Codec.fast_signed n : (Nat.codecSigned n).Fast w (7 * n + 37) := by
  constructor
  simp
  omega
  have : 2 ^ n ≤ 2 ^ (n + 2) := by grind
  apply
    ((((Nat.NDigits.lt ((Int.digitsConst (k := 0)) _)
                    (Nat.NDigits.ofBits_iff.mpr .coord : w.NDigits _ 0 Nat.ofBits) _ this
                    fun _ => Nat.ofBits_lt_two_pow _ |>.le).not.congr
                fun _ => not_lt).or
            ((Nat.NDigits.ofBits_iff.mpr (Nat.Bit.coord · |>.not) : w.NDigits _ 1 _) |>.lt
              ((Int.digitsConst (k := 0)) _) _ (fun _ => Nat.ofBits_lt_two_pow.infer1.le)
              this)).congr
        fun u =>
        (by constructor
            rintro ⟨⟨a | a, ha⟩, rfl⟩
            exact
              Or.inl <| Trans.trans Nat.ofBits_testBit.infer2 (Trans.trans Nat.mod_le.infer2 ha)
            right
            simpa [Nat.codecSigned, Int.testBit, Nat.ofBits_testBit] using Nat.mod_le.infer2
                |>.trans_lt ha
            rintro (hu | hu)
            use ⟨Nat.ofBits u, hu⟩, funext fun _ => Nat.testBit_ofBits_lt.infer3
            exact ⟨⟨.negSucc _, hu⟩, by simp [Nat.codecSigned, Int.testBit]⟩ : _ ↔ _) |>.symm).mono
  omega
def _root_.Codec.pos : c.idx ≃ c.len.Fin :=
  Finite.equivFin.infer1
def _root_.Codec.encNat : β ↪ Fin (2 ^ c.len)
    where
  toFun a := ⟨Nat.ofBits (c.val a <| c.pos.symm ·), Nat.ofBits_lt_two_pow.infer1⟩
  inj' a b
    e := c.inj <| funext fun i => by simpa using congrArg (·.val.testBit <| c.pos i) e
abbrev _root_.Codec.order :=
  LinearOrder.lift' c.encNat c.encNat.injective
variable {y c} (h : c.Easy w S k x) (g : c.Easy w S l y)
theorem _root_.Codec.easy_encNat_iff :
    c.Easy w S k x → w.NDigits S k ((fun xc => c.encNat (x xc)) · |>.val) := by
  change _ → w.NDigits S k fun s => Nat.ofBits _
  rw [Nat.NDigits.ofBits_iff]
  tauto
include h g
theorem _root_.Codec.Easy.order_lt :
    w.Test S ((c.len + 3) * (k + l + 3)) <| fun s => c.order.lt (x s) <| y s :=
  (Codec.easy_encNat_iff h).lt (Codec.easy_encNat_iff g) _
    (fun s => (c.encNat (x s)).isLt.le) (fun s => (c.encNat (y s)).isLt.le)
theorem _root_.Codec.Easy.order_le :
    w.Test S ((c.len + 3) * (k + l + 3) + 1) <| fun s => c.order.le (x s) <| y s :=
  Nat.add_comm k l ▸ g.order_lt h |>.not.congr (by simp)
end
variable (s₁ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)
section
open Classical
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Function.contents [Fintype X₁] (v : X₁ → Option I₂) : Multiset I₂ :=
  ∑ i, (v i).elim 0 ({·})
theorem _root_.Multiset.exists_contents m n :
    m.card ≤ n → ∃ v : n.Fin → Option I₂, v.contents = m := by
  intro h
  induction m using Multiset.induction_on generalizing n
  exact ⟨fun _ => Option.none, by simp [Function.contents]⟩
  rename_i a m ih
  simp_all
  cases n
  omega
  rename_i n
  let ⟨v, hv⟩ := ih n (by omega)
  use Fin.cons a v
  simp_all [Function.contents, Fin.sum_univ_succ]
def _root_.Multiset.encoderOfCardBound n {P : Multiset I₂ → Prop}
    (h : ∀ m, P m → m.card ≤ n) : { m // P m } ↪ n.Fin → Option I₂ := by
  choose v hv using fun m : { m // P m } =>
    by
    apply m.val.exists_contents n
    grind
  exact
    ⟨v, fun a b e => by
      apply Subtype.ext
      grind⟩
def _root_.Nat.finite_of_cardBound [Finite I₂] n {P : Multiset I₂ → Prop}
    (h : ∀ m, P m → m.card ≤ n) :=
  Finite.of_injective.infer1 (Multiset.encoderOfCardBound n h).injective
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup where
  (Row Coord Key : Type)
  [row_fin : Finite Row]
  [coord_fin : Finite Coord]
  [key_fin : Finite Key]
  charge : Row → Coord → ℤ
  extCharge : s₁.pid → Bool → Coord → ℤ
  threshold : Coord → Bool
  (exp weight : FnZ Row)
  weight_bound : ∀ r, |weight r| ≤ 1
  «cap» : ℕ
  key : Row → Key
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.row_fin
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.coord_fin
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.key_fin
variable (S : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s₁)
  (m₁ : Multiset S.Row) (x₁ : s₁.Input) {s₁}
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.charges :=
  m₁.map S.charge |>.sum
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.exponent :=
  m₁.map S.exp |>.sum
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.weights :=
  m₁.map S.weight |>.prod
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Valid
    (m : Multiset S.Row) where
  size : m.card ≤ S.cap
  lo : -s₁.D ≤ S.exponent m
  hi : S.exponent m ≤ 0
  charges : ∀ c, S.charges m c + ∑ p, S.extCharge p (x₁ p) c ≤ (S.threshold c).toNat
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Config :=
  { m // S.Valid x₁ m }
instance : Finite <| S.Config x₁ :=
  S.cap.finite_of_cardBound fun _ h => h.size
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.term :=
  (2 : ℝ) ^ S.exponent m₁ * S.weights m₁
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.val :=
  ∑ᶠ m : S.Config x₁, S.term m.val
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.pinCounts (i : ℕ) :=
  ∑ᶠ m : S.Config x₁, if S.exponent m.val = -i then S.weights m.val else 0
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.group k :=
  m₁.filter (S.key · = k)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.sparsity :=
  ∑ᶠ k,
    ((if S.group m₁ k = 0 then 0 else 1) +
      Nat.card { c // S.charges (S.group m₁ k) c ≠ 0 })
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.SmallA where
  «cap» : S.cap ≤ s₁.N * s₁.B (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak + 10 ^ 20)
  sparse :
    ∀ x m,
        S.Valid x m →
          S.sparsity m ≤
            s₁.N *
              s₁.B
                (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
                  OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap)
  group : ∀ x m, S.Valid x m → ∀ k, (S.group m k).card ≤ s₁.B (10 ^ 950)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.SmallB :=
  S.cap ≤
    s₁.N *
      s₁.B
        (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap / 10)
variable (s₁)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Pin :=
  Fin (s₁.D + 1) × Bool
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Cables :=
  s₁.L.Fin → FnB s₁.n.Fin
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor :
    s₁.pid → s₁.L.Fin → s₁.pid := fun p i j => if j = i then !p j else p j
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor_neighbor p i :
    s₁.neighbor (s₁.neighbor p i) i = p := funext fun _ => by simp_all
        [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor]
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Wiring :=
  { c : s₁.pid → s₁.Cables // ∀ p i j, c p i j = c (s₁.neighbor p i) i j.rev }
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host :=
  s₁.pid → Bool → s₁.Pin → FnZ s₁.Cables
variable (F : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host s₁) (x : s₁.Input) {s₁}
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pinCounts i :=
  ∑ᶠ c : s₁.Wiring, ∏ p, F p (x p) i (c.val p)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.val :=
  ∑ i, (2 : ℝ) ^ (-(i.1.val : ℤ)) * F.pinCounts x i
end
variable {d : Codec I₁}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open Classical
def _root_.Int.postAt : I₂ → ℤ → FnZ I₂ := fun c z x => if x = c then z else 0
variable (a₁ : I₂) {s} (A₁ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s)
theorem _root_.Diagonal.postAt_apply b z : Int.postAt a₁ z b = if b = a₁ then z else 0 :=
  rfl
@[simp]
theorem _root_.Diagonal.postAt_zero : Int.postAt a₁ 0 = 0 := funext fun _ => by simp [Int.postAt]
def _root_.Function.diagonalLoad (q : FnZ I₂) :=
  Nat.card { a // q a ≠ 0 }
structure _root_.Codec.Emissions (c : Codec D₁) w S k (charge : β → FnZ D₁) (I : Type)
    [Fintype I] where
  dst : I → β → D₁
  amount : I → β → ℤ
  dst_easy : ∀ i, c.Easy w S k <| dst i
  amount_easy : ∀ i, S.Digits w k (amount i)
  small : ∀ i x, (amount i x).natAbs ≤ 2 ^ k
  spec : ∀ x, charge x = ∑ i, Int.postAt (dst i x) (amount i x)
def _root_.Codec.Emits (c : Codec D₁) w (S : Signals β) k charge :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ k ∧ Nonempty (c.Emissions w S k charge I)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.inputCodec :
    Codec <| s₁.pid × Bool :=
  Codec.word.infer1 |>.prod Codec.bool
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.FastData
    (A : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s) w k where
  row : Codec A.Row
  key : Codec A.Key
  coord : Codec A.Coord
  row_fast : row.Fast w k
  key_fast : key.Fast w k
  coord_fast : coord.Fast w k
  key_easy : key.Easy w row.src k A.key
  threshold_easy : w.Bit coord.src k A.threshold
  weight_easy : row.src.Digits w k A.weight
  exp_small : ∀ r, (A.exp r).natAbs ≤ 2 ^ k
  exp_easy : row.src.Digits w k A.exp
  charge_emits : coord.Emits w row.src k A.charge
  ext_emits : coord.Emits w s.inputCodec.src k fun p => A.extCharge p.1 p.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Fast w k :=
  Nonempty <| A₁.FastData w k
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.FastA :=
  A₁.Fast (s.B 1000) (s.B (10 ^ 200))
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.FastB :=
  A₁.Fast (s.B 30000) (s.B (10 ^ 600))
def _root_.PhaseB :=
  ∃ T,
    ∀ s,
      T ≤ s.T →
        ∀ A : s.Soup,
          A.SmallA →
            A.FastA →
              ∃ B : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s,
                B.SmallB ∧ B.FastB ∧ ∀ x, Real.Near (1 / 4) (A.val x) <| B.val x
variable {S : Signals D₁}
section
variable {c : Codec β} {w k q}
theorem _root_.Codec.Emissions.emits :
    c.Emissions w S k q Y → Fintype.card Y ≤ k → c.Emits w S k q := fun r h =>
  ⟨Y, _, by solve_by_elim⟩
variable (r : c.Emissions w S k q Y)
theorem _root_.Codec.Emissions.apply x b :
    q x b = ∑ i, if b = r.dst i x then r.amount i x else 0 := by
  simp [r.spec]
  rfl
theorem _root_.Codec.Emissions.hit {x a} : q x a ≠ 0 → ∃ i, a = r.dst i x := by
  contrapose!
  simp_all [r.apply]
def _root_.Codec.Emissions.mono {k'} : k ≤ k' → c.Emissions w S k' q Y := fun h =>
  .mk r.dst r.amount (fun i => r.dst_easy i |>.mono h) (fun i => r.amount_easy i |>.mono h)
    (fun i x => Trans.trans (r.small ..) (h.pow_le_pow_right zero_lt_two)) r.spec
def _root_.Codec.Emissions.add {J} [Fintype J] {q'} (r' : c.Emissions w S k q' J) :
    c.Emissions w S k (fun x => q x + q' x) <| Y ⊕ J := by
  use Sum.elim r.dst r'.dst, Sum.elim r.amount r'.amount, Sum.rec r.dst_easy r'.dst_easy,
    Sum.rec r.amount_easy r'.amount_easy, Sum.rec r.small r'.small
  simp [r.spec, r'.spec]
variable (h : c.Emits w S k q)
section
include h
theorem _root_.Codec.Emits.congr {q'} (he : ∀ x b, q x b = q' x b) :
    c.Emits w S k q' :=
  (funext fun xc => funext (he xc)) ▸ h
theorem _root_.Codec.Emits.mono {k'} (hk : k ≤ k') : c.Emits w S k' q := by
  exact h.elim fun I ⟨_, hI, ⟨r⟩⟩ =>
    (r.mono hk).emits (by omega)
end
section
variable [Nonempty β]
include h
theorem _root_.Codec.Emits.padLE {n} (hn : k ≤ n) :
    Nonempty <| c.Emissions w S k q n.Fin := by
  let ⟨I, ⟨_, hI, ⟨r⟩⟩⟩ := h
  let := Fin <| n - Fintype.card I
  let e : n.Fin ≃ I ⊕ this
  apply Fintype.equivOfCardEq
  simp [this, hI.trans hn]
  let :=
    r.add
      (⟨fun _ _ => Classical.ofNonempty, 0, fun _ => Codec.idx.const.infer1, fun _ =>
          Int.digitsConst.infer1, fun _ _ => Nat.zero_le _, by simp_all⟩ :
        c.Emissions w S k 0 this)
  refine
    ⟨this.dst ∘ e, this.amount ∘ e, fun _ => this.dst_easy.infer1, fun _ => this.amount_easy.infer1,
      fun _ => this.small.infer1, fun x => ?_⟩
  exact (add_zero.infer1).symm.trans (Trans.trans (this.spec x) e.sum_comp.infer1.symm)
def _root_.Codec.Emits.pad :=
  h.padLE le_rfl
end
theorem _root_.Codec.Emits.zero : c.Emits w S k fun _ => 0 :=
  ⟨Empty, _, by simp, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
    by simp⟩
theorem _root_.Codec.Emits.add (h : c.Emits w S k q) {q' k'} :
    c.Emits w S k' q' → c.Emits w S (k + k') fun x => q x + q' x := by
  intro ⟨J, ⟨_, hJ, r'⟩⟩
  let ⟨I, ⟨_, hI, r⟩⟩ := h
  exact ((r.some.mono Nat.le_add_right.infer2).add (r'.some.mono Nat.le_add_left.infer2)).emits
      <| by simp_all [Nat.add_le_add]
theorem _root_.Codec.Easy.single {d z} :
    c.Easy w S k d →
      S.Digits w k z →
        (∀ x, (z x).natAbs ≤ 2 ^ k) →
          1 ≤ k → c.Emits w S k fun x => Int.postAt (d x) <| z x :=
  fun hd hz hm hk => ⟨Unit, _, hk, d, z, hd, hz, hm, by simp⟩
theorem _root_.Codec.Emits.sum [Fintype I₂] {f : I₂ → _} (h : ∀ i, c.Emits w S k <| f i) :
    c.Emits w S (Fintype.card I₂ * k) fun ξ₁ => ∑ i, f i ξ₁ := by
  have aux s : c.Emits w S (s.card * k) fun ξ₁ => ∑ i ∈ s, f i ξ₁
  induction s using Finset.induction_on
  exact Codec.Emits.zero
  rename_i i s ha ih
  simpa [ha.sum_insert, ha.card_insert_of_notMem, Nat.succ_mul, add_comm] using h.infer1.add ih
  tauto
theorem _root_.Codec.Emits.dense [Fintype β] : (∀ b, S.Digits w k fun xc => q xc b) → (∀ x b,
    (q x b).natAbs ≤ 2 ^ k) → Fintype.card β ≤ k → c.Emits w S k q :=
  fun hq hm hs =>
  ⟨β, _, hs, _, _, Codec.idx.const, hq, by solve_by_elim, fun _ =>
    funext fun _ => by simp [Diagonal.postAt_apply]⟩
def _root_.Codec.Emits.embed send (h_inj : Function.Injective.Each send)
    (h_easy : ∀ f, c.Easy w S k f → d.Easy w S k fun x => send x <| f x) q'
    (h_send : ∀ x a, q' x (send x a) = q x a)
    (h_zero : ∀ x b, b ∉ Set.range (send x) → q' x b = 0) : d.Emits w S k q' := by
  let ⟨I, ⟨_, hI, ⟨r⟩⟩⟩ := h
  refine
    ⟨I, _, hI, _, r.amount, (h_easy.infer1 <| r.dst_easy ·), r.amount_easy, r.small, fun x => ?_⟩
  ext b
  simp [Diagonal.postAt_apply]
  by_cases hb : b ∈ Set.range (send x)
  obtain ⟨a, rfl⟩ := hb
  simpa [h_inj x |>.eq_iff, h_send] using r.apply.infer2
  grind [Finset.sum_eq_zero]
def _root_.Codec.Emits.inl (d : Codec I₁) :
    c.sum d |>.Emits w S k fun x => Sum.elim (q x) 0 := by
  apply h.embed.infer1 fun _ => Sum.inl_injective
  exact fun _ hf => hf.inl
  tauto
  simp
theorem _root_.Codec.Emits.sumElim {q' k'} (h : c.Emits w S k q) (h' : d.Emits w S k' q') :
    (c.sum d).Emits w S (k + k') fun x => Sum.elim (q x) <| q' x := by
  apply
    (h.inl.infer1.add
        (by
          apply h'.embed.infer1 fun _ => Sum.inr_injective
          exact fun _ hf => hf.inr
          tauto
          simp : c.sum.infer1.Emits w S k' (Sum.elim 0 <| q' ·))).congr
  simp
def _root_.Codec.Emits.bound x a : (q x a).natAbs ≤ k * 2 ^ k := by
  let ⟨I, ⟨_, hI, ⟨r⟩⟩⟩ := h
  conv_lhs => rw [r.apply]
  exact
    Trans.trans Int.natAbs_sum_le.infer2
      ((Finset.sum_le_sum (g := 2 ^ k) <| fun _ => by split <;> simp [r.small]).trans <|
        by simpa)
end
theorem _root_.Diagonal.load_eq_sum [Fintype X₁] (q : FnZ X₁) :
    q.diagonalLoad = ∑ a, if q a ≠ 0 then 1 else 0 := by
  rw [Finset.sum_filter.infer3.symm]
  simp [Function.diagonalLoad, Fintype.card_subtype]
variable [Finite X₁] (q₁ : FnZ X₁) {w k l m}
theorem _root_.Diagonal.load_zero : Function.diagonalLoad (0 : FnZ X₁) = 0 := by
  let := Fintype.ofFinite X₁
  simp [Diagonal.load_eq_sum]
theorem _root_.load_add_le q' :
    Function.diagonalLoad (q₁ + q') ≤ q₁.diagonalLoad + q'.diagonalLoad := by
  let := Fintype.ofFinite X₁
  simpa [Diagonal.load_eq_sum, Finset.sum_add_distrib.symm] using Finset.sum_le_sum <| by grind
theorem _root_.load_postAt_le (a : X₁) z : Function.diagonalLoad (Int.postAt a z) ≤ 1 := by
  let := Fintype.ofFinite
  rw [Diagonal.load_eq_sum, Finset.sum_eq_single_of_mem a]
  all_goals grind [Int.postAt]
theorem _root_.Diagonal.load_sum_elim [Finite I₂] (q : FnZ X₁) (q' : FnZ I₂) :
    Function.diagonalLoad (Sum.elim q q') = q.diagonalLoad + q'.diagonalLoad := by
  let := Fintype.ofFinite X₁
  let := Fintype.ofFinite I₂
  simp [Diagonal.load_eq_sum]
  rfl
variable {c : Codec I₁} {q} (h : c.Emits w S k q)
theorem _root_.Codec.Emits.comp {d : Codec β} {f} :
    c.Emits w d.src k m →
      d.Easy w S l f → c.Emits w S (d.len * l + k) fun xc => m (f xc) := by
  rintro ⟨I, _, hI, ⟨r⟩⟩ hf
  exact
    ⟨I, _, by omega, _, _, fun i => r.dst_easy.infer1.comp hf, fun i =>
      r.amount_easy.infer1.comp hf, fun _ _ => r.mono k.le_add_left.infer1 |>.small .., fun _ =>
      r.spec.infer1⟩
theorem _root_.Nat.Test.emitsBy_cases {P} :
    w.Test S k P →
      (c.Emits w (S.pull Subtype.val) l fun s : { s // P s } => q s.val) →
        (c.Emits w (S.pull Subtype.val) m fun s : { s // ¬P s } => q s.val) →
          c.Emits w S (k + l + m + 1) q := fun h yes no => by
            cases isEmpty_or_nonempty I₁
            exact Codec.Emits.zero.congr (by simp)
            refine
              let y := Classical.choice <| yes.padLE (by omega)
              let n := Classical.choice <| no.padLE (n := l + m) (by omega)
              ⟨_, _, by simp +arith,
                ⟨fun i s => if a : _ then y.dst i ⟨s, a⟩ else n.dst i <| .mk s a, fun i s =>
                  if a : _ then y.amount i ⟨s, a⟩ else n.amount i <| .mk s a, fun i t =>
                  h.bitBy_cases ((y.dst_easy i t).congr (by simp_all)) <|
                    (n.dst_easy i t).congr (by simp_all),
                  fun i t =>
                  h.bitBy_cases ((y.amount_easy i t).congr (by simp_all)) <|
                    (n.amount_easy i t).congr (by grind),
                  ?_, ?_⟩⟩
            intros
            split
            exact Trans.trans y.small.infer2 (zero_lt_two.pow_le_pow_right (by omega))
            exact Trans.trans n.small.infer2 (zero_lt_two.pow_le_pow_right (by omega))
            intros
            split_ifs <;> simp [← y.spec, ← n.spec]
theorem _root_.Codec.Emits.ite {P} [DecidablePred P] (h : w.Test S k P) {q'} :
    c.Emits w S l q →
      c.Emits w S m q' →
        c.Emits w S (k + l + m + 1) fun s => if P s then q s else q' s := fun g i => by
          apply h.emitsBy_cases
          clear i
          all_goals
            first
            | let ⟨I, ⟨_, hI, ⟨r⟩⟩⟩ := i
            | let ⟨I, ⟨_, hI, ⟨r⟩⟩⟩ := g
            refine
              ⟨I, _, hI, _, _, fun i => Codec.Easy.pull (r.dst_easy i) Subtype.val, fun i j =>
                Nat.Bit.pull (r.amount_easy i j) Subtype.val, fun _ _ => r.small.infer2, ?_⟩
            grind [r.spec]
def _root_.Codec.Emits.bound_two s a : (q s a).natAbs ≤ 2 ^ (k + k) := by
  simpa [pow_add] using Trans.trans h.bound.infer2 Nat.lt_two_pow_self.le.mul_le_mul_right.infer1
def _root_.Nat.evalCost n k l :=
  k * ((k + k + 2) * (n * (l + k + 2) + k + 3))
instance (n k l : ℕ) : BoundCore.Unfold (Nat.evalCost n k l)
    (k * ((k+k+2)*(n*(l+k+2)+k+3))) := ⟨rfl⟩
def _root_.Codec.Emits.eval {d} (hd : c.Easy w S l d) : S.Digits w
    (c.len.evalCost k l) fun s => q s <| d s := h.elim fun I ⟨_, hI, ⟨r⟩⟩ => by
  simp_rw [r.apply]
  refine Signals.Digits.of_low ?_ fun s => r.apply.infer2 ▸ h.bound_two.infer2
  have hh i :=
    (Nat.Test.digitsIte (hd.eq (r.dst_easy i)) (r.amount_easy i)
          (Int.digitsConst (k := 0) 0)).low
      (k + k + 2)
  apply Nat.Low.mono.infer1 hI.mul_le_mul_right.infer1
  change Nat.Low _ _ (Finset.univ.card * _) _ _
  induction (Finset.univ : Finset I) using Finset.induction_on
  exact Nat.Low.const 0
  rename_i i t hi ih
  simpa [hi.sum_insert, hi.card_insert_of_notMem] using ((hh i).add ih).mono <| by nlinarith
def _root_.Nat.zeroCost n k :=
  k * ((k + k + 2) * (Nat.evalCost n k k + 2) + 1)
instance (n k : ℕ) : BoundCore.Unfold (Nat.zeroCost n k)
    (k * ((k+k+2)*(Nat.evalCost n k k+2)+1)) := ⟨rfl⟩
theorem _root_.Codec.Emits.test_zero :
    c.Emits w S k q → w.Test S (c.len.zeroCost k) fun ξ₁ => q ξ₁ = 0 := by
  intro ⟨I, ⟨_, hI, ⟨r⟩⟩⟩
  have := r.emits hI
  apply
    ((Nat.Test.all fun i =>
            ((this.eval (r.dst_easy i)).eq (Int.digitsConst (k := 0) 0) _ fun _ =>
                this.bound_two.infer2) <|
              by simp).mono
        (Nat.mul_le_mul_right.infer1 (by simpa))).congr
  simp [funext_iff]
  grind [r.hit]
variable {a : Codec D₁} {b : Codec β} {f}
theorem _root_.Diagonal.get_present :
    a.Easy w (a.option.src.pull Subtype.val) 0 fun s : { x // x.isSome } =>
      s.val.get s.property :=
  Codec.Easy.of_some <| (Codec.easyId.infer1.pull Subtype.val).congr (by simp_all)
theorem _root_.Nat.Bit.sumElim (h : w.Bit a.src k f) (i : w.Bit b.src l m) : Nat.Bit w
    (a.sum b).src (k + l + 1) (Sum.elim f m) := by
  have := @Codec.easyId _ w 0 (a.sum b)
  apply this.isLeft.test.bitBy_cases (l := k) (m := l) .. |>.mono
  simp
  apply
    ((h.comp
            (Codec.Easy.of_some (x := fun s => s.val.getLeft s.property) <|
              (this.pull Subtype.val).getLeft?.congr (by simp_all))).mono
        (by simp)).congr
  grind
  apply
    ((i.comp <|
            Codec.Easy.of_some (x := fun s => s.val.getRight (by grind))
              ((this.pull Subtype.val).snd.congr ?_)).mono
        (by simp)).congr
  grind
  grind
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header :=
  s₁.pid × Bool × s₁.Pin
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Invoc :=
  s₁.Header × s₁.Cables
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pidCodec : Codec s₁.pid :=
  Codec.word.infer1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pinCodec : Codec s₁.Pin :=
  Nat.codecFin.infer1 |>.prod Codec.bool
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.headerCodec :
    Codec s₁.Header :=
  s₁.pidCodec.prod <| Codec.bool.prod s₁.pinCodec
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cablesCodec :
    Codec s₁.Cables :=
  Function.Each.codecPi fun _ => Codec.word _
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.invocCodec : Codec s₁.Invoc :=
  s₁.headerCodec.prod s₁.cablesCodec
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid_len :
    s₁.pidCodec.len = s₁.L :=
  by simp
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pin_len :
    s₁.pinCodec.len ≤ 2 * s₁.L + 2 := by
  rw [Codec.len_prod, Codec.len_bool, Codec.len_fin, Nat.succ_le_succ_iff,
    Nat.clog_le_iff_le_pow <| by linarith,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N, pow_mul.infer3.symm]
  grind
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.header_len :
    s₁.headerCodec.len ≤ 3 * s₁.L + 3 := by
  grind [Codec.len_prod, Codec.len_bool, s₁.pid_len, s₁.pin_len]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cables_len :
    s₁.cablesCodec.len = s₁.L * s₁.n :=
  by simp_all
variable {w}
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_headerCodec :
    s₁.headerCodec.Fast w (s₁.B (10 ^ 9)) := by
  apply ((Codec.fast_word.infer1.mono <| by simp : s₁.pidCodec.Fast w s₁.L).prod
        (Codec.fast_bool.prod
          (Codec.fast_fin.infer1.prod Codec.fast_bool |>.mono <|
            (by simpa using s₁.pin_len : _ ≤ _).diag s₁ <| diag_bound s₁ rfl :
            s₁.pinCodec.Fast w (s₁.B (10 ^ 8))))).mono
  exact diag_bound s₁ rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_invocCodec :
    s₁.invocCodec.Fast w
      (s₁.B (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak + 10 ^ 9)) := by
  apply s₁.fast_headerCodec.prod (Codec.Fast.pi fun _ => Codec.fast_word.infer1) |>.mono
  simpa using!
    diag_bound s₁ rfl
variable {s₁}
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.run
    (F : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host s₁) : FnZ s₁.Invoc
  | ((p, (b, i)), c) => F p b i c
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Fast
    (F : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host s₁) where
  bound p b i c : |F p b i c| ≤ 1
  digits : s₁.invocCodec.src.Digits (s₁.B 50) (s₁.B (10 ^ 1200)) F.run
def _root_.Diagonal.HostDiagonal :=
  ∀ s,
    ∃ F : s.Host,
      F.Fast ∧
        ∀ S : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s,
          S.SmallB → S.FastB → ∃ x, F.val x = 1 + S.val x
end
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.PhaseA :=
  ∃ T,
    ∀ s,
      T ≤ s.T →
        ∀ F : s.Host,
          F.Fast →
            ∃ A : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s,
              A.SmallA ∧ A.FastA ∧ ∀ x, Real.Near (1 / 4) (F.val x) <| A.val x
      -- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.Diagonal.Graded.Source σ where
  scale : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
  inputs : Signals σ
abbrev _root_.Diagonal.Graded.Source.gradedQuery (S : Diagonal.Graded.Source D₁) :=
  S.scale.mesoWidth.Test S.inputs
structure _root_.Diagonal.Graded.Source.Access (S : Diagonal.Graded.Source D₁) n (c : Codec β)
    x where
  len : c.len ≤ n
  easy : c.Easy S.scale.mesoWidth S.inputs n x
structure _root_.Diagonal.Graded.Source.Amount (S : Diagonal.Graded.Source D₁) n
    (x : FnN D₁) where
  bound : ∀ s, x s ≤ 2 ^ n
  digits : S.scale.mesoWidth.NDigits S.inputs n x
variable {S : Diagonal.Graded.Source D₁} {Q t : ℕ} {c₁ : Codec β}
section
variable {x y}
theorem _root_.Diagonal.Graded.Source.Access.mono :
    S.Access Q c₁ x → Q ≤ t → S.Access t c₁ x := fun h le =>
  ⟨h.len.trans le, h.easy.mono le⟩
theorem _root_.Diagonal.Graded.Source.Access.prod (h : S.Access Q c₁ x) (g : S.Access t d y) :
    S.Access (Q + t) (c₁.prod d) fun s => (x s, y s) := by
  constructor
  simpa using h.len.add_le_add g.len
  exact (h.easy.mono (by omega)).prod (g.easy.mono (by grind))
section
variable {z} (h : S.Access Q (c₁.prod d) z)
include h
theorem _root_.Diagonal.Graded.Source.Access.fst : S.Access Q c₁ <| (z · |>.1) :=
  ⟨Nat.le_add_right.infer2.trans (Codec.len_prod.ge.trans h.len), h.easy.fst⟩
theorem _root_.Diagonal.Graded.Source.Access.snd : S.Access Q d (z · |>.2) :=
  ⟨Nat.le_add_left.infer2.trans (Codec.len_prod.ge.trans h.len), h.easy.snd⟩
end
theorem _root_.Diagonal.Graded.Source.Access.get [Finite I₁]
    (h : S.Access Q (Function.Each.codecPi c₁) x) (i : I₁) :
    S.Access Q c₁ <| fun xc => x xc i := by
  use le_trans ?_ h.len, h.easy.apply i
  exact Nat.card_le_card_of_injective (.mk i ·) fun _ _ he => congrArg (·.2) he
def _root_.Diagonal.Graded.Source.Access.eq (h : S.Access Q c₁ <| x)
    (g : S.Access t c₁ y) :=
  (h.easy.eq g.easy).mono h.len.mul_le_mul_right.infer1
theorem _root_.Diagonal.Graded.Source.Access.val {k x} :
    S.Access Q (Nat.codecFin k) x → S.Amount Q (x · |>.val) := fun h => by
      have := h.len
      simp [Nat.clog_le_iff_le_pow] at this
      use by omega, Codec.easy_fin_iff.mp h.easy
variable (h : S.Amount Q x) (g : S.Amount t y)
theorem _root_.Diagonal.Graded.Source.Amount.mono : S.Amount Q x → Q ≤ t → S.Amount t x :=
  fun h le =>
  ⟨fun s => Trans.trans (h.bound s) (le.pow_le_pow_right Nat.zero_lt_two), h.digits.cast.mono le⟩
theorem _root_.Diagonal.Graded.Source.Amount.scale (h : S.Amount Q x) {k} (hk : k ≤ 2 ^ t) :
    S.Amount ((t + Q + 2) * (0 + Q + 3 * (t + Q + 2))) (k * x ·) := by
  have bd s : _ ≤ 2 ^ (t + Q)
  simpa [pow_add] using Nat.mul_le_mul hk <| h.bound s
  use fun s => (bd s).trans (Nat.pow_le_pow_right Nat.zero_lt_two (by grind))
  exact (Int.digitsConst <| k).mul h.digits.cast _ (by grind)
include h g
theorem _root_.Diagonal.Graded.Source.Amount.add :
    S.Amount ((Q + t + 1 + 2) * (Q + t + 2)) fun s => x s + y s := by
  have bd s : (_ + y s ≤ 2 ^ _)
  rw [pow_succ, mul_two]
  exact
    Nat.add_le_add ((h.mono (Nat.le_add_right ..)).bound s)
      ((g.mono (Nat.le_add_left ..)).bound s)
  use fun s => (bd s).trans (Nat.pow_le_pow_right Nat.zero_lt_two (by grind))
  simpa [Nat.NDigits] using h.digits.cast.add g.digits.cast _ <| by grind
def _root_.Diagonal.Graded.Source.Amount.lt :=
  h.digits.lt g.digits (Q + t) (h.mono (Nat.le_add_right ..)).bound
    (g.mono (Nat.le_add_left ..)).bound
theorem _root_.Diagonal.Graded.Source.Amount.le :
    S.gradedQuery ((Q + t + 3) * (Q + t + 3) + 1) fun s => x s ≤ y s :=
  Nat.add_comm Q t ▸ g.lt h |>.not.congr (by simp)
theorem _root_.Diagonal.Graded.Source.Amount.eq :
    S.gradedQuery ((Q + t + 2) * (Q + t + 2)) fun s => x s = y s := by
  simpa using h.digits.cast.eq g.digits.cast _ (h.mono (Nat.le_add_right ..)).bound
    (g.mono (Nat.le_add_left ..)).bound
end
variable (M)
abbrev _root_.Separator.Fast.port :=
  Nat.codecFin 4
structure _root_.Diagonal.Graded.Source.Info S n {α} c (e : D₁ → Env α) where
  self : Diagonal.Graded.Source.Access S n c (e · |>.self)
  nbr i : S.Access n c fun s => e s |>.nbr i |>.1
  side i : S.Access n Separator.Fast.port fun s => e s |>.nbr i |>.2
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost :=
  s₁.B <| 10 ^ (24 + M)
abbrev _root_.Nat.fastLabel :=
  Nat.codecFin M |>.prod Separator.Fast.port
abbrev _root_.Nat.sumRow : Codec (Nat.roundSums M).alphabet :=
  let := Nat.codecFin.infer1
  M.fastLabel.prod (this.prod this)
abbrev _root_.Nat.fastHeader : Codec <| Nat.roundHeader M :=
  M.codecFin.prod
    ((Nat.codecFin _).prod ((Nat.codecFin _).prod (Function.Each.codecPi M.codecFin)))
abbrev _root_.Nat.fastRound : Codec <| Nat.roundLabel M :=
  M.fastHeader.prod (Function.Each.codecPi M.sumRow)
abbrev _root_.Nat.roundInput :=
  (Nat.codecFin M).prod (M.codecFin.prod M.fastRound)
abbrev _root_.Nat.fastAlphabet t : Codec <| Nat.separatorLabel M t :=
  (Function.Each.codecPi M.codecFin).prod (Function.Each.codecPi M.fastRound)
abbrev _root_.Nat.fastInput t :=
  (Nat.codecFin M).prod (M.fastAlphabet t)
abbrev _root_.Separator.Fast.addPair :=
  (M + M + 1 + 2) * (M + M + 2)
theorem _root_.Port.port_const (i : Port) : S.Access 2 Separator.Fast.port i :=
  .mk Codec.len_port.le Codec.idx.const.infer1
variable {M} (sock : β → Port → Socket D₁)
theorem _root_.Separator.Fast.test {e} :
    S.Info (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale 9)
        (Nat.fastInput M t) e →
      1024 * Q ≤
          2 ^ OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale 0 →
        t ≤ OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale 0 →
          S.gradedQuery
            (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale 34)
            fun u => Separator.Test Q <| e u := by
  intro h room time
  have zero : S.Amount 1 fun _ => 0 := ⟨by solve_by_elim, Int.digitsConst.infer1⟩
  have one : S.Amount 1 fun _ => 1 := ⟨by solve_by_elim, Int.digitsConst.infer1⟩
  have pick {n m x P} [DecidablePred P] :
    S.gradedQuery n P →
      S.Amount m x → S.Amount (n + m + 1 + 1) fun s => if P s then x s else 0
  intro h g
  constructor
  intro s
  split
  exact (g.mono (by omega)).bound s
  simp
  apply (h.digitsIte g.digits.cast zero.digits.cast).congr
  simp
  have ad {n} {x : Port → FnN D₁} (h : ∀ i, S.Amount n <| x i) :
    S.Amount (Separator.Fast.addPair (Separator.Fast.addPair n)) fun ξ₁ => ∑ i, x i ξ₁
  simpa [Fin.sum_univ_four, add_assoc (_ + _)] using ((h 0).add (h 1)).add ((h 2).add (h 3))
  have aux {e} (h : S.Info (S.scale.fastCost 14) M.sumRow e) {r : FnB D₁}
    (hr : S.gradedQuery (S.scale.fastCost 14) (r · = Bool.true)) {w} :
    S.Amount (S.scale.fastCost 24) w →
      S.gradedQuery (S.scale.fastCost 28) fun s => M.roundSums.test (e s) (r s) (w s)
  have : S.gradedQuery (S.scale.fastCost 23) _
  have up i := h.nbr i |>.fst.fst.val.add one
  have :=
    Nat.Test.all fun i =>
      ((h.self.fst.snd.easy.eq_const i).mono (h.self.fst.snd.len.mul_le_mul_right _)).imp
        (h.self.fst.fst.val.eq (up i))
  have chosen' :
    S.gradedQuery (S.scale.fastCost 18) fun s =>
      (e s).self.1.1.val = ((e s).nbr (e s).self.1.2).1.1.1.val + 1 := by
    apply
      this.mono
          (by
            simpa using diag_bound S.scale rfl) |>.congr
    grind
  have :=
    Nat.Test.all fun i =>
      (h.self.fst.fst.val.eq (up i)).imp (h.self.fst.snd.val.le i.port_const.val)
  have side := this.mono (k' := S.scale.fastCost 19) (by simpa using diag_bound S.scale rfl)
  exact
    ((Nat.Test.all fun i => h.self.fst.fst.val.le (up i)).and
          ((hr.imp
                ((h.self.fst.fst.val.eq zero).and
                  ((h.self.fst.snd.easy.eq_const 0).mono
                    (h.self.fst.snd.len.mul_le_mul_right _)))).and
            ((hr.not.congr (by simp) : S.gradedQuery _ (r · = Bool.false)).imp
              (chosen'.and side)))).mono <|
      by
      simpa using diag_bound S.scale rfl
  intro hw
  have read i : S.Amount (S.scale.fastCost 18) ..
  have := h.nbr i |>.fst
  apply
    pick ((this.fst.val.eq zero).not.and ((h.side i).eq this.snd)) (h.nbr i).snd.fst.val |>.mono
  exact diag_bound S.scale rfl
  have pair := (ad read).mono (t := S.scale.fastCost 21) (by exact diag_bound S.scale rfl)
  apply
    ((this.and (h.self.snd.fst.val.eq (hw.add pair))).and
        ((hr.imp (h.self.snd.snd.val.eq h.self.snd.fst.val)).and
          (Nat.Test.all fun i => h.self.snd.snd.eq (h.nbr i).snd.snd))).mono
  simpa using diag_bound S.scale rfl
  have load {a} (h : S.Access (S.scale.fastCost 12) M.fastHeader a) :
    S.Amount (S.scale.fastCost 14) ..
  apply
    ((h.snd.snd.fst.val.scale
            ((by linarith) :
              Q ≤
                2 ^
                  (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale)
                    0)).add
        h.snd.fst.val).mono
  exact diag_bound S.scale rfl
  have this {e} (h : S.Info (S.scale.fastCost 11) M.roundInput e) :
    S.gradedQuery (S.scale.fastCost 31) fun u => Separator.Round.Test Q <| _
  let := fun u => (e u).map fun r => (r.2.1, r.2.2.1)
  have info : S.Info (S.scale.fastCost 12) _ this :=
    .mk (h.self.snd.fst.prod h.self.snd.snd.fst |>.mono <| by exact diag_bound S.scale rfl)
        (fun t =>
      (h.nbr t |>.snd.fst.prod (h.nbr t).snd.snd.fst |>.mono) <| diag_bound S.scale rfl) fun t =>
          (h.side t |>.mono) <| diag_bound S.scale rfl
  have weight s :
    S.Amount (S.scale.fastCost 24) fun u =>
      Separator.Round.Stat.roundWeight Q (this u) s
  have h := info
  cases s
  exact one.mono <| diag_bound S.scale rfl
  rename_i s
  have j t := h.nbr t |>.fst
  have chosen t :=
    h.self.fst.eq (j t) |>.not.and
      (by
        rcases s with _ | k | (k | k)
        exact Nat.Test.const True
        exact j t |>.val.lt (h.self.snd.snd.snd.snd.get k).val |>.mono <| diag_bound S.scale rfl
        exact ((j t).eq (h.self.snd.snd.snd.snd.get k)).mono <| diag_bound S.scale rfl
        have la := load h.self.snd
        have := load (h.nbr t).snd
        apply
          (((j t).eq (h.self.snd.snd.snd.snd.get k)).and
              (((la.lt this).or ((this.eq la).and (j t |>.val.lt h.self.fst.val))).and
                (h.nbr t |>.snd.fst.eq (j t)))).mono
        exact diag_bound S.scale rfl :
        S.gradedQuery (S.scale.fastCost 19) fun u =>
          Fin.counts Q (this u).self.1 (this u).self.2 ((this u).nbr t).1.1
            ((this u).nbr t).1.2 s)
  have count t := (pick (chosen t) one).mono (t := S.scale.fastCost 20)
    (by exact diag_bound S.scale rfl)
  exact (ad count).mono <| diag_bound S.scale rfl
  have rows s : S.Info _ _ fun u => (e u).map fun r => (r.2.1, r.2.2.2 s) :=
    .mk ((h.self.snd.fst.prod (h.self.snd.snd.snd.get s)).mono <| by exact diag_bound S.scale rfl)
      (fun t =>
      ((h.nbr t).snd.fst.prod ((h.nbr t).snd.snd.snd.get s)).mono
          <| diag_bound S.scale rfl) info.side
  have : S.gradedQuery (S.scale.fastCost 24) _
  have hz s := rows s |>.self.snd.snd.snd.val
  have ok k :=
    ((load info.self.snd).lt ((hz (Option.some (Separator.Round.eligible k))).scale room)
      ).mono (k' := S.scale.fastCost 17) (diag_bound S.scale rfl)
  apply
    ((info.self.snd.snd.fst.val.eq (hz Option.none)).and
        ((info.self.snd.snd.snd.fst.val.eq (hz (Option.some Option.none))).and
          ((Nat.Test.all
                (fun (k : Separator.Trial) =>
                  (by
                    have room :
                      (1024 ≤
                        2 ^
                          (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost
                              S.scale)
                            0)
                    exact diag_bound S.scale rfl
                    have idx := (info.self.snd.snd.snd.fst.val.scale (k.isLt.le.trans room)).mono
                      (t := S.scale.fastCost 14) (by exact diag_bound S.scale rfl)
                    have hi := (((hz (Option.some k.less)).add
                      (hz (Option.some k.roundMass))).scale room).mono (t := S.scale.fastCost 15)
                        (by exact diag_bound S.scale rfl)
                    have := info.self.snd.snd.snd.fst.val.eq zero
                    apply
                      ((this.imp ((info.self.snd.snd.snd.snd.get k).eq info.self.fst)).and
                          (this.not.imp
                            ((((hz (Option.some k.less)).scale room).le idx).and
                              (idx.lt hi)))).mono
                    exact diag_bound S.scale rfl : S.gradedQuery (S.scale.fastCost 18) _))).and
            (((Nat.Test.all (ok · |>.not)).and (info.self.snd.fst.eq info.self.fst)).or
              (Nat.Test.ex fun k =>
                (ok k).and
                  ((info.self.snd.fst.eq (info.self.snd.snd.snd.snd.get k)).and
                    (Nat.Test.all fun l =>
                      (ok l).imp <| Nat.Test.const (k := 0) <| k ≤ l))))))).mono
  simpa using diag_bound S.scale rfl
  apply
    ((Nat.Test.all fun t =>
            info.nbr t |>.fst.eq info.self.fst |>.imp <| info.self.snd.eq (info.nbr t).snd).and
        ((Nat.Test.all fun s =>
              aux
                (by
                  let := rows s
                  have next i : S.Access (S.scale.fastCost 14) .. :=
                    let g := this.nbr i |>.snd.prod (this.side i)
                    let d := this.nbr i |>.fst.eq info.self.fst
                    ⟨g.len.trans <| diag_bound S.scale rfl,
                      (g.easy.ite d (this.self.snd.prod i.port_const).easy).mono
                          <| diag_bound S.scale rfl⟩
                  use this.self.snd.mono <| diag_bound S.scale rfl, fun i => (next i).fst,
                    fun i => (next i).snd)
                (((h.self.fst.eq h.self.snd.fst).mono <| diag_bound S.scale rfl).congr <|
                    (by simp) :
                  S.gradedQuery _ fun u =>
                    Decidable.decide (_ = (e u).self.2.1) = Bool.true)
                (weight s)).and
          this)).mono
  simpa using diag_bound S.scale rfl
  have rd i :
    S.Info (S.scale.fastCost 11) _ fun u =>
      (e u).map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i) :=
    .mk ((h.self.fst.prod ((h.self.snd.fst.get i.castSucc).prod (h.self.snd.snd.get i))).mono <| by
        exact diag_bound S.scale rfl)
      (fun j =>
      by
      apply
        h.nbr j |>.fst.prod
            (((h.nbr j).snd.fst.get i.castSucc).prod ((h.nbr j).snd.snd.get i)) |>.mono
      exact diag_bound S.scale rfl) fun j => (h.side j).mono <| diag_bound S.scale rfl
  apply
    (((h.self.snd.fst.get 0).eq h.self.fst).and <|
        Nat.Test.all fun i =>
          (this (rd i)).and <| (h.self.snd.fst.get i.succ).eq (h.self.snd.snd.get i).fst.fst).mono
  simpa using time.diag S.scale <| diag_bound S.scale rfl
theorem _root_.Separator.Fast.meso :
    Nonempty <| OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.MesoScheme s₁ := by
  let M := s₁.mesoNames
  let t := 4096 * (10 ^ 905 * s₁.T)
  let := 2 ^ s₁.fastCost 0
  have room : 4 * M + 1 ≤ this := diag_bound s₁ rfl
  have fin m (hk : m ≤ this) : m.codecFin.Fast s₁.mesoWidth (s₁.fastCost 1) :=
    Codec.fast_fin.infer1.mono <|
      ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hk).diag s₁ <| diag_bound s₁ rfl
  have name := fin M (by omega)
  have : (M.fastAlphabet t).Fast s₁.mesoWidth (s₁.fastCost 8)
  have := fin (M * 4 + 1) (by omega)
  apply
    ((Codec.Fast.pi (by solve_by_elim)).prod <|
        Codec.Fast.pi fun _ =>
          (name.prod
                ((fin.infer1 <| by grind).prod
                  ((fin _ room).prod (Codec.Fast.pi (by solve_by_elim))))).prod <|
            Codec.Fast.pi fun _ => name.prod Codec.fast_port |>.prod <| this.prod this).mono
  simpa using!
    diag_bound s₁ rfl
  refine
      ⟨LE.le.separatorScheme M _ _ ?_ ?_ (?_ : _ * (s₁.B (10 ^ 902) * 4 + 1) ≤ s₁.mesoSize), _,
        this.mono ?_, ?_, ?_⟩ <;>
    try exact diag_bound s₁ rfl
  exact Codec.easyId Nat.fastAlphabet.infer2 |>.fst.apply _
  let src := M.fastInput t |>.env.src
  have easy : Nat.fastInput .. |>.env.Easy s₁.mesoWidth src (s₁.fastCost 9) id :=
      Codec.easyId.infer1
  have := (name.prod this |>.mono (k' := s₁.fastCost 9) <| diag_bound s₁ rfl).len_le
  apply
      Separator.Fast.test
          ((.mk (.mk this easy.self) (fun i => .mk this <| easy.nbr i |>.fst) fun i =>
              ⟨Codec.len_port.le.trans <| diag_bound s₁ rfl, easy.nbr i |>.snd⟩) :
            Diagonal.Graded.Source.Info ⟨s₁, src⟩ ..)
          ?_ ?_ |>.mono <;>
    exact diag_bound s₁ rfl
open Classical
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Prod.diagonalPulse (k : Socket D₁) :=
  Int.postAt k 1 + Int.postAt k.swap (-1)
def _root_.Function.socketCharge x :=
  ∑ p, Prod.diagonalPulse (sock x p)
theorem _root_.socketCharge_le_iff m :
    (∀ k, (m.map sock.socketCharge).sum k ≤ 0) ↔ Multiset.Bal sock m := by
  have (s : Multiset.infer1) (k : Socket D₁) :
    (s.map Prod.diagonalPulse).sum k = s.count k - s.count k.swap
  induction s using Multiset.induction_on
  simp
  simp [Multiset.count_cons, Prod.diagonalPulse, Diagonal.postAt_apply]
  grind
  simp_rw [(by
      simp [Function.sockets, Multiset.map_bind, Multiset.sum_tab]
      rfl :
      (m.map Function.socketCharge.infer1).sum =
        (Function.sockets .. |>.map Prod.diagonalPulse).sum),
    Multiset.Bal, Multiset.InBal, Multiset.ext]
  have (k : Socket D₁) :=
    (Function.sockets sock m).count_map_eq_count' Prod.swap Prod.swap_injective k.swap
  grind
variable {sock}
theorem _root_.LE.le.emits_socketCharge {c : Codec D₁} {S} :
    (∀ p, c.prod c |>.Easy Q S t fun xc => sock xc p) → 1 ≤ t → (c.prod c).Emits Q S (4 * (t + t))
    (Function.socketCharge sock) :=
  fun hs hk =>
  Codec.Emits.sum fun p =>
    Codec.Emits.add (Codec.Easy.single (by solve_by_elim) Int.digitsConst.infer1 (by grind) hk) <|
      Codec.Easy.single (hs.infer1.snd.prod (hs p).fst) Int.digitsConst.infer1 (by grind) hk
theorem _root_.Diagonal.sum_filter_post [AddCommMonoid X₁] (m : Multiset I₂) p
    [DecidablePred p] (f : I₂ → X₁) :
    (m.filter p |>.map f).sum = (m.map fun y => if p y then f y else 0).sum := by
  induction m using Multiset.induction_on
  simp
  simp_all
  split <;> simp_all
theorem _root_.Map.Match.socketCharge_sparse [Finite D₁] [Finite I₁] {G : Map I₁} {f}
    (key : β → Y) :
    G.Match (Function.onPorts sock f) →
      ∑ y,
          Function.diagonalLoad
            (Function.multisetTab f |>.filter (key · = y) |>.map <|
                Function.socketCharge sock).sum ≤
        Nat.card { d // key (f d.1) ≠ key (f (G.flip d |>.1)) } * 2 := fun h => by
          let := Fintype.ofFinite I₁
          let (d : Dart I₁) := key <| f d.1
          let m d := Prod.diagonalPulse <| Function.onPorts sock f d
          have hm d : m _ = -m d
          unfold m
          rw [h d]
          ext
          simp [Prod.diagonalPulse, Diagonal.postAt_apply]
          grind
          let «tail» d := if this d ≠ this (G.flip d) then m d else 0
          have cyc y :
            (((Function.multisetTab f).filter (key · = y)).map (Function.socketCharge sock)).sum =
              ∑ d, if this d = y then «tail» d else 0
          calc
            _ = ∑ d, if this d = y then m d else 0 := by
              rw [Diagonal.sum_filter_post, Multiset.map_tab, Multiset.sum_tab,
                  Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases hv : key (f v) = y <;> simp [this, hv]
              rfl
            _ = _ := by
              rw [sub_eq_zero.symm, Finset.sum_sub_distrib.infer2.symm]
              apply neg_eq_self.mp
              rw [Finset.sum_neg_distrib.infer1.symm]
              apply Fintype.sum_equiv G.involutive.toPerm
              simp [«tail»]
              grind
          simp_rw [cyc]
          apply
            (Finset.sum_le_sum fun _ _ =>
                Finset.le_sum_of_subadditive _ Diagonal.load_zero.le load_add_le ..).trans
          rw [Finset.sum_comm]
          calc
            _ ≤ ∑ d, if this d ≠ this (G.flip d) then 2 else 0 := by
              gcongr
              simp [apply_ite Function.diagonalLoad, Diagonal.load_zero, «tail»]
              split
              simp
              exact
                (load_add_le.infer2).trans (Nat.add_le_add load_postAt_le.infer2
                    load_postAt_le.infer2)
            _ = _ := by
              rw [Finset.sum_filter.infer3.symm, Finset.sum_const, smul_eq_mul,
                  Nat.card_eq_fintype_card,
                Fintype.card_subtype]
