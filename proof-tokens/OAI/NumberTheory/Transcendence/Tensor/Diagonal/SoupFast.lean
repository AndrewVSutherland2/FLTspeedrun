import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
noncomputable section
section
open Finset

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Scalar approximation modulo even integers

For the two-phase numerical diagonal in the crossing obstruction.
-/

/-- Closeness modulo 2 with given absolute error. -/
def _root_.Real.Near (ε x y : ℝ)  := ∃ z : ℤ, |x - y - 2*z| ≤ ε

def _root_.Nat.diagonalErr n   := (T 2 ℝ ^n)⁻¹

theorem _root_.Diagonal.err_nonneg n : Z Nat.diagonalErr n := by unfold Nat.diagonalErr; positivity

theorem _root_.Diagonal.err_anti : Antitone Nat.diagonalErr :=
  J P h inv_anti₀ (by positivity) <| pow_le_pow_right₀ (by norm_num) h

theorem _root_.Nat.two_pow_mul_err_add m n : J B m * Nat.diagonalErr B m n = n.diagonalErr := by
  rw [Nat.diagonalErr, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
  rfl
  norm_num

-- 11

theorem _root_.Real.Near.refl x : Real.Near 0 x x := by
  use 0
  simp

variable {ε δ x y z}
theorem _root_.Real.Near.mono : ε.Near x y → ε ≤ δ → Real.Near δ x y := μ h he mk h.choose
    h.choose_spec.trans he

theorem _root_.Real.Near.trans : ε.Near x y → δ.Near y z → Real.Near B ε δ x z := by
  intro ⟨a, ha⟩ mk b hb
  use a+b
  grind

-- 17

theorem _root_.Real.Near.sum_budget {ι s} {f g : FnR ι} {n m «k»}: (J Local i s n.diagonalErr.Near F
    f i F g i) → s.card
    ≤ J B «k» → «k» + m
    ≤ n →
    m.diagonalErr.Near (∑ i ∈  s, f i) (∑ i ∈  s, g i) :=
  by
  intro h hcard hcost
  choose! z hz using h
  use ∑ i ∈ s, z i
  simp only [Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs .. R Finset.sum_le_sum hz).trans
  simp
  apply le_trans _ V «k».two_pow_mul_err_add m le
  have : Z n.diagonalErr := by unfold Nat.diagonalErr; positivity
  gcongr
  exact_mod_cast hcard
  exact Diagonal.err_anti hcost

/-!
## Clipping a product of numerical expansions

Each factor has an exact expansion in short integer terms times powers
of two; exponents near or outside two cutoffs will be exceptional.
We need the exceptional factors to be sparse.

* Group the expansion by its set of low factors. A deep input
  exponent or many low factors pay for an entire omitted group.
  Here it's crucial that we bound high terms only in aggregate with
  the ordinary terms (by subtraction).
* Clip positive **combined** exponents for free modulo 2.
* Thus even high terms are sparse in each surviving product.

See `clip_prod` and `Clip.high_bound`.
-/

variable {I : Type} [Fintype I] («B» «L» «w» N : ℕ) (d : ℤ) (e : I → ℤ)
/-- Keep an expansion term if the input exponent wasn't too deep, not too many
factors are low, and the final exponent is nonpositive. -/
def _root_.Nat.Clip :=
  -L*«w»*N ≤ d ∧ «B» * #{i | 2*e i ≤ -L*«w»} ≤ N ∧ d + S i e i ≤ 0

instance : Decidable <| Nat.Clip «B» L «w» N d e :=
  inferInstanceAs p Decidable _ ∧ _ ∧ _

variable {«B» «L» «w» N d e}
theorem _root_.Nat.Clip.high_bound : Nat.Clip «B» L «w» N d e → (Q i -L*«w» ≤ e i) →
    Fintype.card I ≤ N → OVal L → OVal «w» → -2*L*«w»*N ≤ d + S i e i ∧ «B» * #{i | 2*«B»*L*«w»
        ≤ e i} ≤ N :=
  by
  intro h he hc hL hw
  let bit := 2* T «B» ℤ *L*«w»
  have : S i (if bit ≤ e i then bit else 0) ≤ S i B F e i M L «w»
  apply sum_le_sum
  grind
  rw [← sum_filter] at this
  simp [sum_add_distrib, nsmul_eq_mul] at this
  have := mul_le_mul_of_nonneg_left (show T F Fintype.card I ℤ ≤ N by omega) (by
    positivity : Z T L ℤ *«w»)
  constructor
  have : Z #{i | bit ≤ e i}*bit
  positivity
  linarith [h.1]
  rw [← Int.ofNat_le, Int.natCast_mul]
  apply le_of_mul_le_mul_left _ <| show OVal 2* T L ℤ *«w» by positivity
  linarith [h.1, h.2.2]

theorem _root_.Nat.clip_prod [DecidableEq I] {«J» : TyOn I} [Fintype.Each «J»] «B» «C» L «w» N d
    (e v : (i : I) → «J» i → ℤ) (x : FnR I) : OVal «B» → OVal «w» → 8*«B»*B «C» 2 ≤ L → d ≤ 0 →
        Fintype.card I ≤ N → (Q i Fintype.card F «J» i ≤ J B M «C» «w») → (Q i |x i|
            ≤ J B M «C» «w») →
        (Q i Q j |v i j| ≤ J B M «C» «w») → (Q i x i = S j 2 ^ e i j * T G v i j ℝ) →
            Real.Near F Nat.diagonalErr M M «C» «w» N (J B d * ∏ i, x i) (∑ j : Q i «J» i with
                «B».Clip L «w» N d ν i e i <| j i,
        J B (d + S i e i F j i) * ∏ i, v i F j i) := by
  have omit1 s (e v : FnZ (Q i «J» i)) :
    Real.Near 0 (∑ i ∈ s, 2 ^ e i * v i) <| ∑ i ∈ s with e i ≤ 0, 2 ^ e i * v i
  swap
  have hs {I : Type} {s } {f : FnR I} {e }
    (h : J Local i s |f i| ≤ J B e) {b : ℕ} (hc : s.card ≤ J B b) {m : ℤ} : b + e ≤ m → |∑ i ∈  s,
        f i|
        ≤ J B m
  swap
  have hp s (e : FnZ I) : ∏ i ∈ s, T 2 ℝ ^ e i = 2 ^ (∑ i ∈  s, e i)
  swap
  have hm {y : ℝ} {a b c : ℤ} (hy : |y| ≤ J B b) (hc : a+b ≤ c) : |J B a * y| ≤ J B c
  swap
  intro hB hw hL hd hI hJ hx hv he
  let keep («S» : Finset I) := -L*«w»*N ≤ d ∧ «B»*S.card ≤ N
  let good (j : Q i «J» i) := keep {i | 2*e i F j i ≤ -L*«w»}
  have := omit1 F univ.filter good
    (ν j d + S i e i F j i) ν j ∏ i, v i F j i
  rw [← add_zero <| Nat.diagonalErr _]
  refine Real.Near.trans J <| by
      simpa only [filter_filter, Nat.Clip, good, keep, and_assoc] using this
  let f i j  := 2 ^ e i j * T G v i j ℝ
  use 0
  simp only [Int.cast_zero, MulZeroClass.mul_zero, sub_zero]
  simp only [he,Fintype.prod_sum, zpow_add₀ (by norm_num : T 2 ℝ ≠ 0), ← hp,←
      prod_mul_distrib,Int.cast_prod, mul_assoc (J B d : ℝ),← mul_sum,← mul_sub]
  rw [← univ.sum_filter_add_sum_filter_not good, add_sub_cancel_left]
  simp only [Nat.diagonalErr, ← zpow_natCast, ← zpow_neg]
  apply hm _ F le_of_eq Res add_sub_cancel
  let low i j := 2*e i j ≤ -L*«w»
  let omitSet := (¬keep ·)
  let a := u M T «C» ℤ «w»
  let «fee» := 2*T «B» ℤ*B «C» 2*«w»
  let b := -T («C»*«w»*N) ℤ - d
  have hcost «S» (hS : omitSet «S») : Fintype.card I * u a - S.card * «fee» ≤ b
  unfold a «fee» b
  push_cast
  have : T F Fintype.card I ℤ ≤ N := by omega
  by_cases deep : -L*«w»*N ≤ d
  have : T N ℤ ≤ «B»*S.card := by omega
  nlinarith [show Z (T «C» ℤ + 2)*«w» by positivity]
  have := this.mul_le_mul_of_nonneg_right <| show Z u u M T «C» ℤ «w» by positivity
  have  := by
    exact_mod_cast Nat.mul_le_mul_right N <| Nat.mul_le_mul_right «w» <| Nat.mul_le_mul_right _ (by
      omega : 2 ≤ 8*«B») R hL
  nlinarith [show Z S.card* 2*«B»*B «C» 2*«w» by positivity]
  let Ls (j : Q i «J» i) : Finset I := {i | low i <| j i}
  change |∑ j with omitSet F Ls j, ∏ i, f i F j i| ≤ J B b
  rw [← sum_fiberwise_of_maps_to
    <| by intro j hj; exact mem_filter.mpr mk eK mem_univ mem_filter.mp hj |>.2]
  apply hs
  intro «S» hS
  have := mem_filter.mp hS |>.2
  rw [show (univ.filter ν j omitSet <| Ls j).filter (Ls · = «S») =
      univ.filter (Ls · = «S») by grind]
  apply le_trans _ <| zpow_le_zpow_right₀ (by norm_num) (by
    simpa using by
      grind : S i (a - if i ∈ «S» then «fee» else 0) ≤ b - Fintype.card I)
  rw [← (by
    simp [sum_filter, Fintype.prod_sum, Fintype.prod_ite_zero, Finset.ext_iff, Ls] :
      ∏ i, ∑ j with low i j ↔ i ∈ «S», f i j =
        ∑ j with Ls j = «S», ∏ i, f ..), ← hp]
  apply le_trans (map_prod absHom (∑ j with low .. ↔ · ∈ «S», f ..) _).le
  apply prod_le_prod₀ cap abs_nonneg _
  intro i _
  unfold low a «fee»
  have hi := he i
  unfold f
  have  := by exact_mod_cast hL.mul_le_mul_right «w»
  have : T «C» ℤ *«w» ≤ «B»*B «C» 2*«w»
  rw [← one_mul T «C» ℤ]
  gcongr <;> omega
  have :
      |∑ j with 2*e i j ≤ -L*«w», 2 ^ e i j * T G v i j ℝ|
        ≤ J B J M M M M 2  T «B» ℤ   B «C» 2  «w»
  apply hs (e := -3*«B»*B «C» 2*«w»)
  intro j hj
  apply hm
  rw [zpow_natCast]
  exact_mod_cast hv i j
  grind
  apply card_filter_le .. |>.trans
  simpa using hJ i
  grind
  by_cases hh : i ∈ «S» <;> simp only [hh,absHom, iff_true, iff_false, if_true, if_false, sub_zero]
  apply this.trans
  gcongr <;> grind
  rw [← univ.sum_filter_add_sum_filter_not (2*e i · ≤ -L*«w»)] at hi
  rw [← sub_eq_of_eq_add' hi, zpow_add_one₀ <| by norm_num, mul_two]
  exact abs_sub .. R hx i K add_le_add this.trans <| zpow_le_zpow_right₀ (by
      norm_num) <| neg_nonpos.mpr (by positivity) K trans by positivity
  simpa using univ.card_filter_le omitSet
  omega
  simp
  apply le_trans p hy.mul_le_mul_of_nonneg_left by positivity
  rw [← zpow_add₀ <| by norm_num]
  simp_all
  induction s using Finset.induction_on
  simp
  rename_i hi ih
  rw [hi.prod_insert, ih, hi.sum_insert, zpow_add₀ <| by norm_num]
  intro hm
  apply abs_sum_le_sum_abs .. |>.trans
  apply sum_le_sum h |>.trans
  rw [sum_const, nsmul_eq_mul]
  apply le_trans _ <| zpow_le_zpow_right₀ (by norm_num) hm
  rw [zpow_add₀ <| by norm_num]
  gcongr
  exact_mod_cast hc
  rw [sum_filter]
  use ∑ i ∈ s, if e i ≤ 0 then 0 else J B (e i - 1).toNat * v i
  rw [abs_nonpos_iff, Int.cast_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_eq_zero
  intro i _
  split
  simp
  rw [show e i = u T (e i - 1).toNat ℤ by omega]
  simp [zpow_add_one₀]
  ring
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Soup calculus for the tensor-network diagonal

We work with multisets ("soups") of local records with sockets. A soup
balances if the multiset of sockets is invariant under swap; this is
an additive constraint. A soup can be replayed by arranging its records
on a port graph respecting matches. In our applications, local certificates
imply injective sockets in every such arrangement.

This file gives:

* a presentation calculus via `Multiset.tab`, for working with multisets
  as families up to unique or nonunique reindexing;
* the equivalence of balancing and realizability;
* local environments as sockets.
-/

variable {I «J» «X» Y : Type*}
/-- Tabulate a family as a multiset. Uses `Finite` rather than `Fintype`. -/
def _root_.Function.multisetTab [Finite I] (f : I → «X»)  :=
  let := Fintype.ofFinite I
  Finset.univ.val.map f

section
variable [Fintype I] (f : I → «X»)
theorem _root_.Multiset.tab_def : f.multisetTab = Finset.univ.val.map f := by
  rw [Function.multisetTab]
  congr!

theorem _root_.Multiset.tab_eq_sum : f.multisetTab = S i {f i} := by
  rw [Multiset.tab_def]
  symm
  convert Multiset.sum_map_singleton _
  simp

@[to_additive]
theorem _root_.Multiset.prod_tab [CommMonoid «X»] (f : I → «X») : f.multisetTab.prod = ∏ i, f i :=
    by
  rw [Multiset.tab_def]; rfl

end
variable [Finite I] [Finite «J»] (f : I → «X»)
@[simp]
theorem _root_.Multiset.map_tab (g : «X» → Y) :
    f.multisetTab.map g = Function.multisetTab J w g f := Multiset.map_map ..

section
variable {f}
@[simp]
theorem _root_.Multiset.mem_tab {x } : x ∈ f.multisetTab ↔ E i f i = x :=
    by simp [Function.multisetTab]

end
@[simp]
theorem _root_.Function.card_tab : f.multisetTab.card = Nat.card I := by
  let := Fintype.ofFinite I
  simp [Multiset.tab_def]

variable {f}
theorem _root_.Multiset.nodup_tab : f.multisetTab.Nodup ↔ f.Injective := by
  let := Fintype.ofFinite I
  simp [Multiset.tab_def, Multiset.nodup_map_iff_inj_on Finset.univ.nodup, Function.Injective]

theorem _root_.Multiset.count_tab [DecidableEq «X»] (f : I → «X») x :
    f.multisetTab.count x = Nat.card {i // f i = x} := by
  let := Fintype.ofFinite I
  simp [Multiset.tab_def, Multiset.count_map,  Fintype.card_subtype, eq_comm ]
  rfl

variable (e : I ≃ «J») (g : «J» → «X»)
theorem _root_.Function.tab_reindex : Function.multisetTab J w g e
    = g.multisetTab := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite «J»
  rw [Multiset.tab_eq_sum, Multiset.tab_eq_sum]
  grind [e.sum_comp]

variable {g}
theorem _root_.Multiset.tab_eq_iff : Function.multisetTab f = g.multisetTab ↔
    ∃ e : I ≃ «J», Q
    i f i = g F e i := by
  constructor
  intro h
  classical
  let «E» x := Classical.choice p Finite.card_eq.mp show Nat.card {i // f i = x} = Nat.card {i
      //
      g i = x} by rw [← Multiset.count_tab, h, Multiset.count_tab]
  use Equiv.ofFiberEquiv «E», ν i Equiv.ofFiberEquiv_map .. |>.symm
  intro mk e h
  rw [funext h, Function.tab_reindex]

section

universe «u»

theorem _root_.Multiset.exists_tab {«Z» : Type «u»} m :
    ∃ (I : Type «u») (_ : Fintype I) (f : I → «Z»), f.multisetTab = m := by
  classical
  use m, inferInstance, (↑·)
  simp [Multiset.tab_def]

/-- Re-align a lifted multiset to a chosen presentation. -/
theorem _root_.Eq.exists_tab_of_map_eq {«p» m } {f : I → «X»} :
    m.map «p» = f.multisetTab → ∃ g : I →
    Y, g.multisetTab = m
    ∧ Q i «p» F g i = f i :=
  by
  intro h
  obtain ⟨«J», _, g, rfl⟩ := m.exists_tab
  simp at h
  let mk e he := Multiset.tab_eq_iff.mp h.symm
  use J w g e, Function.tab_reindex ..
  grind

theorem _root_.Function.Injective.tab_ext (hf : Function.Injective f) {«p» : Y → «X»}
    {g «k» : I → Y} : (Q i «p» F g i = f i) → (Q i «p» F «k» i = f i) → g.multisetTab =
        «k».multisetTab
        → g = «k» := by
  grind [Multiset.tab_eq_iff]

theorem _root_.Multiset.tab_sigma {«K» : I → Type*} [Finite.Each «K»] (f : Sigma «K» → «X») :
    f.multisetTab = (Function.multisetTab ν i Function.multisetTab (f mk i ·)).sum := by
  let := Fintype.ofFinite I
  let (i : I) := Fintype.ofFinite <| «K» i
  rw [Multiset.tab_eq_sum, Multiset.sum_tab, Fintype.sum_sigma]
  simp_rw [Multiset.tab_eq_sum]

theorem _root_.Multiset.filter_tab «p» [DecidablePred «p»] (f : I → «X») :
    f.multisetTab.filter «p» = Function.multisetTab fun i : {i // «p» <| f i} => f i := by
  let := Fintype.ofFinite I
  rw [Multiset.tab_def, Multiset.tab_def, Multiset.filter_map]
  exact Finset.univ_val_map_subtype_restrict .. |>.symm

end

abbrev _root_.Socket «K» := «K» × «K»

variable {«K» K' «X» : Type*} {«V»}
/-- Swap-invariance of a multiset of sockets. -/
def _root_.Multiset.InBal (s : Multiset <| Socket «K»)  := s.map Prod.swap = s

section
variable (sock : «X» → Port → Socket «K») (m : Multiset «X»)
/-- All sockets contributed by a multiset of records. -/
def _root_.Function.sockets :=
  m.bind J w Function.multisetTab sock

/-- Balance of the sockets of a multiset of records. -/
def _root_.Multiset.Bal := Multiset.InBal F sock.sockets m

/-- Read socket marking from records. -/
abbrev _root_.Function.onPorts (sock : «X» → Port → «K») (f : «V» → «X») (d : Dart «V»)  := sock F f
    d.1 d.2

/-- Realization of the sockets by a graph. -/
def _root_.Map.Match («G» : Map «V») (s : Dart «V» → Socket «K»)  := Q d s F G.flip d = V s d swap

theorem _root_.inBal_map {s }
    (f : Socket «K» → Socket K') (hf : Q «k» f F Prod.swap «k» = V f «k» swap)
    (hi : f.Injective) : Multiset.InBal F s.map f ↔ Multiset.InBal s := by
  let := Prod.swap ∘ f = f ∘ Prod.swap
  rw [Multiset.InBal, Multiset.map_map, (by grind : this), ← Multiset.map_map]
  exact V Multiset.map_injective hi eq_iff

theorem _root_.inBal_tab {I } [Finite I] («p» : I → Socket «K») :
    p.multisetTab.InBal ↔ E g Function.Involutive g ∧
      Q i «p» F g i = V «p» i swap := by
  rw [Multiset.InBal, Multiset.map_tab]
  constructor
  intro h
  classical
  have hc x : Nat.card {i // «p» i = x} = Nat.card {i // «p» i = x.swap}
  rw [← Multiset.count_tab «p» x.swap, ← h, Multiset.count_tab]
  simp
  let e := Equiv.sigmaFiberEquiv «p» K symm.trans Equiv.sigmaCongrRight ν x Finite.equivFin _
  have fst i : J mk e i = «p» i := rfl
  let := (x : Socket «K») × Fin F Nat.card {i // «p» i = x}
  let flip (q : this) : this := mk _ q.2.cast eK hc
  refine receipt (e.symm p flip e ·) J J
  intro i
  simp only [Equiv.apply_symm_apply]
  exact e.symm_apply_apply i
  intro i
  simp only [← fst, Equiv.apply_symm_apply]
  rfl
  exact fun receipt g hg h => Multiset.tab_eq_iff.mpr mk hg.toPerm by simp_all

variable [Finite «V»] (sock : «X» → Port → Socket «K»)
theorem _root_.Diagonal.sockets_tab (f : «V» → «X») :
    sock.sockets f.multisetTab = Function.multisetTab F sock.onPorts f := by
  let := Fintype.ofFinite «V»
  rw [Function.sockets, Multiset.bind, Multiset.map_tab, Multiset.tab_eq_sum F sock.onPorts f,
      Fintype.sum_prod_type]
  apply Eq.trans eK Multiset.sum_tab
  simp_rw [Multiset.tab_eq_sum]

variable {sock}
theorem _root_.bal_tab {f } :
    f.multisetTab.Bal sock ↔ ∃ «G» : Map «V», G.Match F sock.onPorts f := by
  rw [Multiset.Bal, Diagonal.sockets_tab, inBal_tab]
  use fun receipt g hg h => by tauto, fun mk «G» h => receipt _ G.involutive h

end
theorem _root_.Map.Match.unique {s : Dart «V» → Socket «K»} {«G» H : Map «V»} :
    G.Match s → H.Match s
    →
    s.Injective → «G» = H :=
  by
  intro hG hH hi
  ext d : 2
  exact hi <| hG d R hH d

variable {A}
/-- Read-only overlap of local environments. -/
def _root_.Env.sock : Env A → Port → Socket F Dart A := μ e i fee fee e.self i F e.nbr i

/-- Realizing environment sockets is the same as faithfully reporting peer labels. -/
theorem _root_.Map.match_env {«G» : Map «V»} {e : «V» → Env A} :
    G.Match F Env.sock.onPorts e ↔ Q v e v = G.env J V e self v := by
  constructor
  intro h v
  apply Env.ext
  rfl
  exact funext ν i congrArg Prod.fst V h fee v i symm
  intro h d
  dsimp  [Function.onPorts]
  rw [h, h d.1]
  simp [Env.sock]
end

section
open Classical

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# A language of local rules generating disk maps

We call it a "knit." It will let us work with sums of many graphs
at once, with all data and consistency checks stored locally. We do
not form a quotient by graph isomorphism: everything starts with
multisets.

See the compression statement below for its use.
-/

/-- A knit on `b` terminals with an auxiliary index set `D`.
Graphs can be assembled from its records by pairing sockets. In
every nonempty such assembly having at most one root (terminal 0),
sockets are injective, and we get a valid panel. -/
structure _root_.Nat.Knit b (D : Type) where
  /-- Record type. -/
  «R» : Type
  [finite : Finite «R»]
  terminal : «R» → Option _
  bit : «R» → Bool
  /-- Socket alphabet. -/
  «K» : Type
  sock : «R» → Port → Socket «K»
  pos : OVal b
  sound {«V» } [Finite «V»] (hne : Nonempty «V») («G» : Map «V») f
      (hm : G.Match <| Function.onPorts sock f)
      (hr : (Function.multisetTab f |>.map terminal).count (Option.some mk 0 pos) ≤ 1) :
      Function.Injective G Function.onPorts sock f ∧ G.Panel (terminal ∘ f)
  /-- Additive statistics. -/
  charge : «R» → D → ℤ
  /-- A temperature for the compression algorithm; to users of compression,
  this field is just some unknown function. -/
  heat : «R» → ℕ

attribute [instance] Nat.Knit.finite

variable {b D} («L» : Nat.Knit b D)
/-- Number of roots (terminal 0). -/
def _root_.Nat.Knit.roots (m : Multiset L.R) := m.map L.terminal K count Option.some mk 0 L.pos

/-- Multisets exposing the specified bits at terminals. -/
def _root_.Nat.Knit.Exposes (x : FnB b.Fin) (m : Multiset L.R)  :=
  J Local r m Q i L.terminal r = Option.some i → L.bit r = x i

/-- Validity of a configuration at inputs x. -/
structure _root_.Nat.Knit.Valid x m  where
  bal : Multiset.Bal L.sock m
  roots : L.roots m = 1
  exposes : L.Exposes x m

/-- Configurations with specified terminal bits. -/
@[ext] structure _root_.Nat.Knit.Cfg x where
  rows : Multiset L.R
  valid : L.Valid x rows

/-- Total statistics. -/
def _root_.Nat.Knit.cost (m : Multiset L.R) := m.map L.charge |>.sum

variable {«L»} {x m} {«V» : Type} [Finite «V»]
@[simp] theorem _root_.Nat.Knit.exposes_tab {f : «V» → L.R} :
    L.Exposes x f.multisetTab ↔ Q v Q i L.terminal F f v = Option.some i → L.bit F f v = x i := by
  simp [Nat.Knit.Exposes]

section
variable (h : L.Valid x m) {f : «V» → L.R}
include h
theorem _root_.Nat.Knit.Valid.nonempty : f.multisetTab = m → Nonempty «V» := by
  intro hf
  have := h.roots
  rw [Nat.Knit.roots, ← hf, Multiset.map_tab, Multiset.count_tab] at this
  contrapose! this
  simp

/-- Any configuration builds precisely one panel (given a tabulation). -/
theorem _root_.Nat.Knit.Valid.sound (hf : f.multisetTab = m)
    {«G» : Map «V»} : G.Match F L.sock.onPorts f → Function.Injective F L.sock.onPorts f ∧ G.Panel
        J W L.terminal f := by
  intro hm
  subst m
  exact L.sound F h.nonempty rfl «G» f hm h.roots.le

theorem _root_.Nat.Knit.Valid.exists_match : f.multisetTab = m → ∃ «G» : Map «V», G.Match F
    L.sock.onPorts f :=
  by
  intro hf
  subst m
  exact bal_tab.mp h.bal

theorem _root_.Nat.Knit.Valid.sock_inj : f.multisetTab = m → Function.Injective F L.sock.onPorts f
    := by
  intro hf
  let mk _ hm := h.exists_match hf
  exact h.sound hf hm |>.1

theorem _root_.Nat.Knit.Valid.inj : f.multisetTab = m → f.Injective :=
  ν hf names v «w» h' congrArg Prod.fst (h.sock_inj hf <| by grind
      : fee v T 0 Port = fee «w» 0)

theorem _root_.Nat.Knit.Valid.nodup : m.Nodup := by
  obtain ⟨«V»,_,f,rfl⟩ := m.exists_tab
  exact Multiset.nodup_tab.mpr <| h.inj rfl

end
instance : Fintype <| L.Cfg x := by
  have : Finite <| L.Cfg x :=
    Finite.of_injective (ν c .«mk» c.rows c.valid.nodup)
      J P h Nat.Knit.Cfg.ext <| congrArg Finset.val h
  exact Fintype.ofFinite _

theorem _root_.Map.Panel.roots_eq_of_panel {f } {«G»
    : Map «V»} (hp : G.Panel <| L.terminal ∘ f) :
    L.roots f.multisetTab = 1 := by
  rw [Nat.Knit.roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  let receipt v hv huniq := hp.each mk 0 L.pos
  use ⟨(by grind)⟩
  tauto

theorem _root_.Multiset.Bal.existsUnique_valid : m.Bal L.sock
    → L.roots m ≤ 1 → m ≠ 0 → ∃! x, L.Valid x m := by
  intro hb hroot hne
  obtain ⟨«V»,_,f,rfl⟩ := m.exists_tab
  let mk «G» hm := bal_tab.mp hb
  let mk _ hp:= L.sound w Fintype.card_pos_iff.mp Nat.pos_of_ne_zero (by
     simpa
      [← Multiset.card_eq_zero] using hne) «G» f hm hroot
  refine .intro (L.bit p f hp.root ·) ⟨hb, hp.roots_eq_of_panel, J⟩ J
  rw [Nat.Knit.exposes_tab]
  intro v i hv
  rw [hp.eq_root hv]
  intro x hx
  funext i
  exact Nat.Knit.exposes_tab.mp hx.exposes _ i F hp.terminal_root i |>.symm

/-- Kit = knit with sign weights. -/
structure _root_.Nat.Kit b D extends Nat.Knit b D where
  wt : «R» → ℤ
  cheap : Q r |wt r| ≤ 1

def _root_.Nat.Kit.weight (L : Nat.Kit b D) (m : Multiset L.R)  := m.map L.wt |>.prod

/-- Public acceptance conditions with an exponent coordinate. -/
structure _root_.CostGate (D : Type) where
  (slope limit : D → ℤ)
  τ : D

variable («C» : CostGate D) (j) (cost : D → ℤ)
def _root_.CostGate.Accept := Q d cost d + C.slope d * j ≤ C.limit d

def _root_.CostGate.exponent := j + cost C.τ

/-- Scalar assembled from compressed slabs after fixing all exposed bits. -/
def _root_.CostGate.bundleValue {D I : Type} [Fintype I] {b : FnN I} (bundle : Q i Nat.Kit F b i D)
    («C» : CostGate D) (x : Q i Fin .. → Bool) j   :=
  ∑ c : Q i bundle i K Cfg x i,
    let := S i V bundle i cost V c i rows
    if C.Accept j this then
      2 ^ C.exponent j this * T (∏ i, V bundle i weight V c i rows : ) ℝ
    else 0

/-!
## Disk compression for the crossing obstruction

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

/-- Disk slab: signed sum on a fixed graph. -/
structure _root_.Nat.Slab b where
  «V» : Type
  [finite : Finite «V»]
  «G» : Map «V»
  terminal : «V» → Option F Fin b
  panel : G.Panel terminal
  rule : «V» → LocalRule
  bit : (v : «V») → V rule v state → Bool

attribute [instance] Nat.Slab.finite

section
variable {b : ℕ} (s : b.Slab)
structure _root_.Nat.Slab.Small n «w»  where
  size : Nat.card s.V ≤ n
  small v : s.rule v |>.Small «w»

theorem _root_.Nat.Slab.Small.mono {s: b.Slab} {n «w» n' w' } : s.Small n «w» → n ≤ n' → «w» ≤ w' →
    s.Small n' w' :=
  names h hn hw mk F h.size.trans hn ν v h.small v |>.mono hw

/-- Signed path count at fixed bits. -/
def _root_.Nat.Slab.value (x : FnB b.Fin)  :=
  ∑ᶠ «u» ,
    if s.G.Match F s.rule.messages «u» ∧
        Q v Q i s.terminal v = Option.some i → s.bit v F «u» v = x i
    then ∏ᶠ v, V s.rule v wt F «u» v
    else 0

end
/-- Record and charge encodability. -/
structure _root_.Nat.Kit.Tiny (L : Nat.Kit b D) width height  where
  records : Nat.card L.R ≤ J B width
  charge r d : |L.charge r d| ≤ J B height

/-- Result of compressing a library of slabs. -/
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Compression (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) z t {A : Type} {b : A → ℕ} («S» : Q a
    Nat.Slab _) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  costGate : CostGate D
  slope d : |costGate.slope d| ≤ 1
  limit d : |costGate.limit d| ≤ s.D
  kit a : Nat.Kit ..
  tiny a : Nat.Kit.Tiny F kit a F s.B B t 100 <| s.B 1
  near {I : Type} [Fintype I] (a : I → A)
      (h : S i b F a i ≤ s.N * s.B z) x j (hj : j ≤ 0) :
      Real.Near F Nat.diagonalErr (s.N * s.B z * s.B 1) (J B j * ∏ i, V «S» _ value F x i) W
          costGate.bundleValue (kit <| a ·) x j
  bounds {I : Type} [Fintype I] (a : I → A)
      (h : S i b F a i ≤ s.N * s.B z) (x : Q i Fin F b _ → Bool) j (hj : j ≤ 0)
      (c : Q i kit _ |>.Cfg <| x i) :
      let cost := S i V kit F a i cost V c i rows
      costGate.Accept j cost →
        S i (c i).rows.card ≤ s.N * s.B z * s.B 1 ∧
        -s.D ≤ costGate.exponent j cost ∧ costGate.exponent j cost ≤ 0

attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Compression.finite

/-- For small slabs (size `B p`, width `B t`), compress into a kit whose records
use `B (t+100)` bits. In any contraction of a tuple, with
total terminals ≤ M = N * B z, the tuple of kits approximates the result
(up to even integers and tiny errors) using at most M * B 1 records in total
per term of the expansion, across all slabs. -/
def _root_.Diagonal.HasCompression  :=
  ∀ «p» z t , 100 ≤ t →
    E «T» Q s «T» ≤ s.T →
      ∀ {A } {b : FnN A} («S» : Nat.Slab.Each b)
        (_ : Q a OVal b a) (_ : Q a «S» a |>.Small F s.B «p» <| s.B t),
      Nonempty <| OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Compression s z t «S»

/-- Assembly node. -/
def _root_.PatchImpliesCompression  := Diagonal.PatchRule → Diagonal.HasCompression
end

section
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarProject.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Projections of soup languages

A projection is a map forgetting some of the information on a record. It
maps balanced configurations upstairs to balanced configurations downstairs.
Fibers can therefore be studied over one fixed panel. An equivalence criterion
is unique liftability, which simplifies annotation by deterministic certificates.
We apply this in particular to "decks": knits with an extra layer of
numerical states.
-/
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarZipper.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Programming assemblies of windows

We have a collection of connected windows with sockets on their boundaries.
We want to assemble windows (allowing repeated copies) subject to boundary
balance. This can itself be done in a soup language. Turn each window into
many records (one per vertex); we program the sockets so that every window
necessarily appears as a unit.

We prove:

* Pack the records of given window types, with multiplicity; if boundary balance
  holds, choose a wiring on boundaries, glue, and match all sockets.
* Conversely every balanced multiset is of this form.
* If moreover one doesn't repeat a window type, and boundary sockets are
  injective, then so are all sockets.

We also factor a configuration's numerical weight over a glued family.

These are abstract formulations of the "zipper" for diagonal compression.
See `Replace` for application to windows substituting for others in a disk.
-/

section
variable {b D}

/-- Area potential, additively summed over records (temperature is its log). -/
def _root_.Nat.Knit.mass (L : Nat.Knit b D) (base : ℕ) (m : Multiset L.R)  := m.map (base ^ L.heat
    ·) |>.sum

/-- A projection. -/
structure _root_.Nat.Knit.Proj (U L : Nat.Knit b D) where
  forget : U.R → L.R
  terminal r : L.terminal F forget r = U.terminal r
  bit r : L.bit F forget r = U.bit r
  charge r : L.charge F forget r = U.charge r
  heat r : L.heat F forget r = U.heat r
  compatible {r s i j }
    : U.sock r i = X U.sock s j swap → L.sock F forget r i = X L.sock F forget s j swap
section
variable {U L : Nat.Knit b D} {«V»} («p» : U.Proj L)

variable {x}

@[simp] theorem _root_.Nat.Knit.Proj.cost_map m : L.cost F m.map p.forget = U.cost m := by
  simp [Nat.Knit.cost, p.charge]

theorem _root_.Nat.Knit.Proj.valid_iff {m } : U.Valid x m ↔ m.Bal U.sock ∧ L.Valid x F m.map
    p.forget := by
  constructor
  intro receipt h hr he
  use h
  constructor
  obtain ⟨«W», _, f, rfl⟩ := m.exists_tab
  let mk _ hG := bal_tab.mp h
  rw [Multiset.map_tab, bal_tab]
  exact mk _ J w p.compatible hG
  all_goals simp_all [Nat.Knit.roots, Nat.Knit.Exposes, p.terminal, p.bit]
  intro h receipt _ hr he
  use h <;> simp_all [Nat.Knit.roots, Nat.Knit.Exposes, p.terminal, p.bit]
variable (c : U.Cfg x)
def _root_.Nat.Knit.Proj.cfg : L.Cfg x := mk _ p.valid_iff.mp c.valid |>.2
@[simp] theorem _root_.Nat.Knit.Proj.rows_cfg : V p.cfg c rows = c.rows.map p.forget := rfl

/-- Lift assignments over one graph realization correspond bijectively
to the configurations over the projected one. -/
theorem _root_.Nat.Knit.Proj.equiv_fiber [Finite «V»] c {f } (hf : Function.multisetTab f = c.rows)
    {«G» : Map «V»} : G.Match G Function.onPorts L.sock f → ∃ e : {g  // (Q v p.forget F g v = f v)
        ∧ G.Match G Function.onPorts U.sock g} ≃
           {«u» : U.Cfg x // p.cfg «u» = c},
       Q g (e g).1.rows = Function.multisetTab g.1 := by
  intro hm
  have hv g (hg : Q v p.forget F g v = f v) :
      U.Valid x F Function.multisetTab g ↔ G.Match ..
  rw [p.valid_iff, Multiset.map_tab, funext hg, hf, and_iff_left c.valid, bal_tab]
  refine mk J (by tauto)
  intro mk H h
  have : H.Match F L.sock.onPorts J w p.forget g := J w p.compatible h
  rw [funext hg] at this
  rwa [hm.unique this <| c.valid.sock_inj hf]
  use Equiv.ofBijective (ν g ⟨mk _ hv _ g.2.1 |>.mpr g.2.2, J⟩) J, k rfl
  apply Nat.Knit.Cfg.ext
  change (Function.multisetTab _).map _ = _
  rw [Multiset.map_tab, funext g.2.1, hf]
  constructor
  intro g g' h
  apply Subtype.ext
  apply Function.Injective.tab_ext F c.valid.inj hf g.2.1 g'.2.1
  grind
  intro mk «u» hu
  let receipt g hg hf' := Eq.exists_tab_of_map_eq <| congrArg Nat.Knit.Cfg.rows hu |>.trans hf.symm
  use receipt g hf' hv _ hf' K mp hg.symm ▸ u.valid, Subtype.ext <| Nat.Knit.Cfg.ext hg

end

/-- A value-preserving refinement of a kit. -/
structure _root_.Nat.Kit.Refines (U L : Nat.Kit b D) extends U.toKnit.Proj L.toKnit where
  wt r : L.wt F forget r = U.wt r
  bijective x : Function.Bijective <| toProj.cfg (x := x)
section
variable {I} [Fintype I] {b : I → ℕ} {U L : Q i Nat.Kit F b i D}

end

/-! ## Economical coding of sockets -/

/-- Equivalence of socket markings. -/
def _root_.Function.SameMatches {«X» «K» K' : Type} (s : «X» → Port → Socket «K») (t : «X» → Port →
    Socket K')  :=
  ∀ {x i y j}, s x i = X s y j swap ↔ t x i = X t y j swap

/-- Recode sockets as number pairs. Sockets appearing on records
satisfying predicate `P` are allocated codes first. -/
theorem _root_.Function.recode {«X» «K» } [Finite «X»] (s : «X» → Port → Socket «K») («P» : FnP «X»)
    :
    E t s.SameMatches t ∧
      (Q x Q i Max.max (t x i).1 (t x i).2 < Nat.card «X» * 16) ∧
      J Q x «P» Q i Max.max (t x i).1 (t x i).2 < Nat.card {x // «P» x} * 8 := by
  have auxLemma {«X» Y «K» } [Finite «X»] [Finite Y] (f : «X» → «K») (g : Y → «K») :
    E enc Set.InjOn enc F Set.range f ∧
      (Q x enc F f x < Nat.card Y + Nat.card «X») ∧
      Q y enc F g y < Nat.card Y
  classical
  let := X Equiv.sumCongr F Finite.equivFin Y F Finite.equivFin «X» trans finSumFinEquiv
  let «P» «k» n := E i i.elim g f = «k» ∧ V this i val = n
  let enc «k» := if h : E n «P» «k» n then Nat.find h else 0
  have first i : «P» G i.elim g f F enc G i.elim g f ∧
      enc G i.elim g f ≤ F this i
  have : «P» .. := receipt i rfl rfl
  unfold enc
  rw [dif_pos G .intro _ this]
  use Nat.find_spec _, Nat.find_min' _ this
  refine ⟨enc, J, ν x (first <| .inr x).2.trans_lt V this _ isLt,
    ν y (first <| .inl y).2.trans_lt X Finite.equivFin Y y isLt⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
  let receipt i hi ei := first F .inr x |>.1
  let receipt j hj ej := first F .inr y |>.1
  obtain rfl := w this.injective Fin.ext w ei.trans he.trans ej.symm
  simp_all
  let f (z : «X» × Port × Bool) :=
    if z.2.2 then s z.1 z.2.1 |>.1 else s z.1 z.2.1 |>.2
  let mk enc receipt hi ha he := auxLemma f <| fun z : Subtype «P» × Port × Bool => f fee z.1 z.2
  simp at ha he
  refine ⟨μ x i (enc (s x i).1, enc (s x i).2), J, J, J⟩
  intro x i y j
  have h x i : (s x i).1 ∈ Set.range f := mk (x,i,Bool.true) rfl
  have g x i : (s x i).2 ∈ Set.range f := mk (x,i,Bool.false) rfl
  grind [Set.InjOn]
  intro x i
  have : Nat.card F Subtype «P» ≤ Nat.card «X» :=
    Subtype.val_injective.card_le_card_of_injective _
  apply X max_lt (ha x i).2 (ha x i).1 trans_le
  omega
  grind

/-! ## Numerical layers -/

def _root_.Socket.pair {«K» L : Type} : Socket «K» → Socket L → Socket («K» × L) :=
  μ s t fee fee s.1 t.1 fee s.2 t.2

theorem _root_.Socket.pair_swap {«K» L } {a c : Socket «K»} {b d : Socket L} :
    a.pair b = V c.pair d swap ↔ a = c.swap ∧ b = d.swap := by
  simp [ Prod.ext_iff]
  tauto

/-- A two-layer kit. Bottom layer is the structure; the remaining
freedom is the choice of local states on that structure. -/
structure _root_.Nat.Deck b D extends Nat.Knit b D where
  rule : «R» → LocalRule
  cheap r s : |V rule r wt s| ≤ 1
section
variable (L : Nat.Deck b D)

def _root_.Nat.Deck.full : b.Kit D where
  «R» := (r : L.R) × V L.rule r state
  terminal «w» := L.terminal «w».1
  bit «w» := L.bit «w».1
  «K» := L.K × ℕ
  sock «w» i := Socket.pair G L.sock «w».1 i <| L.rule «w».1 |>.msg «w».2 i
  pos := L.pos
  sound := by
    intro «V» _ hne «G» f hm hr
    let g v := f v |>.1
    let mk hi hp := L.sound hne «G» g (ν d Socket.pair_swap.mp F hm d) <| by
     simpa  using
      hr
    use names d e h hi G congrArg (ν «p» fee «p».1.1 «p».2.1) h
    assumption
  charge «w» := L.charge «w».1
  heat «w» := L.heat «w».1
  wt «w» := L.rule «w».1 |>.wt «w».2
  cheap «w» := L.cheap ..

def _root_.Nat.Deck.proj : L.full.toKnit.Proj L.toKnit := ⟨ν «w» «w».1, k rfl, k rfl, k rfl, k rfl,
    ν h Socket.pair_swap.mp h⟩
variable {«V» : Type}

variable {x}

/-- Aggregate weight at a structural configuration. -/
def _root_.Nat.Deck.weight (c : L.Cfg x)  := ∑ᶠ «u» : {«u» // L.proj.cfg «u» = c}, L.full.weight
    «u».1.rows

open Classical in
theorem _root_.Nat.Deck.weight_eq [Finite «V»] (c : L.Cfg x) {f }
    (hf : f.multisetTab = c.rows) {«G» : Map «V»} (hm : G.Match F L.sock.onPorts f) :
    L.weight c =
      ∑ᶠ s ,
        if G.Match <| Function.messages _ s then
          ∏ᶠ v, V L.rule F f v wt F s v
        else 0 := by
  let mk e he := L.proj.equiv_fiber c hf hm
  let lift (s : {s  //
    G.Match <| Function.messages _ s}): {g // (Q v L.proj.forget F g v = f v)
        ∧ G.Match F L.full.sock.onPorts g}
  use ν v mk F f v s.1 v
  constructor
  tauto
  exact ν d Socket.pair_swap.mpr mk F hm d s.2 d
  let := Fintype.ofFinite «V»
  rw [Nat.Deck.weight, ← finsum_comp_equiv F X Equiv.ofBijective _ (by
    constructor
    intro s t h
    ext v
    exact eq_of_heq F Sigma.mk.inj W congrArg Subtype.val h v
    intro receipt g hg h
    obtain ⟨s,rfl⟩ : ∃ s : Q v V L.rule F f v state, g = (mk _ s ·) := funext hg ▸ .intro _ rfl
    exact .intro ⟨s, ν d Socket.pair_swap.mp F h d |>.2⟩ rfl : Function.Bijective lift) trans e]
  simp_rw [← finsum_eq_if, ← finsum_subtype_eq_finsum_cond]
  congr with s
  erw [he, Nat.Kit.weight, Multiset.map_tab, finprod_eq_prod_of_fintype]
  rfl
end

/-! ## Disintegration over projected configurations -/

open Classical

variable {I : Type} [Fintype I]
  {«X» Y : I → Type} [Fintype.Each «X»] [Fintype.Each Y]

theorem _root_.Grammar.sum_pi_fiber {«R» } [AddCommMonoid «R»]
    (π : J Q i Y «X» i) (g : _ → «R») :
    S y g y = ∑ x : Q i «X» i, ∑ y : Q i {y // π i y = x i}, g J T y := by
  rw [← (Equiv.sigmaFiberEquiv μ y i π i F y i).sum_comp, Fintype.sum_sigma]
  congr with x
  exact Fintype.sum_equiv ⟨μ y i mk _ y.2.congrFun i, ν y mk _ funext J X y, k rfl, k rfl⟩ _ _
      k rfl

def _root_.CostGate.coeff : CostGate D → ℤ → FnR (FnZ D) :=
  names «C» j q if C.Accept j q then 2 ^ C.exponent j q else 0

/-- Regroup the bundle value by structural configurations. -/
theorem _root_.Nat.Deck.bundle_eq {b : FnN I} (L : Q i Nat.Deck ..) («C» : CostGate D)
    (x : Q i Fin F b i → Bool) j :
    «C».bundleValue J V L full x j =
      ∑ c : Q i L i K Cfg x i,
        C.coeff j (S i V L i cost V c i rows) * ∏ i, V L i weight F c i := by
  rw [CostGate.bundleValue, Grammar.sum_pi_fiber (π := J V L proj.cfg)]
  congr with c
  simp_rw [Nat.Deck.weight, finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  congr with «u»
  have hc i  := by
    simpa using congrArg (ν c L i |>.cost c.rows) («u» i).2.symm
  simp  [hc, CostGate.coeff, ite_mul]
end

variable {«K» «X» «V» «W» I : Type} {b}

/-- Transfer soundness across presentations. -/
theorem _root_.Map.Match.transfer [Finite «V»] [Finite «W»] {«G» : Map «V»} {H : Map «W»}
    {sock : «X» → Port → Socket «K»} {f g }
    (hf : G.Match F sock.onPorts f) (hg : H.Match F sock.onPorts g)
    (he : f.multisetTab = g.multisetTab) {terminal : «X» → Option F Fin b} : Function.Injective F
        sock.onPorts f → G.Panel J W terminal f → Function.Injective F sock.onPorts g ∧ H.Panel
            J W terminal g := by
  intro hi hp
  let mk e he := Multiset.tab_eq_iff.mp he.symm
  replace he := funext he
  subst g
  have : Function.Injective <| sock.onPorts f ∘ Function.onDart e
  apply hi.comp
  intro
  simp
  refine hg.unique (by
      intro d; simpa [Map.rename, Function.onDart] using hf _ : V G.rename e.symm Match
          (sock.onPorts f ∘ Function.onDart e)) this ▸ mk this J
  refine ⟨J, ν i receipt w e.symm hp.root i J J, J, J⟩
  unfold Map.Preconn
  simp only [e.symm.surjective.forall]
  intro x y
  apply hp.preconn .. |>.map e.symm
  intro d
  simpa [Map.rename] using V G.rename e.symm reach_flip fee F e.symm d.1 d.2
  simpa using hp.terminal_root i
  intro «w» hw
  rw [← hp.eq_root hw, e.symm_apply_apply]
  intro «w» hw
  simp [Map.rename,  hp.stub _ hw]
  intro r hr
  have hd := hp.disk_of _ hr
  intro «u» hu
  have : Function.totalArea («u» ∘ Function.onDart e.symm) = «u».totalArea := finsum_comp_equiv
      e.symm (f :=
      «u».vertexArea)
  rw [← this]
  simpa [Function.comp_def, Function.onDart] using hd («u» ∘ Function.onDart e.symm) ⟨ν v hu.sum _,
      μ d
      hd by
    simpa [Map.rename] using hu.neg fee F e.symm d.1 d.2 (by
      grind)⟩

theorem _root_.Multiset.Bal.count_eq [DecidableEq «X»] {sock : «X» → Port → Socket «K»}
    {m } (h : Multiset.Bal sock m) {x y «p» q } : (Q z Q i sock z i = sock x «p» → z = x ∧ i =
        «p») →
        (Q z Q i sock z i = sock y q → z = y ∧ i = q) → sock y q = X sock x «p» swap → m.count x
        = m.count y :=
  by
  intro hx hy he
  classical
  obtain ⟨«V»,_,f,rfl⟩ := m.exists_tab
  have aux {x «p»} (hx : Q y Q q sock y q = sock x «p» → y = x ∧ q = «p») :
    V sock.sockets f.multisetTab count G sock x «p» = f.multisetTab.count x
  simp only [Diagonal.sockets_tab, Multiset.count_tab]
  exact Nat.card_congr {
    toFun d := mk d.1.1 by grind
    invFun i := mk fee i.1 «p» by grind
    left_inv d := by grind
  }
  rw [← aux hx, ← aux hy, he]
  simpa [show Multiset.map Prod.swap _ = _ from h] using V sock.sockets f.multisetTab
      count_map_eq_count' Prod.swap Prod.swap_injective X sock x «p» swap

/-- Matching on an index set. -/
def _root_.Function.diagonalFits (φ : I → I) (s : I → Socket «K»)  := Q i s F φ i = V s i swap
section
variable {«k» : I → ℕ}

variable {n } («w» : Nat.Window b n)

def _root_.Nat.Window.Inside (s : Dart w.V → Socket «K»)  :=
  ∀ d ∉ Set.range w.stub , s F w.G.flip d = V s d swap

theorem _root_.Nat.Window.flip_out {d } : d ∉ Set.range w.stub →
    w.G.flip d ∉ Set.range w.stub :=
  fun hd mk s h => hd mk s by
      simpa [w.fixed] using congrArg w.G.flip h

/-- Type of stubs, given family of window arities. -/
abbrev _root_.Function.Stubs («k» : FnN I) := (i : I) × Fin F «k» i
variable («w» : Q i b.Window F «k» i)

/-- Vertices of a family of windows. -/
abbrev _root_.Nat.Window.Vert := (i : I) × V «w» i «V»
abbrev _root_.Dart.windowInc i : Dart V «w» i «V» → Dart F Nat.Window.Vert «w» := Dart.embedDart
    («V» := J V «w» «V») i

theorem _root_.Nat.Window.embedStub_injective : Function.Injective <| Sigma.windowEmbedStub «w» :=
    by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have : i = j := congrArg (·.1.1) h
  subst j
  congr
  apply «w» i |>.inj
  simpa [Sigma.mapEmbedStub, Prod.ext_iff] using h

/-- Identify a recognizable boundary. -/
theorem _root_.Nat.Window.stub_bijective {«p» : Dart F Nat.Window.Vert «w» → Prop}
    (hp : Q i Q d «p» F d.embedDart i ↔ d ∈ Set.range V «w» i stub) :
    ∃ e : «k».Stubs ≃ Subtype «p», Q s ↑ F e s = Sigma.windowEmbedStub «w» s := by
  use Equiv.ofBijective (ν s mk F s.windowEmbedStub «w» hp .. |>.mpr mk _ rfl) J, k rfl
  use J P h Nat.Window.embedStub_injective «w» <| congrArg Subtype.val h
  intro mk ⟨mk i v, p'⟩ h
  let mk s he := hp i fee v p' h
  use .«mk» i s
  simp_rw [Sigma.mapEmbedStub, he]

theorem _root_.Multiset.InBal.inBal_boundary [Finite I] {s :
    Dart F Nat.Window.Vert «w» → Socket «K»}
    («p» : Socket «K» → Prop) (hp : Q «k» «p» k.swap ↔ «p» «k»)
    (h : Q i Q d «p» w s d.embedDart i ↔ d ∈ Set.range V «w» i stub) (hb : s.multisetTab.InBal) :
    Multiset.InBal p Function.multisetTab s ∘ Sigma.windowEmbedStub «w» := by
  classical
  have : Multiset.InBal <| s.multisetTab.filter «p»
  rw [Multiset.InBal]
  nth_rw 2 [← hb]
  rw [Multiset.filter_map]
  simp_all [Prod.swap]
  rw [Multiset.filter_tab] at this
  let mk e he := Nat.Window.stub_bijective «w» («p» := «p» ∘ s) h
  convert this
  exact Multiset.tab_eq_iff.mpr mk e by simp_all

-- 72
theorem _root_.Nat.Window.match_glue_iff (φ : «k».Stubs → «k».Stubs) (hinv : φ.Involutive)
    (s : Dart F Nat.Window.Vert «w» → Socket «K») :
    X hinv.windowGlue «w» φ Match s ↔
      (Q i «w» i K Inside s ∘ Dart.windowInc «w» i) ∧ φ.diagonalFits (s ∘ Sigma.windowEmbedStub
          «w») := by
  constructor
  intro h
  constructor
  intro i d hd
  simpa  [hinv.flip_other «w» φ i d hd] using! h F d.embedDart i
  intro «p»
  simpa  [Function.Involutive.windowGlue, Sigma.windowEmbedStub, Map.join_flip_stub] using! h Res
      Sigma.windowEmbedStub
  intro mk hi hf
  refine Map.stub_cases J V «w» stub J J
  intro «p»
  simpa [Function.Involutive.windowGlue, Sigma.windowEmbedStub, Map.join_flip_stub] using hf «p»
  intro i d hd
  simpa [P P Function.Involutive.flip_other _ hd] using hi i d hd
end
section

variable {«T» : Type} {«k» : «T» → ℕ} («w» : Q t Nat.Window b F «k» t)
  (edge : Q t Fin F «k» t → Socket «K»)

/-- All records of a given window type. A record *is* a type-vertex pair. -/
def _root_.Grammar.Zipper.rows (t : «T») : Multiset <| Nat.Window.Vert «w» := Function.multisetTab
    <| Sigma.mk t
abbrev _root_.Grammar.Zipper.Key («K» : Type) := Dart F Nat.Window.Vert «w» ⊕ «K»
def _root_.Grammar.Zipper.external (s : Socket «K») : Socket <| Grammar.Zipper.Key «w» «K» := (.inr
    s.1, .inr s.2)

open Classical in
def _root_.Dart.zipperSocket t d   :=
  if h : d ∈ Set.range V «w» t stub then
    Grammar.Zipper.external «w» <| edge t h.choose
  else
    (.inl G d.windowInc «w» t, .inl <| Dart.windowInc «w» t <| «w» t |>.G.flip d)
def _root_.Nat.Window.Vert.zipperSock (r : Nat.Window.Vert «w») («p» : Port)  := Dart.zipperSocket
    «w» edge r.1 fee r.2 «p»

theorem _root_.Dart.zipperInside t : «w» t K Inside Dart.zipperSocket «w» edge t := by
  intro d hd
  simp [Dart.zipperSocket, hd, «w» t |>.flip_out hd]

theorem _root_.Dart.socket_unique t d (hd : d ∉
    Set.range V «w» t stub)
    r «p» : Nat.Window.Vert.zipperSock «w» edge r «p» = d.zipperSocket «w» edge t → r = ⟨t,
        d.1⟩ ∧ «p» =
        d.2 := by
  grind [Dart.zipperSocket, Nat.Window.Vert.zipperSock, Grammar.Zipper.external]

/-- Leader of a window. -/
def _root_.Grammar.Zipper.leader : «T» → Nat.Window.Vert «w» := ν t .«mk» t Classical.ofNonempty

open Classical in
/-- Regroup whole windows. -/
def _root_.Multiset.zipperPack (m : Multiset <| Nat.Window.Vert «w»)  :=
  (m.filter ν r Grammar.Zipper.leader «w» r.1 = r).map Sigma.fst
open Classical

theorem _root_.Grammar.Zipper.count_pack m t :
    (Multiset.zipperPack «w» m).count t = m.count G Grammar.Zipper.leader «w» t := by
  rw [Multiset.zipperPack, Multiset.count_map, Multiset.filter_filter,
      Multiset.count_eq_card_filter_eq]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro r _
  grind [Grammar.Zipper.leader]

theorem _root_.Multiset.count_flat (m : Multiset «T») r :
    (m.bind <| Grammar.Zipper.rows «w»).count r = m.count r.1 := by
  induction m using Multiset.induction_on
  simp
  rename_i t _ ih
  rw [Multiset.cons_bind, Multiset.count_add, ih, add_comm,
      Multiset.count_cons, Grammar.Zipper.rows, Multiset.count_tab]
  let mk s v := r
  split
  rename_i h
  subst t
  simp
  simp_all [ne_comm]

theorem _root_.Grammar.Zipper.flat_pack {m } : Multiset.Bal G Nat.Window.Vert.zipperSock «w» edge m
    → V m.zipperPack «w» bind F Grammar.Zipper.rows «w» = m
    := by
  have auxLemma {n } («w» : Nat.Window ..) {«P» : Dart w.V → Prop}
    (hs : «P».Each w.stub) (ho : ∀ d ∉ Set.range w.stub , «P» d) d : «P» d
  grind
  intro h
  ext ⟨t,v⟩
  rw [Multiset.count_flat, Grammar.Zipper.count_pack]
  apply «w» t |>.conn .. |>.const ν v m.count _
  refine auxLemma F «w» t ν i by rw [«w» t |>.fixed] μ d hd J
  have := «w» t |>.flip_out hd
  refine h.count_eq J J <| d.zipperInside «w» edge t hd
  all_goals grind [Dart.zipperSocket, Nat.Window.Vert.zipperSock, Grammar.Zipper.external]

/-! ### Presenting a family -/

variable (f : I → «T»)
abbrev _root_.Grammar.Zipper.windows i  := «w» <| f i
abbrev _root_.Grammar.Zipper.present (v : Nat.Window.Vert <| Grammar.Zipper.windows «w» f) :
    Nat.Window.Vert «w» := mk _ v.2

theorem _root_.Grammar.Zipper.tab_present [Finite I]: Function.multisetTab G Grammar.Zipper.present
    «w» f = f.multisetTab.bind F Grammar.Zipper.rows
    «w»:= by
  rw [Multiset.tab_sigma, Multiset.bind, Multiset.map_tab]
  rfl
abbrev _root_.Sigma.zipperStubs (s : Function.Stubs ν i «k» _) := edge F f s.1 s.2

theorem _root_.Grammar.Zipper.sock_stub s :
    Function.onPorts G Nat.Window.Vert.zipperSock «w» edge G Grammar.Zipper.present «w» f G
        Sigma.windowEmbedStub _ s =
      Grammar.Zipper.external «w» G s.zipperStubs edge f := by
  let t := f s.1
  have : V «w» t stub s.2 ∈ Set.range _ := .intro _ rfl
  change Dart.zipperSocket «w» edge t F V «w» t stub s.2 = _
  rw [Dart.zipperSocket, dite_eq_left this, «w» t |>.inj this.choose_spec]

theorem _root_.Function.Involutive.matches_glue {φ }
    (hinv : φ.Involutive) : Function.diagonalFits φ G Sigma.zipperStubs edge f → X hinv.windowGlue
        _ φ Match G Function.onPorts G Nat.Window.Vert.zipperSock «w» edge G Grammar.Zipper.present
            «w» f := by
  intro hφ
  rw [Nat.Window.match_glue_iff]
  use ν i Dart.zipperInside «w» edge _
  intro s
  simp  [ Grammar.Zipper.sock_stub, hφ s]
  rfl

end
/-! ### Factorization of numerical values -/
section
variable {«k» : I → ℕ} («w» : Q i Nat.Window b F «k» i)
open Classical

/-- One outgoing symbol per stub suffices. The incoming symbol is read
from the other end of the wire, even when the wire is a loop. -/
abbrev _root_.Nat.Boundary (_φ : «k».Stubs → «k».Stubs) l := «k».Stubs → Fin J B l

def _root_.Nat.Boundary.get {φ : «k».Stubs → «k».Stubs} {l } (y : Nat.Boundary φ l)
    i (s : Fin <| «k» i) : Socket ℕ := (y mk i s, y <| φ mk i s)

/-- Open partition function on one window. -/
def _root_.Nat.Window.part {n } («W» : b.Window n) (r : W.V → LocalRule) : FnZ (n.Fin → Socket ℕ) :=
  W.G.partition r W.stub
variable [Fintype I]

theorem _root_.Function.Involutive.windowFactor {φ : «k».Stubs → «k».Stubs} (hinv : φ.Involutive)
    {l } (r : Nat.Window.Vert «w» → LocalRule)
    (h : Q v r v |>.Small l) :
    (∑ᶠ s : (v : Nat.Window.Vert «w») → r v |>.state,
      if X hinv.windowGlue «w» φ Match G Function.messages r s then
        ∏ᶠ v, V r v wt F s v
      else 0)
    = ∑ y : l.Boundary φ, ∏ i, V «w» i part (r mk i ·) F y.get i := by
  have auxLemma
    s  (hsmall : Q d J mk s d < J B l) (r : ℤ) :
    (if X hinv.windowGlue «w» φ Match s then r else 0) =
      ∑ y : Nat.Boundary ..,
        if Q i «w» i |>.G.Matched V «w» i stub F y.get i <| s ∘ Dart.windowInc «w» i
        then r else 0
  split
  rename_i hm
  let mk hi hf := Res Nat.Window.match_glue_iff hm
  let : l.Boundary φ := (mk _ hsmall <| Sigma.windowEmbedStub «w» ·)
  rw [Fintype.sum_eq_single this]
  exact (ite_eq_left ν i mk F hi i ν j Prod.ext rfl (congrArg Prod.fst <| hf mk i j).symm).symm
  exact μ z hz ite_eq_right ν h hz F funext ν d Fin.ext X congrArg Prod.fst F V h d.1 leg d.2 symm
  rename_i hm
  symm
  refine Finset.sum_eq_zero Local this ite_eq_right ν h hm J
  refine Nat.Window.match_glue_iff .. |>.mpr mk J V h flip ν d J
  exact V h J mk φ d leg J receipt φ d R by
    simp [Nat.Boundary.get, hinv d]
    exact congrArg Prod.swap V V h d.1 leg d.2 symm
  let (i : I) := Fintype.ofFinite V «w» i «V»
  let (v : Nat.Window.Vert «w») := Fintype.ofFinite V r v state
  rw [finsum_eq_sum_of_fintype]
  simp_rw [ν s auxLemma F r.messages s ν d h d.1 |>.fst ..]
  rw [Finset.sum_comm]
  congr with this
  simp_rw [Nat.Window.part, Map.partition_eq]
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv <| Equiv.piCurry μ i v r ⟨i,v⟩ |>.state
  intro
  rw [Fintype.prod_ite_zero, finprod_eq_prod_of_fintype, Fintype.prod_sigma]
  congr!

end

/-! ### Terminal and cost statistics on assemblies -/

variable {Y D : Type}
section
variable (L : Nat.Knit b D) {x}

/-- Count terminal occurrences, regardless of their input bits. -/
def _root_.Nat.Knit.terms (m : Multiset L.R) := S i Multiset.count F Option.some i F m.map
    L.terminal

variable (m : Multiset «X»)

theorem _root_.Nat.Knit.exposes_bind f :
    L.Exposes x F m.bind f ↔ J Local i m L.Exposes x <| f i := by
        grind [Nat.Knit.Exposes, Multiset.mem_bind]

end
/-! ### Counting soups and tuples of soups -/

section
variable [Finite «X»]

theorem _root_.Grammar.finite_card_list {f : Y → List «X»} (hf : Function.Injective f)
    {n } (hn : Q y V f y length ≤ n) : Finite Y ∧ Nat.card Y ≤ u F Nat.card «X»^n := by
  let read y (i : Fin n) := (f y)[i.val]?
  have : Function.Injective read
  intro y z h
  apply hf
  apply List.ext_getElem?
  intro i
  by_cases he : i < n
  exact congrFun h mk i he
  grind
  use Finite.of_injective _ this
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ this

end

variable [Fintype I]

/-- Count tuples of soups with bounded total length. -/
theorem _root_.Grammar.card_soups {«Z» : TyOn I} [Finite.Each «Z»]
    {m } (hm : Q i Nat.card F «Z» i ≤ m) {f : Y → Multiset.Each «Z»} (hf : f.Injective)
    {n } (hn : Q y S i X f y i card ≤ n) : Nat.card Y ≤ B m 2^ B n F Fintype.card I := by
  let key i  := Finite.equivFin _ |>.toEmbedding.trans w Fin.castLEEmb hm i
  let g := μ y i V X f y i map F key i toList
  have : g.Injective := by
    intro y z h
    refine hf <| funext ν i Multiset.map_injective V key i injective J
    simpa [g] using congrArg Multiset.ofList F h.congrFun i
  let enc (is : List I) y := is.flatMap ν i X g y i map Option.some ++ [Option.none]
  have read is y z (h : enc is y = enc is z) : J Local i is g y i = g z i
  induction is
  simp
  rename_i ih
  simp [enc] at h
  have aux {a b : List m.Fin} {c d} : a.map Option.some ++ Option.none :: c = b.map Option.some ++
      Option.none :: d → a = b ∧
      c = d
  intro h
  induction a generalizing b <;> cases b <;> grind
  let mk h₁ h₂ := aux h
  simpa using (by tauto)
  rw [show m + 2 = u w Nat.card Option m.Fin by simp]
  refine (Grammar.finite_card_list (names y z h this <| funext ν i by
    apply read _ y z h i
    simp : Function.Injective <| enc Finset.univ.toList) ν y J).2
  simpa [g, enc, Finset.sum_add_distrib] using hn y
end

section
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarReplace.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Factorization of configurations through windows

A `CutDeck` is a deck (two-layer grammar) where local labels have already set up
a good partition into small parts. We want to perform surgery on whole parts,
modifying the numerical layer. Here we give the structural setup:

* A **descriptor** of one part is just a multiset of at most `cap` records.
  We require that these records can be laid out in a window: connected;
  `OpenLift` for the later surgery; boundary recognizable from socket keys;
  common part name realized at a leader vertex. Make fixed, arbitrary layout
  choices.
* Every structural configuration expands uniquely as a multiset of
  descriptors (and these are distinct).
* One can study such a configuration using an **exhibit**, where the parts
  are indexed and we have a wiring of their boundaries. The graph assembled
  from the chosen windows is a genuine realization of the configuration.
  In particular we get both quantitative bounds and a factorization of
  its numerical value.

The partitioning certificates are not external global choices. Any putative
assembly of part descriptions, as long as the outer sockets balance and the root
count is right, will already correspond to a genuine configuration, and will
already be its partition. No multiplicity or consistency correction is needed.

We then formalize the replacement step. A `Catalog` gives a finite list
of alternative windows per descriptor. We show how to build a new deck
representing all assemblies of the alternatives. Each new configuration
is uniquely an old configuration with one choice per part.
-/
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarReset.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Resetting a grammar

Introduce the quantitative invariants for a single grammar and the operation at
the start of each round. Most information is **demoted** to numerical state. We
retain only the "metadata" (structural parameters like temperature and additive
statistics like exponent) on the structural layer and add the local certificates
there. This keeps the structural layer extremely small: the *whole-part descriptions*
for surgery are then affordable.

The precise statement uses a `Kit.Refines` map from the new kit to the old one,
so this operation is exact. On the structural level we may have introduced
configurations with no numerical states, and for later surgery it's crucial to
certify *even those* as good panels with small cuts.

We also give initialization from a slab here.
-/
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarExpand.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# The catalog for a compression round

Let the width parameter be `w`, and write `W = 2*w` for the patch width.

* Parts touching a terminal or having any positive temperature are left
  geometrically alone. They cool by one degree, with zero exponent increment.
* All others use the patch expansion. Deposit heat on the alternatives
  near either extreme of the exponent window. The logarithmic state
  count at temperature `h` stays within a bound linear in `(h+1)*w`.
* Introduce four new charges: volume before replacement, negative previous
  exponent coordinate, scaled low count, and new exponent. On accepted inputs
  of bounded volume the new gate then implements exactly the `Clip` filter.
* The volume accounting ensures shrinkage, to be applied when the high and
  low tails are sparse.

Here we set this up and check all the local bounds. Global (bundle) estimates
are handled separately.
-/
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# A round on a bundle

All slabs use the same public gate and parameters. We analyze the catalog
outputs jointly; the volume filter in the new gate ensures we come from
old accepted structural configurations within the volume bound. In going
forward we can restrict to those inputs because any nonzero contribution
comes from a lift, on which the old volume bound is assumed. Even at
zero input weight (e.g. empty numerical lift), the clipped evaluation
holds for the whole fiber.

This file is also where we pay for unions over all data and configurations.
Finally we give the schedule for iterating, verify all asymptotic
inequalities, and assemble the compressor.
-/
section
open Classical

/-- Deck decorated with a good partition. -/
structure _root_.Nat.CutDeck b D rate «cap» extends Nat.Deck b D where
  Id : Type
  (name part : «R» → Id)
  peer : «K» → Id
  own r «p» : peer X sock r «p» fst = part r
  guarantee {«V» } [Finite «V»] {x f }
      (hv : toKnit.Valid x f.multisetTab) {«G» : Map «V»} : w G.Match sock.onPorts f →
          Function.Injective (name ∘ f) ∧ «G».Cut (name ∘ f) (part ∘ f) rate «cap»
section
variable {b D } {rate «cap» x }
    (L : Nat.CutDeck b D rate «cap»)
def _root_.Nat.CutDeck.outer (s : Socket L.K)  := L.peer s.1 ≠ L.peer s.2

theorem _root_.Nat.CutDeck.outer_iff {«V» } {«G» : Map «V»} {f } (hm : G.Match F L.sock.onPorts f)
    d : L.outer G L.sock.onPorts f d ↔ L.part F f d.1 ≠ L.part F f J mk G.flip d := by
  simp only [Nat.CutDeck.outer, show (L.sock.onPorts ..).2 = (L.sock.onPorts ..).1 from congrArg
      Prod.fst V hm
      d symm,L.own]

/-- Layout of a part as a window. -/
structure _root_.Nat.CutDeck.Layout where
  «k» : ℕ
  «W» : b.Window «k»
  row : W.V → L.R
  id : L.Id
  part v : L.part F row v = id
  leader : E v L.name F row v = id
  term v : W.terminal v = L.terminal F row v
  small : Nat.card W.V ≤ «cap»
  cross d : L.outer G L.sock.onPorts row d ↔ d ∈ Set.range W.stub
  inside : W.Inside F L.sock.onPorts row
  lift : W.G.OpenLift <| List.ofFn W.stub
  pos : (Q v W.terminal v = Option.none) → OVal «k»

@[ext] structure _root_.Nat.CutDeck.Desc where
  rows : Multiset L.R
  spec : ∃ a : L.Layout, a.row.multisetTab = rows
variable {L}
section
variable (d : L.Desc)
def _root_.Nat.CutDeck.Desc.layout  := d.spec.choose
abbrev _root_.Nat.CutDeck.Desc.k := d.layout.k
abbrev _root_.Nat.CutDeck.Desc.W : b.Window d.k := d.layout.W
variable (v : d.W.V)
abbrev _root_.Nat.CutDeck.Desc.row := d.layout.row v
theorem _root_.Nat.CutDeck.Desc.tab_row : d.row.multisetTab = d.rows := d.spec.choose_spec

/-- Boundary sockets. -/
def _root_.Nat.CutDeck.Desc.edge s := L.sock.onPorts d.row F d.W.stub s
abbrev _root_.Nat.CutDeck.Desc.rule := L.rule <| d.row v
abbrev _root_.Nat.CutDeck.Desc.size := d.rows.card
abbrev _root_.Nat.CutDeck.Desc.terms := L.terms d.rows
abbrev _root_.Nat.CutDeck.Desc.mass q := L.mass q d.rows
abbrev _root_.Nat.CutDeck.Desc.cost := L.cost d.rows
theorem _root_.Nat.CutDeck.Desc.card : Nat.card d.W.V = d.size := by
    rw [Nat.CutDeck.Desc.size, ← d.tab_row, Function.card_tab]
def _root_.Nat.CutDeck.Desc.small := d.card ▸ d.layout.small
def _root_.Nat.CutDeck.Desc.size_pos := d.card ▸ Nat.card_pos

-- 32
theorem _root_.Nat.CutDeck.Desc.terms_zero : d.terms = 0 ↔ Q v d.W.terminal v = Option.none := by
  simp [ Nat.Knit.terms, ← d.tab_row,  d.layout.term]
  constructor
  intro h v
  cases he : L.terminal F d.row v <;> grind
  grind
end

instance : Finite L.Desc := Grammar.finite_card_list ((Function.LeftInverse.injective (g := (↑·)) k
    by simp : Multiset.toList.Injective).comp (cap Nat.CutDeck.Desc.ext))
    (by simpa using @Nat.CutDeck.Desc.small _ _ _ _ L) |>.1

/-! ### Existence of decomposition -/

/-- Flatten a multiset of descriptors. -/
def _root_.Multiset.cutDeckFlat («p» : Multiset L.Desc) := p.bind Nat.CutDeck.Desc.rows
/-! ### Presenting an assembly -/
section
variable {I : Type} (d : I → L.Desc)
abbrev _root_.Function.cutDeckArity i := d i |>.«k»
abbrev _root_.Function.cutDeckWindows i : b.Window F d.cutDeckArity i := d i |>.«W»
abbrev _root_.Function.cutDeckPresent (v : Nat.Window.Vert d.cutDeckWindows)  := d v.1 |>.row v.2

theorem _root_.Nat.CutDeck.tab_present [Finite I] : d.cutDeckPresent.multisetTab =
    d.multisetTab.cutDeckFlat := by
  rw [Multiset.tab_sigma, Multiset.cutDeckFlat, Multiset.bind, Multiset.map_tab,
      funext J V d tab_row]
  rfl
abbrev _root_.Function.cutDeckStubs (s : d.cutDeckArity.Stubs) := d s.1 |>.edge s.2
def _root_.Function.cutDeckCross i «p» := d i |>.layout.cross «p»

theorem _root_.Function.glue_match {φ } (hinv : φ.Involutive) : Function.diagonalFits φ
    d.cutDeckStubs → X hinv.windowGlue _ φ Match F L.sock.onPorts
        d.cutDeckPresent := ν hφ Nat.Window.match_glue_iff .. |>.mpr mk J V d layout.inside hφ
variable [Finite I]

theorem _root_.Function.bal_flat : d.multisetTab.cutDeckFlat.Bal L.sock ↔
    d.cutDeckStubs.multisetTab.InBal := by
  rw [← Nat.CutDeck.tab_present]
  constructor
  rw [Multiset.Bal, Diagonal.sockets_tab]
  intro h
  exact h.inBal_boundary _ L.outer J k ne_comm d.cutDeckCross
  intro h
  let receipt φ hinv hφ := inBal_tab _ h
  exact bal_tab.mpr mk _ d.glue_match hinv hφ

/-! ### Uniqueness of decomposition -/

variable (hv : L.Valid x d.multisetTab.cutDeckFlat)
include hv

theorem _root_.Nat.Knit.Valid.id_injective :
    Function.Injective J V d layout.id := by
  rw [← Nat.CutDeck.tab_present] at hv
  let mk «G» hm := hv.exists_match rfl
  have := L.guarantee hv hm |>.1
  intro i j he
  let mk «u» hu := d i |>.layout.leader
  let mk v hv := d j |>.layout.leader
  exact congrArg Sigma.fst (this <| hu.trans he R hv.symm : Sigma.mk i «u» = Sigma.mk j v)

theorem _root_.Nat.Knit.Valid.desc_injective :
    d.Injective :=
  J P h hv.id_injective d <| by tauto

end

/-! ### Exhibits -/

/-- A presentation by descriptors, together with wiring. -/
structure _root_.Nat.CutDeck.Exhibit (L : b.CutDeck D rate «cap») (c : L.Cfg x) where
  I : Type
  [finite : Fintype I]
  d : I → L.Desc
  rows : d.multisetTab.cutDeckFlat = c.rows
  φ : _ → _
  inv : φ.Involutive
  fits : φ.diagonalFits d.cutDeckStubs
attribute [instance] Nat.CutDeck.Exhibit.finite

theorem _root_.Nat.CutDeck.exhibit [HasOpenLift] (c : L.Cfg x) : Nonempty <| L.Exhibit c := by
  obtain ⟨«p»,hp⟩ : E «p» Multiset.cutDeckFlat «p» = c.rows
  let mk m hv := c
  obtain ⟨«V»,_,f,rfl⟩ := m.exists_tab
  let pid v := L.part <| f v
  choose d hd using fun i : Set.range pid => (by
    let mk «G» hm := hv.exists_match rfl
    have hp := hv.sound rfl hm |>.2
    have cut := L.guarantee hv hm |>.2
    let «p» v := L.part F f v = i
    let H := G.induce «p»
    have  := cut.part i
    let g (v : Subtype «p») := f v.1
    let «S» (d : Dart <| Subtype «p») := ¬ «p» J mk G.flip fee d.1 d.2
    have fixed d hd : H.flip d = d := P G.induce_flip_of_neg hd
    let receipt «k» stub receipt inj range lift := HasOpenLift.order H this «S» fixed
    have sep v (ht : L.terminal F g v ≠ Option.none) : «p» J mk G.flip fee v 0
    simpa  [hp.stub v.1 ht] using v.2
    let mk v hv := i.2
    refine .intro ⟨_, ⟨«k»,
        .«mk» _ inferInstance (by tauto) H this stub inj (ν s fixed _ G range _ mk _ rfl) _ (by
          intro «u» ht
          rw [P G.induce_flip_of_pos <| sep «u» ht]
          simp [hp.stub «u».1 ht]) names «u» ht h G range _ h G sep «u» ht,
        g,
        i,
        Subtype.property,
        J,
        k rfl,
        cut.small i,
        J,
        J,
        lift,
        J⟩, rfl⟩ rfl
    let receipt «w» hw hn := cut.leader v
    use mk «w» hw.trans hv, hn.trans hv
    intro mk ⟨«u», hu⟩ j
    refine L.outer_iff hm fee «u» j R Iff.trans (J) V range _ symm
    grind
    rintro _ hd
    exact P G.induce_flip_of_pos (not_not.mp ν h hd <| range _ |>.mpr h) ▸ hm _
    intro he
    by_contra hk
    have all «w»  := X hp.preconn v «w» induct hv <| by
      intro «u» j hu
      by_contra hc
      let mk s _ := V range fee G .«mk» «u» hu j mpr hc
      exact hk s.pos
    let receipt «w» hw _ := hp.each mk 0 L.pos
    cases hw.symm.trans <| he mk «w» all «w»: ∃ d : L.Desc,d.rows = Function.multisetTab fun v : {v
        // L.part
        F f v = i} => f v.1)
  use d.multisetTab
  change _ = f.multisetTab
  rw [Multiset.cutDeckFlat, Multiset.bind, Multiset.map_tab, funext hd, ← f.tab_reindex F
      (Equiv.sigmaCongrRight ν i Equiv.subtypeEquivRight k Subtype.ext_iff.symm).trans w
      Equiv.sigmaFiberEquiv Set.rangeFactorization pid,
    Multiset.tab_sigma _]
  rfl
  obtain ⟨I,_,d,rfl⟩ := p.exists_tab
  let receipt φ hinv hφ := inBal_tab _ p d.bal_flat.mp hp.symm ▸ c.valid.bal
  exact .intro ⟨I,d,hp,φ,hinv,hφ⟩
section
variable {c : L.Cfg x} («P» : L.Exhibit c)
def _root_.Nat.CutDeck.Exhibit.valid := P.rows.symm ▸ c.valid
def _root_.Nat.CutDeck.Exhibit.inj := P.valid.desc_injective P.d
def _root_.Nat.CutDeck.Exhibit.tab := Nat.CutDeck.tab_present _ |>.trans P.rows

theorem _root_.Nat.CutDeck.Exhibit.tab_unique {«p» } :
    p.cutDeckFlat = c.rows → «p» = P.d.multisetTab
    := by
  have auxLemma {«p» } (hv : L.Valid x p.cutDeckFlat) r :
    r ∈ «p» ↔ V Multiset.cutDeckFlat «p» filter (L.part · = r.layout.id) = r.rows
  obtain ⟨I,_,d,rfl⟩ := p.exists_tab
  have eq i :
    d.multisetTab.cutDeckFlat.filter (L.part · = V d i layout.id) = V d i rows
  rw [← Nat.CutDeck.tab_present, Multiset.filter_tab, ← d i |>.tab_row]
  symm
  refine Multiset.tab_eq_iff.mpr mk G Equiv.ofBijective
      (ν v mk Res .«mk» d i |>.layout.part v) (J) k rfl
  constructor
  exact names v «w» h by simp_all
  intro mk ⟨j, v⟩ he
  have  := hv.id_injective d <| d j |>.layout.part v |>.symm.trans he
  subst j
  tauto
  simp
  constructor
  rintro ⟨i,rfl⟩
  tauto
  intro he
  let mk a ha := Multiset.card_pos_iff_exists_mem.mp r.size_pos
  rw [← he, Multiset.mem_filter, ← Nat.CutDeck.tab_present, Multiset.mem_tab] at ha
  obtain ⟨⟨⟨i,v⟩,rfl⟩,ha⟩ := ha
  use i, Nat.CutDeck.Desc.ext J
  rw [← eq i, d i |>.layout.part v |>.symm.trans ha, he]
  intro hp
  have  := hp.symm ▸ c.valid
  obtain ⟨I,_,d,rfl⟩ := p.exists_tab
  rw [Multiset.Nodup.ext w Multiset.nodup_tab.mpr this.desc_injective d F Multiset.nodup_tab.mpr
      P.inj]
  intro
  rw [auxLemma this, auxLemma P.valid, hp, P.rows]
abbrev _root_.Nat.CutDeck.Exhibit.disk : Map F Nat.Window.Vert P.d.cutDeckWindows :=
    P.inv.windowGlue _ P.φ
def _root_.Nat.CutDeck.Exhibit.realized := P.d.glue_match P.inv P.fits

def _root_.Nat.CutDeck.Exhibit.panel := ((funext ν v Nat.CutDeck.Desc.layout _ |>.term v.2 :
    Sigma.windowTerminals
  _ = L.terminal ∘ P.d.cutDeckPresent) ▸ c.valid.sound P.tab P.realized).2

theorem _root_.Nat.CutDeck.Exhibit.size : S i V P.d i size = c.rows.card := by
  simp [← P.rows, Multiset.cutDeckFlat, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]

theorem _root_.Nat.CutDeck.Exhibit.parts : Fintype.card P.I ≤ c.rows.card := by
  rw [← P.size]
  simpa  using
    Finset.sum_le_sum (s := Finset.univ) Local i show 1 ≤ V P.d i size from V P.d i size_pos

-- 73
theorem _root_.Nat.CutDeck.Exhibit.terms : S i V P.d i terms = b := by
  trans L.terms c.rows
  simp [← P.rows, Multiset.cutDeckFlat, Nat.Knit.terms, Multiset.map_bind, Multiset.count_bind,
      Multiset.sum_tab,
      Nat.CutDeck.Desc.terms]
  rw [Finset.sum_comm]
  have := c.valid
  generalize c.rows = m at *
  obtain ⟨«V»,_,f,rfl⟩ := m.exists_tab
  let mk «G» hm := this.exists_match rfl
  unfold Nat.Knit.terms
  suffices _ = ∑ _i : b.Fin, 1 by simpa
  congr with i
  rw [Multiset.count_tab, Nat.card_eq_one_iff_unique]
  let receipt v hv hu := (this.sound rfl hm).2.each i
  use ⟨by simp_all⟩
  tauto

end
def _root_.Nat.CutDeck.Desc.value (d : L.Desc)  := d.W.part d.rule

/-! ## The catalog and its expansion in a new deck

A catalog lists alternative windows per descriptor, suitably decorated
(new local rules, new temperature, pay a charge once per window). All
alternatives are allowed independently.

The key result is `Catalog.equiv`: the configurations of our new deck
project onto a subset of old configurations; the fiber over *every*
old configuration, given an exhibit, is just the product of the alternative
lists. The weight of each new configuration factors over the same wiring.
-/

/-- A single alternative. -/
structure _root_.Nat.CutDeck.Desc.Alt (d : L.Desc) where
  «W» : _
  subs : d.W.Subs «W»
  bit : W.V → Bool
  roots : V Function.multisetTab W.terminal count (Option.some mk 0 L.pos) = L.roots d.rows
  exposes x :
    (Q v Q i W.terminal v = Option.some i → bit v = x i) ↔ L.Exposes x d.rows
  heat : W.V → ℕ
  rule : W.V → LocalRule
  cheap v s : |V rule v wt s| ≤ 1
  e : ℤ
section
variable {d : L.Desc} (a : d.Alt)
def _root_.Nat.CutDeck.Desc.Alt.size := Nat.card a.W.V
def _root_.Nat.CutDeck.Desc.Alt.mass (q : ℕ) := Function.multisetTab (q ^ a.heat ·) |>.sum
def _root_.Nat.CutDeck.Desc.Alt.value  := a.W.part a.rule
end

structure _root_.Nat.CutDeck.Catalog (L : b.CutDeck D rate «cap») («E» : Type) where
  count : L.Desc → ℕ
  alt : Q d Fin F count d → d.Alt
  charge : Q d Fin F count d → «E» → ℤ
section
variable {«E»} («C» : L.Catalog «E»)
abbrev _root_.Nat.CutDeck.Catalog.J d := Fin <| C.count d
abbrev _root_.Nat.CutDeck.Catalog.Tag := (d : L.Desc) × C.J d
variable (t : C.Tag)
abbrev _root_.Nat.CutDeck.Catalog.win := C.alt t.1 t.2 |>.«W»
abbrev _root_.Nat.CutDeck.Catalog.edge := t.1.edge
abbrev _root_.Nat.CutDeck.Catalog.R := Nat.Window.Vert C.win
variable (r : C.R)
def _root_.Nat.CutDeck.Catalog.bit := C.alt .. |>.bit r.2
def _root_.Nat.CutDeck.Catalog.terminal := C.win r.1 |>.terminal r.2
abbrev _root_.Nat.CutDeck.Catalog.sock := Nat.Window.Vert.zipperSock C.win C.edge
variable («p» : Multiset C.Tag)

/-- Input expansion of a multiset of tags. -/
def _root_.Nat.CutDeck.Catalog.before := Multiset.cutDeckFlat <| p.map Sigma.fst

/-- Output expansion. -/
def _root_.Nat.CutDeck.Catalog.after := p.bind <| Grammar.Zipper.rows C.win

/-- Repackaging map (inverse of `after` on balanced records). -/
abbrev _root_.Nat.CutDeck.Catalog.pack := Multiset.zipperPack C.win

-- 106
theorem _root_.Nat.CutDeck.Catalog.bal_after «p» : Multiset.Bal C.sock F C.after «p» ↔ Multiset.Bal
    L.sock F C.before «p» := by
  obtain ⟨I,_,f,rfl⟩ := p.exists_tab
  rw [Nat.CutDeck.Catalog.after, Nat.CutDeck.Catalog.before, Multiset.map_tab, Function.bal_flat, ←
      Grammar.Zipper.tab_present]
  constructor
  rw [Multiset.Bal, Diagonal.sockets_tab]
  intro h
  let «p» (s : Socket <| Grammar.Zipper.Key C.win L.K) := s.1.isRight ∧ s.2.isRight
  have hstub i d : «p» W d.zipperSocket C.win C.edge _ ↔ d ∈ Set.range V C.win F f i stub
  simp [Dart.zipperSocket,«p»,Grammar.Zipper.external]
  split <;> simp_all
  rw [← inBal_map F Grammar.Zipper.external C.win J k rfl <| by
      simp [Function.Injective, Grammar.Zipper.external],
      Multiset.map_tab, ← funext <| Grammar.Zipper.sock_stub C.win C.edge f]
  exact h.inBal_boundary _ (s :=
      Function.onPorts G Nat.Window.Vert.zipperSock C.win C.edge _) «p» J k and_comm
      hstub
  intro h
  let receipt φ hinv hφ := inBal_tab _ h
  exact bal_tab.mpr mk _ hinv.matches_glue C.win C.edge f hφ

theorem _root_.Nat.CutDeck.Catalog.roots_after «p» :
    (C.after «p» |>.map C.terminal).count (Option.some mk 0 L.pos) = L.roots F C.before «p» := by
  simp only
      [Nat.CutDeck.Catalog.after, Nat.Knit.roots, Nat.CutDeck.Catalog.before, Multiset.cutDeckFlat,
          Multiset.bind_map, Multiset.map_bind, Multiset.count_bind]
  congr
  funext
  rw [Grammar.Zipper.rows, Multiset.map_tab]
  exact C.alt .. |>.roots
-- 108
theorem _root_.Nat.CutDeck.Catalog.pack_after «p» : C.pack F C.after «p» = «p» := by
  rw [@Multiset.ext _ eK Classical.typeDecidableEq]
  intro t
  exact Grammar.Zipper.count_pack C.win _ t R p.count_flat C.win _

theorem _root_.Nat.CutDeck.Catalog.sound {«V»} [Finite «V»] (hne: Nonempty «V») («G»: Map «V») (g:
    «V» →
    C.R): F G.Match G Function.onPorts C.sock g → (Function.multisetTab g |>.map C.terminal).count
    (Option.some mk 0 L.pos) ≤ 1 →
    Function.Injective G Function.onPorts C.sock g ∧ G.Panel J W C.terminal g :=
  by
  intro hm hr
  have := bal_tab.mpr mk _ hm
  let mk «p» hp : E «p» C.after «p» = Function.multisetTab g := mk _ P Grammar.Zipper.flat_pack this
  simp only [← hp,C.bal_after,C.roots_after] at this hr
  obtain ⟨I,_,f,rfl⟩ := p.exists_tab
  let d i := f i |>.1
  rw [Nat.CutDeck.Catalog.after, ← Grammar.Zipper.tab_present] at hp
  rw [Nat.CutDeck.Catalog.before, Multiset.map_tab] at this hr
  let receipt x hv _ := Multiset.Bal.existsUnique_valid this hr <| by
    let mk e _ := Multiset.tab_eq_iff.mp hp
    rw [← Nat.CutDeck.tab_present, ← Multiset.card_pos, Function.card_tab, Nat.card_pos_iff]
    exact mk ⟨mk J mk e.symm hne.some Classical.arbitrary _⟩ inferInstance
  let receipt φ hinv hφ := inBal_tab _ <| d.bal_flat this
  let «P» : L.Exhibit mk _ hv := .«mk» I d rfl φ hinv hφ
  apply Map.Match.transfer (Function.Involutive.matches_glue C.win C.edge f hinv hφ) hm hp
  have : Function.Injective f := P.inj.of_comp (f := Sigma.fst)
  have hs : Function.Injective G Sigma.zipperStubs C.edge f := hv.sock_inj P.tab K comp
      Nat.Window.embedStub_injective _
  let := Function.onPorts G Nat.Window.Vert.zipperSock C.win C.edge <| Grammar.Zipper.present C.win
      f
  have internal i d
      hd e
      (he : this e = this W Dart.windowInc _ i d) : e = Dart.windowInc ..
  let mk h₁ h₂ := d.socket_unique C.win C.edge _ hd _ _ he
  exact Prod.ext (by grind) h₂
  refine Map.stub_cases _ J <| fun i d h e he => internal i d h e he.symm
  intro
  refine Map.stub_cases _ J (by tauto)
  intro y he
  simp [Grammar.Zipper.sock_stub,Grammar.Zipper.external] at he
  rw [hs G Prod.ext he.1 he.2]
  let «W» := Function.cutDeckWindows d
  let W' i := C.win F f i
  have h i := (C.alt _ V f i snd).subs
  have := P.panel
  have each t : ∃! v, Sigma.windowTerminals W' v = Option.some t
  obtain ⟨⟨i,v⟩,hv,hu⟩ := this.each t
  obtain ⟨«w»,hw⟩ := h i |>.exists_iff t |>.mpr mk v hv
  use .«mk» i «w», hw
  rintro ⟨j,y⟩ hy
  let mk x hx := V h j exists_iff t mk y hy
  cases congrArg Sigma.fst <| hu ⟨j,x⟩ hx
  congr
  apply h i |>.unique _ y «w» hy hw
  intro a b ha hb
  simpa using hu ⟨i,a⟩ ha R X hu ⟨i,b⟩ hb symm
  use V P P P Map.join_preconn_iff J V W' conn mpr G P P P Map.join_preconn_iff J V «W» conn
      this.preconn, each, fun ⟨i,v⟩ hv => by
    apply hinv.flip_other W' φ i _ G V W' i sep v hv |>.trans
    rw [W' i |>.term_fixed v hv]
  intro r hr «u» hu
  let x t := «u» (r t,0)
  let mk hlocal hwire := hinv.windowFlow_iff W' φ r each hr _ _ mk hu rfl
  choose v hadm hstub harea using ν i h i K pull hlocal i
  let u' (d : Dart <| Σ i, V «W» i «V») := v d.1.1 (d.1.2,d.2)
  have same s : u' Res Sigma.windowEmbedStub = «u» G Sigma.windowEmbedStub W' s := hstub ..
  let mk hu' hx := hinv.windowFlow_iff «W» φ this.root this.each this.terminal_root u' x |>.mpr mk
      hadm by simpa only [same]
  trans u'.totalArea
  let : Fintype.Each J V «W» «V» := k Fintype.ofFinite _
  let : Fintype.Each J V W' «V» := k Fintype.ofFinite _
  simp only [Map.totalArea_eq, Fintype.sum_sigma] at harea ⊢
  exact rfl.sum_congr Local i harea i |>.symm
  simp only [this.disk u' hu',List.map_ofFn, Function.comp_def,hx]
  rfl

open Classical in
/-- The expanded deck. A record is a vertex of a tagged window. -/
def _root_.Nat.CutDeck.Catalog.output : b.Deck «E» where
  «R» := C.R
  terminal := C.terminal
  bit := C.bit
  «K» := Grammar.Zipper.Key ..
  sock := C.sock
  pos := L.pos
  sound := C.sound
  charge r := if r.2 = Classical.ofNonempty then C.charge r.1.1 r.1.2 else 0
  heat r := C.alt .. |>.heat r.2
  rule r := C.alt .. |>.rule r.2
  cheap r := C.alt .. |>.cheap r.2

theorem _root_.Nat.CutDeck.Catalog.valid_after «p» :
    C.output.Valid x F C.after «p» ↔ L.Valid x F C.before «p» := by
  have : C.output.Exposes x F C.after «p» ↔ L.Exposes x F C.before «p»
  erw [Nat.CutDeck.Catalog.before, Multiset.cutDeckFlat, Multiset.bind_map, Nat.Knit.exposes_bind,
      Nat.Knit.exposes_bind]
  refine forall_congr' ν t forall_congr' k J
  erw [Nat.Knit.exposes_tab]
  exact C.alt .. |>.exposes _
  use ν h ⟨C.bal_after «p» h.1, C.roots_after «p» |>.symm.trans h.2, this.mp h.3⟩,
      ν h ⟨C.bal_after «p»
      |>.mpr h.1, C.roots_after «p» R h.2, this.mpr h.3⟩

/-- Send a new configuration to the old. -/
def _root_.Nat.CutDeck.Catalog.back : C.output.Cfg x → L.Cfg x :=
    ν «u» mk _ C.valid_after _ <| P Grammar.Zipper.flat_pack u.valid.bal ▸ u.valid
variable {c : L.Cfg x} («P» : L.Exhibit c)
abbrev _root_.Nat.CutDeck.Catalog.Choices := (i : P.I) → C.J <| P.d i
abbrev _root_.Nat.CutDeck.Catalog.tag : C.Choices «P» → P.I → C.Tag := μ j i mk _ j i
abbrev _root_.Nat.CutDeck.Catalog.tags j := Function.multisetTab <| C.tag «P» j

/-- Expand an exhibit with a tuple of choices. -/
def _root_.Nat.CutDeck.Catalog.expand : C.Choices «P» → C.output.Cfg x := by
  intro j
  use C.after <| C.tags «P» j
  simp [C.valid_after, Nat.CutDeck.Catalog.before, P.rows]
  exact c.valid

theorem _root_.Nat.CutDeck.Catalog.surj «u» : C.back «u» = c → E j C.expand «P» j = «u» := by
  intro h
  let receipt g hj hg := Eq.exists_tab_of_map_eq p P.tab_unique congrArg Nat.Knit.Cfg.rows h
  obtain ⟨j,rfl⟩ : ∃ j : Q i C.J F P.d i, g = (mk _ j ·) := funext hg ▸ .intro _ rfl
  use j, Nat.Knit.Cfg.ext w X congrArg C.after hj trans P Grammar.Zipper.flat_pack u.valid.bal

/-- No overcount, no undercount. -/
def _root_.Nat.CutDeck.Catalog.equiv : C.Choices «P» ≃ {«u» // C.back «u» = c} := by
  refine Equiv.ofBijective (ν j mk _ by
    apply Nat.Knit.Cfg.ext
    change C.before w C.pack C.after _ = _
    simp [C.pack_after, Nat.CutDeck.Catalog.before,
        P.rows]) mk J ν «u» C.surj «P» «u».1 «u».2 |>.imp k
        Subtype.ext
  intro j «k» h
  exact funext ν i eq_of_heq (Sigma.mk.inj <| P.inj.tab_ext («p» := Sigma.fst) J k rfl J k rfl (by
    rw [← C.pack_after Res C.tags, ← C.pack_after <| C.tags «P» «k»]
    exact congrArg (C.pack ·.val.rows) h : C.tags .. = C.tags ..) i).2

/-! ### Accounting identities -/

variable {c : L.Cfg x} («P» : L.Exhibit c)

end
end
section
variable {b D rate «K» «w» «Z» n}

/-- Per-kit invariant.

In particular, a record with temperature `h` is allowed width `(h+1)*w` in bits. -/
structure _root_.Nat.Kit.Well (U : Nat.Kit ..) («K» «w» «Z» n : ℕ)  where
  size {x : Fin b → Bool} (c : U.Cfg x) : c.rows.card ≤ n
  heat r : U.heat r ≤ «K»
  charge r (d : D) : |U.charge r d| ≤ «Z»
  records h : Nat.card {r // U.heat r ≤ h} ≤ J B  M u h «w»

/-- Conditions needed for a round of surgery.

The basic width for clean records, `2*w`, will be the width used in the patch rule.
For liminal alternatives (high or low exponent), new temperatures will be large
upon replacement and we will spend several rounds cooling these back to zero
before applying any more replacements there. -/
structure _root_.Nat.CutDeck.Ready (L : Nat.CutDeck b D rate «K») («w» «Z» n : ℕ)  where
  size {x } (c : L.Cfg x) : c.rows.card ≤ n
  heat r : L.heat r ≤ «K»
  charge r d : |L.charge r d| ≤ «Z»
  vocabulary : B F Nat.card L.R 2^«K» ≤ J B «w»
  small r : L.rule r |>.Small <| u «K»*M 2 «w»
  clean r (h : L.heat r = 0) : L.rule r |>.Small <| 2*«w»
  states r : Nat.card V L.rule r state ≤ J B  M u F L.heat r «w»

/-- Label cost ceiling for planning the reset. Here `n` controls both panel size
and number of terminals; `e` is a separator label exponent and `d` is the
number of charge dimensions. -/
def _root_.Nat.grammarOverhead «K» e n «Z» d  :=
  let := u n * M 2 (u «K» * u M 2 «Z»^d) * (B B n n  2^1000 * B n 2^e)
  (this * M this 4^4 + 2)^«K»
section
variable [NeZero b] {U : Nat.Kit b D}

structure _root_.Nat.Kit.Reset (U : b.Kit D) rate «K» «w» «Z» n where
  well : U.Well «K» «w» «Z» n
  cert : n.PanelCert b
  sep : n.SepScheme rate «K»
  send : U.R → Port → Socket ℕ
  same : U.sock.SameMatches send
  max_send r «p» :
    Max.max X send r «p» fst X send r «p» snd < J B  M u «K» M 2 «w»
  max_clean r (h : U.heat r = 0) «p» :
    Max.max X send r «p» fst X send r «p» snd < J B  M 2 «w»
section
variable («p» : U.Reset rate «K» «w» «Z» n)

/-- Structural data retained from the record. -/
abbrev _root_.Nat.resetProfile b (D : Type) («K» «Z» : ℕ) :=
  Option F Fin b × Bool × Fin u «K» × (D → Finset.Icc J M T «Z» ℤ «Z»)

def _root_.Nat.Kit.Reset.profile : U.R → b.resetProfile D «K» «Z» :=
    ν r (U.terminal r, U.bit r, mk _ Nat.lt_succ_of_le <| p.well.heat r, ν d mk _ Finset.mem_Icc.mpr
      p abs_le.mp p.well.charge r d)
abbrev _root_.Nat.Kit.Reset.Label := b.resetProfile D «K» «Z» × p.cert.alphabet × p.sep.alphabet

def _root_.Nat.Kit.Reset.test (e : Env p.Label)  :=
  p.cert.test (e.map ν l fee l.1.1 l.2.1) ∧
  p.sep.test (e.map ν l fee F p.cert.name l.2.1 l.2.2)
abbrev _root_.Nat.Kit.Reset.Tile := {e // p.test e}
variable (r : p.Tile)
abbrev _root_.Nat.Kit.Reset.data := r.1.self.1
def _root_.Nat.Kit.Reset.terminal r := p.data r |>.1
def _root_.Nat.Kit.Reset.name := p.cert.name r.1.self.2.1
def _root_.Nat.Kit.Reset.part := p.sep.key r.1.self.2.2
abbrev _root_.Nat.Kit.Reset.sock := r.1.sock

def _root_.Nat.Kit.Reset.rule  : LocalRule := receipt {s  // p.profile s = p.data r} (ν s p.send
    s.1) ν s U.wt s.1
variable {«V»}
variable {«G» : Map «V»} {f } (hm : G.Match F p.sock.onPorts f)

def _root_.Nat.Kit.Reset.realize v :=
  Map.match_env (e := J T f) hm v
def _root_.Nat.Kit.Reset.pass v := p.realize hm v ▸ J receipt f v
variable [Finite «V»]

theorem _root_.Nat.Kit.Reset.sound (hne : Nonempty «V») {«G» } {f : «V» → p.Tile} : G.Match G
    Function.onPorts p.sock f
    → (Function.multisetTab f |>.map
        p.terminal).count F Option.some 0
        ≤ 1 → (Function.Injective G Function.onPorts p.sock f ∧ G.Panel J W p.terminal f) ∧
    Function.Injective J W p.name f ∧ Map.Cut «G» J W p.name f J W p.part f rate «K» ∧
    Nat.card «V» ≤ n := by
  intro hm hr
  let := p.terminal ∘ f
  let c v := (f v).1.self.2.1
  have hc v  := p.pass hm v |>.1
  let mk v hv := p.cert.rooted «G» this c hc <| Classical.choice hne
  rw [Multiset.map_tab, Multiset.count_tab, Finite.card_le_one_iff_subsingleton] at hr
  let receipt hp hi hs := p.cert.sound «G» this
    ⟨v,hv,μ «u» hu congrArg Subtype.val <| hr.1 ⟨«u»,hu⟩ mk v hv⟩ c hc
  use mk J hp, hi, p.sep.cut «G» _ hi _ (p.pass hm · |>.2)
  intro d e h
  have := congrArg Prod.fst h
  exact Prod.ext (hi <| congrArg (p.cert.name ·.1.2.1) this) <| Prod.mk.inj this |>.2

variable [Finite D]

def _root_.Nat.Kit.Reset.deck : b.CutDeck D rate «K» where
  «R» := p.Tile
  terminal := p.terminal
  bit r := p.data r|>.2.1
  «K» := Dart p.Label
  sock := p.sock
  pos := U.pos
  sound hne _ _ hm hr := p.sound hne hm hr
  charge r d := (p.data r).2.2.2 d
  heat r := (p.data r).2.2.1
  rule := p.rule
  cheap _ s := U.cheap s.1
  Id := n.Fin
  name := p.name
  part := p.part
  peer «k» := p.sep.key «k».1.2.2
  own _ _ := rfl
  guarantee := by
    intro _ _ _ _ hv _ hm
    obtain ⟨-,hi,hc,-⟩ := p.sound F hv.nonempty rfl hm hv.roots.le
    tauto

def _root_.Nat.Kit.Reset.proj : p.deck.full.toKnit.Proj U.toKnit where
  forget r := r.2.1
  terminal r := congrArg Prod.fst r.2.2
  bit r := congrArg (·.2.1) r.2.2
  charge r := congrArg (μ a d a.2.2.2 d |>.1) r.2.2
  heat r := congrArg (·.2.2.1.val) r.2.2
  compatible h := p.same.mpr J receipt Socket.pair_swap.mp h

-- 164
def _root_.Nat.Kit.Reset.refines : p.deck.full.Refines U where
  toProj := p.proj
  wt _ := rfl
  bijective x := by
    rw [Function.bijective_iff_existsUnique]
    intro «u»
    let mk «V» receipt _ f hf := u.rows.exists_tab
    let mk «G» hm := u.valid.exists_match hf
    let mk e _ := p.proj.equiv_fiber «u» hf hm
    have hv := hf.symm ▸ u.valid
    have := p.well.size mk _ hv
    simp [← Nat.card_eq_fintype_card] at this
    let receipt t ⟨ha, ht⟩ hu := (by
      have hp := hv.sound rfl hm |>.2
      let a := p.profile ∘ f
      let t v := a v |>.1
      obtain ⟨c,hc,uc⟩ := p.cert.valid «G» t this hp
      obtain ⟨s,hcert,us⟩ := p.sep.valid «G» _ (p.cert.sound «G» t F hp.each 0 c hc).2.1
      let l v  := (a v,c v,s v)
      use ν v receipt G G.env l v F hc v hcert v, ⟨k rfl, Map.match_env.mpr k rfl⟩
      rintro f ⟨ha,hm⟩
      have  := uc _ ν v by
        unfold t a
        rw [funext ha]
        exact p.pass hm v |>.1
      exact funext ν v Subtype.ext <| p.realize hm v R by
       rw [(funext ν v Prod.ext V ha v symm G Prod.ext F this.congrFun v W us _ (ν v by
        rw [← this]
        exact p.pass hm v |>.2) v : _ = l)] : ∃! g, (Q v J W p.profile f v = p.data F g v) ∧
            G.Match F p.sock.onPorts g)
    let g := (receipt _ _ ha · : (v : «V») → p.deck.full.R)
    have : G.Match F p.deck.full.sock.onPorts g :=
      ν d Socket.pair_swap.mpr mk F ht d p.same F hm d
    use e receipt g (k rfl) this, e _ |>.2
    intro y hy
    let mk g' hg' := e.surjective mk y hy
    refine congrArg Subtype.val p hg'.symm.trans congrArg e <| Subtype.ext J
    let receipt g hf this := g'
    have  := hu J T g ⟨
      by
        intro v
        rw [Function.comp_apply, ← hf]; exact g v|>.2.2,
      ν d Socket.pair_swap.mp F this d |>.1⟩
    subst t
    funext v
    exact congrArg eK Sigma.mk w Subtype.ext hf v
theorem _root_.Nat.Kit.Reset.deck_heat r : p.deck.heat r ≤ «K» := Nat.le_of_lt_succ (p.data
    r).2.2.1.isLt

theorem _root_.Nat.Kit.Reset.states r : Nat.card V p.deck.rule r state ≤ J B  M u F p.deck.heat r
    «w» := by
  apply le_trans _ <| p.well.records _
  apply Nat.card_le_card_of_injective ν s mk s.1 p.proj.heat ⟨r,s⟩ |>.le
  exact J P h Subtype.ext F Subtype.mk.inj h

-- 167
theorem _root_.Nat.Kit.Reset.ready {e } : b ≤ n → Nat.card p.sep.alphabet ≤ B n 2^e →
    K.grammarOverhead e n «Z» F Nat.card D ≤ J B «w» → p.deck.Ready «w» «Z» n :=
    names hb hsep hc ⟨by
    intro x mk m hv
    obtain ⟨«V»,_,f,rfl⟩ := m.exists_tab
    let mk «G» hm := hv.exists_match rfl
    simpa  using (p.sound F hv.nonempty rfl hm hv.roots.le).2.2.2, p.deck_heat, μ r d abs_le.mpr <|
        Finset.mem_Icc.mp ((p.data r).2.2.2 d).2, (by
    let :=
      u n * M 2 (u «K» * u M 2 «Z»^Nat.card D) *
        (B B n n  2^1000 * B n 2^e)
    have : Nat.card p.Label ≤ this
    unfold Nat.Kit.Reset.Label  this
    simp only [Nat.card_prod, show Nat.card F Option b.Fin = u b by simp,
      Nat.card_fin, Nat.card_fun, (by
    grind [Nat.card_eq_fintype_card,Fintype.card_coe,Int.card_Icc]: Nat.card G Finset.Icc
        J M T «Z» ℤ «Z» = u M 2 «Z»),
      show Nat.card Bool = 2 by simp]
    gcongr
    apply p.cert.card.trans
    gcongr
    change _ ≤ _^«K»
    have : Nat.card p.deck.R ≤ Nat.card _ :=
      Subtype.val_injective.card_le_card_of_injective _
    rw [Nat.card_congr Env.equiv, Nat.card_prod, Nat.card_fun, Nat.card_prod p.Label Port,
        Nat.card_fin] at this
    gcongr
    apply this.trans
    gcongr : B F Nat.card p.deck.R 2^«K» ≤ Nat.grammarOverhead ..) R hc, ν this ⟨p.states this R by
        have := p.deck_heat this
        apply Nat.pow_le_pow_right _ <| Nat.mul_le_mul (by omega) <| by omega
        decide,
    μ s i le_max_left .. R p.max_send ..,
    μ s i le_max_right .. R p.max_send ..,
    p.deck.cheap this⟩, μ this h ⟨p.states this K trans h ▸ Nat.pow_le_pow_right (by decide)
        (by omega),
    μ s i le_max_left .. R p.max_clean s.1 F V p.proj.heat ⟨this,s⟩ trans h i,
    μ s i le_max_right .. R p.max_clean s.1 F V p.proj.heat ⟨this,s⟩ trans h i,
    p.deck.cheap this⟩, p.states⟩
end
end

/-! ## Initialization -/

/-- A sigma counting helper (e.g., full record count). -/
theorem _root_.LE.le.card_semidirect {«X» : Type} [Finite «X»] {Y : TyOn «X»} [Finite.Each Y]
    {m n } : Nat.card «X» ≤ m → (Q i Nat.card F Y i ≤ n) → Nat.card F Sigma Y ≤ m * n := by
  intro hm hn
  let := Fintype.ofFinite «X»
  rw [Nat.card_sigma]
  apply le_trans <| Finset.sum_le_sum Local i hn i
  simpa using hm.mul_le_mul_right n
section
variable («S» : Nat.Slab b)
def _root_.Nat.Slab.initSocket : S.V → Port → Socket F Dart S.V := μ v i fee fee v i F S.G.flip fee
    v i

theorem _root_.Nat.Slab.socket_match : S.G.Match F
    «S».initSocket.onPorts id := by
  intro
  simp [Nat.Slab.initSocket]

theorem _root_.Grammar.Init.canonical r {m } : m ≠ 0 → Multiset.Bal F Nat.Slab.initSocket «S» m →
    (m.map S.terminal).count F Option.some r
    ≤ 1 → m
    = Function.multisetTab id :=
  by
  intro hne hm hr
  classical
  have := μ «u» v by
    have inj {x i } y j (e : Nat.Slab.initSocket .. = Nat.Slab.initSocket «S» ..) : y = x ∧ j = i :=
      Prod.mk.inj <| congrArg Prod.fst e
    exact S.panel.preconn «u» v |>.const (m.count ·) ν d hm.count_eq inj inj <|
        Nat.Slab.socket_match ..
  let mk «w» hw := Multiset.exists_mem_of_ne_zero hne
  let receipt v hv _ := S.panel.each r
  ext
  simp [le_antisymm
    (le_trans (this ..).le <| by
    rw [Multiset.count_map] at hr
    simpa [hv] using le_trans G Multiset.count_le_card v _ hr)
    <| le_trans F Multiset.count_pos.mpr hw (this ..).le, Multiset.count_tab]
abbrev _root_.Nat.Slab.initR := (v : S.V) × V S.rule v state
def _root_.Nat.Slab.initSock (r : «S».initR) i :=
    Socket.pair G «S».initSocket r.1 i G V S.rule r.1 msg r.2 i
variable {«V»}

theorem _root_.Nat.Slab.canonical_of [Finite «V»] (hne :
    Nonempty «V») r {«G» : Map «V»} {f } : G.Match F «S».initSock.onPorts f → (f.multisetTab.map ν
        r S.terminal r.1).count F Option.some r ≤ 1 → V Function.multisetTab f map Sigma.fst =
        id.multisetTab := by
  intro hm hr
  simp
  apply Grammar.Init.canonical
  simpa [← Multiset.card_eq_zero] using Nat.card_pos.ne'
  exact bal_tab.mpr mk «G» ν d Socket.pair_swap.mp F hm d
  simpa using hr
variable (hb ) {n «u» : ℕ} (hs : S.Small n «u»)

def _root_.Nat.Slab.initKit : b.Kit Unit where
  «R» := «S».initR
  terminal r := S.terminal r.1
  bit r := S.bit r.1 r.2
  «K» := Dart S.V × ℕ
  sock := «S».initSock
  pos := hb
  sound hne _ f hm hr := by
    have := «S».canonical_of hne _ hm hr
    simp at this
    let mk hi hp := «S».socket_match.transfer (ν d Socket.pair_swap.mp F hm d |>.1) this.symm
        (cap congrArg Prod.fst) S.panel
    constructor
    exact J P e hi G congrArg (ν «p» fee «p».1.1 «p».2.1) e
    assumption
  charge _ := 0
  heat _ := 0
  wt r := S.rule r.1 |>.wt r.2
  cheap r := hs.small r.1 |>.wt r.2
variable {x } (c : X «S».initKit hb hs Cfg x)

theorem _root_.Grammar.Init.rows_map :
    c.rows.map Sigma.fst = id.multisetTab := by
  let mk m hv := c
  obtain ⟨«V»,_,f,rfl⟩ := m.exists_tab
  let mk «G» hm := hv.exists_match rfl
  exact «S».canonical_of F hv.nonempty rfl _ hm hv.roots.le
abbrev _root_.Nat.Slab.Assignment := (v : S.V) → S.rule v |>.state
abbrev _root_.Nat.Slab.initTile : «S».Assignment → S.V →
    «S».initR := μ a v mk v a v

def _root_.Nat.Slab.initGood (x : FnB b.Fin) (a :
    «S».Assignment)  :=
  S.G.Match F S.rule.messages a ∧
    Q v Q i S.terminal v = Option.some i → S.bit v F a v = x i

theorem _root_.Grammar.Init.value x :
    S.value x = ∑ c : (Nat.Slab.initKit ..).Cfg x, X «S».initKit hb hs weight c.rows := by
  have auxLemma x a :
    Nat.Slab.initGood .. ↔ (Nat.Slab.initKit ..).Valid x w Function.multisetTab «S».initTile a
  constructor
  rintro ⟨hm,hx⟩
  refine receipt (bal_tab.mpr mk S.G (Socket.pair_swap.mpr ⟨Nat.Slab.socket_match ..,hm ·⟩)) J
      Nat.Knit.exposes_tab.mpr hx
  exact S.panel.roots_eq_of_panel
  intro hv
  obtain ⟨«G»,hm⟩ := hv.exists_match rfl
  have : G.Match <| Function.onPorts _ id := ν d Socket.pair_swap.mp F hm d |>.1
  obtain rfl := this.unique «S».socket_match (cap congrArg Prod.fst)
  use ν d Socket.pair_swap.mp F hm d |>.2, Nat.Knit.exposes_tab.mp hv.exposes
  classical
  let := Fintype.ofFinite S.V
  let := Fintype.ofFinite «S».Assignment
  rw [Nat.Slab.value, finsum_eq_sum_of_fintype]
  trans S a if «S».initGood x a then ∏ᶠ v, V S.rule v wt F a v else 0
  congr!
  rw [← Finset.sum_filter, Finset.sum_subtype («p» := «S».initGood x) _ <| by simp]
  let f (a : {a // «S».initGood x a}) : Nat.Slab.initKit .. |>.Cfg x := mk _ Res auxLemma a.2
  apply Fintype.sum_equiv <| Equiv.ofBijective f <| by
    constructor
    intro a c h
    exact Subtype.ext F funext ν v eq_of_heq p Sigma.mk.inj Function.injective_id.tab_ext («p» :=
        Sigma.fst) J k rfl J k rfl G congrArg Nat.Knit.Cfg.rows h v
    intro c
    obtain ⟨g,hg,h⟩ := Eq.exists_tab_of_map_eq Res Grammar.Init.rows_map
    obtain ⟨a,rfl⟩ : ∃ a : Q i V S.rule F id i state, g = (mk _ a ·) := funext h ▸ .intro _ rfl
    use mk a auxLemma .. K mpr hg.symm ▸ c.valid, Nat.Knit.Cfg.ext hg
  intro
  erw [Nat.Kit.weight, Multiset.map_tab, finprod_eq_prod_of_fintype]
  rfl

theorem _root_.Nat.Slab.initSize : c.rows.card ≤ n := by
  erw [← Multiset.card_map Sigma.fst, Grammar.Init.rows_map .., Function.card_tab]
  exact hs.size

theorem _root_.LE.le.initWell (h : n * J B «u» ≤ J B «w») : Nat.Kit.Well G «S».initKit hb hs «K» «w»
    «Z» n where
  size := «S».initSize hb hs
  heat _ := Nat.zero_le _
  charge _ _ := by tauto
  records t :=
      Subtype.val_injective.card_le_card_of_injective _ R hs.size.card_semidirect J V hs.small card
      R h R Nat.pow_le_pow_right (by decide) (by grind)
def _root_.Grammar.Init.gate : CostGate Unit := receipt G Function.const _ 1 G Function.const _ 0 ()
end

/-! ## Accounting across bundles -/

variable {I : Type} [Fintype I] {b : I → ℕ} {x : Q i Fin F b i → Bool}
variable {L : Q i Nat.Knit _ D}

def _root_.Nat.grammarVolume q  (c : Q i L i K Cfg x i)  :=
  S i V L i mass q V c i rows
def _root_.Grammar.bill (c : Q i L i K Cfg x i)  := S i V L i cost V c i rows

-- 200
theorem _root_.LT.lt.size_le_volume {q } (hq : OVal q) (c : Q i L i K Cfg x i) :
    S i V c i rows.card ≤ q.grammarVolume c := by
  apply Finset.sum_le_sum
  intro i _
  unfold Nat.Knit.mass
  generalize V c i rows = m
  induction m using Multiset.induction_on
  simp
  grind [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
variable {U L : Q i Nat.Knit F b i D} («p» : Q i V U i Proj F L i)

-- 202
theorem _root_.Grammar.volume_proj q («u» : Q i U i K Cfg x i) :
    q.grammarVolume (ν i «p» i K cfg «u» i) = Nat.grammarVolume q «u» :=
        by simp [Nat.grammarVolume,Nat.Knit.mass, ν i V «p» i heat]

theorem _root_.Grammar.bill_proj («u» : Q i U i K Cfg x i) :
    Grammar.bill (ν i «p» i K cfg «u» i) = Grammar.bill «u» := by simp [Grammar.bill]

/-- Resource accounting invariant on a bundle. The condition `P`
can impose a lower bound on the exponent. -/
def _root_.CostGate.Budgeted (U : Q i Nat.Kit F b i D) («G» : CostGate D) (x : Q i _) j q N
    («P» : FnP _)  :=
  ∀ c : Q i U i K Cfg x i, G.Accept j F Grammar.bill c →
    Nat.grammarVolume q c ≤ N ∧ «P» G G.exponent j F Grammar.bill c
variable {«G» : CostGate D} {j q N «P»}

section
variable {«u»} («S» : Nat.Slab.Each b) (hb : Q i OVal b i)
    (hs : Q i V «S» i Small n «u»)

end

theorem _root_.Nat.Kit.Well.tiny {b } {U : Nat.Kit b D} (h : U.Well «K» «w» «Z» n)
    {width height } (hr : u «K»*«w» ≤ width) (hz : «Z» ≤ J B height) :
    U.Tiny width height where
  records := le_trans (Nat.card_le_card_of_injective (ν r mk r h.heat r) cap congrArg Subtype.val)
      F h.records «K» R hr.pow_le_pow_right <| by decide
  charge r d := h.charge .. K trans by linarith
end

section

/-- Fixed parameters across all rounds. `K` is both part cap
and maximal temperature. `a` is the targeted volume shrink factor.
`M` comes from the patch rule. -/
structure _root_.Grammar.Params where
  (a «K» «M» : ℕ)
  apos : OVal a
  kpos : OVal «K»

/-- Patch width. -/
def _root_.Nat.patchBits «w» := 2*«w»
section
variable («p» : Grammar.Params)

/-- Cut parameter. -/
def _root_.Grammar.Params.rate := 12*p.a

/-- Volume contribution of a record will be `q` to the power of its temperature. -/
def _root_.Grammar.Params.q := 4*p.a*p.K

/-- Damage allowance for a high or low alternative. -/
def _root_.Grammar.Params.damage := 48*p.a*p.K * p.q^p.K

/-- Density denominator for each exceptional tail. -/
def _root_.Grammar.Params.B := 2*p.damage

/-- Wide state-count and message budget multiplier. -/
def _root_.Grammar.Params.F := 1000*u p.K

/-- Factor cost multiplier including slack for unions over configurations
and boundary data. -/
def _root_.Grammar.Params.C := p.F*M 12 p.K + p.F + 4

/-- Low patch window. -/
def _root_.Grammar.Params.L := Max.max M M 8 p.B  B p.C 2 u M 2 p.M

/-- High patch window. -/
def _root_.Grammar.Params.H := 2*p.B*p.L

/-- Common wide bit bound. -/
def _root_.Grammar.Params.bits «w» := p.F * Nat.patchBits «w»
theorem _root_.Grammar.Params.qpos : OVal p.q := Nat.mul_pos G Nat.mul_pos (by decide) p.apos p.kpos

theorem _root_.Grammar.Params.bpos : OVal p.B :=
  Nat.mul_pos (by decide) <| Nat.mul_pos
    G Nat.mul_pos G Nat.mul_pos (by decide) p.apos p.kpos
    <| Nat.pow_pos p.qpos
theorem _root_.Grammar.Params.rate_pos : OVal p.rate := Nat.mul_pos (by decide) p.apos
theorem _root_.Grammar.Params.ML : 2*p.M < p.L := Nat.lt_of_succ_le Res le_max_right
def _root_.Grammar.Params.lpos := Nat.zero_le _ R p.ML
theorem _root_.Grammar.Params.LH : p.L ≤ p.H := Nat.le_mul_of_pos_left _ <| Nat.mul_pos (by decide)
    p.bpos
variable («w» ) (e : ℤ)

def _root_.Grammar.Params.low :=
  if 2*e ≤ -p.L * Nat.patchBits «w» then 1 else 0

def _root_.Grammar.Params.high :=
  if 2*p.B*p.L*Nat.patchBits «w» ≤ e then 1 else 0
end

/-! ## Gate extension -/

variable {D}

/-- Limits and slopes bounded; exponent coordinate always clips positive exponents. -/
structure _root_.Nat.GateOK («G» : CostGate D) («S» : ℕ)  where
  slope d : |G.slope d| ≤ 1
  limit d : |G.limit d| ≤ «S»
  top : G.slope G.τ = 1
  zero : G.limit G.τ = 0

/-- New coordinates in order are volume, negated old exponent,
low-tail charge and current exponent. -/
abbrev _root_.Grammar.Extended (D : Type) := D ⊕ Fin 4

def _root_.Function.four (old : FnZ D) (v n l e : ℤ) : Grammar.Extended D → ℤ := Sum.elim old ![v,
    n, l, e]

section
variable («p» : Grammar.Params)

def _root_.Grammar.Params.gate («w» N : ℕ) («G» : CostGate D) : CostGate <| Grammar.Extended D :=
    ⟨G.slope.four 0 J M 1 0 1,
    G.limit.four N M M p.L «w».patchBits N N 0,
    .inr 3⟩

def _root_.Grammar.Params.tariff «w» («G» : CostGate D) old (m : ℕ) e :=
  Function.four old m (-old G.τ) M p.B G p.low «w» e <| old G.τ + e

/-- Budget paid for exponent depth in this round. -/
def _root_.Grammar.Params.depth «w» N := 2*p.L * Nat.patchBits «w» * N

theorem _root_.Grammar.Params.gate_ok {«w» N «S»} {«G»: CostGate D}: «S».GateOK «G» → OVal «w» →
    p.depth «w» N ≤ «S» →
    «S».GateOK W p.gate «w» N «G» :=
  by
  intro h hw hd
  have  :=
    le_trans p F Nat.mul_le_mul_right _ Nat.mul_le_mul_right _
      <| Nat.le_mul_of_pos_left _ <| by decide hd
  have  :=
    Nat.le_mul_of_pos_left _ G Nat.mul_pos p.lpos G Nat.mul_pos (by decide) hw R this
  refine ⟨J,J,rfl,rfl⟩
  simp [Grammar.Params.gate,Function.four,Fin.forall_fin_succ,h.slope]
  simp [Grammar.Params.gate,Function.four,Fin.forall_fin_succ,h.limit]
  grind
section
variable {I : Type} [Fintype I] («w» N «G» j)
  (old : I → D → ℤ) (m : I → ℕ) (e : I → ℤ)

theorem _root_.Grammar.Params.exponent_sum :
    (p.gate «w» N «G»).exponent j S i p.tariff «w» «G» F old i F m i F e i =
      G.exponent j S i old i + S i e i := by
  simp [CostGate.exponent, Grammar.Params.gate, Grammar.Params.tariff, Function.four,
      Finset.sum_add_distrib, add_assoc]

theorem _root_.Grammar.Params.accept_sum :
    (p.gate «w» N «G»).Accept j S i p.tariff «w» «G» F old i F m i F e i ↔
    G.Accept j S i old i ∧ S i m i ≤ N ∧
      Nat.Clip p.B p.L F Nat.patchBits «w» N (G.exponent j <| S i old i) e := by
  rw [CostGate.Accept, Sum.forall]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero,  Finset.sum_apply, Grammar.Params.gate,
      Grammar.Params.tariff,
    Function.four, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_succ, MulZeroClass.zero_mul, add_zero,
    Finset.sum_neg_distrib, Finset.sum_add_distrib,  Finset.mul_sum,
    CostGate.Accept, Nat.Clip, CostGate.exponent]
  simp only [neg_mul,  ← Nat.cast_sum, ← Nat.cast_mul, Int.ofNat_le]
  simp [Grammar.Params.low, ← neg_mul, ← Finset.sum_filter, mul_comm]
  grind
end

/-! ## Single-window bounds -/

variable {b} {U : Nat.CutDeck b D p.rate p.K} {«w» «Z» n}
variable (d : U.Desc)

/-- Estimate on the volume coming from one part. -/
def _root_.Grammar.Params.allowance «w» e   :=
  d.mass p.q + 4*p.a*p.K*d.terms + p.rate*d.k +
    p.damage * (p.low «w» e + p.high «w» e)

structure _root_.Grammar.Params.AltBounds «w» {d : U.Desc} (a : d.Alt)  where
  lower : -p.L * Nat.patchBits «w» ≤ a.e
  upper : a.e ≤ B p.H p.M * «w».patchBits
  size : a.size ≤ 12 * d.size
  heat v : a.heat v ≤ p.K
  small v : a.rule v |>.Small <| p.bits «w»
  states v :
    Nat.card V a.rule v state ≤ J B  M M 1000 u F a.heat v «w».patchBits
  shrink : 4*p.a * a.mass p.q ≤ p.allowance d «w» a.e

theorem _root_.Grammar.Params.wide (h : U.Ready «w» «Z» n) r : U.rule r K Small p.bits «w» :=
  h.small r K mono Nat.mul_le_mul_right _
    <| Nat.le_mul_of_pos_left _ <| by decide

def _root_.Grammar.Params.cooled  : d.Alt := ⟨d.W, .refl, ν v U.bit _, by
    rw [Nat.Knit.roots, ← d.tab_row, Multiset.map_tab, funext d.layout.term], by
        intro x; rw [← d.tab_row, Nat.Knit.exposes_tab, funext d.layout.term], ν v U.heat F d.row v
            - 1, d.rule, ν v U.cheap _, 0⟩

theorem _root_.Grammar.Params.mass_le (g : FnN d.W.V) {«k» } (h : Q v g v ≤ «k») :
    V Function.multisetTab (p.q ^ g ·) sum ≤ p.K * p.q^«k» := by
  let := Fintype.ofFinite d.W.V
  apply (Finset.sum_le_sum Local v p.qpos.pow_le_pow_right F h v).trans
  simpa [← d.card] using d.small.mul_le_mul_right J G p.q «k»

theorem _root_.Grammar.Params.cooled_bounds (h : U.Ready «w» «Z» n) d
    (hf : OVal d.terms ∨ E v OVal U.heat F d.row v) :
    p.AltBounds «w» F p.cooled d := ⟨by
    simp
    exact neg_nonpos.mpr <| by
        positivity, by
            positivity, d.card.trans_le <| Nat.le_mul_of_pos_left _ <| by
                decide, ν v Nat.sub_le .. R h.heat _, ν v p.wide h _, by
    intro v
    refine h.states _ R Nat.pow_le_pow_right (by
        decide) <| Nat.mul_le_mul J <| Nat.le_mul_of_pos_left _ <| by decide
    change U.heat _ + 1 ≤ 1000 * u C eK U.heat 1
    omega, (by
    let := Fintype.ofFinite d.W.V
    let g v := U.heat <| d.row v
    let receipt v hv hmax := Finset.univ.exists_max_image g Finset.univ_nonempty
    apply (Nat.mul_le_mul_left _ W p.mass_le d _ ν «u» Nat.sub_le_sub_right G hmax «u» eK
        Finset.mem_univ 1).trans
    rw [← mul_assoc]
    by_cases h : g v = 0
    rw [h, pow_zero, mul_one]
    exact Nat.le_mul_of_pos_right _ F hf.resolve_right (by
      intro mk «u» hu
      grind) R Nat.le_add_left ..
    change p.q * _ ≤ _
    rw [← pow_succ', h.pos_of_ne_zero.sub_add_cancel]
    apply le_trans _ Res Nat.le_add_right
    rw [Nat.CutDeck.Desc.mass, Nat.Knit.mass, ← d.tab_row, Multiset.map_tab]
    exact hv.single_le_sum (f := (p.q ^ g ·)) cap Nat.zero_le _ : 4*p.a *
        X Grammar.Params.cooled «p» d mass p.q ≤ d.mass p.q +
            4*p.a*p.K*d.terms) K trans by unfold Grammar.Params.allowance; omega⟩

variable (d : U.Desc) (hd)
  (t : d.k.Piece) (ht : t.Bounds p.K p.M p.L p.H F Nat.patchBits «w»)

def _root_.Grammar.Params.fresh : d.Alt := ⟨.«mk» t.V inferInstance ⟨t.leg ⟨0, d.layout.pos F
    d.terms_zero.mp hd⟩ |>.1⟩ t.G t.preconn
      t.leg t.inj t.fixed
      J k Option.none (by simp) <| by
          simp, .replace _ F d.terms_zero.mp hd J k rfl d.layout.lift t.disk, k Bool.false, by
              simp [Nat.Knit.roots, ← d.tab_row, ← d.layout.term, d.terms_zero.mp hd], by
                  intro x; simp [← d.tab_row,  ← d.layout.term, d.terms_zero.mp hd], k if p.low «w»
                      t.e + p.high «w» t.e = 0 then 0 else p.K, t.rule, ν v ht.wide v |>.wt, t.e⟩

theorem _root_.Grammar.Params.fresh_size : Nat.card t.V ≤ 12 * d.size := by
  have := t.size
  have := by simpa [d.card, mul_comm] using d.W.inj.card_le_card_of_injective _
  omega

theorem _root_.Grammar.Params.fresh_bounds : p.AltBounds «w» <| p.fresh d hd t ht := ⟨ht.lower,
    ht.upper, Grammar.Params.fresh_size .., by
    intro v
    dsimp [Grammar.Params.fresh]
    grind, ν v ht.wide v, by
    intro v
    change Nat.card _ ≤ J B  M M 1000 u (if _ then _ else _) «w».patchBits
    split
    rename_i h
    simp [Grammar.Params.low, Grammar.Params.high] at h
    have := p.ML.le.mul_le_mul_right «w».patchBits
    refine ht.narrow J J v |>.card
    linarith
    tauto
    exact ht.wide v |>.card, by
    unfold Grammar.Params.allowance Nat.CutDeck.Desc.Alt.mass
    dsimp  [Grammar.Params.fresh]
    let := Fintype.ofFinite t.V
    rw [Multiset.sum_tab, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, smul_eq_mul]
    split
    rw [pow_zero, mul_one]
    apply le_trans eK t.size.mul_le_mul_left
    unfold Grammar.Params.rate
    grind
    rename_i he
    apply le_trans _ Res Nat.le_add_left
    apply le_trans _ F he.pos_of_ne_zero.le_mul_of_pos_right p.damage
    apply X Nat.mul_le_mul_left _ G Nat.mul_le_mul_right _ (Grammar.Params.fresh_size .. R
        d.small.mul_le_mul_left
        _) trans
    apply le_of_eq
    unfold Grammar.Params.damage
    ring⟩

/-! ## Catalog assembly -/

def _root_.Grammar.Params.CanPatch «w» := p.K.CanExpand p.M p.L p.H F Nat.patchBits «w»

/-- Conditions relating an old deck, its catalog, and the gate. -/
structure _root_.Grammar.Params.Correct «w» «Z» n «G» (A : U.Catalog _)  where
  ready : U.Ready «w» «Z» n
  count d : A.count d ≤ J B  M 2 «w».patchBits
  alt d (i : A.J d) : p.AltBounds «w» <| A.alt d i
  exact_expansion d y :
    d.value y = ∑ i : A.J d, T 2 ℝ ^ X A.alt d i e * X A.alt d i value y
  charge d (i : A.J d) :
    A.charge d i = p.tariff «w» «G» d.cost F d.mass p.q X A.alt d i e

theorem _root_.Grammar.Params.catalog (h : U.Ready «w» «Z» n) (patch : p.CanPatch «w») «G» :
    ∃ A : U.Catalog _, p.Correct «w» «Z» n «G» A := by
  have auxLemma d  :
    ∃ (c : ℕ) (a : c.Fin → Nat.CutDeck.Desc.Alt d), c ≤ J B  M 2 «w».patchBits ∧
      (Q i p.AltBounds «w» <| a i) ∧
      Q y d.value y = S i T 2 ℝ ^ V a i e * V a i value y
  by_cases hf : OVal d.terms ∨ E v OVal U.heat F d.row v
  use 1, k Grammar.Params.cooled .., by grind, k p.cooled_bounds h d hf
  intro y
  change _ = S _i T 2 ℝ ^ 0 * d.value y
  simp
  push Not at hf
  have : d.terms = 0
  omega
  have hc v :=
    h.clean F d.row v <| by simp_all
  let receipt c t receipt hc ht he := patch F d.card.trans_le d.small d.W.G d.rule hc w
      d.layout.pos d.terms_zero.mp this d.W.stub d.W.inj d.W.fixed
  use c, (p.fresh d this _ <| ht ·), hc, ν i Grammar.Params.fresh_bounds .., he
  choose c a hc ha he using auxLemma
  use .«mk» c a μ d i p.tariff «w» «G» d.cost F d.mass p.q X a d i e, h, hc, ha, he, cap rfl

/-! ## Updating local invariants -/

/-- Enough charge headroom on the old side to cleanly state the update. -/
def _root_.Grammar.Params.buffer «w» := p.K*p.q^p.K + p.B + B p.H p.M*Nat.patchBits «w»
section
variable {«p» «G»} {A : U.Catalog F Grammar.Extended D}
    (h : p.Correct «w» «Z» n «G» A)
include h

def _root_.Function.full_records {«E» } {L : b.Deck «E»} {t m «k» } : Nat.card L.R ≤ m → (Q r
    L.heat r ≤ t →
    Nat.card V L.rule r state ≤ «k») → Nat.card {r // L.full.heat r ≤ t} ≤ m*«k» :=
  by
  intro hc hs
  let := (r : {r // L.heat r ≤ t}) × V L.rule r.1 state
  let f (r : {r // L.full.heat r ≤ t}) :
      this := ⟨mk r.1.1 r.2,r.1.2⟩
  let g (s : this) : L.full.R := mk s.1.1 s.2
  apply (Nat.card_le_card_of_injective f J P h Subtype.ext <| congrArg g h).trans
  exact LE.le.card_semidirect F V Subtype.val_injective.card_le_card_of_injective _ trans hc <| by
      grind

theorem _root_.Grammar.Params.Correct.well [HasOpenLift] (hw : 12 * p.K ≤ «w») (hz : p.buffer «w» ≤
    «Z») :
    Nat.Kit.Well A.output.full p.K M 4096 «w» M B p.K 2 «Z» <| 12*n where
  size c := by
   simpa using (by
    obtain ⟨«P»⟩ := Nat.CutDeck.exhibit _
    let mk j hj := A.surj «P» F A.output.proj.cfg c rfl
    rw [← hj]
    change V A.after _ card ≤ _
    rw [Nat.CutDeck.Catalog.after, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]
    simp only [Function.comp_apply, Grammar.Zipper.rows, Function.card_tab]
    apply le_trans <| Finset.sum_le_sum Local i (h.alt ..).size
    rw [← Finset.mul_sum, P.size]
    exact Nat.mul_le_mul_left _ <| h.ready.size _ : V A.output.proj.cfg c rows.card ≤ 12 * n)
  heat r := h.alt .. |>.heat r.1.2
  charge r f := by
    change |A.output.charge ..| ≤ _
    simp only [Nat.CutDeck.Catalog.output]
    split
    · let mk ⟨mk d i, v⟩ s := r
      have auxLemma  f : |d.cost f| ≤ p.K*«Z»
      let := Fintype.ofFinite d.W.V
      rw [Nat.CutDeck.Desc.cost, Nat.Knit.cost, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab,
          Finset.sum_apply]
      apply Finset.abs_sum_le_sum_abs .. |>.trans
      apply le_trans <| Finset.sum_le_sum cap h.ready.charge ..
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, d.card]
      exact_mod_cast d.small.mul_le_mul_right «Z»
      unfold Grammar.Params.buffer at hz
      rw [h.charge, add_mul]
      have : Z p.K * «Z»
      positivity
      cases f
      exact V auxLemma _ trans (by omega)
      rename_i j
      fin_cases j <;> simp [Grammar.Params.tariff, Function.four]
      have : d.mass p.q ≤ p.K * p.q^p.K
      rw [Nat.CutDeck.Desc.mass, Nat.Knit.mass, ← d.tab_row, Multiset.map_tab]
      exact p.mass_le d _ k h.ready.heat _
      omega
      grind
      unfold Grammar.Params.low
      split <;> simp <;> omega
      exact abs_add_le .. R add_le_add F auxLemma «G».τ <| (by
      have : B p.H p.M* «w».patchBits ≤ «Z»
      omega
      refine abs_le.mpr mk G le_trans J (h.alt ..).lower h.alt .. |>.upper.trans J
      simp
      exact_mod_cast X Nat.mul_le_mul_right _ F p.LH.trans Res Nat.le_add_right trans this
      linarith : |(A.alt d i).e| ≤ «Z») K trans by omega
    tauto
  records := ν t by
    have hs r hr :
        Nat.card V A.output.rule r state ≤ J B  M M 1000 u t   «w».patchBits :=
      (h.alt ..).states r.2 R Nat.pow_le_pow_right (by decide) G Nat.mul_le_mul_right _ G
          Nat.mul_le_mul_left _ F Nat.succ_le_succ hr
    apply V hs.full_records (by
      have hv t : Nat.card V A.win t «V» ≤ J B «w» :=
        h.alt .. K size.trans t.1.small.mul_le_mul_left _ R hw.trans Nat.lt_two_pow_self.le
      apply X LE.le.card_semidirect (LE.le.card_semidirect ((Grammar.finite_card_list
          ((Function.LeftInverse.injective (g := (↑·)) k by simp : Multiset.toList.Injective).comp
              (cap
          Nat.CutDeck.Desc.ext)) (by simpa using @Nat.CutDeck.Desc.small _ _ _ _ _)).2.trans <|
          Nat.pow_le_pow_left (by omega) _ R h.ready.vocabulary) ν d Nat.card_fin _ R h.count d) hv
          trans
      rw [← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right
      decide
      unfold Nat.patchBits
      omega : Nat.card A.output.R ≤ J B  M 6 «w») trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right
    decide
    unfold Nat.patchBits
    grind

/-! ## Factor bounds for clipping -/

-- 289
omit h in
theorem _root_.Nat.Window.factor_bound {s } («W» :
    b.Window s) r
    (hs : Q v r v K Small p.bits «w») (hc : Nat.card W.V ≤ 12*p.K) y :
    |W.part r y| ≤ J B  M p.C «w».patchBits := by
  trans J B M F p.bits «w» F Nat.card W.V
  let := Fintype.ofFinite W.V
  let := Fintype.ofFinite Q v r v |>.state
  unfold Nat.Window.part
  rw [Map.partition_eq]
  trans ∑ _s : Q v r v |>.state, T 1 ℤ
  refine Finset.abs_sum_le_sum_abs .. R Finset.sum_le_sum Local s J
  split
  exact LocalRule.abs_prod_wt hs s
  simp
  simp
  simp only [Fintype.card_eq_nat_card]
  exact_mod_cast LocalRule.card_states hs
  apply pow_le_pow_right₀ <| by decide
  rw [Grammar.Params.bits, mul_right_comm]
  exact Nat.mul_le_mul_right _ <| hc.mul_le_mul_left p.F K trans by
      unfold Grammar.Params.C; omega

theorem _root_.Grammar.Params.Correct.factor_count d : Fintype.card F A.J d ≤ J B  M p.C
    «w».patchBits := by
  simp
  exact h.count d R Nat.pow_le_pow_right (by decide) <| Nat.mul_le_mul_right _ <|
      by unfold Grammar.Params.C; omega
end
end
end
section
variable {«p» : Grammar.Params} {D I : Type} {b : I → ℕ}
    {L : Q i Nat.CutDeck F b i D p.rate p.K} (A : Q i V L i Catalog F Grammar.Extended D)
    {x : Q i Fin F b i → Bool}

/-- The fiber of new configurations over an old tuple. -/
abbrev _root_.Grammar.Step.Fiber (c : Q i L i K Cfg x i) := (i : I) → {«u» // V A i back «u» =
    c i}

variable {c : Q i V L i Cfg F x i}
  («P» : Q i V L i Exhibit F c i)

/-- Parts across all slabs. -/
abbrev _root_.Grammar.Step.Parts := (i : I) × V «P» i I
abbrev _root_.Grammar.Step.Parts.desc (s : Grammar.Step.Parts «P») := «P» s.1 |>.d s.2
abbrev _root_.Grammar.Step.Parts.stepJ s := A s.1 K «J» Grammar.Step.Parts.desc «P» s
abbrev _root_.Grammar.Step.Choices := Q s Grammar.Step.Parts.stepJ A «P» s
abbrev _root_.Grammar.Step.Parts.stepAlt s (t : Grammar.Step.Parts.stepJ A «P» s) := A s.1 |>.alt _
    t

def _root_.Grammar.Step.equiv : Grammar.Step.Choices A «P» ≃ Grammar.Step.Fiber A c :=
  (Equiv.piCurry μ i s Grammar.Step.Parts.stepJ A «P» mk i s).trans
    <| Equiv.piCongrRight ν i A i |>.equiv _

/-- The new tuple from choices. -/
abbrev _root_.Grammar.Step.Choices.nextTuple (z : Grammar.Step.Choices ..) i := A i |>.expand F «P»
    i (z mk i ·)
variable {«w» «Z» n N «S» «G» j} [Fintype I]

theorem _root_.Grammar.Step.parts_le : Fintype.card F Grammar.Step.Parts «P» ≤ p.q.grammarVolume c
    := by
  rw [Fintype.card_sigma]
  exact Finset.sum_le_sum (Local i «P» i |>.parts) R p.qpos.size_le_volume c

-- 310
theorem _root_.Grammar.Step.sum_mass : S s X Grammar.Step.Parts.desc «P» s mass p.q =
    p.q.grammarVolume c := by
  rw [Fintype.sum_sigma]
  congr with i
  simp [← V «P» i rows, Multiset.cutDeckFlat, Nat.Knit.mass,Multiset.map_bind,Multiset.sum_bind,
      Multiset.map_tab, Multiset.sum_tab]

-- 311
theorem _root_.Grammar.Step.sum_cost : S s X Grammar.Step.Parts.desc «P» s cost = Grammar.bill c :=
    by
  rw [Fintype.sum_sigma]
  congr with i
  simp [← V «P» i rows, Multiset.cutDeckFlat, Nat.Knit.cost,Multiset.map_bind,Multiset.sum_bind,
      Multiset.map_tab, Multiset.sum_tab]

theorem _root_.Grammar.Step.arity [SparseGenus] : p.rate * S s X Grammar.Step.Parts.desc «P» s «k»
    ≤ p.q.grammarVolume c := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum (J) R p.qpos.size_le_volume c
  intro i _
  let «P» := «P» i
  let L := L i
  let := c i
  let pid := L.part ∘ P.d.cutDeckPresent
  have := (L.guarantee (P.tab.symm ▸ this.valid) P.realized).2.bound 0 (SparseGenus.sparse mk 0
      names
      «u» hu _ by
        rw [P.panel.disk «u» mk hu.sum by
          intro d _
          apply hu.neg d
          simp, (by
          rw [List.eq_replicate_iff]
          use List.length_map ..
          intro x hx
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
          apply P hu.zero <| by simp at hd; obtain ⟨j,rfl⟩ := hd; simp
          simp : List.map «u» _ = List.replicate ..), Map.area_replicate_zero])
  rw [← P.tab, Function.card_tab]
  apply le_trans _ this
  apply Nat.mul_le_mul_left
  let mk e _ := Nat.Window.stub_bijective _ («p» := ν d pid d.1 ≠ pid J mk P.disk.flip d) μ i d
      L.outer_iff
      P.realized _ |>.symm.trans Res Function.cutDeckCross
  rw [Map.cross, ← Nat.card_congr e, Nat.card_sigma]
  simp
  rfl
variable {A} (h : Q i p.Correct «w» «Z» n «G» F A i)
include h

-- 315
theorem _root_.Grammar.Step.Choices.bill_next z :
    Grammar.bill W Grammar.Step.Choices.nextTuple A «P» z =
      S s p.tariff «w» «G» V s.desc «P» cost F V s.desc «P» mass p.q (Grammar.Step.Parts.stepAlt A
          «P» s F z
          s).e := by
  rw [Fintype.sum_sigma]
  apply rfl.sum_congr
  intro i _
  erw [Nat.Knit.cost,Multiset.map_bind,Multiset.sum_bind, Multiset.map_tab, Multiset.sum_tab]
  congr with j
  let := Fintype.ofFinite
  erw [Multiset.map_tab, Multiset.sum_tab]
  dsimp [Nat.CutDeck.Catalog.output]
  rw [Fintype.sum_eq_single Classical.ofNonempty]
  simp [V h i charge]
  simp_all

variable [HasOpenLift] [SparseGenus]
section
variable (hw : OVal «w») (ht : 4*p.a*p.K * S i b i ≤ N)
include hw ht

-- 322
theorem _root_.LT.lt.stepBounds («u» : Grammar.Step.Fiber A c) (ha : p.gate «w» N «G» |>.Accept j
    <| Grammar.bill J T «u») :
    p.a * p.q.grammarVolume J T «u» ≤ N ∧
      -p.depth «w» N ≤ (p.gate «w» N «G»).exponent j F Grammar.bill J T «u» := by
  let «P» i := Classical.choice w Nat.CutDeck.exhibit c i
  obtain ⟨z,rfl⟩ := Grammar.Step.equiv A «P» |>.surjective «u»
  change p.a * p.q.grammarVolume .. ≤ N ∧
    _ ≤ (p.gate ..).exponent j F Grammar.bill G z.nextTuple A «P»
  erw [z.bill_next «P» h, p.accept_sum, Grammar.Step.sum_mass, Grammar.Step.sum_cost] at ha
  obtain ⟨-,hv,hclip⟩ := ha
  rw [(by
    rw [Fintype.sum_sigma]
    apply rfl.sum_congr
    intro i _
    erw [Nat.Knit.mass,Multiset.map_bind,Multiset.sum_bind, Multiset.map_tab, Multiset.sum_tab]
    congr with i
    erw [Multiset.map_tab]
    rfl : Nat.grammarVolume .. = S s (Grammar.Step.Parts.stepAlt A «P» s F z s).mass p.q),
      Grammar.Step.Choices.bill_next «P» h, p.exponent_sum, Grammar.Step.sum_cost]
  let mk lower hi := hclip.high_bound (ν s h s.1 |>.alt .. |>.lower) F V Grammar.Step.parts_le «P»
      trans hv
      p.lpos G Nat.mul_pos (by decide) hw
  constructor
  have := hclip.2.1
  rw [Grammar.Params.B] at this hi
  have := Grammar.Step.arity «P» R hv
  have := Finset.sum_le_sum (s := Finset.univ) Local s X V h s.1 alt _ F z s shrink
  simp [Grammar.Params.B, ← neg_mul, Grammar.Params.allowance, Grammar.Params.low,
      Grammar.Params.high, Finset.sum_add_distrib,
    ← Finset.mul_sum, (by
    rw [Fintype.sum_sigma]
    exact rfl.sum_congr Local i «P» i |>.terms : S s X Grammar.Step.Parts.desc «P» s terms = S i b
        i), Grammar.Step.sum_mass
      «P»] at this
  grind
  unfold Grammar.Params.depth
  grind

end

theorem _root_.LT.lt.stepNear {«P»}: OVal «w» → S i b i ≤ N → Nat.GateOK «G» «S» → CostGate.Budgeted
    J V L full «G» x j p.q N «P» →
    Real.Near F Nat.diagonalErr M 2 N W «G».bundleValue J V L full x j (CostGate.bundleValue J V A
        output.full W p.gate «w» N «G» x j) :=
  by
  intro hw ht hg hb
  rw [Nat.Deck.bundle_eq, Nat.Deck.bundle_eq, Grammar.sum_pi_fiber J V A back]
  let «B» := Finset.univ.filter fun c : Q i L i K Cfg x i =>
    G.Accept j F Grammar.bill c ∧ Nat.grammarVolume p.q c ≤ N
  rw [← B.subset_univ.sum_subset .., ← B.subset_univ.sum_subset ..]
  refine Real.Near.sum_budget (n := 4 * «w».patchBits * N) J («k» := 2*«w»*N) J J
  intro c hc
  let mk ha hv := J receipt Finset.mem_filter.mp hc
  · let «P» i := Classical.choice w Nat.CutDeck.exhibit c i
    rw [← Grammar.Step.equiv A «P» |>.sum_comp]
    change P Real.Near S z (p.gate ..).coeff j F Grammar.bill W Grammar.Step.Choices.nextTuple A
        «P» z *
        ∏ i, V A i output.weight Res Grammar.Step.Choices.nextTuple
    simp_rw [Grammar.Step.Choices.bill_next «P» h, μ i j V A i output.weight_eq G V A i expand F
        «P» i j
        Res Grammar.Zipper.tab_present ((«P» i).inv.matches_glue _ _ G V A i tag F «P» i j
        V «P» i fits) ▸ P V «P» i inv.windowFactor ν v (h i).alt .. |>.small _,
            ν i V L i toDeck.weight_eq _
        V «P» i tab
          V «P» i realized ▸ P V «P» i inv.windowFactor ν v p.wide V h i ready _,
    Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Real.Near.sum_budget («k» := p.bits «w» * N) (n := p.C * «w».patchBits * N) J (by
        simp [Nat.Boundary, pow_mul, Finset.prod_pow_eq_pow_sum, Fintype.card_pi]
        apply Nat.pow_le_pow_right (by positivity)
        simpa [Fintype.sum_sigma] using p.rate_pos.le_mul_of_pos_left _ R Grammar.Step.arity «P» R
            hv) J
    intro y _
    have := p.B.clip_prod p.C p.L «w».patchBits N _ _ _ _ p.bpos (by unfold Nat.patchBits; omega)
        Res
        le_max_left (by simpa [CostGate.exponent, hg.top, hg.zero, add_comm] using ha «G».τ) F V
            Grammar.Step.parts_le «P» trans hv (ν s h s.1 |>.factor_count _) (ν s
        by
            let d := Grammar.Step.Parts.desc «P» s; exact_mod_cast d.W.factor_bound d.rule (k
                p.wide V h s.1
            ready _) F V d.card.trans_le d.small trans (by omega) p V y s.1 get s.2) (μ s t P
            Nat.Window.factor_bound
            ((h s.1).alt ..).small w ((h s.1).alt ..).size.trans (Grammar.Step.Parts.desc «P»
            s).small.mul_le_mul_left _
            p V y s.1 get s.2) ν
        s h s.1 |>.exact_expansion ..
    unfold Grammar.bill at ha
    simpa only [Finset.sum_filter, CostGate.coeff, Grammar.Params.accept_sum,
        Grammar.Params.exponent_sum,
      Grammar.Step.sum_cost «P», Grammar.Step.sum_mass «P», ha, hv, true_and, reduceIte, ite_mul,
          MulZeroClass.zero_mul, Grammar.bill,
          Fintype.prod_sigma, Int.cast_prod] using! this
    unfold Grammar.Params.C Grammar.Params.bits
    grind
  have hc i  := Nat.le_sub_of_add_le <| Nat.le_self_pow p.kpos.ne' _ R V h i ready.vocabulary
  have count := Grammar.card_soups hc (J P e Subtype.ext <| funext (Nat.Knit.Cfg.ext <|
      congrFun e ·)) fun
      c : «B» => p.qpos.size_le_volume c.1 R (Finset.mem_filter.mp c.2).2.2
  have := Finset.sum_le_sum (s := Finset.univ) Local i Nat.succ_le_of_lt V L i pos
  simp at this
  rw [Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.sub_add_cancel <| Nat.le_self_pow hw.ne' _, ← pow_mul] at count
  refine count.trans <| Nat.pow_le_pow_right (by decide) J
  nlinarith
  unfold Nat.patchBits
  nlinarith
  intro c _ hc
  let «P» i := Classical.choice w Nat.CutDeck.exhibit c i
  rw [← Grammar.Step.equiv A «P» |>.sum_comp]
  apply Finset.sum_eq_zero
  intro z _
  change (p.gate ..).coeff j F Grammar.bill G z.nextTuple A «P» * _ = 0
  simp [CostGate.coeff, Grammar.Step.Choices.bill_next «P» h, p.accept_sum, Grammar.Step.sum_mass,
      Grammar.Step.sum_cost]
  grind
  intro c _ hc
  erw [CostGate.coeff]
  split
  rename_i ha
  change G.Accept j F Grammar.bill c at ha
  simp [«B», ha] at hc
  by_contra hz
  simp [Finset.prod_eq_zero_iff] at hz
  have H i : E «u» V L i proj.cfg «u» = c i
  rw [← nonempty_subtype]
  by_contra! hi
  exact hz.2 i <| finsum_of_isEmpty _
  choose «u» hu using H
  obtain rfl := funext hu
  rw [Grammar.bill_proj] at ha
  rw [Grammar.volume_proj] at hc
  exact hc.not_ge G hb «u» ha
  simp
end
/-! ## The round schedule -/
section
variable («p» : Grammar.Params)

/-- Area allowance per slab, after `r` rounds. -/
def _root_.Nat.paramsArea m (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) r := 12^r *
    s.B m
section
variable (t) (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)
def _root_.Nat.paramsWidth r := 4096^r * s.B u t
def _root_.Grammar.Params.cap r := B p.K 2^r * s.B B t 50
end
def _root_.Nat.paramsDim r := 1 + 4*r
def _root_.Nat.paramsTerminals z (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) := s.N
    * s.B z
def _root_.Grammar.Params.quota z s r := p.a^ C s.T r * (Nat.paramsTerminals z s * s.B 1)

/-- All fixed-scale conditions we will need, on top of the graphical inputs
and patch and separator rules. The shrink factor will be `2^(m+1)`.
Bounds are checked directly at each round. -/
structure _root_.Grammar.Params.Plan m z t (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) e  where
  shrink : p.a = J B  u m
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^ s.B t ≤ 2^ s.B u t
  basic_width r : 12*p.K ≤ t.paramsWidth s r
  buffer_le_cap {r} : r ≤ s.T → p.buffer G t.paramsWidth s r ≤ p.cap t s r
  depth_ok {r} : r ≤ s.T → p.depth G t.paramsWidth s r W p.quota z s r ≤ s.D
  labels_ok {r d} : r ≤ s.T → d ≤ r.paramsDim →
    p.K.grammarOverhead e G m.paramsArea s r W p.cap t s r d ≤ 2^ t.paramsWidth s r
  patch r : p.CanPatch G t.paramsWidth s r
  dimensions : s.T.paramsDim ≤ s.B 1
  final_width : u p.K * t.paramsWidth s s.T ≤ s.B B t 100
  final_cap : p.cap t s s.T ≤ 2^ s.B 1
variable (m z t) (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)

/-! ## Iteration

All schedules depend only on parameters and round. We iterate simultaneously
over a library of slabs, but require the inequalities for *any* bundle from
that library.
-/

variable {«X» : Type} {b : «X» → ℕ}
  («S» : Nat.Slab.Each b)

structure _root_.Grammar.Params.Stage r where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ Nat.paramsDim r
  «G» : CostGate D
  ok : s.D.GateOK «G»
  U : Q x Nat.Kit ..
  well x : Nat.Kit.Well F U x p.K G t.paramsWidth s r W p.cap t s r W Nat.paramsArea m s r
  invariant {I } [Fintype I] (a : I → «X»)
      (ha : S i b F a i ≤ z.paramsTerminals s) x j : j ≤ 0 → Real.Near F Nat.diagonalErr W p.quota
          z s r
          (J B j * ∏ i,
          V «S» _ value F x i) W «G».bundleValue (ν i U <| a i) x j ∧
    «G».Budgeted (ν i U _) x j p.q W p.quota z s r (if r = 0 then True else ν v -s.D ≤ v)
attribute [instance] Grammar.Params.Stage.finite
section
variable {«p» m z t s «S» e } (π : p.Plan m z t s e)
include π

end

/-! ## Comparing costs at large scales -/

end
end

open Classical in
theorem _root_.PatchImpliesCompression.assemblyStep
    [HasPanelCert] [HasOpenLift] [SparseGenus] [HasSeparator] : PatchImpliesCompression := by
  intro patch m z t _
  let mk «K» receipt e hK sep := HasSeparator.scheme <| 12 * J B  u m
  let receipt «M» _ exp := patch «K»
  let «p» : Grammar.Params := .«mk» J B  u m «K» «M» (by simp) hK
  let mk «w» hw := Filter.eventually_atTop.mp <| exp p.L p.H p.ML <| p.ML.trans_le p.LH
  use m + t+50 + z + e + p.K + p.a + p.L + «w» + 4*p.a*p.K + 12*p.K +
    p.K*p.q^p.K + p.B + B p.H p.M*2 + p.K+1
  intro s hs
  have π : p.Plan m z t s e
  have hm : m ≤ s.T
  omega
  have ht : t+50 ≤ s.T
  omega
  have hK : p.K ≤ s.T
  omega
  have : s.T ≤ s.B 1
  diag_bound s
  have hlo r : s.B 1 ≤ t.paramsWidth s r :=
    s.B_mono (by omega) R Nat.le_mul_of_pos_left _ <| Nat.pow_pos <| by decide
  have slack «C» «Z» (h : «Z»+«C» ≤ s.B 1) {r} (hr : r ≤
      s.T) : «Z» + «C» * t.paramsWidth s r ≤ s.B B t 14
  rw [show t+14 = 1+(12+u t) by omega, s.B_add 1]
  apply le_trans _ eK h.mul_le_mul_right
  rw [add_mul]
  gcongr
  exact Nat.le_mul_of_pos_right _ <| s.B_pos _
  rw [s.B_add 12, s.B_eq 12, pow_mul]
  exact Nat.mul_le_mul_right _ <| hr.pow_le_pow_right <| by decide
  refine ⟨rfl, by omega, J, by grind, J, J, J, J,
    by diag_bound s, J, J⟩
  rw [s.B_eq m, ← pow_add, s.B_add]
  apply Nat.pow_le_pow_right <| by decide
  apply le_trans _ <| Nat.mul_le_mul_left _ (by diag_bound s [hm] : u M m s.T  ≤ s.B 1)
  exact Nat.add_le_add_right G Nat.le_mul_of_pos_left _ eK s.B_pos _
  intro r hr
  rw [Grammar.Params.buffer, Nat.patchBits, ← mul_assoc]
  exact P slack (by omega) hr R s.B_mono (by
      omega) R Nat.le_mul_of_pos_left _ <| Nat.pow_pos <| by
      omega
  intro r hr
  rw [Grammar.Params.depth, Nat.paramsWidth, Grammar.Params.quota, Nat.paramsTerminals,
    mul_assoc s.N, mul_left_comm _ s.N, mul_left_comm _ s.N, s.B_eq _, s.B_eq z]
  diag_bound s [hr, show p.L ≤ s.T by omega, show u t ≤ s.T by omega,
    show p.a ≤ s.T by omega, show z ≤ s.T by omega]
  intro r d hr hd
  apply le_trans _ <| Nat.pow_le_pow_right (by decide) <| hlo r
  rw [Grammar.Params.cap, Nat.paramsArea, s.B_eq m, s.B_eq _]
  diag_bound s [hm,ht,show e ≤ s.T by omega,hK,hr,hd]
  intro r
  exact hw _ <| X le_trans (by omega) F hlo r trans <| by unfold Nat.patchBits; omega
  simpa using slack _ 0 (by omega) le_rfl R s.B_mono <| by omega
  rw [Grammar.Params.cap, s.B_eq _]
  diag_bound s [hK,ht]
  intro _ b «S» hb hs
  suffices h : ∀ r ≤ s.T, Nonempty (p.Stage m z t s «S» r)
  let ⟨«u»⟩ := h s.T le_rfl
  refine ⟨.«mk» u.D F u.dim_le.trans π.dimensions u.G u.ok.slope u.ok.limit u.U (ν x u.well
    x |>.tiny π.final_width π.final_cap) J J⟩
  intro I _ a ha x j hj
  simpa [Grammar.Params.quota,Nat.paramsTerminals] using u.invariant a ha x j hj |>.1
  intro I _ a ha x j hj c
  change _ → _
  intro h
  have := u.invariant a ha x j hj |>.2
  simp [s.T_pos.ne',Grammar.Params.quota,Nat.paramsTerminals] at this
  let mk hv hd := this c h
  use p.qpos.size_le_volume c R hv, hd, by
      simpa [CostGate.exponent,u.ok.top,u.ok.zero,add_comm] using h u.G.τ
  intro r hr
  induction r
  refine ⟨Unit,
      by simp [Nat.paramsDim],
      Grammar.Init.gate,
      ⟨by tauto, by tauto, rfl, rfl⟩,
      ν x Nat.Slab.initKit _ F hb x <| hs x,
      ν x J,
      J⟩
  simpa [Nat.paramsWidth, Nat.paramsArea] using P π.initial.initWell _
  intro I _ a ha x j hj
  constructor
  simp [CostGate.bundleValue, Nat.Knit.cost, Nat.Slab.initKit, CostGate.Accept, Grammar.Init.gate,
      hj]
  simp_rw [ν i Grammar.Init.value _ w hb a i w hs a i]
  simpa [Fintype.prod_sum, Finset.mul_sum, CostGate.exponent] using! Real.Near.refl _ |>.mono <|
      Diagonal.err_nonneg _
  intro c _
  use le_trans (J) F V ha.mul_le_mul_right F s.B m trans J
  simp
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have := P Nat.Slab.initSize _ <| c i
  simp [Nat.Knit.mass, Nat.Slab.initKit]
  exact this R Nat.le_mul_of_pos_left _ <| hb _
  rw [Grammar.Params.quota, Nat.sub_zero, π.shrink, ← pow_mul, ← s.B_eq, mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [← s.B_add]
  apply s.B_mono
  omega
  rename_i r ih
  change r < s.T at hr
  let ⟨«u»⟩ := ih hr.le
  let mk sep hsep := sep G m.paramsArea s r
  have hb : Q x b x ≤ m.paramsArea s r
  intro x
  apply le_trans _ <| Nat.le_mul_of_pos_left _ <| Nat.pow_pos <| by decide
  apply le_trans _ V hs x size
  simpa using Nat.card_le_card_of_injective _ V «S» x panel.root_injective
  have hw := π.basic_width r
  have := p.kpos
  have hpos : OVal t.paramsWidth s r
  omega
  have reset x : E L Nonempty w L.full.Refines u.U x ∧ Nat.CutDeck.Ready L ..
  have h := u.well x
  have : NeZero <| b x := .«mk» V u.U x pos.ne'
  let ⟨cert⟩ := HasPanelCert.scheme G m.paramsArea s r F b x
  obtain ⟨send,hs,h₁,h₂⟩ := V u.U x sock.recode _
  let : Nat.Kit.Reset .. := .«mk» h cert sep send hs (by
        intro r i
        refine h₁ .. R V X le_trans (Nat.card_le_card_of_injective (ν r mk r h.heat r) cap congrArg
            Subtype.val) F h.records p.K mul_le_mul_right _ trans J
        rw [show 16 = J B 4 by decide, ← pow_add]
        apply Nat.pow_le_pow_right <| by decide
        grind) <| by
        intro r hr i
        refine h₂ r hr.le i R X Nat.mul_le_mul_right _ F h.records 0 trans J
        rw [show 8 = J B 3 by decide, ← pow_add]
        apply Nat.pow_le_pow_right
        decide
        omega
  exact receipt this.deck ⟨this.refines⟩ this.ready F hb x hsep <| π.labels_ok hr.le u.dim_le
  choose L ref ready using reset
  choose A h using ν x p.catalog F ready x F π.patch r u.G
  let refines x := Classical.choice <| ref x
  refine ⟨_,
      J,
      _,
      p.gate_ok u.ok hpos <| π.depth_ok hr.le,
      J V A output.full,
      J,
      J⟩
  simp
  apply Nat.add_le_add_right u.dim_le 4 |>.trans
  unfold Nat.paramsDim
  omega
  intro x
  simp only [Nat.paramsWidth, Grammar.Params.cap, Nat.paramsArea, pow_succ', mul_assoc]
  exact h x |>.well hw <| π.buffer_le_cap hr.le
  intro I _ a ha x j hj
  let mk hn hb := u.invariant a ha x j hj
  have eq : p.quota z s r = p.a * p.quota z s u r
  rw [Grammar.Params.quota, Grammar.Params.quota, show s.T - r = u C s.T u r by
      omega, pow_succ', mul_assoc]
  have ht : 4*p.a*p.K * S i b F a i ≤ p.quota z s r
  rw [mul_comm]
  exact Nat.mul_le_mul ha π.reserve R Nat.le_mul_of_pos_left _ <| Nat.pow_pos p.apos
  constructor
  rw [← show u.G.bundleValue (ν i V L F a i full) x j = u.G.bundleValue (ν i u.U F a i) x j by
    apply Fintype.sum_equiv F Equiv.piCongrRight ν i Equiv.ofBijective _ eK V refines F a i
        bijective
    simp [Nat.Kit.weight, Nat.Kit.Refines.wt]] at hn
  let := p.quota z s u r
  have hlt : this < p.quota ..
  exact eq ▸ lt_mul_of_one_lt_left G Nat.mul_pos F Nat.pow_pos p.apos G Nat.mul_pos G Nat.mul_pos
      s.N_pos eK s.B_pos eK s.B_pos <| by simp [π.shrink]
  have hnew := hpos.stepNear (ν i h _) F X Nat.le_mul_of_pos_left _ (by positivity)
      trans ht u.ok <| by
        intro
        let proj i := V refines F a i toProj
        rw [← Grammar.volume_proj proj, ← Grammar.bill_proj proj]
        exact hb _
  apply V V hn.mono F Diagonal.err_anti hlt trans w hnew.mono Diagonal.err_anti (by
      omega : this < _)
      mono
  simpa [two_mul, Nat.add_comm] using Nat.two_pow_mul_err_add 1 this |>.le
  have := π.depth_ok hr.le
  intro «u»
  let pr i := A F a i |>.output.proj
  rw [← Grammar.volume_proj pr, ← Grammar.bill_proj pr]
  intro ha
  let mk hv he := hpos.stepBounds (ν i h _) ht (ν i .«mk» _ rfl) ha
  use Nat.le_of_mul_le_mul_left F hv.trans eq.le p.apos, le_trans (by omega) he
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Bit bookkeeping: arithmetic

Derived rules for integer-valued and natural-valued signals. Intermediate
`Low` form tracks a shared derivation of a whole low segment. This allows
iterated sums without intermediate size assumptions: only the final result
needs a bound.

Uses `Int.testBit` (rooted in the natural binary API) throughout, with a
ripple step on `Int.bit`; raw finite words and signed values are linked too.
-/

open  Classical
variable {σ  α  I : Type}
  {«S» : Signals σ} {«w» «k» l m n }

def _root_.Function.lowBits : ℕ → FnZ σ → Signals σ := μ n x Set.range fun i : Fin n => ν s x s
    |>.testBit i

/-- One derivation of all the low `n` bits of `x`. -/
def _root_.Nat.Low «w»  («S» : Signals σ) «k» n x   := Nat.Makes «w» «S» «k» <| Function.lowBits n x

section
variable {x y : σ → ℤ}
theorem _root_.Nat.Low.mono : «w».Low «S» «k» n x → «k» ≤ l → Nat.Low «w» «S» l n x :=
    μ h hk Nat.Makes.mono h hk
section
variable (h : Nat.Low «w» «S» «k» n x)
def _root_.Nat.Low.congr (he : Q s x s = y s) := funext he ▸ h
theorem _root_.Nat.Low.empty : «w».Low «S» «k» 0 x := by
  apply Nat.Makes.stop
  intro _ mk i _; exact i.elim0
theorem _root_.LE.le.lowInput : x.lowBits n ⊆ «S» → «w».Low «S» «k» n x := ν hx Nat.Makes.stop
    <| hx.trans Set.subset_union_left
theorem _root_.Nat.Low.const a : «w».Low «S» «k» n k a :=
  by
  apply Nat.Makes.stop
  rintro _ ⟨i,rfl⟩; exact .inr mk _ rfl
def _root_.Nat.Low.bit {i } hi  := Nat.Makes.bit h mk G .«mk» i hi rfl
end
theorem _root_.Nat.Low.of_bit (h : ∀ i < n, «w».Bit «S» «k» ν s x s |>.testBit i) : Nat.Low «w» «S»
    M n «k» n x := by
  simpa [Nat.Low, Function.lowBits] using Nat.Makes.range fun i : Fin n => h i i.isLt

theorem _root_.Nat.Low.cons {a }: «w».Bit «S» l a → «w».Low «S» «k» n x → Nat.Low «w» «S» B l «k» u
    n ν s Int.bit F a s
    <| x s :=
  by
  intro ha h
  apply Nat.Makes.sub F ha.union h
  rintro _ ⟨⟨_ | i,hi⟩,rfl⟩
  simp
  right; use mk i hi.lt_of_succ_lt_succ, by simp

section
variable (h : Nat.Low «w» «S» «k» u n x)
include h
theorem _root_.Nat.Low.bodd : «w».Bit «S» «k» J V x bodd :=
  by
  apply V h.bit eK Nat.zero_lt_succ congr
  intro s
  let := x s
  simpa  [Int.bit_decomp] using this.div2.testBit_bit_zero this.bodd

theorem _root_.Nat.Low.div2 : «w».Low «S» «k» n J V x div2 := by
  apply h.sub
  rintro _ ⟨i,rfl⟩
  use i.succ, funext ν s by
    let := x s
    simpa  [Int.bit_decomp] using this.div2.testBit_bit_succ i this.bodd
end

variable (a b c )
def _root_.Bool.lowCarry := a && b || (a || b) && c
def _root_.Bool.parity := Bool.xor G Bool.xor a b c

section
variable (h : «w».Low «S» «k» n x) (g : Nat.Low «w» «S» l n y)
include h g
-- 34
theorem _root_.Nat.Low.add_carry {a } : «w».Bit «S» m a → «w».Low «S» B B B «k» l  m   M 2 n n ν s
    x s + y s + V a s toNat :=
  by
  have auxLemma «u» v c :
    Int.bit G u.bodd.parity v.bodd c B B u.div2 v.div2 X u.bodd.lowCarry v.bodd c toNat
    = «u» + v + c.toNat
  have h := «u».bodd_add_div2
  have g := v.bodd_add_div2
  cases hu : u.bodd <;> cases hv : v.bodd <;> cases c <;>
    simp [hu, hv, Int.bit_val, Bool.parity, Bool.lowCarry] at * <;> omega
  intro ha
  induction n generalizing «S» «k» l m x y a
  exact Nat.Low.empty
  rename_i n ih
  let := x.lowBits u n ∪ y.lowBits u n ∪ {a}
  have h' : «w».Low this 0 .. := LE.le.lowInput <| Set.subset_union_left.trans Set.subset_union_left
  have g' : «w».Low this 0 .. := LE.le.lowInput <| Set.subset_union_right.trans
      Set.subset_union_left
  have : «w».Bit this 0 a := .input w .inr Set.mem_singleton _
  apply Nat.Makes.trans F V h.union g union ha
  apply (X Nat.Low.cons W h'.bodd.map₃ g'.bodd this Bool.parity W ih h'.div2 g'.div2 W h'.bodd.map₃
      g'.bodd
      this Bool.lowCarry congr
      k auxLemma ..).mono
  omega

theorem _root_.Nat.Low.add : «w».Low «S» B B «k» l   M 2 n n ν s x s + y s := by
  simpa using h.add_carry g <| Bool.false.bitConst («k»:=0)
end

-- 38
theorem _root_.Nat.Low.mul: «w».Low «S» «k» n x → «w».Low «S» l n y → Nat.Low «w» «S» B B «k» l M M
    3 n n n ν s x s
    * y s:= by
  have auxLemma «u» v :
    Int.bit Bool.false M «u» v.div2 + (if v.bodd then «u» else 0) = «u» * v
  conv => rhs; rw [← v.bodd_add_div2, mul_add, mul_left_comm ..]
  simp [Int.bit_val, add_comm]
  intro h g
  induction n generalizing «S» «k» l y
  exact Nat.Low.empty
  rename_i n ih
  let «T» := x.lowBits u n ∪ y.lowBits u n
  have : «w».Low «T» 0 .. := Set.subset_union_right.lowInput
  apply Nat.Makes.trans F h.union g
  have hm : «w».Low «T» B B 0 0 u n u n ν s if V y s bodd then x s else 0
  apply Nat.Makes.trans <| (Set.subset_union_left.lowInput : «w».Low «T» 0 ..) |>.union this.bodd
  apply Nat.Low.of_bit («k»:=1) .. |>.mono
  omega
  intro i hi
  apply (V Nat.Bit.input w .inr Set.mem_singleton _ map₂
    (.input («k»:=0) <| .inl ⟨mk i hi,rfl⟩) μ b t if b then t else Int.testBit 0 i).congr
  grind
  apply (V X Nat.Low.cons (Bool.false.bitConst («k»:=0)) G ih (LE.le.lowInput <| by
    rintro _ ⟨i,rfl⟩; exact .inl mk i.castSucc rfl: «w».Low «T» 0 ..) this.div2 add hm congr k
        auxLemma ..).mono
  linarith

variable (t) {z : I → σ → ℤ}

end

/-! ### Signed arithmetic -/

section
variable {x y}
theorem _root_.Signals.Digits.low (h : «S».Digits «w» «k» x) n : «w».Low «S» M n «k» n x := .of_bit
    <| by tauto
theorem _root_.Signals.Digits.of_small (h : ∀ i < n+2, «w».Bit «S» «k» ν s x s |>.testBit i)
    (hx : Q s V x s natAbs ≤ J B n) : «S».Digits «w» «k» x := by
  intro i
  by_cases hi : i < n+2
  tauto
  apply (h u n <| by omega).congr
  intro s
  rw [testBit_hi F hx s <| by omega, testBit_hi F hx s <| by omega]

def _root_.Signals.Digits.of_low (h : Nat.Low «w» «S» «k» B n 2 x) hx  := Signals.Digits.of_small
    J k h.bit hx
variable (h : «S».Digits «w» «k» x) (g : «S».Digits «w» l y)
def _root_.Signals.Digits.add n (bd : Q s (x s + y s).natAbs ≤ J B n) :
    «S».Digits «w» M B n 2 B B «k» l  2 ν s x s + y s := by
  rw [Nat.mul_add, Nat.mul_add .., Nat.mul_comm _ 2]
  exact Signals.Digits.of_low w V h.low _ add g.low _ bd

-- 51
def _root_.Signals.Digits.sub n (bd : Q s (x s - y s).natAbs ≤ J B n) :
    «S».Digits «w» M B n 2 B B «k» l  3 ν s x s - y s := by
  rw [Nat.mul_add, Nat.mul_add .., Nat.mul_comm _ 3]
  refine Signals.Digits.of_low J bd
  let := n+2
  apply V X V h.low this add_carry (by
    apply Nat.Makes.trans F g.low this
    apply (Nat.Low.of_bit μ _ hi (Set.Subset.rfl.lowInput : «w».Low _ 0 ..) |>.bit hi |>.not.congr
        <| by simp).mono
    omega : Nat.Low «w» «S» B M this l this this J V y lnot) (Bool.true.bitConst («k»:=0)) congr (by
        intro s; cases y s <;> simp [Int.lnot] <;> omega) mono
  unfold this
  omega

def _root_.Signals.Digits.mul n (bd : Q s (x s * y s).natAbs ≤ J B n) :
    «S».Digits «w» M B n 2 B B «k» l   M 3 B n 2 ν s x s * y s := by
  rw [Nat.mul_add, Nat.mul_add .., Nat.mul_comm _ <| 3*B n 2]
  exact Signals.Digits.of_low w V h.low _ mul g.low _ bd

theorem _root_.Signals.Digits.neg (h : «S».Digits «w» «k» x) n (bd : Q s V x s natAbs ≤ J B n) :
    «S».Digits «w» M B n 2 B «k» 3 (-x ·) := by
  simpa using Int.digitsConst («k»:=0) 0 |>.sub h n <| by simp_all

def _root_.Signals.Digits.lt n
    (hx : Q s V x s natAbs ≤ J B n) (hy : Q s V y s natAbs ≤ J B n) :
    «w».Test «S» M B n 3 B B «k» l  3 ν s x s < y s := by
  have bd s : (x s - y s).natAbs ≤ J B  u n :=
    by grind
  apply (h.sub g _ bd <| n+2).test.congr
  intro s
  rw [testBit_hi F bd s <| by omega]
  simp

variable (t) {z : I → σ → ℤ}

theorem _root_.Finset.prod_sign (h : J Local i t «S».Digits «w» «k» F z i)
    (bd : J Local i t Q s X z i s natAbs ≤ 1) :
    «S».Digits «w» M t.card M 2 B «k» 6 (∏ i ∈ t, z i ·) := by
  apply Signals.Digits.of_low (n:=0)
  induction t using Finset.induction_on
  exact Nat.Low.const 1
  rename_i i t hi ih
  simp [hi.prod_insert, hi.card_insert_of_notMem]
  rw [Nat.succ_mul]
  apply V V X h i (by simp) low _ mul G ih (by simp_all) (by simp_all) mono
  omega
  intro s
  change Int.natAbsHom _ ≤ 1
  simp
  exact Finset.prod_le_one <| by tauto
end

section
@[simp] theorem _root_.Codec.len_signed n : n.codecSigned.len = n+2 := by
  change Nat.card eK Fin = _
  simp

variable {x }
theorem _root_.Codec.easy_signed_iff :
    V Nat.codecSigned n Easy «w» «S» «k» x ↔ «S».Digits «w» «k» J V x val :=
  ⟨ν h Signals.Digits.of_small (μ i hi h mk i hi) <| by grind,
   by tauto⟩

end

theorem _root_.Signals.Digits.eq {x y } (h : «S».Digits «w» «k» x) (g : «S».Digits «w» l y) n
    (hx : Q s V x s natAbs ≤ J B n) (hy : Q s V y s natAbs ≤ J B n) :
    «w».Test «S» M B n 2 B B «k» l  2 ν s x s = y s := by
  simpa using (Codec.Easy.eq (x:=(mk _ hx ·)) (y:=(mk _ hy ·)) F Codec.easy_signed_iff.mpr h F
      Codec.easy_signed_iff.mpr g)

/-! ### Naturals -/

/-- Specialization of `Digits` to naturals. -/
def _root_.Nat.NDigits «w» «S» «k»  (x : FnN σ)  := Signals.Digits «w» «S» «k» (x ·)

section
variable {x y}
section
variable (h : Nat.NDigits «w» «S» «k» x)
include h
theorem _root_.Nat.NDigits.cast : «S».Digits «w» «k» (x ·) := h

end
variable (h : «w».NDigits «S» «k» x) (g : Nat.NDigits «w» «S» l y)
include h g

theorem _root_.Nat.NDigits.lt n : (Q s x s ≤ J B n) → (Q s y s ≤ J B n) → «w».Test «S» M B n 3 B B
    «k» l  3 ν s x s < y
    s := by
  intros
  simpa using h.cast.lt g.cast n (by simpa) <| by simpa

end

/-! ### Unsigned words -/

section
@[simp] theorem _root_.Codec.len_fin m : m.codecFin.len = Nat.clog 2 m := by
  change Nat.card eK Fin = _
  simp

@[simp] theorem _root_.Codec.len_tiny α [Finite α] : V Codec.tiny α len = Nat.clog 2 F Nat.card α
    := Codec.len_fin _
variable {x }
theorem _root_.Codec.easy_fin_iff :
    V Nat.codecFin m Easy «w» «S» «k» x ↔ «w».NDigits «S» «k» J V x val := by
  refine ⟨μ h i J, by tauto⟩
  cases lt_or_ge i _
  rename_i hi
  exact h mk i hi
  rename_i hi
  exact Bool.false.bitConst.congr ν s V hi.finBit_hi _ symm

end

theorem _root_.Nat.NDigits.ofBits_iff {a : σ → Fin n → Bool} :
    «w».NDigits «S» «k» J w Nat.ofBits a ↔
    Q i Nat.Bit «w» «S» «k» J F a i := by
  use μ h i h i.val |>.congr k Nat.testBit_ofBits_lt ..
  intro h i
  change «w».Bit «S» «k» ν s Nat.ofBits _ |>.testBit i
  by_cases hi : i < n
  simp_all
  simpa [Nat.testBit_ofBits, hi] using Bool.false.bitConst

-- 96
theorem _root_.Codec.fast_fin m : Nat.codecFin m |>.Fast «w» <| B G Nat.clog 2 m 3*3 := by
  constructor
  simp; omega
  exact (V Nat.NDigits.ofBits_iff.mpr .coord lt (Int.digitsConst («k»:=0) m) _
      J V Nat.ofBits_lt_two_pow le k
      Nat.le_pow_clog (by decide) m).congr ν «u» (by
    constructor
    rintro ⟨x,rfl⟩
    exact Nat.ofBits_testBit .. R Nat.mod_le .. R x.isLt
    exact ν h mk G .«mk» _ h funext k Nat.testBit_ofBits_lt .. : «u» ∈ Set.range V Nat.codecFin m
        val
        ↔ Nat.ofBits «u» < m)

/-! ### Signed words -/

-- 98
-- 98
theorem _root_.Codec.fast_signed n : Nat.codecSigned n |>.Fast «w» <| 7*n+37 := by
  constructor
  simp
  omega
  have : J B n ≤ J B B n 2
  grind
  apply (V ((Nat.NDigits.lt (Int.digitsConst («k»:=0) _) (Nat.NDigits.ofBits_iff.mpr .coord :
      «w».NDigits _ 0 Nat.ofBits) _ this k Nat.ofBits_lt_two_pow _ |>.le).not.congr k not_lt).or
      ((Nat.NDigits.ofBits_iff.mpr
      J V Nat.Bit.coord not : «w».NDigits _ 1 _) |>.lt (Int.digitsConst («k»:=0) _) _ (k
          Nat.ofBits_lt_two_pow _ |>.le) this) congr ν «u» (by
    constructor
    rintro ⟨⟨a|a,ha⟩,rfl⟩
    exact Or.inl <| Nat.ofBits_testBit .. R Nat.mod_le .. R ha
    right
    simp  [Nat.codecSigned, Int.testBit, Nat.ofBits_testBit]
    exact Nat.mod_le .. |>.trans_lt ha
    rintro (hu|hu)
    use mk F Nat.ofBits «u» hu, funext k Nat.testBit_ofBits_lt ..
    use mk eK .negSucc hu, funext J
    intro T i eK Fin
    simp [Nat.codecSigned,Int.testBit] : «u» ∈ Set.range V Nat.codecSigned n val ↔
      Nat.ofBits «u» ≤ J B n ∨ Nat.ofBits _ < J B n) |>.symm).mono
  omega

/-! ### Packing and ordering -/

variable (c : Codec α)
def _root_.Codec.pos : c.idx ≃ c.len.Fin := Finite.equivFin _
def _root_.Codec.encNat : α ↪ Fin J B c.len where
  toFun a := ⟨Nat.ofBits (c.val a <| c.pos.symm ·), Nat.ofBits_lt_two_pow _⟩
  inj' a b e := by
    apply c.inj
    funext i
    simpa  using congrArg (·.val.testBit <| c.pos i) e

def _root_.Codec.embedFin (hm : J B c.len ≤ m)  := c.encNat.trans hm.castLEEmb
abbrev _root_.Codec.order  := LinearOrder.lift' c.encNat c.encNat.injective

variable {c x y }
theorem _root_.Codec.easy_encNat_iff :
    V Nat.codecFin _ Easy «w» «S» «k» J w c.encNat x ↔ c.Easy «w» «S» «k» x := by
  rw [Codec.easy_fin_iff]
  change «w».NDigits «S» «k» (ν s Nat.ofBits _) ↔ _
  rw [Nat.NDigits.ofBits_iff]
  constructor
  intro h i
  simpa using h <| c.pos i
  tauto

variable (h : c.Easy «w» «S» «k» x) (g : c.Easy «w» «S» l y)
include h g
-- 111
-- 111
theorem _root_.Codec.Easy.order_lt :
    «w».Test «S» M B c.len 3 B B «k» l  3 ν s c.order.lt F x s <| y s :=
  V Codec.easy_fin_iff.mp F Codec.easy_encNat_iff.mpr h lt w Codec.easy_fin_iff.mp
      Codec.easy_encNat_iff.mpr g _ (by omega) <| by omega

-- 112
-- 112
theorem _root_.Codec.Easy.order_le :
    «w».Test «S» u M B c.len 3 B B «k» l  3 ν s c.order.le F x s <| y s :=
  by
  letI := c.order
  exact Nat.add_comm «k» l ▸ g.order_lt h |>.not.congr k not_lt
end

section
open Classical

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# The two description formats for scalar expressions in the diagonal

* `Host`: contraction with a uniform tensor at each processor of
  a hypercube, thick cable on each edge, with a weighted sum over "pins".
* `Soup`: weighted enumeration of multisets of rows subject to
  additive global constraints, called "charges". (For instance,
  balancing message sends/receives.)

Both compute a scalar given the same external `Input`. This file
defines the formats and their semantics; complexity constraints on
formats are given separately.
-/

/-! Convenience lemmas: at most `(Nat.card α+1)^n` multisets of
cardinality ≤ n. -/

variable {α}
/-- Multiset of the non-padding symbols. -/
def _root_.Function.contents {I } [Fintype I] (v : I → Option α) : Multiset α := S i V v i elim 0
    ({·})

theorem _root_.Multiset.exists_contents m n : m.card ≤ n → ∃ v : n.Fin → Option α, v.contents = m
    := by
  intro h
  induction m using Multiset.induction_on generalizing n
  use k Option.none
  simp [Function.contents]
  rename_i a m ih
  simp at h
  cases n
  omega
  rename_i n
  let mk v hv := ih n <| by omega
  use Fin.cons F Option.some a v
  simp_all [Function.contents, Fin.sum_univ_succ]

def _root_.Multiset.encoderOfCardBound n {«P» : Multiset α → Prop} (h : J Q m «P» m.card ≤ n) :
    {m // «P» m} ↪ n.Fin → Option α := by
  choose v hv using fun m : {m // «P» m} => by
    apply m.val.exists_contents n
    grind
  exact mk v by
    intro a b e
    apply Subtype.ext
    grind

def _root_.Nat.finite_of_cardBound [Finite α] n {«P» : Multiset α → Prop} (h : J Q m «P» m.card ≤
    n) := Finite.of_injective _ X Multiset.encoderOfCardBound n h injective

variable (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)
/-- See file header. -/
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup where
  (Row Coord Key : Type)
  [row_fin : Finite Row] [coord_fin : Finite Coord] [coord_ne : Nonempty Coord]
  [key_fin : Finite Key]
  /-- Sparse charges emitted by each row -/
  charge : Row → Coord → ℤ
  /-- Sparse charges emitted by the input -/
  extCharge : s.pid → Bool → Coord → ℤ
  /-- Threshold a total charge must not exceed (0 or 1) -/
  threshold : Coord → Bool
  (exp weight : Row → ℤ)
  weight_bound : Q r |weight r| ≤ 1
  «cap» : ℕ
  /-- Grouping key (not needed to define soup value) -/
  key : Row → Key

attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.row_fin
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.coord_fin
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.coord_ne
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.key_fin

section
variable {s} («S» : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s) (m : Multiset
    S.Row)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.charges := m.map S.charge
    |>.sum

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.exponent := m.map S.exp |>.sum

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.weights := m.map S.weight
    |>.prod

variable (x : s.Input)
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Valid (m : Multiset
    S.Row)  where
  size : m.card ≤ S.cap
  lo : -s.D ≤ S.exponent m
  hi : S.exponent m ≤ 0
  charges : Q c S.charges m c + S «p» S.extCharge «p» F x «p» c ≤ V S.threshold c toNat

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Config x := {m // S.Valid x
    m}

instance : Finite <| S.Config x :=
  S.cap.finite_of_cardBound μ _ h h.size

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.term := T 2 ℝ ^ S.exponent m *
    S.weights m

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.val := ∑ᶠ m : S.Config x,
    S.term m.val

/-- `pinCounts x i` collects coefficients (net signed counts) at exponent `-i`. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.pinCounts (i : ℕ)  :=
  ∑ᶠ m : S.Config x, if S.exponent m.val = -i then S.weights m.val else 0

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.group «k»   := m.filter (S.key
    · = «k»)

/--
Group sparsity counts the nonempty groups plus, in each group, the number
of coordinates with nonzero net charge (from the group's rows).
-/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.sparsity :=
  ∑ᶠ «k», ((if S.group m «k» = 0 then 0 else 1) +
    Nat.card {c // S.charges G S.group m «k» c ≠ 0})

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.SmallA  where
  «cap» : S.cap ≤ s.N * s.B (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak + 10^20)
  sparse : Q x Q m S.Valid x m → S.sparsity m ≤ s.N * s.B C
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap
  group : Q x Q m S.Valid x m → Q «k» X S.group m «k» card ≤ s.B (10^950)

/-- Final size budget is below host bandwidth even allowing large overheads. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.SmallB  := S.cap ≤ s.N * s.B C
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak J C
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap 10

end
/-- A weighted pin with one extra selector bit for the constant summand. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Pin := Fin u s.D × Bool

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Cables := s.L.Fin → FnB s.n.Fin

/-- Flip pid in one hypercube dimension. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor : s.pid → s.L.Fin → s.pid
    := names «p» i j if j = i then ! «p» j else «p» j

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor_neighbor «p» i :
    s.neighbor G s.neighbor «p» i i = «p» := by
  funext
  simp_all [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor]

/-- Each cable is shared by its two processors in reverse order. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Paired (c : s.pid → s.Cables)  := ∀
    «p» i j, c «p» i j = c G s.neighbor «p» i i j.rev

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Wiring := {c  // s.Paired c}

/-- See file header. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host := s.pid → Bool → s.Pin →
    FnZ s.Cables

variable {s} («F» : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host s) (x : s.Input)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pinCounts (i : s.Pin)  := ∑ᶠ c
    : s.Wiring, ∏ «p», «F» «p» F x «p» i F c.val «p»

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.val := S i T 2 ℝ ^ J M T
    i.1.val ℤ * F.pinCounts x i
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Bit-complexity requirements on a Soup and Phase B specification

These are *local* formats. For example the number of charge coordinates
can be extremely large: we only require that all the *nonzero* charges at
an individual row can be specified together, through a sparse array with
correct sum. We also specify recognizers for the row, key, and coordinate
alphabets. This means the same object can be used:

* by a hypercube Host, where rows are densely packed across processors and
  checking the constraints involves sorting by coordinate;
* to synthesize a planar tensor evaluating a bounded-volume subsum, where
  brute force checks (e.g., visiting a coordinate once for each appearance)
  are also allowed;
* internally, transferring constraints to a new Soup through the recut.

We include the elementary calculus so across these uses the sparsity
and bit costs have the same definitions.
-/

open Classical
section
variable {«C» : Type*}
/-- A point mass in a charge vector. -/
def _root_.Int.postAt : «C» → ℤ → FnZ «C» := names c z x if x = c then z else 0
theorem _root_.Diagonal.postAt_apply  (a b : «C») z : Int.postAt a z b = if b = a then z else 0 :=
    rfl
@[simp] theorem _root_.Diagonal.postAt_zero  (a : «C») : Int.postAt a 0 = 0 := by
  ext; simp [Int.postAt]

/-- Size of support (for sparse charge vectors). -/
def _root_.Function.diagonalLoad (q : FnZ «C») := Nat.card {a // q a ≠ 0}
end

section
variable {«C» σ}
/--
A sparse charge-vector expression, with fixed arity. `dst` and `amount`
use a per-coordinate, per-bit cost as usual. `I` is a parameter so when
needed we can normalize it (see `Emits.pad`).
-/
structure _root_.Codec.Emissions (c : Codec «C») «w» «S» «k»
    (charge : σ → «C» → ℤ) (I : Type) [Fintype I] where
  dst : I → σ → «C»
  amount : I → σ → ℤ
  dst_easy : Q i c.Easy «w» «S» «k» <| dst i
  amount_easy : Q i «S».Digits «w» «k» F amount i
  small : Q i Q x X amount i x natAbs ≤ J B «k»
  spec : Q x charge x = S i Int.postAt G dst i x G amount i x

/-- Can emit sparse charges at cost budget `k`. -/
def _root_.Codec.Emits (c : Codec «C») «w»  («S» : Signals σ) «k» charge   :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ «k» ∧
    Nonempty (c.Emissions «w» «S» «k» charge I)
end

section
variable {s}
/-- pid and its associated input bit. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.inputCodec (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) : Codec <| s.pid × Bool := Codec.word _
    |>.prod Codec.bool

/-- Local description of a Soup. -/
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.FastData (A :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s) «w» «k» where
  row : Codec A.Row
  key : Codec A.Key
  coord : Codec A.Coord
  row_fast : row.Fast «w» «k»
  key_fast : key.Fast «w» «k»
  coord_fast : coord.Fast «w» «k»
  key_easy : key.Easy «w» row.src «k» A.key
  threshold_easy : «w».Bit coord.src «k» A.threshold
  weight_easy : row.src.Digits «w» «k» A.weight
  exp_small : Q r V A.exp r natAbs ≤ J B «k»
  exp_easy : row.src.Digits «w» «k» A.exp
  charge_emits : coord.Emits «w» row.src «k» A.charge
  ext_emits : coord.Emits «w» s.inputCodec.src «k» ν «p» A.extCharge «p».1 «p».2

variable (A : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Fast «w» «k»   := Nonempty <|
    A.FastData «w» «k»
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.FastA :=
    A.Fast F s.B 1000 p s.B 10^200
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.FastB :=
    A.Fast F s.B 30000 p s.B 10^600
end

/--
At all sufficiently large scales, any Soup meeting the phase-A
volume, key-sparsity and local complexity requirements can be
simultaneously approximated (mod 2) at every input by one meeting
the phase-B requirements.
-/
def _root_.PhaseB  :=
  E «T» Q s «T» ≤ s.T →
    ∀ A : s.Soup, A.SmallA → A.FastA →
      ∃ «B» : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s, B.SmallB ∧ B.FastB ∧ Q x
          Real.Near J C 1 4 F A.val x <| B.val x

/-! ## Emission calculus  -/

section
variable {σ «C»} {c : Codec «C»} {«S» : Signals σ}
  {«w» «k» q}

section
variable {I} [Fintype I]
theorem _root_.Codec.Emissions.emits : c.Emissions «w» «S» «k» q I → Fintype.card I ≤ «k» → c.Emits
    «w» «S» «k» q :=
  μ r h receipt I _ mk h .intro r
variable (r : c.Emissions «w» «S» «k» q I)
theorem _root_.Codec.Emissions.apply x b :
    q x b = S i if b = r.dst i x then r.amount i x else 0 := by
  conv => lhs; rw [r.spec x]
  simp
  rfl

theorem _root_.Codec.Emissions.hit {x a } : q x a ≠ 0 → E i a = r.dst i x := by
  intro ha
  by_contra hn
  apply ha
  exact r.apply .. R (by simp_all)

/-- Increasing cost budget. -/
def _root_.Codec.Emissions.mono  {k'} : «k» ≤ k' → c.Emissions «w» «S» k' q I := ν h ⟨r.dst,
    r.amount, ν i r.dst_easy i |>.mono h, ν i r.amount_easy i |>.mono h, μ i x r.small .. R
    h.pow_le_pow_right zero_lt_two, r.spec⟩

/-- Concatenate emissions without changing the per-slot cost. -/
def _root_.Codec.Emissions.add {«J» } [Fintype «J»] {q'} (r' : c.Emissions «w» «S» «k» q' «J») :
    c.Emissions «w» «S» «k» (ν x q x + q' x) <| I ⊕ «J» := by
  use Sum.elim r.dst r'.dst, Sum.elim r.amount r'.amount, Sum.rec r.dst_easy r'.dst_easy, Sum.rec
    r.amount_easy r'.amount_easy, Sum.rec r.small r'.small
  intro x
  simp [Fintype.sum_sum_type, ← r.spec, ← r'.spec]
end

section
section
variable (h : c.Emits «w» «S» «k» q)
include h
theorem _root_.Codec.Emits.congr {q'} (he : Q x Q b q x b = q' x b) :
    c.Emits «w» «S» «k» q' := funext J w funext he ▸ h
theorem _root_.Codec.Emits.mono {k'} : «k» ≤ k' → c.Emits «w» «S» k' q := by
  intro hk
  let mk I receipt _ hI ⟨r⟩ := h
  exact r.mono hk K emits hI.trans hk

end

section
variable [Nonempty «C»] (h : c.Emits «w» «S» «k» q)
include h
/-- Uniform arity (add amount-zero slots if necessary). -/
theorem _root_.Codec.Emits.padLE {n } (hn : «k» ≤ n) :
    Nonempty <| c.Emissions «w» «S» «k» q n.Fin := by
  let mk I receipt _ hI ⟨r⟩ := h
  let := Fin <| n - Fintype.card I
  let e : n.Fin ≃ I ⊕ this
  apply Fintype.equivOfCardEq
  simp [this, Nat.add_sub_of_le <| hI.trans hn]
  let := r.add (⟨cap Classical.ofNonempty, 0, k Codec.idx.const _, k Int.digitsConst _, cap
      Nat.zero_le _, by simp_all⟩ : c.Emissions «w» «S» «k» G Function.const _ 0 this)
  refine .intro ⟨this.dst ∘ e, this.amount ∘ e, k this.dst_easy _, k this.amount_easy _,
    k this.small _, ν x J⟩
  exact add_zero _ K symm.trans this.spec x R V e.sum_comp _ symm

def _root_.Codec.Emits.pad := h.padLE le_rfl
end
theorem _root_.Codec.Emits.zero : c.Emits «w» «S» «k» k 0 :=
  ⟨Empty,_, by simp,Empty.elim,Empty.elim, ν i i.elim, ν i i.elim, ν i i.elim, by simp⟩

theorem _root_.Codec.Emits.add (h: c.Emits «w» «S» «k» q) {q' k'}: c.Emits «w» «S» k' q' →
    c.Emits «w» «S» B «k» k' ν x q x
    + q' x :=
  by
  intro h'
  let mk I receipt _ hI ⟨r⟩ := h
  let mk «J» receipt _ hJ ⟨r'⟩ := h'
  apply V V r.mono Res Nat.le_add_right add F r'.mono Res Nat.le_add_left emits
  simpa using Nat.add_le_add hI hJ

/-- Sparse zero/unit postings need no separate representation. -/
theorem _root_.Codec.Easy.single {d z}: c.Easy «w» «S» «k» d → «S».Digits «w» «k» z → (Q x V z x
    natAbs ≤ J B «k») →
    1 ≤ «k» →
    c.Emits «w» «S» «k» ν x Int.postAt F d x <| z x :=
  fun hd hz hm hk => ⟨Unit,_, by simpa, d, z, hd, hz, hm, by simp⟩

theorem _root_.Codec.Emits.sum {I } [Fintype I] {f : I → σ → FnZ «C»} (h : Q i c.Emits «w» «S» «k»
    <| f i) :
    c.Emits «w» «S» M F Fintype.card I «k» (S i f i ·) := by
  have aux (s : Finset I) : c.Emits «w» «S» M s.card «k» (∑ i ∈ s, f i ·)
  induction s using Finset.induction_on
  simpa using Codec.Emits.zero ..
  rename_i i s ha ih
  simpa [ha.sum_insert, ha.card_insert_of_notMem, Nat.succ_mul, add_comm] using V h i add ih
  tauto

/-- Emit densely when there are at most `k` destination coordinates. -/
theorem _root_.Codec.Emits.dense [Fintype «C»] (hq : Q b «S».Digits «w» «k» J F q b)
    (hm : Q x Q b X q x b natAbs ≤ J B «k») : Fintype.card «C» ≤ «k» → c.Emits «w» «S» «k» q := ν hs
    ⟨«C», _, hs, ν b b, μ b x q .., ν b Codec.idx.const b, hq, (by tauto), k by
        ext; simp [Diagonal.postAt_apply]⟩

variable {D} {d : Codec D}
  (h : c.Emits «w» «S» «k» q)
/-- Transfer into a larger coordinate type, possibly state-dependently. -/
def _root_.Codec.Emits.embed (send : σ → «C» → D) (h_inj : Function.Injective.Each send)
    (h_easy : Q f c.Easy «w» «S» «k» f → d.Easy «w» «S» «k» ν x send x <| f x) q'
    (h_send : Q x Q a q' x G send x a = q x a)
    (h_zero : Q x Q b b ∉ Set.range F send x → q' x b = 0) : d.Emits «w» «S» «k» q' := by
  let mk I receipt _ hI ⟨r⟩ := h
  refine ⟨I,_,hI,_,
      r.amount,
      (h_easy _ <| r.dst_easy ·),
      r.amount_easy,
      r.small,
      ν x J⟩
  ext b
  simp  [ Diagonal.postAt_apply]
  by_cases hb : b ∈ Set.range F send x
  obtain ⟨a,rfl⟩ := hb
  simpa  [h_inj x |>.eq_iff, h_send] using r.apply ..
  grind [Finset.sum_eq_zero]

def _root_.Codec.Emits.inl (d : Codec D) :
    c.sum d |>.Emits «w» «S» «k» ν x Sum.elim F q x 0 := by
  apply h.embed _ k Sum.inl_injective
  exact μ _ hf hf.inl
  tauto
  simp

/-- Separate charges on disjoint unions. -/
theorem _root_.Codec.Emits.sumElim {q' k' } : c.Emits «w» «S» «k» q → d.Emits «w» «S» k' q' → V
    c.sum d Emits «w» «S»
    B «k» k' ν x Sum.elim F q x <| q' x :=
  by
  intro h h'
  apply V V h.inl d add (by
    apply h'.embed _ k Sum.inr_injective
    exact μ _ hf hf.inr
    tauto
    simp : c.sum d |>.Emits «w» «S» k' (Sum.elim 0 <| q' ·)) congr
  simp

/-- Magnitude bound. -/
def _root_.Codec.Emits.bound x a : X q x a natAbs ≤ «k» * J B «k» := by
  let mk I receipt _ hI ⟨r⟩ := h
  conv => lhs; rw [r.apply ..]
  exact Int.natAbs_sum_le .. R (Finset.sum_le_sum (g := J B «k») <| by
    intro
    split <;> simp [r.small]).trans <| by simpa
end
end

section support
variable {«C» D : Type*}
theorem _root_.Diagonal.load_eq_sum [Fintype «C»] (q : FnZ «C») : q.diagonalLoad = S a if q a ≠ 0
    then 1 else 0 :=
    by
  rw [← Finset.sum_filter]
  simp [Function.diagonalLoad,  Fintype.card_subtype]

variable [Finite «C»]
variable (q : «C» → ℤ)

theorem _root_.Diagonal.load_zero : Function.diagonalLoad (0 : FnZ «C») = 0 := by
  let := Fintype.ofFinite «C»
  simp [Diagonal.load_eq_sum]

theorem _root_.load_add_le (q q' : FnZ «C») : Function.diagonalLoad B q q' ≤ q.diagonalLoad +
    q'.diagonalLoad := by
  let := Fintype.ofFinite «C»
  simp only [Diagonal.load_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  grind [Pi.add_apply]

theorem _root_.load_postAt_le (a : «C») z : Function.diagonalLoad G Int.postAt a z ≤ 1 := by
  let := Fintype.ofFinite «C»
  rw [Diagonal.load_eq_sum, Finset.sum_eq_single_of_mem a <| Finset.mem_univ _]
  all_goals grind [Int.postAt]

theorem _root_.Diagonal.load_sum_elim [Finite D] (q : FnZ «C») (q' : FnZ D) :
    Function.diagonalLoad G Sum.elim q q' = q.diagonalLoad + q'.diagonalLoad := by
  let := Fintype.ofFinite «C»
  let := Fintype.ofFinite D
  simp [Diagonal.load_eq_sum, Fintype.sum_sum_type]
  rfl
end support

section
variable {s} {A : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s} {«w» «k»}

variable (d : A.FastData «w» «k»)
include d

end

/-!
## More emission calculus

Derived costs for:
* case splits,
* addressing,
* testing a whole sparse image is zero.

See `SoupFast`. As in `DSL`, correctness is required only for signals
on the state type. These lemmas are especially for use in the
second cut in the tensor diagonal; near-linear costs are not needed.
-/

variable {σ τ «C»} {«S» : Signals σ}
  {«w» «k» l m}
section
variable {c : Codec «C»} {q}
variable (h : c.Emits «w» «S» «k» q)

theorem _root_.Codec.Emits.comp {d : Codec τ} {q f } : c.Emits «w» d.src «k» q → d.Easy «w» «S» l f
    → c.Emits «w» «S»
    B M d.len l «k» J w q f :=
  by
  rintro ⟨I,_,hI,⟨r⟩⟩ hf
  have := «k».le_add_left <| d.len*l
  exact ⟨I,_,hI.trans this,_,_,ν i V r.dst_easy i comp hf,ν i V r.amount_easy i comp hf,cap r.mono
      this |>.small ..,k r.spec _⟩

/--
Conditional emissions: each branch may use a promise for the
states it applies to.
-/
theorem _root_.Nat.Test.emitsBy_cases {«P» } : «w».Test «S» «k» «P» → (c.Emits «w» F S.pull
    Subtype.val l fun s :
    {s // «P» s} => q s.val) → (c.Emits «w» F S.pull Subtype.val m fun s:
        {s // ¬ «P» s} => q s.val) →
    c.Emits «w» «S» u B B «k» l  m q :=
  by
  intro h yes no
  cases isEmpty_or_nonempty «C»
  exact Codec.Emits.zero.congr k isEmptyElim
  obtain ⟨y⟩ := yes.padLE (n := l+m) <| by omega
  obtain ⟨n⟩ := no.padLE (n := l+m) <| by omega
  refine receipt _ _ mk (by
      rw [Fintype.card_fin]; omega) ⟨⟨μ i s if a : «P» s then y.dst i mk s a else n.dst i mk s a, μ
          i s if a : «P» s then y.amount i mk s a else n.amount i mk s a, μ i t h.bitBy_cases F V F
          y.dst_easy i t congr (by simp_all) <|
              F n.dst_easy i t K congr
              by simp_all, μ i t h.bitBy_cases F V F y.amount_easy i t congr (by simp_all) <| F
        n.amount_easy i t K congr by simp_all, μ i s J, ν s J⟩⟩
  split
  exact y.small .. R zero_lt_two.pow_le_pow_right (by omega)
  exact n.small .. R zero_lt_two.pow_le_pow_right (by omega)
  by_cases a : «P» s
  simpa only [a, reduceDIte] using y.spec mk s a
  simpa only [a, reduceDIte] using n.spec mk s a

theorem _root_.Codec.Emits.ite {«P» } [DecidablePred «P»] (h : «w».Test «S» «k» «P»)
    {q' } : c.Emits «w» «S» l q → c.Emits «w» «S» m q' → c.Emits «w» «S»
        u B B «k» l  m ν s if «P» s then q s else q' s :=
  by
  intro g i
  refine h.emitsBy_cases J J
  clear i
  swap
  clear g
  all_goals
    first | let mk I receipt _ hI ⟨r⟩ := i | let mk I receipt _ hI ⟨r⟩ := g
    refine receipt I _ mk hI ⟨⟨ν i r.dst i ∘ Subtype.val,ν i r.amount i ∘ Subtype.val,ν i
        Codec.Easy.pull F
        r.dst_easy i Subtype.val, μ i j Nat.Bit.pull G r.amount_easy i j Subtype.val, cap r.small
            .., J⟩⟩
    intro s
    simpa [s.property] using r.spec s.val

def _root_.Codec.Emits.bound_two s a : X q s a natAbs ≤ J B  B «k» «k» := by
  rw [pow_add]
  exact h.bound .. R Nat.lt_two_pow_self.le.mul_le_mul_right _

def _root_.Nat.evalCost n «k» l := «k» * M B B «k» «k»  2 B B M n B B l «k»  2 «k» 3

/-- Checking a single destination (addressable in the state). -/
def _root_.Codec.Emits.eval {d } : c.Easy «w» «S» l d → «S».Digits «w» G c.len.evalCost «k» l ν s q
    s <| d s :=
  by
  intro hd
  have := h.bound_two
  let mk I receipt _ hI ⟨r⟩ := h
  simp_rw [r.apply]
  refine Signals.Digits.of_low (n:=B «k» «k») J ν s r.apply .. ▸ this ..
  have hh i := (Nat.Test.digitsIte w hd.eq r.dst_easy i F r.amount_easy i <| Int.digitsConst
      («k»:=0)
      0).low B B «k» «k» 2
  unfold Nat.evalCost
  apply Nat.Low.mono _ eK hI.mul_le_mul_right
  change P Nat.Low (Finset.univ.card * _) _ _
  induction (Finset.univ : Finset I) using Finset.induction_on
  exact Nat.Low.const 0
  rename_i i t hi ih
  simp [hi.sum_insert, hi.card_insert_of_notMem]
  rw [Nat.succ_mul]
  apply V V hh i add ih mono
  nlinarith

def _root_.Nat.zeroCost n «k» := «k» * u M B B «k» «k»  2 B W Nat.evalCost n «k» «k» 2

/-- Testing all destinations; no dependence on coordinate alphabet size
except code length. -/
theorem _root_.Codec.Emits.test_zero : c.Emits «w» «S» «k» q → «w».Test «S» F c.len.zeroCost «k» (q
    · = 0) := by
  intro mk I receipt _ hI ⟨r⟩
  have := r.emits hI
  apply ((Nat.Test.all ν i V this.eval F r.dst_easy i eq
    (Int.digitsConst («k»:=0) 0) _ (k this.bound_two ..) k Nat.zero_le _).mono
    <| Nat.mul_le_mul_right _ <| by simpa).congr
  simp [funext_iff]
  have := @r.hit
  grind
end

/-! ### Case splits on tagged codecs  -/

variable {α β} {c : Codec «C»} {a : Codec α} {b : Codec β}
/-- Promised case of a present option. -/
theorem _root_.Diagonal.get_present :
    a.Easy «w» F a.option.src.pull Subtype.val 0
      fun s : {x  // x.isSome} => s.val.get s.property :=
  Codec.Easy.of_some <| V Codec.easyId _ pull Subtype.val K congr by simp

variable {f }

theorem _root_.Nat.Bit.sumElim {g } : «w».Bit a.src «k» f → «w».Bit b.src l g → Nat.Bit «w» V a.sum
    b src u B «k»
    l G Sum.elim f g := by
  intro h i
  have := Codec.easyId («w»:=«w») («k»:=0) <| a.sum b
  apply this.isLeft.test.bitBy_cases (l:=«k») (m:=l) .. |>.mono
  simp
  apply V V h.comp (Codec.Easy.of_some (x:= ν s s.val.getLeft s.property) <| this.pull Subtype.val
      K getLeft?.congr by simp) mono (by simp) congr
  grind
  have hr (s : {s : α ⊕ β // ¬ s.isLeft}) : s.val.isRight
  grind
  apply V V i.comp (Codec.Easy.of_some (x:= ν s s.val.getRight F hr s) <| Iff.rfl.mp F this.pull
      Subtype.val |>.snd.congr J) mono (by simp) congr
  intro s
  have := hr s
  grind
  grind
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# The diagonal host (specification)

Ultimately any simple host would be compressible by a soup (given the
contradiction hypothesis of the tensor lower bound). Here we specify the
converse half of the diagonal: a single host universal enough to simulate
any such soup, and add one. More precisely given a soup there are input
bits (encoding local challenge tables for this soup) such that the host
has the same value plus one — where the soup is run on **the very same input**.

Construction outline:

* The host checks assignments of packed slots to processors.
* Additive charges check not only the simulated soup conditions but also
  permission for slot data according to the input bits. All these conditions
  are checked by distributed sorting.
* Permission tables will suffice: we can translate each simulated soup
  into a suitable table, using the local bit budget to keep the table index short.

This is a variant of the linked-processor universal simulation in the
stabilizer-rank reference. We go directly by local checking of trace
data (no general machine model).
-/

variable (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)
/-- Information supplied to a local tensor in addition to incident cables. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header := s.pid × Bool × s.Pin

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Invoc := s.Header × s.Cables

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pidCodec : Codec s.pid :=
    Codec.word _

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pinCodec : Codec s.Pin :=
    Nat.codecFin _ |>.prod Codec.bool

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.headerCodec : Codec s.Header :=
    s.pidCodec.prod <| Codec.bool.prod s.pinCodec

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cablesCodec : Codec s.Cables :=
    Function.Each.codecPi k Codec.word _

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.invocCodec : Codec s.Invoc :=
    s.headerCodec.prod s.cablesCodec

/-! ## Host codec bounds  -/

set_option exponentiation.threshold 6000

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid_len : s.pidCodec.len = s.L
    := by simp

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pin_len : s.pinCodec.len ≤ 2 *
    s.L + 2 := by
  rw [Codec.len_prod, Codec.len_bool, Codec.len_fin, Nat.succ_le_succ_iff,
    Nat.clog_le_iff_le_pow <| by
        decide, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N, ← pow_mul, s.L.mul_comm]
  grind

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.header_len : s.headerCodec.len
    ≤ 3 * s.L + 3 := by
  rw [Codec.len_prod, Codec.len_prod, Codec.len_bool, s.pid_len]
  have := s.pin_len
  omega

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cables_len : s.cablesCodec.len
    = s.L * s.n := by simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cablesCodec]

variable {«w»}
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_headerCodec :
    s.headerCodec.Fast «w» p s.B 10^9 :=
  by
  apply V (by
    apply Codec.fast_word _ |>.mono
    simp : s.pidCodec.Fast «w» s.L).prod F Codec.fast_bool.prod (by
    have := s.pin_len
    simp at this
    apply Codec.fast_fin _ |>.prod Codec.fast_bool |>.mono
    diag_bound s [this] : s.pinCodec.Fast «w» p s.B 10^8) mono
  diag_bound s

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_invocCodec :
    s.invocCodec.Fast «w» p s.B OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak + 10^9 :=
  by
  apply s.fast_headerCodec.prod (by
    apply (Codec.Fast.pi k Codec.fast_word _).mono
    simp ; diag_bound s : s.cablesCodec.Fast «w» p s.B
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak + 10^8) |>.mono
  diag_bound s

variable {s}
/-- Uncurried. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.run («F» :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host s) : FnZ s.Invoc
  | fee («p», b, i) c => «F» «p» b i c

/-- Local tensors are simple deterministic bounded signed tables. -/
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Fast («F» :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host s)  where
  bound «p» b i c : |«F» «p» b i c| ≤ 1
  digits : s.invocCodec.src.Digits F s.B 50 F s.B (10^1200) F.run

/-- Diagonalizing host specification. -/
def _root_.Diagonal.HostDiagonal  :=
  Q s ∃ «F» : s.Host, F.Fast ∧
    ∀ «S» : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s, S.SmallB → S.FastB → E x
        F.val x = 1 + S.val x
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Modular tensor diagonal: final step

The contradiction needs no optimization of parameters: both phases work
pointwise at every sufficiently large scale and preserve dependence on the
entire input (compression itself may be nonconstructive). Thus after doing
both phases we can set the input by diagonalization.

-/

def _root_.PhaseA  :=
  E «T» Q s «T» ≤ s.T →
    ∀ «F» : s.Host, F.Fast →
      ∃ A : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s, A.SmallA ∧ A.FastA ∧ Q x
          Real.Near J C 1 4 F F.val x <| A.val x

def _root_.CompressionImpliesPhaseA  := Diagonal.HasCompression → PhaseA
def _root_.Diagonal.CompressionImpliesPhaseB  := Diagonal.HasCompression → PhaseB
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Bit costs of reading and testing separator labels

Carry the length bound along with each encoded value. This lets the ordinary
DSL infer the total cost of a test directly from its constituents.
-/

section
structure _root_.Diagonal.Graded.Source σ where
  scale : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
  inputs : Signals σ

variable {σ α β I}
abbrev _root_.Diagonal.Graded.Source.gradedQuery («S» : Diagonal.Graded.Source σ) :=
    S.scale.mesoWidth.Test S.inputs
structure _root_.Diagonal.Graded.Source.Access («S» : Diagonal.Graded.Source σ) n (c : Codec α) x
    where
  len : c.len ≤ n
  easy : c.Easy S.scale.mesoWidth S.inputs n x

structure _root_.Diagonal.Graded.Source.Amount («S» : Diagonal.Graded.Source σ) n (x : σ → ℕ)  where
  bound : Q s x s ≤ J B n
  digits : S.scale.mesoWidth.NDigits S.inputs n x

variable {«S» : Diagonal.Graded.Source σ} {n m l : ℕ} {«P» : σ → Prop}
  {c : Codec α} {d : Codec β}
section
variable {x y}
theorem _root_.Diagonal.Graded.Source.Access.mono : «S».Access n c x → n
    ≤ m → «S».Access m c x := μ h le mk F h.len.trans le h.easy.mono le
theorem _root_.Diagonal.Graded.Source.Access.prod {z}: «S».Access n c x → «S».Access m d z →
    «S».Access B n m F c.prod d ν s (x s, z s) :=
  by
  intro h g
  constructor
  simp; exact Nat.add_le_add h.len g.len
  exact (h.easy.mono <| by omega).prod p g.easy.mono by omega

section
variable {z } (h : «S».Access n F c.prod d z)
include h
theorem _root_.Diagonal.Graded.Source.Access.fst : «S».Access n c J T z :=
  mk F (by simp : _ ≤ V c.prod d len).trans h.len h.easy.fst
theorem _root_.Diagonal.Graded.Source.Access.snd : «S».Access n d J X z :=
  mk F (by simp : _ ≤ V c.prod d len).trans h.len h.easy.snd
end
theorem _root_.Diagonal.Graded.Source.Access.get [Finite I] {z } (h : «S».Access n F
    Function.Each.codecPi c z) (i : I) :
    «S».Access n c J F z i := by
  use le_trans J h.len, h.easy.apply i
  exact Nat.card_le_card_of_injective (.«mk» i ·) J P he congrArg (·.2) he

def _root_.Diagonal.Graded.Source.Access.eq (h : «S».Access n c x) (g : «S».Access m c y) :=
  V h.easy.eq g.easy mono eK h.len.mul_le_mul_right

-- 22
theorem _root_.Diagonal.Graded.Source.Access.val {«k»} {x } : «S».Access n F Nat.codecFin «k» x →
    «S».Amount n J V x val := by
  intro h
  have := h.len
  simp [Codec.len_fin, Nat.clog_le_iff_le_pow] at this
  use by omega, Codec.easy_fin_iff.mp h.easy
end

section
variable {x y}
theorem _root_.Diagonal.Graded.Source.Amount.mono : «S».Amount n x → n ≤ m → «S».Amount m x := μ h
    le ⟨ν s h.bound s R
    le.pow_le_pow_right <| by decide, h.digits.cast.mono le⟩

-- 29
theorem _root_.Diagonal.Graded.Source.Amount.scale (h : «S».Amount n x) {«k» } : «k» ≤ J B m →
    «S».Amount M B B m n  2 B B 0 n   M 3 B B
    m n  2 («k» * x ·) := by
  intro hk
  have bd s : «k» * x s ≤ J B B m n
  simpa  [pow_add] using Nat.mul_le_mul hk <| h.bound s
  use ν s bd s R Nat.pow_le_pow_right (by decide) <| by grind, J
  simpa [Nat.NDigits] using Int.digitsConst («k»:=0) «k» |>.mul h.digits.cast B m n <| by grind

variable (h : «S».Amount n x) (g : «S».Amount m y)
include h g
theorem _root_.Diagonal.Graded.Source.Amount.add :
    «S».Amount M B u B n m   2 B B n m  2 ν s x s + y s := by
  have bd s : x s + y s ≤ J B u B n m
  rw [pow_succ, mul_two]
  exact Nat.add_le_add F V h.mono Res Nat.le_add_right bound s F V g.mono Res Nat.le_add_left bound
      s
  use ν s bd s R Nat.pow_le_pow_right (by decide) <| by grind, J
  simpa [Nat.NDigits] using h.digits.cast.add g.digits.cast u B n m <| by grind

def _root_.Diagonal.Graded.Source.Amount.lt :=
  h.digits.lt g.digits B n m (h.mono <| by omega).bound (g.mono <| by omega).bound
-- 34
theorem _root_.Diagonal.Graded.Source.Amount.le :
    «S».gradedQuery u M B B n m  3 B B n m  3 ν s x s ≤ y s :=
  Nat.add_comm n m ▸ g.lt h |>.not.congr k not_lt

theorem _root_.Diagonal.Graded.Source.Amount.eq : «S».gradedQuery M B B n m  2 B B n m  2 ν s x s =
    y s := by
  simpa using h.digits.cast.eq g.digits.cast B n m (by simpa using (h.mono <| by omega).bound) <|
      by simpa using (g.mono <| by omega).bound
end
end

/-!
## The separator tests in the DSL

They involve only bounded scans and arithmetic on unsigned quantities. We
assume (very generous) budgets; see `room` hypotheses in the final results
here.
-/

section

variable {«M» «Q» t σ} {«S» : Diagonal.Graded.Source σ}
abbrev _root_.Separator.Fast.port := Nat.codecFin 4
structure _root_.Diagonal.Graded.Source.Info «S» n {α } c (e : σ → Env α)  where
  self : Diagonal.Graded.Source.Access «S» n c (e · |>.self)
  nbr i : «S».Access n c ν s e s |>.nbr i |>.1
  side i : «S».Access n Separator.Fast.port ν s e s |>.nbr i |>.2

set_option exponentiation.threshold 6000
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) n := s.B <| 10^ B 24 n
local notation "K" => OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale
section
variable («M»)
/-- Codec for sum labels. -/
abbrev _root_.Nat.fastLabel := Nat.codecFin «M» |>.prod Separator.Fast.port
abbrev _root_.Nat.sumRow : Codec V Nat.roundSums «M» alphabet :=
  let := Nat.codecFin _
  «M».fastLabel.prod F this.prod this

abbrev _root_.Nat.fastHeader : Codec <| Nat.roundHeader «M» :=
  «M».codecFin.prod F V Nat.codecFin _ prod w V Nat.codecFin _ prod Function.Each.codecPi
      «M».codecFin

abbrev _root_.Nat.fastRound : Codec <| Nat.roundLabel «M» :=
  «M».fastHeader.prod F Function.Each.codecPi «M».sumRow
abbrev _root_.Nat.roundInput := V Nat.codecFin «M» prod F «M».codecFin.prod «M».fastRound
abbrev _root_.Nat.fastAlphabet t : Codec <| Nat.separatorLabel «M» t :=
  V Function.Each.codecPi «M».codecFin prod F Function.Each.codecPi «M».fastRound

abbrev _root_.Nat.fastInput t := V Nat.codecFin «M» prod F «M».fastAlphabet t
end

abbrev _root_.Separator.Fast.addPair n := B u B n n   2*B B n n  2

/-! ## Tree checks  -/

theorem _root_.Port.port_const (i : Port) : «S».Access 2 Separator.Fast.port i := mk
    Codec.len_port.le Codec.idx.const _

/-! ## Header stats and checks  -/

/-! ## Iteration  -/

theorem _root_.Separator.Fast.test {e} : «S».Info F K 9 G Nat.fastInput «M» t e → 1024 * «Q» ≤ 2 ^
    K 0 → t ≤ K 0 →
    «S».gradedQuery F K 34 ν «u» Separator.Test «Q» <| e «u» :=
  by
  intro h room time
  have zero : «S».Amount 1 k 0 := mk (by tauto) Int.digitsConst _
  have one : «S».Amount 1 k 1 := mk (by tauto) Int.digitsConst _
  have pick {n m x «P»} [DecidablePred
      «P»] : «S».gradedQuery n «P» → «S».Amount m x → «S».Amount u B B n m 1 ν s if «P» s then x s
          else 0
  intro h g
  constructor
  intro s
  split
  exact (g.mono <| by omega).bound s
  simp
  apply X h.digitsIte g.digits.cast zero.digits.cast congr
  simp
  have ad {n} {x : Port → FnN σ} (h : Q i «S».Amount n F x i) :
    «S».Amount w Separator.Fast.addPair Separator.Fast.addPair n (S i x i ·)
  simpa [Fin.sum_univ_four, add_assoc <| x .. + x ..] using V V h 0 add F h 1 add w V h 2 add h 3
  have aux {e } (h : «S».Info F K 14 «M».sumRow e)
    {r : FnB σ} (hr : «S».gradedQuery F K 14 (r · = Bool.true)) {«w»} : «S».Amount F K 24 «w» →
        «S».gradedQuery F K 28 ν s «M».roundSums.test F e s F r s F «w» s
  have : «S».gradedQuery F K 23 _
  have up i := h.nbr i |>.fst.fst.val.add one
  have:= Nat.Test.all ν i V V h.self.fst.snd.easy.eq_const i mono eK
      h.self.fst.snd.len.mul_le_mul_right imp w h.self.fst.fst.val.eq up i
  have chosen': «S».gradedQuery F K 18 ν s (e s).self.1.1.val = (V e s nbr (e
      s).self.1.2).1.1.1.val + 1 := by
    refine this.mono (by simp ; diag_bound S.scale) |>.congr J
    grind
  have := Nat.Test.all ν i V h.self.fst.fst.val.eq F up i imp F h.self.fst.snd.val.le
      i.port_const.val
  exact V (Nat.Test.all ν i h.self.fst.fst.val.le F up
      i).and F V hr.imp F V h.self.fst.fst.val.eq zero and w V h.self.fst.snd.easy.eq_const 0 mono
          h.self.fst.snd.len.mul_le_mul_right _ and w (p hr.not.congr by
            simp : «S».gradedQuery _ (r · = Bool.false)).imp chosen'.and this mono <| by
    simp
    diag_bound S.scale
  intro hw
  have read i : «S».Amount F K 18 ..
  have := h.nbr i |>.fst
  apply pick w V this.fst.val.eq zero not.and V h.side i eq this.snd V h.nbr i snd.fst.val |>.mono
  diag_bound S.scale
  apply (V this.and F h.self.snd.fst.val.eq w
      hw.add ad read and w V hr.imp F h.self.snd.snd.val.eq h.self.snd.fst.val and
      Nat.Test.all ν i h.self.snd.snd.eq V h.nbr i snd.snd).mono
  simp
  diag_bound S.scale
  have load {a} (h : «S».Access F K 12 «M».fastHeader a) : «S».Amount F K 14 ..
  apply h.snd.snd.fst.val.scale (by omega : «Q» ≤ 2 ^ K 0) |>.add h.snd.fst.val |>.mono
  diag_bound S.scale
  have this {e} (h : «S».Info F K 11 «M».roundInput e) : «S».gradedQuery F K 31 ν «u»
      Separator.Round.Test «Q» <| e «u»
  let := ν «u» V e «u» map ν r fee r.2.1 r.2.2.1
  have info : «S».Info F K 12 _ this :=
    ⟨h.self.snd.fst.prod h.self.snd.snd.fst |>.mono <| by diag_bound S.scale,
      ν t by
    apply h.nbr t |>.snd.fst.prod V h.nbr t snd.snd.fst |>.mono
    diag_bound S.scale,
      ν t by
    apply h.side t |>.mono
    diag_bound S.scale⟩
  have weight s : «S».Amount F K 24 ν «u» Separator.Round.Stat.roundWeight «Q» F this «u» s
  have h := info
  cases s
  apply one.mono
  diag_bound S.scale
  rename_i s
  have j t := h.nbr t |>.fst
  have chosen t := h.self.fst.eq F j t |>.not.and (by
    rcases s with _| («k»|(«k»|«k»))
    exact Nat.Test.const True
    apply j t |>.val.lt V h.self.snd.snd.snd.snd.get «k» val |>.mono
    diag_bound S.scale
    apply V V j t eq F h.self.snd.snd.snd.snd.get «k» mono
    diag_bound S.scale
    have la := load h.self.snd
    have := load V h.nbr t snd
    apply V V V j t eq F h.self.snd.snd.snd.snd.get «k» and F V V la.lt this or w V this.eq la
        and V j t val.lt h.self.fst.val and w (V h.nbr t snd).fst.eq j t mono
    diag_bound S.scale : Diagonal.Graded.Source.gradedQuery «S» F K 19 ν «u» Fin.counts «Q» (this
        «u»).self.1 (this
        «u»).self.2 (V this «u» nbr t).1.1 (V this «u» nbr t).1.2 s)
  apply (ad ν t pick F chosen t one).mono
  diag_bound S.scale
  have rows s : «S».Info F K 12 _ ν «u» V e «u» map ν r fee r.2.1 F r.2.2.2 s :=
    ⟨V h.self.snd.fst.prod F h.self.snd.snd.snd.get s mono <| by diag_bound S.scale,
      ν t by
    apply V V h.nbr t snd.fst.prod F V h.nbr t snd.snd.snd.get s mono
    diag_bound S.scale,
      info.side⟩
  have : «S».gradedQuery F K 24 _
  have hz s := rows s |>.self.snd.snd.snd.val
  have ok «k» := V load info.self.snd lt F V hz w Option.some Separator.Round.eligible «k» scale
      room
  apply (V info.self.snd.snd.fst.val.eq F hz Option.none and w V info.self.snd.snd.snd.fst.val.eq w
      hz Option.some Option.none and V Nat.Test.all (fun («k» : Separator.Trial) => (by
      have room : 1024 ≤ 2 ^ K 0
      diag_bound S.scale
      have idx := info.self.snd.snd.snd.fst.val.scale <| k.isLt.le.trans room
      have := info.self.snd.snd.snd.fst.val.eq zero
      apply V V this.imp F V info.self.snd.snd.snd.snd.get «k» eq info.self.fst and w this.not.imp
          V V V hz F Option.some «k».less scale room le idx and w idx.lt V V hz F Option.some
          «k».less add w hz Option.some «k».roundMass scale room mono
      diag_bound S.scale : Diagonal.Graded.Source.gradedQuery «S» F K 18 _)) and w V V Nat.Test.all
          J V ok not and F info.self.snd.fst.eq info.self.fst or Nat.Test.ex ν «k» V ok «k» and
          w V info.self.snd.fst.eq F info.self.snd.snd.snd.snd.get «k» and Nat.Test.all ν l V ok l
          imp <| Nat.Test.const («k»:=0) <| «k» ≤ l).mono
  simp
  diag_bound S.scale
  apply V (Nat.Test.all ν t info.nbr t |>.fst.eq info.self.fst |>.imp <|
      info.self.snd.eq V info.nbr t snd).and F (Nat.Test.all ν s aux (by
        let := rows s
        have next i : «S».Access F K 14 .. :=
          let g := this.nbr i |>.snd.prod F this.side i
          let d := this.nbr i |>.fst.eq info.self.fst
          ⟨g.len.trans <| by diag_bound S.scale,
            X g.easy.ite d V this.self.snd.prod i.port_const easy mono <| by diag_bound S.scale⟩
        use this.self.snd.mono <| by diag_bound S.scale, ν i V next i fst, ν i V next i snd) ((V
            h.self.fst.eq h.self.snd.fst mono <| by diag_bound S.scale).congr
        <| by
            simp : «S».gradedQuery _ ν «u» Decidable.decide ((e «u»).self.1 = (e «u»).self.2.1) =
                Bool.true) F weight s).and this mono
  simp
  diag_bound S.scale
  have rd i : «S».Info F K 11 _ ν «u» V e «u» map ν r (r.1, r.2.1 i.castSucc, r.2.2 i) :=
    ⟨V h.self.fst.prod w V h.self.snd.fst.get i.castSucc prod h.self.snd.snd.get i mono
      <| by diag_bound S.scale,
      ν j by
    apply h.nbr j |>.fst.prod w V V h.nbr j snd.fst.get i.castSucc prod V h.nbr j snd.snd.get i
        |>.mono
    diag_bound S.scale,
      ν j by
    apply V h.side j mono
    diag_bound S.scale⟩
  apply (V V h.self.snd.fst.get 0 eq h.self.fst and <| Nat.Test.all
    ν i V this F rd i and
      <| V h.self.snd.fst.get i.succ eq V h.self.snd.snd.get i fst.fst).mono
  simp
  diag_bound S.scale [time]

/-!
## Mesoscopic separator

Apply the local separator scheme at an intermediate scale, with a cheap
test. Combined with the bounded-scale scheme this supports two-stage
diagonalization.
-/

theorem _root_.Separator.Fast.meso s : Nonempty <|
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.MesoScheme s := by
  let «M» := s.mesoNames
  let t := 4096 * (10^905 * s.T)
  let := 2 ^ s.fastCost 0
  have room : u M 4 «M»  ≤ this
  diag_bound s
  have time : u t ≤ s.fastCost 0
  diag_bound s
  have fin m (hk : m ≤ this) : m.codecFin.Fast s.mesoWidth F s.fastCost 1
  apply Codec.fast_fin m |>.mono
  diag_bound s [(Nat.clog_le_iff_le_pow <| by decide).mpr hk]
  have name := fin «M» <| by omega
  have : V «M».fastAlphabet t Fast s.mesoWidth F s.fastCost 8
  have := fin u M «M» 4 <| by omega
  apply ((Codec.Fast.pi k name).prod <| Codec.Fast.pi k V name.prod w (fin _ <| by
    omega).prod X fin _ room prod (Codec.Fast.pi k name) prod <| Codec.Fast.pi k name.prod
      Codec.fast_port |>.prod <| this.prod this).mono
  simp
  diag_bound s
  refine .intro ⟨LE.le.separatorScheme «M» _ _ (by diag_bound s) (by diag_bound s)
      (by diag_bound s : 1025 ^ t *
    u M (s.B <| 10^902) 4 ≤ s.mesoSize), _, this.mono <| by diag_bound s, J, J⟩
  exact Codec.easyId Res Nat.fastAlphabet |>.fst.apply _
  let src := «M».fastInput t |>.env.src
  have easy : Nat.fastInput .. |>.env.Easy s.mesoWidth src F s.fastCost 9 id := Codec.easyId _
  have := (name.prod this |>.mono (k' :=
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost s 9) <| by diag_bound s).len_le
  apply Separator.Fast.test (⟨.«mk» this easy.self, ν i mk this easy.nbr i |>.fst, ν i
      ⟨Codec.len_port.le.trans
      <| by diag_bound s,easy.nbr i |>.snd⟩⟩: Diagonal.Graded.Source.Info ⟨s,src⟩ ..) (by
      diag_bound s) F Nat.le_of_lt time |>.mono
  diag_bound s
end
end

open Classical

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Socket balance by soup charges

-/

variable {«K» «X» : Type}
def _root_.Prod.diagonalPulse («k» : Socket «K»)  := Int.postAt «k» 1 + Int.postAt k.swap J M 1

variable (sock : «X» → Port → Socket «K»)
/-- Charges contributed by a row of sockets. -/
def _root_.Function.socketCharge x   := S «p» Prod.diagonalPulse G sock x «p»

theorem _root_.socketCharge_le_iff m :
    (Q «k» V m.map sock.socketCharge sum «k» ≤ 0) ↔ Multiset.Bal sock m := by
  have auxLemma  (s : Multiset _) («k» : Socket «K») :
    V s.map Prod.diagonalPulse sum «k» = s.count «k» - s.count k.swap
  induction s using Multiset.induction_on
  simp
  simp [Multiset.count_cons, Prod.diagonalPulse, Diagonal.postAt_apply]
  grind
  simp_rw [(by
    simp  [Function.sockets, Multiset.map_bind, Multiset.sum_tab]
    rfl : V m.map F Function.socketCharge sock sum = (Function.sockets .. |>.map
        Prod.diagonalPulse).sum)]
  rw [Multiset.Bal, Multiset.InBal, Multiset.ext]
  have H («k» : Socket «K») := (Function.sockets sock m).count_map_eq_count' Prod.swap
      Prod.swap_injective k.swap
  grind

theorem _root_.LE.le.emits_socketCharge {c : Codec «K»} {«w»} {«S» : Signals «X»} {«k»} {sock }
    (hs : Q «p» c.prod c
        |>.Easy «w» «S» «k» J F sock «p») : 1 ≤ «k» → V c.prod c Emits «w» «S» M 4 B
        «k» «k» F Function.socketCharge sock := ν hk Codec.Emits.sum ν «p» Codec.Emits.add
    (Codec.Easy.single F hs «p» F Int.digitsConst 1 (by grind) hk)
    <| Codec.Easy.single F V hs «p» snd.prod V hs «p» fst eK Int.digitsConst
      (by grind) hk

/-! ## Sparsity across groups -/

theorem _root_.Diagonal.sum_filter_post {Y «M» } [AddCommMonoid «M»] (m : Multiset Y)
    «p» [DecidablePred «p»] (f : Y → «M») :
    (m.filter «p» |>.map f).sum = (m.map ν y if «p» y then f y else 0).sum := by
  induction m using Multiset.induction_on
  simp
  simp_all [Multiset.filter_cons]
  split <;> simp_all

theorem _root_.Map.Match.socketCharge_sparse
    {«V» Y : Type} [Finite «K»] [Finite «V»] {«G» : Map «V»} [Fintype Y] {sock : «X» → Port → Socket
        «K»}
    {f } (key : «X» → Y) : G.Match G Function.onPorts sock f → S y Function.diagonalLoad
        (Function.multisetTab f |>.filter (key · = y)|>.map
      <| Function.socketCharge sock).sum ≤
      Nat.card {d  // key F f d.1 ≠ key F f J mk G.flip d} * 2 := by
  intro h
  let := Fintype.ofFinite «V»
  let q (d : Dart «V») := key <| f d.1
  let m d := Prod.diagonalPulse <| Function.onPorts sock f d
  have hm d : m F G.flip d = -m d
  unfold m
  rw [h d]
  ext
  simp [Prod.diagonalPulse, Diagonal.postAt_apply]
  grind
  let «tail» d := if q d ≠ q F G.flip d then m d else 0
  have cyc y :
      (Function.multisetTab f |>.filter (key · = y)|>.map
        <| Function.socketCharge sock).sum = S d if q d = y then «tail» d else 0
  calc
    _ = S d if q d = y then m d else 0 := by
      rw [Diagonal.sum_filter_post, Multiset.map_tab, Fintype.sum_prod_type]
      congr with v
      by_cases hv : key F f v = y <;> simp [q, hv]
      rfl
    _ = _ := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      apply neg_eq_self.mp
      rw [← Finset.sum_neg_distrib]
      apply Fintype.sum_equiv eK G.involutive.toPerm
      intro d
      simp [«tail», hm]
      grind
  simp_rw [cyc]
  apply (Finset.sum_le_sum cap Finset.le_sum_of_subadditive _ Diagonal.load_zero.le load_add_le
      ..).trans
  rw [Finset.sum_comm]
  calc
    _ ≤ S d if q d ≠ q F G.flip d then 2 else 0 := by
      apply Finset.sum_le_sum
      intro d _
      simp [apply_ite Function.diagonalLoad, Diagonal.load_zero]
      unfold «tail»
      split
      exact load_add_le .. K trans Nat.add_le_add Res load_postAt_le <| load_postAt_le ..
      simp [Diagonal.load_zero]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
