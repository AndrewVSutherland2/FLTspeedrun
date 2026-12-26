import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
noncomputable section
variable {D₁ : Type}
section
open Finset
-- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Real.Near ε (x : ℝ) y := ∃ z : ℤ, |x - y - ν z| ≤ ε
def _root_.Nat.diagonalErr n := (T 2 ℝ ^n)⁻¹
theorem _root_.Diagonal.err_nonneg n : Z Nat.diagonalErr n := by
  unfold Nat.diagonalErr
  positivity
theorem _root_.Diagonal.err_anti : Antitone Nat.diagonalErr :=
  J P h inv_anti₀ By.positivity <| pow_le_pow_right₀ By.norm_num h
theorem _root_.Nat.two_pow_mul_err_add m n : Q m * Nat.diagonalErr B m n = n.diagonalErr := by
  rw [Nat.diagonalErr, pow_add, mul_inv, mul_assoc.infer3.symm, mul_inv_cancel₀, one_mul]
  rfl
  norm_num
theorem _root_.Real.Near.refl x : Real.Near 0 x x := by
  use 0
  simp
variable {ε δ x y z} [Fintype D₁] («B» «L» «w» N : ℕ) (d : ℤ) (e : FnZ D₁)
theorem _root_.Real.Near.mono : ε.Near x y → ε ≤ δ → Real.Near δ x y := μ h he mk h.choose
    h.choose_spec.trans he
theorem _root_.Real.Near.trans : ε.Near x y → δ.Near y z → Real.Near B ε δ x z := by
  rintro ⟨a⟩ ⟨b⟩
  use a+b
  grind
theorem _root_.Real.Near.sum_budget {f g : FnR ε} {n m «k»}: (J Local i δ n.diagonalErr.Near F
    f i F g i) → δ.card ≤ Q «k» → «k» + m ≤ n → m.diagonalErr.Near (L i δ F f i) L i δ F g
    i := by
  intro h hcard hcost
  choose! z hz using h
  use ∑ i ∈ δ, z i
  simp only [Int.cast_sum, Finset.mul_sum, Finset.sum_sub_distrib.infer2.symm]
  apply (Finset.abs_sum_le_sum_abs.infer2 R Finset.sum_le_sum hz).trans
  simp
  apply le_trans _ V «k».two_pow_mul_err_add m le
  have : Z n.diagonalErr := by
    unfold Nat.diagonalErr
    positivity
  gcongr
  exact_mod_cast hcard
  exact Diagonal.err_anti hcost
local notation "μ" => -«L»*«w»
def _root_.Nat.Clip := (μ)*N ≤ d ∧ «B» * #{i | 2*e i ≤ μ} ≤ N ∧ d + S i e i ≤ 0
instance : Decidable <| Nat.Clip «B» «L» «w» N d e := inferInstanceAs p Decidable _ ∧ _
variable {«B» «L» «w» N d e}
theorem _root_.Nat.Clip.high_bound : Nat.Clip «B» «L» «w» N d e → (Q i μ ≤ e i) →
    Fintype.card D₁ ≤ N → OVal «L» → OVal «w» → -2*«L»*«w»*N ≤ d + S i e i ∧ «B» * #{i |
        ν «B»*«L»*«w»
        ≤ e i} ≤ N := by
  intro h he hc hL hw
  let bit := ν T «B» ℤ *«L»*«w»
  have : (S i μ (bit ≤ e i) bit ≤ S i B F e i M «L» «w»)
  apply sum_le_sum
  grind
  rw [← sum_filter] at this
  simp [sum_add_distrib] at this
  have := mul_le_mul_of_nonneg_left (show T F Fintype.card D₁ ℤ ≤ N by omega) (by
    positivity : Z T «L» ℤ *«w»)
  constructor
  have : Z #{i | bit ≤ e i}*bit
  positivity
  linarith [h.1]
  rw [Int.ofNat_le.symm, Int.natCast_mul]
  apply le_of_mul_le_mul_left _ <| show OVal T «L» ℤ *«w» by positivity
  linarith [h.1, h.2.2]
theorem _root_.Nat.clip_prod [DecidableEq D₁] {«J» : TyOn D₁} [Fintype.Each «J»] «B» «C» «L» «w» N d
    (e v : (i : D₁) → «J» i → ℤ) (x : FnR D₁) : OVal «B» → OVal «w» → 8*«B»*B «C» 2 ≤ «L» → d ≤ 0 →
        Fintype.card D₁ ≤ N → (Q i Fintype.card F «J» i ≤ J B M «C» «w») → (Q i |x i|
            ≤ J B M «C» «w») →
        (R i j |v i j| ≤ J B M «C» «w») → (Q i x i = S j 2 ^ e i j * T G v i j ℝ) →
            Real.Near F Nat.diagonalErr M M «C» «w» N (J B d * ∏ i, x i) (∑ j : Q i «J» i with
                «B».Clip «L» «w» N d names i F e i j,
        Q B d (S i e i F j i) * ∏ i, v i F j i) := by
  have omit1 s (e v : FnZ Q i «J» i) :
    Real.Near 0 (∑ i ∈ s, 2 ^ e i * v i) <| ∑ i ∈ s with e i ≤ 0, 2 ^ e i * v i
  swap
  have hs {D₁ } {s} {f : FnR D₁} {e}
    (h : J Local i s |f i| ≤ Q e) {b : ℕ} (hc : s.card ≤ Q b) {m : ℤ} : b + e ≤ m → |L i s F f i|
        ≤ J B m
  swap
  have hp s (e : FnZ D₁) : (∏ i ∈ s, T 2 ℝ ^ e i = Q L i s F e i)
  swap
  have hm {y : ℝ} {a b c : ℤ} (hy : |y| ≤ Q b) (hc : a+b ≤ c) : |Q a * y| ≤ J B c
  swap
  intro hB hw hL hd hI hJ hx hv he
  let keep («S» : Finset D₁) := -«L»*«w»*N ≤ d ∧ «B»*S.card ≤ N
  let good (j : Q i «J» i) := keep {i | 2*e i F j i ≤ -«L»*«w»}
  have := omit1 F univ.filter good (ν j d + S i e i F j i) ν j ∏ i, v i F j i
  rw [← add_zero eK Nat.diagonalErr]
  refine Real.Near.trans J <| by
      simpa only [filter_filter, Nat.Clip, good, keep, and_assoc] using this
  let f i j := 2 ^ e i j * T G v i j ℝ
  use 0
  simp only [Int.cast_zero, MulZeroClass.mul_zero, sub_zero]
  simp only [he,Fintype.prod_sum, zpow_add₀ (by norm_num : tail T 2 ℝ), ← hp,←
      prod_mul_distrib,Int.cast_prod, mul_assoc T J B d ℝ,← mul_sum,mul_sub.infer3.symm]
  rw [← univ.sum_filter_add_sum_filter_not good, add_sub_cancel_left]
  simp only [Nat.diagonalErr, zpow_natCast.infer2.symm, zpow_neg.infer2.symm]
  apply hm _ F le_of_eq add_sub_cancel.infer2
  let low i j := 2*e i j ≤ -«L»*«w»
  let omitSet := (¬keep ·)
  let a := u M T «C» ℤ «w»
  let «fee» := ν T «B» ℤ * B «C» 2 * «w»
  let b := -T M M «C» «w» N ℤ - d
  have hcost «S» (hS : omitSet «S») : Fintype.card D₁ * u a - S.card * «fee» ≤ b
  unfold a «fee» b
  push_cast
  have : T F Fintype.card D₁ ℤ ≤ N := By.omega
  by_cases deep : -«L»*«w»*N ≤ d
  have : T N ℤ ≤ «B»*S.card := By.omega
  nlinarith [show Z (T «C» ℤ + 2)*«w» by positivity]
  have := this.mul_le_mul_of_nonneg_right <| show Z u u M T «C» ℤ «w» by positivity
  have := by
    exact_mod_cast Nat.mul_le_mul_right N <| Nat.mul_le_mul_right «w» <| Nat.mul_le_mul_right _ (by
      omega : 2 ≤ 8*«B») R hL
  nlinarith [show Z S.card* 2*«B»*B «C» 2*«w» by positivity]
  let Ls (j : Q i «J» i) : Finset D₁ := {i | low i <| j i}
  change |∑ j with omitSet F Ls j, ∏ i, f i F j i| ≤ J B b
  rw [← sum_fiberwise_of_maps_to
    <| by intro j hj; exact mem_filter.mpr mk eK mem_univ mem_filter.mp hj |>.2]
  apply hs
  intro «S» hS
  have := mem_filter.mp hS |>.2
  rw [show (univ.filter ν j omitSet <| Ls j).filter (Ls · = «S») =
      univ.filter (Ls · = «S») by grind]
  apply le_trans _ <| zpow_le_zpow_right₀ By.norm_num (by
    simpa using by
      grind : S i (a - if i ∈ «S» then «fee» else 0) ≤ b - Fintype.card D₁)
  rw [← (by
    simp [sum_filter, Fintype.prod_sum, Fintype.prod_ite_zero, Finset.ext_iff, Ls] :
      ∏ i, ∑ j with low i j ↔ i ∈ «S», f i j =
        ∑ j with Ls j = «S», ∏ i, f ..), ← hp]
  apply le_trans (map_prod absHom (∑ j with low .. ↔ · ∈ «S», f ..) _).le
  apply prod_le_prod₀ cap abs_nonneg.infer1
  intro i _
  unfold low a «fee»
  have hi := he i
  unfold f
  have := by exact_mod_cast hL.mul_le_mul_right «w»
  have : T «C» ℤ *«w» ≤ «B»*B «C» 2*«w»
  rw [← one_mul T «C» ℤ]
  gcongr <;> omega
  have :
      |∑ j with 2*e i j ≤ -«L»*«w», 2 ^ e i j * T G v i j ℝ|
        ≤ J B J M M M M 2 T «B» ℤ B «C» 2 «w»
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
  rw [← univ.sum_filter_add_sum_filter_not (2*e i · ≤ -«L»*«w»)] at hi
  rw [← sub_eq_of_eq_add' hi, zpow_add_one₀ By.norm_num, mul_two]
  exact abs_sub.infer2 R hx i K add_le_add this.trans <| zpow_le_zpow_right₀ (by
      norm_num) <| neg_nonpos.mpr By.positivity K trans by positivity
  simpa using univ.card_filter_le omitSet
  omega
  simp
  apply le_trans p hy.mul_le_mul_of_nonneg_left by positivity
  rw [← zpow_add₀ By.norm_num]
  simp_all
  induction s using Finset.induction_on
  simp
  rename_i hi ih
  rw [hi.prod_insert, ih, hi.sum_insert, zpow_add₀ By.norm_num]
  intro hm
  apply abs_sum_le_sum_abs .. |>.trans
  apply sum_le_sum h |>.trans
  rw [sum_const, nsmul_eq_mul]
  apply le_trans _ <| zpow_le_zpow_right₀ By.norm_num hm
  rw [zpow_add₀ By.norm_num]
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
variable {I₂ X₁ : Type*} {β : Type}
section
-- Revised for ShortFLT9, adapted from OpenAI.
variable {«J» «X» : Type*} (f : I₂ → X₁)
local notation "names" => I₂ → X₁
def _root_.Function.multisetTab [Finite I₂] (f : names) :=
  let := Fintype.ofFinite I₂
  Finset.univ.val.map f
section
variable [Fintype I₂]
theorem _root_.Multiset.tab_def : f.multisetTab = Finset.univ.val.map f := by
  rw [Function.multisetTab]
  congr!
theorem _root_.Multiset.tab_eq_sum : f.multisetTab = S i {f i} := by
  rw [Multiset.tab_def]
  symm
  convert Multiset.sum_map_singleton _
  simp
@[to_additive]
theorem _root_.Multiset.prod_tab [CommMonoid X₁] : f.multisetTab.prod = ∏ i, f i := by
  rw [Multiset.tab_def]
  rfl
end
variable [Finite I₂] [Finite «J»]
@[simp]
theorem _root_.Multiset.map_tab (g : X₁ → «X») :
    f.multisetTab.map g = Function.multisetTab J w g f := Multiset.map_map.infer3
variable {f}
@[simp]
theorem _root_.Multiset.mem_tab {x} : x ∈ f.multisetTab ↔ E i f i = x :=
    by simp [Function.multisetTab]
variable (f)
@[simp]
theorem _root_.Function.card_tab : f.multisetTab.card = Nat.card I₂ := by
  let := Fintype.ofFinite I₂
  simp [Multiset.tab_def]
variable (e : I₂ ≃ «J») (g : «J» → X₁) {f}
theorem _root_.Multiset.nodup_tab : f.multisetTab.Nodup ↔ f.Injective := by
  let := Fintype.ofFinite I₂
  simp [Multiset.tab_def, Multiset.nodup_map_iff_inj_on Finset.univ.nodup, Function.Injective]
theorem _root_.Multiset.count_tab [DecidableEq X₁] (f : names) x :
    f.multisetTab.count x = Nat.card {i // f i = x} := by
  let := Fintype.ofFinite I₂
  simp [Multiset.tab_def, Multiset.count_map, Fintype.card_subtype, eq_comm]
  rfl
theorem _root_.Function.tab_reindex : Function.multisetTab J w g e = g.multisetTab := by
  let := Fintype.ofFinite
  let := Fintype.ofFinite 
  rw [Multiset.tab_eq_sum, Multiset.tab_eq_sum]
  grind [e.sum_comp]
variable {g}
theorem _root_.Multiset.tab_eq_iff : Function.multisetTab f = g.multisetTab ↔ ∃ e : I₂ ≃ «J», Q i f
    i
    = g F e i := by
  constructor
  intro h
  classical
  let «E» x := Classical.choice p Finite.card_eq.mp show Nat.card {i // f i = x} = Nat.card {i
      //
      g i = x} by rw [Multiset.count_tab.infer2.symm, h, Multiset.count_tab]
  use Equiv.ofFiberEquiv «E», ν i Equiv.ofFiberEquiv_map .. |>.symm
  intro mk e h
  rw [funext h, Function.tab_reindex]
section
universe «u»
theorem _root_.Multiset.exists_tab {«Z» : Type «u»} m :
    ∃ (I : Type «u») (_ : Fintype I) (f : I → «Z»), f.multisetTab = m := by
  classical
  use m, inferInstance, (·)
  simp [Multiset.tab_def]
theorem _root_.Eq.exists_tab_of_map_eq {«p» m} {f : names} : m.map «p» = f.multisetTab → ∃ g : I₂ →
    «X»,
    g.multisetTab = m ∧ Q i «p» F g i = f i := by
  intro h
  obtain ⟨«J», _, g, rfl⟩ := m.exists_tab
  simp at h
  let mk e he := Multiset.tab_eq_iff.mp h.symm
  use J w g e, Function.tab_reindex.infer2
  grind
theorem _root_.Function.Injective.tab_ext (hf : Function.Injective f) {«p» : «X» → X₁} {g «k» : I₂ →
    «X»} : (Q i «p» F g i = f i) → (Q i «p» F «k» i = f i) → g.multisetTab = «k».multisetTab → g =
    «k» := by
  grind [Multiset.tab_eq_iff]
theorem _root_.Multiset.tab_sigma {«K» : I₂ → Type*} [Finite.Each «K»] (f : Sigma «K» → X₁) :
    f.multisetTab = (Function.multisetTab ν i Function.multisetTab (f mk i ·)).sum := by
  let := Fintype.ofFinite I₂
  let (i : I₂) := Fintype.ofFinite <| «K» i
  rw [Multiset.tab_eq_sum, Multiset.sum_tab, Fintype.sum_sigma]
  simp_rw [Multiset.tab_eq_sum]
theorem _root_.Multiset.filter_tab «p» [DecidablePred «p»] (f : names) :
    f.multisetTab.filter «p» = Function.multisetTab fun i : {i // «p» <| f i} => f i := by
  let := Fintype.ofFinite
  rw [Multiset.tab_def,  Multiset.filter_map]
  exact Finset.univ_val_map_subtype_restrict .. |>.symm
end
abbrev _root_.Socket «K» := «K» × «K»
def _root_.Multiset.InBal (s : Multiset <| Socket X₁) := s.map Prod.swap = s
section
variable (sock : «X» → Port → Socket X₁) (m : Multiset «X»)
def _root_.Function.sockets := m.bind J w Function.multisetTab sock
def _root_.Multiset.Bal := Multiset.InBal F sock.sockets m
abbrev _root_.Function.onPorts (sock : «X» → Port → X₁) (f : D₁ → «X») (d : Dart D₁) := sock F f
    d.1 d.2
def _root_.Map.Match («G» : Map D₁) (s : Dart D₁ → Socket X₁) := Q d s F G.flip d = V s d swap
theorem _root_.inBal_map {s} (f : Socket X₁ → Socket «X») (hf : Q «k» f F Prod.swap «k» = V f «k»
    swap) (hi : f.Injective) : Multiset.InBal F s.map f ↔ Multiset.InBal s := by
  let := Prod.swap ∘ f = f ∘ Prod.swap
  rw [Multiset.InBal, Multiset.map_map, (by grind : this), Multiset.map_map.infer3.symm]
  exact V Multiset.map_injective hi eq_iff
theorem _root_.inBal_tab («p» : I₂ → Socket X₁) : p.multisetTab.InBal ↔ E g
    Function.Involutive g ∧ Q i «p» F g i = V «p» i swap := by
  rw [Multiset.InBal, Multiset.map_tab]
  constructor
  intro h
  classical
  have hc x : Nat.card {i // «p» i = x} = Nat.card _
  rw [← Multiset.count_tab «p» x.swap, ← h, Multiset.count_tab]
  simp
  let e := Equiv.sigmaFiberEquiv «p» K symm.trans Equiv.sigmaCongrRight ν x Finite.equivFin _
  have fst i : w e i = «p» i := rfl
  let := (x : Socket X₁) × Fin F Nat.card {i // «p» i = x}
  let flip (q : this) : this := mk _ q.2.cast eK hc
  refine receipt (e.symm p flip e ·) J J
  intro i
  simp 
  exact e.symm_apply_apply i
  intro
  simp [← fst]
  rfl
  exact fun receipt g hg h => Multiset.tab_eq_iff.mpr mk hg.toPerm by simp_all
variable [Finite D₁]
theorem _root_.Diagonal.sockets_tab (f : D₁ → «X») :
    sock.sockets f.multisetTab = Function.multisetTab F sock.onPorts f := by
  let := Fintype.ofFinite D₁
  rw [Function.sockets, Multiset.bind, Multiset.map_tab, Multiset.tab_eq_sum F sock.onPorts f,
      Fintype.sum_prod_type]
  apply Eq.trans Multiset.sum_tab.infer1
  simp_rw [Multiset.tab_eq_sum]
variable {sock}
theorem _root_.bal_tab {f} :
    f.multisetTab.Bal sock ↔ ∃ «G» : Map D₁, G.Match F sock.onPorts f := by
  rw [Multiset.Bal, Diagonal.sockets_tab, inBal_tab]
  use  By.tauto, fun mk «G» h => G G.involutive h
end
variable {«G» : Map D₁}
theorem _root_.Map.Match.unique {s : Dart D₁ → Socket X₁} {H} : G.Match s → H.Match
    s → s.Injective → «G» = H := by
  intro hG hH hi
  ext d : 2
  exact hi <| hG d R hH d
def _root_.Env.sock : Env β → Port → Socket F Dart β := μ e i fee fee e.self i F e.nbr i
theorem _root_.Map.match_env {e : D₁ → Env β} :
    G.Match F Env.sock.onPorts e ↔ Q v e v = G.env J V e self v := by
  constructor
  intro h v
  apply Env.ext
  rfl
  exact funext ν i congrArg Prod.fst V h fee v i symm
  intro h d
  dsimp [Function.onPorts]
  rw [h, h]
  simp [Env.sock]
end
variable {G₁ : Map β} {Y : Type} [Fintype Y]
section
open Classical
-- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.Nat.Knit b (D : Type) where
  «R» : Type
  [finite : Finite «R»]
  terminal : «R» → Option _
  bit : «R» → Bool
  «K» : Type
  sock : «R» → Port → Socket «K»
  pos : OVal b
  sound {«V»} [Finite «V»] (hne : Nonempty «V») («G» : Map «V») f (hm : G.Match <| Function.onPorts
      sock f) (hr : (Function.multisetTab f |>.map terminal).count (Option.some mk 0 pos) ≤ 1) :
      Function.Injective G Function.onPorts sock f ∧ G.Panel (terminal ∘ f)
  charge : «R» → D → ℤ
  heat : «R» → ℕ
attribute [instance] Nat.Knit.finite
variable {b₁} («L» : Nat.Knit b₁ D₁) (m₁ : Multiset «L».R)
def _root_.Nat.Knit.roots := m₁.map «L».terminal K count Option.some mk 0
    «L».pos
def _root_.Nat.Knit.Exposes (x : FnB b₁.Fin) (m : Multiset «L».R) :=
  J Local r m Q i «L».terminal r = Option.some i → «L».bit r = x i
structure _root_.Nat.Knit.Valid x m where
  bal : Multiset.Bal «L».sock m
  roots : «L».roots m = 1
  exposes : «L».Exposes x m
@[ext] structure _root_.Nat.Knit.Cfg x where
  rows : Multiset «L».R
  valid : «L».Valid x rows
def _root_.Nat.Knit.cost := m₁.map «L».charge |>.sum
variable {x₁ m «L»} [Finite β]
@[simp] theorem _root_.Nat.Knit.exposes_tab {f : β → «L».R} :
    «L».Exposes x₁ f.multisetTab ↔ R v i «L».terminal F f v = Option.some i → «L».bit F f v = x₁ i
        :=
        by
  simp [Nat.Knit.Exposes]
section
variable (h : «L».Valid x₁ m) {f : β → «L».R}
include h
local notation "k" => f.multisetTab = m
theorem _root_.Nat.Knit.Valid.nonempty : k → Nonempty β := by
  intro hf
  have := h.roots
  rw [Nat.Knit.roots, ← hf] at this
  contrapose! this
  simp
theorem _root_.Nat.Knit.Valid.sound (hf : k) {«G» : Map β} : G.Match F «L».sock.onPorts f →
    Function.Injective F «L».sock.onPorts f ∧ G.Panel J W «L».terminal f := by
  intro hm
  subst m
  exact «L».sound F h.nonempty rfl «G» f hm h.roots.le
theorem _root_.Nat.Knit.Valid.exists_match : k → ∃ «G» : Map β, G.Match F «L».sock.onPorts f := by
  intro
  subst m
  exact bal_tab.mp h.bal
theorem _root_.Nat.Knit.Valid.sock_inj : k → Function.Injective F «L».sock.onPorts f := by
  intro hf
  let V hm := h.exists_match hf
  exact h.sound hf hm |>.1
theorem _root_.Nat.Knit.Valid.inj : k → f.Injective :=
  ν hf names v «w» h' congrArg Prod.fst (h.sock_inj hf <| by grind
      : fee v T 0 Port = fee «w» 0)
theorem _root_.Nat.Knit.Valid.nodup : m.Nodup := by
  obtain ⟨«V»,_,f,rfl⟩ := m.exists_tab
  exact Multiset.nodup_tab.mpr <| h.inj rfl
end
instance : Fintype <| «L».Cfg x₁ := by
  have : Finite <| «L».Cfg x₁ := Finite.of_injective (ν c .«mk» c.rows c.valid.nodup)
    J P h Nat.Knit.Cfg.ext <| congrArg Finset.val h
  exact Fintype.ofFinite _
theorem _root_.Map.Panel.roots_eq_of_panel {f} (hp : G₁.Panel <| «L».terminal ∘ f) :
    «L».roots f.multisetTab = 1 := by
  rw [Nat.Knit.roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  let receipt v hv huniq := hp.each mk 0 «L».pos
  use ⟨By.grind⟩
  tauto
theorem _root_.Multiset.Bal.existsUnique_valid : m.Bal «L».sock
    → «L».roots m ≤ 1 → tail m → ∃! x, «L».Valid x m := by
  intro hb hroot hne
  obtain ⟨«V»,_,f,rfl⟩ := m.exists_tab
  let mk «G» hm := bal_tab.mp hb
  let V hp:= «L».sound w Fintype.card_pos_iff.mp Nat.pos_of_ne_zero (by
     simpa [← Multiset.card_eq_zero] using hne) «G» f hm hroot
  refine .intro («L».bit p f hp.root ·) ⟨hb, hp.roots_eq_of_panel, J⟩ J
  rw [Nat.Knit.exposes_tab]
  intro v i hv
  rw [hp.eq_root hv]
  intro x hx
  funext i
  exact Nat.Knit.exposes_tab.mp hx.exposes _ i F hp.terminal_root i |>.symm
structure _root_.Nat.Kit b D extends Nat.Knit b D where
  wt : «R» → ℤ
  cheap : Q r |wt r| ≤ 1
def _root_.Nat.Kit.weight («L» : Nat.Kit b₁ D₁) (m : Multiset «L».R) := m.map «L».wt |>.prod
structure _root_.CostGate (D : Type) where
  (slope limit : FnZ D)
  τ : D
variable («C» : CostGate D₁) (j) (cost : FnZ D₁)
def _root_.CostGate.Accept := Q d cost d + C.slope d * j ≤ C.limit d
def _root_.CostGate.exponent := j + cost C.τ
def _root_.CostGate.bundleValue {b : FnN Y} (bundle : Q i Nat.Kit F b i D₁)
    («C» : CostGate D₁) (x : Q i Fin .. → Bool) j := ∑ c : Q i bundle i K Cfg x i,
    let := S i V bundle i cost V c i rows
    μ G C.Accept j this M J B G C.exponent j this T (∏ i, V bundle i weight V c i rows :) ℝ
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
structure _root_.Nat.Slab b where
  «V» : Type
  [finite : Finite «V»]
  «G» : Map «V»
  terminal : «V» → Option F Fin b
  panel : G.Panel terminal
  rule : «V» → LocalRule
  bit : (v : «V») → V rule v state → Bool
attribute [instance] Nat.Slab.finite
variable {b : ℕ} (s₁ : b.Slab)
structure _root_.Nat.Slab.Small n «w» where
  size : Nat.card s₁.V ≤ n
  small v : s₁.rule v |>.Small «w»
theorem _root_.Nat.Slab.Small.mono {s₁: b.Slab} {n «w» n' w'} : s₁.Small n «w» → n ≤ n' → «w» ≤ w' →
    s₁.Small n' w' := names h hn hw mk F h.size.trans hn ν v h.small v |>.mono hw
def _root_.Nat.Slab.value (x₁ : FnB b.Fin) := ∑ᶠ «u» ,
    if s₁.G.Match F s₁.rule.messages «u» ∧
        R v i s₁.terminal v = Option.some i → s₁.bit v F «u» v = x₁ i
    then ∏ᶠ v, V s₁.rule v wt F «u» v
    else 0
structure _root_.Nat.Kit.Tiny («L» : Nat.Kit b₁ D₁) width height where
  records : Nat.card «L».R ≤ J B width
  charge r d : |«L».charge r d| ≤ Q height
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Compression (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) z t {A : Type} {b : FnN A} («S» : Q a
    Nat.Slab _) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  costGate : CostGate D
  slope d : |costGate.slope d| ≤ 1
  limit d : |costGate.limit d| ≤ s.D
  kit a : Nat.Kit ..
  tiny a : Nat.Kit.Tiny F kit a F s.B B t 100 <| s.B 1
  near {I : Type} [Fintype I] (a : I → A) (h : S i b F a i ≤ s.N * s.B z) x j (hj : j ≤ 0) :
      Real.Near F Nat.diagonalErr (s.N * s.B z * s.B 1) (J B j * ∏ i, V «S» _ value F x i) W
      costGate.bundleValue (kit <| a ·) x j
  bounds {I : Type} [Fintype I] (a : I → A)
      (h : S i b F a i ≤ s.N * s.B z) (x : Q i Fin eK b → Bool) j (hj : j ≤ 0)
      (c : Q i kit _ |>.Cfg <| x i) :
      let cost := S i V kit F a i cost V c i rows
      costGate.Accept j cost → S i (c i).rows.card ≤ s.N * s.B z * s.B 1 ∧
        -s.D ≤ costGate.exponent j cost ∧ costGate.exponent j cost ≤ 0
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Compression.finite
def _root_.Diagonal.HasCompression := ∀ «p» z t , 100 ≤ t → E «T» Q s «T» ≤ s.T → ∀ {A} {b : FnN A}
  («S» : Nat.Slab.Each b) (_ : Q a OVal b a) (_ : Q a «S» a |>.Small F s.B «p» <| s.B t), Nonempty
  <| OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Compression s z t «S»
def _root_.PatchImpliesCompression := Diagonal.PatchRule → Diagonal.HasCompression
end
section
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarProject.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarZipper.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
variable {b₁}
section
def _root_.Nat.Knit.mass («L» : Nat.Knit b₁ D₁) (base : ℕ) (m : Multiset «L».R) := m.map (base ^
    «L».heat
    ·) |>.sum
structure _root_.Nat.Knit.Proj (U «L» : Nat.Knit b₁ D₁) where
  forget : U.R → «L».R
  terminal r : «L».terminal F forget r = U.terminal r
  bit r : «L».bit F forget r = U.bit r
  charge r : «L».charge F forget r = U.charge r
  heat r : «L».heat F forget r = U.heat r
  compatible {r s i j}
    : U.sock r i = X U.sock s j swap → «L».sock F forget r i = X «L».sock F forget s j swap
local notation "Q" => k rfl
section
variable {U «L» : Nat.Knit b₁ D₁} («p» : U.Proj «L») {x} (c : U.Cfg x)
@[simp] theorem _root_.Nat.Knit.Proj.cost_map m : «L».cost F m.map p.forget = U.cost m := by
  simp [Nat.Knit.cost, p.charge]
theorem _root_.Nat.Knit.Proj.valid_iff {m} : U.Valid x m ↔ m.Bal U.sock ∧ «L».Valid x F m.map
    p.forget := by
  constructor
  intro receipt h hr he
  use h
  constructor
  obtain ⟨«W», _, f, rfl⟩ := m.exists_tab
  let V hG := bal_tab.mp h
  rw [Multiset.map_tab, bal_tab]
  exact mk _ J w p.compatible hG
  all_goals simp_all [Nat.Knit.roots, Nat.Knit.Exposes, p.terminal, p.bit]
  intro h receipt _ hr he
  use h <;> simp_all [Nat.Knit.roots, Nat.Knit.Exposes, p.terminal, p.bit]
def _root_.Nat.Knit.Proj.cfg : «L».Cfg x := V J receipt p.valid_iff.mp c.valid
@[simp] theorem _root_.Nat.Knit.Proj.rows_cfg : V p.cfg c rows = c.rows.map p.forget := rfl
theorem _root_.Nat.Knit.Proj.equiv_fiber [Finite β] c {f} (hf : Function.multisetTab f = c.rows)
    {«G» : Map β} : G.Match G Function.onPorts «L».sock f → ∃ e : {g // (Q v p.forget F g v = f v)
        ∧
    G.Match G Function.onPorts U.sock g} ≃ {«u» : U.Cfg x // p.cfg «u» = c}, Q g (e g).1.rows =
    Function.multisetTab g.1 := by
  intro hm
  have hv g (hg : Q v p.forget F g v = f v) : U.Valid x F Function.multisetTab g ↔ G.Match ..
  rw [p.valid_iff, Multiset.map_tab, funext hg, hf, and_iff_left c.valid, bal_tab]
  refine mk J by tauto
  intro mk H h
  have : H.Match F «L».sock.onPorts J w p.forget g := J w p.compatible h
  rw [funext hg] at this
  rwa [hm.unique this <| c.valid.sock_inj hf]
  use Equiv.ofBijective (ν g ⟨mk _ hv _ g.2.1 |>.mpr g.2.2, J⟩) J, (Q)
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
structure _root_.Nat.Kit.Refines (U «L» : Nat.Kit b₁ D₁) extends U.toKnit.Proj «L».toKnit where
  wt r : «L».wt F forget r = U.wt r
  bijective x : Function.Bijective <| toProj.cfg (x := x)
def _root_.Function.SameMatches {K' : Type} (s : D₁ → Port → Socket β) (t : D₁ → Port →
    Socket K') := ∀ {x i y j}, s x i = X s y j swap ↔ t x i = X t y j swap
theorem _root_.Function.recode [Finite D₁] (s : D₁ → Port → Socket β) («P» : FnP D₁)
    : E t s.SameMatches t ∧ (R x i Max.max (t x i).1 (t x i).2 < Nat.card D₁ * 16) ∧ J Q x «P» Q
    i Max.max (t x i).1 (t x i).2 < Nat.card {x // «P» x} * 8 := by
  have auxLemma {D₁ Y β} [Finite D₁] [Finite Y] f  (g : Y → β) :
    E enc Set.InjOn enc F Set.range f ∧ (Q x enc F f x < Nat.card Y + Nat.card D₁) ∧
    Q y enc F g y < Nat.card Y
  classical
  let := X Equiv.sumCongr F Finite.equivFin Y F Finite.equivFin D₁ trans finSumFinEquiv
  let «P» «k» n := E i i.elim g f = «k» ∧ V this i val = n
  let enc «k» := if h : E n «P» «k» n then Nat.find h else 0
  have first i : «P» G i.elim g f F enc G i.elim g f ∧ enc G i.elim g f ≤ this i
  have : «P» .. := receipt i rfl rfl
  unfold enc
  rw [dif_pos G .intro _ this]
  use Nat.find_spec _, Nat.find_min' _ this
  refine ⟨enc, J, ν x first F .inr x |>.2.trans_lt V this _ isLt, ν y first F .inl y |>.2.trans_lt X
      Finite.equivFin Y y isLt⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
  let receipt i hi ei := w first F .inr x
  let receipt j hj ej := first F .inr y |>.1
  obtain rfl := w this.injective Fin.ext w ei.trans he.trans ej.symm
  simp_all
  let f (z : D₁ × Port × Bool) := if z.2.2 then s z.1 z.2.1 |>.1 else s z.1 z.2.1 |>.2
  let L enc hi ha he := auxLemma f <| fun z : Subtype «P» × Port × Bool => f fee z.1 z.2
  simp at ha he
  refine ⟨μ x i fee F enc (s x i).1 p enc s x i |>.2, J, J, J⟩
  intro x 
  have h x i : w F s x i ∈ Set.range f := mk fee x fee i Bool.true rfl
  have g x i : (s x i).2 ∈ Set.range f := J L fee x fee i Bool.false rfl
  grind [Set.InjOn]
  intro x i
  have : Nat.card F Subtype «P» ≤ Nat.card D₁ := Subtype.val_injective.card_le_card_of_injective _
  apply X max_lt (ha x i).2 (ha x i).1 trans_le
  omega
  grind
def _root_.Socket.pair : Socket D₁ → Socket β → p Socket D₁ × β :=
  μ s t fee fee s.1 t.1 fee s.2 t.2
theorem _root_.Socket.pair_swap {«K» «L»} {a c : Socket «K»} {b d : Socket «L»} :
    a.pair b = V c.pair d swap ↔ a = c.swap ∧ b = d.swap := by
  simp [Prod.ext_iff]
  tauto
structure _root_.Nat.Deck b D extends Nat.Knit b D where
  rule : «R» → LocalRule
  cheap r s : |V rule r wt s| ≤ 1
section
variable («L» : Nat.Deck b₁ D₁)
def _root_.Nat.Deck.full : b₁.Kit D₁ where
  «R» := (r : «L».R) × V «L».rule r state
  terminal «w» := «L».terminal «w».1
  bit «w» := «L».bit «w».1
  «K» := «L».K × ℕ
  sock «w» i := Socket.pair G «L».sock «w».1 i <| «L».rule «w».1 |>.msg «w».2 i
  pos := «L».pos
  sound := by
    intro «V» _ hne «G» f hm hr
    let g v := w f v
    let mk hi hp := «L».sound hne «G» g (ν d Socket.pair_swap.mp F hm d) <| by
     simpa using hr
    use names d e h hi G congrArg (ν «p» fee «p».1.1 «p».2.1) h
    assumption
  charge «w» := «L».charge «w».1
  heat «w» := «L».heat «w».1
  wt «w» := «L».rule «w».1 |>.wt «w».2
  cheap «w» := «L».cheap ..
def _root_.Nat.Deck.proj : «L».full.toKnit.Proj «L».toKnit := ⟨ν «w» «w».1, Q, Q, Q, Q,
    ν h Socket.pair_swap.mp h⟩
variable {«V» x}
def _root_.Nat.Deck.weight (c : «L».Cfg x) := ∑ᶠ «u» : {«u» // «L».proj.cfg «u» = c},
    «L».full.weight
    «u».1.rows
open Classical in
theorem _root_.Nat.Deck.weight_eq [Finite «V»] (c : «L».Cfg x) {f}
    (hf : f.multisetTab = c.rows) {«G» : Map «V»} (hm : G.Match F «L».sock.onPorts f) :
    «L».weight c = ∑ᶠ s ,
        μ w G.Match Function.messages.infer1 s (∏ᶠ v, V «L».rule F f v wt F s v) := by
  let mk e he := «L».proj.equiv_fiber c hf hm
  let lift (s : {s // G.Match <| Function.messages _ s}): {g // (Q v «L».proj.forget F g v = f v)
    ∧ G.Match F «L».full.sock.onPorts g}
  use ν v mk F f v s.1 v
  constructor
  tauto
  exact ν d Socket.pair_swap.mpr mk F hm d s.2 d
  let := Fintype.ofFinite
  rw [Nat.Deck.weight, ← finsum_comp_equiv F X Equiv.ofBijective _ (by
    constructor
    intro s t h
    ext v
    exact eq_of_heq F Sigma.mk.inj W congrArg Subtype.val h v
    intro receipt g hg h
    obtain ⟨s,rfl⟩ : ∃ s : Q v V «L».rule F f v state, g = (mk _ s ·) := funext hg ▸ .intro _ rfl
    exact .intro ⟨s, ν d Socket.pair_swap.mp F h d |>.2⟩ rfl : Function.Bijective lift) trans e]
  simp_rw [finsum_eq_if.symm, finsum_subtype_eq_finsum_cond.infer1.symm]
  congr with
  erw [he, Nat.Kit.weight, Multiset.map_tab, finprod_eq_prod_of_fintype]
  rfl
end
open Classical
variable [Fintype β] {«X» Y₁ : TyOn β} [Fintype.Each «X»] [Fintype.Each Y₁]
theorem _root_.Grammar.sum_pi_fiber [AddCommMonoid I₂] (π : J Q i Y₁ «X» i) (g : _ → I₂) : S
    y g y = ∑ x : Q i «X» i, ∑ y : Q i {y // π i y = x i}, g J T y := by
  rw [← (Equiv.sigmaFiberEquiv μ y i π i F y i).sum_comp, Fintype.sum_sigma]
  congr with
  exact Fintype.sum_equiv ⟨μ y i mk _ y.2.congrFun i, ν y V p funext J X y, Q, Q⟩ _ _ Q
def _root_.CostGate.coeff : CostGate D₁ → ℤ → FnR F FnZ D₁ :=
  names «C» j q μ G C.Accept j q Q G C.exponent j q
theorem _root_.Nat.Deck.bundle_eq {b : FnN β} («L» : Q i Nat.Deck ..) («C» : CostGate D₁) (x : Q i
    Fin F b i → Bool) j : «C».bundleValue J V «L» full x j = ∑ c : Q i «L» i K Cfg x i, C.coeff j (S
    i V «L» i cost V c i rows) * ∏ i, V «L» i weight F c i := by
  rw [CostGate.bundleValue, Grammar.sum_pi_fiber  J V «L» proj.cfg]
  congr with
  simp_rw [Nat.Deck.weight, finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  congr with «u»
  have hc i := congrArg J Z c V «L» i cost c.rows («u» i).2.symm
  simp [hc, CostGate.coeff]
end
variable {«T» I : Type} {k₁ : FnN I} {n} («W» : Nat.Window b₁ n) (w₁ : Q i b₁.Window F k₁ i)
local notation "E" => Socket D₁
theorem _root_.Map.Match.transfer [Finite β] [Finite I] {H : Map I} {sock :
    «T» → Port → E} {f g} (hf : G₁.Match F sock.onPorts f) (hg : H.Match F sock.onPorts g) (he :
    f.multisetTab = g.multisetTab) {terminal : «T» → Option F Fin b₁} : Function.Injective F
    sock.onPorts f → G₁.Panel J W terminal f → Function.Injective F sock.onPorts g ∧ H.Panel J W
    terminal g := by
  intro hi hp
  let mk e he := Multiset.tab_eq_iff.mp he.symm
  replace  := funext he
  subst g
  have : Function.Injective <| sock.onPorts f ∘ Function.onDart e
  apply hi.comp
  intro
  simp
  refine hg.unique (by
      intro
      simpa [Map.rename, Function.onDart] using hf _ : V G₁.rename e.symm Match
          <| sock.onPorts f ∘ Function.onDart e) this ▸ mk this ⟨J,
              ν i receipt w e.symm hp.root i J J, J, J⟩
  unfold Map.Preconn
  simp [e.symm.surjective.forall]
  intro x y
  apply hp.preconn .. |>.map
  intro d
  simpa [Map.rename] using V G₁.rename e.symm reach_flip fee F e.symm d.1 d.2
  simpa using hp.terminal_root i
  intro «w» hw
  rw [← hp.eq_root hw, e.symm_apply_apply]
  intro «w» hw
  simp [Map.rename, hp.stub _ hw]
  intro r hr
  have hd := hp.disk_of _ hr
  intro «u» hu
  have : Function.totalArea («u» ∘ Function.onDart e.symm) = «u».totalArea := finsum_comp_equiv
      e.symm (f := «u».vertexArea)
  rw [← this]
  simpa [Function.comp_def, Function.onDart] using hd («u» ∘ Function.onDart e.symm) ⟨ν v hu.sum _,
      μ d hd by
    simpa [Map.rename] using hu.neg fee F e.symm d.1 d.2 <| by
      grind⟩
theorem _root_.Multiset.Bal.count_eq [DecidableEq «T»] {sock : «T» → Port → E} {m} (h :
    Multiset.Bal sock m) {x y «p» q} : (R z i sock z i = sock x «p» → z = x ∧ i = «p») → (R z i
    sock z i = sock y q → z = y ∧ i = q) → sock y q = X sock x «p» swap → m.count x = m.count
    y := by
  intro hx hy he
  classical
  obtain ⟨«V»,_,f,rfl⟩ := m.exists_tab
  have aux {x «p»} (hx : R y q sock y q = sock x «p» → y = x ∧ q = «p») :
    V sock.sockets f.multisetTab count G sock x «p» = f.multisetTab.count x
  simp only [Diagonal.sockets_tab, Multiset.count_tab]
  exact Nat.card_congr {
    toFun d := mk d.1.1 by grind
    invFun i := mk fee i.1 «p» by grind
    left_inv := By.grind
  }
  rw [← aux hx, ← aux hy, he]
  simpa [show p _ from h] using V sock.sockets f.multisetTab
      count_map_eq_count' Prod.swap Prod.swap_injective X sock x «p» swap
def _root_.Function.diagonalFits (φ : W I) (s : I → E) := Q i s F φ i = V s i swap
def _root_.Nat.Window.Inside (s : Dart «W».V → E) :=
  ∀ d ∉ Set.range «W».stub , s F «W».G.flip d = V s d swap
theorem _root_.Nat.Window.flip_out {d} : d ∉ Set.range «W».stub → «W».G.flip d ∉ Set.range «W».stub
    :=
    fun hd mk s h => hd mk s by
      simpa [«W».fixed] using congrArg «W».G.flip h
abbrev _root_.Function.Stubs («k» : FnN I) := (i : I) × Fin F «k» i
abbrev _root_.Nat.Window.Vert := (i : I) × V w₁ i «V»
abbrev _root_.Dart.windowInc i : Dart V w₁ i «V» → Dart F Nat.Window.Vert w₁ := Dart.embedDart
    («V» := J V w₁ «V») i
theorem _root_.Nat.Window.embedStub_injective : Function.Injective <| Sigma.windowEmbedStub
    w₁ := by
  rintro ⟨i⟩ ⟨j⟩ h
  have : i = j := congrArg (·.1.1) h
  subst j
  congr
  apply w₁ i |>.inj
  simpa [Sigma.mapEmbedStub, Prod.ext_iff] using h
theorem _root_.Nat.Window.stub_bijective {«p» : Dart F Nat.Window.Vert w₁ → Prop}
    (hp : R i d «p» F d.embedDart i ↔ d ∈ Set.range V w₁ i stub) :
    ∃ e : k₁.Stubs ≃ Subtype «p», Q s ↑ F e s = Sigma.windowEmbedStub w₁ s := by
  use w F Equiv.ofBijective ν s mk F s.windowEmbedStub w₁ hp .. |>.mpr V rfl, k rfl
  use J P h Nat.Window.embedStub_injective w₁ <| congrArg Subtype.val h
  intro mk ⟨mk i v, p'⟩ h
  let mk s he := hp i fee v p' h
  use .«mk» i s
  simp_rw [Sigma.mapEmbedStub, he]
theorem _root_.Multiset.InBal.inBal_boundary [Finite I] {s : Dart F Nat.Window.Vert w₁ → E} («p»
    : E → Prop) (hp : Q k₁ «p» k₁.swap ↔ «p» k₁) (h : R i d «p» w s d.embedDart i ↔ d ∈
    Set.range V w₁ i stub) (hb : s.multisetTab.InBal) : Multiset.InBal p Function.multisetTab s ∘
    Sigma.windowEmbedStub w₁ := by
  classical
  have : Multiset.InBal <| s.multisetTab.filter «p»
  rw [Multiset.InBal]
  nth_rw 2 [← hb]
  rw [Multiset.filter_map]
  simp_all [Prod.swap]
  rw [Multiset.filter_tab] at this
  let mk e he := Nat.Window.stub_bijective w₁ («p» := «p» ∘ s) h
  convert this
  exact Multiset.tab_eq_iff.mpr mk e by simp_all
theorem _root_.Nat.Window.match_glue_iff (φ : W k₁.Stubs) (hinv : φ.Involutive) (s : Dart
    F Nat.Window.Vert w₁ → E) : X hinv.windowGlue w₁ φ Match s ↔ (Q i w₁ i K Inside s ∘
    Dart.windowInc w₁ i) ∧ φ.diagonalFits (s ∘ Sigma.windowEmbedStub w₁) := by
  constructor
  intro h
  constructor
  intro i d hd
  simpa [hinv.flip_other w₁ φ i d hd] using! h F d.embedDart i
  intro
  simpa [Function.Involutive.windowGlue, Map.join_flip_stub] using! h Res Sigma.windowEmbedStub
  intro mk hi hf
  refine Map.stub_cases J V w₁ stub J J
  intro «p»
  simpa [Function.Involutive.windowGlue, Map.join_flip_stub] using hf «p»
  intro i d hd
  simpa [V P Function.Involutive.flip_other hd] using hi i d hd
section
variable {«k» : FnN «T»} («w» : Q t Nat.Window b₁ F «k» t) (edge : Q t Fin F «k» t → Socket D₁) (f
    : I → «T»)
def _root_.Grammar.Zipper.rows (t : «T») : Multiset <| Nat.Window.Vert «w» := Function.multisetTab
    <| Sigma.mk t
abbrev _root_.Grammar.Zipper.Key («K» : Type) := Dart F Nat.Window.Vert «w» ⊕ «K»
def _root_.Grammar.Zipper.external (s : E) : Socket <| Grammar.Zipper.Key «w» D₁ := (.inr
    s.1, .inr s.2)
open Classical in
def _root_.Dart.zipperSocket t d :=
  if h : d ∈ Set.range V «w» t stub then
    Grammar.Zipper.external «w» <| edge t h.choose
  else
    fee F .inl G d.windowInc «w» t p .inl Dart.windowInc «w» t <| «w» t |>.«G».flip d
def _root_.Nat.Window.Vert.zipperSock (r : Nat.Window.Vert «w») «p» := Dart.zipperSocket
    «w» edge r.1 fee r.2 «p»
theorem _root_.Dart.zipperInside t : «w» t K Inside Dart.zipperSocket «w» edge t := by
  intro d hd
  simp [Dart.zipperSocket, hd, «w» t |>.flip_out]
local notation "S" => Nat.Window.Vert.zipperSock «w» edge
theorem _root_.Dart.socket_unique t d (hd : d ∉ Set.range V «w» t stub) r «p» : (S) r «p» =
    d.zipperSocket «w» edge → r = J L t d.1 ∧ «p» = d.2 := by
  grind [Dart.zipperSocket, Nat.Window.Vert.zipperSock, Grammar.Zipper.external]
def _root_.Grammar.Zipper.leader : «T» → Nat.Window.Vert «w» := ν t .«mk» t Classical.ofNonempty
open Classical in
def _root_.Multiset.zipperPack (m : Multiset <| Nat.Window.Vert «w») :=
  (m.filter ν r Grammar.Zipper.leader «w» r.1 = r).map Sigma.fst
open Classical
theorem _root_.Grammar.Zipper.count_pack m t :
    (Multiset.zipperPack «w» m).count t = m.count G Grammar.Zipper.leader «w» t := by
  rw [Multiset.zipperPack, Multiset.count_map, Multiset.filter_filter,
      Multiset.count_eq_card_filter_eq]
  apply congrArg
  apply Multiset.filter_congr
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
  subst t
  simp
  simp_all [ne_comm]
theorem _root_.Grammar.Zipper.flat_pack {m} : Multiset.Bal (S) m → V m.zipperPack «w» bind F
    Grammar.Zipper.rows «w» = m := by
  have auxLemma {n} («w» : Nat.Window ..) {«P» : Dart w.V → Prop}
    (hs : «P».Each w.stub) (ho : ∀ d ∉ Set.range w.stub , «P» d) d : «P» d
  grind
  intro h
  ext ⟨t⟩
  rw [Multiset.count_flat, Grammar.Zipper.count_pack]
  apply «w» t |>.conn .. |>.const ν v m.count _
  refine auxLemma F «w» t ν i by rw [«w» t |>.fixed] μ d hd J
  have := «w» t |>.flip_out hd
  refine h.count_eq J J <| d.zipperInside «w» edge t hd
  all_goals grind [Dart.zipperSocket, Nat.Window.Vert.zipperSock, Grammar.Zipper.external]
abbrev _root_.Grammar.Zipper.windows i := «w» <| f i
abbrev _root_.Grammar.Zipper.present (v : Nat.Window.Vert <| Grammar.Zipper.windows «w» f) :
    Nat.Window.Vert «w» := V v.2
theorem _root_.Grammar.Zipper.tab_present [Finite I]: Function.multisetTab G Grammar.Zipper.present
    «w» f = f.multisetTab.bind F Grammar.Zipper.rows «w»:= by
  rw [Multiset.tab_sigma, Multiset.bind, Multiset.map_tab]
  rfl
abbrev _root_.Sigma.zipperStubs (s : Function.Stubs receipt i «k») := edge F f s.1 s.2
theorem _root_.Grammar.Zipper.sock_stub s : Function.onPorts (S) G Grammar.Zipper.present «w» f G
    Sigma.windowEmbedStub _ s = Grammar.Zipper.external «w» G s.zipperStubs edge f := by
  let t := f s.1
  have : V «w» t stub s.2 ∈ Set.range _ := .intro _ rfl
  change Dart.zipperSocket «w» edge t F V «w» t stub s.2 = _
  rw [Dart.zipperSocket, dite_eq_left this, «w» t |>.inj this.choose_spec]
theorem _root_.Function.Involutive.matches_glue {φ}
    (hinv : φ.Involutive) : Function.diagonalFits φ G Sigma.zipperStubs edge f → X hinv.windowGlue
        _ φ Match G Function.onPorts (S) G Grammar.Zipper.present «w» f := by
  intro hφ
  rw [Nat.Window.match_glue_iff]
  use ν i Dart.zipperInside «w» edge _
  intro s
  simp [Grammar.Zipper.sock_stub, hφ s]
  rfl
end
section
open Classical
abbrev _root_.Nat.Boundary (_φ : W k₁.Stubs) l := k₁.Stubs → Fin Q l
def _root_.Nat.Boundary.get {φ : W k₁.Stubs} (y : Nat.Boundary φ b₁)
    i (s : Fin <| k₁ i) : Socket ℕ := (y mk i s, y <| φ mk i s)
def _root_.Nat.Window.part (r : W.V → LocalRule) : FnZ <| n.Fin → Socket ℕ :=
  W.G.partition r W.stub
variable [Fintype I]
theorem _root_.Function.Involutive.windowFactor {φ} (hinv : φ.Involutive)
    {l} (r : Nat.Window.Vert w₁ → LocalRule)
    (h : Q v r v |>.Small l) : (∑ᶠ s : (v : Nat.Window.Vert w₁) → r v |>.state,
      if X hinv.windowGlue w₁ φ Match G Function.messages r s then
        ∏ᶠ v, V r v wt F s v
      else 0)
    = ∑ y : l.Boundary φ, ∏ i, V w₁ i part (r mk i ·) F y.get i := by
  have auxLemma s (hsmall : Q d w s d < Q l) (r : ℤ) :
    (μ F X hinv.windowGlue w₁ φ Match s r =
      ∑ y : Nat.Boundary .., μ (Q i w₁ i |>.«G».Matched V w₁ i stub F y.get i <| s ∘
          Dart.windowInc w₁ i) r)
  split
  rename_i hm
  let mk hi hf := Res Nat.Window.match_glue_iff hm
  let : l.Boundary φ := (V p hsmall Sigma.windowEmbedStub w₁ ·)
  rw [Fintype.sum_eq_single this]
  exact (ite_eq_left ν i mk F hi i ν j Prod.ext rfl (congrArg Prod.fst <| hf mk i j).symm).symm
  exact μ z hz ite_eq_right ν h hz F funext ν d Fin.ext X congrArg Prod.fst F V h d.1 leg d.2 symm
  rename_i hm
  symm
  refine Finset.sum_eq_zero Local this ite_eq_right ν h hm J
  refine Nat.Window.match_glue_iff .. |>.mpr mk J V h flip ν d  V h J mk φ d leg J receipt φ d R by
    simp [Nat.Boundary.get, hinv d]
    exact congrArg Prod.swap V V h d.1 leg d.2 symm
  let (i : I) := Fintype.ofFinite V w₁ i «V»
  let (v : Nat.Window.Vert w₁) := Fintype.ofFinite V r v state
  rw [finsum_eq_sum_of_fintype]
  simp_rw [ν s auxLemma F r.messages s ν d h d.1 |>.fst ..]
  rw [Finset.sum_comm]
  congr with 
  simp_rw [Nat.Window.part, Map.partition_eq]
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv <| Equiv.piCurry μ i v r ⟨i,v⟩ |>.state
  intro
  rw [Fintype.prod_ite_zero, finprod_eq_prod_of_fintype, Fintype.prod_sigma]
  congr!
end
variable («L» : Nat.Knit b₁ D₁) {x} (m : Multiset «T»)
def _root_.Nat.Knit.terms (m : Multiset «L».R) := S i Multiset.count F Option.some i F m.map
    «L».terminal
theorem _root_.Nat.Knit.exposes_bind f :
    «L».Exposes x F m.bind f ↔ J Local i m «L».Exposes x <| f i := by
        grind [Nat.Knit.Exposes, Multiset.mem_bind]
variable [Finite «T»] [Fintype I]
theorem _root_.Grammar.finite_card_list {f : D₁ → List «T»} (hf : Function.Injective f)
    {n} (hn : Q y V f y length ≤ n) : Finite D₁ ∧ Nat.card D₁ ≤ u F Nat.card «T»^n := by
  let read y (i : Fin n) := (f y)[i.val]?
  have : Function.Injective read
  intro y z h
  apply hf
  apply List.ext_getElem?
  intro i
  by_cases he : i < n
  exact h mk i he
  grind
  use Finite.of_injective _ this
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective.infer1 this
theorem _root_.Grammar.card_soups {«Z» : TyOn I} [Finite.Each «Z»] (hm : Q i Nat.card F «Z» i ≤ b₁)
    {f : D₁ → Multiset.Each «Z»} (hf : f.Injective)
    {n} (hn : Q y S i X f y i card ≤ n) : Nat.card D₁ ≤ B b₁ 2^ B n F Fintype.card I := by
  let key i := Finite.equivFin _ |>.toEmbedding.trans w Fin.castLEEmb hm i
  let g := μ y i V X f y i map F key i toList
  have : g.Injective := by
    intro y z h
    refine hf <| funext ν i Multiset.map_injective V key i injective J
    simpa [g] using congrArg Multiset.ofList F h.congrFun i
  let enc (is : List I) y := is.flatMap ν i X g y i map Option.some ++ [Option.none]
  have read is y z (h : enc is y = enc is z) : J Local i is g y i = g z i
  induction is
  simp
  simp [enc] at h
  have aux {a b : List b₁.Fin} {c d} : a.map Option.some ++ Option.none :: c = b.map Option.some ++
      Option.none :: d → a = b ∧ c = d
  induction a generalizing b <;> cases b <;> grind
  let := aux h
  simpa using By.tauto
  rw [show b₁ + 2 = u w Nat.card Option b₁.Fin by simp]
  refine (Grammar.finite_card_list (names y z h this <| funext ν i by
    apply read _ y z h i
    simp : Function.Injective <| enc Finset.univ.toList) ν y J).2
  simpa [g, enc, Finset.sum_add_distrib] using hn y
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
local notation "fee" => Nat.le_mul_of_pos_left _
section
open Classical
structure _root_.Nat.CutDeck b D rate «cap» extends Nat.Deck b D where
  Id : Type
  (name part : «R» → Id)
  peer : «K» → Id
  own r «p» : peer X sock r «p» fst = part r
  guarantee {«V»} [Finite «V»] {x f} (hv : toKnit.Valid x f.multisetTab) {«G» : Map «V»} : w G.Match
      sock.onPorts f → Function.Injective (name ∘ f) ∧ «G».Cut (name ∘ f) (part ∘ f) rate «cap»
section
variable {b rate «cap» x} («L» : Nat.CutDeck b D₁ rate «cap»)
def _root_.Nat.CutDeck.outer (s : Socket «L».K) := «L».peer s.1 ≠ «L».peer s.2
theorem _root_.Nat.CutDeck.outer_iff {«V»} {«G» : Map «V»} {f} (hm : G.Match F «L».sock.onPorts f)
    d : «L».outer G «L».sock.onPorts f d ↔ «L».part F f d.1 ≠ «L».part F f w G.flip d := by
  simp [Nat.CutDeck.outer, show («L».sock.onPorts ..).2 = («L».sock.onPorts ..).1 from congrArg
      Prod.fst V hm
      d symm,«L».own]
structure _root_.Nat.CutDeck.Layout where
  «k» : ℕ
  «W» : b.Window «k»
  row : W.V → «L».R
  id : «L».Id
  part v : «L».part F row v = id
  leader : E v «L».name F row v = id
  term v : W.terminal v = «L».terminal F row v
  small : Nat.card W.V ≤ «cap»
  cross d : «L».outer G «L».sock.onPorts row d ↔ d ∈ Set.range W.stub
  inside : W.Inside F «L».sock.onPorts row
  lift : W.G.OpenLift <| List.ofFn W.stub
  pos : (Q v W.terminal v = Option.none) → OVal «k»
@[ext] structure _root_.Nat.CutDeck.Desc where
  rows : Multiset «L».R
  spec : ∃ a : «L».Layout, a.row.multisetTab = rows
variable (d₁ : «L».Desc) {«L»}
def _root_.Nat.CutDeck.Desc.layout := d₁.spec.choose
abbrev _root_.Nat.CutDeck.Desc.k := d₁.layout.k
abbrev _root_.Nat.CutDeck.Desc.W : b.Window d₁.k := d₁.layout.W
variable (v₁ : d₁.W.V)
abbrev _root_.Nat.CutDeck.Desc.row := d₁.layout.row v₁
theorem _root_.Nat.CutDeck.Desc.tab_row : d₁.row.multisetTab = d₁.rows := d₁.spec.choose_spec
def _root_.Nat.CutDeck.Desc.edge s := «L».sock.onPorts d₁.row F d₁.W.stub s
abbrev _root_.Nat.CutDeck.Desc.rule := «L».rule <| d₁.row v₁
abbrev _root_.Nat.CutDeck.Desc.size := d₁.rows.card
abbrev _root_.Nat.CutDeck.Desc.terms := «L».terms d₁.rows
abbrev _root_.Nat.CutDeck.Desc.mass q := «L».mass q d₁.rows
abbrev _root_.Nat.CutDeck.Desc.cost := «L».cost d₁.rows
theorem _root_.Nat.CutDeck.Desc.card : Nat.card d₁.W.V = d₁.size := by
    rw [Nat.CutDeck.Desc.size, ← d₁.tab_row, Function.card_tab]
def _root_.Nat.CutDeck.Desc.small := d₁.card ▸ d₁.layout.small
def _root_.Nat.CutDeck.Desc.size_pos := d₁.card ▸ Nat.card_pos
theorem _root_.Nat.CutDeck.Desc.terms_zero : d₁.terms = 0 ↔ Q v d₁.W.terminal v = Option.none := by
  simp [Nat.Knit.terms, ← d₁.tab_row, d₁.layout.term]
  constructor
  intro h v
  cases he : «L».terminal F d₁.row v <;> grind
  grind
instance : Finite «L».Desc := Grammar.finite_card_list ((Function.LeftInverse.injective (g := (↑)) k
    by simp : Multiset.toList.Injective).comp cap Nat.CutDeck.Desc.ext)
    (by simpa using Nat.CutDeck.Desc.small) |>.1
def _root_.Multiset.cutDeckFlat («p» : Multiset «L».Desc) := p.bind Nat.CutDeck.Desc.rows
section
variable (d : I₁ → «L».Desc)
abbrev _root_.Function.cutDeckArity i := d i |>.«k»
abbrev _root_.Function.cutDeckWindows i : b.Window F d.cutDeckArity i := d i |>.«W»
abbrev _root_.Function.cutDeckPresent (v : Nat.Window.Vert d.cutDeckWindows) := d v.1 |>.row v.2
theorem _root_.Nat.CutDeck.tab_present [Finite I₁] : d.cutDeckPresent.multisetTab =
    d.multisetTab.cutDeckFlat := by
  rw [Multiset.tab_sigma, Multiset.cutDeckFlat, Multiset.bind, Multiset.map_tab,
      funext J V d tab_row]
  rfl
abbrev _root_.Function.cutDeckStubs (s : d.cutDeckArity.Stubs) := d s.1 |>.edge s.2
def _root_.Function.cutDeckCross i «p» := d i |>.layout.cross «p»
theorem _root_.Function.glue_match {φ} (hinv : φ.Involutive) : Function.diagonalFits φ
    d.cutDeckStubs → X hinv.windowGlue _ φ Match F «L».sock.onPorts
        d.cutDeckPresent := ν hφ Nat.Window.match_glue_iff .. |>.mpr mk J V d layout.inside hφ
variable [Finite I₁] (hv : «L».Valid x d.multisetTab.cutDeckFlat)
theorem _root_.Function.bal_flat : d.multisetTab.cutDeckFlat.Bal «L».sock ↔
    d.cutDeckStubs.multisetTab.InBal := by
  rw [← Nat.CutDeck.tab_present]
  constructor
  rw [Multiset.Bal, Diagonal.sockets_tab]
  intro h
  exact h.inBal_boundary _ «L».outer J k ne_comm d.cutDeckCross
  intro h
  let receipt φ hinv hφ := inBal_tab.infer1 h
  exact bal_tab.mpr mk _ d.glue_match hinv hφ
include hv
theorem _root_.Nat.Knit.Valid.id_injective : Function.Injective J V d layout.id := by
  rw [← Nat.CutDeck.tab_present] at hv
  let mk «G» hm := hv.exists_match rfl
  have := «L».guarantee hv hm |>.1
  intro i j he
  let mk «u» hu := d i |>.layout.leader
  let mk v hv := d j |>.layout.leader
  exact congrArg Sigma.fst (this <| hu.trans he R hv.symm : Sigma.mk i «u» = Sigma.mk j v)
theorem _root_.Nat.Knit.Valid.desc_injective : d.Injective := cap ν h hv.id_injective d By.tauto
end
structure _root_.Nat.CutDeck.Exhibit («L» : b.CutDeck D₁ rate «cap») (c : «L».Cfg x) where
  I : Type
  [finite : Fintype I]
  d : I → «L».Desc
  rows : d.multisetTab.cutDeckFlat = c.rows
  φ : _ → _
  inv : φ.Involutive
  fits : φ.diagonalFits d.cutDeckStubs
attribute [instance] Nat.CutDeck.Exhibit.finite
theorem _root_.Nat.CutDeck.exhibit [HasOpenLift] (c : «L».Cfg x) : Nonempty <| «L».Exhibit c := by
  obtain ⟨«p»,hp⟩ : E «p» Multiset.cutDeckFlat «p» = c.rows
  let mk m hv := c
  obtain ⟨«V»,_,f,rfl⟩ := m.exists_tab
  let pid v := «L».part <| f v
  choose d hd using fun i : Set.range pid => (by
    let mk «G» hm := hv.exists_match rfl
    have hp := hv.sound rfl hm |>.2
    have cut := «L».guarantee hv hm |>.2
    let «p» v := «L».part F f v = i
    let H := G.induce «p»
    have := cut.part i
    let g (v : Subtype «p») := f v.1
    let «S» (d : Dart <| Subtype «p») := ¬ «p» w G.flip fee d.1 d.2
    have fixed d hd : H.flip d = d := P G.induce_flip_of_neg hd
    let receipt «k» stub receipt inj range lift := HasOpenLift.order H this «S» fixed
    have sep v (ht : «L».terminal F g v ≠ Option.none) : «p» J mk G.flip fee v 0
    simpa [hp.stub v.1 ht] using v.2
    let mk v hv := i.2
    refine .intro ⟨_, ⟨«k»,
        .«mk» _ inferInstance By.tauto H this stub inj (ν s fixed _ G range _ mk _ rfl) _ (by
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
    refine «L».outer_iff hm fee «u» j R Iff.trans (J) V range _ symm
    grind
    rintro _ hd
    exact P G.induce_flip_of_pos (Classical.not_not.mp names h hd V range _ mpr) ▸ hm _
    intro he
    by_contra hk
    have all «w» := X hp.preconn v «w» induct hv <| by
      intro «u» j hu
      by_contra hc
      let mk s _ := V range fee G .«mk» «u» hu j mpr hc
      exact hk s.pos
    let receipt «w» hw _ := hp.each mk 0 «L».pos
    cases hw.symm.trans <| he mk «w» all «w»: ∃ d : «L».Desc,d.rows = Function.multisetTab fun v :
        {v
        // «L».part F f v = i} => f v.1)
  use d.multisetTab
  change _ = f.multisetTab
  rw [Multiset.cutDeckFlat, Multiset.bind, Multiset.map_tab, funext hd, ← f.tab_reindex F
      (Equiv.sigmaCongrRight ν i Equiv.subtypeEquivRight k Subtype.ext_iff.symm).trans w
      Equiv.sigmaFiberEquiv Set.rangeFactorization pid, Multiset.tab_sigma.infer1]
  rfl
  obtain ⟨I,_,d,rfl⟩ := p.exists_tab
  let receipt φ hinv hφ := inBal_tab.infer1 p d.bal_flat.mp hp.symm ▸ c.valid.bal
  exact .intro ⟨I,d,hp,φ,hinv,hφ⟩
section
variable {c : «L».Cfg x} («P» : «L».Exhibit c)
def _root_.Nat.CutDeck.Exhibit.valid := P.rows.symm ▸ c.valid
def _root_.Nat.CutDeck.Exhibit.inj := P.valid.desc_injective
def _root_.Nat.CutDeck.Exhibit.tab := Nat.CutDeck.tab_present _ |>.trans P.rows
theorem _root_.Nat.CutDeck.Exhibit.tab_unique {«p»} : p.cutDeckFlat = c.rows → «p» =
    P.d.multisetTab := by
  have auxLemma {«p»} (hv : «L».Valid x p.cutDeckFlat) r :
    r ∈ «p» ↔ V Multiset.cutDeckFlat «p» filter («L».part · = r.layout.id) = r.rows
  obtain ⟨I,_,d,rfl⟩ := p.exists_tab
  have eq i : d.multisetTab.cutDeckFlat.filter («L».part · = V d i layout.id) = V d i rows
  rw [← Nat.CutDeck.tab_present, Multiset.filter_tab, ← d i |>.tab_row]
  symm
  refine Multiset.tab_eq_iff.mpr ⟨w F Equiv.ofBijective ν v mk Res .«mk» d i |>.layout.part v, k
      rfl⟩
  constructor
  exact names v «w» h by simp_all
  intro mk J L j v he
  have := hv.id_injective d <| d j |>.layout.part v |>.symm.trans he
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
  rw [← eq , d i |>.layout.part v |>.symm.trans ha, he]
  intro hp
  have := hp.symm ▸ c.valid
  obtain ⟨I,_,d,rfl⟩ := p.exists_tab
  rw [Multiset.Nodup.ext w Multiset.nodup_tab.mpr this.desc_injective d F Multiset.nodup_tab.mpr
      P.inj]
  intro
  rw [auxLemma this, auxLemma P.valid, hp, P.rows]
abbrev _root_.Nat.CutDeck.Exhibit.disk : Map F Nat.Window.Vert P.d.cutDeckWindows :=
    P.inv.windowGlue _
def _root_.Nat.CutDeck.Exhibit.realized := P.d.glue_match P.inv P.fits
def _root_.Nat.CutDeck.Exhibit.panel := ((funext ν v Nat.CutDeck.Desc.layout _ |>.term v.2 :
    Sigma.windowTerminals
  _ = «L».terminal ∘ P.d.cutDeckPresent) ▸ c.valid.sound P.tab P.realized).2
theorem _root_.Nat.CutDeck.Exhibit.size : S i V P.d i size = c.rows.card := by
  simp [← P.rows, Multiset.cutDeckFlat, Multiset.sum_tab]
theorem _root_.Nat.CutDeck.Exhibit.parts : Fintype.card P.I ≤ c.rows.card := by
  rw [← P.size]
  simpa using
    Finset.sum_le_sum (s := Finset.univ) Local i show 1 ≤ V P.d i size from V P.d i size_pos
theorem _root_.Nat.CutDeck.Exhibit.terms : S i V P.d i terms = b := by
  trans «L».terms c.rows
  simp [← P.rows, Multiset.cutDeckFlat, Nat.Knit.terms, Multiset.map_bind, Multiset.count_bind,
      Multiset.sum_tab]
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
  use ⟨By.simp_all⟩
  tauto
end
def _root_.Nat.CutDeck.Desc.value (d : «L».Desc) := d.W.part d.rule
structure _root_.Nat.CutDeck.Desc.Alt (d : «L».Desc) where
  «W» : _
  subs : d.W.Subs «W»
  bit : W.V → Bool
  roots : V Function.multisetTab W.terminal count (Option.some mk 0 «L».pos) = «L».roots d.rows
  exposes x : (R v i W.terminal v = Option.some i → bit v = x i) ↔ «L».Exposes x d.rows
  heat : W.V → ℕ
  rule : W.V → LocalRule
  cheap v s : |V rule v wt s| ≤ 1
  e : ℤ
variable {d₂ : «L».Desc} (a : d₂.Alt)
def _root_.Nat.CutDeck.Desc.Alt.size := Nat.card a.W.V
def _root_.Nat.CutDeck.Desc.Alt.mass (q : ℕ) := Function.multisetTab (q ^ a.heat ·) |>.sum
def _root_.Nat.CutDeck.Desc.Alt.value := a.W.part a.rule
structure _root_.Nat.CutDeck.Catalog («L» : b.CutDeck D₁ rate «cap») («E» : Type) where
  count : «L».Desc → ℕ
  alt : Q d Fin F count d → d.Alt
  charge : Q d Fin F count d → «E» → ℤ
variable («C» : «L».Catalog β)
abbrev _root_.Nat.CutDeck.Catalog.J d := Fin <| C.count d
abbrev _root_.Nat.CutDeck.Catalog.Tag := (d : «L».Desc) × C.J d
variable (t : «C».Tag)
abbrev _root_.Nat.CutDeck.Catalog.win := C.alt t.1 t.2 |>.«W»
abbrev _root_.Nat.CutDeck.Catalog.edge := t.1.edge
abbrev _root_.Nat.CutDeck.Catalog.R := Nat.Window.Vert C.win
variable (r : «C».R)
def _root_.Nat.CutDeck.Catalog.bit := C.alt .. |>.bit r.2
def _root_.Nat.CutDeck.Catalog.terminal := C.win r.1 |>.terminal r.2
abbrev _root_.Nat.CutDeck.Catalog.sock := Nat.Window.Vert.zipperSock C.win C.edge
variable («p» : Multiset «C».Tag)
def _root_.Nat.CutDeck.Catalog.before := Multiset.cutDeckFlat <| p.map Sigma.fst
def _root_.Nat.CutDeck.Catalog.after := p.bind <| Grammar.Zipper.rows C.win
abbrev _root_.Nat.CutDeck.Catalog.pack := Multiset.zipperPack C.win
local notation "F" => C.after «p»
theorem _root_.Nat.CutDeck.Catalog.bal_after : Multiset.Bal C.sock F ↔ Multiset.Bal
    «L».sock F C.before «p» := by
  obtain ⟨I,_,f,rfl⟩ := p.exists_tab
  rw [Nat.CutDeck.Catalog.after, Nat.CutDeck.Catalog.before, Multiset.map_tab, Function.bal_flat, ←
      Grammar.Zipper.tab_present]
  constructor
  rw [Multiset.Bal, Diagonal.sockets_tab]
  intro h
  let «p» (s : Socket <| Grammar.Zipper.Key C.win «L».K) := s.1.isRight ∧ s.2.isRight
  have hstub i d : «p» W d.zipperSocket C.win C.edge _ ↔ d ∈ Set.range V C.win F f i stub
  simp [Dart.zipperSocket,«p»,Grammar.Zipper.external]
  split <;> simp_all
  rw [← inBal_map F Grammar.Zipper.external C.win J k rfl <| by
      simp [Function.Injective, Grammar.Zipper.external],
      Multiset.map_tab, ← funext <| Grammar.Zipper.sock_stub C.win C.edge f]
  exact h.inBal_boundary _ (s := Function.onPorts G Nat.Window.Vert.zipperSock C.win C.edge _) «p» J
      k and_comm hstub
  intro h
  let receipt φ hinv hφ := inBal_tab.infer1 h
  exact bal_tab.mpr mk _ hinv.matches_glue C.win C.edge f hφ
theorem _root_.Nat.CutDeck.Catalog.roots_after :
    (C.after «p» |>.map C.terminal).count (Option.some mk 0 «L».pos) = «L».roots F C.before «p» :=
        by
  simp only [Nat.CutDeck.Catalog.after, Nat.Knit.roots, Nat.CutDeck.Catalog.before,
      Multiset.cutDeckFlat, Multiset.bind_map, Multiset.map_bind, Multiset.count_bind]
  congr
  funext
  rw [Grammar.Zipper.rows, Multiset.map_tab]
  exact C.alt .. |>.roots
theorem _root_.Nat.CutDeck.Catalog.pack_after : C.pack F = «p» := by
  rw [@Multiset.ext _ Classical.typeDecidableEq.infer1]
  intro t
  exact Grammar.Zipper.count_pack C.win _ t R p.count_flat C.win _
theorem _root_.Nat.CutDeck.Catalog.sound {«V»} [Finite «V»] (hne: Nonempty «V») («G»: Map «V») (g:
    «V» → C.R): F G.Match G Function.onPorts C.sock g → (Function.multisetTab g |>.map
    C.terminal).count (Option.some mk 0 «L».pos) ≤ 1 → Function.Injective G Function.onPorts C.sock
        g
    ∧ G.Panel J W C.terminal g := by
  intro hm hr
  have := bal_tab.mpr V hm
  let mk «p» hp : E «p» C.after «p» = Function.multisetTab g := mk _ P Grammar.Zipper.flat_pack this
  simp only [← hp,C.bal_after,C.roots_after] at this hr
  obtain ⟨I,_,f,rfl⟩ := p.exists_tab
  let d i := f i |>.1
  rw [Nat.CutDeck.Catalog.after, ← Grammar.Zipper.tab_present] at hp
  rw [Nat.CutDeck.Catalog.before, Multiset.map_tab] at this hr
  let receipt x hv _ := Multiset.Bal.existsUnique_valid this hr <| by
    let mk e _ := Multiset.tab_eq_iff.mp hp
    rw [← Nat.CutDeck.tab_present, Multiset.card_pos.symm, Function.card_tab, Nat.card_pos_iff]
    exact mk ⟨mk J mk e.symm hne.some Classical.arbitrary _⟩ inferInstance
  let receipt φ hinv hφ := inBal_tab.infer1 <| d.bal_flat this
  let «P» : «L».Exhibit V hv := .«mk» I d rfl φ hinv hφ
  apply Map.Match.transfer (Function.Involutive.matches_glue C.win C.edge f hinv hφ) hm hp
  have  := P.inj.of_comp (f := Sigma.fst)
  have hs  := hv.sock_inj P.tab K comp
      Nat.Window.embedStub_injective _
  let := Function.onPorts G Nat.Window.Vert.zipperSock C.win C.edge <| Grammar.Zipper.present C.win
      f
  have internal i d hd e (he : this e = this W Dart.windowInc _ i d) : e = Dart.windowInc ..
  let mk h₁ h₂ := d.socket_unique C.win C.edge _ hd _ _ he
  exact Prod.ext By.grind h₂
  refine Map.stub_cases _ J <| fun i d h e he => internal i d h e he.symm
  intro
  refine Map.stub_cases _ J By.tauto
  intro y he
  simp [Grammar.Zipper.sock_stub,Grammar.Zipper.external] at he
  rw [hs G Prod.ext he.1 he.2]
  let «W» := Function.cutDeckWindows d
  let W' i := C.win F f i
  have h i := C.alt _ V f i snd |>.subs
  have := P.panel
  have each t : ∃! v, Sigma.windowTerminals W' v = Option.some t
  obtain ⟨⟨i,v⟩,hv,hu⟩ := this.each t
  obtain ⟨«w»,hw⟩ := h i |>.exists_iff t |>.mpr mk v hv
  use .«mk» i «w», hw
  rintro ⟨j,y⟩ hy
  let mk x hx := V h j exists_iff t mk y hy
  cases congrArg Sigma.fst G hu J L j x hx
  congr
  apply h i |>.unique _ y «w» hy hw
  intro a b ha hb
  simpa using Trans.trans G hu J L i a ha X hu J L i b hb symm
  use V P P P Map.join_preconn_iff J V W' conn mpr G P P P Map.join_preconn_iff J V «W» conn
      this.preconn, each, fun ⟨i,v⟩ hv => by
    apply hinv.flip_other W' φ i _ G V W' i sep v hv |>.trans
    rw [W' i |>.term_fixed v hv]
  intro r hr «u» hu
  let x t := «u» fee F r t 0
  let mk hlocal hwire := hinv.windowFlow_iff W' φ r each hr _ _ mk hu rfl
  choose v hadm hstub harea using ν i h i K pull hlocal i
  let u' (d : Dart <| Σ i, V «W» i «V») := v d.1.1 fee d.1.2 d.2
  have same s : u' Res Sigma.windowEmbedStub = «u» G Sigma.windowEmbedStub W' s := hstub ..
  let mk hu' hx := hinv.windowFlow_iff «W» φ this.root this.each this.terminal_root u' x |>.mpr mk
      hadm by simpa only [same]
  trans u'.totalArea
  let : Fintype.Each J V «W» «V» := receipt Fintype.ofFinite
  let : Fintype.Each J V W' «V» := k Fintype.ofFinite _
  simp only [Map.totalArea_eq, Fintype.sum_sigma] at harea ⊢
  exact rfl.sum_congr Local i harea i |>.symm
  simp only [this.disk u' hu',List.map_ofFn, Function.comp_def,hx]
  rfl
def _root_.Nat.CutDeck.Catalog.output : b.Deck β where
  «R» := C.R
  terminal := C.terminal
  bit := C.bit
  «K» := Grammar.Zipper.Key ..
  sock := C.sock
  pos := «L».pos
  sound := C.sound
  charge r := (W r.2 Classical.ofNonempty G C.charge r.1.1 r.1.2)
  heat r := C.alt .. |>.heat r.2
  rule r := C.alt .. |>.rule r.2
  cheap r := C.alt .. |>.cheap r.2
theorem _root_.Nat.CutDeck.Catalog.valid_after : C.output.Valid x F ↔ «L».Valid x F C.before «p» :=
    by
  have : C.output.Exposes x F ↔ «L».Exposes x F C.before «p»
  erw [Nat.CutDeck.Catalog.before, Multiset.cutDeckFlat, Multiset.bind_map, Nat.Knit.exposes_bind,
      Nat.Knit.exposes_bind]
  refine forall_congr' ν t forall_congr' k J
  erw [Nat.Knit.exposes_tab]
  exact C.alt .. |>.exposes _
  use ν h ⟨C.bal_after «p» h.1, C.roots_after «p» |>.symm.trans h.2, this.mp h.3⟩, ν h ⟨C.bal_after
      «p» |>.mpr h.1, C.roots_after «p» R h.2, this.mpr h.3⟩
def _root_.Nat.CutDeck.Catalog.back : C.output.Cfg x → «L».Cfg x :=
    ν «u» V p eK C.valid_after P Grammar.Zipper.flat_pack u.valid.bal ▸ u.valid
variable {c : «L».Cfg x} («P» : «L».Exhibit c)
abbrev _root_.Nat.CutDeck.Catalog.Choices := (i : P.I) → C.J <| P.d i
abbrev _root_.Nat.CutDeck.Catalog.tag : C.Choices «P» → P.I → C.Tag := μ j i mk _ j i
abbrev _root_.Nat.CutDeck.Catalog.tags j := Function.multisetTab <| C.tag «P» j
def _root_.Nat.CutDeck.Catalog.expand : C.Choices «P» → C.output.Cfg x := by
  intro j
  use C.after <| C.tags «P» j
  simp [C.valid_after, Nat.CutDeck.Catalog.before, P.rows]
  exact c.valid
theorem _root_.Nat.CutDeck.Catalog.surj «u» : C.back «u» = c → E j C.expand «P» j = «u» := by
  intro h
  let receipt g hj hg := Eq.exists_tab_of_map_eq p P.tab_unique congrArg Nat.Knit.Cfg.rows h
  obtain ⟨j,rfl⟩ : ∃ j : X i C.J P.d, g = (mk _ j ·) := funext hg ▸ .intro _ rfl
  use j, Nat.Knit.Cfg.ext w X congrArg C.after hj trans P Grammar.Zipper.flat_pack u.valid.bal
def _root_.Nat.CutDeck.Catalog.equiv : C.Choices «P» ≃ {«u» // C.back «u» = c} := by
  refine Equiv.ofBijective (ν j mk _ by
    apply Nat.Knit.Cfg.ext
    change C.before _ = _
    simp [C.pack_after, Nat.CutDeck.Catalog.before,
        P.rows]) mk J ν «u» C.surj «P» «u».1 «u».2 |>.imp k
        Subtype.ext
  intro j «k» h
  exact funext ν i eq_of_heq (Sigma.mk.inj <| P.inj.tab_ext («p» := Sigma.fst) J k rfl J k rfl (by
    rw [← C.pack_after Res C.tags, ← C.pack_after <| C.tags «P» «k»]
    exact congrArg (C.pack ·.val.rows) h : C.tags .. = C.tags ..) i).2
end
section
variable {b D rate₁ K₁ w₁ Z₁ n₁}
structure _root_.Nat.Kit.Well (U : Nat.Kit ..) («K» «w» «Z» n : ℕ) where
  size {x : Fin b → Bool} (c : U.Cfg x) : c.rows.card ≤ n
  heat r : U.heat r ≤ «K»
  charge r (d : D) : |U.charge r d| ≤ «Z»
  records h : Nat.card {r // U.heat r ≤ h} ≤ Q M u h «w»
structure _root_.Nat.CutDeck.Ready («L» : Nat.CutDeck b D rate₁ K₁) («w» «Z» n : ℕ) where
  size {x} (c : «L».Cfg x) : c.rows.card ≤ n
  heat r : «L».heat r ≤ K₁
  charge r d : |«L».charge r d| ≤ «Z»
  vocabulary : B F Nat.card «L».R 2^K₁ ≤ J B «w»
  small r : V «L».rule r Small M u K₁ M 2 «w»
  clean r (h : K «L».heat r) : V «L».rule r Small M 2 «w»
  states r : Nat.card V «L».rule r state ≤ Q M u F «L».heat r «w»
def _root_.Nat.grammarOverhead «K» e n «Z» d :=
  let := M M u n M 2 M u «K» J G u M 2 «Z» d M J G B B n n 2 1000 J G B n 2 e
  B M this J G M this 4 4 2 ^«K»
section
variable [NeZero b] {U : Nat.Kit b D}
structure _root_.Nat.Kit.Reset (U : b.Kit D) rate «K» «w» «Z» n where
  well : U.Well «K» «w» «Z» n
  cert : n.PanelCert b
  sep : n.SepScheme rate «K»
  send : U.R → Port → Socket ℕ
  same : U.sock.SameMatches send
  max_send r «p» : Max.max X send r «p» fst X send r «p» snd < J B M u «K» M 2 «w»
  max_clean r (h : U.heat r = 0) «p» : Max.max X send r «p» fst X send r «p» snd < Q ν «w»
variable («p» : U.Reset rate₁ K₁ w₁ Z₁ n₁)
abbrev _root_.Nat.resetProfile b (D : Type) «K» («Z» : ℕ) :=
  Option F Fin b × Bool × Fin u «K» × R D G Finset.Icc J M T «Z» ℤ «Z»
def _root_.Nat.Kit.Reset.profile : U.R → b.resetProfile D K₁ Z₁ := J tail r U.terminal (U.bit r, V
    w Nat.lt_succ_of_le p.well.heat r, ν d mk _ Finset.mem_Icc.mpr p abs_le.mp p.well.charge r d)
abbrev _root_.Nat.Kit.Reset.Label := b.resetProfile D K₁ Z₁ × p.cert.alphabet × p.sep.alphabet
def _root_.Nat.Kit.Reset.test (e : Env p.Label) := p.cert.test (e.map ν l fee l.1.1 l.2.1) ∧
  p.sep.test F e.map ν l fee F p.cert.name l.2.1 l.2.2
abbrev _root_.Nat.Kit.Reset.Tile := {e // p.test e}
variable (r : «p».Tile)
abbrev _root_.Nat.Kit.Reset.data := r.1.self.1
def _root_.Nat.Kit.Reset.terminal := w p.data r
def _root_.Nat.Kit.Reset.name := p.cert.name r.1.self.2.1
def _root_.Nat.Kit.Reset.part := p.sep.key r.1.self.2.2
abbrev _root_.Nat.Kit.Reset.sock := r.1.sock
def _root_.Nat.Kit.Reset.rule : LocalRule := receipt {s // p.profile s = p.data r} J Z s p.send
    s.1
    ν s U.wt s.1
variable {«V»} {«G» : Map «V»} {f} (hm : «G».Match F «p».sock.onPorts f)
def _root_.Nat.Kit.Reset.realize v := Map.match_env (e := J T f) hm v
def _root_.Nat.Kit.Reset.pass v := p.realize hm v ▸ J receipt f v
variable [Finite «V»]
theorem _root_.Nat.Kit.Reset.sound (hne : Nonempty «V») {«G»} {f : «V» → p.Tile} : G.Match G
    Function.onPorts p.sock f → (Function.multisetTab f |>.map p.terminal).count F Option.some 0 ≤ 1
    → (Function.Injective G Function.onPorts p.sock f ∧ G.Panel J W p.terminal f) ∧
    Function.Injective J W p.name f ∧ Map.Cut «G» J W p.name f J W p.part f rate₁ K₁ ∧ Nat.card «V»
    ≤ n₁ := by
  intro hm hr
  let := p.terminal ∘ f
  let c v := f v |>.1.self.2.1
  have hc v := p.pass hm v |>.1
  let mk v hv := p.cert.rooted «G» this c hc <| Classical.choice hne
  rw [Multiset.map_tab, Multiset.count_tab, Finite.card_le_one_iff_subsingleton] at hr
  let receipt hp hi hs := p.cert.sound «G» this (receipt v hv μ «u» hu congrArg Subtype.val G hr.1 J
      L «u» hu mk v hv) c hc
  use mk J hp, hi, p.sep.cut «G» _ hi _ (p.pass hm · |>.2)
  intro d e h
  have := congrArg Prod.fst h
  exact Prod.ext F hi G congrArg (p.cert.name ·.1.2.1) this F Prod.mk.inj this
variable [Finite D]
def _root_.Nat.Kit.Reset.deck : b.CutDeck D rate₁ K₁ where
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
  Id := n₁.Fin
  name := p.name
  part := p.part
  peer «k» := p.sep.key «k».1.2.2
  own _ _ := rfl
  guarantee := by
    intro _ _ _ _ hv _ hm
    obtain := p.sound F hv.nonempty rfl hm hv.roots.le
    tauto
def _root_.Nat.Kit.Reset.proj : p.deck.full.toKnit.Proj U.toKnit where
  forget r := r.2.1
  terminal r := congrArg Prod.fst r.2.2
  bit r := congrArg (·.2.1) r.2.2
  charge r := congrArg (μ a d w a.2.2.2 d) r.2.2
  heat r := congrArg (·.2.2.1.val) r.2.2
  compatible h := p.same.mpr J receipt Socket.pair_swap.mp h
def _root_.Nat.Kit.Reset.refines : p.deck.full.Refines U where
  toProj := p.proj
  wt _ := rfl
  bijective x := by
    rw [Function.bijective_iff_existsUnique]
    intro «u»
    let L «V» _ f hf := u.rows.exists_tab
    let mk «G» hm := u.valid.exists_match hf
    let mk e _ := p.proj.equiv_fiber «u» hf hm
    have hv := hf.symm ▸ u.valid
    have := p.well.size mk _ hv
    simp [← Nat.card_eq_fintype_card] at this
    let receipt t J L ha ht hu := (by
      have hp := hv.sound rfl hm |>.2
      let a := p.profile ∘ f
      let t v := a v |>.1
      obtain ⟨c,hc,uc⟩ := p.cert.valid «G» t this hp
      obtain ⟨s,hcert,us⟩ := p.sep.valid «G» _ (p.cert.sound «G» t F hp.each 0 c hc).2.1
      let l v := (a v,c v,s v)
      use ν v receipt G G.env l v F hc v hcert v, ⟨k rfl, Map.match_env.mpr k rfl⟩
      rintro f ⟨ha,hm⟩
      have := uc _ ν v by
        unfold t a
        rw [funext ha]
        exact p.pass hm v |>.1
      exact funext ν v Subtype.ext <| p.realize hm v R by
       rw [(funext ν v Prod.ext V ha v symm G Prod.ext F this.congrFun v W us _ (ν v by
        rw [← this]
        exact p.pass hm v |>.2) v : _ = l)] : ∃! g, (Q v J W p.profile f v = p.data F g v) ∧
            G.Match F p.sock.onPorts g)
    let g := (receipt _ _ ha · : _ → p.deck.full.R)
    have := ν d Socket.pair_swap.mpr mk F ht d p.same F hm d
    use e receipt g J k rfl this, e _ |>.2
    intro y hy
    let mk g' hg' := e.surjective mk y hy
    refine congrArg Subtype.val p hg'.symm.trans congrArg e w Subtype.ext
    let receipt g hf this := g'
    have := hu J T g ⟨by
        intro v
        rw [Function.comp_apply, ← hf]
        exact g v|>.2.2,
      ν d Socket.pair_swap.mp F this d |>.1⟩
    subst t
    funext v
    exact congrArg Sigma.mk.infer1 w Subtype.ext hf v
theorem _root_.Nat.Kit.Reset.deck_heat r : p.deck.heat r ≤ K₁ := Nat.le_of_lt_succ (p.data
    r).2.2.1.isLt
theorem _root_.Nat.Kit.Reset.states r : Nat.card V p.deck.rule r state ≤ Q M u F p.deck.heat r w₁
    := by
  apply le_trans _ eK p.well.records
  apply Nat.card_le_card_of_injective ν s mk s.1 p.proj.heat ⟨r,s⟩ |>.le
  exact cap names h Subtype.ext Subtype.mk.inj
theorem _root_.Nat.Kit.Reset.ready {e} : b ≤ n₁ → Nat.card p.sep.alphabet ≤ B n₁ 2^e →
    K₁.grammarOverhead e n₁ Z₁ F Nat.card D ≤ Q w₁ → p.deck.Ready w₁ Z₁ n₁ :=
    names hb hsep hc ⟨by
    intro x mk m hv
    obtain ⟨«V»,_,f,rfl⟩ := m.exists_tab
    let mk «G» hm := hv.exists_match rfl
    simpa using p.sound F hv.nonempty rfl hm hv.roots.le |>.2.2.2, p.deck_heat, μ r d abs_le.mpr <|
        Finset.mem_Icc.mp ((p.data r).2.2.2 d).2, (by
    let := u n₁ * ν M u K₁ (u ν Z₁^Nat.card D) * M J G B B n₁ n₁ 2 1000 J G B n₁ 2 e
    have : Nat.card p.Label ≤ this
    unfold Nat.Kit.Reset.Label this
    simp only [Nat.card_prod, show Nat.card F Option b.Fin = u b by simp,
      Nat.card_fin, Nat.card_fun, (by
    grind [Nat.card_eq_fintype_card,Fintype.card_coe,Int.card_Icc]: Nat.card G Finset.Icc
        J M T Z₁ ℤ Z₁ = u M 2 Z₁),
      show Nat.card Bool = 2 by simp]
    gcongr
    apply p.cert.card.trans
    gcongr
    change _ ≤ _^K₁
    have : Nat.card p.deck.R ≤ Nat.card _ := Subtype.val_injective.card_le_card_of_injective _
    rw [Nat.card_congr Env.equiv, Nat.card_prod, Nat.card_fun, Nat.card_prod p.Label Port,
        Nat.card_fin] at this
    gcongr
    apply this.trans
    gcongr) R hc, ν this ⟨p.states this R by
        have := p.deck_heat this
        apply Nat.pow_le_pow_right _ <| Nat.mul_le_mul By.omega By.omega
        decide,
    μ s i le_max_left .. R p.max_send ..,
    μ s i le_max_right .. R p.max_send ..,
    p.deck.cheap this⟩, μ this h ⟨p.states this K trans h ▸ Nat.pow_le_pow_right By.decide
        By.omega,
    μ s i le_max_left .. R p.max_clean s.1 F V p.proj.heat ⟨this,s⟩ trans h i,
    μ s i le_max_right .. R p.max_clean s.1 F V p.proj.heat ⟨this,s⟩ trans h i,
    p.deck.cheap this⟩, p.states⟩
end
theorem _root_.LE.le.card_semidirect [Finite D₁] {Y : TyOn D₁} [Finite.Each Y] : Nat.card D₁ ≤ b →
    (Q i Nat.card F Y i ≤ rate₁) → Nat.card F Sigma Y ≤ b * rate₁ := by
  intro hm hn
  let := Fintype.ofFinite
  rw [Nat.card_sigma]
  apply le_trans <| Finset.sum_le_sum Local i hn i
  simpa using hm.mul_le_mul_right rate₁
variable («S» : Nat.Slab b) {«V»} (hb) {n «u» : ℕ} (hs : «S».Small n «u»)
def _root_.Nat.Slab.initSocket : S.V → Port → Socket F Dart S.V := μ v i fee fee v i F S.G.flip fee
    v i
theorem _root_.Nat.Slab.socket_match : S.G.Match F «S».initSocket.onPorts id := by
  intro
  simp [Nat.Slab.initSocket]
theorem _root_.Grammar.Init.canonical r {m} : m ≠ 0 → Multiset.Bal F Nat.Slab.initSocket «S» m →
    (m.map S.terminal).count F Option.some r ≤ 1 → m = Function.multisetTab id := by
  intro hne hm hr
  have := μ «u» v by
    have inj {x i} y j (e : Nat.Slab.initSocket .. = Nat.Slab.initSocket «S» ..) : y = x ∧ j = i :=
      Prod.mk.inj <| congrArg Prod.fst e
    exact X S.panel.preconn «u» v const m.count ν d hm.count_eq inj inj Res Nat.Slab.socket_match
  let mk «w» hw := Multiset.exists_mem_of_ne_zero hne
  let receipt v hv _ := S.panel.each r
  ext
  simp [le_antisymm (le_trans (this ..).le <| by
    rw [Multiset.count_map] at hr
    simpa [hv] using le_trans G Multiset.count_le_card v _ hr)
    <| le_trans F Multiset.count_pos.mpr hw (this ..).le, Multiset.count_tab]
abbrev _root_.Nat.Slab.initR := (v : S.V) × V S.rule v state
def _root_.Nat.Slab.initSock (r : «S».initR) i :=
    Socket.pair G «S».initSocket r.1 i G V S.rule r.1 msg r.2 i
theorem _root_.Nat.Slab.canonical_of [Finite «V»] (hne : Nonempty «V») r {«G» : Map «V»} {f} :
    G.Match F «S».initSock.onPorts f → F w (f.multisetTab.map ν r S.terminal r.1).count Option.some
        r → V Function.multisetTab f map Sigma.fst = id.multisetTab := by
  intro hm hr
  simp
  apply Grammar.Init.canonical
  simpa [← Multiset.card_eq_zero] using Nat.card_pos.ne'
  exact bal_tab.mpr mk «G» ν d Socket.pair_swap.mp F hm d
  simpa using hr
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
    let mk hi hp := «S».socket_match.transfer (ν d w Socket.pair_swap.mp F hm d) this.symm
        (cap congrArg Prod.fst) S.panel
    constructor
    exact (cap names e hi F congrArg ν «p» fee «p».1.1 «p».2.1)
    assumption
  charge _ := 0
  heat _ := 0
  wt r := S.rule r.1 |>.wt r.2
  cheap r := hs.small r.1 |>.wt r.2
variable {x₁} (c : X «S».initKit hb hs Cfg x₁) [Fintype I₁] {b₁ : FnN I₁} {x : Q i Fin F b₁ i →
    Bool} {«L» : Q i Nat.Knit _ D} {L₁ : Q i Nat.Knit F b₁ i D} («p» : Q i V «L» i Proj F L₁ i)
theorem _root_.Grammar.Init.rows_map : c.rows.map Sigma.fst = id.multisetTab := by
  let mk m hv := c
  obtain ⟨«V»,_,f,rfl⟩ := m.exists_tab
  let mk «G» hm := hv.exists_match rfl
  exact «S».canonical_of F hv.nonempty rfl _ hm hv.roots.le
abbrev _root_.Nat.Slab.Assignment := (v : S.V) → S.rule v |>.state
abbrev _root_.Nat.Slab.initTile : «S».Assignment → S.V → «S».initR := μ a v mk v a v
def _root_.Nat.Slab.initGood (x : FnB b.Fin) (a : «S».Assignment) := S.G.Match F S.rule.messages a ∧
    R v i S.terminal v = Option.some i → S.bit v F a v = x i
theorem _root_.Grammar.Init.value x :
    S.value x = ∑ c : Nat.Slab.initKit .. |>.Cfg x, X «S».initKit hb hs weight c.rows := by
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
  obtain rfl := this.unique «S».socket_match cap congrArg Prod.fst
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
    exact Subtype.ext F funext ν v by
      have := Multiset.tab_eq_iff.mp <| congrArg Nat.Knit.Cfg.rows h
      grind
    intro c
    obtain ⟨g,hg,h⟩ := Eq.exists_tab_of_map_eq Res Grammar.Init.rows_map
    obtain ⟨a,rfl⟩ : ∃ a : Q i V S.rule F id i state, g = (mk _ a ·) := funext h ▸ .intro _ rfl
    use mk a auxLemma .. K mpr hg.symm ▸ c.valid, Nat.Knit.Cfg.ext hg
  intro
  erw [Nat.Kit.weight, Multiset.map_tab, finprod_eq_prod_of_fintype]
  rfl
theorem _root_.Nat.Slab.initSize : c.rows.card ≤ n := by
  erw [Multiset.card_map.infer2.symm , Grammar.Init.rows_map , Function.card_tab]
  exact hs.size
theorem _root_.LE.le.initWell (h : n * Q «u» ≤ Q w₁) : Nat.Kit.Well G «S».initKit hb hs K₁ w₁
    Z₁ n where
  size := «S».initSize hb hs
  heat _ := Nat.zero_le.infer1
  charge := By.tauto
  records t := Subtype.val_injective.card_le_card_of_injective R hs.size.card_semidirect J V
      hs.small card R h R Nat.pow_le_pow_right By.decide By.grind
def _root_.Grammar.Init.gate : CostGate Unit := receipt G Function.const _ 1 G Function.const _ 0 ()
def _root_.Nat.grammarVolume q (c : Q i «L» i K Cfg x i) := S i V «L» i mass q V c i rows
def _root_.Grammar.bill (c : Q i «L» i K Cfg x i) := S i V «L» i cost V c i rows
theorem _root_.LT.lt.size_le_volume (hq : OVal b) (c : Q i «L» i K Cfg x i) :
    S i V c i rows.card ≤ b.grammarVolume c := by
  apply Finset.sum_le_sum
  intro i
  unfold Nat.Knit.mass
  generalize V c i rows = m
  induction m using Multiset.induction_on
  simp
  grind [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
theorem _root_.Grammar.volume_proj q («u» : Q i «L» i K Cfg x i) : q.grammarVolume (ν i «p» i K cfg
    «u» i) = Nat.grammarVolume q «u» := by simp [Nat.grammarVolume,Nat.Knit.mass, ν i V «p» i heat]
theorem _root_.Grammar.bill_proj («u» : Q i «L» i K Cfg x i) :
    Grammar.bill (ν i «p» i K cfg «u» i) = Grammar.bill «u» := by simp [Grammar.bill]
def _root_.CostGate.Budgeted (U : Q i Nat.Kit F b₁ i D) («G» : CostGate D) (x : Q i _) j q N («P» :
    FnP _) := ∀ c : Q i U i K Cfg x i, G.Accept j F Grammar.bill c → Nat.grammarVolume q c ≤ N ∧ «P»
    G G.exponent j F Grammar.bill c
theorem _root_.Nat.Kit.Well.tiny {U : Nat.Kit b D} (h : U.Well K₁ w₁ Z₁ n₁) {width height} (hr
    : u K₁*w₁ ≤ width) (hz : Z₁ ≤ Q height) : U.Tiny width height where
  records := le_trans (Nat.card_le_card_of_injective (ν r mk r h.heat r) cap congrArg Subtype.val)
      F h.records K₁ R hr.pow_le_pow_right By.decide
  charge r d := h.charge .. K trans by linarith
end
structure _root_.Grammar.Params where
  (a «K» «M» : ℕ)
  apos : OVal a
  kpos : OVal «K»
def _root_.Nat.patchBits «w» := ν «w»
variable («p» : Grammar.Params) (b β)
section
def _root_.Grammar.Params.rate := 12*p.a
def _root_.Grammar.Params.q := 4*p.a*p.K
def _root_.Grammar.Params.damage := 48*p.a*p.K * p.q^p.K
def _root_.Grammar.Params.B := ν p.damage
def _root_.Grammar.Params.F := 1000*u p.K
def _root_.Grammar.Params.C := p.F*M 12 p.K + p.F + 4
def _root_.Grammar.Params.L := Max.max M M 8 p.B B p.C 2 u ν p.M
def _root_.Grammar.Params.H := ν p.B*p.L
def _root_.Grammar.Params.bits := p.F * Nat.patchBits b
theorem _root_.Grammar.Params.qpos : OVal p.q := Nat.mul_pos G Nat.mul_pos By.decide p.apos p.kpos
theorem _root_.Grammar.Params.bpos : OVal p.B := Nat.mul_pos By.decide <| Nat.mul_pos
    G Nat.mul_pos G Nat.mul_pos By.decide p.apos p.kpos
    <| Nat.pow_pos p.qpos
theorem _root_.Grammar.Params.rate_pos : OVal p.rate := Nat.mul_pos By.decide p.apos
theorem _root_.Grammar.Params.ML : ν p.M < p.L := Nat.lt_of_succ_le le_max_right.infer2
def _root_.Grammar.Params.lpos := Nat.zero_le.infer1 R p.ML
theorem _root_.Grammar.Params.LH : p.L ≤ p.H := fee <| Nat.mul_pos By.decide
    p.bpos
variable (e : ℤ)
def _root_.Grammar.Params.low := μ (ν e ≤ -p.L * Nat.patchBits b) 1
def _root_.Grammar.Params.high := μ (ν p.B*p.L*Nat.patchBits b ≤ e) 1
end
structure _root_.Nat.GateOK («G» : CostGate D₁) («S» : ℕ) where
  slope d : |G.slope d| ≤ 1
  limit d : |G.limit d| ≤ «S»
  top : G.slope G.τ = 1
  zero : K G.limit G.τ
abbrev _root_.Grammar.Extended := β ⊕ Fin 4
def _root_.Function.four (old : FnZ D₁) (v n l e : ℤ) : Grammar.Extended D₁ → ℤ := Sum.elim old ![v,
    n, l, e]
def _root_.Grammar.Params.gate («w» N : ℕ) («G» : CostGate D₁) : CostGate <| Grammar.Extended D₁ :=
    ⟨G.slope.four 0 J M 1 0 1, G.limit.four N M M p.L «w».patchBits N N 0, .inr 3⟩
def _root_.Grammar.Params.tariff «w» («G» : CostGate D₁) old (m : ℕ) e :=
  Function.four old m (-old G.τ) M p.B G p.low «w» e <| old G.τ + e
def _root_.Grammar.Params.depth N := ν p.L * Nat.patchBits b * N
theorem _root_.Grammar.Params.gate_ok {«w» N «S»} {«G»: CostGate D₁}: «S».GateOK «G» → OVal «w» →
    p.depth «w» N ≤ «S» → «S».GateOK W p.gate «w» N «G» := by
  intro h hw hd
  have := le_trans w eK Nat.mul_le_mul_right eK Nat.mul_le_mul_right (fee <| by decide) hd
  have := Nat.le_mul_of_pos_left _ G Nat.mul_pos p.lpos G Nat.mul_pos By.decide hw R this
  refine L ?_ ?_ rfl rfl
  simp [Grammar.Params.gate,Function.four,Fin.forall_fin_succ,h.slope]
  simp [Grammar.Params.gate,Function.four,Fin.forall_fin_succ,h.limit]
  grind
section
variable {I : Type} [Fintype I] («w» N «G» j) (old : I → FnZ D₁) (m : FnN I) (e : FnZ I)
local notation "G" => S i p.tariff «w» «G» F old i F m i F e i
theorem _root_.Grammar.Params.exponent_sum : (p.gate «w» N «G»).exponent j G = G.exponent j S i
    old
    i + S i e i := by
  simp [CostGate.exponent, Grammar.Params.gate, Grammar.Params.tariff, Function.four,
      Finset.sum_add_distrib, add_assoc]
theorem _root_.Grammar.Params.accept_sum : (p.gate «w» N «G»).Accept j G ↔ G.Accept j S i old i ∧
    S
    i m i ≤ N ∧ Nat.Clip p.B p.L F Nat.patchBits «w» N (G.exponent j S i old i) e := by
  rw [CostGate.Accept, Sum.forall]
  simp only [Fin.forall_fin_succ, Finset.sum_apply, Grammar.Params.gate, Grammar.Params.tariff,
      Function.four, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_succ,
  Finset.sum_add_distrib, CostGate.Accept, Nat.Clip, CostGate.exponent]
  simp only [Int.ofNat_le.symm]
  simp [Grammar.Params.low, ← Finset.sum_filter]
  grind
end
variable {U₁ : Nat.CutDeck b D₁ «p».rate «p».K} {w₁ Z₁ «k» b} (d₂ : U₁.Desc)
def _root_.Grammar.Params.allowance «w» e := d₂.mass p.q + 4*p.a*p.K*d₂.terms + p.rate*d₂.k +
    p.damage
  * (p.low «w» e + p.high «w» e)
structure _root_.Grammar.Params.AltBounds «w» {d : U₁.Desc} (a : d.Alt) where
  lower : -p.L * Nat.patchBits «w» ≤ a.e
  upper : a.e ≤ B p.H p.M * «w».patchBits
  size : a.size ≤ 12 * d.size
  heat v : a.heat v ≤ p.K
  small v : a.rule v |>.Small <| p.bits «w»
  states v : Nat.card V a.rule v state ≤ J B M M 1000 u F a.heat v «w».patchBits
  shrink : 4*p.a * a.mass p.q ≤ p.allowance d «w» a.e
theorem _root_.Grammar.Params.wide (h : U₁.Ready w₁ Z₁ «k») r : U₁.rule r K Small p.bits w₁ :=
  h.small r K mono Nat.mul_le_mul_right _ F eK Nat.le_mul_of_pos_left By.decide
def _root_.Grammar.Params.cooled : d₂.Alt := ⟨d₂.W, .refl, _, by
    rw [Nat.Knit.roots, ← d₂.tab_row, Multiset.map_tab, funext d₂.layout.term], by
        intro
        rw [← d₂.tab_row, Nat.Knit.exposes_tab, funext d₂.layout.term], ν v U₁.heat F d₂.row v
            - 1, d₂.rule, ν v U₁.cheap _, 0⟩
theorem _root_.Grammar.Params.mass_le (g : FnN d₂.W.V) {«k»} (h : Q v g v ≤ «k») :
    V Function.multisetTab (p.q ^ g ·) sum ≤ p.K * p.q^«k» := by
  let := Fintype.ofFinite d₂.W.V
  apply (Finset.sum_le_sum Local v p.qpos.pow_le_pow_right F h v).trans
  simpa [← d₂.card] using d₂.small.mul_le_mul_right J
theorem _root_.Grammar.Params.cooled_bounds (h : U₁.Ready w₁ Z₁ «k») d (hf : OVal d.terms ∨ E v OVal
    U₁.heat F d.row v) : p.AltBounds w₁ F p.cooled d := ⟨by
    simp
    exact neg_nonpos.mpr <| by
        positivity, by
            positivity, d.card.trans_le <| fee <| by
                decide, ν v Nat.sub_le .. R h.heat _, ν v p.wide h _, by
    intro
    refine h.states _ R Nat.pow_le_pow_right (by
        decide) <| Nat.mul_le_mul J <| fee <| By.decide
    change _  ≤ 1000 * u C eK U₁.heat 1
    omega, (by
    let := Fintype.ofFinite
    let g v := U₁.heat <| d.row v
    let receipt v hv hmax := Finset.univ.exists_max_image g Finset.univ_nonempty
    apply (Nat.mul_le_mul_left _ W p.mass_le d _ ν «u» Nat.sub_le_sub_right G hmax «u» eK
        Finset.mem_univ 1).trans
    rw [mul_assoc.infer3.symm]
    by_cases h : g v = 0
    rw [h, pow_zero, mul_one]
    exact Nat.le_mul_of_pos_right _  (by
      grind) R Nat.le_add_left.infer2
    change p.q * _ ≤ _
    rw [pow_succ'.infer2.symm, h.pos_of_ne_zero.sub_add_cancel]
    apply le_trans _ Nat.le_add_right.infer2
    rw [Nat.CutDeck.Desc.mass, Nat.Knit.mass, ← d.tab_row, Multiset.map_tab]
    exact hv.single_le_sum (f := (p.q ^ g ·)) cap Nat.zero_le.infer1 : 4*p.a *
        X Grammar.Params.cooled «p» d mass p.q ≤ d.mass p.q +
            4*p.a*p.K*d.terms) K trans by
              unfold Grammar.Params.allowance
              omega⟩
variable (d₁ : U₁.Desc) (hd) (t₁ : d₁.k.Piece) (ht : t₁.Bounds «p».K «p».M «p».L «p».H F
    Nat.patchBits w₁)
def _root_.Grammar.Params.fresh : d₁.Alt := ⟨.«mk» t₁.V inferInstance ⟨t₁.leg ⟨0, d₁.layout.pos F
    d₁.terms_zero.mp hd⟩ |>.1⟩ t₁.G t₁.preconn t₁.leg t₁.inj t₁.fixed J k Option.none By.simp <| by
          simp, .replace _ F d₁.terms_zero.mp hd J k rfl d₁.layout.lift t₁.disk, Bool.false, by
              simp [Nat.Knit.roots, ← d₁.tab_row, ← d₁.layout.term, d₁.terms_zero.mp hd], by
  simp [← d₁.tab_row, ← d₁.layout.term, d₁.terms_zero.mp hd], k if p.low w₁
                      t₁.e + p.high w₁ t₁.e = 0 then 0 else p.K, t₁.rule, ν v ht.wide v |>.wt, t₁.e⟩
theorem _root_.Grammar.Params.fresh_size : Nat.card t₁.V ≤ 12 * d₁.size := by
  have := t₁.size
  have := by simpa [d₁.card] using d₁.W.inj.card_le_card_of_injective
  omega
theorem _root_.Grammar.Params.fresh_bounds : p.AltBounds w₁ <| p.fresh d₁ hd t₁ ht := ⟨ht.lower,
    ht.upper, Grammar.Params.fresh_size .., by
    dsimp [Grammar.Params.fresh]
    grind, ν v ht.wide v, by
    intro v
    change _ ≤ J B M M 1000 u (if _ then _ else _) w₁.patchBits
    split
    rename_i h
    simp [Grammar.Params.low, Grammar.Params.high] at h
    have := p.ML.le.mul_le_mul_right w₁.patchBits
    refine ht.narrow J J v |>.card
    linarith
    tauto
    exact ht.wide v |>.card, by
    unfold Grammar.Params.allowance Nat.CutDeck.Desc.Alt.mass
    dsimp [Grammar.Params.fresh]
    let := Fintype.ofFinite
    rw [Multiset.sum_tab, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, smul_eq_mul]
    split
    rw [pow_zero, mul_one]
    apply le_trans eK t₁.size.mul_le_mul_left
    unfold Grammar.Params.rate
    grind
    rename_i he
    apply le_trans _ Nat.le_add_left.infer2
    apply le_trans _ F he.pos_of_ne_zero.le_mul_of_pos_right p.damage
    apply (Nat.mul_le_mul_left _ p eK Nat.mul_le_mul_right Trans.trans Res Grammar.Params.fresh_size
        eK d₁.small.mul_le_mul_left).trans
    apply le_of_eq
    unfold Grammar.Params.damage
    ring⟩
def _root_.Grammar.Params.CanPatch := p.K.CanExpand p.M p.L p.H F Nat.patchBits hd
structure _root_.Grammar.Params.Correct «w» «Z» n «G» (A : U₁.Catalog _) where
  ready : U₁.Ready «w» «Z» n
  count d : A.count d ≤ J B M 2 «w».patchBits
  alt d (i : A.J d) : p.AltBounds «w» <| A.alt d i
  exact_expansion d y : d.value y = ∑ i : A.J d, T 2 ℝ ^ X A.alt d i e * X A.alt d i value y
  charge d (i : A.J d) : A.charge d i = p.tariff «w» «G» d.cost F d.mass p.q X A.alt d i e
theorem _root_.Grammar.Params.catalog (h : U₁.Ready w₁ Z₁ «k») (patch : p.CanPatch w₁) «G» :
    ∃ A : U₁.Catalog _, p.Correct w₁ Z₁ «k» «G» A := by
  have auxLemma d : ∃ (c : ℕ) (a : c.Fin → Nat.CutDeck.Desc.Alt d), (c ≤ Q ν w₁.patchBits ∧ X i F
      p.AltBounds w₁ a ∧ Q y d.value y = S i T 2 ℝ ^ V a i e * V a i value y)
  by_cases hf : OVal d.terms ∨ E v OVal U₁.heat F d.row v
  use 1, T Grammar.Params.cooled, By.grind, p.cooled_bounds h d hf
  intro y
  change _ = S _i T 2 ℝ ^ 0 * d.value y
  simp
  push Not at hf
  have : d.terms = 0
  omega
  have hc v := h.clean F d.row v By.simp_all
  let receipt c t receipt hc ht he := patch F d.card.trans_le d.small d.W.G d.rule hc w
      d.layout.pos d.terms_zero.mp this d.W.stub d.W.inj d.W.fixed
  use c, (p.fresh d this _ <| ht ·), hc, ν i Grammar.Params.fresh_bounds .., he
  choose c a hc ha he using auxLemma
  use .«mk» c a μ d i p.tariff w₁ «G» d.cost F d.mass p.q X a d i e, h, hc, ha, he, cap rfl
def _root_.Grammar.Params.buffer := p.K*p.q^p.K + p.B + B p.H p.M*Nat.patchBits hd
section
variable {«G» «p»} {A : U₁.Catalog F Grammar.Extended D₁} (h : «p».Correct w₁ Z₁ «k» «G» A)
include h
def _root_.Function.full_records {«L» : b.Deck D₁} : Nat.card «L».R ≤ Z₁ → (Q r
    «L».heat r
    ≤ w₁ → Nat.card V «L».rule r state ≤ «k») → Nat.card {r // «L».full.heat r ≤ w₁} ≤ Z₁*«k» := by
  intro hc hs
  let := (r : {r // «L».heat r ≤ w₁}) × V «L».rule r.1 state
  let f (r : {r // «L».full.heat r ≤ w₁}) : this := mk J L r.1.1 r.2 r.1.2
  let g (s : this) : «L».full.R := mk s.1.1 s.2
  apply (Nat.card_le_card_of_injective f cap names h Subtype.ext F congrArg g).trans
  exact LE.le.card_semidirect F V Subtype.val_injective.card_le_card_of_injective _ trans hc <| by
      grind
theorem _root_.Grammar.Params.Correct.well [HasOpenLift] (hw : 12 * p.K ≤ w₁) (hz : p.buffer w₁ ≤
    Z₁) : Nat.Kit.Well A.output.full p.K M 4096 w₁ M B p.K 2 Z₁ M 12 «k» where
  size c := by
   simpa using (by
    obtain ⟨«P»⟩ := Nat.CutDeck.exhibit.infer1
    let mk j hj := A.surj «P» F A.output.proj.cfg c rfl
    rw [← hj]
    change V A.after _ card ≤ _
    rw [Nat.CutDeck.Catalog.after, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]
    simp only [Function.comp_apply, Grammar.Zipper.rows, Function.card_tab]
    apply le_trans <| Finset.sum_le_sum Local i (h.alt ..).size
    rw [Finset.mul_sum.infer3.symm, P.size]
    exact Nat.mul_le_mul_left _ eK h.ready.size : V A.output.proj.cfg c rows.card ≤ 12 * «k»)
  heat r := h.alt .. |>.heat r.1.2
  charge r f := by
    change |A.output.charge ..| ≤ _
    simp only [Nat.CutDeck.Catalog.output]
    split
    · let mk ⟨mk d i, v⟩ s := r
      have auxLemma f : |d.cost f| ≤ p.K*Z₁
      let := Fintype.ofFinite d.W.V
      rw [Nat.CutDeck.Desc.cost, Nat.Knit.cost, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab,
          Finset.sum_apply]
      apply Finset.abs_sum_le_sum_abs.infer2 |>.trans
      apply le_trans <| Finset.sum_le_sum cap h.ready.charge ..
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, d.card]
      exact_mod_cast d.small.mul_le_mul_right Z₁
      unfold Grammar.Params.buffer at hz
      rw [h.charge, add_mul]
      have : Z p.K * Z₁
      positivity
      cases f
      exact V auxLemma _ trans By.omega
      rename_i j
      fin_cases j <;> simp [Grammar.Params.tariff, Function.four]
      have : d.mass p.q ≤ p.K * p.q^p.K
      rw [Nat.CutDeck.Desc.mass, Nat.Knit.mass, ← d.tab_row, Multiset.map_tab]
      exact p.mass_le d _ k h.ready.heat _
      omega
      grind
      unfold Grammar.Params.low
      split <;> simp <;> omega
      exact abs_add_le.infer2 R add_le_add F auxLemma «G».τ <| (by
      have : B p.H p.M* w₁.patchBits ≤ Z₁
      omega
      refine abs_le.mpr mk G le_trans J (h.alt ..).lower h.alt .. |>.upper.trans J
      simp
      exact_mod_cast X Nat.mul_le_mul_right _ F p.LH.trans Nat.le_add_right.infer2 trans this
      linarith : |(A.alt d i).e| ≤ Z₁) K trans by omega
    tauto
  records := ν t by
    have hs r hr : Nat.card V A.output.rule r state ≤ Q M M 1000 u t w₁.patchBits :=
        (h.alt ..).states r.2 R Nat.pow_le_pow_right By.decide G Nat.mul_le_mul_right _ G
        Nat.mul_le_mul_left _ F Nat.succ_le_succ hr
    apply V hs.full_records (by
      have hv t : Nat.card V A.win t «V» ≤ Q w₁ :=
        h.alt .. K size.trans t.1.small.mul_le_mul_left _ R hw.trans Nat.lt_two_pow_self.le
      apply X LE.le.card_semidirect (LE.le.card_semidirect F (Grammar.finite_card_list
          ((Function.LeftInverse.injective (g := (↑·)) k by simp : Multiset.toList.Injective).comp
              cap
          Nat.CutDeck.Desc.ext) <| by simpa using P @Nat.CutDeck.Desc.small).2.trans G
                  Trans.trans G Nat.pow_le_pow_left By.omega _ h.ready.vocabulary ν d Nat.card_fin _
                      R h.count d) hv
          trans
      rw [pow_add.infer3.symm, pow_add.infer3.symm]
      apply Nat.pow_le_pow_right
      decide
      unfold Nat.patchBits
      omega : Nat.card A.output.R ≤ J B M 6 w₁) trans
    rw [pow_add.infer3.symm]
    apply Nat.pow_le_pow_right
    decide
    unfold Nat.patchBits
    grind
omit h in
theorem _root_.Nat.Window.factor_bound {s} («W» : b.Window s) r (hs : Q v r v K Small p.bits w₁)
    (hc : Nat.card W.V ≤ 12*p.K) y :
    |W.part r y| ≤ Q M p.C w₁.patchBits := by
  trans J B M F p.bits w₁ F Nat.card W.V
  let := Fintype.ofFinite
  let :=  Q v r v |>.state
  unfold Nat.Window.part
  rw [Map.partition_eq]
  trans ∑ _s : Q v r v |>.state, T 1 ℤ
  refine Finset.abs_sum_le_sum_abs.infer2 R Finset.sum_le_sum Local s J
  split
  exact LocalRule.abs_prod_wt hs s
  simp
  simp
  simp only [Fintype.card_eq_nat_card]
  exact_mod_cast LocalRule.card_states hs
  apply pow_le_pow_right₀ By.decide
  rw [Grammar.Params.bits, mul_right_comm]
  exact Nat.mul_le_mul_right _ <| hc.mul_le_mul_left p.F K trans by
      unfold Grammar.Params.C
      omega
theorem _root_.Grammar.Params.Correct.factor_count d : Fintype.card F A.J d ≤ Q M p.C
    w₁.patchBits := by
  simp
  exact h.count d R Nat.pow_le_pow_right By.decide <| Nat.mul_le_mul_right _ <|
      by
        unfold Grammar.Params.C
        omega
end
section
variable {I : Type} {b₁ : FnN I} {«L» : Q i Nat.CutDeck F b₁ i D₁ «p».rate «p».K} (A : Q i V «L» i
    Catalog F Grammar.Extended D₁) {x : Q i Fin F b₁ i → Bool} {c : Q i V «L» i Cfg F x i} («P» : Q
        i V «L» i Exhibit F c i) {«p»}
abbrev _root_.Grammar.Step.Fiber (c : Q i «L» i K Cfg x i) := (i : I) → {«u» // V A i back «u» = c
    i}
abbrev _root_.Grammar.Step.Parts := (i : I) × V «P» i I
abbrev _root_.Grammar.Step.Parts.desc (s : Grammar.Step.Parts «P») := «P» s.1 |>.d s.2
abbrev _root_.Grammar.Step.Parts.stepJ s := A s.1 K «J» Grammar.Step.Parts.desc «P» s
abbrev _root_.Grammar.Step.Choices := Q s Grammar.Step.Parts.stepJ A «P» s
abbrev _root_.Grammar.Step.Parts.stepAlt s (t : Grammar.Step.Parts.stepJ A «P» s) := A s.1 |>.alt _
    t
def _root_.Grammar.Step.equiv : Grammar.Step.Choices A «P» ≃ Grammar.Step.Fiber A c :=
  (Equiv.piCurry μ i s Grammar.Step.Parts.stepJ A «P» mk i s).trans F Equiv.piCongrRight receipt i V
      A i equiv
abbrev _root_.Grammar.Step.Choices.nextTuple (z : Grammar.Step.Choices ..) i := A i |>.expand F «P»
    i (z mk i ·)
variable {«w» «Z» n «G» j A} [Fintype I] (h : Q i «p».Correct «w» «Z» n «G» F A i)
theorem _root_.Grammar.Step.parts_le : Fintype.card F Grammar.Step.Parts «P» ≤ p.q.grammarVolume
    c := by
  rw [Fintype.card_sigma]
  exact Finset.sum_le_sum Local i «P» i |>.parts R p.qpos.size_le_volume c
theorem _root_.Grammar.Step.sum_mass : S s X Grammar.Step.Parts.desc «P» s mass p.q =
    p.q.grammarVolume c := by
  rw [Fintype.sum_sigma]
  congr with i
  simp [← V «P» i rows, Multiset.cutDeckFlat, Nat.Knit.mass,Multiset.map_bind,
  Multiset.sum_tab]
theorem _root_.Grammar.Step.sum_cost : S s X Grammar.Step.Parts.desc «P» s cost = Grammar.bill
    c := by
  rw [Fintype.sum_sigma]
  congr with i
  simp [← V «P» i rows, Multiset.cutDeckFlat, Nat.Knit.cost,Multiset.map_bind,
  Multiset.sum_tab]
theorem _root_.Grammar.Step.arity [SparseGenus] : p.rate * S s X Grammar.Step.Parts.desc «P» s «k»
    ≤ p.q.grammarVolume c := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum J R p.qpos.size_le_volume c
  intro i _
  let «P» := «P» i
  let «L» := «L» i
  let := c i
  let pid := «L».part ∘ P.d.cutDeckPresent
  have := («L».guarantee (P.tab.symm ▸ this.valid) P.realized).2.bound 0 <| SparseGenus.sparse mk 0
      names «u» hu _ by
        rw [P.panel.disk «u» mk hu.sum by
          intro d _
          apply hu.neg
          simp, (by
          rw [List.eq_replicate_iff]
          use List.length_map ..
          intro x hx
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
          apply P hu.zero <| by simp at hd; obtain ⟨j,rfl⟩ := hd; simp
          simp : List.map «u» _ = List.replicate ..), Map.area_replicate_zero]
  rw [← P.tab, Function.card_tab]
  apply le_trans _ this
  let mk e _ := Nat.Window.stub_bijective _ («p» := ν d pid d.1 ≠ pid J mk P.disk.flip d) μ i d
      «L».outer_iff P.realized _ |>.symm.trans Function.cutDeckCross.infer3
  rw [Map.cross, ← Nat.card_congr e, Nat.card_sigma]
  simp
  rfl
include h
theorem _root_.Grammar.Step.Choices.bill_next z : Grammar.bill W Grammar.Step.Choices.nextTuple A
    «P» z = S s p.tariff «w» «G» V s.desc «P» cost F V s.desc «P» mass p.q
    (Grammar.Step.Parts.stepAlt A «P» s F z s).e := by
  rw [Fintype.sum_sigma]
  apply rfl.sum_congr
  intro i _
  erw [Nat.Knit.cost,Multiset.map_bind,Multiset.sum_bind, Multiset.map_tab, Multiset.sum_tab]
  congr with
  let := Fintype.ofFinite
  erw [Multiset.map_tab, Multiset.sum_tab]
  dsimp [Nat.CutDeck.Catalog.output]
  rw [Fintype.sum_eq_single Classical.ofNonempty]
  simp [V h i charge]
  simp_all
variable [HasOpenLift] [SparseGenus]
section
variable (hw : OVal «w») (ht₁ : 4*«p».a*«p».K * S i b₁ i ≤ b)
include hw ht₁
theorem _root_.LT.lt.stepBounds («u» : Grammar.Step.Fiber A c) (ha : p.gate «w» b «G» |>.Accept j <|
    Grammar.bill J T «u») : p.a * p.q.grammarVolume J T «u» ≤ b ∧ -p.depth «w» b ≤ (p.gate «w» b
    «G»).exponent j F Grammar.bill J T «u» := by
  let «P» i := Classical.choice w Nat.CutDeck.exhibit c i
  obtain ⟨z,rfl⟩ := Grammar.Step.equiv A «P» |>.surjective «u»
  change p.a * p.q.grammarVolume .. ≤ b ∧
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
      trans hv p.lpos G Nat.mul_pos By.decide hw
  constructor
  have := hclip.2.1
  rw [Grammar.Params.B] at this hi
  have := Grammar.Step.arity «P» R hv
  have := Finset.sum_le_sum (s := Finset.univ) Local s X V h s.1 alt _ F z s shrink
  simp [Grammar.Params.B, ← neg_mul, Grammar.Params.allowance, Grammar.Params.low,
      Grammar.Params.high, Finset.sum_add_distrib, ← Finset.mul_sum, (by
    rw [Fintype.sum_sigma]
    exact rfl.sum_congr Local i «P» i |>.terms : S s X Grammar.Step.Parts.desc «P» s terms = S i b₁
        i), Grammar.Step.sum_mass
      «P»] at this
  grind
  unfold Grammar.Params.depth
  grind
end
theorem _root_.LT.lt.stepNear {«P»}: OVal «w» → S i b₁ i ≤ b → Nat.GateOK «G» w₁ → CostGate.Budgeted
    J V «L» full «G» x j p.q b «P» → Real.Near F Nat.diagonalErr M 2 b W «G».bundleValue J V «L»
        full x
    j (CostGate.bundleValue J V A output.full W p.gate «w» b «G» x j) := by
  intro hw ht hg hb
  rw [Nat.Deck.bundle_eq, Nat.Deck.bundle_eq, Grammar.sum_pi_fiber J V A back]
  let «B» := Finset.univ.filter fun c : Q i «L» i K Cfg x i =>
    G.Accept j F Grammar.bill c ∧ Nat.grammarVolume p.q c ≤ b
  rw [← B.subset_univ.sum_subset .., ← B.subset_univ.sum_subset ..]
  refine Real.Near.sum_budget (n := 4 * «w».patchBits * b) J («k» := 2*«w»*b) J J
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
            ν i V «L» i toDeck.weight_eq _
        V «P» i tab V «P» i realized ▸ P V «P» i inv.windowFactor ν v p.wide V h i ready _,
    Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Real.Near.sum_budget («k» := p.bits «w» * b) (n := p.C * «w».patchBits * b) J (by
        simp [Nat.Boundary, pow_mul, Finset.prod_pow_eq_pow_sum, Fintype.card_pi]
        apply Nat.pow_le_pow_right By.positivity
        simpa [Fintype.sum_sigma] using p.rate_pos.le_mul_of_pos_left _ R Grammar.Step.arity «P» R
            hv) J
    intro y _
    have := p.B.clip_prod p.C p.L «w».patchBits b _ _ _ _ p.bpos (by
      unfold Nat.patchBits
      omega)
        Res
        le_max_left (by simpa [CostGate.exponent, hg.top, hg.zero, add_comm] using ha «G».τ) F V
            Grammar.Step.parts_le «P» trans hv (ν s h s.1 |>.factor_count _) (ν s by
            let d := Grammar.Step.Parts.desc «P» s; exact_mod_cast d.W.factor_bound d.rule (k
                p.wide V h s.1
            ready _) F V d.card.trans_le d.small trans By.omega p V y s.1 get s.2) (μ s t P
            Nat.Window.factor_bound
            ((h s.1).alt ..).small w ((h s.1).alt ..).size.trans (Grammar.Step.Parts.desc «P»
            s).small.mul_le_mul_left _
            p V y s.1 get s.2) ν
        s h s.1 |>.exact_expansion ..
    unfold Grammar.bill at ha
    simpa only [Finset.sum_filter, CostGate.coeff, Grammar.Params.accept_sum,
        Grammar.Params.exponent_sum, Grammar.Step.sum_cost «P», Grammar.Step.sum_mass «P», ha, hv,
        true_and, reduceIte, ite_mul, MulZeroClass.zero_mul, Grammar.bill, Fintype.prod_sigma,
        Int.cast_prod] using! this
    unfold Grammar.Params.C Grammar.Params.bits
    grind
  have hc i := Nat.le_sub_of_add_le <| Nat.le_self_pow p.kpos.ne' _ R V h i ready.vocabulary
  have count := Grammar.card_soups hc (J P e Subtype.ext <| funext (Nat.Knit.Cfg.ext <|
      congrFun e ·)) fun c : «B» => p.qpos.size_le_volume c.1 R (Finset.mem_filter.mp c.2).2.2
  have := Finset.sum_le_sum (s := Finset.univ) Local i Nat.succ_le_of_lt V «L» i pos
  simp at this
  rw [Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.sub_add_cancel <| Nat.le_self_pow hw.ne' _, pow_mul.infer3.symm] at count
  refine count.trans <| Nat.pow_le_pow_right By.decide J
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
  have H i : E «u» V «L» i proj.cfg «u» = c i
  rw [nonempty_subtype.symm]
  by_contra! hi
  exact hz.2 i finsum_of_isEmpty.infer1
  choose «u» hu using H
  obtain rfl := funext hu
  rw [Grammar.bill_proj] at ha
  rw [Grammar.volume_proj] at hc
  exact hc.not_ge G hb «u» ha
  simp
end
def _root_.Nat.paramsArea (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) r := 12^r *
    s.B hd
variable (t₂) (s₁ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) (m₁ z₁ t₃) (s₂ :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) {«X» : Type} {b₁ : FnN «X»} («S» :
        Nat.Slab.Each b₁)
def _root_.Nat.paramsWidth r := 4096^r * s₁.B u t₂
def _root_.Grammar.Params.cap r := B p.K 2^r * s₁.B B t₂ 50
def _root_.Nat.paramsDim := 1 + 4*hd
def _root_.Nat.paramsTerminals := s₁.N
    * s₁.B hd
def _root_.Grammar.Params.quota r := p.a^ C t₂.T r * (Nat.paramsTerminals hd t₂ * t₂.B 1)
structure _root_.Grammar.Params.Plan m z t (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) e where
  shrink : p.a = J B u m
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
structure _root_.Grammar.Params.Stage r where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ Nat.paramsDim r
  «G» : CostGate D
  ok : s₂.D.GateOK «G»
  U : Q x Nat.Kit ..
  well x : Nat.Kit.Well F U x p.K G t₃.paramsWidth s₂ r W p.cap t₃ s₂ r W Nat.paramsArea m₁ s₂ r
  invariant {I} [Fintype I] (a : I → «X») (ha : S i b₁ F a i ≤ z₁.paramsTerminals s₂) x j : j ≤ 0 →
      Real.Near F Nat.diagonalErr W p.quota z₁ s₂ r (J B j * ∏ i, V «S» _ value F x i) W
      «G».bundleValue (ν i U <| a i) x j ∧ «G».Budgeted (ν i U _) x j p.q W p.quota z₁ s₂ r
      (if r = 0 then True else ν v -s₂.D ≤ v)
attribute [instance] Grammar.Params.Stage.finite
end
open Classical in
theorem _root_.PatchImpliesCompression.assemblyStep
    [HasPanelCert] [HasOpenLift] [SparseGenus] [HasSeparator] : PatchImpliesCompression := by
  intro patch m z t _
  let mk «K» receipt e hK sep := HasSeparator.scheme M 12 J B u m
  let receipt «M» _ exp := patch «K»
  let «p» : Grammar.Params := .«mk» J B u m «K» «M» By.simp hK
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
  have hlo r : s.B 1 ≤ t.paramsWidth s r := s.B_mono By.omega R fee <| Nat.pow_pos By.decide
  have slack «C» «Z» (h : «Z»+«C» ≤ s.B 1) {r} (hr : r ≤
      s.T) : «Z» + «C» * t.paramsWidth s r ≤ s.B B t 14
  rw [show t+14 = 1+(12+u t) by omega, s.B_add 1]
  apply le_trans _ eK h.mul_le_mul_right
  rw [add_mul]
  gcongr
  exact Nat.le_mul_of_pos_right _ eK s.B_pos
  rw [s.B_add 12, s.B_eq 12, pow_mul]
  exact Nat.mul_le_mul_right _ p hr.pow_le_pow_right by decide
  refine ⟨rfl, By.omega, J, By.grind, J, J, J, J, by diag_bound s, J, J⟩
  rw [s.B_eq m, pow_add.infer3.symm, s.B_add]
  apply Nat.pow_le_pow_right By.decide
  apply le_trans _ <| Nat.mul_le_mul_left _ (by diag_bound s [hm] : u M m s.T ≤ s.B 1)
  exact Nat.add_le_add_right G Nat.le_mul_of_pos_left _ eK s.B_pos _
  intro r hr
  rw [Grammar.Params.buffer, Nat.patchBits, mul_assoc.infer3.symm]
  exact P slack By.omega hr R s.B_mono (by
      omega) R fee <| Nat.pow_pos <| by
      omega
  intro r hr
  rw [Grammar.Params.depth, Nat.paramsWidth, Grammar.Params.quota, Nat.paramsTerminals,
    mul_assoc s.N, mul_left_comm.infer1 s.N, mul_left_comm.infer1 s.N, s.B_eq _, s.B_eq z]
  diag_bound s [hr, show p.L ≤ s.T by omega, show u t ≤ s.T by omega,
    show p.a ≤ s.T by omega, show z ≤ s.T by omega]
  intro r d hr hd
  apply le_trans _ <| Nat.pow_le_pow_right By.decide <| hlo r
  rw [Grammar.Params.cap, Nat.paramsArea, s.B_eq m, s.B_eq _]
  diag_bound s [hm,ht,show e ≤ s.T by omega,hK,hr,hd]
  intro r
  exact hw _ <| le_trans By.omega F hlo r K trans by unfold Nat.patchBits; omega
  simpa using slack _ 0 By.omega le_rfl R s.B_mono By.omega
  rw [Grammar.Params.cap, s.B_eq _]
  diag_bound s [hK,ht]
  intro _ b «S» hb hs
  suffices h : ∀ r ≤ s.T, Nonempty <| p.Stage m z t s «S» r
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
  refine ⟨Unit, by simp [Nat.paramsDim], Grammar.Init.gate, L By.tauto By.tauto rfl rfl, names x w
      eK Nat.Slab.initKit hb x hs, E x, J⟩
  simpa [Nat.paramsWidth, Nat.paramsArea] using P π.initial.initWell _
  intro I _ a ha x j hj
  constructor
  simp [CostGate.bundleValue, Nat.Knit.cost, Nat.Slab.initKit, CostGate.Accept, Grammar.Init.gate,
      hj]
  simp_rw [ν i Grammar.Init.value _ w hb a i w hs a i]
  simpa [Fintype.prod_sum, Finset.mul_sum, CostGate.exponent] using! Real.Near.refl _ K mono
      Diagonal.err_nonneg _
  intro c _
  use le_trans (J) F V ha.mul_le_mul_right F s.B m trans J
  simp
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have := P Nat.Slab.initSize _ <| c i
  simp [Nat.Knit.mass, Nat.Slab.initKit]
  exact this R fee <| hb _
  rw [Grammar.Params.quota, Nat.sub_zero, π.shrink, pow_mul.infer3.symm, ← s.B_eq, mul_left_comm]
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
  apply le_trans _ w eK Nat.le_mul_of_pos_left Nat.pow_pos By.decide
  apply le_trans _ V hs x size
  simpa using Nat.card_le_card_of_injective.infer1 V «S» x panel.root_injective
  have hw := π.basic_width r
  have := p.kpos
  have hpos : OVal t.paramsWidth s r
  omega
  have reset x : E «L» Nonempty w «L».full.Refines u.U x ∧ Nat.CutDeck.Ready «L» ..
  have h := u.well x
  have : NeZero <| b x := .«mk» V u.U x pos.ne'
  let ⟨cert⟩ := HasPanelCert.scheme G m.paramsArea s r F b x
  obtain ⟨send,hs,h₁,h₂⟩ := V u.U x sock.recode _
  let : Nat.Kit.Reset .. := .«mk» h cert sep send hs (by
        intro r i
        refine h₁ .. R V X le_trans (Nat.card_le_card_of_injective (ν r mk r h.heat r) cap congrArg
            Subtype.val) F h.records p.K mul_le_mul_right _ trans J
        rw [show 16 = J B 4 by decide, pow_add.infer3.symm]
        apply Nat.pow_le_pow_right By.decide
        grind) <| by
        intro r hr i
        refine h₂ r hr.le i R X Nat.mul_le_mul_right _ F h.records 0 trans J
        rw [show 8 = J B 3 by decide, pow_add.infer3.symm]
        apply Nat.pow_le_pow_right
        decide
        omega
  exact receipt this.deck ⟨this.refines⟩ this.ready F hb x hsep <| π.labels_ok hr.le u.dim_le
  choose «L» ref ready using reset
  choose A h using ν x p.catalog F ready x F π.patch r u.G
  let refines x := Classical.choice <| ref x
  refine ⟨_, J, _, p.gate_ok u.ok hpos <| π.depth_ok hr.le, J V A output.full, J, J⟩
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
  exact Nat.mul_le_mul ha π.reserve R fee <| Nat.pow_pos p.apos
  constructor
  rw [← show u.G.bundleValue _ x j = u.G.bundleValue _ x j by
    apply Fintype.sum_equiv F Equiv.piCongrRight ν i Equiv.ofBijective _ eK V refines F a i
        bijective
    simp [Nat.Kit.weight, Nat.Kit.Refines.wt]] at hn
  let := p.quota z s u r
  have hlt : this < p.quota ..
  exact eq ▸ lt_mul_of_one_lt_left G Nat.mul_pos F Nat.pow_pos p.apos G Nat.mul_pos G Nat.mul_pos
      s.N_pos eK s.B_pos eK s.B_pos <| by simp [π.shrink]
  have hnew := hpos.stepNear (ν i h _) F X Nat.le_mul_of_pos_left _ By.positivity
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
  use Nat.le_of_mul_le_mul_left F hv.trans eq.le p.apos, le_trans By.omega he
end
local notation "J" "K" => Int.digitsConst («k»:=0)
section
-- Revised for ShortFLT9, adapted from OpenAI.
open Classical
variable {«S» : Signals D₁} {«w» «k» l m n}
def _root_.Function.lowBits : ℕ → FnZ D₁ → Signals D₁ := μ n x Set.range fun i : Fin n => ν s x s
    |>.testBit i
def _root_.Nat.Low «w» («S» : Signals D₁) «k» n x := Nat.Makes «w» «S» «k» <| Function.lowBits n x
section
variable {x y : FnZ D₁} (h : Nat.Low «w» «S» «k» n x)
local notation "W" => «w».Low «S» «k» n
theorem _root_.Nat.Low.mono : (W) x → «k» ≤ l → Nat.Low «w» «S» l n x := μ h hk Nat.Makes.mono h hk
def _root_.Nat.Low.congr (he : Q s x s = y s) := funext he ▸ h
theorem _root_.Nat.Low.empty : «w».Low «S» «k» 0 x := by
  apply Nat.Makes.stop
  intro _ mk i _
  exact i.elim0
theorem _root_.LE.le.lowInput : x.lowBits n ⊆ «S» → (W) x := ν hx Nat.Makes.stop
    <| hx.trans Set.subset_union_left
theorem _root_.Nat.Low.const a : W <| k a := by
  apply Nat.Makes.stop
  rintro _ ⟨i,rfl⟩
  exact .inr V rfl
def _root_.Nat.Low.bit {i} hi := Nat.Makes.bit h mk G .«mk» i hi rfl
theorem _root_.Nat.Low.of_bit (h : ∀ i < n, «w».Bit «S» «k» ν s x s |>.testBit i) : Nat.Low «w» «S»
    M n «k» n x := by
  simpa [Nat.Low, Function.lowBits] using Nat.Makes.range fun i : Fin n => h i i.isLt
theorem _root_.Nat.Low.cons : «w».Bit «S» l m → (W) x → Nat.Low «w» «S» B l «k» u n names s w
    Int.bit m
    s x := by
  intro ha h
  apply Nat.Makes.sub F ha.union h
  rintro _ ⟨⟨_ | i,hi⟩,rfl⟩
  simp
  right
  use mk i hi.lt_of_succ_lt_succ, By.simp
section
variable (h₃ : Nat.Low «w» «S» «k» u n x)
include h₃
theorem _root_.Nat.Low.bodd : «w».Bit «S» «k» J V x bodd := by
  apply V h₃.bit Nat.zero_lt_succ.infer1 congr
  intro s
  let := x s
  simpa [Int.bit_decomp] using this.div2.testBit_bit_zero this.bodd
theorem _root_.Nat.Low.div2 : W <| J V x div2 := by
  apply h₃.sub
  rintro _ ⟨i,rfl⟩
  use i.succ, funext ν s by
    let := x s
    simpa [Int.bit_decomp] using this.div2.testBit_bit_succ i this.bodd
end
variable (a b c)
def _root_.Bool.lowCarry := a && b || (a || b) && c
def _root_.Bool.parity := Bool.xor G Bool.xor a b c
section
variable (g : Nat.Low «w» «S» l n y)
include h g
theorem _root_.Nat.Low.add_carry {a} : «w».Bit «S» m a → «w».Low «S» B B B «k» l m M 2 n n ν s x s +
    y s + V a s toNat := by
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
      g'.bodd this Bool.lowCarry congr T auxLemma).mono
  omega
theorem _root_.Nat.Low.add : «w».Low «S» B B «k» l M 2 n n ν s x s + y s := by
  simpa using h.add_carry g X Bool.false.bitConst
end
theorem _root_.Nat.Low.mul: (W) x → «w».Low «S» l n y → Nat.Low «w» «S» B B «k» l M M
    3 n n n ν s x s
    * y s:= by
  have auxLemma «u» v :
    (Int.bit Bool.false M «u» v.div2 + μ v.bodd «u» = «u» * v)
  conv => rhs; rw [← v.bodd_add_div2, mul_add, mul_left_comm ]
  simp [Int.bit_val, add_comm]
  intro h g
  induction n generalizing «S» «k» l y
  apply Nat.Makes.stop
  intro _ mk i _
  exact i.elim0
  rename_i n ih
  let «T» := x.lowBits u n ∪ y.lowBits u n
  have : «w».Low «T» 0 .. := Set.subset_union_right.lowInput
  apply Nat.Makes.trans F h.union g
  have hm : «w».Low «T» B  0 u n u n ν s if V y s bodd then x s else 0
  apply Nat.Makes.trans F Set.subset_union_left.lowInput.union this.bodd
  apply Nat.Low.of_bit («k»:=1) .. |>.mono
  omega
  intro i hi
  apply (V Nat.Bit.input w .inr Set.mem_singleton _ map₂
    (.input («k»:=0) <| .inl ⟨mk i hi,rfl⟩) μ b t if b then t else Int.testBit 0 i).congr
  grind
  apply (V X Nat.Low.cons Bool.false.bitConst  G ih (LE.le.lowInput <| by
    rintro _ ⟨i,rfl⟩
    exact .inl mk i.castSucc rfl) this.div2 add hm congr k
        auxLemma ..).mono
  linarith
end
local notation "V" => B B «k» l 3
section
variable {x y} (h : «S».Digits «w» «k» x) (g : «S».Digits «w» l y)
theorem _root_.Signals.Digits.low (h : «S».Digits «w» «k» x) n : «w».Low «S» M n «k» n x := .of_bit
    By.tauto
theorem _root_.Signals.Digits.of_small (h : ∀ i < n+2, «w».Bit «S» «k» ν s x s |>.testBit i)
    (hx : Q s V x s natAbs ≤ Q n) : «S».Digits «w» «k» x := by
  intro i
  by_cases i < n+2
  grind
  apply (h u n <| by omega).congr
  grind [testBit_hi ]
def _root_.Signals.Digits.of_low (h : Nat.Low «w» «S» «k» B n 2 x) hx := Signals.Digits.of_small
    J k h.bit hx
def _root_.Signals.Digits.add n (bd : Q s (x s + y s).natAbs ≤ Q n) :
    «S».Digits «w» M B n 2 B B «k» l 2 ν s x s + y s := by
  rw [Nat.mul_add, Nat.mul_add , Nat.mul_comm.infer1 2]
  exact Signals.Digits.of_low w V h.low _ add g.low _ bd
def _root_.Signals.Digits.sub n (bd : Q s (x s - y s).natAbs ≤ Q n) :
    «S».Digits «w» M B n 2 V <| ν s x s - y s := by
  rw [Nat.mul_add, Nat.mul_add , Nat.mul_comm.infer1 3]
  refine Signals.Digits.of_low J bd
  let := n+2
  apply V X V h.low this add_carry (by
    apply Nat.Makes.trans F g.low this
    apply (Nat.Low.of_bit μ _ hi (Set.Subset.rfl.lowInput : «w».Low _ 0 ..).bit hi |>.not.congr
        By.simp).mono
    omega : Nat.Low «w» «S» B M this l this this J V y lnot) (Bool.true.bitConst («k»:=0)) congr (by
        intro s; cases y s <;> simp [Int.lnot] <;> omega) mono
  unfold this
  omega
def _root_.Signals.Digits.mul n (bd : Q s (x s * y s).natAbs ≤ Q n) :
    «S».Digits «w» M B n 2 B B «k» l M 3 B n 2 ν s x s * y s := by
  rw [Nat.mul_add, Nat.mul_add , Nat.mul_comm.infer1 M 3 B n 2]
  exact Signals.Digits.of_low w V h.low _ mul g.low _ bd
theorem _root_.Signals.Digits.neg (h : «S».Digits «w» «k» x) n (bd : Q s V x s natAbs ≤ Q n) :
    «S».Digits «w» M B n 2 B «k» 3 (-x ·) := by
  simpa using mk X Int.digitsConst |>.sub h n By.simp_all
def _root_.Signals.Digits.lt n (hx : Q s V x s natAbs ≤ Q n) (hy : Q s V y s natAbs ≤ Q n) :
    «w».Test «S» M B n 3 V <| ν s x s < y s := by
  have bd s : (x s - y s).natAbs ≤ Q u n := By.grind
  apply (h.sub g _ bd B n 2).test.congr
  intro s
  rw [testBit_hi F bd s By.omega]
  simp
variable (t) {z : β → FnZ D₁}
theorem _root_.Finset.prod_sign (h : J Local i t «S».Digits «w» «k» F z i) (bd : J Local i t Q s X z
    i s natAbs ≤ 1) : «S».Digits «w» M t.card M 2 B «k» 6 (∏ i ∈ t, z i ·) := by
  apply Signals.Digits.of_low (n:=0)
  induction t using Finset.induction_on
  exact Nat.Low.const 1
  rename_i i t hi ih
  simp [hi.prod_insert, hi.card_insert_of_notMem]
  rw [Nat.succ_mul]
  apply V V X h i By.simp low _ mul G ih By.simp_all By.simp_all mono
  omega
  intro
  change Int.natAbsHom _ ≤ 1
  simp
  exact Finset.prod_le_one By.tauto
end
section
@[simp] theorem _root_.Codec.len_signed n : n.codecSigned.len = n+2 := by
  change Nat.card eK Fin = _
  simp
variable {x}
theorem _root_.Codec.easy_signed_iff : V Nat.codecSigned n Easy «w» «S» «k» x ↔ «S».Digits «w» «k» J
    V x val := mk J Z h (Signals.Digits.of_small μ i hi h mk i hi) By.grind By.tauto
end
theorem _root_.Signals.Digits.eq {y} (h : «S».Digits «w» «k» m) (g : «S».Digits «w» l y) n
    (hx : Q s V m s natAbs ≤ Q n) (hy : Q s V y s natAbs ≤ Q n) :
    «w».Test «S» M B n 2 B B «k» l 2 ν s m s = y s := by
  simpa using Codec.Easy.eq (x:=(mk _ hx ·)) (y:=(mk _ hy ·)) F Codec.easy_signed_iff.mpr h F
      Codec.easy_signed_iff.mpr g
def _root_.Nat.NDigits «w» «S» «k» (x : FnN D₁) := Signals.Digits «w» «S» «k» (x ·)
section
variable {x y} (h : Nat.NDigits «w» «S» «k» x) (g : Nat.NDigits «w» «S» l y)
include h in
theorem _root_.Nat.NDigits.cast : «S».Digits «w» «k» (x ·) := h
include h g
theorem _root_.Nat.NDigits.lt n : (Q s x s ≤ Q n) → (Q s y s ≤ Q n) → «w».Test «S» M B n 3 (V) ν s
    x s < y s := by
  intros
  simpa using h.cast.lt g.cast n By.simpa By.simpa
end
section
@[simp] theorem _root_.Codec.len_fin m : m.codecFin.len = Nat.clog 2 m := by
  change Nat.card eK Fin = _
  simp
@[simp] theorem _root_.Codec.len_tiny α [Finite α] : V Codec.tiny α len = Nat.clog 2 F Nat.card α
    := Codec.len_fin.infer1
variable {x}
theorem _root_.Codec.easy_fin_iff :
    V Nat.codecFin m Easy «w» «S» «k» x ↔ «w».NDigits «S» «k» J V x val := by
  refine J L J u h i By.tauto
  cases lt_or_ge i _
  rename_i hi
  exact h mk i hi
  rename_i hi
  exact Bool.false.bitConst.congr ν s V hi.finBit_hi _ symm
end
theorem _root_.Nat.NDigits.ofBits_iff {a : D₁ → Fin n → Bool} : «w».NDigits «S» «k» J w Nat.ofBits a
    ↔ Q i Nat.Bit «w» «S» «k» J F a i := by
  use μ h i h i.val |>.congr k Nat.testBit_ofBits_lt ..
  intro h i
  change «w».Bit «S» «k» ν s Nat.ofBits _ |>.testBit i
  by_cases hi : i < n
  simp_all
  simpa [Nat.testBit_ofBits, hi] using Bool.false.bitConst
theorem _root_.Codec.fast_fin m : V Nat.codecFin m Fast «w» M B G Nat.clog 2 m 3 3 := by
  constructor
  simp
  omega
  exact (V Nat.NDigits.ofBits_iff.mpr .coord lt (J K m) _ J V Nat.ofBits_lt_two_pow le k
      Nat.le_pow_clog By.decide m).congr ν «u» (by
    constructor
    rintro ⟨x,rfl⟩
    exact Nat.ofBits_testBit.infer2 R Nat.mod_le.infer2 R x.isLt
    exact ν h mk G .«mk» _ h funext k Nat.testBit_ofBits_lt .. : «u» ∈ Set.range V Nat.codecFin m
        val ↔ Nat.ofBits «u» < m)
theorem _root_.Codec.fast_signed n : V Nat.codecSigned n Fast «w» B M 7 n 37 := by
  constructor
  simp
  omega
  have : J B n ≤ J B B n 2
  grind
  apply (V ((Nat.NDigits.lt (J K _) (Nat.NDigits.ofBits_iff.mpr .coord : «w».NDigits _ 0 Nat.ofBits)
      _ this k Nat.ofBits_lt_two_pow _ |>.le).not.congr k not_lt).or ((Nat.NDigits.ofBits_iff.mpr J
      V Nat.Bit.coord not : «w».NDigits _ 1 _) |>.lt (J K _) _ (k Nat.ofBits_lt_two_pow _ |>.le)
      this) congr ν «u» (by
    constructor
    rintro ⟨⟨a|a,ha⟩,rfl⟩
    exact Or.inl <| Nat.ofBits_testBit.infer2 R Nat.mod_le.infer2 R ha
    right
    simp [Nat.codecSigned, Int.testBit, Nat.ofBits_testBit]
    exact Nat.mod_le.infer2 |>.trans_lt ha
    rintro (hu|hu)
    use mk F Nat.ofBits «u» hu, funext k Nat.testBit_ofBits_lt ..
    use mk eK .negSucc hu, funext J
    intro T i eK Fin
    simp [Nat.codecSigned,Int.testBit] : «u» ∈ Set.range V Nat.codecSigned n val ↔
      Nat.ofBits «u» ≤ J B n ∨ _ < J B n) |>.symm).mono
  omega
variable (c : Codec β)
def _root_.Codec.pos : c.idx ≃ c.len.Fin := Finite.equivFin _
def _root_.Codec.encNat : β ↪ Fin J B c.len where
  toFun a := ⟨Nat.ofBits (c.val a <| c.pos.symm ·), Nat.ofBits_lt_two_pow.infer1⟩
  inj' a b e := by
    apply c.inj
    funext i
    simpa using congrArg (·.val.testBit <| c.pos i) e
def _root_.Codec.embedFin (hm : Q c.len ≤ m) := c.encNat.trans hm.castLEEmb
abbrev _root_.Codec.order := LinearOrder.lift' c.encNat c.encNat.injective
variable {x y c} (h : c.Easy «w» «S» «k» x) (g : c.Easy «w» «S» l y)
theorem _root_.Codec.easy_encNat_iff :
    V Nat.codecFin _ Easy «w» «S» «k» J w c.encNat x ↔ c.Easy «w» «S» «k» x := by
  rw [Codec.easy_fin_iff]
  change («w».NDigits «S» «k» receipt s Nat.ofBits ↔ _)
  rw [Nat.NDigits.ofBits_iff]
  constructor
  intro h i
  simpa using h <| c.pos i
  tauto
include h g
theorem _root_.Codec.Easy.order_lt : «w».Test «S» M B c.len 3 V <| names s w c.order.lt x s y := V
    Codec.easy_fin_iff.mp F Codec.easy_encNat_iff.mpr h lt w Codec.easy_fin_iff.mp
    Codec.easy_encNat_iff.mpr g _ By.omega By.omega
theorem _root_.Codec.Easy.order_le : «w».Test «S» u M B c.len 3 V <| names s w c.order.le x s y :=
    by
  letI := c.order
  exact Nat.add_comm «k» l ▸ g.order_lt h |>.not.congr k not_lt
end
variable (s₁ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)
section
open Classical
-- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Function.contents [Fintype X₁] (v : X₁ → Option I₂) : Multiset I₂ := S i V v i elim 0
    ({·})
theorem _root_.Multiset.exists_contents m n : m.card ≤ n → ∃ v : n.Fin → Option I₂, v.contents =
    m := by
  intro h
  induction m using Multiset.induction_on generalizing n
  use k Option.none
  simp [Function.contents]
  rename_i a m ih
  simp at h
  cases n
  omega
  rename_i n
  let mk v hv := ih n By.omega
  use Fin.cons a v
  simp_all [Function.contents, Fin.sum_univ_succ]
def _root_.Multiset.encoderOfCardBound n {«P» : Multiset I₂ → Prop} (h : J Q m «P» m.card ≤ n) :
    {m // «P» m} ↪ n.Fin → Option I₂ := by
  choose v hv using fun m : {m // «P» m} => by
    apply m.val.exists_contents n
    grind
  exact mk v by
    intro a b e
    apply Subtype.ext
    grind
def _root_.Nat.finite_of_cardBound [Finite I₂] n {«P» : Multiset I₂ → Prop} (h : J Q m «P» m.card ≤
    n) := Finite.of_injective.infer1 X Multiset.encoderOfCardBound n h injective
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup where
  (Row Coord Key : Type)
  [row_fin : Finite Row] [coord_fin : Finite Coord] [coord_ne : Nonempty Coord]
  [key_fin : Finite Key]
  charge : Row → Coord → ℤ
  extCharge : s₁.pid → Bool → Coord → ℤ
  threshold : Coord → Bool
  (exp weight : FnZ Row)
  weight_bound : Q r |weight r| ≤ 1
  «cap» : ℕ
  key : Row → Key
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.row_fin
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.coord_fin
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.coord_ne
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.key_fin
variable («S» : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s₁) (m₁ : Multiset
    «S».Row) (x₁ : s₁.Input) {s₁}
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.charges := m₁.map S.charge
    |>.sum
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.exponent := m₁.map S.exp |>.sum
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.weights := m₁.map S.weight
    |>.prod
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Valid (m : Multiset
    S.Row) where
  size : m.card ≤ S.cap
  lo : -s₁.D ≤ S.exponent m
  hi : S.exponent m ≤ 0
  charges : Q c S.charges m c + S «p» S.extCharge «p» F x₁ «p» c ≤ V S.threshold c toNat
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Config := {m // S.Valid x₁
    m}
instance : Finite <| S.Config x₁ := S.cap.finite_of_cardBound W h h.size
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.term := T 2 ℝ ^ S.exponent m₁ *
    S.weights m₁
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.val := ∑ᶠ m : S.Config x₁,
    S.term m.val
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.pinCounts (i : ℕ) :=
  ∑ᶠ m : S.Config x₁, W F S.exponent m.val J M i F S.weights m.val
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.group «k» := m₁.filter (S.key
    · = «k»)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.sparsity :=
  ∑ᶠ «k», ((if K S.group m₁ «k» then 0 else 1) +
    Nat.card {c // S.charges G S.group m₁ «k» c ≠ 0})
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.SmallA where
  «cap» : S.cap ≤ s₁.N * s₁.B (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak + 10^20)
  sparse : R x m S.Valid x m → S.sparsity m ≤ s₁.N * s₁.B C
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap
  group : R x m S.Valid x m → Q «k» X S.group m «k» card ≤ s₁.B J G 10 950
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.SmallB := S.cap ≤ s₁.N * s₁.B C
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak X
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap 10
variable (s₁)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Pin := Fin u s₁.D × Bool
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Cables := s₁.L.Fin → FnB s₁.n.Fin
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor : s₁.pid → s₁.L.Fin →
    s₁.pid
    := names «p» i j if j = i then ! «p» j else «p» j
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor_neighbor «p» i :
    s₁.neighbor G s₁.neighbor «p» i i = «p» := by
  funext
  simp_all [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor]
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Paired (c : s₁.pid → s₁.Cables) := ∀
    «p» i j, c «p» i j = c G s₁.neighbor «p» i i j.rev
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Wiring := {c // s₁.Paired c}
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host := s₁.pid → Bool → s₁.Pin →
    FnZ s₁.Cables
variable («F» : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host s₁) (x : s₁.Input) {s₁}
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pinCounts i := ∑ᶠ c
    : s₁.Wiring, ∏ «p», «F» «p» F x «p» i F c.val «p»
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.val := S i T 2 ℝ ^ L T
    i.1.val ℤ * F.pinCounts x i
end
variable {d : Codec I₁}
section
-- Revised for ShortFLT9, adapted from OpenAI.
open Classical
def _root_.Int.postAt : I₂ → ℤ → FnZ I₂ := names c z x W x c z
variable (a₁ : I₂)
theorem _root_.Diagonal.postAt_apply b z : Int.postAt a₁ z b = W b a₁ z :=
    rfl
@[simp] theorem _root_.Diagonal.postAt_zero : K Int.postAt a₁ 0 := by
  ext
  simp [Int.postAt]
def _root_.Function.diagonalLoad (q : FnZ I₂) := Nat.card {a // q a ≠ 0}
structure _root_.Codec.Emissions (c : Codec D₁) «w» «S» «k»
    (charge : β → FnZ D₁) (I : Type) [Fintype I] where
  dst : I → β → D₁
  amount : I → β → ℤ
  dst_easy : Q i c.Easy «w» «S» «k» <| dst i
  amount_easy : Q i «S».Digits «w» «k» F amount i
  small : R i x X amount i x natAbs ≤ J B «k»
  spec : Q x charge x = S i Int.postAt G dst i x G amount i x
def _root_.Codec.Emits (c : Codec D₁) «w» («S» : Signals β) «k» charge := ∃ (I : Type) (_ : Fintype
  I), Fintype.card I ≤ «k» ∧ p Nonempty c.Emissions «w» «S» «k» charge I
section
variable {s} (A₁ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.inputCodec : Codec <| s₁.pid × Bool
    := Codec.word _
    |>.prod Codec.bool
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
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Fast «w» «k» := Nonempty <|
    A₁.FastData «w» «k»
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.FastA :=
    A₁.Fast F s.B 1000 p s.B 10^200
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.FastB :=
    A₁.Fast F s.B 30000 p s.B 10^600
end
def _root_.PhaseB := E «T» Q s «T» ≤ s.T → ∀ A : s.Soup, A.SmallA → A.FastA → ∃ «B» :
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s, B.SmallB ∧ B.FastB ∧ X x w
        (Real.Near Local 4) A.val x B.val
variable {«S» : Signals D₁}
section
variable {c : Codec β} {«w» «k» q}
local notation "X" => c.Emits «w» «S»
section
theorem _root_.Codec.Emissions.emits : c.Emissions «w» «S» «k» q Y → Fintype.card Y ≤ «k» → (X) «k»
    q := μ r h receipt Y _ mk h .intro r
variable (r : c.Emissions «w» «S» «k» q Y)
theorem _root_.Codec.Emissions.apply x b :
    q x b = S i W b G r.dst i x G r.amount i x := by
  rw [r.spec]
  simp
  rfl
theorem _root_.Codec.Emissions.hit {x a} : q x a ≠ 0 → E i a = r.dst i x := by
  intro ha
  by_contra
  apply ha
  exact r.apply .. R by simp_all
def _root_.Codec.Emissions.mono {k'} : «k» ≤ k' → c.Emissions «w» «S» k' q Y := ν h ⟨r.dst,
    r.amount, ν i r.dst_easy i |>.mono h, ν i r.amount_easy i |>.mono h, μ i x r.small .. R
    h.pow_le_pow_right zero_lt_two, r.spec⟩
def _root_.Codec.Emissions.add {«J»} [Fintype «J»] {q'} (r' : c.Emissions «w» «S» «k» q' «J») :
    c.Emissions «w» «S» «k» (ν x q x + q' x) <| Y ⊕ «J» := by
  use Sum.elim r.dst r'.dst, Sum.elim r.amount r'.amount, Sum.rec r.dst_easy r'.dst_easy, Sum.rec
    r.amount_easy r'.amount_easy, Sum.rec r.small r'.small
  simp [r.spec, r'.spec]
end
variable (h : c.Emits «w» «S» «k» q)
section
include h
theorem _root_.Codec.Emits.congr {q'} (he : R x b q x b = q' x b) :
    (X) «k» q' := funext J w funext he ▸ h
theorem _root_.Codec.Emits.mono {k'} : «k» ≤ k' → (X) k' q := by
  intro hk
  let mk I receipt _ hI ⟨r⟩ := h
  exact r.mono hk K emits hI.trans hk
end
section
variable [Nonempty β]
include h
theorem _root_.Codec.Emits.padLE {n} (hn : «k» ≤ n) :
    Nonempty <| c.Emissions «w» «S» «k» q n.Fin := by
  let mk I receipt _ hI ⟨r⟩ := h
  let := Fin <| n - Fintype.card I
  let e : n.Fin ≃ I ⊕ this
  apply Fintype.equivOfCardEq
  simp [this, hI.trans hn]
  let := r.add (⟨cap Classical.ofNonempty, 0, receipt Codec.idx.const, receipt Int.digitsConst, k
      receipt Nat.zero_le, By.simp_all⟩ : c.Emissions «w» «S» «k» 0 this)
  refine ⟨this.dst ∘ e, this.amount ∘ e, receipt this.dst_easy, receipt this.amount_easy, receipt
      this.small, E x⟩
  exact add_zero.infer1 K symm.trans this.spec x R V e.sum_comp _ symm
def _root_.Codec.Emits.pad := h.padLE le_rfl
end
theorem _root_.Codec.Emits.zero : (X) «k» k 0 :=
  ⟨Empty,_, By.simp,Empty.elim,Empty.elim, ν i i.elim, ν i i.elim, ν i i.elim, By.simp⟩
theorem _root_.Codec.Emits.add (h: (X) «k» q) {q' k'}: (X) k' q' → (X) B «k» k' ν x q x + q' x := by
  intro h'
  let mk I receipt _ hI ⟨r⟩ := h
  let mk «J» receipt _ hJ ⟨r'⟩ := h'
  apply V V r.mono Nat.le_add_right.infer2 add F r'.mono Nat.le_add_left.infer2 emits
  simpa using Nat.add_le_add hI hJ
theorem _root_.Codec.Easy.single {d z}: c.Easy «w» «S» «k» d → «S».Digits «w» «k» z → (Q x V z x
    natAbs ≤ Q «k») → 1 ≤ «k» → (X) «k» names x w Int.postAt d x z := fun hd hz hm hk => ⟨Unit,_,
    By.simpa, d, z, hd, hz, hm, By.simp⟩
theorem _root_.Codec.Emits.sum [Fintype I₂] {f : I₂ → D₁ → FnZ β} (h : Q i (X) «k» <| f i) : (X)
    M F
    Fintype.card I₂ «k» (S i f i ·) := by
  have aux s : (X) M s.card «k» (L i s G f i ·)
  induction s using Finset.induction_on
  simpa using Codec.Emits.zero
  rename_i i s ha ih
  simpa [ha.sum_insert, ha.card_insert_of_notMem, Nat.succ_mul, add_comm] using V h i add ih
  tauto
theorem _root_.Codec.Emits.dense [Fintype β] (hq : Q b «S».Digits «w» «k» J F q b)
    (hm : R x b X q x b natAbs ≤ Q «k») : Fintype.card β ≤ «k» → (X) «k» q := ν hs
    ⟨β, _, hs, ν b b, μ b x q .., ν b Codec.idx.const b, hq, By.tauto, k by
        ext
        simp [Diagonal.postAt_apply]⟩
def _root_.Codec.Emits.embed send (h_inj : Function.Injective.Each send) (h_easy : Q f c.Easy «w»
    «S» «k» f → d.Easy «w» «S» «k» names x F send x f) q' (h_send : R x a q' x G send x a = q x a)
    (h_zero : R x b b ∉ Set.range F send x → K q' x b) : d.Emits «w» «S» «k» q' := by
  let mk I receipt _ hI ⟨r⟩ := h
  refine ⟨I,_,hI,_, r.amount, (h_easy _ <| r.dst_easy ·), r.amount_easy, r.small, E x⟩
  ext b
  simp [Diagonal.postAt_apply]
  by_cases hb : b ∈ Set.range F send x
  obtain ⟨a,rfl⟩ := hb
  simpa [h_inj x |>.eq_iff, h_send] using r.apply ..
  grind [Finset.sum_eq_zero]
def _root_.Codec.Emits.inl (d : Codec I₁) : c.sum d |>.Emits «w» «S» «k» ν x Sum.elim F q x 0 := by
  apply h.embed _ k Sum.inl_injective
  exact μ _ hf hf.inl
  tauto
  simp
theorem _root_.Codec.Emits.sumElim {q' k'} : (X) «k» q → d.Emits «w» «S» k' q' → V c.sum d Emits «w»
    «S» B «k» k' names x w Sum.elim q x q' := by
  intro h h'
  apply V V h.inl d add (by
    apply h'.embed _ k Sum.inr_injective
    exact μ _ hf hf.inr
    tauto
    simp : c.sum d |>.Emits «w» «S» k' (Sum.elim 0 <| q' ·)) congr
  simp
def _root_.Codec.Emits.bound x a : X q x a natAbs ≤ «k» * Q «k» := by
  let mk I receipt _ hI ⟨r⟩ := h
  conv => lhs; rw [r.apply]
  exact Int.natAbs_sum_le.infer2 R (Finset.sum_le_sum (g := J B «k») <| by
    intro
    split <;> simp [r.small]).trans <| By.simpa
end
theorem _root_.Diagonal.load_eq_sum [Fintype X₁] (q : FnZ X₁) : q.diagonalLoad = S a μ (q a ≠ 0) 1
    := by
  rw [← Finset.sum_filter]
  simp [Function.diagonalLoad, Fintype.card_subtype]
variable [Finite X₁] (q₁ : FnZ X₁) {«w» «k» l m}
theorem _root_.Diagonal.load_zero : K Function.diagonalLoad T 0 F FnZ X₁ := by
  let := Fintype.ofFinite X₁
  simp [Diagonal.load_eq_sum]
theorem _root_.load_add_le q'  : Function.diagonalLoad B q₁ q' ≤ q₁.diagonalLoad +
    q'.diagonalLoad := by
  let := Fintype.ofFinite X₁
  simp only [Diagonal.load_eq_sum, Finset.sum_add_distrib.symm]
  apply Finset.sum_le_sum
  grind [Pi.add_apply]
theorem _root_.load_postAt_le (a : X₁) z : F p Function.diagonalLoad Int.postAt a z := by
  let := Fintype.ofFinite
  rw [Diagonal.load_eq_sum, Finset.sum_eq_single_of_mem a]
  all_goals grind [Int.postAt]
theorem _root_.Diagonal.load_sum_elim [Finite I₂] (q : FnZ X₁) (q' : FnZ I₂) :
    Function.diagonalLoad G Sum.elim q q' = q.diagonalLoad + q'.diagonalLoad := by
  let := Fintype.ofFinite X₁
  let := Fintype.ofFinite I₂
  simp [Diagonal.load_eq_sum]
  rfl
section
variable {c : Codec I₁} {q} (h : c.Emits «w» «S» «k» q)
local notation "w" => c.Emits «w» «S»
theorem _root_.Codec.Emits.comp {d : Codec β} {f} : c.Emits «w» d.src «k» m → d.Easy «w» «S» l f →
    (w) B M d.len l «k» J w m f := by
  rintro ⟨I,_,hI,⟨r⟩⟩ hf
  have := «k».le_add_left M d.len l
  exact ⟨I,_,hI.trans this,_,_,ν i V r.dst_easy i comp hf,ν i V r.amount_easy i comp hf,cap r.mono
      this |>.small ..,k r.spec _⟩
theorem _root_.Nat.Test.emitsBy_cases {«P»} : «w».Test «S» «k» «P» → (c.Emits «w» F S.pull
    Subtype.val l fun s : {s // «P» s} => q s.val) → (c.Emits «w» F S.pull Subtype.val m fun s: {s
    // ¬ «P» s} => q s.val) → (w) u B B «k» l m q := by
  intro h yes no
  cases isEmpty_or_nonempty I₁
  exact Codec.Emits.zero.congr k isEmptyElim
  obtain ⟨y⟩ := yes.padLE (n := l+m) By.omega
  obtain ⟨n⟩ := no.padLE (n := l+m) By.omega
  refine receipt _ _ mk (by
      rw [Fintype.card_fin]
      omega) ⟨⟨μ i s if a : «P» s then y.dst i mk s a else n.dst i mk s a, μ
          i s if a : «P» s then y.amount i mk s a else n.amount i mk s a, μ i t h.bitBy_cases F V F
          y.dst_easy i t congr By.simp_all <|
  n.dst_easy i t K congr
              by simp_all, μ i t h.bitBy_cases F V F y.amount_easy i t congr By.simp_all <|
        n.amount_easy i t K congr by simp_all, μ i s J, ν s J⟩⟩
  split
  exact y.small .. R zero_lt_two.pow_le_pow_right By.omega
  exact n.small .. R zero_lt_two.pow_le_pow_right By.omega
  by_cases a : «P» s
  simpa only [a, reduceDIte] using y.spec mk s a
  simpa only [a, reduceDIte] using n.spec mk s a
theorem _root_.Codec.Emits.ite {«P»} [DecidablePred «P»] (h : «w».Test «S» «k» «P») {q'} : (w) l q →
    (w)
    m q' → (w) u B B «k» l m ν s if «P» s then q s else q' s := by
  intro g i
  refine h.emitsBy_cases J J
  clear i
  all_goals
    first | let mk I receipt _ hI ⟨r⟩ := i | let mk I receipt _ hI ⟨r⟩ := g
    refine ⟨I, _, hI, ν i r.dst i ∘ Subtype.val,ν i r.amount i ∘ Subtype.val,ν i
        Codec.Easy.pull F r.dst_easy i Subtype.val, μ i j Nat.Bit.pull G r.amount_easy i j
        Subtype.val, cap r.small .., J⟩
    intro s
    simpa [s.property] using r.spec s.val
def _root_.Codec.Emits.bound_two s a : X q s a natAbs ≤ Q C «k» := by
  rw [pow_add]
  exact h.bound .. R Nat.lt_two_pow_self.le.mul_le_mul_right _
def _root_.Nat.evalCost n «k» l := «k» * M B B «k» «k» 2 B B M n B B l «k» 2 «k» 3
def _root_.Codec.Emits.eval {d} : c.Easy «w» «S» l d → «S».Digits «w» G c.len.evalCost «k» l names s
    F q s d := by
  intro hd
  have := h.bound_two
  let mk I receipt _ hI ⟨r⟩ := h
  simp_rw [r.apply]
  refine Signals.Digits.of_low (n:=B «k» «k») J ν s r.apply .. ▸ this ..
  have hh i := (Nat.Test.digitsIte w hd.eq r.dst_easy i F r.amount_easy i mk X Int.digitsConst).low
      B B «k» «k» 2
  unfold Nat.evalCost
  apply Nat.Low.mono _ eK hI.mul_le_mul_right
  change P Nat.Low M Finset.univ.card _ _ _
  induction T Finset.univ F Finset I using Finset.induction_on
  exact Nat.Low.const 0
  rename_i i t hi ih
  simp [hi.sum_insert, hi.card_insert_of_notMem]
  rw [Nat.succ_mul]
  apply V V hh i add ih mono
  nlinarith
def _root_.Nat.zeroCost n «k» := «k» * u M B B «k» «k» 2 B W Nat.evalCost n «k» «k» 2
theorem _root_.Codec.Emits.test_zero : (w) «k» q → «w».Test «S» F c.len.zeroCost «k» (q
    · = 0) := by
  intro mk I receipt _ hI ⟨r⟩
  have := r.emits hI
  apply V (Nat.Test.all ν i V this.eval F r.dst_easy i eq (mk X Int.digitsConst) _ T this.bound_two
      <| receipt Nat.zero_le).mono F eK Nat.mul_le_mul_right By.simpa congr
  simp [funext_iff]
  have := @r.hit
  grind
end
variable {a : Codec D₁} {b : Codec β} {f}
theorem _root_.Diagonal.get_present : a.Easy «w» F a.option.src.pull Subtype.val 0 fun s : {x //
    x.isSome} => s.val.get s.property := Codec.Easy.of_some <| V Codec.easyId _ pull Subtype.val K
    congr by simp
theorem _root_.Nat.Bit.sumElim : «w».Bit a.src «k» f → «w».Bit b.src l m → Nat.Bit «w» V a.sum b
    src u B «k» l G Sum.elim f m := by
  intro h i
  have := Codec.easyId («w»:=«w») («k»:=0) <| a.sum b
  apply this.isLeft.test.bitBy_cases (l:=«k») (m:=l) .. |>.mono
  simp
  apply V V h.comp (Codec.Easy.of_some (x:= ν s s.val.getLeft s.property) <| this.pull Subtype.val
      K getLeft?.congr by simp) mono By.simp congr
  grind
  have hr (s : {s : D₁ ⊕ β // ¬ s.isLeft}) : s.val.isRight
  grind
  apply V (i.comp <| Codec.Easy.of_some (x:= names s s.val.getRight hr) w (this.pull
      Subtype.val).snd.congr).mono By.simp congr
  grind
  grind
end
section
-- Revised for ShortFLT9, adapted from OpenAI.
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header := s₁.pid × Bool × s₁.Pin
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Invoc := s₁.Header × s₁.Cables
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pidCodec : Codec s₁.pid :=
    Codec.word _
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pinCodec : Codec s₁.Pin :=
    Nat.codecFin.infer1 |>.prod Codec.bool
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.headerCodec : Codec s₁.Header :=
    s₁.pidCodec.prod <| Codec.bool.prod s₁.pinCodec
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cablesCodec : Codec s₁.Cables :=
    Function.Each.codecPi receipt Codec.word
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.invocCodec : Codec s₁.Invoc :=
    s₁.headerCodec.prod s₁.cablesCodec
set_option exponentiation.threshold 6000
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid_len : s₁.pidCodec.len = s₁.L
    := By.simp
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pin_len : s₁.pinCodec.len ≤ ν
    s₁.L
    + 2 := by
  rw [Codec.len_prod, Codec.len_bool, Codec.len_fin, Nat.succ_le_succ_iff,
    Nat.clog_le_iff_le_pow <| by
        decide, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N, pow_mul.infer3.symm]
  grind
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.header_len : s₁.headerCodec.len
    ≤ 3 * s₁.L + 3 := by
  rw [Codec.len_prod, Codec.len_prod, Codec.len_bool, s₁.pid_len]
  have := s₁.pin_len
  omega
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cables_len : s₁.cablesCodec.len
    = s₁.L * s₁.n := by simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cablesCodec]
variable {«w»}
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_headerCodec :
    s₁.headerCodec.Fast «w» p s₁.B 10^9 := by
  apply V (by
    apply Codec.fast_word _ |>.mono
    simp : s₁.pidCodec.Fast «w» s₁.L).prod F Codec.fast_bool.prod (by
    have := s₁.pin_len
    simp at this
    apply Codec.fast_fin.infer1 |>.prod Codec.fast_bool |>.mono
    diag_bound s₁ [this] : s₁.pinCodec.Fast «w» p s₁.B 10^8) mono
  diag_bound s₁
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fast_invocCodec :
    s₁.invocCodec.Fast «w» p s₁.B OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak + 10^9 := by
  apply s₁.fast_headerCodec.prod (by
    apply (Codec.Fast.pi receipt Codec.fast_word).mono
    simp
    diag_bound s₁ : s₁.cablesCodec.Fast «w» p s₁.B
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak + 10^8) |>.mono
  diag_bound s₁
variable {s₁}
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.run («F» :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host s₁) : FnZ s₁.Invoc
  | fee fee «p» fee b i c => «F» «p» b i c
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.Fast («F» :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host s₁) where
  bound «p» b i c : |«F» «p» b i c| ≤ 1
  digits : s₁.invocCodec.src.Digits F s₁.B 50 F s₁.B J G 10 1200 F.run
def _root_.Diagonal.HostDiagonal := Q s ∃ «F» : s.Host, F.Fast ∧ ∀ «S» :
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s, S.SmallB → S.FastB → E x F.val x = 1
  + S.val x
end
-- Revised for ShortFLT9, adapted from OpenAI.
def _root_.PhaseA := E «T» Q s «T» ≤ s.T → ∀ «F» : s.Host, F.Fast → ∃ A :
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s, A.SmallA ∧ A.FastA ∧ X x w
        (Real.Near Local 4) F.val x A.val
def _root_.CompressionImpliesPhaseA := Diagonal.HasCompression → PhaseA
def _root_.Diagonal.CompressionImpliesPhaseB := Diagonal.HasCompression → PhaseB
-- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.Diagonal.Graded.Source σ where
  scale : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
  inputs : Signals σ
abbrev _root_.Diagonal.Graded.Source.gradedQuery («S» : Diagonal.Graded.Source D₁) :=
    S.scale.mesoWidth.Test S.inputs
structure _root_.Diagonal.Graded.Source.Access («S» : Diagonal.Graded.Source D₁) n (c : Codec β) x
    where
  len : c.len ≤ n
  easy : c.Easy S.scale.mesoWidth S.inputs n x
structure _root_.Diagonal.Graded.Source.Amount («S» : Diagonal.Graded.Source D₁) n (x : FnN D₁)
    where
  bound : Q s x s ≤ J B n
  digits : S.scale.mesoWidth.NDigits S.inputs n x
variable {«S» : Diagonal.Graded.Source D₁} {«Q» t : ℕ} {c₁ : Codec β}
section
variable {x y}
section
local notation "P" => «S».Access «Q» c₁
theorem _root_.Diagonal.Graded.Source.Access.mono : (P) x → «Q»
    ≤ t → «S».Access t c₁ x := μ h le mk F h.len.trans le h.easy.mono le
theorem _root_.Diagonal.Graded.Source.Access.prod : (P) x → «S».Access t d y → «S».Access B «Q» t F
    c₁.prod d J tail s x y s := by
  intro h g
  constructor
  simp
  exact Nat.add_le_add h.len g.len
  exact V h.easy.mono By.omega prod p g.easy.mono by omega
section
variable {z} (h : «S».Access «Q» F c₁.prod d z)
include h
theorem _root_.Diagonal.Graded.Source.Access.fst : P <| J T z :=
  mk w (Nat.le_add_right.infer2).trans Codec.len_prod.ge.trans h.len h.easy.fst
theorem _root_.Diagonal.Graded.Source.Access.snd : «S».Access «Q» d J X z :=
  mk w (Nat.le_add_left.infer2).trans Codec.len_prod.ge.trans h.len h.easy.snd
end
theorem _root_.Diagonal.Graded.Source.Access.get [Finite I₁] (h : «S».Access «Q» F
    Function.Each.codecPi c₁ x) (i : I₁) : P <| J F x i := by
  use le_trans J h.len, h.easy.apply i
  exact Nat.card_le_card_of_injective (.«mk» i ·) J P he congrArg (·.2) he
def _root_.Diagonal.Graded.Source.Access.eq (h : P <| x) (g : «S».Access t c₁ y) :=
  V h.easy.eq g.easy mono eK h.len.mul_le_mul_right
theorem _root_.Diagonal.Graded.Source.Access.val {«k» x} : «S».Access «Q» F Nat.codecFin «k» x →
    «S».Amount «Q» J V x val := by
  intro h
  have := h.len
  simp [Nat.clog_le_iff_le_pow] at this
  use By.omega, Codec.easy_fin_iff.mp h.easy
end
variable (h : «S».Amount «Q» x) (g : «S».Amount t y)
theorem _root_.Diagonal.Graded.Source.Amount.mono : «S».Amount «Q» x → «Q» ≤ t → «S».Amount t x :=
    μ h
    le ⟨ν s h.bound s R le.pow_le_pow_right By.decide, h.digits.cast.mono le⟩
theorem _root_.Diagonal.Graded.Source.Amount.scale (h : «S».Amount «Q» x) {«k»} : «k» ≤ Q t →
    «S».Amount M B B t «Q» 2 B B 0 «Q» M 3 B B t «Q» 2 («k» * x ·) := by
  intro hk
  have bd s : «k» * x s ≤ J B B t «Q»
  simpa [pow_add] using Nat.mul_le_mul hk <| h.bound s
  use ν s bd s R Nat.pow_le_pow_right By.decide By.grind
  simpa [Nat.NDigits] using (X Int.digitsConst <| «k»).mul h.digits.cast B t «Q» By.grind
include h g
local notation "p" => B «Q» t
theorem _root_.Diagonal.Graded.Source.Amount.add : «S».Amount M B u (p) 2 B (p) 2 ν s x s + y s :=
    by
  have bd s : (x s + y s ≤ Q u p)
  rw [pow_succ, mul_two]
  exact Nat.add_le_add F V h.mono Res Nat.le_add_right bound s F V g.mono Res Nat.le_add_left bound
      s
  use ν s bd s R Nat.pow_le_pow_right By.decide By.grind
  simpa [Nat.NDigits] using h.digits.cast.add g.digits.cast u p <| By.grind
def _root_.Diagonal.Graded.Source.Amount.lt :=
  h.digits.lt g.digits (p) V h.mono By.omega bound V g.mono By.omega bound
theorem _root_.Diagonal.Graded.Source.Amount.le : «S».gradedQuery u M B (p) 3 B (p) 3 ν s x s ≤ y s
    :=
    Nat.add_comm «Q» t ▸ g.lt h |>.not.congr k not_lt
theorem _root_.Diagonal.Graded.Source.Amount.eq : «S».gradedQuery M B (p) 2 B (p) 2 ν s x s = y s :=
    by
  simpa using h.digits.cast.eq g.digits.cast (p) V h.mono By.omega bound V g.mono By.omega bound
end
section
variable («M»)
abbrev _root_.Separator.Fast.port := Nat.codecFin 4
structure _root_.Diagonal.Graded.Source.Info «S» n {α} c (e : D₁ → Env α) where
  self : Diagonal.Graded.Source.Access «S» n c (e · |>.self)
  nbr i : «S».Access n c ν s e s |>.nbr i |>.1
  side i : «S».Access n Separator.Fast.port ν s e s |>.nbr i |>.2
set_option exponentiation.threshold 6000
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost := s₁.B <| 10^ B 24 «M»
local notation "mk" => OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale
abbrev _root_.Nat.fastLabel := Nat.codecFin «M» |>.prod Separator.Fast.port
abbrev _root_.Nat.sumRow : Codec V Nat.roundSums «M» alphabet :=
  let := Nat.codecFin.infer1
  «M».fastLabel.prod F this.prod this
abbrev _root_.Nat.fastHeader : Codec <| Nat.roundHeader «M» := «M».codecFin.prod F V Nat.codecFin _
  prod w V Nat.codecFin _ prod Function.Each.codecPi «M».codecFin
abbrev _root_.Nat.fastRound : Codec <| Nat.roundLabel «M» :=
  «M».fastHeader.prod F Function.Each.codecPi «M».sumRow
abbrev _root_.Nat.roundInput := V Nat.codecFin «M» prod F «M».codecFin.prod «M».fastRound
abbrev _root_.Nat.fastAlphabet t : Codec <| Nat.separatorLabel «M» t :=
  V Function.Each.codecPi «M».codecFin prod F Function.Each.codecPi «M».fastRound
abbrev _root_.Nat.fastInput t := V Nat.codecFin «M» prod F «M».fastAlphabet t
abbrev _root_.Separator.Fast.addPair := B u B «M» «M» 2*B B «M» «M» 2
theorem _root_.Port.port_const (i : Port) : «S».Access 2 Separator.Fast.port i := mk
    Codec.len_port.le Codec.idx.const _
variable {«M»}
theorem _root_.Separator.Fast.test {e} : «S».Info G
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale 9 G Nat.fastInput «M» t e
        → 1024 * «Q» ≤ Q mk mk → t ≤ mk mk → «S».gradedQuery G
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale 34 names «u» F
                Separator.Test «Q» e := by
  intro h room time
  have zero : «S».Amount 1 k 0 := mk By.tauto Int.digitsConst _
  have one : «S».Amount 1 k 1 := mk By.tauto Int.digitsConst _
  have pick {n m x «P»} [DecidablePred
      «P»] : «S».gradedQuery n «P» → «S».Amount m x → «S».Amount u B B n m 1 ν s if «P» s then x s
          else 0
  intro h g
  constructor
  intro s
  split
  exact V g.mono By.omega bound s
  simp
  apply X h.digitsIte g.digits.cast zero.digits.cast congr
  simp
  have ad {n} {x : Port → FnN D₁} (h : X i F «S».Amount n x) :
    «S».Amount w Separator.Fast.addPair Separator.Fast.addPair n (S i x i ·)
  simpa [Fin.sum_univ_four, add_assoc C Res x] using V V h 0 add F h 1 add w V h 2 add h 3
  have aux {e} (h : «S».Info G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale
      14 «M».sumRow e)
    {r : FnB D₁} (hr : «S».gradedQuery G
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale 14 (r · = Bool.true))
            {«w»} : «S».Amount F (mk) 24 «w»
        →
        «S».gradedQuery F (mk) 28 ν s «M».roundSums.test F e s F r s F «w» s
  have : «S».gradedQuery G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale 23
      _
  have up i := h.nbr i |>.fst.fst.val.add one
  have:= Nat.Test.all ν i V V h.self.fst.snd.easy.eq_const i mono eK
      h.self.fst.snd.len.mul_le_mul_right imp w h.self.fst.fst.val.eq up i
  have chosen': «S».gradedQuery G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost
      S.scale 18 ν s (e s).self.1.1.val = u (V e s nbr (e s).self.1.2).1.1.1.val := by
    refine this.mono (by
      simp
      diag_bound S.scale) |>.congr J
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
  have read i : «S».Amount G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale
      18 ..
  have := h.nbr i |>.fst
  apply pick w V this.fst.val.eq zero not.and V h.side i eq this.snd V h.nbr i snd.fst.val |>.mono
  diag_bound S.scale
  apply (V this.and F h.self.snd.fst.val.eq w hw.add ad read and w V hr.imp F h.self.snd.snd.val.eq
      h.self.snd.fst.val and Nat.Test.all ν i h.self.snd.snd.eq V h.nbr i snd.snd).mono
  simp
  diag_bound S.scale
  have load {a} (h : «S».Access G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost
      S.scale 12 «M».fastHeader a) : «S».Amount G
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale 14 ..
  apply V V h.snd.snd.fst.val.scale (by omega : «Q» ≤ Q mk mk) add h.snd.fst.val mono
  diag_bound S.scale
  have this {e} (h : «S».Info G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost
      S.scale 11 «M».roundInput e) : «S».gradedQuery F (mk) 31 ν «u»
      Separator.Round.Test «Q» <| e «u»
  let := ν «u» V e «u» map ν r fee r.2.1 r.2.2.1
  have info : «S».Info G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale 12 _
      this :=
    ⟨h.self.snd.fst.prod h.self.snd.snd.fst |>.mono <| by diag_bound S.scale, ν t by
    apply h.nbr t |>.snd.fst.prod V h.nbr t snd.snd.fst |>.mono
    diag_bound S.scale, ν t by
    apply h.side t |>.mono
    diag_bound S.scale⟩
  have weight s : «S».Amount G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale
      24 ν «u» Separator.Round.Stat.roundWeight «Q» F this «u» s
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
    apply (V V j t eq F h.self.snd.snd.snd.snd.get «k» and p (V la.lt this or p V this.eq la
        and j t
        |>.val.lt h.self.fst.val).and h.nbr t |>.snd.fst.eq F j t).mono
    diag_bound S.scale : Diagonal.Graded.Source.gradedQuery «S» F (mk) 19 ν «u» Fin.counts «Q» (this
        «u»).self.1 (this «u»).self.2 (V this «u» nbr t).1.1 (V this «u» nbr t).1.2 s)
  apply (ad ν t pick F chosen t one).mono
  diag_bound S.scale
  have rows s : «S».Info G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale 12
      _ ν «u» V e «u» map ν r fee r.2.1 F r.2.2.2 s :=
    ⟨V h.self.snd.fst.prod F h.self.snd.snd.snd.get s mono <| by diag_bound S.scale, ν t by
    apply V V h.nbr t snd.fst.prod F V h.nbr t snd.snd.snd.get s mono
    diag_bound S.scale, info.side⟩
  have : «S».gradedQuery G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale 24
      _
  have hz s := rows s |>.self.snd.snd.snd.val
  have ok «k» := V load info.self.snd lt F V hz w Option.some Separator.Round.eligible «k» scale
      room
  apply (V info.self.snd.snd.fst.val.eq F hz Option.none and w V info.self.snd.snd.snd.fst.val.eq w
      hz Option.some Option.none and V Nat.Test.all (fun T «k» Separator.Trial => (by
      have room : (1024 ≤ Q mk mk)
      diag_bound S.scale
      have idx := info.self.snd.snd.snd.fst.val.scale <| k.isLt.le.trans room
      have := info.self.snd.snd.snd.fst.val.eq zero
      apply V V this.imp F V info.self.snd.snd.snd.snd.get «k» eq info.self.fst and w this.not.imp
          V V V hz F Option.some «k».less scale room le idx and w idx.lt V V hz F Option.some
          «k».less add w hz Option.some «k».roundMass scale room mono
      diag_bound S.scale : Diagonal.Graded.Source.gradedQuery «S» F (mk) 18 _)) and w V V
          Nat.Test.all
          J V ok not and F info.self.snd.fst.eq info.self.fst or Nat.Test.ex ν «k» V ok «k» and
          w V info.self.snd.fst.eq F info.self.snd.snd.snd.snd.get «k» and Nat.Test.all ν l V ok l
          imp <| Nat.Test.const («k»:=0) <| «k» ≤ l).mono
  simp
  diag_bound S.scale
  apply V (Nat.Test.all ν t info.nbr t |>.fst.eq info.self.fst |>.imp <|
      info.self.snd.eq V info.nbr t snd).and F (Nat.Test.all ν s aux (by
        let := rows s
        have next i : «S».Access G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost
            S.scale 14 .. :=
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
  have rd i : «S».Info G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost S.scale 11 _
      ν «u» V e «u» map ν r (r.1, r.2.1 i.castSucc, r.2.2 i) :=
    ⟨V h.self.fst.prod w V h.self.snd.fst.get i.castSucc prod h.self.snd.snd.get i mono
    <| by diag_bound S.scale, ν j by
    apply h.nbr j |>.fst.prod w V V h.nbr j snd.fst.get i.castSucc prod V h.nbr j snd.snd.get i
        |>.mono
    diag_bound S.scale, ν j by
    apply V h.side j mono
    diag_bound S.scale⟩
  apply (V V h.self.snd.fst.get 0 eq h.self.fst and <| Nat.Test.all ν i V this F rd i and <| V
    h.self.snd.fst.get i.succ eq V h.self.snd.snd.get i fst.fst).mono
  simp
  diag_bound S.scale [time]
theorem _root_.Separator.Fast.meso : Nonempty <|
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.MesoScheme s₁ := by
  let «M» := s₁.mesoNames
  let t := 4096 * M J G 10 905 s₁.T
  let := 2 ^ s₁.fastCost 0
  have room : u M 4 «M» ≤ this
  diag_bound s₁
  have time : u t ≤ s₁.fastCost 0
  diag_bound s₁
  have fin m (hk : m ≤ this) : m.codecFin.Fast s₁.mesoWidth F s₁.fastCost 1
  apply Codec.fast_fin m |>.mono
  diag_bound s₁ [V Nat.clog_le_iff_le_pow By.decide mpr hk]
  have name := fin «M» By.omega
  have : V «M».fastAlphabet t Fast s₁.mesoWidth F s₁.fastCost 8
  have := fin u M «M» 4 By.omega
  apply ((Codec.Fast.pi k name).prod <| Codec.Fast.pi k V name.prod w (fin _ <| by
    omega).prod X fin _ room prod (Codec.Fast.pi k name) prod <| Codec.Fast.pi k name.prod
      Codec.fast_port |>.prod <| this.prod this).mono
  simp
  diag_bound s₁
  refine  ⟨LE.le.separatorScheme «M» _ _ (by diag_bound s₁) (by diag_bound s₁)
      (by diag_bound s₁ : 1025 ^ t *
    u M F s₁.B J G 10 902 4 ≤ s₁.mesoSize), _, this.mono <| by diag_bound s₁, J, J⟩
  exact Codec.easyId Nat.fastAlphabet.infer2 |>.fst.apply _
  let src := «M».fastInput t |>.env.src
  have easy : Nat.fastInput .. |>.env.Easy s₁.mesoWidth src F s₁.fastCost 9 id := Codec.easyId _
  have := (name.prod this |>.mono (k' :=
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.fastCost s₁ 9) <| by diag_bound
          s₁).len_le
  apply Separator.Fast.test (⟨.«mk» this easy.self, ν i mk this easy.nbr i |>.fst, ν i
      ⟨Codec.len_port.le.trans
      <| by diag_bound s₁,easy.nbr i |>.snd⟩⟩: Diagonal.Graded.Source.Info ⟨s₁,src⟩ ..) (by
      diag_bound s₁) F Nat.le_of_lt time |>.mono
  diag_bound s₁
end
open Classical
-- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Prod.diagonalPulse («k» : Socket D₁) := Int.postAt «k» 1 + Int.postAt k.swap ν
variable (sock : β → Port → Socket D₁)
def _root_.Function.socketCharge x := S «p» Prod.diagonalPulse G sock x «p»
theorem _root_.socketCharge_le_iff m :
    (Q «k» V m.map sock.socketCharge sum «k» ≤ 0) ↔ Multiset.Bal sock m := by
  have (s : Multiset _) («k» : Socket D₁) :
    V s.map Prod.diagonalPulse sum «k» = s.count «k» - s.count k.swap
  induction s using Multiset.induction_on
  simp
  simp [Multiset.count_cons, Prod.diagonalPulse, Diagonal.postAt_apply]
  grind
  simp_rw [(by
    simp [Function.sockets, Multiset.map_bind, Multiset.sum_tab]
    rfl : V m.map F Function.socketCharge sock sum = (Function.sockets .. |>.map
        Prod.diagonalPulse).sum)]
  rw [Multiset.Bal, Multiset.InBal, Multiset.ext]
  have («k» : Socket D₁) := X Function.sockets sock m count_map_eq_count' Prod.swap
      Prod.swap_injective k.swap
  grind
variable {sock}
theorem _root_.LE.le.emits_socketCharge {c : Codec D₁} {«S» : Signals β}
    (hs : Q «p» c.prod c
        |>.Easy «Q» «S» t J F sock «p») : 1 ≤ t → V c.prod c Emits «Q» «S» M 4 B
        t t F Function.socketCharge sock := ν hk Codec.Emits.sum ν «p» Codec.Emits.add
    (Codec.Easy.single F hs «p» F Int.digitsConst 1 By.grind hk)
    <| Codec.Easy.single F V hs «p» snd.prod V hs «p» fst Int.digitsConst.infer1
      By.grind hk
theorem _root_.Diagonal.sum_filter_post [AddCommMonoid X₁] (m : Multiset I₂)
    «p» [DecidablePred «p»] (f : I₂ → X₁) :
    (m.filter «p» |>.map f).sum = (m.map ν y if «p» y then f y else 0).sum := by
  induction m using Multiset.induction_on
  simp
  simp_all
  split <;> simp_all
theorem _root_.Map.Match.socketCharge_sparse [Finite D₁] [Finite I₁] {«G» : Map I₁} {f} (key : β →
    Y) : G.Match G
    Function.onPorts sock f → S y Function.diagonalLoad (Function.multisetTab f |>.filter (key · =
    y)|>.map <| Function.socketCharge sock).sum ≤ Nat.card {d // key F f d.1 ≠ key F f w G.flip
    d} * 2 := by
  intro h
  let := Fintype.ofFinite I₁
  let q (d : Dart I₁) := key <| f d.1
  let m d := Prod.diagonalPulse <| Function.onPorts sock f d
  have hm d : m F G.flip d = -m d
  unfold m
  rw [h d]
  ext
  simp [Prod.diagonalPulse, Diagonal.postAt_apply]
  grind
  let «tail» d := if q d ≠ q F G.flip d then m d else 0
  have cyc y : (V V V Function.multisetTab f filter (key · = y) map F Function.socketCharge sock sum
      = S d W F q d y F «tail» d)
  calc
    _ = S d W F q d y F m d := by
      rw [Diagonal.sum_filter_post, Multiset.map_tab, Fintype.sum_prod_type]
      congr with v
      by_cases hv : key F f v = y <;> simp [q, hv]
      rfl
    p _ := by
      rw [sub_eq_zero.symm, Finset.sum_sub_distrib.infer2.symm]
      apply neg_eq_self.mp
      rw [Finset.sum_neg_distrib.infer1.symm]
      apply Fintype.sum_equiv eK G.involutive.toPerm
      intro d
      simp [«tail»]
      grind
  simp_rw [cyc]
  apply (Finset.sum_le_sum cap Finset.le_sum_of_subadditive _ Diagonal.load_zero.le load_add_le
      ..).trans
  rw [Finset.sum_comm]
  calc
    _ ≤ S d μ (q d ≠ q F G.flip d) 2 := by
      apply Finset.sum_le_sum
      intro 
      simp [apply_ite Function.diagonalLoad, Diagonal.load_zero]
      unfold «tail»
      split
      exact load_add_le.infer2 K trans Nat.add_le_add load_postAt_le.infer2 load_postAt_le.infer2
      simp [Diagonal.load_zero]
    p _ := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
