module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Duality

import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-!
# TensorPrice: amortized splicing and transactions

This file proves the general purchase rule `splice`,
and develops properties of transactions preparing for separation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {A B C : Alpha K S} {r : ℝ} {m : ℕ} {x : Obj K S}

def Rate (A : Alpha K S) (m : ℕ) (x : Obj K S) (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ᶠ n in atTop,
        DualBound (Words D (m*n)) (c * (m*n : ℕ)) ((r+ε) * (m*n : ℕ)) (x^n)

/-- Replace all words in B: charge r per copy, plus slack, with
precision budget permitted to increase on short words. -/
def Elastic (A B : Alpha K S) (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, ∀ x ∈ Words B n,
        DualBound (Words D n) (c*N) (r*n + ε*N) x

/-- Unpack a finite subalphabet together with its estimate. -/
private lemma use_alphabet {P : Alpha K S → Prop} {Q : Prop}
    (h : ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧ P D)
    (k : ∀ D : Alpha K S, D.Finite → D ⊆ A → P D → Q) : Q :=
  h.elim fun D d => k D d.1 d.2.1 d.2.2

lemma Elastic.empty (A : Alpha K S) (r : ℝ) : Elastic A ∅ r := by
  intro c _ ε he
  refine ⟨∅,Set.finite_empty,Set.empty_subset _,Eventually.of_forall (fun N n _ x h => ?_)⟩
  have eq : n = 0 ∧ x = 1 := by
    change (Multiplicative.ofAdd n,x) ∈ Submonoid.closure _ at h
    simpa [Alpha.generators] using h
  rw [eq.1,eq.2,Nat.cast_zero,mul_zero,zero_add]
  exact (DualBound.refl word_one _).mono Set.Subset.rfl le_rfl (by positivity)

lemma Elastic.union (h : Elastic A B r) (g : Elastic A C r) (hf : C.Finite) :
    Elastic A (B ∪ C) r := by
  obtain ⟨a,ha,light⟩ := words_light hf
  intro c hc ε he
  refine use_alphabet (h (c+a) (by positivity) (ε/2) (half_pos he)) ?_
  intro D fd sd t
  obtain ⟨b,hb,l⟩ := words_light fd
  refine use_alphabet (g (c+b) (by positivity) (ε/2) (half_pos he)) ?_
  intro E fe se u
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [t,u] with N t u
  intro n hn x hx
  obtain ⟨i,j,rfl,y,hy,z,hz,rfl⟩ := word_union hx
  have hi := (Nat.le_add_right i j).trans hn
  have hj := (Nat.le_add_left j i).trans hn
  specialize t i hi y hy
  specialize u j hj z hz
  rw [add_mul] at t u
  refine (t.mul u ((light _ _ hz).mono (by gcongr))
    (fun _ h => (l _ _ h).mono (by gcongr))).mono ?_ le_rfl ?_
  · rintro _ ⟨_,p,_,q,rfl⟩
    exact word_mul (words_mono Set.subset_union_left p) (words_mono Set.subset_union_right q)
  · rw [add_add_add_comm, ← add_mul, add_halves, Nat.cast_add, mul_add]

lemma Rate.elastic (h : Rate A m x r) (hc : Complete A)
    (hm : 0 < m) (hr : 0 ≤ r) : Elastic A {(m,x)} r := by
  intro c hpos ε he
  obtain ⟨p,hp,u⟩ := hc m hm x
  refine use_alphabet u.powers ?_
  intro E fe se e
  obtain ⟨M,hM⟩ := exists_nat_gt (p/ε)
  rw [div_lt_iff₀ he, mul_comm _ ε] at hM
  have hMp : 0 < M := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [Nat.cast_zero, mul_zero] at hM
    exact hp.not_gt hM)
  refine use_alphabet (h (c*M) (by positivity) ε he) ?_
  intro D fd sd d
  obtain ⟨N₀,d'⟩ := eventually_atTop.1 d
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (M*N₀)] with N hN
  intro n hn y hy
  obtain ⟨k,hk,rfl,rfl⟩ := word_singleton hy
  -- For a short word, the complete alphabet fits in the slack ε·N.
  -- For longer words k is big enough to apply the asymptotic estimate.
  rcases le_total (M*k) N with z|z
  · refine (e k _).mono (words_mono Set.subset_union_right) le_rfl ?_
    calc
      _ ≤ ε * M * k := by gcongr
      _ = ε * (M*k : ℕ) := by rw [Nat.cast_mul, mul_assoc]
      _ ≤ ε * N := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have big := Nat.le_of_mul_le_mul_left (hN.trans z) hMp
    refine (d' k big).mono (words_mono Set.subset_union_left) ?_ ?_
    · rw [mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (z.trans (Nat.mul_le_mul_left _ hk))) hpos.le
    · rw [add_mul]
      gcongr

lemma elastic_of (hc : Complete A) (hr : 0 ≤ r)
    (hf : B.Finite) (h : ∀ m x, (m,x) ∈ B → 0 < m → Rate A m x r) : Elastic A B r := by
  induction B,hf using Set.Finite.induction_on with
  | empty => exact Elastic.empty A r
  | @insert p B _ hf ih =>
    obtain ⟨m,x⟩ := p
    specialize ih (fun m y hy => h m y (Set.mem_insert_of_mem _ hy))
    rcases Nat.eq_zero_or_pos m with z|hm
    · subst m
      simpa only [Elastic, Words, Alpha.generators, Set.insert_inter_of_notMem
        (show (0,x) ∉ {p : ℕ × Obj K S | 0 < p.1} by simp)] using ih
    · exact ((h _ _ (Set.mem_insert _ _) hm).elastic hc hm hr).union ih hf

lemma rate_multiples (hc : Complete A) (hm : 0 < m) (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
        ∀ᶠ n in atTop,
          DualBound (Words D (m*(J*n))) (c * (m*(J*n) : ℕ)) (ε * (m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  obtain ⟨p,hp,u⟩ := hc m hm x
  refine use_alphabet u.powers ?_
  intro E fe se v
  obtain ⟨a,ha,la⟩ := x.exists_light
  intro c hc ε he
  obtain ⟨J,hJ,estimate⟩ := h (2*c+a) (by positivity) (ε/2) (half_pos he)
  refine use_alphabet estimate ?_
  intro D fd sd t
  obtain ⟨b,_,lb⟩ := words_light fd
  obtain ⟨n₀,t'⟩ := eventually_atTop.1 t
  have budget := (tendsto_natCast_atTop_atTop.const_mul_atTop
    (show 0 < ε/2 by positivity)).eventually_ge_atTop (p*J)
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (n₀*J),eventually_ge_atTop J,budget] with N hn hn' hM
  obtain ⟨n,i,hni,hi,hmin,hpos⟩ : ∃ n i, N = J*n + i ∧ i < J ∧ n₀ ≤ n ∧ 0 < n :=
    ⟨N/J,N%J,(Nat.div_add_mod _ _).symm,Nat.mod_lt _ hJ,
      (Nat.le_div_iff_mul_le hJ).mpr hn, Nat.div_pos hn' hJ⟩
  subst N
  let L := m * (J*n+i)
  have bound : i ≤ J*n := le_trans hi.le (Nat.le_mul_of_pos_right _ hpos)
  rw [pow_add,zero_add]
  have prec : c * L + a * i ≤ (2*c+a) * (m * (J*n) : ℕ) := by
    have hl : L ≤ 2 * (m * (J*n)) := by
      rw [two_mul, ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left bound _)
    have hi' := bound.trans (Nat.le_mul_of_pos_left _ hm)
    rw [add_mul, mul_comm 2 c, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hc.le)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi') ha)
  refine (((t' n hmin).mono Set.Subset.rfl prec le_rfl).mul (v i _)
    (la.pow i) (lb _)).mono ?_ le_rfl ?_
  · rw [Nat.mul_add]
    rintro _ ⟨_,g,_,k,rfl⟩
    exact word_mul (words_mono Set.subset_union_left g) (words_mono Set.subset_union_right k)
  · have h₁ := Nat.mul_le_mul_left m (Nat.le_add_right (J*n) i)
    have h₂ := Nat.le_mul_of_pos_left (J*n+i) hm
    have hb : p*i ≤ ε/2*L :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.le) hp).trans
        (hM.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂) (by positivity)))
    have cost : ε/2 * (m * (J*n) : ℕ) ≤ ε/2 * L := by gcongr
    exact (add_le_add cost hb).trans_eq (by rw [← add_mul, add_halves])

lemma rate_splice (hc : Complete A) (hm : 0 < m) (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ B : Alpha K S, B.Finite ∧
        (∀ n y, (n,y) ∈ B → 0 < n → Rate A n y ε) ∧
        ∀ᶠ n in atTop,
          DualBound (Words B (m*(J*n))) (c * (m*(J*n) : ℕ)) (ε * (m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  refine rate_multiples hc hm fun c hpos ε he => ?_
  -- Split ε into the block charge, replacement rate, and replacement slack.
  have quarter := half_pos (half_pos he)
  obtain ⟨J,hJ,B,fb,g,t⟩ := h c hpos _ quarter
  refine use_alphabet (elastic_of hc quarter.le fb g c hpos _ (half_pos he)) ?_
  intro D fd sd u
  have big : Tendsto (fun n => m*(J*n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_left n hJ).trans
      (Nat.le_mul_of_pos_left _ hm)) tendsto_id
  refine ⟨J,hJ,D,fd,sd,?_⟩
  filter_upwards [t,big.eventually u] with n tn un
  refine (tn.trans (un _ le_rfl)).mono Set.Subset.rfl le_rfl ?_
  rw [← add_assoc, ← add_mul, add_halves, ← add_mul, add_halves]

lemma Rate.mono {s : ℝ} (h : Rate A m x r) (f : A ⊆ B) (g : r ≤ s) : Rate B m x s := by
  intro c hc ε he
  refine use_alphabet (h c hc ε he) ?_
  intro D fd sd t
  exact ⟨D,fd,sd.trans f,t.mono fun _ tn => tn.mono Set.Subset.rfl le_rfl (by gcongr)⟩

lemma Single.rate (h : Single A m x (r*m)) : Rate A m x r := by
  intro c _ ε he
  refine use_alphabet h.powers ?_
  intro D fd sd t
  refine ⟨D,fd,sd,Eventually.of_forall fun n =>
    (t _ _).mono Set.Subset.rfl le_rfl ?_⟩
  rw [mul_assoc,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) (by positivity)

lemma rate_zero (A : Alpha K S) (m : ℕ) : Rate A m 0 0 := (Single.zero _ _ _).rate

lemma rate_of_exact (hc : Complete A) (hm : 0 < m) (h : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 0 < J ∧
      Single A (m*J) (x^J) (ε * (m*J : ℕ))) :
    Rate A m x 0 := by
  refine rate_multiples hc hm fun c _ ε he => ?_
  obtain ⟨J,hJ,g⟩ := h ε he
  refine use_alphabet g.powers ?_
  intro D fd sd t
  refine ⟨J,hJ,D,fd,sd,Eventually.of_forall fun n => ?_⟩
  rw [← Nat.mul_assoc, pow_mul]
  exact (t _ _).mono Set.Subset.rfl le_rfl (by rw [mul_assoc, ← Nat.cast_mul])

lemma Rate.substitute (h : Rate B m x 0) (hc : Complete A) (hm : 0 < m)
    (g : ∀ n y, (n,y) ∈ B → 0 < n → Rate A n y 0) : Rate A m x 0 := by
  refine rate_splice hc hm fun c hc ε he => ?_
  refine use_alphabet (h c hc ε he) ?_
  intro D fd sd t
  exact ⟨1,one_pos,D,fd,
    fun n y hy hn => (g n y (sd hy) hn).mono Set.Subset.rfl he.le,
    by simpa only [one_mul,zero_add] using t⟩

variable {U V W : Set (Obj K S)}

lemma buy_iff : AsymptoticSpan x V ↔ Rate (Packets V) 1 x 0 := by
  constructor
  · intro h c _ ε he
    simpa only [one_mul,zero_add] using h c ε he
  · intro h c ε he
    refine use_alphabet (h (max 1 c) (lt_of_lt_of_le one_pos (le_max_left ..)) ε he) ?_
    intro D fd sd t
    simp only [one_mul,zero_add] at t
    refine ⟨D,fd,sd,t.mono fun _ tn => tn.mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) le_rfl⟩

lemma AsymptoticSpan.zero (V : Set (Obj K S)) : AsymptoticSpan 0 V := buy_iff.mpr (rate_zero _ _)

lemma AsymptoticSpan.mono (h : AsymptoticSpan x U) (g : U ⊆ V) : AsymptoticSpan x V :=
  buy_iff.mpr ((buy_iff.mp h).mono (Packets.mono g) le_rfl)

lemma AsymptoticSpan.res (h : ∃ y ∈ V, y.Res x) : AsymptoticSpan x V := by
  rw [buy_iff]
  apply Single.rate
  rw [zero_mul]
  apply Single.atom _ one_pos
  exact show ∃ y ∈ V ^ 1, y.Res x by simpa

/-- Scale lengths in an alphabet. -/
def pad (k : ℕ) (A : Alpha K S) : Alpha K S := (fun p => (k*p.1,p.2)) '' A

lemma words_pad {k : ℕ} (hk : 0 < k) : Words A m ⊆ Words (pad k A) (k*m) := by
  intro x hx
  refine word_induction hx (by rw [mul_zero]; exact word_one) ?_ ?_
  · exact fun m y hm hy => word_single ⟨_,hy,rfl⟩ (Nat.mul_pos hk hm)
  · intro m x n y hx hy
    simpa only [mul_add] using word_mul hx hy

lemma AsymptoticSpan.padded (h : AsymptoticSpan x (V ^ m)) (hm : 0 < m) :
    Rate (Packets V) m x 0 := by
  intro c _ ε he
  refine use_alphabet (h (c*m) (ε*m) (by positivity)) ?_
  intro D f g t
  refine ⟨pad m D, f.image _, ?_, t.mono fun _ tn =>
    tn.mono (words_pad hm) ?_ ?_⟩
  · rintro _ ⟨⟨n,y⟩,hy,rfl⟩
    obtain ⟨z,hz,r⟩ := g hy
    exact show ∃ w ∈ V ^ (m*n), w.Res y from ⟨z,by rw [pow_mul]; exact hz,r⟩
  · rw [Nat.cast_mul,mul_assoc]
  · rw [zero_add,mul_assoc,Nat.cast_mul]

lemma AsymptoticSpan.substitute (h : AsymptoticSpan x U) (hl : Live V)
    (g : ∀ m y, (m,y) ∈ Packets U → 0 < m → AsymptoticSpan y (V ^ m)) : AsymptoticSpan x V :=
  buy_iff.mpr ((buy_iff.mp h).substitute hl.complete one_pos
    fun _ _ hy hm => (g _ _ hy hm).padded hm)

/-- General purchase introduction. At each accuracy it suffices to
ticket at sufficiently large multiples of a fixed block size.
Packets that are themselves purchasable suffice. -/
lemma splice (x : Obj K S) (V : Set (Obj K S)) (hl : Live V) (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ (J : ℕ), 0 < J ∧
        ∃ (A : Alpha K S), A.Finite ∧
        (∀ m y, (m,y) ∈ A → 0 < m → AsymptoticSpan y (V^m)) ∧
        ∀ᶠ n in atTop,
          DualBound (Words A (J*n)) (c * (J*n : ℕ)) (ε * (J*n : ℕ)) (x^(J*n))) :
    AsymptoticSpan x V := by
  rw [buy_iff]
  refine rate_splice hl.complete one_pos fun c hc ε he => ?_
  refine Exists.imp (fun J => And.imp_right ?_) (h c hc ε he)
  refine Exists.imp (fun D => And.imp_right ?_)
  intro u
  exact ⟨fun _ _ hy hm => ((u.1 _ _ hy hm).padded hm).mono Set.Subset.rfl he.le,
    by simpa only [one_mul] using u.2⟩

/-! ### Transactions -/

lemma Live.mono (h : Live U) (g : U ⊆ V) : Live V :=
  Exists.imp (fun _ => And.imp_left (fun h => g h)) h

lemma Live.singleton (h : x ≠ 0) : Live ({x} : Set (Obj K S)) := ⟨_,rfl,h⟩

lemma Live.mul (h : Live U) (g : Live V) : Live (U*V) :=
  h.elim fun _ a => g.elim fun _ b =>
    ⟨_,Set.mul_mem_mul a.1 b.1,mul_ne_zero a.2 b.2⟩

lemma Live.pow (h : Live U) (n : ℕ) : Live (U^n) :=
  h.elim fun _ a => ⟨_,Set.pow_mem_pow a.1,pow_ne_zero n a.2⟩

def Dominated (U V : Set (Obj K S)) : Prop := ∀ ⦃x⦄, x ∈ U → ∃ y ∈ V, y.Res x

lemma Dominated.map (h : Dominated U V) (f : S → S') :
    Dominated (Obj.map f '' U) (Obj.map f '' V) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,g⟩ := h hx
  exact ⟨_,⟨_,hy,rfl⟩,g.map _⟩

lemma Dominated.of_sub (h : U ⊆ V) : Dominated U V := fun _ a => ⟨_,h a,.refl _⟩

lemma Dominated.pow (h : Dominated U V) (n : ℕ) : Dominated (U^n) (V^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Dominated.of_sub Set.Subset.rfl
  | succ n ih =>
    rw [pow_succ,pow_succ]
    rintro _ ⟨_,a,_,b,rfl⟩
    obtain ⟨_,p,g⟩ := ih a
    obtain ⟨_,q,j⟩ := h b
    exact ⟨_,Set.mul_mem_mul p q,g.mul j⟩

lemma Dominated.tx (h : Dominated U V) : AsymptoticOrder U V := by
  intro _ _ _ f m x hx s z g
  obtain ⟨y,hy,r⟩ := (h.map f).pow m hx
  exact AsymptoticSpan.res ⟨_,Set.mul_mem_mul (Set.mem_singleton _) hy,
    ((Obj.Res.refl _).mul r).trans g⟩

lemma AsymptoticOrder.of_sub (h : U ⊆ V) : AsymptoticOrder U V := (Dominated.of_sub h).tx

lemma AsymptoticOrder.smaller {U' : Set (Obj K S)} (h : AsymptoticOrder U V)
    (g : U' ⊆ U) : AsymptoticOrder U' V :=
  fun _ _ _ f n x hx => h _ f n x (Set.pow_subset_pow_left (Set.image_mono g) hx)

lemma AsymptoticOrder.pow (h : AsymptoticOrder U V) (n : ℕ) : AsymptoticOrder (U^n) (V^n) := by
  intro _ _ _ f m
  rw [Set.image_pow,Set.image_pow,← pow_mul,← pow_mul]
  exact h _ f _

lemma AsymptoticOrder.run (h : AsymptoticOrder U V) [Finite S] [Nonempty S] (hx : x ∈ U)
    {s z : Obj K S} (g : (s*x).Res z) : AsymptoticSpan z ({s} * V) := by
  specialize h S id 1 x
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  rw [e, Set.image_id, pow_one] at h
  simpa using h hx _ _ g

lemma AsymptoticOrder.buy (h : AsymptoticOrder U V) [Finite S] [Nonempty S]
    (hx : x ∈ U) : AsymptoticSpan x V := by
  simpa using h.run hx (s := 1) (z := x) (by rw [one_mul])

lemma AsymptoticOrder.trans (h : AsymptoticOrder U V) (g : AsymptoticOrder V W)
    (l : Live W) : AsymptoticOrder U W := by
  intro T _ _ f m x hx s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  refine (h _ f m _ hx _ _ r).substitute
    ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul ((l.map f).pow m)) ?_
  rintro n y ⟨u,hu,q⟩ _
  change u ∈ ({s} * _) ^ n at hu
  rw [mul_pow, Set.singleton_pow] at hu ⊢
  obtain ⟨_,rfl,t,ht,rfl⟩ := hu
  exact (((g.map f).pow m).pow n).run ht q

lemma AsymptoticOrder.mul_left (h : AsymptoticOrder U V) (W : Set (Obj K S)) :
    AsymptoticOrder (W*U) (W*V) := by
  intro T _ _ f m
  rw [Set.image_mul,Set.image_mul,mul_pow,mul_pow]
  rintro _ ⟨x,hx,y,hy,rfl⟩ s z r
  rw [← mul_assoc] at r
  refine (h _ f m _ hy _ _ r).mono ?_
  rw [← mul_assoc]
  exact Set.mul_subset_mul
    (Set.singleton_subset_iff.mpr (Set.mul_mem_mul (Set.mem_singleton _) hx)) Set.Subset.rfl

lemma AsymptoticOrder.mul_right (h : AsymptoticOrder U V) (W : Set (Obj K S)) :
    AsymptoticOrder (U*W) (V*W) := by
  rw [mul_comm U,mul_comm V]; exact h.mul_left W

lemma AsymptoticOrder.mul {Z : Set (Obj K S)} (h : AsymptoticOrder U V)
    (g : AsymptoticOrder W Z) (l : Live (V*Z)) :
    AsymptoticOrder (U*W) (V*Z) := (h.mul_right W).trans (g.mul_left V) l

lemma mem_union_pow (h : x ∈ (U ∪ V)^m) : ∃ i j, i+j=m ∧ x ∈ U^i * V^j := by
  induction m generalizing x with
  | zero => exact ⟨0,0,rfl,by simpa using h⟩
  | succ m ih =>
    rw [pow_succ] at h
    obtain ⟨_,a,y,b,rfl⟩ := h
    obtain ⟨i,j,rfl,w⟩ := ih a
    rcases b with b|b
    · refine ⟨i+1,j,add_right_comm ..,?_⟩
      rw [pow_succ, mul_right_comm]
      exact Set.mul_mem_mul w b
    · refine ⟨i,j+1,rfl,?_⟩
      rw [pow_succ, ← mul_assoc]
      exact Set.mul_mem_mul w b

lemma AsymptoticOrder.union (h : AsymptoticOrder U W) (g : AsymptoticOrder V W)
    (l : Live W) : AsymptoticOrder (U ∪ V) W := by
  intro T _ _ f m x hx s z r
  rw [Set.image_union] at hx
  obtain ⟨i,j,rfl,H⟩ := mem_union_pow hx
  rw [pow_add]
  exact (((h.map f).pow i).mul ((g.map f).pow j) (((l.map f).pow i).mul ((l.map f).pow j))).run H r

/-! ### Exact sum-of-restrictions tickets -/

/-- Express x as sum of restrictions, with controlled bit count. -/
def Supplied (x : Obj K S) (V : Set (Obj K S)) (p : ℝ) : Prop :=
  ∃ (r : Raw K S), r.obj = x ∧
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J), bits J ≤ p ∧
      ∃ t : J → r.X → K, (∀ i, r.val i = ∑ j, t j i) ∧
        ∀ j, ∃ y ∈ V, y.Res (Raw.of r.lay (t j)).obj

namespace Supplied

variable {p q : ℝ} {y : Obj K S}

/-- Work directly with a sum of restrictions representing the supplied object. -/
private lemma use_sum (h : Supplied x U p) (P : Obj K S → Prop)
    (k : ∀ (r : Raw K S) (I : Type) [Fintype I] [Nonempty I], bits I ≤ p →
      ∀ t : I → r.X → K, (∀ i, r.val i = ∑ j, t j i) →
        (∀ j, ∃ y ∈ U, y.Res (Raw.of r.lay (t j)).obj) → P r.obj) : P x := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  exact k r I b t d g

lemma of_mem (h : x ∈ U) : Supplied x U 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨r,rfl,Unit,inferInstance,inferInstance,(bits_subsingleton _).le,
    fun _ => r.val,by simp,fun _ => ⟨_,h,.refl _⟩⟩

lemma mul (h : Supplied x U p) (g : Supplied y V q) : Supplied (x*y) (U*V) (p+q) := by
  refine use_sum h (fun z => Supplied (z*y) (U*V) (p+q)) ?_
  intro r I _ _ a t e f
  refine use_sum g (fun z => Supplied (r.obj*z) (U*V) (p+q)) ?_
  intro s J _ _ b w d g
  refine ⟨r.prod s,rfl,I×J,inferInstance,inferInstance,?_, fun ij => tmul (t ij.1) (w ij.2),?_,?_⟩
  · rw [bits_prod]; exact add_le_add a b
  · rintro ⟨i,j⟩
    change r.val i * s.val j = _
    rw [e,d,Fintype.sum_prod_type,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
  · rintro ⟨i,j⟩
    obtain ⟨_,h,r⟩ := f i
    obtain ⟨_,k,s⟩ := g j
    exact ⟨_,Set.mul_mem_mul h k,r.mul s⟩

lemma pow (h : Supplied x U p) (m : ℕ) : Supplied (x^m) (U^m) (p*m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,Nat.cast_zero,mul_zero]
    exact of_mem rfl
  | succ m ih => simpa only [pow_succ,pow_succ,Nat.cast_succ,mul_add,mul_one] using ih.mul h

lemma map (h : Supplied x U p) (f : S → S') : Supplied (Obj.map f x) (Obj.map f '' U) p := by
  refine use_sum h (fun z => Supplied (Obj.map f z) (Obj.map f '' U) p) ?_
  intro r I i n b t d g
  refine ⟨r.map f, rfl, I, i, n, b, t, d, fun j => ?_⟩
  obtain ⟨_, m, z⟩ := g j
  exact ⟨_, ⟨_, m, rfl⟩, z.map f⟩

lemma res (h : Supplied x U p) (z : x.Res y) : Supplied y U p := by
  revert z
  refine use_sum h (fun u => u.Res y → Supplied y U p) ?_
  intro r I _ _ b t d g z
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  rw [Obj.res_obj, Layout.res_iff] at z
  obtain ⟨a,ha,e⟩ := z
  refine ⟨s,rfl,I,inferInstance,inferInstance,b, fun j i => ∑ k, t j k * a (k,i),?_,?_⟩
  · intro i
    simp only [e,d,Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro j
    obtain ⟨_,h,z⟩ := g j
    exact ⟨_,h,z.trans (Obj.res_obj.mpr (Layout.res_kernel _ ha))⟩

lemma single (h : Supplied x (V^m) p) (hm : 0 < m) : Single (Packets V) m x p := by
  refine use_sum h (fun z => Single (Packets V) m z p) ?_
  intro r I _ _ b t d g
  refine Single.mono
    (Single.of_sum r.lay r.val t (fun _ => 1) (by simpa using d)
      (fun j => Single.atom (A := Packets V) (g j) hm))
    Set.Subset.rfl ?_
  simpa using b

lemma overhead (x : Obj K S) : ∃ R : ℝ, 0 ≤ R ∧ Supplied x 1 R := by
  by_cases z : x = 0
  · subst x
    exact ⟨0,le_rfl,(of_mem (show (1 : Obj K S) ∈ (1 : Set _) from rfl)).res (.zero _)⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  have : Nonempty r.X := let ⟨i,_⟩ := Raw.exists_ne z; ⟨i⟩
  exact ⟨bits r.X,bits_nonneg _,r,rfl,r.X,inferInstance,inferInstance,le_rfl,
    fun j i => r.val j * (if i = j then 1 else 0),by simp,
    fun j => ⟨1,rfl,Obj.Res.pure one_ne_zero
      ((r.lay.pure_const _).mul
        (Layout.pure_eq (M := r.lay) r.lay.local_id (fun _ _ _ _ => r.lay.refl _ _)))⟩⟩

end Supplied

lemma tx_of_exact {x : Obj K S} (l : Live V)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ Supplied (x^n) (V^n) (ε*n)) : AsymptoticOrder {x} V := by
  intro T _ _ f m
  rw [Set.image_singleton,Set.singleton_pow]
  rintro _ rfl s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  rw [buy_iff]
  apply rate_of_exact ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul
    ((l.map f).pow m)).complete one_pos
  intro ε he
  obtain ⟨n,hn,a⟩ := h (ε/(m+1)) (by positivity)
  have b := (a.map f).pow m
  rw [Set.image_pow,map_pow,pow_right_comm _ n m,pow_right_comm _ n m] at b
  have c := (Supplied.of_mem (Set.pow_mem_pow (n := n) (show s ∈ ({s} : Set _) from rfl))).mul b
  rw [← mul_pow, ← mul_pow,zero_add] at c
  refine ⟨n,hn,?_⟩
  rw [one_mul]
  refine ((c.res (r.pow n)).single hn).mono Set.Subset.rfl ?_
  rw [mul_right_comm]
  have : ε / (m+1) * m ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le
  gcongr

/-! ### Clearing a catalyst -/

/-- Purchase test with α overhead per slot for dropping a catalyst,
implemented by a bounded supply count. -/
lemma AsymptoticOrder.of_iterates {g : Obj K S} (l : Live V) (h : ∀ d : ℕ, 0 < d → ∃ j : ℕ, 0 < j ∧
      AsymptoticOrder (U ^ (d*j)) (V ^ (d*j) * ({g} : Set (Obj K S))^j)) :
    AsymptoticOrder U V := by
  intro T _ _ f m x hx s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  let W : Set (Obj K T) := {s} * (Obj.map f '' V)^m
  let g' := Obj.map f g
  have lw : Live W := (Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul ((l.map f).pow m)
  obtain ⟨R,_,hr⟩ := Supplied.overhead g'
  change AsymptoticSpan z W
  rw [buy_iff]
  refine rate_splice lw.complete one_pos fun c hc ε he => ?_
  -- A block of d·j copies uses j·m catalysts. Taking d large makes their
  -- total cost R·j·m fit in the allowance ε·d·j, independently of j.
  obtain ⟨d,hd,bd⟩ : ∃ d : ℕ, 0 < d ∧ R*m ≤ ε*d := by
    obtain ⟨d,g⟩ := exists_nat_gt (max 0 (R*m/ε))
    rw [max_lt_iff,div_lt_iff₀ he,mul_comm _ ε] at g
    exact ⟨d,by exact_mod_cast g.1,g.2.le⟩
  obtain ⟨j,hj,t⟩ := h d hd
  let k := d*j
  have hk : 0 < k := Nat.mul_pos hd hj
  have a : AsymptoticSpan (z^k) (W^k * ({g'} : Set _)^(j*m)) := by
    have purchase := (t.map f).pow m
    rw [Set.image_pow, Set.image_mul, Set.image_pow, Set.image_pow, Set.image_singleton,
      mul_pow, pow_right_comm _ _ m, pow_right_comm (Obj.map f '' V) _ m] at purchase
    unfold W g'
    rw [mul_pow,Set.singleton_pow,pow_mul _ j, mul_assoc]
    exact purchase.run (Set.pow_mem_pow hx) (by rw [← mul_pow]; exact r.pow _)
  refine use_alphabet (a (c*k) (ε*k) (by positivity)) ?_
  intro D fd sd t
  refine ⟨k,hk,pad k D,fd.image _,?_,?_⟩
  · rintro n y ⟨⟨i,v⟩,hv,e⟩ hn
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    dsimp only at e1 e2
    subst n v
    obtain ⟨u,hu,ru⟩ := sd hv
    change u ∈ (_ * _) ^ i at hu
    rw [mul_pow, ← pow_mul, ← pow_mul, Set.singleton_pow] at hu
    obtain ⟨x,hx,_,rfl,rfl⟩ := hu
    have b := ((Supplied.of_mem hx).mul (hr.pow (j*m*i))).res ru
    rw [one_pow,mul_one,zero_add] at b
    refine Single.rate ((b.single hn).mono Set.Subset.rfl ?_)
    unfold k
    push_cast
    calc
      _ = (R*m) * j * i := by rw [mul_comm (j:ℝ), ← mul_assoc, ← mul_assoc]
      _ ≤ (ε*d) * j * i := by gcongr
      _ = _ := by rw [mul_assoc ε, mul_assoc ε]
  · filter_upwards [t] with n tn
    rw [one_mul,pow_mul]
    exact tn.mono (words_pad hk) (by rw [Nat.cast_mul,mul_assoc]) (by rw [mul_assoc,← Nat.cast_mul])

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
