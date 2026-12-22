-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Duality

/-!
# TensorPrice: amortized splicing and transactions

This file proves the general purchase rule `splice`,
and develops properties of transactions preparing for separation.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
variable {A B C : Alpha K S} {r : ℝ} {m : ℕ} {x : Obj K S}
def Rate (A : Alpha K S) (m : ℕ) (x : Obj K S) (r : ℝ)  :=
  ∀ c , 0 < c → ∀ ε , 0 < ε →
    ∃ D , D.Finite ∧ D ⊆ A ∧
      ∀ᶠ n in atTop,
        DualBound (Words D <| m*n) (c * (m*n : )) ((r+ε) * (m*n : )) <| x^n

/-- Replace all words in B: charge r per copy, plus slack, with
precision budget permitted to increase on short words. -/
def Elastic (A B : Alpha K S) (r : ℝ)  :=
  ∀ c , 0 < c → ∀ ε , 0 < ε →
    ∃ D , D.Finite ∧ D ⊆ A ∧
      ∀ᶠ N  in atTop, ∀ n ≤ N, ∀ x ∈ Words B n,
        DualBound (Words D n) (c*N) (r*n + ε*N) x

lemma Elastic.empty (A : Alpha K S) r : Elastic A ∅ r := by
  intro c _ ε he
  use ∅, Set.finite_empty, Set.empty_subset _, Eventually.of_forall fun N n _ x h => ?_
  have eq  := by
    change (Multiplicative.ofAdd n,x) ∈ Submonoid.closure _ at h
    simpa [Alpha.generators] using h
  rw [eq.1,eq.2,Nat.cast_zero,mul_zero]
  apply (DualBound.refl word_one _).mono Set.Subset.rfl le_rfl
  positivity

lemma Elastic.union (h : Elastic A B r) (g : Elastic A C r) (hf : C.Finite) :
    Elastic A (B ∪ C) r := by
  obtain ⟨a,ha,light⟩ := words_light hf
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h (c+a) (by positivity) (ε/2) <| by positivity
  obtain ⟨b,hb,l⟩ := words_light fd
  obtain ⟨E,fe,se,u⟩ := g (c+b) (by positivity) (ε/2) <| by positivity
  use D ∪ E, fd.union fe, Set.union_subset sd se
  filter_upwards [t,u] with N t u
  intro n hn x hx
  obtain ⟨i,j,rfl,y,hy,z,hz,rfl⟩ := word_union hx
  have hi : i ≤ N
  omega
  have hj : j ≤ N
  omega
  specialize t i hi y hy
  specialize u j hj z hz
  rw [add_mul] at t u
  refine (t.mul u ((light _ _ hz).mono <| by gcongr)
    fun _ h => by
    apply (l _ _ h).mono
    gcongr).mono ?_ le_rfl ?_
  rintro _ ⟨_,p,_,q,rfl⟩
  exact word_mul (words_mono Set.subset_union_left p) <| words_mono Set.subset_union_right q
  grind

lemma Rate.elastic (h : Rate A m x r) (hc : Complete A)
    (hm : 0 < m) (hr : 0 ≤ r) : Elastic A {(m,x)} r := by
  intro c hpos ε he
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,e⟩ := u.powers
  obtain ⟨M,hM⟩ := exists_nat_gt <| p/ε
  rw [div_lt_iff₀ he, mul_comm ..] at hM
  have hMp : 0 < M
  apply Nat.pos_of_ne_zero
  rintro rfl; simp at hM; linarith
  obtain ⟨D,fd,sd,d⟩ := h (c*M) (by positivity) ε he
  obtain ⟨N₀,d'⟩ := eventually_atTop.1 d
  use D ∪ E, fd.union fe, Set.union_subset sd se
  filter_upwards [eventually_ge_atTop <| M*N₀] with N hN
  intro n hn y hy
  obtain ⟨k,hk,rfl,rfl⟩ := word_singleton hy
  rcases le_total _ N with z|z
  apply (e k _).mono (words_mono Set.subset_union_right) le_rfl
  calc
    _ ≤ ε * M * k := by gcongr
    _ = ε * (M*k : ) := by push_cast; ring
    _ ≤ ε * N := by gcongr
    _ ≤ _ := le_add_of_nonneg_left <| by positivity
  apply (d' k <| Nat.le_of_mul_le_mul_left (hN.trans z) hMp).mono <| words_mono
    Set.subset_union_left
  rw [mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr <| z.trans <| Nat.mul_le_mul_left _ hk) hpos.le
  rw [add_mul]
  gcongr

lemma elastic_of (hc : Complete A) (hr : 0 ≤ r)
    (hf : B.Finite) (h : ∀ m x, (m,x) ∈ B → 0 < m → Rate A m x r) : Elastic A B r := by
  induction B,hf using Set.Finite.induction_on with
  | empty => exact Elastic.empty A r
  | @insert p B _ hf ih =>
    obtain ⟨m,x⟩ := p
    specialize ih fun m y hy => h m y <| Set.mem_insert_of_mem _ hy
    rcases Nat.eq_zero_or_pos m with z|hm
    subst m
    simpa only [Elastic, Words, Alpha.generators, Set.insert_inter_of_notMem
      <| show (0,x) ∉ {p  | 0 < p.1} by simp] 
    exact ((h _ _ (Set.mem_insert ..) hm).elastic hc hm hr).union ih hf

lemma rate_multiples (hc : Complete A) (hm : 0 < m) (h : ∀ c , 0 < c → ∀ ε , 0 < ε →
      ∃ J , 0 < J ∧ ∃ D , D.Finite ∧ D ⊆ A ∧
        ∀ᶠ n in atTop,
          DualBound (Words D <| m*(J*n)) (c * (m*(J*n) : )) (ε * (m*(J*n) : )) <| x^(J*n)) :
    Rate A m x 0 := by
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,v⟩ := u.powers
  obtain ⟨a,ha,la⟩ := x.exists_light
  intro c hc ε he
  obtain ⟨J,hJ,D,fd,sd,t⟩ := h (2*c+a) (by positivity) (ε/2) <| by positivity
  obtain ⟨b,_,lb⟩ := words_light fd
  obtain ⟨n₀,t'⟩ := eventually_atTop.1 t
  use D ∪ E, fd.union fe, Set.union_subset sd se
  filter_upwards [eventually_ge_atTop _,eventually_ge_atTop
    J,(tendsto_natCast_atTop_atTop.const_mul_atTop
    <| show 0 < ε/2 by positivity).eventually_ge_atTop _] with N hn hn' hM
  obtain ⟨n,i,hni,hi,hmin,hpos⟩ : ∃ n i, N = J*n + i ∧ i < J ∧ n₀ ≤ n ∧ 0 < n :=
    ⟨_,_,(Nat.div_add_mod ..).symm,Nat.mod_lt _ hJ,
      (Nat.le_div_iff_mul_le hJ).mpr hn, Nat.div_pos hn' hJ⟩
  subst N
  let L := m * (J*n+i)
  have bound  := le_trans hi.le <| Nat.le_mul_of_pos_right _ hpos
  rw [pow_add]
  refine (((t' n hmin).mono Set.Subset.rfl (by
    rw [add_mul, mul_comm 2 c, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast (by
      rw [two_mul, ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ <| Nat.add_le_add_left bound _)) hc.le)
      <| mul_le_mul_of_nonneg_left (Nat.cast_le.mpr <| bound.trans <| Nat.le_mul_of_pos_left _ hm)
        ha) le_rfl).mul (v i _)
    (la.pow i) <| lb _).mono ?_ le_rfl ?_
  rw [Nat.mul_add]
  rintro _ ⟨_,g,_,k,rfl⟩
  exact word_mul (words_mono Set.subset_union_left g) <| words_mono Set.subset_union_right k
  have h₁ := Nat.mul_le_mul_left m <| Nat.le_add_right (J*n) i
  linarith only [(by gcongr : ε/2 * (m * (J*n) : ) ≤ ε/2 * L), (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hi.le) hp).trans
      <| hM.trans <| mul_le_mul_of_nonneg_left (Nat.cast_le.mpr <| Nat.le_mul_of_pos_left _ hm) <|
        by positivity]

lemma rate_splice (hc : Complete A) (hm : 0 < m) (h : ∀ c , 0 < c → ∀ ε , 0 < ε →
      ∃ J , 0 < J ∧ ∃ B , B.Finite ∧
        (∀ n y, (n,y) ∈ B → 0 < n → Rate A n y ε) ∧
        ∀ᶠ n in atTop,
          DualBound (Words B <| m*(J*n)) (c * (m*(J*n) : )) (ε * (m*(J*n) : )) <| x^(J*n)) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c hpos ε he
  obtain ⟨J,hJ,B,fb,g,t⟩ := h c hpos (ε/3) <| by positivity
  obtain ⟨D,fd,sd,u⟩ := elastic_of hc (by positivity) fb g c hpos (ε/3) <| by positivity
  use J, hJ, D, fd, sd
  filter_upwards [t,(tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_left n hJ).trans
      <| Nat.le_mul_of_pos_left _ hm) tendsto_id).eventually u] with n tn un
  apply (tn.trans <| un _ le_rfl).mono Set.Subset.rfl le_rfl
  apply le_of_eq; ring

lemma Rate.mono {s } (h : Rate A m x r) (f : A ⊆ B) (g : r ≤ s) : Rate B m x s := by
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  use D, fd, sd.trans f, t.mono fun _ tn => by
    apply tn.mono Set.Subset.rfl le_rfl
    gcongr

lemma Single.rate (h : Single A m x <| r*m) : Rate A m x r := by
  intro c _ ε he
  obtain ⟨D,fd,sd,t⟩ := h.powers
  use D, fd, sd, Eventually.of_forall fun n =>
    (t _ _).mono Set.Subset.rfl le_rfl ?_
  rw [mul_assoc,Nat.cast_mul]
  gcongr
  linarith

lemma rate_zero (A : Alpha K S) m : Rate A m 0 0 := (Single.zero ..).rate
lemma rate_of_exact (hc : Complete A) (hm : 0 < m) (h : ∀ ε , 0 < ε → ∃ J , 0 < J ∧
      Single A (m*J) (x^J) (ε * (m*J : ))) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c _ ε he
  obtain ⟨J,hJ,g⟩ := h ε he
  obtain ⟨D,fd,sd,t⟩ := g.powers
  use J, hJ, D, fd, sd, Eventually.of_forall fun n => ?_
  rw [← Nat.mul_assoc, pow_mul]
  apply (t _ _).mono Set.Subset.rfl le_rfl
  rw [mul_assoc, ← Nat.cast_mul]

lemma Rate.substitute (h : Rate B m x 0) (hc : Complete A) (hm : 0 < m)
    (g : ∀ n y, (n,y) ∈ B → 0 < n → Rate A n y 0) : Rate A m x 0 := by
  apply rate_splice hc hm
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  use 1, one_pos, D, fd, fun n y hy hn => (g n y (sd hy) hn).mono Set.Subset.rfl he.le
  simpa only [one_mul,zero_add] using t

variable {U V W : Set (Obj K S)}
lemma buy_iff : AsymptoticSpan x V ↔ Rate (Packets V) 1 x 0 := by
  constructor
  intro h c _ ε he
  simpa only [one_mul,zero_add] using h c ε he
  intro h c ε he
  obtain ⟨D,fd,sd,t⟩ := h _ (lt_of_lt_of_le one_pos <| le_max_left ..) ε he
  simp only [one_mul,zero_add] at t
  use D, fd, sd, t.mono fun _ tn => tn.mono Set.Subset.rfl
    (mul_le_mul_of_nonneg_right (le_max_right ..) <| by positivity) le_rfl

lemma AsymptoticSpan.zero (V : Set <| Obj K S) : AsymptoticSpan 0 V := buy_iff.mpr <| rate_zero _ _
lemma AsymptoticSpan.mono (h : AsymptoticSpan x U) (g : U ⊆ V) : AsymptoticSpan x V :=
  buy_iff.mpr <| (buy_iff.mp h).mono (Packets.mono g) le_rfl
lemma AsymptoticSpan.res (h : ∃ y ∈ V, y.Res x) : AsymptoticSpan x V := by
  rw [buy_iff]
  apply Single.rate
  simp
  apply Single.atom _ one_pos
  exact show ∃ y ∈ V ^ 1, y.Res x by simpa

/-- Scale lengths in an alphabet. -/
def pad (k : ℕ) (A : Alpha K S) : Alpha K S := (fun p => (k*p.1,p.2)) '' A
lemma words_pad {k } (hk : 0 < k) : Words A m ⊆ Words (pad k A) (k*m) := by
  intro x hx
  refine word_induction hx word_one ?_ ?_
  exact fun m y hm hy => word_single ⟨_,hy,rfl⟩ <| Nat.mul_pos hk hm
  intro m x n y hx hy
  simpa  [mul_add] using word_mul hx hy

lemma AsymptoticSpan.padded (h : AsymptoticSpan x <| V ^ m) (hm : 0 < m) :
    Rate (Packets V) m x 0 := by
  intro c _ ε he
  obtain ⟨D,f,g,t⟩ := h _ (ε*m) <| by positivity
  refine ⟨_, f.image _, ?_, t.mono fun _ tn =>
    tn.mono (words_pad hm) ?_ ?_⟩
  rintro _ ⟨⟨n,y⟩,hy,rfl⟩
  obtain ⟨z,hz,r⟩ := g hy
  use z
  constructor
  rwa [pow_mul]
  assumption
  rw [Nat.cast_mul,mul_assoc]
  rw [zero_add,mul_assoc,Nat.cast_mul]

lemma AsymptoticSpan.substitute (h : AsymptoticSpan x U) (hl : Live V)
    (g : ∀ m y, (m,y) ∈ Packets U → 0 < m → AsymptoticSpan y (V ^ m)) : AsymptoticSpan x V :=
  buy_iff.mpr <| (buy_iff.mp h).substitute hl.complete one_pos
    fun _ _ hy hm => (g _ _ hy hm).padded hm

/-- General purchase introduction. At each accuracy it suffices to
ticket at sufficiently large multiples of a fixed block size.
Packets that are themselves purchasable suffice. -/
lemma splice x V (hl : Live V) (h : ∀ c , 0 < c → ∀ ε , 0 < ε →
      ∃ J, 0 < J ∧
        ∃ (A : Alpha K S), A.Finite ∧
        (∀ m y, (m,y) ∈ A → 0 < m → AsymptoticSpan y (V^m)) ∧
        ∀ᶠ n in atTop,
          DualBound (Words A <| J*n) (c * (J*n : )) (ε * (J*n : )) <| x^(J*n)) :
    AsymptoticSpan x V := by
  rw [buy_iff]
  apply rate_splice hl.complete one_pos
  intro c hc ε he
  obtain ⟨J,hJ,D,f,g,t⟩ := h c hc ε he
  use J, hJ, D, f, fun _ _ hy hm =>
    ((g _ _ hy hm).padded hm).mono Set.Subset.rfl he.le
  simpa only [one_mul]

/-! ### Transactions -/

lemma Live.mono (h : Live U) (g : U ⊆ V) : Live V :=
  let ⟨_,a,b⟩ := h; ⟨_,g a,b⟩
lemma Live.singleton (h : x ≠ 0) : Live {x} := ⟨_,rfl,h⟩
lemma Live.mul (h : Live U) (g : Live V) : Live <| U*V :=
  let ⟨_,a,b⟩ := h; let ⟨_,c,d⟩ := g; ⟨_,Set.mul_mem_mul a c,mul_ne_zero b d⟩
lemma Live.pow (h : Live U) (n : ℕ) : Live <| U^n :=
  let ⟨_,a,b⟩ := h; ⟨_,Set.pow_mem_pow a,pow_ne_zero n b⟩
def Dominated (U V : Set <| Obj K S)  := ∀ ⦃x⦄, x ∈ U → ∃ y ∈ V, y.Res x
lemma Dominated.map (h : Dominated U V) (f : S → S') :
    Dominated (Obj.map f '' U) <| Obj.map f '' V := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,g⟩ := h hx
  exact ⟨_,⟨_,hy,rfl⟩,g.map _⟩

lemma Dominated.of_sub (h : U ⊆ V) : Dominated U V := fun _ a => ⟨_,h a,.refl _⟩
lemma Dominated.pow (h : Dominated U V) (n : ℕ) : Dominated (U^n) <| V^n := by
  induction n with
  | zero => exact Dominated.of_sub Set.Subset.rfl
  | succ n ih =>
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
lemma AsymptoticOrder.smaller {U' } (h : AsymptoticOrder U V)
    (g : U' ⊆ U) : AsymptoticOrder U' V :=
  fun _ _ _ f n x hx => h _ f n x <| Set.pow_subset_pow_left (Set.image_mono g) hx

lemma AsymptoticOrder.pow (h : AsymptoticOrder U V) (n : ℕ) : AsymptoticOrder (U^n) <| V^n := by
  intro _ _ _ f m
  rw [Set.image_pow,Set.image_pow,← pow_mul,← pow_mul]
  exact h _ f _

lemma AsymptoticOrder.run (h : AsymptoticOrder U V) [Finite S] [Nonempty S] (hx : x ∈ U)
    {s z } (g : (s*x).Res z) : AsymptoticSpan z <| {s} * V := by
  specialize h S id 1 x
  rw [(funext Obj.map_id : ⇑(Obj.map id) = id ), Set.image_id, pow_one] at h
  simpa using h hx _ _ g

lemma AsymptoticOrder.buy (h : AsymptoticOrder U V) [Finite S] [Nonempty S]
    (hx : x ∈ U) : AsymptoticSpan x V := by
  simpa using h.run hx (s := 1)  <| by rw [one_mul]

lemma AsymptoticOrder.trans (h : AsymptoticOrder U V) (g : AsymptoticOrder V W)
    (l : Live W) : AsymptoticOrder U W := by
  intro T _ _ f m x hx s z r
  by_cases hz : z = 0
  exact hz ▸ AsymptoticSpan.zero _
  apply (h _ f m _ hx _ _ r).substitute <| (Live.singleton <| left_ne_zero_of_mul <| r.ne hz).mul <|
    (l.map f).pow m
  rintro n y ⟨u,hu,q⟩ _
  rw [mul_pow, Set.singleton_pow] at hu ⊢
  obtain ⟨_,rfl,t,ht,rfl⟩ := hu
  exact (((g.map f).pow m).pow n).run ht q

lemma AsymptoticOrder.mul_left (h : AsymptoticOrder U V) W :
    AsymptoticOrder (W*U) <| W*V := by
  intro T _ _ f m
  rw [Set.image_mul,Set.image_mul,mul_pow,mul_pow]
  rintro _ ⟨x,hx,y,hy,rfl⟩ s z r
  rw [← mul_assoc] at r
  apply (h _ f m _ hy _ _ r).mono
  rw [← mul_assoc]
  exact Set.mul_subset_mul
    (Set.singleton_subset_iff.mpr <| Set.mul_mem_mul (Set.mem_singleton _) hx) Set.Subset.rfl

lemma AsymptoticOrder.mul_right (h : AsymptoticOrder U V) W :
    AsymptoticOrder (U*W) <| V*W := by
  rw [mul_comm U,mul_comm V]; exact h.mul_left W

lemma AsymptoticOrder.mul {Z } (h : AsymptoticOrder U V)
    (g : AsymptoticOrder W Z) (l : Live <| V*Z) :
    AsymptoticOrder (U*W) <| V*Z := (h.mul_right W).trans (g.mul_left V) l

lemma mem_union_pow (h : x ∈ (U ∪ V)^m) : ∃ i j, i+j=m ∧ x ∈ U^i * V^j := by
  induction m generalizing x with
  | zero => simpa 
  | succ m ih =>
    obtain ⟨_,a,y,b,rfl⟩ := h
    obtain ⟨i,j,rfl,u,hu,v,hv,rfl⟩ := ih a
    rcases b with b|b
    use i+1, j
    constructor
    omega
    simpa  [pow_succ,mul_right_comm ..] using Set.mul_mem_mul (Set.mul_mem_mul hu b) hv
    use i, j+1
    constructor
    omega
    simpa  [pow_succ,mul_assoc ..] using Set.mul_mem_mul hu <| Set.mul_mem_mul hv b

lemma AsymptoticOrder.union (h : AsymptoticOrder U W) (g : AsymptoticOrder V W)
    (l : Live W) : AsymptoticOrder (U ∪ V) W := by
  intro T _ _ f m x hx s z r
  rw [Set.image_union] at hx
  obtain ⟨i,j,rfl,H⟩ := mem_union_pow hx
  rw [pow_add]
  exact (((h.map f).pow i).mul ((g.map f).pow j) <| ((l.map f).pow i).mul <| (l.map f).pow j).run H
    r

/-! ### Exact sum-of-restrictions tickets -/

/-- Express x as sum of restrictions, with controlled bit count. -/
def Supplied (x : Obj K S) (V : Set <| Obj K S) (p : ℝ)  :=
  ∃ (r : Raw ..), r.obj = x ∧
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J), bits J ≤ p ∧
      ∃ t : J → r.X → K, (∀ i, r.val i = ∑ j, t j i) ∧
        ∀ j, ∃ y ∈ V, y.Res (Raw.of r.lay <| t j).obj

namespace Supplied
variable {p q : ℝ} {y : Obj K S}
lemma of_mem (h : x ∈ U) : Supplied x U 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  use r, rfl, Unit, inferInstance, inferInstance, (bits_subsingleton _).le, fun _ => r.val
  constructor
  simp
  exact fun _ => ⟨_,h,.refl _⟩

lemma mul (h : Supplied x U p) (g : Supplied y V q) : Supplied (x*y) (U*V) <| p+q := by
  obtain ⟨r,rfl,I,_,_,a,t,e,f⟩ := h
  obtain ⟨s,rfl,J,_,_,b,w,d,g⟩ := g
  refine ⟨_,rfl,I×J,inferInstance,inferInstance,?_, fun ij => tmul (t ij.1) <| w ij.2,?_,?_⟩
  rw [bits_prod]; exact add_le_add a b
  rintro ⟨i,j⟩
  change r.val i * s.val j = _
  rw [e,d,Fintype.sum_prod_type,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
  rintro ⟨i,j⟩
  obtain ⟨_,h,r⟩ := f i
  obtain ⟨_,k,s⟩ := g j
  exact ⟨_,Set.mul_mem_mul h k,r.mul s⟩

lemma pow (h : Supplied x U p) (m : ℕ) : Supplied (x^m) (U^m) <| p*m := by
  induction m with
  | zero =>
    simp
    exact of_mem rfl
  | succ m ih => simpa  [pow_succ,mul_add] using ih.mul h

lemma map (h : Supplied x U p) (f : S → S') : Supplied (Obj.map f x) (Obj.map f '' U) p :=
  let ⟨r,e,I,i,n,b,t,d,g⟩ := h
  ⟨_,congrArg (Obj.map f) e,I,i,n,b,t,d,fun j =>
    let ⟨_,m,z⟩ := g j; ⟨_,⟨_,m,rfl⟩,z.map f⟩⟩

lemma res (h : Supplied x U p) (z : x.Res y) : Supplied y U p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  rw [Obj.res_obj, Layout.res_iff] at z
  obtain ⟨a,ha,e⟩ := z
  use s, rfl, I, inferInstance, inferInstance, b, fun j i => ∑ k, t j k * a (k,i)
  constructor
  intro 
  simp only [e,d,Finset.sum_mul]
  rw [Finset.sum_comm]
  intro j
  obtain ⟨_,h,z⟩ := g j
  exact ⟨_,h,z.trans <| Obj.res_obj.mpr <| Layout.res_kernel _ ha⟩

lemma single (h : Supplied x (V^m) p) (hm : 0 < m) : Single (Packets V) m x p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  apply Single.mono (Single.of_sum r.lay r.val t (fun _ => 1) (by simpa )
      fun j => Single.atom  (g j) hm) Set.Subset.rfl
  simpa 

lemma overhead (x : Obj K S) : ∃ R , 0 ≤ R ∧ Supplied x 1 R := by
  by_cases z : x = 0
  subst x
  use 0
  constructor
  rfl
  exact (of_mem <| show 1 ∈ 1 from rfl).res <| .zero _
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  have : Nonempty r.X := let .intro i _ := Raw.exists_ne z; .intro i
  use bits r.X, bits_nonneg _, r, rfl, r.X, inferInstance, inferInstance, le_rfl, fun j i => r.val j
    * if i = j then 1 else 0
  constructor
  simp
  exact fun j => ⟨1,rfl,Obj.Res.pure one_ne_zero
          <| (r.lay.pure_const _).mul
            <| Layout.pure_eq  r.lay.local_id fun _ _ _ _ => r.lay.refl ..⟩
end Supplied

lemma tx_of_exact {x } (l : Live V)
    (h : ∀ ε , 0 < ε → ∃ n : ℕ, 0 < n ∧ Supplied (x^n) (V^n) (ε*n)) : AsymptoticOrder {x} V := by
  intro T _ _ f m
  rw [Set.image_singleton,Set.singleton_pow]
  rintro _ rfl s z r
  by_cases hz : z = 0
  exact hz ▸ AsymptoticSpan.zero _
  rw [buy_iff]
  apply rate_of_exact ((Live.singleton <| left_ne_zero_of_mul <| r.ne hz).mul
    <| (l.map f).pow m).complete one_pos
  intro ε he
  obtain ⟨n,hn,a⟩ := h (ε/(m+1)) <| by positivity
  have b := (a.map f).pow m
  rw [Set.image_pow,map_pow,pow_right_comm ..,pow_right_comm _ n m] at b
  have c := (Supplied.of_mem <| Set.pow_mem_pow (n := n) <| show s ∈ {s} from rfl).mul b
  rw [← mul_pow, ← mul_pow,zero_add] at c
  use n, hn
  rw [one_mul]
  apply ((c.res <| r.pow n).single hn).mono Set.Subset.rfl
  rw [mul_right_comm]
  have : ε / (m+1) * m ≤ ε
  field_simp
  linarith
  gcongr

/-! ### Clearing a catalyst -/

/-- Purchase test with α overhead per slot for dropping a catalyst,
implemented by a bounded supply count. -/
lemma AsymptoticOrder.of_iterates {g } (l : Live V) (h : ∀ d , 0 < d → ∃ j : ℕ, 0 < j ∧
      AsymptoticOrder (U ^ (d*j)) (V ^ (d*j) * {g}^j)) :
    AsymptoticOrder U V := by
  intro T _ _ f m x hx s z r
  by_cases hz : z = 0
  exact hz ▸ AsymptoticSpan.zero _
  let W  := {s} * (Obj.map f '' V)^m
  let g' := Obj.map f g
  obtain ⟨R,_,hr⟩ := Supplied.overhead g'
  rw [buy_iff]
  apply rate_splice ((Live.singleton <| left_ne_zero_of_mul <| r.ne hz).mul <| (l.map f).pow
    m).complete one_pos
  intro c hc ε he
  obtain ⟨d,hd,bd⟩ : ∃ d : ℕ, 0 < d ∧ R*m ≤ ε*d
  obtain ⟨d,g⟩ := exists_nat_gt <| max 0 <| R*m/ε
  rw [max_lt_iff,div_lt_iff₀ he,mul_comm _ ε] at g
  use d
  constructor
  exact_mod_cast g.1
  exact g.2.le
  obtain ⟨j,hj,t⟩ := h d hd
  let k := d*j
  have hk  := Nat.mul_pos hd hj
  obtain ⟨D,fd,sd,t⟩ := (by
    specialize t T f m
    rw [Set.image_pow,Set.image_mul,Set.image_pow,Set.image_pow,Set.image_singleton,
      mul_pow,pow_right_comm ..,pow_right_comm _ _ m] at t
    rw [mul_pow,Set.singleton_pow,pow_mul _ j, mul_assoc]
    apply t _ <| Set.pow_mem_pow hx
    rw [← mul_pow]; exact r.pow _ : AsymptoticSpan (z^k) <| W^k * {g'}^(j*m)) _ (ε*k) <| by
      positivity
  use k, hk, pad k D, fd.image _
  constructor
  rintro n y ⟨⟨i,v⟩,hv,e⟩ hn
  obtain ⟨e1,e2⟩ := Prod.mk.inj e
  dsimp  at  e2
  subst n v
  obtain ⟨u,hu,ru⟩ := sd hv
  rw [mul_pow, ← pow_mul, ← pow_mul, Set.singleton_pow] at hu
  obtain ⟨x,hx,_,rfl,rfl⟩ := hu
  have b := ((Supplied.of_mem hx).mul <| hr.pow _).res ru
  simp at b
  refine Single.rate <| (b.single hn).mono Set.Subset.rfl ?_
  unfold k
  push_cast
  calc
    _ = R*m * j * i := by ring
    _ ≤ ε*d * j * i := by gcongr
    _ = _ := by ring
  filter_upwards [t] with n tn
  rw [one_mul,pow_mul]
  apply tn.mono <| words_pad hk
  rw [Nat.cast_mul,mul_assoc]
  rw [mul_assoc,← Nat.cast_mul]
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
