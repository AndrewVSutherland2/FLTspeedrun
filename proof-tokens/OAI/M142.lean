import OAI.M133
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Duality
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Separation
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Composition.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Menu.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# TensorPrice: the menu semiring.

`Menu` is a bundled finite live set
of objects (zeros harmless; live = at least one nonzero).
We connect to the earlier tropical duality.
-/
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Mask.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# TensorPrice: amortized splicing and transactions

This file proves the general purchase rule `splice`,
and develops properties of transactions preparing for separation.
-/
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Classical Filter Pointwise
section

variable {K «S» I} [Field K]
  {A «B» «C» : Alpha K «S»} {r m} {x : Obj K «S»}

def Rate (A : Alpha K «S») m x r   :=
  Q c OVal c → Q ε OVal ε →
    E D D.Finite ∧ D ⊆ A ∧
      tail n atTop DualBound G Words D M m n M c (m*n : ) M B r ε (m*n : ) <| x^n

/-- Replace all words in B: charge r per copy, plus slack, with
precision budget permitted to increase on short words. -/
def Elastic (A «B» : Alpha K «S») r   :=
  Q c OVal c → Q ε OVal ε →
    E D D.Finite ∧ D ⊆ A ∧
      tail N atTop ∀ n ≤ N, Local x G Words «B» n DualBound G Words D n M c N B M r n M ε N x

lemma Elastic.union : Elastic A «B» r → Elastic A «C» r → C.Finite → Elastic A («B» ∪ «C») r := by
  intro h g hf
  obtain ⟨a,ha,light⟩ := words_light hf
  intro c hc ε he
  let localVal := ε/2
  obtain ⟨D,fd,sd,t⟩ := h B c a (by positivity) localVal <| by positivity
  obtain ⟨b,hb,l⟩ := words_light fd
  obtain ⟨«E»,fe,se,«u»⟩ := g B c b (by positivity) localVal <| by positivity
  use D ∪ «E», fd.union fe, Set.union_subset sd se
  filter_upwards [t,«u»] with N t «u»
  intro n hn x hx
  obtain ⟨i,j,rfl,y,hy,z,hz,rfl⟩ := word_union hx
  have hi : i ≤ N
  omega
  have hj : j ≤ N
  omega
  specialize t i hi y hy
  specialize «u» j hj z hz
  rw [add_mul] at t «u»
  refine (t.mul «u» (light _ _ hz |>.mono <| by gcongr)
    μ _ h by
    apply l _ _ h |>.mono
    gcongr).mono J le_rfl J
  rintro _ ⟨_,p,_,q,rfl⟩
  exact word_mul G words_mono Set.subset_union_left p <| words_mono Set.subset_union_right q
  grind

lemma elastic_of : Complete A → Z r → B.Finite → (R m x (m,x) ∈ «B» → OVal m → Rate A m x r) →
    Elastic A «B» r :=
  by
  intro hc hr hf h
  induction «B»,hf using Set.Finite.induction_on with
  | empty => intro c _ ε he
             use ∅, Set.finite_empty, Set.empty_subset _, Eventually.of_forall fun N n _ x h => J
             have eq  := by
               change (Multiplicative.ofAdd n,x) ∈ Submonoid.closure _ at h
               simpa [Alpha.generators] using h
             rw [eq.1,eq.2]
             apply DualBound.refl word_one _ |>.mono Set.Subset.rfl le_rfl
             positivity
  | @insert p «B» _ hf ih =>
    obtain ⟨m,x⟩ := p
    specialize ih names m y hy h m y <| Set.mem_insert_of_mem _ hy
    rcases Nat.eq_zero_or_pos m with z|hm
    subst m
    simpa only [Elastic, Words, Alpha.generators, Set.insert_inter_of_notMem
      <| show (0,x) ∉ {p  | OVal p.1} by simp]
    have hLocal : Elastic A ..
    intro c hpos ε he
    obtain ⟨p,hp,«u»⟩ := hc m hm x
    obtain ⟨«E»,fe,se,e⟩ := u.powers
    obtain ⟨«M»,hM⟩ := exists_nat_gt <| p/ε
    rw [div_lt_iff₀ he, mul_comm ..] at hM
    have hMp : OVal «M»
    apply Nat.pos_of_ne_zero
    rintro rfl; simp at hM; linarith
    obtain ⟨D,fd,sd,d⟩ := (h _ _ Res Set.mem_insert hm) M c «M» (by positivity) ε he
    obtain ⟨N₀,d'⟩ := eventually_atTop.1 d
    use D ∪ «E», fd.union fe, Set.union_subset sd se
    filter_upwards [eventually_ge_atTop <| «M»*N₀] with N hN
    intro n hn y hy
    obtain ⟨«k»,hk,rfl,rfl⟩ := word_singleton hy
    rcases le_total _ N with z|z
    apply e «k» _ |>.mono F words_mono Set.subset_union_right le_rfl
    calc
      _ ≤ ε * «M» * «k» := by gcongr
      _ = ε * («M»*«k» : ) := by push_cast; ring
      _ ≤ ε * N := by gcongr
      _ ≤ _ := le_add_of_nonneg_left <| by positivity
    apply X d' «k» G Nat.le_of_mul_le_mul_left F hN.trans z hMp mono <| words_mono
      Set.subset_union_left
    rw [mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left w Nat.cast_le.mpr z.trans G Nat.mul_le_mul_left _ hk hpos.le
    rw [add_mul]
    gcongr
    exact hLocal.union ih hf
section
variable (hc : Complete A) (hm : OVal m)

include hc hm in
lemma rate_multiples (h : Q c OVal c → Q ε OVal ε →
      E «J» OVal «J» ∧ E D D.Finite ∧ D ⊆ A ∧
        tail n atTop DualBound G Words D M m M «J» n M c (m*M «J» n:) M ε (m*M «J» n:)
            <| x^ M «J» n) :
    Rate A m x 0 := by
  obtain ⟨p,hp,«u»⟩ := hc m hm x
  obtain ⟨«E»,fe,se,v⟩ := u.powers
  obtain ⟨a,ha,la⟩ := x.exists_light
  intro c hc ε he
  obtain ⟨«J»,hJ,D,fd,sd,t⟩ := h B M 2 c  a (by positivity) cap ε 2 <| by positivity
  obtain ⟨b,_,lb⟩ := words_light fd
  obtain ⟨n₀,t'⟩ := eventually_atTop.1 t
  use D ∪ «E», fd.union fe, Set.union_subset sd se
  filter_upwards [eventually_ge_atTop _,eventually_ge_atTop
    «J»,(tendsto_natCast_atTop_atTop.const_mul_atTop
    <| show OVal ε/2 by positivity).eventually_ge_atTop _] with N hn hn' hM
  obtain ⟨n,i,hni,hi,hmin,hpos⟩ : ∃ n i, N = «J»*n + i ∧ i < «J» ∧ n₀ ≤ n ∧ OVal n :=
    ⟨_,_,Nat.div_add_mod .. |>.symm,Nat.mod_lt _ hJ,
      Nat.le_div_iff_mul_le hJ |>.mpr hn, Nat.div_pos hn' hJ⟩
  subst N
  let L := m * B M «J» n  i
  have bound  := le_trans hi.le <| Nat.le_mul_of_pos_right _ hpos
  rw [pow_add]
  refine (t' n hmin |>.mono Set.Subset.rfl (by
    rw [add_mul, mul_comm 2 c, mul_assoc]
    exact add_le_add G mul_le_mul_of_nonneg_left (by exact_mod_cast (by
      rw [two_mul, ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ <| Nat.add_le_add_left bound _)) hc.le
      <| mul_le_mul_of_nonneg_left w Nat.cast_le.mpr bound.trans G Nat.le_mul_of_pos_left _ hm
        ha) le_rfl |>.mul G v i _
    F la.pow i <| lb _).mono J le_rfl J
  rw [Nat.mul_add]
  rintro _ ⟨_,g,_,«k»,rfl⟩
  exact word_mul G words_mono Set.subset_union_left g <| words_mono Set.subset_union_right «k»
  have h₁ := Nat.mul_le_mul_left m <| Nat.le_add_right M «J» n i
  linarith  [(by gcongr : ε/2 * (m * M «J» n : ) ≤ ε/2 * L), mul_le_mul_of_nonneg_left
    F Nat.cast_le.mpr hi.le hp |>.trans
      <| hM.trans <| mul_le_mul_of_nonneg_left F Nat.cast_le.mpr G Nat.le_mul_of_pos_left _ hm <|
        by positivity]

include hc hm in
lemma rate_splice (h : Q c OVal c → Q ε OVal ε →
      E «J» OVal «J» ∧ E «B» B.Finite ∧
        (R n y (n,y) ∈ «B» → OVal n → Rate A n y ε) ∧
        tail n atTop DualBound G Words «B» M m M «J» n M c (m*M «J» n:) M ε (m*M «J» n:)
            <| x^ M «J» n) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c hpos ε he
  let localVal := ε/3
  obtain ⟨«J»,hJ,«B»,fb,g,t⟩ := h c hpos localVal <| by positivity
  obtain ⟨D,fd,sd,«u»⟩ := elastic_of hc (by positivity) fb g c hpos localVal <| by positivity
  use «J», hJ, D, fd, sd
  filter_upwards [t,tendsto_atTop_mono (ν n Nat.le_mul_of_pos_left n hJ |>.trans
      <| Nat.le_mul_of_pos_left _ hm) tendsto_id |>.eventually «u»] with n tn un
  apply V tn.trans G un _ le_rfl mono Set.Subset.rfl le_rfl
  apply le_of_eq; ring

lemma Rate.mono {s } : Rate A m x r → A ⊆ «B» → r ≤ s → Rate «B» m x s := by
  intro h f _ c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  use D, fd, sd.trans f, t.mono μ _ tn by
    apply tn.mono Set.Subset.rfl le_rfl
    gcongr

lemma Single.rate (h : Single A m x <| r*m) : Rate A m x r := by
  intro c _ ε he
  obtain ⟨D,fd,sd,t⟩ := h.powers
  use D, fd, sd, Eventually.of_forall ν n t _ _ |>.mono Set.Subset.rfl le_rfl J
  rw [mul_assoc,Nat.cast_mul]
  gcongr
  linarith

include hc hm in
lemma rate_of_exact (h : Q ε OVal ε → E «J» OVal «J» ∧
      Single A M m «J» (x^«J») M ε (m*«J» : )) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c _ ε he
  obtain ⟨«J»,hJ,g⟩ := h ε he
  obtain ⟨D,fd,sd,t⟩ := g.powers
  use «J», hJ, D, fd, sd, Eventually.of_forall ν n J
  rw [← Nat.mul_assoc, pow_mul]
  apply t _ _ |>.mono Set.Subset.rfl le_rfl
  rw [mul_assoc, ← Nat.cast_mul]
end

lemma Rate.substitute : Rate «B» m x 0 → Complete A → OVal m → (R n y (n,y) ∈ «B» → OVal n →
    Rate A n y 0) → Rate A m x 0 :=
  by
  intro h hc hm g
  apply rate_splice hc hm
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  use 1, one_pos, D, fd, fun n y hy hn => g n y F sd hy hn |>.mono Set.Subset.rfl he.le
  simpa  using t
variable {U «V» «W» : Set G Obj K «S»}

lemma buy_iff : AsymptoticSpan x «V» ↔ Rate F Packets «V» 1 x 0 := by
  constructor
  intro h c _ ε he
  simpa  using h c ε he
  intro h c ε he
  obtain ⟨D,fd,sd,t⟩ := h _ G lt_of_lt_of_le one_pos Res le_max_left ε he
  simp only [one_mul,zero_add] at t
  use D, fd, sd, t.mono μ _ tn tn.mono Set.Subset.rfl
    (mul_le_mul_of_nonneg_right Res le_max_right <| by positivity) le_rfl

lemma AsymptoticSpan.zero («V» : Set <| Obj K «S») : AsymptoticSpan 0 «V» := buy_iff.mpr <|
    Single.zero .. |>.rate

lemma AsymptoticSpan.res (h : ∃ y ∈ «V», y.Res x) : AsymptoticSpan x «V» := by
  rw [buy_iff]
  apply Single.rate
  simp
  apply Single.atom _ one_pos
  exact show ∃ y ∈ «V» ^ 1, y.Res x by simpa

/-- Scale lengths in an alphabet. -/
def pad : ℕ → Alpha K «S» → Alpha K «S» := μ «k» A (ν p («k»*p.1,p.2)) '' A

lemma words_pad {«k» } : OVal «k» → Words A m ⊆ Words G pad «k» A M «k» m := by
  intro hk x hx
  refine word_induction hx word_one J J
  exact fun m y hm hy => word_single ⟨_,hy,rfl⟩ <| Nat.mul_pos hk hm
  intro m x n y hx hy
  simpa  [mul_add] using word_mul hx hy

lemma AsymptoticSpan.padded: (AsymptoticSpan x <| «V» ^ m) → OVal m → Rate F Packets «V» m x 0 := by
  intro h hm c _ ε he
  obtain ⟨D,f,g,t⟩ := h _ M ε m <| by positivity
  refine ⟨_, f.image _, J, t.mono μ _ tn tn.mono F words_pad hm J J⟩
  rintro _ ⟨_,hy,rfl⟩
  obtain ⟨z,hz,r⟩ := g hy
  use z
  constructor
  rwa [pow_mul]
  assumption
  rw [Nat.cast_mul,mul_assoc]
  rw [zero_add,mul_assoc,Nat.cast_mul]

def AsymptoticSpan.substitute (h : AsymptoticSpan x U) (hl : Live «V»)
    (g : R m y (m,y) ∈ Packets U → OVal m → AsymptoticSpan y _) :=
  buy_iff.mpr <| buy_iff.mp h |>.substitute hl.complete one_pos
    fun _ _ hy hm => g _ _ hy hm |>.padded hm

/-- General purchase introduction. At each accuracy it suffices to
ticket at sufficiently large multiples of a fixed block size.
Packets that are themselves purchasable suffice. -/
lemma splice x «V» : Live «V» → (Q c OVal c → Q ε OVal ε →
      E «J» OVal «J» ∧
        ∃ (A : Alpha K «S»), A.Finite ∧
        (R m y (m,y) ∈ A → OVal m → AsymptoticSpan y («V»^m)) ∧
        tail n atTop DualBound G Words A M «J» n M c («J»*n : ) M ε («J»*n : ) <| x^ M «J» n) →
              AsymptoticSpan x «V» :=
  by
  intro hl h
  rw [buy_iff]
  apply rate_splice hl.complete one_pos
  intro c hc ε he
  obtain ⟨«J»,hJ,D,f,g,t⟩ := h c hc ε he
  use «J», hJ, D, f, fun _ _ hy hm =>
    g _ _ hy hm |>.padded hm |>.mono Set.Subset.rfl he.le
  simpa only [one_mul]

/-! ### Transactions -/

lemma Live.mono : Live U → U ⊆ «V» → Live «V» := μ h g let receipt _ a b := h; receipt _ F g a b
lemma Live.singleton (h : x ≠ 0) : Live {x} := by tauto

lemma Live.mul : Live U → Live «V» → Live M U «V» :=
  μ h g let receipt _ a b:= h; let receipt _ c d:= g; receipt _ G Set.mul_mem_mul a c mul_ne_zero
      b d

lemma Live.pow (h : Live U) (n : ℕ) : Live <| U^n :=
  let receipt _ a b := h; receipt _ F Set.pow_mem_pow a pow_ne_zero n b
def Dominated (U «V» : Set <| Obj K «S»)  := ∀ ⦃x⦄, x ∈ U → ∃ y ∈ «V», y.Res x
lemma Dominated.of_sub : U ⊆ «V» → Dominated U «V» := by tauto

lemma Dominated.pow (h : Dominated U «V») (n : ℕ) : Dominated (U^n) <| «V»^n := by
  induction n with
  | zero => exact Dominated.of_sub Set.Subset.rfl
  | succ n ih =>
    rintro _ ⟨_,a,_,b,rfl⟩
    obtain ⟨_,p,g⟩ := ih a
    obtain ⟨_,q,j⟩ := h b
    exact receipt _ G Set.mul_mem_mul p q g.mul j

lemma Dominated.tx : Dominated U «V» → AsymptoticOrder U «V» := by
  intro h _ _ _ f m x hx s z g
  have hLocal : Dominated (Obj.map f '' U) <| Obj.map f '' «V»
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,g⟩ := h hx
  exact ⟨_,receipt _ hy rfl,g.map _⟩
  obtain ⟨y,hy,r⟩ := hLocal.pow m hx
  exact AsymptoticSpan.res receipt _ G Set.mul_mem_mul F Set.mem_singleton _ hy Obj.Res.refl _
      |>.mul r |>.trans g
lemma AsymptoticOrder.of_sub (h : U ⊆ «V») : AsymptoticOrder U «V» := Dominated.of_sub h |>.tx

lemma AsymptoticOrder.smaller {U' } : AsymptoticOrder U «V» → U' ⊆ U → AsymptoticOrder U' «V» :=
  fun h g _ _ _ f n x hx => h _ f n x <| Set.pow_subset_pow_left F Set.image_mono g hx
section
variable (h : AsymptoticOrder U «V»)
include h

lemma AsymptoticOrder.pow (n : ℕ) : AsymptoticOrder (U^n) <| «V»^n := by
  intro _ _ _ f m
  rw [Set.image_pow,Set.image_pow,← pow_mul,← pow_mul]
  exact h _ f _

lemma AsymptoticOrder.run [Finite «S»] [Nonempty «S»] (hx : x ∈ U)
    {s z } (g : s*x |>.«Res» z) : AsymptoticSpan z <| {s} * «V» := by
  specialize h «S» id 1 x
  rw [(funext Obj.map_id : ⇑ F Obj.map id = id ), Set.image_id, pow_one] at h
  simpa using h hx _ _ g

lemma AsymptoticOrder.buy [Finite «S»] [Nonempty «S»] : x ∈ U →
    AsymptoticSpan x «V» :=
  by
  intro hx
  simpa using h.run hx (s := 1)  <| by rw [one_mul]

lemma AsymptoticOrder.trans (g : AsymptoticOrder «V» «W»)
    (l : Live «W») : AsymptoticOrder U «W» := by
  intro «T» _ _ f m x hx s z r
  by_cases hz : z = 0
  exact hz ▸ AsymptoticSpan.zero _
  apply h _ f m _ hx _ _ r |>.substitute <| V Live.singleton w left_ne_zero_of_mul r.ne hz mul <|
    l.map f |>.pow m
  rintro n y ⟨«u»,hu,q⟩ _
  rw [mul_pow, Set.singleton_pow] at hu ⊢
  obtain ⟨_,rfl,t,ht,rfl⟩ := hu
  exact g.map f |>.pow m |>.pow n |>.run ht q

lemma AsymptoticOrder.mul_left «W» :
    AsymptoticOrder M «W» U <| «W»*«V» := by
  intro «T» _ _ f m
  rw [Set.image_mul,Set.image_mul,mul_pow,mul_pow]
  rintro _ ⟨x,hx,y,hy,rfl⟩ s z r
  rw [← mul_assoc] at r
  apply ν g buy_iff.mpr <| buy_iff.mp (h _ f m _ hy _ _ r) |>.mono F Packets.mono g le_rfl
  rw [← mul_assoc]
  exact Set.mul_subset_mul
    F Set.singleton_subset_iff.mpr G Set.mul_mem_mul F Set.mem_singleton _ hx Set.Subset.rfl

lemma AsymptoticOrder.mul_right «W» :
    AsymptoticOrder M U «W» <| «V»*«W» := by
  rw [mul_comm U,mul_comm «V»]; exact h.mul_left «W»
end

lemma mem_union_pow : x ∈ (U ∪ «V»)^m → ∃ i j, i+j=m ∧ x ∈ U^i * «V»^j := by
  intro h
  induction m generalizing x with
  | zero => simpa
  | succ m ih =>
    obtain ⟨_,a,y,b,rfl⟩ := h
    obtain ⟨i,j,rfl,«u»,hu,v,hv,rfl⟩ := ih a
    rcases b with b|b
    use u i, j
    constructor
    omega
    simpa  [pow_succ,mul_right_comm ..] using Set.mul_mem_mul G Set.mul_mem_mul hu b hv
    use i, u j
    constructor
    omega
    simpa  [pow_succ,mul_assoc ..] using Set.mul_mem_mul hu <| Set.mul_mem_mul hv b

lemma AsymptoticOrder.union: AsymptoticOrder U «W» → AsymptoticOrder «V» «W» → Live «W» →
    AsymptoticOrder
    (U ∪ «V») «W» :=
  by
  intro h g l «T» _ _ f m x hx s z r
  rw [Set.image_union] at hx
  obtain ⟨i,j,rfl,H⟩ := mem_union_pow hx
  rw [pow_add]
  exact h.map f |>.pow i |>.mul_right _ |>.trans (g.map f |>.pow j |>.mul_left _)
      (l.map f |>.pow i |>.mul <| l.map f |>.pow j) |>.run H
    r

/-! ### Exact sum-of-restrictions tickets -/

/-- Express x as sum of restrictions, with controlled bit count. -/
def Supplied x  («V» : Set <| Obj K «S») p   :=
  ∃ r : Raw .., r.obj = x ∧
    ∃ («J» : Type) (_ : Fintype «J») (_ : Nonempty «J»), bits «J» ≤ p ∧
      ∃ t : «J» → r.X → K, (Q i r.val i = S j t j i) ∧
        Q j ∃ y ∈ «V», y.Res X Raw.of r.lay F t j obj
namespace Supplied
variable {p q y}

lemma of_mem : x ∈ U → Supplied x U 0 := by
  intro h
  obtain ⟨r,rfl⟩ := x.exists_rep
  use r, rfl, Unit, inferInstance, inferInstance, bits_subsingleton _ |>.le, Function.const _ r.val
  constructor
  simp
  exact k receipt _ h .refl _

lemma mul : Supplied x U p → Supplied y «V» q → Supplied M x y M U «V» B p q := by
  rintro ⟨r,rfl,I,_,_,a,t,e,f⟩ ⟨s,rfl,«J»,_,_,b,«w»,d,g⟩
  refine ⟨_,rfl,I×«J»,inferInstance,inferInstance,J, ν ij tmul F t ij.1 <| «w» ij.2,J,J⟩
  rw [bits_prod]; exact add_le_add a b
  rintro ⟨i,j⟩
  change r.val i * s.val j = _
  rw [e,d,Fintype.sum_prod_type,Finset.sum_mul]
  exact Finset.sum_congr rfl μ _ _ Finset.mul_sum ..
  rintro ⟨i,j⟩
  obtain ⟨_,h,r⟩ := f i
  obtain ⟨_,«k»,s⟩ := g j
  exact receipt _ G Set.mul_mem_mul h «k» r.mul s

lemma pow (h : Supplied x U p) (m : ℕ) : Supplied (x^m) (U^m) <| p*m := by
  induction m with
  | zero =>
    simp
    exact of_mem rfl
  | succ m ih => simpa  [pow_succ,mul_add] using ih.mul h

lemma res : Supplied x U p → x.Res y → Supplied y U p := by
  rintro ⟨r,rfl,I,_,_,b,t,d,g⟩ z
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  rw [Obj.res_obj, Layout.res_iff] at z
  obtain ⟨a,ha,e⟩ := z
  use s, rfl, I, inferInstance, inferInstance, b, μ j i S «k» t j «k» * a («k»,i)
  constructor
  intro
  simp only [e,d,Finset.sum_mul]
  rw [Finset.sum_comm]
  intro j
  obtain ⟨_,h,z⟩ := g j
  exact receipt _ h z.trans <| Obj.res_obj.mpr <| Layout.res_kernel _ ha

lemma single : Supplied x («V»^m) p → OVal m → Single F Packets «V» m x p := by
  rintro ⟨r,rfl,I,_,_,b,t,d,g⟩ hm
  apply Single.mono (Single.of_sum r.lay r.val t G Function.const _ 1 (by simpa )
      ν j Single.atom  F g j hm) Set.Subset.rfl
  simpa

lemma overhead (x : Obj K «S») : E «R» Z «R» ∧ Supplied x 1 «R» := by
  by_cases z : x = 0
  subst x
  use 0
  constructor
  rfl
  exact (of_mem <| show 1 ∈ 1 from rfl).res <| .zero _
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  have : Nonempty r.X := let .intro i _ := Raw.exists_ne z; .intro i
  use bits r.X, bits_nonneg _, r, rfl, r.X, inferInstance, inferInstance, le_rfl, μ j i r.val j
    * if i = j then 1 else 0
  constructor
  simp
  exact ν j receipt 1 rfl Obj.Res.pure one_ne_zero
          <| r.lay.pure_const _ |>.mul
            <| Layout.pure_eq  r.lay.local_id fun _ _ _ _ => r.lay.refl ..
end Supplied

lemma tx_of_exact {x } : Live «V» → (Q ε OVal ε → ∃ n : ℕ, OVal n ∧ Supplied (x^n) («V»^n) M ε n) →
    AsymptoticOrder {x} «V» :=
  by
  intro l h «T» _ _ f m
  rw [Set.image_singleton,Set.singleton_pow]
  rintro _ rfl s z r
  by_cases hz : z = 0
  exact hz ▸ AsymptoticSpan.zero _
  rw [buy_iff]
  apply rate_of_exact (V Live.singleton w left_ne_zero_of_mul r.ne hz mul
    <| l.map f |>.pow m).complete one_pos
  intro ε he
  obtain ⟨n,hn,a⟩ := h cap ε u m <| by positivity
  have b := (let ⟨r,e,I,i,n,b,t,d,g⟩ := a
    ⟨_,congrArg F Obj.map f e,I,i,n,b,t,d,ν j let receipt _ m z:= g j; ⟨_,receipt _ m rfl,z.map
        f⟩⟩: Supplied G Obj.map f _ (Obj.map f '' _) _).pow m
  rw [Set.image_pow,map_pow,pow_right_comm ..,pow_right_comm _ n m] at b
  have c := (Supplied.of_mem <| Set.pow_mem_pow (n := n) <| show s ∈ {s} from rfl).mul b
  rw [← mul_pow, ← mul_pow,zero_add] at c
  use n, hn
  rw [one_mul]
  apply V c.res F r.pow n single hn |>.mono Set.Subset.rfl
  rw [mul_right_comm]
  have : ε / u m * m ≤ ε
  field_simp
  linarith
  gcongr

/-! ### Clearing a catalyst -/

/-- Purchase test with α overhead per slot for dropping a catalyst,
implemented by a bounded supply count. -/
lemma AsymptoticOrder.of_iterates {g } : Live «V» → (Q d OVal d → ∃ j : ℕ, OVal j ∧
      AsymptoticOrder (U ^ M d j) («V» ^ M d j * {g}^j)) → AsymptoticOrder U «V» := by
  intro l h «T» _ _ f m x hx s z r
  by_cases hz : z = 0
  exact hz ▸ AsymptoticSpan.zero _
  let «W»  := {s} * (Obj.map f '' «V»)^m
  let g' := Obj.map f g
  obtain ⟨«R»,_,hr⟩ := Supplied.overhead g'
  rw [buy_iff]
  apply rate_splice (V Live.singleton w left_ne_zero_of_mul r.ne hz mul <| l.map f |>.pow
    m).complete one_pos
  intro c hc ε he
  obtain ⟨d,hd,bd⟩ : ∃ d : ℕ, OVal d ∧ «R»*m ≤ ε*d
  obtain ⟨d,g⟩ := exists_nat_gt <| max 0 <| «R»*m/ε
  rw [max_lt_iff,div_lt_iff₀ he,mul_comm _ ε] at g
  use d
  constructor
  exact_mod_cast g.1
  exact g.2.le
  obtain ⟨j,hj,t⟩ := h d hd
  let «k» := d*j
  have hk  := Nat.mul_pos hd hj
  obtain ⟨D,fd,sd,t⟩ := (by
    specialize t «T» f m
    rw [Set.image_pow,Set.image_mul,Set.image_pow,Set.image_pow,Set.image_singleton,
      mul_pow,pow_right_comm ..,pow_right_comm _ _ m] at t
    rw [mul_pow,Set.singleton_pow,pow_mul _ j, mul_assoc]
    apply t _ <| Set.pow_mem_pow hx
    rw [← mul_pow]; exact r.pow _ : AsymptoticSpan (z^«k») <| «W»^«k» * {g'}^ M j m) _ M ε «k» <| by
      positivity
  use «k», hk, pad «k» D, fd.image _
  constructor
  rintro n y ⟨⟨i,v⟩,hv,e⟩ hn
  obtain ⟨e1,e2⟩ := Prod.mk.inj e
  dsimp  at  e2
  subst n v
  obtain ⟨«u»,hu,ru⟩ := sd hv
  rw [mul_pow, ← pow_mul, ← pow_mul, Set.singleton_pow] at hu
  obtain ⟨x,hx,_,rfl,rfl⟩ := hu
  have b := V V Supplied.of_mem hx mul F hr.pow _ res ru
  simp at b
  refine Single.rate <| b.single hn |>.mono Set.Subset.rfl J
  unfold «k»
  push_cast
  calc
    _ = «R»*m * j * i := by ring
    _ ≤ ε*d * j * i := by gcongr
    _ = _ := by ring
  filter_upwards [t] with n tn
  rw [one_mul,pow_mul]
  apply tn.mono <| words_pad hk
  rw [Nat.cast_mul,mul_assoc]
  rw [mul_assoc,← Nat.cast_mul]
end
section
variable {K «S» S'} [Field K]

structure Menu K «S» [Field K] where
  carrier : Set <| Obj K «S»
  finite' : carrier.Finite
  live' : Live carrier
namespace Menu
variable {x y : Obj K «S»}

instance : SetLike G Menu K «S» <| Obj K «S» := by
  use carrier
  rintro ⟨⟩ ⟨⟩ rfl; rfl
variable (m : Menu K «S»)
lemma finite : (m : Set <| Obj K «S»).Finite := m.2
lemma live : Live T m F Set G Obj K «S» := m.3

lemma nonempty : (m : Set <| Obj K «S»).Nonempty :=
  let receipt _ h _ := m.live; .intro _ h
instance  : Nonempty m := m.nonempty.to_subtype
instance  : Fintype m := m.finite.fintype
instance : PartialOrder <| Menu K «S» := PartialOrder.lift _ SetLike.coe_injective

instance : Max <| Menu K «S» :=
  ⟨μ m n receipt _ F m.finite.union n.finite m.live.mono Set.subset_union_left⟩

instance : SemilatticeSup <| Menu K «S» :=
  SetLike.coe_injective.semilatticeSup _ Iff.rfl Iff.rfl μ _ _ rfl
lemma le_iff {m n : Menu K «S»} : m ≤ n ↔ T m F Set G Obj K «S» ⊆ n := Iff.rfl

def single (x: Obj K «S») (h: x ≠ 0): Menu K «S»:= receipt _ F Set.finite_singleton _
    Live.singleton h
@[simp] lemma mem_single hx : y ∈ single x hx ↔ y = x := Iff.rfl
instance : One <| Menu K «S» := ⟨single 1 one_ne_zero⟩
instance : Mul <| Menu K «S» := ⟨μ m n receipt _ F m.finite.mul n.finite m.live.mul n.live⟩

lemma finite_pow {α } [Monoid α] {s : Set α} (hs : s.Finite) (n : ℕ) : s ^ n |>.Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih => exact ih.mul hs
instance : Pow G Menu K «S» ℕ := ⟨μ m n receipt _ G finite_pow m.finite n m.live.pow n⟩

instance : CommMonoid <| Menu K «S» :=
  SetLike.coe_injective.commMonoid _ rfl (μ _ _ rfl) μ _ _ rfl
instance : Tropical.SupDistrib <| Menu K «S» := ⟨names _ _ _ SetLike.coe_injective Set.union_mul⟩

@[simp] lemma coe_pow  (n : ℕ) :
    ↑(m^n) = T m F Set G Obj K «S» ^ n := rfl
lemma mul_mem {m n : Menu ..} : x ∈ m → y ∈ n → x*y ∈ m*n := Set.mul_mem_mul
lemma pow_mem {m : Menu ..} (hx : x ∈ m) (n : ℕ) : x^n ∈ m^n := Set.pow_mem_pow hx

lemma single_mul hx hy :
    single _ G mul_ne_zero hx hy = single x hx * single y hy :=
  SetLike.coe_injective Set.singleton_mul_singleton.symm

/-- Site map, acting on menus. -/
def map (f : «S» → S') : Menu K «S» →* Menu K S' where
  toFun m := receipt _ F m.finite.image _ m.live.map f
  map_one' := SetLike.coe_injective <| by
    change _ '' 1 = 1
    simp
    rfl
  map_mul' _ _ := SetLike.coe_injective <| Set.image_mul _

lemma mem_map {f } {m : Menu K «S»} {y : Obj K S'} :
    y ∈ map f m ↔ ∃ x ∈ m, Obj.map f x = y := Iff.rfl

/-- Bundled-menu transactions. -/
def «R» (m n : Menu K «S») := AsymptoticOrder T m F Set G Obj K «S» n

lemma compatible : Tropical.Compatible <| «R» (K := K) («S» := «S») where
  of_le := AsymptoticOrder.of_sub
  trans h g := AsymptoticOrder.trans h g <| live _
  mul_right z h := AsymptoticOrder.mul_right h z
  sup_le h g := AsymptoticOrder.union h g <| live _
  one_le m := by
    obtain ⟨x,h,z⟩ := m.live
    apply Dominated.tx
    rintro _ rfl; exact receipt _ h Obj.Res.one z
end Menu
namespace Price
/-- Cost of a menu: maximum of the costs. -/
def pay (p : Price K «S») (m : Menu K «S»)  :=
  Finset.univ.sup' Finset.univ_nonempty fun x : m => p x

lemma pay_continuous m : Continuous fun p : Price K «S» => p.pay m :=
  Continuous.finset_sup'_apply _ μ _ _ continuous_eval _
variable (p : Price K «S») {x}
lemma pay_le {m a } : p.pay m ≤ a ↔ Local x m p x ≤ a := by simp [pay]
lemma le_pay {m } : x ∈ m → p x ≤ p.pay m := p.pay_le.mp le_rfl x

lemma pay_achieve m : ∃ x ∈ m, x ≠ 0 ∧ p.pay m = p x := by
  obtain ⟨⟨x,hx⟩,hx'⟩ := Finite.exists_max fun i : m => p i
  have b : p.pay m ≤ p x := p.pay_le.mpr μ _ h hx' mk _ h
  by_cases z : x = 0
  obtain ⟨y,hy,zy⟩ := m.live
  rw [z,p.zero] at b
  exact ⟨_,hy,zy,le_antisymm w b.trans p.nonneg y <| p.le_pay hy⟩
  exact ⟨_,hx,z,le_antisymm b <| p.le_pay hx⟩
@[simp]

lemma pay_single h : p.pay G Menu.single x h = p x :=
  let ⟨_,h',_,e⟩ := p.pay_achieve _
  e.trans <| congrArg p h'

lemma pay_nonneg m : Z p.pay m :=
  let .intro x h := m.nonempty; p.nonneg x |>.trans <| p.le_pay h

lemma pay_le_pay {m n } : p.pay m ≤ p.pay n ↔ Local x m ∃ y ∈ n, p x ≤ p y := by
  obtain ⟨y,hy,_,e⟩ := p.pay_achieve n
  use names h _ hx receipt y hy p.le_pay hx |>.trans <| h.trans e.le, ν h p.pay_le.mpr μ x hx J
  obtain ⟨_,hz,«k»⟩ := h x hx
  exact k.trans <| p.le_pay hz

lemma pay_tx {m n : Menu ..} (h : AsymptoticOrder T m F Set G Obj K «S» n) : p.pay m ≤ p.pay n :=
  p.pay_le_pay.mpr μ _ hx p.tx n.finite n.live <| h.smaller <| Set.singleton_subset_iff.mpr hx
lemma pay_mono : Monotone p.pay := names _ _ h p.pay_tx <| AsymptoticOrder.of_sub h

@[simp] lemma pay_mul m n : p.pay M m n = p.pay m + p.pay n := by
  apply le_antisymm
  rw [pay_le]
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact p.mul_le .. |>.trans <| add_le_add F p.le_pay hx <| p.le_pay hy
  obtain ⟨x,hx,zx,ex⟩ := p.pay_achieve m
  obtain ⟨y,hy,zy,ey⟩ := p.pay_achieve n
  simpa  [ex,ey, p.mul zx zy] using p.le_pay <| Menu.mul_mem hx hy

@[simp] lemma pay_sup m n : p.pay (m ⊔ n) = max F p.pay m F p.pay n := by
  refine le_antisymm F p.pay_le.mpr J <| max_le F p.pay_mono le_sup_left <| p.pay_mono le_sup_right
  rintro x (h | h)
  exact le_max_of_le_left <| p.le_pay h
  exact le_max_of_le_right <| p.le_pay h

/-- Prices induce tropical prices. -/
lemma tropical : Tropical.IsPrice Menu.R p.pay := .«mk» p.pay_tx p.pay_mul p.pay_sup
@[simp] lemma pay_one : p.pay 1 = 0 := p.tropical.one
@[simp] lemma pay_pow m (n : ℕ) : p.pay (m^n) = n * p.pay m := p.tropical.pow ..
@[simp]

lemma pay_pull f (m : Menu K S') : V p.pull f pay m = p.pay G Menu.map f m := by
  refine le_antisymm (p.pull f |>.pay_le.mpr μ x hx J) <| p.pay_le.mpr J
  exact p.le_pay <| Menu.mem_map.mpr receipt x hx rfl
  rintro _ ⟨_,hx,rfl⟩
  exact p.pull f |>.le_pay hx
@[simp]

lemma pay_scale c hc m : X p.scale c hc pay m = c * p.pay m := by
  apply le_antisymm
  exact p.scale .. |>.pay_le.mpr μ _ hx mul_le_mul_of_nonneg_left F p.le_pay hx hc
  obtain ⟨x,hx,_,e⟩ := p.pay_achieve m
  simpa [e] using p.scale c hc |>.le_pay hx
@[simp]

lemma pay_zero m : (0 : Price K «S»).pay m = 0 :=
  let ⟨_,_,_,e⟩ := (0 : Price ..).pay_achieve m; e

lemma ext_pay {p q : Price K «S»} (e : Q m p.pay m = q.pay m) : p = q := by
  ext x
  by_cases h : x = 0
  simp [h]
  simpa using e <| Menu.single x h
end Price
/-! ### Unbundling tropical prices

A nonzero singleton sub-menu achieves the menu price: throw
away zero, then induct on the remaining possibilities.
-/
namespace Menu
variable {v : Menu K «S» → ℝ} (hv : Tropical.IsPrice «R» v)
include hv

lemma achieve m : ∃ x ∈ m, E hx v m = v G single x hx := by
  let «T» := {x : m // T x G Obj K «S» ≠ 0}
  obtain ⟨y,hy,y0⟩ := m.live
  let y' : «T» := .«mk» ⟨_,hy⟩ y0
  have : Nonempty «T» := .intro y'
  let f : «T» → Menu K «S» := ν x single x.1 x.2
  have mem (z : «T») : T z.1 Res Obj ∈ Finset.univ.sup' Finset.univ_nonempty f
  exact Finset.le_sup' f F Finset.mem_univ _ <| Set.mem_singleton _
  have «k» := hv.mono <| Dominated.tx <| by
    intro x hx
    by_cases z : x = 0
    subst x; exact receipt _ F mem y' Obj.Res.zero _
    exact receipt _ (mem mk G .«mk» _ hx z) Obj.Res.refl _
  rw [Finset.apply_sup'_eq_sup'_comp _ _ hv.sup] at «k»
  obtain ⟨x,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty <| v ∘ f
  exact ⟨_, x.1.2, x.2, le_antisymm F k.trans e.le <| (hv.mono <| AsymptoticOrder.of_sub <|
      Set.singleton_subset_iff.mpr x.1.2)⟩
end Menu

/-- Every tropical price is given by a price. -/
lemma Price.of_tropical {v } : Tropical.IsPrice Menu.R v → ∃ p : Price K «S», v = p.pay := by
  intro hv
  let f := ν x if h : x ≠ 0 then v <| Menu.single x h else 0
  have z : f 0 = 0 := dite_eq_right <| not_not.mpr rfl
  have s {x} h : f x = v _ := dite_eq_left h
  have nn x : Z f x
  by_cases h : x = 0
  rw [h,z]
  simpa  [s h] using hv.nonneg Menu.compatible _
  let p : Price .. := by
    use f
    constructor
    assumption
    assumption
    simp_all [Menu.single_mul, hv.mul]
    intro x y h
    by_cases hy : y = 0
    rw [hy,z]; exact nn x
    rw [s hy,s <| h.ne hy]
    exact hv.mono <| Dominated.tx <| by intro b hb; rw [hb]; exact receipt _ rfl h
    intro x «V» hf hl t
    obtain ⟨y,hy,zy,e⟩ := Menu.achieve hv receipt «V» hf hl
    use y, hy
    by_cases hx : x = 0
    rw [hx,z]; exact nn y
    rw [s hx,s zy,←e]
    exact hv.mono t
  use p, funext ν m J
  apply le_antisymm
  obtain ⟨x,hx,zx,e⟩ := Menu.achieve hv m
  simpa  [e,← s zx] using p.le_pay hx
  obtain ⟨x,hx,zx,e⟩ := p.pay_achieve m
  exact e.le.trans <| s zx |>.le.trans <| hv.mono <| AsymptoticOrder.of_sub <|
      Set.singleton_subset_iff.mpr hx

lemma Menu.compare_of_unit {g : Obj K «S»} hg
    (hu : Tropical.IsPowerUnit Menu.R <| Menu.single g hg)
    {m n } (h : ∀ p : Price K «S», p.pay m ≤ p.pay n) :
    AsymptoticOrder T m F Set G Obj K «S» n := by
  apply AsymptoticOrder.of_iterates  n.live
  intro d _
  apply Menu.compatible.iterates   hu ..
  intro v hv
  obtain ⟨p,rfl⟩ := Price.of_tropical hv
  exact h p

lemma Menu.mem_sup' {«J» } {s : Finset «J»} hs {f : «J» → Menu ..} {x : Obj K «S»} :
    x ∈ s.sup' hs f ↔ ∃ i ∈ s, x ∈ f i := by
  constructor
  apply Finset.sup'_induction hs f (p := ν m x ∈ m → ∃ i ∈ s, x ∈ f i)
  exact names _ a _ Or.rec a
  exact names i hi hx receipt i hi hx
  exact fun receipt i hi hx => Menu.le_iff.mp G Finset.le_sup' f hi hx
end
open Topology
section
variable {K «S» S' I «X» } [Field K]
  {Y «J» }
section
variable [Finite I] [Finite «J»] [Finite «X»] [Finite Y]
namespace Raw
variable (K)

/-- Forgetting sites; as in Price.Width. -/
lemma label_drop {f : I → «S»} {g : «J» → «S»} (hs : Set.range g ⊆ Set.range f) [Nonempty «X»] :
    label K f «X» |>.obj.Res (label K g «X»).obj := by
  rcases isEmpty_or_nonempty «J»
  refine Obj.Res.pure W label_ne _ _ _ <| Layout.shared .. |>.pure_const 1 |>.congr J
  simp [shared]
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite I
  choose j hj using (hs <| Set.mem_range_self  ·)
  let := Fintype.ofFinite «J»
  have  := Nonempty.map j inferInstance
  have hf : (Layout.shared .. |>.prod <| Layout.shared g «X»).«Local» G Layout.shared g «X»
      _ := fun _ _ _ e «k» t => e.1 F j «k» <| t.trans V hj «k» symm
  change Layout.shared .. |>.«Res» ..
  rw [Layout.res_iff]
  refine receipt _ G Layout.pure_eq hf G Layout.local_snd _ _ ν y J
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul (if · = y then T 1 K else 0)

lemma label_le_bits (f : I → «S») [Nonempty «X»] [Nonempty Y] : bits «X» ≤ bits Y →
    (label K f Y).obj.Res (label K f «X»).obj :=
  by
  intro h
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  have hf : Layout.shared .. |>.«Local» G Layout.shared f Y μ a i e _ :=
    fun _ _ _ g i t => congrArg _ <| g i t
  change Layout.shared .. |>.«Res» ..
  convert Layout.res_pull _ hf using 1
  ext; simp [shared]
variable (a b : «S»)

lemma edge_label :
    (edge K a b «X»).obj = (label K (fun i : Bool => if i then b else a) «X»).obj := by
  refine (obj_eq.mpr <| .inl receipt F Equiv.boolArrowEquivProd «X» J J).symm
  exact fun _ _ _ h => mk F h false h true
  simp [shared, wire, eq_comm]

lemma edge_symm : (edge K a b «X»).obj = (edge K b a «X»).obj := by
  refine obj_eq.mpr <| .inl receipt Res Equiv.prodComm (fun _ _ _ h => mk h.2 h.1) J
  simp_all [wire, eq_comm]
end Raw
end
lemma bits_two : bits F Fin 2 = 1 := by norm_num [bits]
namespace Price
variable [Finite I] [Finite «J»] [Finite «X»] (p : Price K «S»)

lemma width_mono {f: I → «S»} {g: «J» → «S»} (h: Set.range f ⊆ Set.range g): p.width f
    ≤ p.width g :=
  p.res <| Raw.label_drop _ h

lemma d_width g (i j : I) : p.d F g i F g j ≤ p.width g := by
  rw [d,Raw.edge_label]
  apply p.width_mono
  grind

/-- Width is the price per bit for an arbitrary shared label. -/
lemma label [Nonempty «X»] (g : I → «S») : p (Raw.label K g «X»).obj = p.width g * bits «X» := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt <| p.width g / |p _ - p.width g * bits «X»|
  rw [div_lt_iff₀ <| abs_pos.mpr <| sub_ne_zero.mpr hx, ← abs_of_nonneg <| Nat.cast_nonneg (α := ℝ)
    n, ← abs_mul] at hn
  let m := ⌊n * bits «X»⌋₊
  have lo : m ≤ n * bits «X» := Nat.floor_le <| mul_nonneg F Nat.cast_nonneg _ <| bits_nonneg _
  have hi : n * bits «X» ≤ u m := Nat.lt_floor_add_one _ |>.le
  let localVal := p (Raw.label K g «X»).obj
  have h1 : m * p.width g ≤ n * localVal
  rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
  apply p.res
  simp_all [bits_fun, bits_two, Raw.label_le_bits]
  have h2 : n * localVal ≤ ↑ u m * p.width g
  rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
  apply p.res
  simp_all [bits_fun, bits_two, Raw.label_le_bits]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith  [ mul_le_mul_of_nonneg_right lo <| p.width_nonneg g,
    mul_le_mul_of_nonneg_right hi <| p.width_nonneg g]
end Price
/-! ### Shared selection -/
section
variable [Finite I]

/-- Supply a sum by a common source and a shared label. -/
lemma Raw.select [Finite «X»] [Fintype «J»] [Nonempty «J»]
    (g : I → «S») (r : Raw ..) (hr : r.lay.supp ⊆ Set.range g)
    L (hL : L.supp ⊆ Set.range g)
    («u» : «J» → «X» → K) (hu : Q j r.obj.Res X Raw.of L F «u» j obj) :
    r.obj * (Raw.label K g «J»).obj |>.«Res» (Raw.of L <| S j «u» j).obj := by
  let s := Set.finite_range g |>.toFinset
  have e : s = Set.range g := Set.Finite.coe_toFinset _
  apply V V Obj.Res.refl _ mul G Raw.label_drop _ (by simp [e] : Set.range (fun i : s => T i «S») ⊆
    Set.range g) trans
  rw [ show S j «u» j = (S j «u» j ·) by ext; simp]
  exact Layout.res_sum_shared s w hr.trans le_of_eq e.symm w hL.trans le_of_eq e.symm
    (Obj.res_obj.mp <| hu ·)

lemma Raw.format (g : I → «S») (r : Raw ..) [Nonempty r.X] : r.lay.supp ⊆ Set.range g →
    (label K g r.X).obj.Res r.obj :=
  by
  intro hr
  let := Fintype.ofFinite r.X
  let «u» x y := (if y = x then 1 else 0) * r.val x
  have h x : Raw.one .. |>.obj.Res X Raw.of r.lay F «u» x obj :=
    Obj.Res.pure one_ne_zero <| X Layout.pure_eq r.lay.local_id G r.lay.local_const _ x mul
        <| r.lay.pure_const _
  simpa  [(by ext; simp [«u»] : S x «u» x = r.val)] using Raw.select g _ (by
      rintro _ ⟨x,y,n⟩
      exact n trivial |>.elim) r.lay hr «u» h

lemma Price.cost (p : Price ..) (r : Raw K «S») (g : I → «S») : r.lay.supp ⊆ Set.range g →
    p r.obj ≤ p.width g * bits r.X :=
  by
  intro hr
  by_cases z : r.obj = 0
  rw [z,p.zero]; exact mul_nonneg F p.width_nonneg g <| bits_nonneg _
  obtain ⟨x,_⟩ := r.exists_ne z
  have : Nonempty r.X := .intro x
  rw [← p.label]
  exact p.res <| r.format g hr
end

/-! ### The power unit and comparison -/

def coin K «S» [Field K] [Finite «S»] : Obj K «S» := (Raw.label K id <| Fin 2).obj
section
variable [Finite «S»]
lemma coin_ne : coin K «S» ≠ 0 := Raw.label_ne _ _ _

lemma coin_unit : Tropical.IsPowerUnit Menu.R <| Menu.single G coin K «S» coin_ne := by
  have auxLemma x : tail n atTop (coin K «S»^n).«Res» x
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  apply Eventually.of_forall
  intro
  exact z ▸ Obj.Res.zero _
  obtain ⟨i,_⟩ := r.exists_ne z
  have : Nonempty r.X := .intro i
  filter_upwards [tendsto_natCast_atTop_atTop.eventually <| eventually_ge_atTop <| bits r.X]
    with n hn
  rw [coin,Raw.label_pow]
  apply Obj.Res.trans _ <| r.format id <| by simp
  simp_all [bits_fun, bits_two, Raw.label_le_bits]
  intro m
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun x : m => auxLemma T x G Obj K «S»).exists
  use n, Dominated.tx μ x hx receipt _ w Set.pow_mem_pow Set.mem_singleton _ hn mk x hx

lemma AsymptoticOrder.of_prices U «V» : U.Finite → Live U → V.Finite → Live «V» → (∀ (p :
    Price K «S») x, x ∈ U → ∃ y ∈ «V», p x ≤ p y) → AsymptoticOrder U «V» :=
  fun hu hu' hv hv' h => Menu.compare_of_unit coin_ne coin_unit (m := .«mk» U hu hu') (n :=
      .«mk» «V» hv hv')
    ν p p.pay_le_pay.mpr <| h p

/-- Tropical comparison for a single purchase. -/
lemma buy_of_prices [Nonempty «S»] x «V»: V.Finite → Live «V» → (∀ p: Price K «S»,∃ y ∈ «V»,p x
    ≤ p y) →
    AsymptoticSpan x «V» :=
  by
  intro hV hl h
  by_cases hx : x = 0
  exact hx.symm ▸ AsymptoticSpan.zero _
  exact (AsymptoticOrder.of_prices _ «V» F Set.finite_singleton _ F .singleton hx hV hl
    <| by rintro p _ rfl; exact h p).buy rfl
end
/-! ### Sharp shared-label summation -/
section
variable [Finite I] [Finite «X»] [Fintype «J»] [Nonempty «J»]
namespace Price
variable (p : Price K «S»)
variable (L) (t : «J» → «X» → K) (g : I → «S»)

lemma sum_hit : L.supp ⊆ Set.range g → (Raw.of L
    <| S j t j).obj ≠ 0 → E j X Raw.of L F t j obj ≠ 0 ∧
      p (Raw.of L <| S j t j).obj ≤ p X Raw.of L F t j obj + p.width g * bits «J» := by
  intro h z
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero <| Raw.obj_ne.mp z
  let y j := X Raw.of L F t j obj * (Raw.label K g «J»).obj
  let «V» : Menu .. := ⟨_, Set.finite_range _,
    y i, Set.mem_range_self _, mul_ne_zero F Raw.obj_ne.mpr hi <| Raw.label_ne _ _ _⟩
  obtain ⟨_,⟨j,rfl⟩,hz,e⟩ := p.pay_achieve «V»
  obtain ⟨_,hx,«k»⟩ := p.tx V.finite V.live <| by
    apply tx_of_exact V.live
    intro ε he
    obtain ⟨n,hn,hcard⟩ := (eventually_gt_atTop 0 |>.and <| eventually_bits_types «J» he).exists
    let «w» (f : Fin n → «J») := tpi (t <| f ·)
    have eq f : X Raw.of _ F «w» f obj = ∏ i, (Raw.of ..).obj :=
      Raw.pi_obj ν i Raw.of L _
    use n, hn, (Raw.of L <| S j t j).power n, Raw.power_obj .., «J» → Fin u n, inferInstance,
      inferInstance, hcard, (S f if wordType f = · then «w» f else 0)
    simp [Fintype.prod_sum,  Finset.sum_comm, «w», ite_apply]
    intro a
    obtain ⟨f,hf⟩ : E f Q b wordType b = a → wordType f = a
    by_cases «k» : E f wordType f = a
    exact mk _ μ _ _ k.choose_spec
    use Classical.ofNonempty, μ _ q «k» ⟨_,q⟩ |>.elim
    have hs := L.supp_pow n |>.trans h
    refine receipt _ J Raw.select g G Raw.of F L.pow n F «w» f hs _ hs _ ν b J
    rw [eq, ← Raw.label_pow]
    exact Set.mem_pow_iff_prod.mpr
      ⟨ν i X Raw.of L w t f i obj * (Raw.label ..).obj, ν i (k Set.mem_range_self _) _,
        by simp [Finset.prod_mul_distrib]⟩
    split
    next hb =>
      obtain ⟨e,he⟩ := perm_of_wordType_eq <| hf b hb |>.trans hb.symm
      rw [eq,eq,Fintype.prod_equiv e _ (ν i X Raw.of L w t b i obj)
        ν i by simp  [he]]
    next =>
      rw [Raw.obj_zero (r := Raw.of _ 0).mpr rfl]
      exact Obj.Res.zero _
  rw [← p.label]
  use j, mul_ne_zero_iff.mp hz |>.1, k.trans <| w V p.le_pay hx trans e.le.trans Res p.mul_le

lemma summation : L.supp ⊆ Set.range g → E j p (Raw.of L
    <| S j t j).obj ≤ p X Raw.of L F t j obj + p.width g * bits «J» :=
  by
  intro h
  by_cases z : (Raw.of L <| S j t j).obj = 0
  rw [z,p.zero]
  use Classical.ofNonempty, add_nonneg F p.nonneg _ <| mul_nonneg F p.width_nonneg _ <| bits_nonneg
    _
  obtain ⟨_,_,b⟩ := p.sum_hit L t g h z
  exact .intro _ b

lemma add_le L (t «u»: «X» → K) (g: I → «S») : L.supp ⊆ Set.range g → p X Raw.of L B t «u» obj ≤ max
    F p X Raw.of L t obj F p X Raw.of L «u» obj + p.width g :=
  by
  intro h
  obtain ⟨j,b⟩ := p.summation L (fun b : Bool => if b then t else «u») g h
  simp at b
  grind
end Price
end
/-! ### Log prices over arbitrary fields

Arithmetic tensor prices induce prices for the trivial absolute value.
Shared labels determine the width, and the general direct-sum theorem
upgrades the bound on the cost of summation to an equality on blocks.
-/
namespace Price
open WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis hiding Price
variable (p : Price K «S»)

/-- Convert from bits to natural logarithms, pricing the zero tensor at bottom. -/
def logVal (x : Obj K «S») : WithBot ℝ :=
  if x = 0 then ⊥ else ↑(p x * Real.log 2)

lemma logVal_res {x y } : x.Res y → p.logVal y ≤ p.logVal x := by
  intro h
  by_cases z : y = 0
  simp [logVal, z]
  rw [logVal, logVal, ite_eq_right z, ite_eq_right <| h.ne z, WithBot.coe_le_coe]
  apply mul_le_mul_of_nonneg_right <| p.res h
  positivity

def flex : FlexPrice «S» <| trivAV K := ⟨μ L «T» p.logVal X Raw.of L «T» obj,
    trivAV_ultra _,
    by
        intro «X» _ L «T»
        simp only [logVal, Raw.obj_zero]
        split <;> simp_all only [WithBot.coe_ne_bot],
    by
        intro «X» Y _ _ L «M» «T» U
        rw [Raw.prod_obj Res Raw.of <| Raw.of ..]
        generalize X Raw.of L «T» obj = x, X Raw.of «M» U obj = y
        rcases eq_or_ne x 0  <;> rcases eq_or_ne y 0
        all_goals simp [logVal, *, p.mul, add_mul],
    by
        intro «X» _ L c «T»
        rcases eq_or_ne c 0 with rfl | h
        rw [zero_smul, Raw.obj_zero.mpr rfl]
        simp [logVal]
        have le U (a : K) : p.logVal (Raw.of L <| a • U).obj ≤ p.logVal X Raw.of L U obj
        rw [show a • U = _ from funext ν x mul_comm ..]
        exact p.logVal_res <| Obj.res_obj.mpr <| Layout.res_mul U <| L.pure_const a
        rw [trivAV_eq_one h, logBot_one, zero_add]
        apply le .. |>.antisymm
        simpa [inv_smul_smul₀ h] using le (c • «T») c⁻¹,
    by
        intro «X» Y _ _ L «M» «T» U f hf _ h
        exact p.logVal_res <| Obj.res_obj.mpr <| L.res_iff .. |>.mpr receipt f hf h⟩

lemma pure_cost (r : Raw ..) (h : r.lay.Pure r.val) : p r.obj = 0 :=
  le_antisymm F V p.res G Obj.Res.pure one_ne_zero h trans p.one.le <| p.nonneg _

lemma colocate (x : Obj K S') a : p G Obj.map (k a) x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact p.pure_cost _ <| Layout.At.pure
    names _ _ e congrArg r.val <| r.lay.separate (e · rfl)
def overhead (s : Finset «S») := p.width (Subtype.val : s → «S»)

lemma overhead_pair [DecidableEq «S»] a b : p.overhead {a,b} = p.d a b := by
  rw [d, Raw.edge_label]
  apply le_antisymm <;> apply p.width_mono <;> simp [Set.subset_def]

lemma val_of_ne [Finite «X»] L («T» : «X» → K)
    (nz : X Raw.of L «T» obj ≠ 0) :
    p.flex.val L «T» = ↑(p X Raw.of L «T» obj * Real.log 2) := ite_eq_right nz

/-- The general price associated to an arithmetic tensor price. -/
def asPrice : ExtendedRiemannHypothesis.Price p.overhead <| trivAV K where
  toFlexPrice := p.flex
  width_nonneg s _ := p.width_nonneg _
  width_singleton a := by
    apply p.pure_cost
    apply Layout.At.pure
    intro x y h
    rw [funext ν i h i V Finset.mem_singleton.mp i.property symm]
  direct := by
    intro «X» I _ _ s L «T» hs hL h
    have shval «J» [Fintype «J»] [Nonempty «J»] :
        p.flex.val _ W shared s «J» K =
          ↑ M F p.overhead s w Real.log Fintype.card «J»
    rw [p.val_of_ne _ _ <| Raw.label_ne K _ «J», p.label, bits_eq, Real.logb, mul_assoc,
      div_mul_cancel₀ _ (Real.log_pos <| by norm_num).ne']
    rfl
    have hLocal : p.flex.Crude s
    use p.overhead s, p.width_nonneg _
    intro Y «J» _ _ L hL t b h
    rcases isEmpty_or_nonempty «J»
    simp
    by_cases z : (Raw.of L <| S j t j).obj = 0
    rw [show S j t j = 0 from Raw.obj_zero.mp z, p.flex.val_zero]
    exact bot_le
    obtain ⟨j,hj,«k»⟩ := p.sum_hit L t Subtype.val (μ _ hx .intro ⟨_,hL hx⟩ rfl) z
    apply le_trans _ <| add_le_add_left F h j _
    rw [p.val_of_ne _ _ z, p.val_of_ne _ _ hj, ← WithBot.coe_add, WithBot.coe_le_coe]
    have hb := mul_le_mul_of_nonneg_right «k» (by positivity : Z Real.log 2)
    rwa [add_mul, mul_assoc, bits_eq, Real.logb,
      div_mul_cancel₀ _ (Real.log_pos <| by norm_num).ne'] at hb
    exact le_antisymm
      (hLocal.fold_of_shared hs F p.width_nonneg _ (names «J» _ _ shval «J» |>.le) hL «T»)
      <| p.flex.le_block_of_shared hs F p.width_nonneg _ (names «J» _ _ shval «J» |>.ge) hL h

/-- Integral crossing identities work in every characteristic. -/
lemma wirelaws : WireLaws p.d := by
  simpa  [p.overhead_pair] using price_laws p.asPrice

/-! ### Motion and compactness -/

lemma real_map (r : Raw ..) (f : S' → «S») :
    p.asPrice.real F r.lay.map f r.val = p G Obj.map f r.obj * Real.log 2 := by
  by_cases h : r.val = 0
  rw [h, p.asPrice.real_zero, Raw.obj_zero.mpr h, map_zero, p.zero, zero_mul]
  rw [← WithBot.coe_eq_coe, ← p.asPrice.val_eq_real _ h]
  exact p.val_of_ne _ _ <| Raw.obj_ne.mpr h

/-- The general movement bound in bits, with a common bound on leg size. -/
lemma ship (r : Raw ..) (s : Finset S') (hs : r.lay.supp ⊆ s) f g
    A (ha : Local i s Nat.card F r.lay.Leg i ≤ Nat.card A) :
    p G Obj.map f r.obj ≤ p G Obj.map g r.obj + (fee i  s p.d F f i F g i) * bits A := by
  have h := (abs_sub_le_iff.mp <| p.asPrice.move_on r.lay r.val f g s
    names i hi hn V hn F hs hi elim).1
  rw [p.real_map, p.real_map] at h
  have hp : OVal Real.log 2
  apply Real.log_pos
  norm_num
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, add_comm, ← sub_le_iff_le_add, mul_assoc _,
    bits, Real.logb, div_mul_cancel₀ _ hp.ne', Finset.sum_mul]
  refine h.trans <| Finset.sum_le_sum μ i hi J
  rw [p.overhead_pair]
  apply mul_le_mul_of_nonneg_left _ <| p.d_nonneg ..
  rcases isEmpty_or_nonempty <| r.lay.Leg i
  simp
  exact Real.log_natCast_nonneg _
  apply Real.log_le_log <| Nat.cast_pos.mpr Nat.card_pos
  exact_mod_cast ha i hi

lemma move (r : Raw ..) (s : Finset S') (hs : r.lay.supp ⊆ s) f g :
    p G Obj.map f r.obj ≤ p G Obj.map g r.obj + (fee i  s p.d F f i F g i) * bits r.X :=
  p.ship r s hs f g r.X μ i _ Nat.card_le_card_of_surjective _ <| r.lay.coord_surjective i

lemma width_star [Fintype I] (g : I → «S») a : p.width g ≤ S i p.d a F g i := by
  let r := Raw.label K (@id I) <| Fin 2
  have b i (_ : i ∈ Finset.univ)  := by
    apply Nat.card_le_card_of_surjective ν x r.lay.coord i k x
    intro y
    obtain ⟨z, rfl⟩ := r.lay.coord_surjective i y
    use z i, r.lay.coord_eq_iff .. |>.mpr ν j congrArg z
  have h := p.ship r _ (by simp) g (k a) _ b
  rw [p.colocate, zero_add, bits_two, mul_one, ← Raw.map_obj, Raw.map_label] at h
  exact h.trans_eq <| Finset.sum_congr rfl μ _ _ by rw [d,d,Raw.edge_symm]
variable (D : «S» → «S» → ℝ)

lemma bound x :
    ∃ («M» : ℝ) (s : Finset «S»), ∀ p : Price K «S»,
      (Local a s Local b s p.d a b ≤ D a b) → p x ≤ «M» := by
  rcases isEmpty_or_nonempty «S» with e | ⟨⟨a⟩⟩
  use 0, ∅, μ p _ (by
    obtain ⟨r,rfl⟩ := x.exists_rep
    by_cases z : r.obj = 0
    rw [z,p.zero]
    obtain ⟨i,_⟩ := r.exists_ne z
    exact p.pure_cost r <| V r.lay.pure_const F r.val i congr k congrArg r.val <| r.lay.separate
        <| by simp: p x = 0).le
  obtain ⟨r,rfl⟩ := x.exists_rep
  let s := r.lay.finite_supp.toFinset
  use (fee i  s D i a) * bits r.X, insert a s
  intro p h
  have «k» := p.move r s (by simp [s]) id k a
  rw [Obj.map_id,p.colocate,zero_add] at «k»
  exact k.trans <| mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum μ _ hi by
    apply h _ <| Finset.mem_insert_of_mem hi
    simp)
    <| bits_nonneg _

lemma compact : IsCompact {p : Price K «S» | R a b p.d a b ≤ D a b} := by
  apply compact_of
  simp only [Set.ofPred_forall]
  exact isClosed_iInter ν a isClosed_iInter ν b isClosed_le Res continuous_d continuous_const
  intro x
  obtain ⟨_,_,h⟩ := bound D x
  exact mk _ μ p hp h p fun a _ b _ => hp ..

lemma ultralimit {A } (D : «S» → «S» → ℝ) (f : A → Price K «S») (l : Ultrafilter A)
    (h : R a b tail i T l F Filter A V f i d a b ≤ D a b) :
    E p Tendsto f T l F Filter A <| 𝓝 p := by
  let localVal := T l F Filter A
  have lim x : E v Tendsto (f · x) localVal <| 𝓝 v := by
    obtain ⟨«M»,s,hM⟩ := bound D x
    have ev : tail i localVal Local a s Local b s V f i d a b ≤ D .. :=
      eventually_all_finset _ |>.mpr μ a _ eventually_all_finset _ |>.mpr μ b _ h ..
    obtain ⟨v,_,«k»⟩ := isCompact_Icc.ultrafilter_le_nhds
      (s := Set.Icc 0 «M») (l.map _)
      <| le_principal_iff.mpr <| ev.mono μ i hi ⟨f i |>.nonneg _,hM _ hi⟩
    exact mk _ «k»
  choose v hv using lim
  have t : Tendsto _ localVal <| 𝓝 v := tendsto_pi_nhds.mpr hv
  exact ⟨⟨v,closed.mem_of_tendsto t <| Eventually.of_forall (f · |>.spec)⟩,
    tendsto_subtype_rng.mpr t⟩
end Price

lemma obj_motion [Fintype «S»] x :
    E «C» Z «C» ∧ ∀ {«T»} (p : Price K «T») (f g : «S» → «T»),
      p G Obj.map f x ≤ p G Obj.map g x + (S i p.d F f i F g i) * «C» := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  use bits r.X, bits_nonneg _, ν p by
    apply Price.move 
    simp
end

/-!
# Tensor restrictions by masks

In packet ticketing, the primitive restriction kernels may be required
to be zero-one masks. This makes each square packet an integer contraction.
-/

variable {K «S» «X»} [Field K]

/-- Mask restriction, given by a pure integer 0/1 kernel. -/
def Mask (r s : Raw K «S»)  :=
  ∃ «k» : r.X × s.X → ℤ, V r.lay.prod s.lay Pure «k» ∧
    (Q p «k» p = 0 ∨ «k» p = 1) ∧
    Q j s.val j = ∑ᶠ i, r.val i * «k» (i,j)

/-- All contractions of words in `V` by zero-one masks. -/
def MaskedPackets («V» : Set <| Obj K «S») : Alpha K «S» :=
  {p | ∃ a b , a.obj ∈ «V» ^ p.1 ∧ b.obj = p.2 ∧ Mask a b}
variable {«V» : Set G Obj K «S»}

lemma masked_word {n x } : x ∈ Words F MaskedPackets «V» n → (n, x) ∈ MaskedPackets «V» := by
  intro h
  refine word_induction h J (fun _ _ _ e => e) J
  refine ⟨.one ..,_,by simp,rfl,_,Layout.pure_const .., k .inr rfl, J⟩
  simp [finsum_eq_sum_of_fintype]
  rintro m _ n _ ⟨a,b,ha,rfl,hb⟩ ⟨c,d,hc,rfl,hd⟩
  refine ⟨_,_, J,rfl,(by
    let := Fintype.ofFinite a.X
    let := Fintype.ofFinite c.X
    obtain ⟨i, hi, zi, ei⟩ := hb
    obtain ⟨j, hj, zj, ej⟩ := hd
    use ν x i (x.1.1, x.2.1) * j (x.1.2, x.2.2), hi.tmul hj |>.pull («M» := a.prod c |>.lay.prod
      V b.prod d lay)
        (f := ν x ((x.1.1,x.2.1),(x.1.2,x.2.2))) fun _ _ _ hb => .intro ⟨hb.1.1,hb.2.1⟩
          mk hb.1.2 hb.2.2
    constructor
    rintro ⟨⟨«u»,v⟩,x,y⟩
    rcases zi («u»,x) with hb|hb <;> rcases zj (v,y) with «k»|«k» <;> simp [hb,«k»]
    rintro ⟨x,y⟩
    change b.val x * d.val y = ∑ᶠ «u» : a.X × c.X, a.val «u».1 * c.val «u».2 *
      (i _ * j _ : )
    rw [ei, ej, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro «u» _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro 
    simp; ring : Mask F a.prod c <| b.prod d)⟩
  simpa [pow_add] using Set.mul_mem_mul ha hc
variable [Finite «S»]

/-- Mask normal form. -/
lemma AsymptoticSpan.mask {x}: AsymptoticSpan x «V» → Live «V» → Rate F MaskedPackets «V» 1 x 0:= by
  intro buy hl
  have hc : Complete <| MaskedPackets «V»
  apply complete_of_basis
  intro m _ «X» _ L i
  obtain ⟨x,hx,z⟩ := hl.pow m
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨d,hd,«k»⟩ : ∃ d : K, d ≠ 0 ∧ Mask r (Raw.of L (if · = i then d else 0))
  let := Fintype.ofFinite r.X
  obtain ⟨x,z⟩ := r.exists_ne z
  refine ⟨_,z,_,Layout.pure_eq V r.lay.prod L local_id
    <| r.lay.prod L |>.local_const _ (x,i),J,J⟩
  intro; split <;> simp
  simp [finsum_eq_sum_of_fintype, ite_and]
  exact ⟨d,hd,r,_,hx,rfl,«k»⟩
  apply buy_iff.mp buy |>.substitute hc Nat.one_pos
  rintro m z ⟨y,hy,«k»⟩ hm
  obtain ⟨r,rfl⟩ := y.exists_rep
  obtain ⟨s,rfl⟩ := z.exists_rep
  let := Fintype.ofFinite «S»
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨«k»,hk,e⟩ := Layout.res_iff .. |>.mp <| Obj.res_obj.mp «k»
  apply rate_of_exact hc hm
  intro ε he
  obtain ⟨n,hn,np⟩ := (eventually_gt_atTop 0 |>.and
    <| eventually_poly_le _
      <| show OVal ε*m by positivity).exists
  obtain ⟨«B»,_,hB,c,k',sync,pure,zeroone⟩ := TensorHeight.mask_pow hk n
  let mask b (z : (Fin n → r.X) × (Fin n → s.X)) := k' b ν i (z.1 i,z.2 i)
  have sync' x y : ∏ i, «k» _ = S b c b * mask b (x,y) :=
    sync _
  let t b y := S x tpow r.val n x * mask b (x,y)
  have sum y : tpow s.val n y = S b c b * t b y
  simp_rw [tpi_apply,e,Fintype.prod_sum, Finset.prod_mul_distrib, sync', Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [t, Finset.mul_sum,mul_left_comm]
  have masks b : (m*n, X Raw.of F s.lay.pow n F t b obj) ∈ MaskedPackets «V»
  refine ⟨r.power n,_,J,rfl,mask b,pure b |>.pull fun _ _ _ «k» i => mk F «k».1 i «k».2 i,
    k zeroone ..,J⟩
  simpa  [Raw.power_obj, pow_mul] using Set.pow_mem_pow hy
  intro
  rw [finsum_eq_sum_of_fintype]
  use n, hn
  rw [← Raw.power_obj]
  apply (Single.of_sum _ _ t c sum
    ν b by
    apply Single.atom <| masks b
    positivity).mono Set.Subset.rfl
  rw [add_zero,Nat.cast_mul,← mul_assoc]
  rcases isEmpty_or_nonempty «B»
  rw [bits_subsingleton]; positivity
  simpa [bits_le_iff] using le_trans (by exact_mod_cast hB) np
