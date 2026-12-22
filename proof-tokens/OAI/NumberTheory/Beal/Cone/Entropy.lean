-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.Back

noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
open Filter Topology
section
variable [Costs]
variable {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X]
variable {b c : Body L X}
/-- The corrected stage is convex and bounded above on the positive ray,
so it is antitone. -/
theorem stage_anti R (b : Body L X) : Antitone <| stage b R := by
  obtain ⟨d,hd⟩ := exists_frame (sep_tap 0) b
  refine antitone_of_convex_bdd (b.stage_convex R) ⟨d, ?_⟩
  change ∀ᶠ r in atTop, stage .. ≤ d
  filter_upwards [eventually_ge_atTop 0] with r hr
  simpa only [stage,  ord_std L R hr, sub_le_iff_le_add'] using hd.stage R r

/-- Rear formula with actual limit in every presentation. -/
theorem tendsto_cost R (hb : b.Sep) : Tendsto (stage b R) atTop <| 𝓝 <| b.cost R.env := by
  obtain ⟨d,hd⟩ := exists_frame hb _
  have ha := stage_anti R b
  have h := tendsto_atTop_ciInf ha <| by
    use -d
    rintro _ ⟨r,rfl⟩
    apply le_trans _ <| ha <| le_max_left r 0
    simpa [stage, ← ord_std L ..] using hd.stage ..
  have eq : b.cost R.env = ⨅ r, stage .. := (h.congr' (by
    filter_upwards [eventually_ge_atTop 0] with r hr
    simpa using stage_iso (by
    simp; exact fun _ _ _ => Iff.rfl : R.env.IsIso R.env.rows.env <| .refl X) b hr : stage b R
      =ᶠ[atTop] stage b R.env.rows)).limUnder_eq
  rwa [eq]

theorem cost_iso [Finite Y] [Nonempty Y]
    {A } {B } {e : X ≃ Y} {b : Body L Y} (he : A.IsIso B e) (hb : b.Sep) :
    (b.comap e).cost A = b.cost B := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨R',rfl⟩ := B.rows_exists
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_cost R <| hb.comap e.injective) <| tendsto_cost
    R' hb
  exact (eventually_ge_atTop 0).mono fun _ => stage_iso he b

theorem tendsto_delta R (hb : b.Sep) (hc : c.Sep) :
    Tendsto (fun r => (b.backed R r).ord - (c.backed R r).ord)
      atTop <| 𝓝 <| b.cost R.env - c.cost R.env := by
  simpa  [stage] using (tendsto_cost R hb).sub <| tendsto_cost R hc

theorem cost_mono A (hb : b.Sep) (hc : c.Sep) (h : b ≤ c) : b.cost A ≤ c.cost A := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  exact le_of_tendsto_of_tendsto' (tendsto_cost R hb) (tendsto_cost R hc) fun r =>
    sub_le_sub_right (ord_mono (sep_backed ..) <| add_le_add h le_rfl) _

theorem cost_slide {t } {b₀ b₁ bm : Body L X}
    A (h : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1)
    (h₀ : b₀.Sep) (h₁ : b₁.Sep) (hm : bm.Sep) : bm.cost A ≤ (1-t) * b₀.cost A + t * b₁.cost A := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  apply le_of_tendsto_of_tendsto' (tendsto_cost R hm) <| ((tendsto_cost R h₀).const_mul _).add <|
    (tendsto_cost R h₁).const_mul _
  intro r
  simp  [stage, backed]
  linear_combination Costs.ord_slide (h.add <| .refl _) ht

theorem cost_taps L (R : Rows X) {S } (hs : S.Nonempty) :
    (taps L S id).cost R.env = ∑ i, (R.tag i).w S * Real.log (Nat.card <| R.α i) := by
  apply tendsto_nhds_unique <| tendsto_cost R <| sep_taps hs
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    (width_tail_sub (R.tag i) hs <| Finset.singleton_nonempty 0).mul_const
      <| Real.log <| Nat.card <| R.α i
  simp only [Sector.w_singleton,Sector.dot_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [stage,ord_backed_taps, ← ord_std L R hr, ← taps_singleton,ord_backed_taps]
  simp only [sub_mul,Finset.sum_sub_distrib]

theorem cost_atom L X [Finite X] [Nonempty X] I
    {S } (hs : S.Nonempty) :
    (taps L S id).cost (.atom I X) = I.w S * Real.log (Nat.card X) := by
  simp [← Rows.env_atom,cost_taps L _ hs, Rows.atom]

theorem cost_tap L (R : Rows X) a :
    (tap L a id).cost R.env = R.drift a := by
  simpa [Rows.drift] using cost_taps L R <| Finset.singleton_nonempty a

theorem cost_tap_zero L (A : Env X) : (tap L 0 id).cost A = 0 := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  simp [cost_tap, Rows.drift]

theorem drift (L : PriceModel) (R : Rows X) a : R.env.drift a = R.drift a := by
  rw [Env.drift, ← cost_tap L, Env.rows_env, cost_tap]

omit [Costs] [Finite X] [Nonempty X] in
theorem drift_mix (A : Env X) s t a p :
    A.drift (s • a + t • p) = s * A.drift a + t * A.drift p := by
  simp only [Env.drift,Rows.drift,Sector.dot_add,Sector.dot_smul,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]

/-! ### Translation -/

theorem cost_shift_le (R : Rows X) (hb : b.Sep) a :
    (b.shift a).cost R.env ≤ b.cost R.env + R.drift a := by
  let F (x : ℝ) := (b.shift <| x • a).cost R.env
  obtain ⟨d,hd⟩ := exists_frame (sep_tap 0) b
  have hbound x : F x - x * R.drift a ≤ d
  have h := frame_shift hd <| x • a
  simp at h
  have e : (tap L (x • a) id).cost R.env = x * R.drift a
  simp only [cost_tap,Rows.drift,Sector.dot_smul,mul_assoc,Finset.mul_sum]
  exact e ▸ le_of_tendsto (tendsto_delta R (hb.shift _) <| sep_tap _)
    (.of_forall fun r => sub_le_iff_le_add'.mpr <| h.stage ..)
  simpa [F] using antitone_of_convex_bdd (by
    use convex_univ
    intro x _ y _ s t hs ht e
    have : s = 1-t
    linarith
    subst s
    simp  [smul_eq_mul,F,add_smul,mul_smul]
    linear_combination cost_slide R.env ((Slide.refl b).shift (x • a) <| y • a)
      ⟨ht,by linarith⟩ (hb.shift _) (hb.shift _) <| hb.shift _) ⟨d,show ∀ᶠ x in atTop, F x - x *
        R.drift a ≤ d from
    .of_forall hbound⟩ zero_le_one

theorem cost_shift A (hb : b.Sep) a :
    (b.shift a).cost A = b.cost A + A.drift a := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  rw [drift L]
  apply le_antisymm <| cost_shift_le R hb a
  have hn : R.drift (-a) = -R.drift a
  simp [Rows.drift,Sector.dot_neg]
  simpa [hn] using cost_shift_le R (hb.shift a) <| -a

/-! ### Products -/

theorem cost_prod [Finite Y] [Nonempty Y] {c : Body ..}
    A (B : Env Y) (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).cost (A.prod B) = b.cost A + c.cost B := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨S,rfl⟩ := B.rows_exists
  rw [← Rows.env_prod]
  refine tendsto_nhds_unique (tendsto_cost _ <| hb.prod hc)
    <| ((tendsto_cost R hb).add <| tendsto_cost S hc).congr ?_
  intro r
  have he : (b.comap Prod.fst + c.comap Prod.snd).backed (R.prod S) r =
      (b.backed R r).comap Prod.fst + (c.backed S r).comap Prod.snd
  rw [backed,backed,backed,comap_add,comap_add,add_add_add_comm _,
    back_sum,back_sum,back_sum]
  simp only [comap_sum,comap_taps]
  apply congrArg
  exact Fintype.sum_sum_type ..
  rw [stage,stage,stage,he,ord_prod (sep_backed ..) <| sep_backed ..,
    (by
    exact Fintype.sum_sum_type .. : (R.prod S).base = R.base + S.base),mul_add,add_sub_add_comm]

omit [Costs] in
theorem backed_pi {ι } [Fintype ι] {X : ι → Type} [∀ i, Finite <| X i]
    R (b : ∀ i, Body L _) r :
    (∑ i, (b i).comap fun x : ∀ i, X i => x i).backed (Rows.pi R) r =
      ∑ i, ((b i).backed (R i) r).comap fun x => x i := by
  simp only [backed,comap_add,Finset.sum_add_distrib,back_sum,comap_sum,comap_taps]
  apply congrArg
  exact Fintype.sum_sigma ..

theorem cost_pi {ι } [Fintype ι] {X : ι → Type}
    [∀ i, Finite <| X i] [∀ i, Nonempty <| X i] {b : ∀ i, Body L _}
    A (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap fun x : ∀ i, X i => x i).cost (.pi A)
      = ∑ i, (b i).cost (A i) := by
  let R i := (A i).rows
  rw [show A = fun i => (R i).env from funext fun i => (A i).rows_env.symm, ← Rows.env_pi]
  refine tendsto_nhds_unique (tendsto_cost _ <| sep_pi hb)
    <| (tendsto_finsetSum Finset.univ fun i _ => tendsto_cost _ <| hb i).congr ?_
  intro r
  have hbase : (Rows.pi R).base = ∑ i, (R i).base := Fintype.sum_sigma ..
  simp only [stage,backed_pi,ord_pi fun i => (b i).sep_backed ..,Finset.sum_sub_distrib,
    hbase,Finset.mul_sum]
end

variable {L : PriceModel} {X Y Z : Type}
section
variable {b c : Body L X}
/-- Body on words. -/
def power (b : Body L X) n : Body L <| Fin n → X := ∑ i, b.comap fun x => x i
theorem power_add (b c : Body L X) n : power (b+c) n = power b n + power c n := by
  simp only [power,comap_add,Finset.sum_add_distrib]

theorem batch_power (b : Body L X) {n } s :
    b.batch s = (power b n).comap Subtype.val := by
  simp only [power,batch,comap_sum,Body.comap_comap,Function.comp_def]

theorem frame_power {d } (h : b.FrameLE c d) n :
    (power b n).FrameLE (power c n) <| n*d := by
  simpa [power] using frame_sum Finset.univ
    fun i _ => h.comap fun x : Fin n → X => x i

theorem Holds.power (h : Holds b c) n : Holds (power b n) <| power c n := by
  rw [Holds, ← power_add, h.eq]

abbrev word (f : X → Y) n (x : Fin n → X) := f ∘ x
abbrev words (R : Rows X) n := Rows.pi fun _ : Fin n => R

variable [Finite X]
theorem power_taps L S (f : X → Y) n :
    power (taps L S f) n = taps L S (word f n) := by
  simp only [power,comap_taps]
  exact (taps_split _ fun _ _ => funext_iff).symm

theorem power_tap L X [Finite X] p n :
    power (tap L p (id : X → X)) n = tap L p id := by
  rw [← taps_singleton, power_taps,taps_singleton]
  rfl

theorem power_backed (b : Body L X) R r n :
    power (b.backed R r) n = (power b n).backed (words R n) r := (backed_pi ..).symm
theorem holds_common L (R : Rows X) r :
    Holds (view L <| R.backs r) <| tap L (up <| -r) id :=
  holds_view.mono <| view_mono _ (R.backs_has r).copy_le

theorem full_gen a : (tap L a id).Gen <| Fam.basis (.atom a X) id :=
  by
  apply view_gen_basis
  ext; simp
theorem full_total a (t : Fam L.K X) (x : X) j :
    ((Fam.basis (.atom a X) id).tmul t).total (x,j) = t.coeff x j := by
  let := Fintype.ofFinite X
  simp [Fam.total_apply, Fam.tmul,Fam.basis]

variable [Nonempty X]
theorem ord_power (hb : b.Sep) n : (power b n).ord = n * b.ord := by
  rw [power, ord_pi fun _ => hb]; simp

/-- With a tap of the full assignment, one can locally project to any subset. -/
theorem ord_injection [Finite Y] [Nonempty Y] {a } (h : Holds b <| tap L a id)
    {e : Y → X} (he : Function.Injective e) : (b.comap e).ord ≤ b.ord := by
  rw [← h.eq,add_comm b,comap_add,(by
    rw [comap_tap,← taps_singleton,← taps_singleton]
    exact taps_congr fun _ _ => he.eq_iff : (tap ..).comap e = tap L a id),← WithBot.coe_le_coe,
    ← val_ord ((full_gen a).add b.out_gen) <| (sep_tap _).add_right _,
    ← val_ord ((full_gen a).add <| b.out_gen.comap e) <| (sep_tap _).add_right _]
  apply L.price.val_le_of_pull (f := fun p => (e p.1,p.2))
  exact fun _ _ _ h => ⟨fun ha => congrArg e <| h.1 ha,h.2⟩
  rintro ⟨⟩
  rw [full_total,full_total]

theorem ord_batch_le (b : Body L X) R r {n }
    {s : Finset <| Fin n → X} (hs : s.Nonempty) :
    ((b.backed R r).batch s).ord ≤ n * (b.backed R r).ord := by
  have := hs.to_subtype
  rw [batch_power,← ord_power <| sep_backed .., power_backed]
  exact ord_injection ((holds_common ..).left _) Subtype.val_injective

theorem partition {t } (hb : b.Sep) (ht : b.Gen t)
    {U : Finset Plane} (hu : U.Nonempty) (hl : t.lay.supp ⊆ U) {J : Type} [Fintype J] (c : X → J) :
    ∃ (j : J) (s : Finset X), s.Nonempty ∧ (∀ x ∈ s, c x = j) ∧
      b.ord ≤ (b.comap (Subtype.val : s → X)).ord + Flat.width U * Real.log (Fintype.card J) := by
  let := Fintype.ofFinite X
  let s j := Finset.univ.filter fun x => c x = j
  let T j  := (t.comap (Subtype.val : s j → X)).total
  have es : ∑ j, T j = t.total
  funext i
  rw [Finset.sum_apply,Fam.total_apply,← Finset.sum_fiberwise _ c]
  apply Finset.sum_congr rfl
  intro j _
  exact (Fam.total_apply ..).trans <| (s j).sum_attach fun x => t.coeff x i
  obtain ⟨j,hn,h⟩ := L.price.exists_term_real hu hl  <| es ▸ total_ne_zero ht hb
  refine ⟨j,s j,?_,fun x hx => (Finset.mem_filter.mp hx).2,?_⟩
  by_contra k
  have : IsEmpty <| s j := ⟨fun x => k ⟨x,x.2⟩⟩
  exact hn <| funext fun i => (Fam.total_apply ..).trans <| Fintype.sum_empty ..
  rw [ord_eq ht,ord_eq <| ht.comap _]
  rwa [es] at h

/-- With boundedly many colors on words of each length, some nonempty
monochromatic projection retains essentially full price. -/
theorem monochromatic {J : Type} [Fintype J] (hb : b.Sep)
    (c : ∀ n, (Fin n → X) → J) {ε } (hε : 0 < ε) :
    ∃ (n : ℕ) (s : Finset _) (j : J), 0 < n ∧ s.Nonempty ∧ (∀ w ∈ s, c n w = j) ∧
      n * (b.ord - ε) ≤ (b.batch s).ord := by
  let U := insert 0 b.out.lay.finite_supp.toFinset
  obtain ⟨n,hn⟩ := exists_nat_gt <| max 0 <| Flat.width U * Real.log _ / ε
  obtain ⟨hn,hcost⟩ := max_lt_iff.mp hn
  obtain ⟨j,s,hs,hj,h⟩ := partition (b := power ..) (sep_pi fun _ => hb) (gen_sum fun i =>
    b.out_gen.comap _)
    (U := U) (Finset.insert_nonempty ..) ((b.out.lay.supp_pow n).trans <| by simp [U]) <| c n
  rw [ord_power hb,← batch_power] at h
  use n, s, j, Nat.cast_pos.mp hn, hs, hj
  linear_combination h + ((div_lt_iff₀ hε).mp hcost).le

variable [Finite Y] [Nonempty Y]
theorem log_rows (R : Rows X) :
    Real.log (Nat.card X) = ∑ i, Real.log (Nat.card <| R.α i) := by
  rw [Nat.card_congr R.equiv, Nat.card_pi,Nat.cast_prod]
  exact Real.log_prod fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne'

/-- For full taps, restricting assignments drops a known amount of price.
This guaranteed drop persists when adding backs, since for each row the
tap upper bound (on the cost of adding the back copies) is sharp with
the unrestricted assignments. -/
theorem deficit_full L R
    {S } (hs : S.Nonempty) r {e : Y → X} (he : Function.Injective e) :
    Flat.width S * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      ((taps L S id).backed R r).ord - (((taps L S id).backed R r).comap e).ord := by
  let f i := coord R i ∘ e
  let T i := tail (R.tag i) r
  have h i c :
      (taps .. + c + taps L _ (f i)).ord ≤ (taps .. + c).ord +
        (Flat.width (S ∪ T i) - Flat.width S) * Real.log _ :=
    ord_taps_le ((sep_taps hs).add_right _) hs
      ((holds_taps.right c).mono <| taps_mono L Finset.Subset.rfl
        fun _ _ => congrArg _) _
  have k := price_add_sum ord _ h
  rw [ord_taps L Y hs] at k
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,← log_rows R] at k
  rw [(by
    simp only [backed,comap_add,back_sum,comap_sum,comap_taps,Function.id_comp,(taps_congr fun _ _
      => he.eq_iff : taps L S e = taps L S id),T,f] : ((taps ..).backed ..).comap e = taps L S id +
        ∑ i, taps L (T i) (f i)),ord_backed_taps]
  linear_combination k

theorem deficit_std L R {r } (hr : 0 ≤ r)
    {e : Y → X} (he : Function.Injective e) :
    r * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      ((tap L 0 id).backed R r).ord - (((tap L 0 id).backed R r).comap e).ord := by
  have w : Flat.width {0,up <| -r} = r
  simp_all [Flat.Cap.width_pair, up]
  have h := deficit_full L R (Finset.insert_nonempty 0 {up <| -r}) r he
  rwa [w,(by
    simpa [taps_insert,backed,add_right_comm] using ((holds_common ..).left _).eq : (taps ..).backed
      .. = (tap ..).backed ..)] at h

/-- Conversion to and from the standard body. -/
theorem deficit_frame R {b } {u v }
    (h : b.FrameLE (tap L 0 id) u) (k : (tap L 0 id).FrameLE b v)
    {r } (hr : 0 ≤ r) {e : Y → X} (he : Function.Injective e) :
    r * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      (b.backed R r).ord - ((b.backed R r).comap e).ord + (u+v) := by
  linear_combination deficit_std L R hr he + (by
    rw [backed,backed,comap_add,comap_add,add_comm _,add_comm <| (tap ..).comap e]
    exact h _ _ <| (sep_view <| R.backs_separates r).comap he : ((b.backed ..).comap e).ord ≤ (((tap
      ..).backed ..).comap e).ord + u) + k.stage ..

/-- Log-size loss on power batches translates to price loss with coefficient r,
up to an O(n) error uniform in r. -/
theorem deficit {b : Body L X} R (hb : b.Sep) :
    ∃ K , ∀ {r }, 0 ≤ r → ∀ {n } {s : Finset <| Fin n → X}, s.Nonempty →
      r * (n * Real.log (Nat.card X) - Real.log (Nat.card s)) ≤
      n * (b.backed R r).ord - ((b.backed R r).batch s).ord + n * K := by
  obtain ⟨u,h⟩ := exists_frame (sep_tap 0) b
  obtain ⟨v,k⟩ := exists_frame hb <| tap ..
  use u+v
  intro r hr n s hs
  have := hs.to_subtype
  have hn := frame_power h n
  have kn := frame_power k n
  rw [power_tap] at hn kn
  have p := deficit_frame (words R n) hn kn hr <| Subtype.val_injective (p := (· ∈ s))
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow,
    ← power_backed,ord_power <| sep_backed ..] at p
  rwa [batch_power,mul_add ..]
end

section
variable {n : ℕ} [Fintype X]
/-- If a collection `Z` of words has cost at most `B` per word,
its log size is bounded in terms of `B` and the single-letter Kraft sum. -/
theorem kraft {Z : Type} [Finite Z] [Nonempty Z] {e : Z → Fin n → X} (he : Function.Injective e)
    (c : X → ℝ) {d B } (hc : ∑ x, Real.exp (-c x) ≤ Real.exp d) (h : ∀ z, ∑ i, c (e z i) ≤ B) :
    Real.log (Nat.card Z) ≤ B + n * d := by
  let := Fintype.ofFinite Z
  rw [Real.log_le_iff_le_exp <| Nat.cast_pos.mpr Nat.card_pos,Real.exp_add,Real.exp_nat_mul,
    ← div_le_iff₀' <| Real.exp_pos B, div_eq_mul_inv,← Real.exp_neg, show Nat.card Z * Real.exp _ =
      ∑ _z : Z, Real.exp (-B) by
    simp ]
  apply le_trans <| Finset.sum_le_sum_of_injOn e he.injOn (Finset.subset_univ _) ?_
    fun _ _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  refine le_trans ?_ <| pow_le_pow_left₀ (by positivity) hc n
  apply le_of_eq
  simpa  using
    (Fintype.prod_sum fun (_ : Fin n) x => Real.exp <| -c x).symm
  intro z _
  simpa [← Real.exp_sum] using h z

/-! ### A large color class must have good payoff control -/

def ind (x y : X) : ℝ := if y = x then 1 else 0
def Bad (ε : ℝ) (w : Fin n → X) (x : X)  :=
  n * ((1+ε) / Nat.card X) < ∑ i, ind x (w i)
theorem small_bad {ε } X [Fintype X] [Nonempty X] (hε : 0 < ε) :
    ∃ δ , 0 < δ ∧ ∀ {n } (s : Finset <| Fin n → X), s.Nonempty → ∀ x ,
      (∀ w ∈ s, Bad ε w x) →
      n * δ ≤ n * Real.log (Nat.card X) - Real.log (Nat.card s) := by
  let N : ℝ := Nat.card X
  have hN : 0 < N := Nat.cast_pos.mpr Nat.card_pos
  let t := Real.log <| 1+ε
  have et : Real.exp t = 1+ε
  apply Real.exp_log
  positivity
  refine ⟨(t*(1+ε) - ε)/N,div_pos ?_ hN, ?_⟩
  simpa [mul_comm] using
    Real.self_sub_one_lt_mul_log (x := 1+ε) (by positivity) <| by linarith
  intro n s hs x hx
  have := hs.to_subtype
  let c y := -t * ind x y
  have hc' (w : s) : ∑ i, c (w.val i) ≤ -t * (n * ((1+ε)/N))
  simp only [c, ← Finset.mul_sum]
  exact mul_le_mul_of_nonpos_left (le_of_lt <| hx w w.2) <| neg_nonpos.mpr (Real.log_pos <| by
    linarith).le
  linear_combination kraft Subtype.val_injective c (by
    have e y : Real.exp (-c y) = 1 + if y = x then ε else 0
    by_cases he : y = x <;> simp [c,ind,he,et]
    rw [(by
      simp [e,N,Nat.card_eq_fintype_card,Finset.sum_add_distrib] : ∑ y, Real.exp _ = N +
        ε),Real.exp_add,Real.exp_log hN]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp <| ε/N) hN.le
    rwa [mul_add,mul_div_cancel₀ _ hN.ne',mul_one, add_comm] at h : ∑ y, Real.exp _ ≤ Real.exp
      (Real.log N + ε/N)) hc'

/-! ### Concentration -/

variable [Nonempty X]
theorem concentration {b : Body L X} R (hb : b.Sep) ε (hε : 0 < ε) :
    ∀ᶠ r  in atTop, ∃ (n : ℕ) (s : Finset <| Fin n → X),
      0 < n ∧ s.Nonempty ∧
      n * ((b.backed R r).ord - ε) ≤ ((b.backed R r).batch s).ord ∧
      ∀ w ∈ s, ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
        ∑ i, f (w i) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X) := by
  obtain ⟨K,hK⟩ := deficit R hb
  obtain ⟨δ,hδ,hbad⟩ := small_bad X hε
  filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop <| (K+ε)/δ] with r hr hlarge
  -- Color words by one violation, if any.
  let color n (w : Fin n → X) := if h : ∃ x, Bad ε w x then some h.choose else none
  obtain ⟨n,s,clr,hn,hs,hc,hnear⟩ := monochromatic (b.sep_backed ..) color hε
  have hgood w (hw : w ∈ s) x : ¬ Bad ε w x
  intro hx
  have h : ∃ x, Bad ε w x := .intro x hx
  have hb v (hv : v ∈ s) : Bad ε v h.choose
  have e := (hc v hv).trans (hc w hw).symm
  simp only [color, dite_eq_left h] at e
  split at e <;> grind
  apply lt_irrefl (0:ℝ)
  linear_combination mul_lt_mul_of_pos_left ((div_lt_iff₀ hδ).mp hlarge)
    (Nat.cast_pos.mpr hn) + mul_le_mul_of_nonneg_left (hbad s hs _ hb) hr + hK hr hs + hnear
  use n, s, hn, hs, hnear
  intro w hw f hf
  calc
    _ = ∑ i, ∑ x, ind x (w i) * f x := by simp [ind]
    _ ≤ ∑ x, n * ((1+ε)/Nat.card X) * f x := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt <| hgood w hw x) <| hf x
    _ = _ := by rw [← Finset.mul_sum]; ring
end

variable {I : Sector} {S : Finset Plane} {f : X → Y}
variable {r : ℝ} {R : Rows X} {b : Body L X} {n : ℕ}
def diff I S T r :=
  Flat.width (S ∪ T ∪ tail I r) - Flat.width (S ∪ tail I r)
theorem diff_nonneg I S T r : 0 ≤ diff I S T r :=
  sub_nonneg.mpr <| width_mono ((tail_ne ..).mono Finset.subset_union_right)
    <| Finset.union_subset_union Finset.subset_union_left Finset.Subset.rfl

theorem diff_limit I (hs : S.Nonempty) T :
    Tendsto (diff I S T) atTop <| 𝓝 <| I.w (S ∪ T) - I.w S :=
  width_tail_sub I (hs.mono Finset.subset_union_left) hs

/-- Ordinary bound on a projection. Pay width difference with tail, since there's
a free rear copy. Use only the label image on the projection. -/
theorem ord_diff [Finite X] [Finite Z] [Nonempty Z] {e : Z → X}
    (hf : R.env.Typed I f) (htap : Holds b <| taps L S f) T
    (hr : 0 ≤ r) (he : Function.Injective e) :
    (((b + taps L T f).backed R r).comap e).ord ≤
      ((b.backed R r).comap e).ord + diff I S T r * Real.log (Nat.card <| Set.range <| f ∘ e) := by
  let d := (b.backed R r).comap e
  have hd : d.Sep := (sep_backed ..).comap he
  have k := ord_taps_image (hd.add_right _) ((tail_ne ..).mono Finset.subset_union_right) (((by
    rw [← comap_taps]
    exact (htap.right _).comap e : Holds ..).right _).union <| holds_taps.left _ : Holds (d + taps L
      (tail I r) (f ∘ e)) _) T
  rw [Finset.union_right_comm] at k
  rw [backed,add_right_comm,comap_add,comap_taps]
  exact (ord_mono (hd.add_right _) <| add_le_add (d.le_add _) le_rfl).trans
    <| k.trans <| add_le_add (free_rear hr hd ((holds_view.left b).comap e) hf) le_rfl

variable [Costs]
theorem cost_taps_eq [Finite X] [Nonempty X] {A } (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) T
    (ht : ∀ s ∈ I, ∀ a ∈ T, temp s a ≤ topTemp S s) : (b + taps L T f).cost A = b.cost A := by
  apply le_antisymm _ <| cost_mono A hb (hb.add_right _) <| b.le_add _
  obtain ⟨R,rfl⟩ := A.rows_exists
  have hl := (diff_limit I hs T).mul_const <| Real.log <| Nat.card <| Set.range f
  rw [(by
    apply Sector.width_congr
    intro s hs'
    exact le_antisymm (topTemp_le (hs.mono Finset.subset_union_left) fun a ha =>
      (Finset.mem_union.mp ha).elim (fun k => le_topTemp k s) <| ht s hs' a)
      <| topTemp_mono hs Finset.subset_union_left s : I.w _ = I.w S),sub_self,zero_mul] at hl
  rw [← sub_nonpos]
  apply le_of_tendsto_of_tendsto (tendsto_delta R (hb.add_right _) hb) hl
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [sub_le_iff_le_add']
  simpa only [Body.comap_id,Function.comp_id] using ord_diff hf htap T hr Function.injective_id

omit [Costs] in
theorem batch_diff [Finite X]
    (hf : R.env.Typed I f) (htap : Holds b <| taps L S f) T
    (hr : 0 ≤ r) {s } (hs : s.Nonempty) :
    (((b + taps L T f).backed R r).batch s).ord ≤
      ((b.backed R r).batch s).ord + diff I S T r *
        Real.log (Nat.card <| Set.range <| word f n ∘ (Subtype.val : s → _)) := by
  have := hs.to_subtype
  have k := htap.power n
  rw [power_taps] at k
  rw [batch_power,batch_power,power_backed,power_backed,power_add,power_taps]
  apply ord_diff _ k T hr Subtype.val_injective
  rw [Rows.env_pi]
  exact fun _ _ k => funext fun i => hf <| k i

theorem cost_entropy [Fintype X] [Nonempty X] [Fintype Y] (hb : b.Sep)
    (hf : R.env.Typed I f) (hs : S.Nonempty) (htap : Holds b <| taps L S f)
    T (c : Y → ℝ) (hc : ∑ y, Real.exp (-c y) ≤ 1) :
    (b + taps L T f).cost R.env ≤ b.cost R.env +
      (I.w (S ∪ T) - I.w S) * ((∑ x, c (f x)) / Nat.card X) := by
  have hc0 y  :=
    neg_nonpos.mp <| Real.exp_le_one_iff.mp <| le_trans
      (Finset.single_le_sum (f := fun y => Real.exp <| -c y)
        (fun _ _ => (Real.exp_pos _).le) <| Finset.mem_univ y) hc
  let C := (∑ x, c (f x)) / Nat.card X
  rw [← sub_le_iff_le_add']
  apply ge_of_tendsto (by
    have t : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) _ := nhdsWithin_le_nhds
    simpa using (((t.const_add 1).mul_const C).const_mul _).add t : Tendsto _
      _ <| 𝓝 <| (I.w _ - I.w S) * C)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply le_of_tendsto_of_tendsto (tendsto_delta R (hb.add_right _) hb) <| ((diff_limit I hs
    T).mul_const _).add_const ε
  -- At a sufficiently late stage, take a near-full projection post-increment.
  filter_upwards [concentration R (hb.add_right _) ε hε,
    eventually_ge_atTop 0] with r k hr
  obtain ⟨n,s,hn,hs',hnear,hpay⟩ := k
  have := hs'.to_subtype
  -- The projected f-word alphabet has controlled size.
  apply le_of_mul_le_mul_left _ <| Nat.cast_pos.mpr hn
  linear_combination hnear + batch_diff hf htap T hr hs' + ord_batch_le b R r hs' +
    mul_le_mul_of_nonneg_left (by
    apply (kraft Subtype.val_injective c  (by rwa [Real.exp_zero])
      ..).trans
    rw [mul_zero,add_zero]
    exact fun ⟨_,w,rfl⟩ => hpay w.val w.2 _ fun _ => hc0 _ : Real.log (Nat.card <| Set.range <| word
      f n ∘ (Subtype.val : s → _)) ≤ n * (1+ε)*C) (diff_nonneg ..)

theorem cost_taps_le [Finite X] [Nonempty X] {A } (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) T (c : Y → ℝ)
    (hc : ∀ y : Finset Y, (y : Set Y) ⊆ Set.range f → ∑ z ∈ y, Real.exp (-c z) ≤ 1) :
    (b + taps L T f).cost A ≤ b.cost A +
      (I.w (S ∪ T) - I.w S) * ((∑' x, c (f x)) / Nat.card X) := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  let := Fintype.ofFinite X
  have he S : taps L S f = taps L S (Set.rangeFactorization f)
  apply taps_congr
  intro _ _
  rw [Subtype.ext_iff]; rfl
  rw [he] at htap ⊢
  rw [tsum_fintype]
  apply cost_entropy hb (fun _ _ k => Subtype.ext <| hf k) hs htap T fun y => c y.val
  simpa only [Finset.sum_image Subtype.val_injective.injOn] using
    hc (Finset.univ.image Subtype.val) <| by grind

/-- Below a separating view, each view-observation taps for free. -/
theorem free_low [Finite X] (hb : b.Sep) I :
    ∃ h , ∀ {Y } [Finite Y] [Nonempty Y] {A } {f },
      A.Typed I f → ∀ c : Body L Y, (c + b.comap f).Sep → ∀ T ,
      (∀ a ∈ T, ∀ s ∈ I, temp s a ≤ h) →
      (c + b.comap f + taps L T f).cost A = (c + b.comap f).cost A := by
  obtain ⟨V,hb,hV⟩ := hb
  let := V.finite_supp.fintype
  let g (p : V.supp) x := V.encode x p.val
  have hg p : Holds b <| taps L {p.val} <| g p
  simp
  refine Holds.mono hb <| view_mono _ ?_
  rintro _ x y k rfl
  exact (V.rel_layout_encode ..).mpr k
  choose t ht using fun p : V.supp =>
    I.isCompact.bddBelow_image (continuous_temp p.val).continuousOn
  obtain ⟨h,hh⟩ := Finite.exists_ge t
  use h
  intro Y _ _ A f hf c hc T hT
  apply le_antisymm _ <| cost_mono A hc (hc.add_right _) <| le_add ..
  have e x y : f x = f y ↔ ∀ p, (g p ∘ f) x = (g p ∘ f) y
  use fun k p => congrArg (g p) k, fun k => hV _ _ fun a => ?_
  by_cases ha : a ∈ V.supp
  exact (V.rel_layout_encode ..).mp <| k ⟨a,ha⟩
  exact V.rel_of_notMem ha ..
  rw [taps_split _ e]
  apply price_free_sum fun v => cost v A
  intro p d
  have hhold := (((hg p).comap f).left c).right d
  rw [comap_taps] at hhold
  refine (cost_taps_eq (hc.add_right d) (hf.post _) (Finset.singleton_nonempty _) hhold T ?_).le
  exact fun s hs a ha => (hT a ha s hs).trans <| (hh p).trans <| ht p ⟨s,hs,rfl⟩
end OAI.NumberTheory.Beal.Cone.Proof
