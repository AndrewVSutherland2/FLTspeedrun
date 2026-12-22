module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Cone.Back

import OAI.NumberTheory.Beal.Cone.Ordinary
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic

public noncomputable section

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
private theorem stage_anti (R : Rows X) (b : Body L X) : Antitone (stage b R) := by
  have hc : ConvexOn ℝ Set.univ (stage b R) := b.stage_convex R
  obtain ⟨d,hd⟩ := exists_frame (sep_tap 0) b
  refine antitone_of_convex_bdd hc ⟨d, ?_⟩
  change ∀ᶠ r in atTop, stage b R r ≤ d
  filter_upwards [eventually_ge_atTop 0] with r hr
  simpa only [stage, ← ord_std L R hr, sub_le_iff_le_add'] using hd.stage R r

/-- Rear formula with actual limit in every presentation. -/
theorem tendsto_cost (R : Rows X) (hb : b.Sep) : Tendsto (stage b R) atTop (𝓝 (b.cost R.env)) := by
  obtain ⟨d,hd⟩ := exists_frame hb (tap L 0 id)
  have ha := stage_anti R b
  have hbd : BddBelow (Set.range (stage b R)) := by
    refine ⟨-d, ?_⟩
    rintro _ ⟨r,rfl⟩
    refine le_trans ?_ (ha (le_max_left r 0))
    simpa [stage, ← ord_std L R (le_max_right r 0), neg_le_sub_iff_le_add] using hd.stage R _
  have h := tendsto_atTop_ciInf ha hbd
  have he : R.env.IsIso R.env.rows.env (.refl X) := by
    rw [Env.rows_env]; exact fun _ _ _ => Iff.rfl
  have k : stage b R =ᶠ[atTop] stage b R.env.rows := by
    filter_upwards [eventually_ge_atTop 0] with r hr
    simpa using stage_iso he b hr
  have eq : b.cost R.env = ⨅ r, stage b R r := (h.congr' k).limUnder_eq
  rwa [eq]

theorem cost_iso [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {e : X ≃ Y} {b : Body L Y} (he : A.IsIso B e) (hb : b.Sep) :
    (b.comap e).cost A = b.cost B := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨R',rfl⟩ := B.rows_exists
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_cost R (hb.comap e.injective))
    (tendsto_cost R' hb) ?_
  exact (eventually_ge_atTop 0).mono (fun _ => stage_iso he b)

theorem tendsto_delta (R : Rows X) (hb : b.Sep) (hc : c.Sep) :
    Tendsto (fun r => (b.backed R r).ord - (c.backed R r).ord)
      atTop (𝓝 (b.cost R.env - c.cost R.env)) := by
  simpa only [stage, sub_sub_sub_cancel_right] using (tendsto_cost R hb).sub (tendsto_cost R hc)

theorem cost_mono (A : Env X) (hb : b.Sep) (hc : c.Sep) (h : b ≤ c) : b.cost A ≤ c.cost A := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  exact le_of_tendsto_of_tendsto' (tendsto_cost R hb) (tendsto_cost R hc) fun r =>
    sub_le_sub_right (ord_mono (sep_backed ..) (add_le_add h le_rfl)) _

theorem cost_slide {t : ℝ} {b₀ b₁ bm : Body L X}
    (A : Env X) (h : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1)
    (h₀ : b₀.Sep) (h₁ : b₁.Sep) (hm : bm.Sep) : bm.cost A ≤ (1-t) * b₀.cost A + t * b₁.cost A := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  refine le_of_tendsto_of_tendsto' (tendsto_cost R hm)
    (((tendsto_cost R h₀).const_mul _).add ((tendsto_cost R h₁).const_mul _)) (fun r => ?_)
  simp only [stage, backed]
  linear_combination (norm := grind only) Costs.ord_slide (h.add (.refl (view L (R.backs r)))) ht

theorem cost_taps (L : PriceModel) (R : Rows X) {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S id).cost R.env = ∑ i, (R.tag i).w S * Real.log (Nat.card (R.α i)) := by
  apply tendsto_nhds_unique (tendsto_cost R (sep_taps hs))
  have h := tendsto_finsetSum Finset.univ (fun i _ =>
    (width_tail_sub (R.tag i) hs (Finset.singleton_nonempty 0)).mul_const
      (Real.log (Nat.card (R.α i))))
  simp only [Sector.w_singleton,Sector.dot_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [stage,ord_backed_taps, ← ord_std L R hr, ← taps_singleton,ord_backed_taps]
  simp only [sub_mul,Finset.sum_sub_distrib]

theorem cost_atom (L : PriceModel) (X : Type) [Finite X] [Nonempty X] (I : Sector)
    {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S id).cost (.atom I X) = I.w S * Real.log (Nat.card X) := by
  simp [← Rows.env_atom,cost_taps L _ hs, Rows.atom]

private theorem cost_tap (L : PriceModel) (R : Rows X) (a : Plane) :
    (tap L a id).cost R.env = R.drift a := by
  simpa [Rows.drift] using cost_taps L R (Finset.singleton_nonempty a)

theorem cost_tap_zero (L : PriceModel) (A : Env X) : (tap L 0 id).cost A = 0 := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  simp [cost_tap, Rows.drift]

theorem drift (L : PriceModel) (R : Rows X) (a : Plane) : R.env.drift a = R.drift a := by
  rw [Env.drift, ← cost_tap L, Env.rows_env, cost_tap]

omit [Costs] [Finite X] [Nonempty X] in
theorem drift_mix (A : Env X) (s t : ℝ) (a p : Plane) :
    A.drift (s • a + t • p) = s * A.drift a + t * A.drift p := by
  simp only [Env.drift,Rows.drift,Sector.dot_add,Sector.dot_smul,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]

/-! ### Translation -/

private theorem cost_shift_le (R : Rows X) (hb : b.Sep) (a : Plane) :
    (b.shift a).cost R.env ≤ b.cost R.env + R.drift a := by
  let F (x : ℝ) := (b.shift (x • a)).cost R.env
  have hc : ConvexOn ℝ Set.univ (fun x => F x - x * R.drift a) := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht e => ?_⟩
    have : s = 1-t := eq_sub_of_add_eq e
    subst s
    simp only [smul_eq_mul,F,add_smul,mul_smul]
    linear_combination (norm := grind only) cost_slide R.env ((Slide.refl b).shift (x • a) (y • a))
      ⟨ht,sub_nonneg.mp hs⟩ (hb.shift _) (hb.shift _) (hb.shift _)
  obtain ⟨d,hd⟩ := exists_frame (sep_tap 0) b
  have hbound (x : ℝ) : F x - x * R.drift a ≤ d := by
    have h := frame_shift hd (x • a)
    rw [shift_tap,zero_add] at h
    have e : (tap L (x • a) id).cost R.env = x * R.drift a := by
      simp only [cost_tap,Rows.drift,Sector.dot_smul,mul_assoc,Finset.mul_sum]
    rw [← e]
    exact le_of_tendsto (tendsto_delta R (hb.shift _) (sep_tap _))
      (.of_forall fun r => sub_le_iff_le_add'.mpr (h.stage R r))
  have ha := antitone_of_convex_bdd hc ⟨d,show ∀ᶠ x in atTop, F x - x * R.drift a ≤ d from
    .of_forall hbound⟩ zero_le_one
  simpa [F, sub_le_iff_le_add] using ha

theorem cost_shift (A : Env X) (hb : b.Sep) (a : Plane) :
    (b.shift a).cost A = b.cost A + A.drift a := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  rw [drift L]
  refine le_antisymm (cost_shift_le R hb a) ?_
  have h := cost_shift_le R (hb.shift a) (-a)
  have hn : R.drift (-a) = -R.drift a := by simp [Rows.drift,Sector.dot_neg]
  simpa [hn, ← sub_eq_add_neg, le_sub_iff_add_le] using h

/-! ### Products -/

theorem cost_prod [Finite Y] [Nonempty Y] {c : Body L Y}
    (A : Env X) (B : Env Y) (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).cost (A.prod B) = b.cost A + c.cost B := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨S,rfl⟩ := B.rows_exists
  rw [← Rows.env_prod]
  refine tendsto_nhds_unique (tendsto_cost _ (hb.prod hc))
    (((tendsto_cost R hb).add (tendsto_cost S hc)).congr ?_)
  intro r
  have he : (b.comap Prod.fst + c.comap Prod.snd).backed (R.prod S) r =
      (b.backed R r).comap Prod.fst + (c.backed S r).comap Prod.snd := by
    rw [backed,backed,backed,comap_add,comap_add,add_add_add_comm (b.comap Prod.fst),
      back_sum,back_sum,back_sum]
    simp only [comap_sum,comap_taps]
    apply congrArg
    exact Fintype.sum_sum_type (α₁ := R.ι) (α₂ := S.ι) _
  have hbase : (R.prod S).base = R.base + S.base := by
    exact Fintype.sum_sum_type (α₁ := R.ι) (α₂ := S.ι) _
  rw [stage,stage,stage,he,ord_prod (sep_backed ..) (sep_backed ..),
    hbase,mul_add,add_sub_add_comm]

omit [Costs] in
theorem backed_pi {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, Finite (X i)]
    (R : ∀ i, Rows (X i)) (b : ∀ i, Body L (X i)) (r : ℝ) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).backed (Rows.pi R) r =
      ∑ i, ((b i).backed (R i) r).comap (fun x => x i) := by
  simp only [backed,comap_add,Finset.sum_add_distrib,back_sum,comap_sum,comap_taps]
  apply congrArg
  exact Fintype.sum_sigma (α := fun i => (R i).ι) _

theorem cost_pi {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (A : ∀ i, Env (X i)) (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).cost (.pi A)
      = ∑ i, (b i).cost (A i) := by
  let R i := (A i).rows
  rw [show A = fun i => (R i).env from funext fun i => (A i).rows_env.symm, ← Rows.env_pi]
  refine tendsto_nhds_unique (tendsto_cost _ (sep_pi hb))
    ((tendsto_finsetSum Finset.univ (fun i _ => tendsto_cost (R i) (hb i))).congr ?_)
  intro r
  have hbase : (Rows.pi R).base = ∑ i, (R i).base := Fintype.sum_sigma (α := fun i => (R i).ι) _
  simp only [stage,backed_pi,ord_pi (fun i => (b i).sep_backed (R i) r),Finset.sum_sub_distrib,
    hbase,Finset.mul_sum]

end

variable {L : PriceModel} {X Y Z : Type}

section
variable {b c : Body L X}

/-- Body on words. -/
@[expose] def power (b : Body L X) (n : ℕ) : Body L (Fin n → X) := ∑ i, b.comap (fun x => x i)

theorem power_add (b c : Body L X) (n : ℕ) : power (b+c) n = power b n + power c n := by
  simp only [power,comap_add,Finset.sum_add_distrib]

theorem batch_power (b : Body L X) {n : ℕ} (s : Finset (Fin n → X)) :
    b.batch s = (power b n).comap Subtype.val := by
  simp only [power,batch,comap_sum,Body.comap_comap,Function.comp_def]

theorem frame_power {d : ℝ} (h : b.FrameLE c d) (n : ℕ) :
    (power b n).FrameLE (power c n) (n*d) := by
  simpa [power] using frame_sum Finset.univ
    (fun (i : Fin n) _ => h.comap (fun x : Fin n → X => x i))

theorem Holds.power (h : Holds b c) (n : ℕ) : Holds (power b n) (power c n) := by
  rw [Holds, ← power_add, h.eq]

abbrev word (f : X → Y) (n : ℕ) (x : Fin n → X) := f ∘ x

abbrev words (R : Rows X) (n : ℕ) := Rows.pi (fun _ : Fin n => R)

variable [Finite X]

theorem power_taps (L : PriceModel) (S : Finset Plane) (f : X → Y) (n : ℕ) :
    power (taps L S f) n = taps L S (word f n) := by
  simp only [power,comap_taps]
  exact (taps_split _ (fun _ _ => funext_iff)).symm

theorem power_tap (L : PriceModel) (X : Type) [Finite X] (p : Plane) (n : ℕ) :
    power (tap L p (id : X → X)) n = tap L p id := by
  rw [← taps_singleton, power_taps,taps_singleton]
  rfl

theorem power_backed (b : Body L X) (R : Rows X) (r : ℝ) (n : ℕ) :
    power (b.backed R r) n = (power b n).backed (words R n) r := (backed_pi ..).symm

theorem holds_common (L : PriceModel) (R : Rows X) (r : ℝ) :
    Holds (view L (R.backs r)) (tap L (up (-r)) id) :=
  holds_view.mono (view_mono _ (R.backs_has r).copy_le)

private theorem full_gen (a : Plane) : (tap L a (id : X → X)).Gen (Fam.basis (.atom a X) id) :=
  view_gen_basis _ _ _ _ (by ext; simp)

private theorem full_total (a : Plane) (t : Fam L.K X) (x : X) (j : t.idx) :
    ((Fam.basis (.atom a X) id).tmul t).total (x,j) = t.coeff x j := by
  let := Fintype.ofFinite X
  simp [Fam.total_apply, Fam.tmul,Fam.basis]

variable [Nonempty X]

theorem ord_power (hb : b.Sep) (n : ℕ) : (power b n).ord = n * b.ord := by
  rw [power, ord_pi (fun _ => hb)]; simp

/-- With a tap of the full assignment, one can locally project to any subset. -/
theorem ord_injection [Finite Y] [Nonempty Y] {a : Plane} (h : Holds b (tap L a id))
    {e : Y → X} (he : Function.Injective e) : (b.comap e).ord ≤ b.ord := by
  have k : (tap L a id).comap e = tap L a id := by
    rw [comap_tap,Function.id_comp,← taps_singleton,← taps_singleton]
    exact taps_congr (fun _ _ => he.eq_iff)
  rw [← h.eq,add_comm b,comap_add,k,← WithBot.coe_le_coe,
    ← val_ord ((full_gen a).add b.out_gen) ((sep_tap _).add_right _),
    ← val_ord ((full_gen a).add (b.out_gen.comap e)) ((sep_tap _).add_right _)]
  apply L.price.val_le_of_pull (f := fun p => (e p.1,p.2))
  · exact fun _ _ _ h => ⟨fun ha => congrArg e (h.1 ha),h.2⟩
  · rintro ⟨x,j⟩
    rw [full_total,full_total]

theorem ord_batch_le (b : Body L X) (R : Rows X) (r : ℝ) {n : ℕ}
    {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    ((b.backed R r).batch s).ord ≤ n * (b.backed R r).ord := by
  have := hs.to_subtype
  rw [batch_power,← ord_power (sep_backed ..), power_backed]
  exact ord_injection ((holds_common ..).left _) Subtype.val_injective

private theorem partition {t : Fam L.K X} (hb : b.Sep) (ht : b.Gen t)
    {U : Finset Plane} (hu : U.Nonempty) (hl : t.lay.supp ⊆ U) {J : Type} [Fintype J] (c : X → J) :
    ∃ (j : J) (s : Finset X), s.Nonempty ∧ (∀ x ∈ s, c x = j) ∧
      b.ord ≤ (b.comap (Subtype.val : s → X)).ord + Flat.width U * Real.log (Fintype.card J) := by
  let := Fintype.ofFinite X
  let s (j : J) := Finset.univ.filter (fun x => c x = j)
  let T (j : J) : t.idx → L.K := (t.comap (Subtype.val : s j → X)).total
  have es : ∑ j, T j = t.total := by
    funext i
    rw [Finset.sum_apply,Fam.total_apply,← Finset.sum_fiberwise _ c]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact (Fam.total_apply ..).trans ((s j).sum_attach (fun x => t.coeff x i))
  obtain ⟨j,hn,h⟩ := L.price.exists_term_real hu hl (T := T) (by rw [es]; exact total_ne_zero ht hb)
  refine ⟨j,s j,?_,fun x hx => (Finset.mem_filter.mp hx).2,?_⟩
  · by_contra k
    have : IsEmpty (s j) := ⟨fun x => k ⟨x,x.2⟩⟩
    exact hn (funext fun i => (Fam.total_apply ..).trans (Fintype.sum_empty ..))
  · rw [ord_eq ht,ord_eq (ht.comap _)]
    rw [es] at h; exact h

/-- With boundedly many colors on words of each length, some nonempty
monochromatic projection retains essentially full price. -/
theorem monochromatic {J : Type} [Fintype J] (hb : b.Sep)
    (c : ∀ n, (Fin n → X) → J) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (s : Finset (Fin n → X)) (j : J), 0 < n ∧ s.Nonempty ∧ (∀ w ∈ s, c n w = j) ∧
      n * (b.ord - ε) ≤ (b.batch s).ord := by
  let U := insert 0 b.out.lay.finite_supp.toFinset
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (Flat.width U * Real.log (Fintype.card J) / ε))
  obtain ⟨hn,hcost⟩ := max_lt_iff.mp hn
  have hgen := gen_sum (fun (i : Fin n) => b.out_gen.comap (fun x : Fin n → X => x i))
  obtain ⟨j,s,hs,hj,h⟩ := partition (b := power b n) (sep_pi (fun _ => hb)) hgen
    (U := U) (Finset.insert_nonempty ..) ((b.out.lay.supp_pow n).trans (by simp [U])) (c n)
  rw [ord_power hb,← batch_power] at h
  refine ⟨n,s,j,Nat.cast_pos.mp hn,hs,hj,?_⟩
  rw [mul_sub, sub_le_iff_le_add]
  exact h.trans (add_le_add_right ((div_lt_iff₀ hε).mp hcost).le _)

variable [Finite Y] [Nonempty Y]

private theorem log_rows (R : Rows X) :
    Real.log (Nat.card X) = ∑ i, Real.log (Nat.card (R.α i)) := by
  rw [Nat.card_congr R.equiv, Nat.card_pi,Nat.cast_prod]
  exact Real.log_prod fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne'

/-- For full taps, restricting assignments drops a known amount of price.
This guaranteed drop persists when adding backs, since for each row the
tap upper bound (on the cost of adding the back copies) is sharp with
the unrestricted assignments. -/
private theorem deficit_full (L : PriceModel) (R : Rows X)
    {S : Finset Plane} (hs : S.Nonempty) (r : ℝ) {e : Y → X} (he : Function.Injective e) :
    Flat.width S * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      ((taps L S id).backed R r).ord - (((taps L S id).backed R r).comap e).ord := by
  let f i := coord R i ∘ e
  let T i := tail (R.tag i) r
  have h (i : R.ι) (c : Body L Y) :
      (taps L S id + c + taps L (T i) (f i)).ord ≤ (taps L S id + c).ord +
        (Flat.width (S ∪ T i) - Flat.width S) * Real.log (Nat.card (R.α i)) :=
    ord_taps_le ((sep_taps hs).add_right _) hs
      ((holds_taps.right c).mono (taps_mono L Finset.Subset.rfl
        (fun _ _ => congrArg (f i)))) _
  have k := price_add_sum ord _ h
  rw [ord_taps L Y hs] at k
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,← log_rows R] at k
  have eq : ((taps L S id).backed R r).comap e = taps L S id + ∑ i, taps L (T i) (f i) := by
    have e' : taps L S e = taps L S id := taps_congr (fun _ _ => he.eq_iff)
    simp only [backed,comap_add,back_sum,comap_sum,comap_taps,Function.id_comp,e',T,f]
  rw [eq,ord_backed_taps]
  linear_combination (norm := grind only) k

private theorem deficit_std (L : PriceModel) (R : Rows X) {r : ℝ} (hr : 0 ≤ r)
    {e : Y → X} (he : Function.Injective e) :
    r * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      ((tap L 0 id).backed R r).ord - (((tap L 0 id).backed R r).comap e).ord := by
  have eq : (taps L {0,up (-r)} id).backed R r = (tap L 0 id).backed R r := by
    simpa [taps_insert,taps_singleton,backed,add_right_comm] using ((holds_common L R r).left _).eq
  have w : Flat.width {0,up (-r)} = r := by simp_all [Flat.Cap.width_pair, up]
  have h := deficit_full L R (Finset.insert_nonempty 0 {up (-r)}) r he
  rwa [w,eq] at h

/-- Conversion to and from the standard body. -/
private theorem deficit_frame (R : Rows X) {b : Body L X} {u v : ℝ}
    (h : b.FrameLE (tap L 0 id) u) (k : (tap L 0 id).FrameLE b v)
    {r : ℝ} (hr : 0 ≤ r) {e : Y → X} (he : Function.Injective e) :
    r * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      (b.backed R r).ord - ((b.backed R r).comap e).ord + (u+v) := by
  have p : ((b.backed R r).comap e).ord ≤ (((tap L 0 id).backed R r).comap e).ord + u := by
    rw [backed,backed,comap_add,comap_add,add_comm (b.comap e),add_comm ((tap ..).comap e)]
    exact h _ _ ((sep_view (R.backs_separates r)).comap he)
  linear_combination (norm := grind only) deficit_std L R hr he + p + k.stage R r

/-- Log-size loss on power batches translates to price loss with coefficient r,
up to an O(n) error uniform in r. -/
theorem deficit {b : Body L X} (R : Rows X) (hb : b.Sep) :
    ∃ K : ℝ, ∀ {r : ℝ}, 0 ≤ r → ∀ {n : ℕ} {s : Finset (Fin n → X)}, s.Nonempty →
      r * (n * Real.log (Nat.card X) - Real.log (Nat.card s)) ≤
      n * (b.backed R r).ord - ((b.backed R r).batch s).ord + n * K := by
  obtain ⟨u,h⟩ := exists_frame (sep_tap 0) b
  obtain ⟨v,k⟩ := exists_frame hb (tap L 0 id)
  refine ⟨u+v,?_⟩
  intro r hr n s hs
  have := hs.to_subtype
  have hn := frame_power h n
  have kn := frame_power k n
  rw [power_tap] at hn kn
  have p := deficit_frame (words R n) hn kn hr (Subtype.val_injective (p := (· ∈ s)))
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow,
    ← power_backed,ord_power (sep_backed ..)] at p
  rwa [batch_power,mul_add _ u]

end

section
variable {n : ℕ} [Fintype X]

/-- If a collection `Z` of words has cost at most `B` per word,
its log size is bounded in terms of `B` and the single-letter Kraft sum. -/
theorem kraft {Z : Type} [Finite Z] [Nonempty Z] {e : Z → Fin n → X} (he : Function.Injective e)
    (c : X → ℝ) {d B : ℝ} (hc : ∑ x, Real.exp (-c x) ≤ Real.exp d) (h : ∀ z, ∑ i, c (e z i) ≤ B) :
    Real.log (Nat.card Z) ≤ B + n * d := by
  let := Fintype.ofFinite Z
  let W (w : Fin n → X) := ∏ i, Real.exp (-c (w i))
  have hw : ∑ w, W w ≤ Real.exp d ^ n := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hc n)
    exact (Fintype.sum_pow (fun x => Real.exp (-c x)) n).symm.le
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos),Real.exp_add,Real.exp_nat_mul,
    ← div_le_iff₀' (Real.exp_pos B), div_eq_mul_inv,← Real.exp_neg]
  rw [show (Nat.card Z : ℝ) * Real.exp (-B) = ∑ _z : Z, Real.exp (-B) by
    simp [Nat.card_eq_fintype_card]]
  refine le_trans (Finset.sum_le_sum_of_injOn e he.injOn (Finset.subset_univ _) ?_
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) hw
  intro z _
  simpa [W, ← Real.exp_sum, Finset.sum_neg_distrib] using h z

/-! ### A large color class must have good payoff control -/

private def ind (x y : X) : ℝ := if y = x then 1 else 0

private def Bad (ε : ℝ) (w : Fin n → X) (x : X) : Prop :=
  n * ((1+ε) / Nat.card X) < ∑ i, ind x (w i)

private theorem small_bad {ε : ℝ} (X : Type) [Fintype X] [Nonempty X] (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (s : Finset (Fin n → X)), s.Nonempty → ∀ x : X,
      (∀ w ∈ s, Bad ε w x) →
      n * δ ≤ n * Real.log (Nat.card X) - Real.log (Nat.card s) := by
  let N : ℝ := Nat.card X
  have hN : 0 < N := Nat.cast_pos.mpr Nat.card_pos
  let t := Real.log (1+ε)
  have ht : 0 < t := Real.log_pos (lt_add_of_pos_right _ hε)
  have et : Real.exp t = 1+ε := Real.exp_log (by positivity)
  refine ⟨(t*(1+ε) - ε)/N,div_pos ?_ hN, ?_⟩
  · simpa [t, sub_pos, mul_comm] using
      Real.self_sub_one_lt_mul_log (x := 1+ε) (by positivity) (lt_add_of_pos_right _ hε).ne'
  intro n s hs x hx
  have := hs.to_subtype
  let c (y : X) := -t * ind x y
  have hc : ∑ y, Real.exp (-c y) ≤ Real.exp (Real.log N + ε/N) := by
    have e (y : X) : Real.exp (-c y) = 1 + (if y = x then ε else 0) := by
      by_cases he : y = x <;> simp [c,ind,he,et]
    have e' : ∑ y, Real.exp (-c y) = N + ε := by
      simp [e,N,Nat.card_eq_fintype_card,Finset.sum_add_distrib]
    rw [e',Real.exp_add,Real.exp_log hN]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε/N)) hN.le
    rwa [mul_add,mul_div_cancel₀ _ hN.ne',mul_one, add_comm] at h
  have hc' (w : s) : ∑ i, c (w.val i) ≤ -t * (n * ((1+ε)/N)) := by
    simp only [c, ← Finset.mul_sum]
    exact mul_le_mul_of_nonpos_left (le_of_lt (hx w w.2)) (neg_nonpos.mpr ht.le)
  change (n:ℝ) * _ ≤ n * Real.log N - _
  linear_combination (norm := grind only) kraft Subtype.val_injective c hc hc'

/-! ### Concentration -/

variable [Nonempty X]

theorem concentration {b : Body L X} (R : Rows X) (hb : b.Sep) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∃ (n : ℕ) (s : Finset (Fin n → X)),
      0 < n ∧ s.Nonempty ∧
      n * ((b.backed R r).ord - ε) ≤ ((b.backed R r).batch s).ord ∧
      ∀ w ∈ s, ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
        ∑ i, f (w i) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X) := by
  obtain ⟨K,hK⟩ := deficit R hb
  obtain ⟨δ,hδ,hbad⟩ := small_bad X hε
  filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop ((K+ε)/δ)] with r hr hlarge
  -- Color words by one violation, if any.
  let color (n : ℕ) (w : Fin n → X) := if h : ∃ x, Bad ε w x then some h.choose else none
  obtain ⟨n,s,clr,hn,hs,hc,hnear⟩ := monochromatic (b.sep_backed R r) color hε
  have hgood (w) (hw : w ∈ s) (x : X) : ¬ Bad ε w x := by
    intro hx
    have h : ∃ x, Bad ε w x := ⟨x,hx⟩
    have hb (v) (hv : v ∈ s) : Bad ε v h.choose := by
      have e := (hc v hv).trans (hc w hw).symm
      simp only [color, dite_eq_left h] at e
      split at e
      · rename_i k
        rw [← Option.some.inj e]
        exact k.choose_spec
      · contradiction
    have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ hδ).mp hlarge)
      (show (0:ℝ) < n from Nat.cast_pos.mpr hn)
    apply lt_irrefl (0:ℝ)
    linear_combination (norm := grind only)
      h + mul_le_mul_of_nonneg_left (hbad s hs _ hb) hr + hK hr hs + hnear
  refine ⟨n,s,hn,hs,hnear,fun w hw f hf => ?_⟩
  calc
    _ = ∑ i, ∑ x, ind x (w i) * f x := by simp [ind]
    _ ≤ ∑ x, n * ((1+ε)/Nat.card X) * f x := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt (hgood w hw x)) (hf x)
    _ = _ := by rw [← Finset.mul_sum, ← mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc]

end

variable {I : Sector} {S : Finset Plane} {f : X → Y}
variable {r : ℝ} {R : Rows X} {b : Body L X} {n : ℕ}

private def diff (I : Sector) (S T : Finset Plane) (r : ℝ) :=
  Flat.width (S ∪ T ∪ tail I r) - Flat.width (S ∪ tail I r)

private theorem diff_nonneg (I : Sector) (S T : Finset Plane) (r : ℝ) : 0 ≤ diff I S T r :=
  sub_nonneg.mpr (width_mono ((tail_ne ..).mono Finset.subset_union_right)
    (Finset.union_subset_union Finset.subset_union_left Finset.Subset.rfl))

private theorem diff_limit (I : Sector) (hs : S.Nonempty) (T : Finset Plane) :
    Tendsto (diff I S T) atTop (𝓝 (I.w (S ∪ T) - I.w S)) :=
  width_tail_sub I (hs.mono Finset.subset_union_left) hs

/-- Ordinary bound on a projection. Pay width difference with tail, since there's
a free rear copy. Use only the label image on the projection. -/
private theorem ord_diff [Finite X] [Finite Z] [Nonempty Z] {e : Z → X}
    (hf : R.env.Typed I f) (htap : Holds b (taps L S f)) (T : Finset Plane)
    (hr : 0 ≤ r) (he : Function.Injective e) :
    (((b + taps L T f).backed R r).comap e).ord ≤
      ((b.backed R r).comap e).ord + diff I S T r * Real.log (Nat.card (Set.range (f ∘ e))) := by
  let d := (b.backed R r).comap e
  let d' := d + taps L (tail I r) (f ∘ e)
  have hd : d.Sep := (sep_backed ..).comap he
  have hfree : d'.ord ≤ d.ord := free_rear hr hd ((holds_view.left b).comap e) hf
  have h : Holds d (taps L S (f ∘ e)) := by
    rw [← comap_taps]
    exact (htap.right _).comap e
  have h' : Holds d' (taps L (S ∪ tail I r) (f ∘ e)) := (h.right _).union (holds_taps.left _)
  have k := ord_taps_image (hd.add_right _) ((tail_ne ..).mono Finset.subset_union_right) h' T
  rw [Finset.union_right_comm] at k
  rw [backed,add_right_comm,← backed,comap_add,comap_taps]
  exact (ord_mono (hd.add_right _) (add_le_add (d.le_add _) le_rfl)).trans
    (k.trans (add_le_add hfree le_rfl))

variable [Costs]

theorem cost_taps_eq [Finite X] [Nonempty X] {A : Env X} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (ht : ∀ s ∈ I, ∀ a ∈ T, temp s a ≤ topTemp S s) : (b + taps L T f).cost A = b.cost A := by
  refine le_antisymm ?_ (cost_mono A hb (hb.add_right _) (b.le_add _))
  obtain ⟨R,rfl⟩ := A.rows_exists
  have he : I.w (S ∪ T) = I.w S := by
    refine Sector.width_congr fun s hs' => ?_
    exact le_antisymm (topTemp_le (hs.mono Finset.subset_union_left) fun a ha =>
      (Finset.mem_union.mp ha).elim (fun k => le_topTemp k s) (ht s hs' a))
      (topTemp_mono hs Finset.subset_union_left s)
  have hl := (diff_limit I hs T).mul_const (Real.log (Nat.card (Set.range f)))
  rw [he,sub_self,zero_mul] at hl
  rw [← sub_nonpos]
  refine le_of_tendsto_of_tendsto (tendsto_delta R (hb.add_right _) hb) hl ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [sub_le_iff_le_add']
  simpa only [Body.comap_id,Function.comp_id] using ord_diff hf htap T hr Function.injective_id

omit [Costs] in
private theorem batch_diff [Finite X]
    (hf : R.env.Typed I f) (htap : Holds b (taps L S f)) (T : Finset Plane)
    (hr : 0 ≤ r) {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    (((b + taps L T f).backed R r).batch s).ord ≤
      ((b.backed R r).batch s).ord + diff I S T r *
        Real.log (Nat.card (Set.range (word f n ∘ (Subtype.val : s → _)))) := by
  have := hs.to_subtype
  have h : (words R n).env.Typed I (word f n) := by
    rw [words,Rows.env_pi]
    exact fun _ _ k => funext fun i => hf (k i)
  have k := htap.power n
  rw [power_taps] at k
  rw [batch_power,batch_power,power_backed,power_backed,power_add,power_taps]
  exact ord_diff h k T hr Subtype.val_injective

private theorem cost_entropy [Fintype X] [Nonempty X] [Fintype Y] (hb : b.Sep)
    (hf : R.env.Typed I f) (hs : S.Nonempty) (htap : Holds b (taps L S f))
    (T : Finset Plane) (c : Y → ℝ) (hc : ∑ y, Real.exp (-c y) ≤ 1) :
    (b + taps L T f).cost R.env ≤ b.cost R.env +
      (I.w (S ∪ T) - I.w S) * ((∑ x, c (f x)) / Nat.card X) := by
  have hc0 (y : Y) : 0 ≤ c y :=
    neg_nonpos.mp <| Real.exp_le_one_iff.mp <| le_trans
      (Finset.single_le_sum (f := fun y => Real.exp (-c y))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ y)) hc
  let C := (∑ x, c (f x)) / Nat.card X
  have ht : Tendsto (fun ε => (I.w (S ∪ T) - I.w S) * ((1+ε)*C) + ε)
      (𝓝[>] 0) (𝓝 ((I.w (S ∪ T) - I.w S) * C)) := by
    have t : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((t.const_add 1).mul_const C).const_mul (I.w (S ∪ T) - I.w S)).add t
  rw [← sub_le_iff_le_add']
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine le_of_tendsto_of_tendsto (tendsto_delta R (hb.add_right _) hb)
    (((diff_limit I hs T).mul_const ((1+ε)*C)).add_const ε) ?_
  -- At a sufficiently late stage, take a near-full projection post-increment.
  filter_upwards [concentration R (hb.add_right (taps L T f)) ε hε,
    eventually_ge_atTop 0] with r k hr
  obtain ⟨n,s,hn,hs',hnear,hpay⟩ := k
  have := hs'.to_subtype
  -- The projected f-word alphabet has controlled size.
  have hbnd : Real.log (Nat.card (Set.range (word f n ∘ (Subtype.val : s → _)))) ≤ n * (1+ε)*C := by
    refine (kraft Subtype.val_injective c (d := 0) (by rwa [Real.exp_zero])
      (B := n * (1+ε)*C) ?_).trans (by rw [mul_zero,add_zero])
    exact fun ⟨_,w,rfl⟩ => hpay w.val w.2 (fun x => c (f x)) (fun _ => hc0 _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n from Nat.cast_pos.mpr hn)
  linear_combination (norm := grind only)
    hnear + batch_diff hf htap T hr hs' + ord_batch_le b R r hs' +
    mul_le_mul_of_nonneg_left hbnd (diff_nonneg I S T r)

theorem cost_taps_le [Finite X] [Nonempty X] {A : Env X} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane) (c : Y → ℝ)
    (hc : ∀ y : Finset Y, (y : Set Y) ⊆ Set.range f → ∑ z ∈ y, Real.exp (-c z) ≤ 1) :
    (b + taps L T f).cost A ≤ b.cost A +
      (I.w (S ∪ T) - I.w S) * ((∑' x, c (f x)) / Nat.card X) := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  let := Fintype.ofFinite X
  have he (S) : taps L S f = taps L S (Set.rangeFactorization f) :=
    taps_congr (fun _ _ => by rw [Subtype.ext_iff]; rfl)
  rw [he] at htap ⊢
  have h : R.env.Typed I (Set.rangeFactorization f) := fun _ _ k => Subtype.ext (hf k)
  rw [tsum_fintype]
  apply cost_entropy hb h hs htap T (fun y => c y.val)
  simpa only [Finset.sum_image Subtype.val_injective.injOn] using
    hc (Finset.univ.image (Subtype.val : Set.range f → Y)) (by
      intro y hy
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
      exact z.property)

/-- Below a separating view, each view-observation taps for free. -/
theorem free_low [Finite X] (hb : b.Sep) (I : Sector) :
    ∃ h : ℝ, ∀ {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y} {f : Y → X},
      A.Typed I f → ∀ c : Body L Y, (c + b.comap f).Sep → ∀ T : Finset Plane,
      (∀ a ∈ T, ∀ s ∈ I, temp s a ≤ h) →
      (c + b.comap f + taps L T f).cost A = (c + b.comap f).cost A := by
  obtain ⟨V,hb,hV⟩ := hb
  let := V.finite_supp.fintype
  let g (p : V.supp) (x : X) := V.encode x p.val
  have hg (p : V.supp) : Holds b (taps L {p.val} (g p)) := by
    rw [taps_singleton]
    refine Holds.mono hb (view_mono _ ?_)
    rintro _ x y k rfl
    exact (V.rel_layout_encode ..).mpr k
  choose t ht using (fun p : V.supp =>
    I.isCompact.bddBelow_image (continuous_temp p.val).continuousOn)
  obtain ⟨h,hh⟩ := Finite.exists_ge t
  use h
  intro Y _ _ A f hf c hc T hT
  refine le_antisymm ?_ (cost_mono A hc (hc.add_right _) (le_add ..))
  have e (x y : Y) : f x = f y ↔ ∀ p, (g p ∘ f) x = (g p ∘ f) y := by
    refine ⟨fun k p => congrArg (g p) k,fun k => hV _ _ (fun a => ?_)⟩
    by_cases ha : a ∈ V.supp
    · exact (V.rel_layout_encode ..).mp (k ⟨a,ha⟩)
    · exact V.rel_of_notMem ha _ _
  rw [taps_split _ e]
  refine price_free_sum (fun v => cost v A) _ (fun p d => ?_)
  have hhold := (((hg p).comap f).left c).right d
  rw [comap_taps] at hhold
  refine (cost_taps_eq (hc.add_right d) (hf.post _) (Finset.singleton_nonempty _) hhold T ?_).le
  exact fun s hs a ha => (hT a ha s hs).trans ((hh p).trans (ht p ⟨s,hs,rfl⟩))

end OAI.NumberTheory.Beal.Cone.Proof
