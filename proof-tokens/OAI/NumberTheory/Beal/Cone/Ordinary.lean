-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.Convexity
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex

noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {L : PriceModel} {X Y : Type} [Finite X]
variable {t u : Fam L.K X} {b c : Body L X}
/-- A simulation gives a (possibly non-strict) price decrease for totals. -/
theorem val_le_of_sim (h : t.Sim L.int u) :
    L.price.val u.lay u.total ≤ L.price.val t.lay t.total := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite t.idx
  obtain ⟨k,hk,e⟩ := Fam.sim_iff.mp h
  apply L.price.mono_kernel (hk.hom L.int.subtype) fun i => (k i).property
  intro 
  simpa [Fam.total_apply,e,Finset.sum_mul] using Finset.sum_comm

theorem ord_eq (h : b.Gen t) : b.ord = L.price.real t.lay t.total :=
  congrArg _ <| le_antisymm
    (val_le_of_sim <| h.sim b.out_gen.mem)
    <| val_le_of_sim <| b.out_gen.sim h.mem

theorem sep_sim_view (h : b.Gen t) (hb : b.Sep) :
    ∃ V , V.Separates ∧ t.Sim L.int (Fam.view L.K V) := by
  obtain ⟨V,hb,hV⟩ := hb
  use V
  constructor
  exact fun _ _ => hV _ _
  exact ((view_gen ..).le_iff h).mp <| (le_add_of_nonneg_left b.nonneg).trans hb

/-- Separation ensures totals are nonzero. -/
theorem total_ne_zero [Nonempty X] (h : b.Gen t) (hb : b.Sep) : t.total ≠ 0 := by
  let := Fintype.ofFinite X
  obtain ⟨V,hV,hs⟩ := sep_sim_view h hb
  intro he
  have hle := val_le_of_sim hs
  rw [L.price.val_eq_bot.mpr he, le_bot_iff, L.price.val_eq_bot] at hle
  have := congrFun hle <| V.encode <| Classical.arbitrary X
  simp [Fam.total_apply, Fam.view, Fam.basis, hV.injective.eq_iff] at this

theorem val_ord [Nonempty X] (h : b.Gen t) (hb : b.Sep) : L.price.val t.lay t.total = ↑b.ord := by
  simpa  [ord_eq h] using L.price.val_eq_real _ <| total_ne_zero h hb

theorem ord_mono [Nonempty X] (hb : b.Sep) (h : b ≤ c) : b.ord ≤ c.ord := by
  rw [← WithBot.coe_le_coe, ← val_ord b.out_gen hb]
  exact (val_le_of_sim <| (b.out_gen.le_iff c.out_gen).mp h).trans <| L.price.val_le_real ..

theorem ord_equiv [Finite Y] (b : Body L Y) (e : X ≃ Y) : (b.comap e).ord = b.ord := by
  rw [ord_eq <| b.out_gen.comap e, (funext fun i => finsum_comp_equiv e (f := fun x => b.out.coeff x
    i) : (b.out.comap e).total = b.out.total)]
  rfl

theorem ord_shift (b : Body L X) a : (b.shift a).ord = b.ord :=
  (ord_eq <| b.out_gen.map _).trans <| L.price.translation ..
theorem ord_prod [Finite Y] [Nonempty X] [Nonempty Y] {c : Body L Y} (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).ord = b.ord + c.ord := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [ord_eq <| (b.out_gen.comap Prod.fst).add <| c.out_gen.comap Prod.snd, (by
    funext 
    rw [Fam.total_apply, Fintype.sum_prod_type, tmul_apply, Fam.total_apply, Fam.total_apply,
      Finset.sum_mul_sum] : ((b.out.comap Prod.fst).tmul _).total =
      tmul b.out.total c.out.total)]
  exact L.price.real_tmul _ _ (total_ne_zero b.out_gen hb) <| total_ne_zero c.out_gen hc

theorem ord_pi {ι } [Fintype ι] {X : ι → Type}
    [∀ i, Finite <| X i] [∀ i, Nonempty <| X i] {b : ∀ i, Body L _} (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap fun x : ∀ i, X i => x i).ord = ∑ i, (b i).ord := by
  let (i : ι) := Fintype.ofFinite <| X i
  rw [ord_eq <| gen_sum fun i => (b i).out_gen.comap _, (by
    funext 
    simp only [tpi,Fam.total_apply,Fintype.prod_sum] : (Fam.tpi _).total =
      tpi fun i => (b i).out.total)]
  exact L.price.real_tpi _ fun i => total_ne_zero (b i).out_gen <| hb i

theorem ord_taps L X [Finite X] [Nonempty X]
    {S } (hs : S.Nonempty) :
    (taps L S (id : X → X)).ord = Flat.width S * Real.log (Nat.card X) := by
  let := Fintype.ofFinite X
  let V : View Plane X := .copies S id
  have hg : (taps ..).Gen <| Fam.view L.K V := view_gen ..
  rw [← WithBot.coe_eq_coe, ← val_ord hg <| sep_taps hs, (by
    funext 
    rw [Fam.total_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl : (Fam.view ..).total = ∑ x , fun
      i => if i = V.encode x then (1 : L.K) else 0)]
  refine (L.price.val_label_soft  hs ?_ ?_).trans ?_
  simp; exact View.supp_copies ..
  exact fun a ha _ _ h => (V.rel_layout_encode ..).mp h ha
  rw [soft_const,zero_add,Nat.card_eq_fintype_card]
end OAI.NumberTheory.Beal.Cone.Proof
