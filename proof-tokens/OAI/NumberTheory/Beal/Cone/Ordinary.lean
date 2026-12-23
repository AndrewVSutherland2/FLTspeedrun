-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.Convexity
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex

noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {L «X» Y} [Finite «X»]
  {t «u» : Fam L.K «X»} {b c : Body L «X»}
/-- A simulation gives a (possibly non-strict) price decrease for totals. -/
theorem val_le_of_sim: t.Sim L.int «u» → L.price.val u.lay u.total ≤ L.price.val t.lay t.total := by
  intro h
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite t.idx
  obtain ⟨«k»,hk,e⟩ := Fam.sim_iff.mp h
  apply L.price.mono_kernel F hk.hom L.int.subtype («k» · |>.property)
  intro
  simpa [Fam.total_apply,e,Finset.sum_mul] using Finset.sum_comm

theorem ord_eq (h : b.Gen t) : b.ord = L.price.real t.lay t.total :=
  congrArg _ <| le_antisymm
    w val_le_of_sim h.sim b.out_gen.mem
    <| val_le_of_sim <| b.out_gen.sim h.mem

theorem sep_sim_view : b.Gen t → b.Sep → E «V» V.Separates ∧ t.Sim L.int G Fam.view L.K «V» := by
  rintro h ⟨«V»,hb,hV⟩
  use «V»
  constructor
  exact μ _ _ hV _ _
  exact view_gen .. |>.le_iff h |>.mp <| le_add_of_nonneg_left b.nonneg |>.trans hb

section
variable [Nonempty «X»]
/-- Separation ensures totals are nonzero. -/
theorem total_ne_zero : b.Gen t → b.Sep → t.total ≠ 0 := by
  intro h hb
  let := Fintype.ofFinite «X»
  obtain ⟨«V»,hV,hs⟩ := sep_sim_view h hb
  intro he
  have hle := val_le_of_sim hs
  rw [L.price.val_eq_bot.mpr he, le_bot_iff, L.price.val_eq_bot] at hle
  have := congrFun hle <| V.encode <| Classical.arbitrary «X»
  simp [Fam.total_apply, Fam.view, Fam.basis, hV.injective.eq_iff] at this

theorem val_ord : b.Gen t → b.Sep → L.price.val t.lay t.total = ↑b.ord := by
  intro h hb
  simpa  [ord_eq h] using L.price.val_eq_real _ <| total_ne_zero h hb

theorem ord_mono : b.Sep → b ≤ c → b.ord ≤ c.ord := by
  intro hb h
  rw [← WithBot.coe_le_coe, ← val_ord b.out_gen hb]
  exact (val_le_of_sim <| b.out_gen.le_iff c.out_gen |>.mp h).trans <| L.price.val_le_real ..
end

section
variable [Finite Y]
theorem ord_equiv (b : Body L Y) (e : «X» ≃ Y) : V b.comap e ord = b.ord := by
  rw [ord_eq <| b.out_gen.comap e, (funext ν i finsum_comp_equiv e (f := ν x b.out.coeff x
    i) : V b.out.comap e total = b.out.total)]
  rfl

theorem ord_shift (b : Body L «X») a : V b.shift a ord = b.ord :=
  V ord_eq F b.out_gen.map _ trans <| L.price.translation ..
theorem ord_prod [Nonempty «X»] [Nonempty Y] {c : Body L Y} : b.Sep → c.Sep →
    (b.comap Prod.fst + c.comap Prod.snd).ord = b.ord + c.ord :=
  by
  intro hb hc
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite Y
  rw [ord_eq <| b.out_gen.comap Prod.fst |>.add <| c.out_gen.comap Prod.snd, (by
    funext
    rw [Fam.total_apply, Fintype.sum_prod_type, tmul_apply, Fam.total_apply, Fam.total_apply,
      Finset.sum_mul_sum] : (b.out.comap Prod.fst |>.tmul _).total =
      tmul b.out.total c.out.total)]
  exact L.price.real_tmul _ _ G total_ne_zero b.out_gen hb <| total_ne_zero c.out_gen hc
end

theorem ord_pi {ι } [Fintype ι] {«X» : ι → Type}
    [Q i Finite <| «X» i] [Q i Nonempty <| «X» i] {b : Q i Body L _} (hb : Q i b i |>.Sep) :
    (S i V b i comap fun x : Q i «X» i => x i).ord = S i V b i ord := by
  let (i : ι) := Fintype.ofFinite <| «X» i
  rw [ord_eq <| gen_sum ν i b i |>.out_gen.comap _, (by
    funext
    simp only [tpi,Fam.total_apply,Fintype.prod_sum] : V Fam.tpi _ total =
      tpi (b · |>.out.total))]
  exact L.price.real_tpi _ ν i total_ne_zero V b i out_gen <| hb i

theorem ord_taps L «X» [Finite «X»] [Nonempty «X»]
    {«S»}: S.Nonempty → (taps L «S» (id: «X» → «X»)).ord = Flat.width «S»
        * Real.log F Nat.card «X»:= by
  intro hs
  let := Fintype.ofFinite «X»
  let «V» : View Plane «X» := .copies «S» id
  have hg : taps .. |>.Gen <| Fam.view L.K «V» := view_gen ..
  rw [← WithBot.coe_eq_coe, ← val_ord hg <| sep_taps hs, (by
    funext
    rw [Fam.total_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl μ _ _ if_congr eq_comm rfl rfl: (Fam.view ..).total = S x (if ·
        = V.encode x then T 1 L.K else 0))]
  refine L.price.val_label_soft  hs J J |>.trans J
  simp; exact View.supp_copies ..
  exact fun a ha _ _ h => V.rel_layout_encode .. |>.mp h ha
  rw [soft_const,zero_add,Nat.card_eq_fintype_card]
