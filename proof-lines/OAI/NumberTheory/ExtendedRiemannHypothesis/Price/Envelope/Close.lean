-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M237
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic
noncomputable section
attribute [local instance 1] Fintype.ofFinite
open Classical
variable {S : Type}
section
open Topology RealInnerProductSpace
  -- From OAI/NumberTheory/Transcendence/Tensor/Price/Width.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Tensor/Flat/Upgrade.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- Revised for ShortFLT9, adapted from OpenAI.
abbrev _root_.Nat.codeVec k m :=
  Fin k → Fin m
abbrev _root_.Nat.Group' k m :=
  (k.Fin → ZMod (4 * m)) × ZMod (k * m ^ 2 + 1)
abbrev _root_.Nat.Terms k m :=
  (k.Fin → Fin (3 * (4 * m))) × Fin (3 * (k * m ^ 2 + 1))
variable {q m} {s : Finset Plane}
def _root_.Nat.codeVec.codeEntry : q.codeVec m → Fin q → ℤ := fun x i => x i
def _root_.Nat.codeVec.left (h u : q.codeVec m) : Nat.Group' q m :=
  (fun i => ↑(-h.codeEntry i - u.codeEntry i),
    (∑ i, (-h.codeEntry i ^ 2 - 2 * h.codeEntry i * u.codeEntry i) :))
def _root_.Nat.codeVec.right (h v : q.codeVec m) : Nat.Group' q m :=
  (fun i => v.codeEntry i, ↑(∑ i, 2 * h.codeEntry i * v.codeEntry i))
def _root_.Nat.codeVec.codeTop (g : q.codeVec m) : Nat.Group' q m :=
    (fun i => g.codeEntry i, ↑(∑ i, g.codeEntry i ^ 2))
lemma _root_.Nat.codeVec.codeDiag (h : Nat.codeVec q m) u v g :
    h.left u + h.right v + g.codeTop = 0 ↔ g = h ∧ u = v := by
  simp only [Nat.codeVec.left, Nat.codeVec.right, Nat.codeVec.codeTop, Prod.ext_iff, Prod.fst_add,
    Prod.snd_add, Prod.fst_zero, Prod.snd_zero, funext_iff, Pi.add_apply, Pi.zero_apply,
    Int.cast_add.infer2.symm, ZMod.intCast_zmod_eq_zero_iff_dvd, Finset.sum_add_distrib.symm]
  constructor
  · intro ⟨lin, quad⟩
    have e i :
      -Nat.codeVec.codeEntry .. - Nat.codeVec.codeEntry .. + Nat.codeVec.codeEntry .. +
          Nat.codeVec.codeEntry .. =
        0
    apply abs_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_nonneg_of_lt abs_nonneg.infer1 _ <| (dvd_abs.infer2).mpr (lin i)
    grind [Nat.codeVec.codeEntry]
    have eq i :
      -h.codeEntry i ^ 2 - 2 * h.codeEntry i * u.codeEntry i +
            2 * h.codeEntry i * v.codeEntry i +
          g.codeEntry i ^ 2 =
        (g.codeEntry i - h.codeEntry i) ^ 2
    grind
    simp [eq] at quad
    have := by
      apply Int.eq_zero_of_dvd_of_nonneg_of_lt.infer2 quad
      positivity
      have b i : (g.codeEntry i - h.codeEntry i) ^ 2 ≤ m ^ 2
      rw [sq_abs.infer1.symm]
      apply pow_le_pow_left₀ abs_nonneg.infer1
      grind [Nat.codeVec.codeEntry]
      exact (Finset.sum_le_sum fun i _ => b i).trans_lt <| by simp
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg.infer1] at this
    constructor <;> intro i
    all_goals
      have := sq_eq_zero_iff.mp (this.infer1 (Finset.mem_univ i))
      grind [Nat.codeVec.codeEntry]
  exact fun ⟨h1, h2⟩ => by simp [funext h1, funext h2]
lemma _root_.LT.lt.efficient I [FiniteNE I] {w ε} (hw : 0 ≤ w) (he : 0 < ε) : ∃ n k m,
          0 < n ∧
            0 < m ∧
              Nonempty ((Fin n → I) ≃ k.codeVec m) ∧
                w * bits (Nat.Terms k m) ≤ (w * bits I + ε) * n := by
  have := Tensor.bits_nonneg I
  let ⟨k, hk⟩ := exists_nat_gt <| 2 * w * bits I / ε
  have := Nat.cast_pos.mp (hk.lt_of_le_of_lt (by positivity))
  have hr := sub_pos.mpr (he.div_lt_iff₀.mp hk)
  obtain ⟨d, hd⟩ := exists_nat_gt (w * _ / (k * ε - 2 * w * bits I))
  let := Fintype.card I ^ (d + 1)
  use (d + 1) * k, k, this, by positivity, Fintype.card_pos.pow_pos.infer1,
    ⟨Fintype.equivOfCardEq ?_⟩, ?_
  simp [this, pow_mul]
  apply
    (mul_le_mul_of_nonneg_left
        (by
          have : 1 ≤ (this : ℝ) := mod_cast Nat.one_le_iff_ne_zero.mpr
              <| NeZero.ne this
          simp [Tensor.bits_eq]
          rw [← show ↑(k + 2) = (k : ℝ) + 2 by simp, Real.logb_pow.infer3.symm]
          rw [← Real.logb_mul (by positivity) (by positivity)]
          apply Real.logb_le_logb_of_le
          norm_num
          positivity
          rw [mul_pow]
          apply
            le_trans
              (mul_le_mul_of_nonneg_left
                  ((mul_le_mul_of_nonneg_left ((add_le_add_right (this.one_le_pow₀
                      (n := 2))) _))
                    (by positivity))
                (by positivity))
          exact
            show (12 : ℝ) ^ k = 3 ^ k * 4 ^ k
                by
                norm_num [mul_pow.infer3.symm] ▸
              le_of_eq (by ring) :
          bits.infer1 ≤ Real.logb 2 (12 ^ k * 3 * (k + 1)) + (k + 2)
              * Real.logb 2 this)
        hw).trans
  rw [(by grind [Real.logb_pow, Tensor.bits_eq] : Real.logb 2 this = (d + 1)
      * bits I)]
  push_cast
  linarith [hr.div_lt_iff₀.mp hd]
structure _root_.Plane.Mask a b c I p where
  test : I → I → I → I → I → Prop
  diag h u v g : test h u h v g ↔ g = h ∧ u = v
  bound {K : Type} [Field K] [CharZero K] {X} [Finite X] [Nonempty X] {L}
    {h₁ u h₂ v g : X → I} :
    L.At a h₁ →
      L.At a u →
        L.At b h₂ →
          L.At b v →
            L.At c g →
              Layout.ProfileBound (S' := K) L
                (fun x => if test (h₁ x) (u x) (h₂ x) (v x) <| g x then 1 else 0) p
abbrev _root_.Plane.capOutput s a b I :=
  (Finset.sh s I).prod (Layout.wire a b I)
def _root_.Function.Pays I (q : Finset Plane → ℝ) :=
  ∀ ⦃s t a b c⦄,
    s.Step t a b c →
      ∀ ⦃n⦄ ⦃r⦄, Plane.Mask a b c (Fin n → I) r → (q t + Dist.dist a b * bits I) * n ≤ q s * n + r
lemma _root_.Function.Pays.insert_le [FiniteNE S] (h : Function.Pays S q) {z} :
    s.Nonempty →
      (∀ v ∈ s, ‖v‖ ≤ ‖z‖) →
        q (Insert.insert z s) - Finset.flatWidth (Insert.insert z s) * bits S ≤
          q s - s.flatWidth * bits S := by
  intro hs hm
  let cost s := q s - s.flatWidth * bits S
  have dec : ∀ ⦃s t a b c⦄, Finset.Step s t a b c → cost t ≤ cost s
  intro _ _ a b c step
  have pos : 0 ≤ perim3 a b c
  unfold perim3
  positivity
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨n, k, m, hn, hm, ⟨e⟩, hp⟩ := he.efficient S pos
  let : NeZero m := .mk hm.ne'
  let msk : Plane.Mask a b c (Fin n → S) ((perim3 a b c * bits S + ε) * n)
  refine
    .mk (fun h u h' v g =>
      Nat.codeVec.left (e h) (e u) + Nat.codeVec.right (e h') (e v) +
          Nat.codeVec.codeTop (e g) =
        0)
      (by simp [Nat.codeVec.codeDiag]) ?_
  intro K _ _ X _ _ L h u h' v g hh hu hh' hv hg W P hw
  refine le_trans ?_ <| WithBot.coe_le_coe.mpr (hp.mul_le_mul_of_nonneg_right Flat.log_two.le)
  let f x := Nat.codeVec.left (e (h x)) (e (u x))
  let g' x := Nat.codeVec.right (e (h' x)) (e (v x))
  let h' x := Nat.codeVec.codeTop (e (g x))
  obtain ⟨ha, hb, hc⟩ : L.At a f ∧ L.At b g' ∧ L.At c h'
  grind [Layout.At]
  let := k.Group' m
  let M := Layout.triple a b c this
  obtain ⟨U, V, R, e⟩ :
    ∃ U V W : k.Terms m → k.Group' m → K,
      ∀ a b c, (if a + b + c = 0 then 1 else 0) = ∑ i, U i a * V i b * W i c
  have cyc n [NeZero n] :
    ∃ u v w : Fin (3 * n) → n.ZMod → K,
      ∀ a b c, (if a + b + c = 0 then 1 else 0) = ∑ i, u i a * v i b * w i c
  let : Fin (3 * n) → K := fun i => i.val
  let ⟨q, hq⟩ :=
    Matrix.vecMul_surjective_iff_isUnit.mpr
      (Matrix.isUnit_iff_isUnit_det.infer1.mpr
          (isUnit_iff_ne_zero.mpr
            (Matrix.det_vandermonde_ne_zero_iff.mpr
              (Nat.cast_injective.comp Fin.val_injective))) :
        IsUnit (Matrix.vandermonde this))
      fun j => if (j.val : n.ZMod) = 0 then 1 else 0
  use fun i a => q i * this i ^ a.val, fun i b => this i ^ b.val, fun i c => this i ^ c.val
  intro a b c
  let j : Fin (3 * n)
  exact ⟨a.val + b.val + c.val, by grind⟩
  simpa [Matrix.vecMul, dotProduct, j, pow_add, mul_assoc] using
    (hq.congrFun j).symm
  let ⟨u, v, w, e⟩ := cyc (4 * m)
  let ⟨x, y, z, r⟩ := cyc (k * m ^ 2 + 1)
  let comb (f : _ → _ → K) (g : _ → _ → K) (i : k.Terms m) (a : this) :=
    (∏ j, f (i.1 j) (a.1 j)) * g i.2 a.2
  use comb u x, comb v y, comb w z
  unfold comb
  intro a b c
  trans
    (∏ j, if a.1 j + b.1 j + c.1 j = 0 then 1 else 0) *
      if a.2 + b.2 + c.2 = 0 then 1 else 0
  simp [Prod.ext_iff, funext_iff, Finset.prod_boole] <;> grind
  simp_rw [e, r, Fintype.prod_sum, Finset.sum_mul, Fintype.sum_prod_type]
  exact rfl.sum_congr fun _ => by
    simp [Finset.mul_sum, Finset.prod_mul_distrib]
    ring
  let t i (x : this × this × this) := U i x.1 * V i x.2.1 * R i x.2.2
  have ht i : P.val M (t i) ≤ 0
  have h₁ : M.At a fun x => U i x.1 := fun _ _ r => congrArg.infer1 <| r.1 rfl
  have h₂ : M.At b fun x => V i x.2.1 := fun _ _ r => congrArg.infer1 <| r.2.1 rfl
  have : M.At c fun x => R i x.2.2 := fun _ _ r => congrArg.infer1 <| r.2.2 rfl
  exact
    P.val_one M ▸
      P.val_le_of_pull_mul M.local_id ((h₁.pure.mul h₂.pure).mul this.pure)
        (fun _ => ExtendedRiemannHypothesis.trivAV_le_one.infer1) fun _ => one_mul.infer1.symm
  have :=
    P.val_sum_le (by simp)
      (fun x hx => by
        simp [M, Layout.triple] at *
        grind [Layout.supp_prod, Layout.supp_atom] : M.supp ⊆ ({ a, b, c } : Finset Plane))
      ht
  rw [zero_add] at this
  refine
    P.val_le_of_pull (ha.local_atom.prod (hb.local_atom.prod hc.local_atom)) (T := ∑ i, t i)
        ?_ |>.trans
      ?_
  intro x
  simp
  convert! e (f x) (g' x) (h' x) using 1
  congr
  rw [mul_assoc, Flat.bits_log, Nat.card_eq_fintype_card]
  refine
    this.trans
      (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right ?_ Real.log_natCast_nonneg.infer1))
  let sites : Finset Plane := { a, b, c }
  refine le_of_forall_pos_le_add fun ε he => ?_
  let ⟨n, k, ⟨m, hn, ⟨hm, ⟨e⟩, hp⟩⟩⟩ := he.efficient Bool pos
  let : NeZero m := .mk hm.ne'
  have H : W sites * bits (k.codeVec m) ≤ perim3 a b c * bits (Nat.Group' k m)
  let a : sites := ⟨a, by grind⟩
  let b : sites := ⟨b, by grind⟩
  let c : sites := ⟨c, by grind⟩
  have cover u : u = a ∨ u = b ∨ u = c := by grind
  let X := k.codeVec m × k.codeVec m
  let := k.Group' m
  let A (x : X) := Nat.codeVec.left x.1 x.2
  let B (x : X) := Nat.codeVec.right x.1 x.2
  let C (x : X) := x.1.codeTop
  have :=
    P.val_le_of_pull (T :=
        Function.tensorTmul (wire this K) <|
          Function.tensorTmul (wire this K) <| wire this K)
        (U := Function.tensorShared sites X K)
        (by
          intro s x y h

          exact ⟨⟨fun e => congrArg A (h a e), fun e => congrArg A (h b e)⟩,
            ⟨fun e => congrArg B (h b e), fun e => congrArg B (h c e)⟩,
            fun e => congrArg C (h c e), fun e => congrArg C (h a e)⟩ :
          Finset.sh.infer2 |>.Local
            (Layout.wire a.val b.val this |>.prod <|
              Layout.wire b.val c.val this |>.prod <| Layout.wire c.val a.val this)
            fun x => ((A <| x a, A <| x b), (B <| x b, B <| x c), C <| x c, C <| x a)) <|
      by
      intro x
      simp only [Function.tensorShared, Tensor.tmul_apply, wire, ite_mul, one_mul,
        MulZeroClass.zero_mul, ← ite_and]
      congr
      apply propext
      constructor
      grind
      intro ⟨ab, bc, ca⟩
      have d i j l := x i |>.1.codeDiag (x i).2 (x j).2 (x l |>.1)
      have e := d c c a
      have f := d a c b
      have g := d a b a
      have h i := d i i i |>.mpr ⟨rfl, rfl⟩
      clear * - ab bc ca e f g h cover
      unfold A B C at *
      grind
  rw [P.val_sh <| .intro _ a.property] at this
  simp only [P.val_tmul, P.val_wire, WithBot.coe_add.infer2.symm, WithBot.coe_le_coe,
    Flat.bits_log.infer1.symm, ← mul_assoc] at this
  rw [hw, hw, hw, add_mul.infer3.symm, add_mul.infer3.symm, Flat.log_two.mul_le_mul_iff_left₀,
    Tensor.bits_prod] at this
  unfold perim3
  grind
  have :=
    Trans.trans H
      (Trans.trans
        (mul_le_mul_of_nonneg_left
          (by
            rw [Tensor.bits_eq, Tensor.bits_eq]
            apply Real.logb_le_logb_of_le (by norm_num) <| by positivity
            simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
            exact
              Nat.cast_le.mpr ((Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega)) _)) (by omega)))
          pos)
        hp)
  rwa [e.bits_congr.symm, Tensor.bits_fun, Nat.card_fin, Tensor.bits_bool, mul_one, mul_one,
    mul_le_mul_iff_left₀ <| Nat.cast_pos.mpr hn] at this
  have := h step msk
  rw [add_mul.infer3.symm, mul_le_mul_iff_left₀ <| Nat.cast_pos.mpr hn] at this
  unfold cost
  linear_combination this - bits S * step.exact_gain
  by_cases hz : z ∈ s
  simp_all
  obtain ⟨k, hk, e⟩ : ∃ k : Finset.Frame s, k.start < 0 ∧ k.x 0 = z
  let h v := ⟪v - z, z⟫
  let j v := ⟪v - z, Plane.orth z⟫
  have hn v hv : h v < 0
  have : v - z ≠ 0 := (hz <| sub_eq_zero.mp · ▸ hv)
  have : 0 < ‖v - z‖ ^ 2 := by positivity
  unfold h
  rw [inner_sub_left, real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real] at this
  nlinarith [hm _ hv, norm_nonneg v]
  let ⟨u, hu, hslope⟩ := Finset.exists_min_image s (fun v => j v / -h v) hs
  let m := j u / -h u
  let y v := j v - m * -h v
  let ⟨a, ha, ha'⟩ := Finset.exists_max_image (s.filter (y · = 0)) h ⟨u, by grind⟩
  obtain ⟨has, hya⟩ := Finset.mem_filter.mp ha
  have : z ≠ 0
  rintro rfl
  simpa [h] using hn a has
  let x t := (t / h a) • (a - z) + z
  use .mk h y ?_ x ?_ ?_ (h a) ?_ ?_ ?_, hn a has
  simp [x]
  intro g
  use (⟪z, g⟫ - m * ⟪Plane.orth z, g⟫) / ‖z‖ ^ 2, ⟪Plane.orth z, g⟫ / ‖z‖ ^ 2, ⟪z, g⟫
  intro v
  field_simp
  rw [real_inner_self_eq_norm_sq.infer1.symm]
  simp only [h, y, j, PiLp.inner_apply, Plane.orth]
  simp
  ring
  all_goals try (simp [y, j, h, x, real_inner_smul_left] at hya ⊢; grind)
  simpa [x, hn a has |>.ne]
  exact fun v hv => sub_nonneg.mpr <| (le_div_iff₀ (by simp_all)).mp <| hslope _ hv
  simp_all
  have jump {t u} (ht : k.start ≤ t) (hu : t ≤ u) {b} :
    b ∈ s →
      t ∈ k.win b →
        u ∈ k.win b → Finset.Step (k.stage t) (k.stage u) (k.x t) b (k.x u)
  refine fun hb htb hub => .mk Finset.mem_insert_self.infer2 hb.mem_insert_of_mem
      Finset.insert_nonempty.infer2
    (Finset.insert_subset_insert _ Finset.subset_insert.infer2) ?_
  rw [Plane.width_triangle.infer3.symm, Plane.width_pair.infer2.symm]
  simp only [Flat.Cap.width_eq, mul_sub.infer3.symm,
    ← MeasureTheory.integral_sub Finset.capIntegrable.infer1 Finset.capIntegrable.infer1]
  refine congrArg.infer1 <| MeasureTheory.integral_congr_ae <| .of_forall fun g => ?_
  unfold Finset.Frame.stage
  have auxLemma {x} hx : ⟪x, g⟫ ≤ Plane.capSupport s g
  rw [Plane.capSupport, dite_eq_left _]
  exact Finset.le_sup' (⟪·, g⟫) hx
  let ⟨r, q, p, hg⟩ := k.repr g
  have he z : ⟪k.x z, g⟫ = r * z + p := by simp [hg, k.hx, k.yx]
  simp [hs, Finset.Nonempty.ins.infer1]
  have maxd {a b c m : ℝ} :
    b ≤ m →
      a ≤ Max.max c m →
        (a < c → b < c → m ≤ Max.max a b) →
          Max.max c m - Max.max a m = Max.max a (Max.max b c) - Max.max a b
  grind
  apply maxd <| auxLemma hb
  have := auxLemma k.contact
  rw [he] at this
  rw [he, he, le_max_iff]
  by_contra! h
  rcases le_total 0 r <;> nlinarith
  intro htu hbu
  have hr : 0 ≤ r
  rw [he, he] at htu
  nlinarith
  rw [Plane.capSupport, dite_eq_left hs]
  exact Finset.sup'_le _ _ fun c hc => by
    rcases k.above c hc |>.eq_or_lt with hz | hp
    apply le_max_of_le_left
    rw [he, hg, hz.symm]
    linarith [mul_le_mul_of_nonneg_left (Trans.trans (k.nearest _ hc hz.symm) ht) hr]
    have := htb _ hc hp |>.1
    have proj {z} (hz : z ∈ k.win b) :
      ((⟪c, g⟫ - ⟪k.x z, g⟫) * k.y b ≤ (⟪b, g⟫ - ⟪k.x z, g⟫) * k.y c)
    rw [he, hg, hg]
    linarith [mul_le_mul_of_nonneg_left (hp.div_le_div_iff₀ this (hz _ hc hp).2) hr]
    have := proj htb
    have := proj hub
    by_contra! h
    simp at h
    rcases le_total (k.y b) (k.y c) <;> rcases le_total ⟪b, g⟫ ⟪k.x t, g⟫ <;> nlinarith
  by_contra! bad
  let F := {t | k.start ≤ t ∧ cost s < cost (k.stage t)}
  have : F.Nonempty := ⟨0, hk.le, by simpa [cost, Finset.Frame.stage, e, lt_sub_iff_add_lt]⟩
  have hb : k.start ∈ lowerBounds F := fun _ ht => ht.1
  have hl := le_csInf this hb
  have hw : ∀ᶠ t in 𝓝 (InfSet.sInf F), ∀ b ∈ s, t ∈ k.win b → InfSet.sInf F ∈ k.win b
  exact (Filter.eventually_all_finset s |>.mpr) fun b _ => by
    by_cases h : InfSet.sInf F ∈ k.win b
    simp_all
    filter_upwards [(k.closed_win b).isOpen_compl.eventually_mem h]
    tauto
  let ⟨u, hu, he⟩ :=
    Filter.Frequently.exists <|
      mem_closure_iff_frequently.mp (csInf_mem_closure this <| .intro _ hb) |>.and_eventually hw
  let ⟨b, hb', hw'⟩ := k.cover u
  have := hu.2.trans_le (dec ((jump hl ((csInf_le <| .intro _ hb) hu) hb' (by simp_all)) hw'))
  rcases hl.eq_or_lt with e | lt
  simp [Finset.Frame.stage, e.symm, Finset.insert_eq_of_mem k.contact] at this
  let ⟨v, hv, h₁, h₂⟩ :=
    (eventually_nhdsWithin_of_eventually_nhds hw).and (Ioo_mem_nhdsLT lt) |>.exists
  let ⟨c, hc, hc'⟩ := k.cover v
  exact
    h₂.not_ge <|
      csInf_le ⟨_, hb⟩ <| .intro h₁.le <| this.trans_le (dec (jump h₁.le h₂.le hc hc'
          (hv c hc hc')))
variable [Field S] {v : AbsoluteValue S ℝ} (p : v.FlexPrice Plane) (I : Type) [Fintype I]
  (p₁ : v.FlexPrice Plane)
def _root_.AbsoluteValue.FlexPrice.capWires :=
  ∀ a b J [Finite J] [Nonempty J],
    p.val (Layout.wire a b J) (wire J S) = ↑(Dist.dist a b * Real.log (Nat.card J))
def _root_.AbsoluteValue.FlexPrice.Masks :=
  ∀ {X} [Finite X] [Nonempty X] {L} {T : X → S} {r},
    (∀ i, T i = 0 ∨ T i = 1) → L.ProfileBound T r → p.val L T ≤ ↑(r * Real.log 2)
lemma _root_.AbsoluteValue.FlexPrice.push_le {X Y} [Fintype X] [Fintype Y] {L M}
    {T : X → S} {U : Y → S} : L.Push T M U → p.val M U ≤ p.val L T := fun ⟨f, hf, e⟩ => by
      apply
        p.mono_kernel <|
          Layout.Local.layoutPure_eq (hf.comp (L.local_fst M)) <| L.local_snd M
      grind
      exact fun y => by simpa using e (fun ξ₁ => if ξ₁ = y then 1 else 0) |>.symm
def _root_.AbsoluteValue.FlexPrice.capPrice (s : Finset Plane) :=
  p₁.real Finset.sh.infer2 (Function.tensorShared s I S) / Real.log 2
variable [Nonempty I]
lemma _root_.Flat.Cap.price_val s :
    p₁.val (Finset.sh s I) (Function.tensorShared s I S) = ↑(p₁.capPrice I s * Real.log 2) := by
  simpa [AbsoluteValue.FlexPrice.capPrice, Flat.log_two.ne'.div_mul_cancel₀] using
      p₁.val_eq_real.infer1 (Function.ne_iff.mpr ⟨fun _ => Classical.arbitrary I, by simp
      [Function.tensorShared]⟩)
def _root_.Flat.Cap.bits_mul : bits I * Real.log 2 = Real.log (Fintype.card I) := by
  rw [Flat.bits_log, Nat.card_eq_fintype_card]
variable [CharZero S] (hp : p.Masks) (hw : p.capWires) {p}
include hp hw
lemma _root_.AbsoluteValue.FlexPrice.capWires.pays : Function.Pays I (p.capPrice I) :=
    fun s t a b c h n r m => by
  let D := n.Fin → I
  let u := Insert.insert c s
  let j (x : s) : u := .mk _ x.property.mem_insert_of_mem
  let : u := .mk c <| Finset.mem_insert_self.infer2
  have sites w : w = this ∨ ∃ x, w = j x :=
    Finset.mem_insert.mp w.property |>.imp Subtype.ext (.intro ⟨_, ·⟩ rfl)
  let test (z : (u → D) × D × D) :=
    m.test (z.1 (j (.mk a h.left))) z.2.1 (z.1 (j (.mk b h.right))) z.2.2 (z.1 this)
  let k z : S := if test z then 1 else 0
  let L := a.capOutput u b D
  have : L.ProfileBound k r
  exact
    m.bound (L := L) (fun _ _ e => e.1 _ rfl) (fun _ _ e => e.2.1 rfl)
      (fun _ _ e => e.1 _ rfl) (fun _ _ e => e.2.2 rfl) fun _ _ e => e.1 this rfl
  have le := hp fun _ => by
    unfold k; split <;> simp this
  have : L.Local ((s.sh D).prod L) fun z => (fun i => z.1 <| j i, z) := fun _ _ _ e =>
    ⟨fun xc => e.1 (j xc), e⟩
  have :=
    p.val_le_of_pull (T := Function.tensorTmul (Function.tensorShared _ _ S) k) (U :=
        Function.tensorTmul (Function.tensorShared _ _ S) (wire D S)) this <|
      by
      refine fun ⟨y, x, z⟩ => .symm ?_
      simp only [k, test, Function.tensorShared, Tensor.tmul_apply, wire, ite_mul, one_mul,
        MulZeroClass.zero_mul, ← ite_and]
      congr 1
      refine propext <| .intro ?_ ?_
      intro ⟨hy, hm⟩
      rw [hy.infer1, m.diag] at hm
      have e w : y w = y (j <| .mk b h.right)
      rcases sites w with rfl | ⟨x, rfl⟩
      tauto
      tauto
      simp_all
      refine fun ⟨hy, h⟩ => ⟨fun _ _ => hy.infer2, ?_⟩
      rw [hy.infer1, m.diag]
      tauto
  simp [L, p.val_tmul] at this
  have drop :
    Layout.Push ((Insert.insert c s).sh D) (Function.tensorShared _ _ S) (t.sh D)
      (Function.tensorShared _ _ S)
  have := h.ne.to_subtype
  have := h.ne.mono h.sub |>.to_subtype
  use fun x i => x ⟨_, h.sub i.property⟩, fun _ _ _ hx i => hx ⟨_,h.sub i.property⟩
  exact fun g => by simp [Layout.sum_shared_mul]
  have := Trans.trans (add_le_add_left (p.push_le drop) _) (this.trans (le_rfl.add_le_add le))
  have label s :
    p.val (s.sh (n.Fin → I)) (Function.tensorShared _ _ S) =
      ↑(p.capPrice I s * n * Real.log 2)
  rw [(by
      refine p.val_equiv Equiv.piComm.infer1 (fun _ _ => fun _ h => fun i j t => h j t i) ?_
      intro
      simp [Function.tensorShared, Finset.prod_boole]
      grind :
      p.val .. =
        p.val (Finset.sh.infer2.pow n) (Nat.tpow (Function.tensorShared _ _ S) n)),
    p.val_tpow, Flat.Cap.price_val, WithBot.coe_nsmul.infer2.symm, nsmul_eq_mul,
    mul_comm.infer1 (n : ℝ), mul_assoc]
  rw [label, label, hw, Nat.card_eq_fintype_card, Flat.Cap.bits_mul.infer1.symm, Tensor.bits_fun,
    Nat.card_fin, WithBot.coe_add.infer2.symm, WithBot.coe_add.infer2.symm,
    WithBot.coe_le_coe] at this
  apply Flat.log_two.mul_le_mul_iff_left₀.mp
  linarith
theorem _root_.Finset.Nonempty.capLe_shared :
    s.Nonempty →
      ↑(s.flatWidth * Real.log (Fintype.card I)) ≤
        p.val (Subtype.val.layoutShared I) (Function.tensorShared s I S) := by
  intro hs
  rw [Flat.Cap.price_val, Flat.Cap.bits_mul.infer1.symm, mul_assoc.infer3.symm, WithBot.coe_le_coe,
    Flat.log_two.mul_le_mul_iff_left₀]
  have h := hw.pays I hp
  have drop : ∀ ⦃u a b⦄, _ → b ∈ u → Dist.dist a b * bits I ≤ p.capPrice I u
  intro u a b ha hb
  have :=
    p.push_le
      (by
        have : Nonempty ↥u := .intro ⟨a, ha⟩
        use fun x => (x ⟨_, ha⟩, x ⟨_, hb⟩), fun _ _ _ r => ⟨r ⟨_, ha⟩, r ⟨_, hb⟩⟩
        exact fun g => by simp [Layout.sum_shared_mul.infer1, Fintype.sum_prod_type, wire] :
        Layout.Push (Finset.sh u I) ((Function.tensorShared _ _) S) (Layout.wire a b I)
          (wire I S))
  rwa [hw, Nat.card_eq_fintype_card, Flat.Cap.bits_mul.infer1.symm, mul_assoc.infer3.symm,
    Flat.Cap.price_val, WithBot.coe_le_coe, Flat.log_two.mul_le_mul_iff_left₀] at this
  refine le_of_forall_pos_le_add fun δ hd => ?_
  have hb := Tensor.bits_nonneg I
  let localVal' := 1 + bits I
  have he : 0 < δ / localVal' := by positivity
  obtain ⟨z, hz, hw⟩ :
    ∃ z,
      (∀ x ∈ s, ‖x‖ < ‖z‖) ∧
        Finset.flatWidth (Insert.insert (-z) (Insert.insert z s)) ≤
          Dist.dist (-z) z + δ / localVal'
  let ⟨u, hu⟩ := exists_ne (0 : Plane)
  let z (r : ℝ) := r • u
  let D r g :=
    g.capSupport (Insert.insert (-z r) (Insert.insert (z r) s)) - Plane.capSupport {-z r, z r} g
  have hd r g : D r g = Max.max 0 (g.capSupport s - |r * ⟪u, g⟫|)
  unfold D
  rw [Finset.Nonempty.ins Finset.insert_nonempty.infer2, hs.ins,
    Finset.Nonempty.ins Finset.singleton_nonempty.infer1, inner_neg_left, real_inner_smul_left]
  simp only [Plane.capSupport, z, real_inner_smul_left, Finset.sup'_singleton,
    dite_eq_left Finset.singleton_nonempty.infer1]
  grind
  have :=
    ((by  rw [← MeasureTheory.integral_zero ..]
          refine
            MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
              s.capIntegrable.abs ?_
          exact
            .of_forall fun _ =>
              (Finset.capIntegrable.infer1.sub Finset.capIntegrable.infer1).aestronglyMeasurable
          refine .of_forall fun r => .of_forall fun g => ?_
          rw [hd, Real.norm_eq_abs, abs_of_nonneg le_max_left.infer2]
          exact max_le abs_nonneg.infer1 ((sub_le_self _ abs_nonneg.infer1).trans
              le_abs_self.infer1)
          refine hu.projection_ae.mono fun g hg => tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (g.capSupport s / |⟪u, g⟫|)] with r hr
          rw [hd, abs_mul, max_eq_left]
          exact sub_nonpos.mpr ((div_le_iff₀ (abs_pos.mpr hg)).mp (hr.trans le_abs_self.infer1)) :
          Filter.Tendsto (∫ g, D · g ∂Flat.Cap.μ) Filter.atTop <| 𝓝 0)).const_mul √(2 * Real.pi)
  rw [MulZeroClass.mul_zero] at this
  let ⟨r, hsmall, hr⟩ :=
    ((this.eventually (ge_mem_nhds he)).and
        (Filter.eventually_gt_atTop (s.sup' hs Norm.norm / ‖u‖))).exists
  use z r, fun x hx => Finset.le_sup' Norm.norm hx |>.trans_lt ?_, ?_
  rw [norm_smul]
  exact div_lt_iff₀ (norm_pos_iff.mpr hu) (hr.trans_le le_abs_self.infer1)
  rwa [Plane.width_pair.infer2.symm, Flat.Cap.width_eq, Flat.Cap.width_eq,
    sub_le_iff_le_add'.symm, mul_sub.infer3.symm, ←
    MeasureTheory.integral_sub Finset.capIntegrable.infer1 Finset.capIntegrable.infer1]
  let t := Insert.insert z s
  let u := Insert.insert (-z) t
  let := fun x hx => hz x hx |>.le
  linarith [h.insert_le hs this,
    h.insert_le (s := t) (z := -z) Finset.insert_nonempty.infer2 <|
      by
      simp [t]
      assumption,
    hw.mul_le_mul_of_nonneg_right hb, @drop u (-z) z (by grind) (by grind),
    div_mul_cancel₀ δ <| show localVal' ≠ 0 by positivity]
end
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.ExtendedRiemannHypothesis.ColdPrice.height [Field S] [NumberField S]
    (H : ExtendedRiemannHypothesis.ColdPrice S) :=
  ∀ {X} [Finite X] L {T : X → S},
    T ≠ 0 →
      (∀ x, IsIntegral ℤ <| T x) →
        ∀ (s : Finset <| FinPlace S) (a : FnR s) {δ},
          0 < δ →
            (∃ᶠ n : ℕ in Filter.atTop,
                ∀ v,
                  ∃ Z,
                    H.val (L.pow n) Z ≤ ↑(n * (H.real L T - δ)) ∧
                      ∀ x, v.val.abv ((n.tpow T - Z) x) ≤ Real.exp (n * a v)) →
              0 ≤ ∑ v, v.val.place.weight * a v + T.priceArch
def _root_.Function.Price.HeightInput :=
  ∀ K [Field K] [NumberField K], ∃ H : ExtendedRiemannHypothesis.ColdPrice K, H.height
variable {X₁ R : Type}
section
  -- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Extract.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Minorant.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Score.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
section
variable {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] (f₁) (x : A) {f : FnR A} {g}
  (hf : ∀ x, 0 ≤ f x)
def _root_.Function.offers (f : FnR A) x :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → A), ∑ i, y i = x ∧ r = ∑ i, f (y i)}
def _root_.Function.hull :=
  InfSet.sInf <| Function.offers f₁ x
lemma _root_.ExtendedRiemannHypothesis.Envelope.single_mem_offers :
  f₁ x ∈ Function.offers f₁ x := ⟨Unit, inferInstance, x, by simp⟩
lemma _root_.ExtendedRiemannHypothesis.Envelope.offers_nonempty :
    Function.offers f₁ x |>.Nonempty :=
  .intro _ <| ExtendedRiemannHypothesis.Envelope.single_mem_offers ..
include hf
lemma _root_.ExtendedRiemannHypothesis.Envelope.offers_lower x : 0 ∈ lowerBounds (f.offers x) := by
  rintro _ ⟨I, _, y, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => hf.infer1
lemma _root_.ExtendedRiemannHypothesis.Envelope.hull_glb x : IsGLB (f.offers x) (f.hull x) :=
  isGLB_csInf (ExtendedRiemannHypothesis.Envelope.offers_nonempty ..)
    ⟨_, ExtendedRiemannHypothesis.Envelope.offers_lower hf _⟩
lemma _root_.ExtendedRiemannHypothesis.Envelope.hull_nonneg x : 0 ≤ f.hull x :=
  ExtendedRiemannHypothesis.Envelope.hull_glb hf _ |>.2
    (ExtendedRiemannHypothesis.Envelope.offers_lower hf _)
lemma _root_.ExtendedRiemannHypothesis.Envelope.hull_le x : f.hull x ≤ f x :=
  ExtendedRiemannHypothesis.Envelope.hull_glb hf _ |>.1
    (ExtendedRiemannHypothesis.Envelope.single_mem_offers ..)
lemma _root_.ExtendedRiemannHypothesis.Envelope.hull_zero : f.hull 0 = 0 := by
  refine
    le_antisymm (ExtendedRiemannHypothesis.Envelope.hull_glb hf _ |>.1 ?_)
      (ExtendedRiemannHypothesis.Envelope.hull_nonneg hf _)
  exact ⟨Empty, inferInstance, 0, by tauto⟩
lemma _root_.ExtendedRiemannHypothesis.Envelope.hull_sum_le {I} s (x : I → A) :
    f.hull (∑ i ∈ s, x i) ≤ ∑ i ∈ s, f.hull (x i) := by
  refine
    s.apply_prod_le_sum_apply (α := Multiplicative A) _
      (ExtendedRiemannHypothesis.Envelope.hull_zero hf).le fun _ _ => ?_
  apply
    (ExtendedRiemannHypothesis.Envelope.hull_glb hf _ |>.add
        (ExtendedRiemannHypothesis.Envelope.hull_glb hf _)).2
  rintro _ ⟨_, ⟨I, _, z, rfl, rfl⟩, _, ⟨J, _, u, rfl, rfl⟩, rfl⟩
  exact
    ExtendedRiemannHypothesis.Envelope.hull_glb hf _ |>.1
      (.intro _ <| .intro inferInstance
        ⟨Sum.elim z u, by
          simp
          rfl⟩)
lemma _root_.AddMonoidHom.hull_map_le_mul (hg : ∀ y, 0 ≤ g y) (e : A →+ B) {r} (hr : 0 ≤ r)
    (h : ∀ x, g (e x) ≤ r * f x) x : Function.hull g (e x) ≤ r * f.hull x := by
  apply (ExtendedRiemannHypothesis.Envelope.hull_glb hf _ |>.mul_left hr).2
  rintro _ ⟨_, ⟨I, _, y, rfl, rfl⟩, rfl⟩
  simp [Finset.mul_sum,
    Trans.trans (ExtendedRiemannHypothesis.Envelope.hull_sum_le hg ..)
        (Finset.sum_le_sum fun _ _ =>
          Trans.trans (ExtendedRiemannHypothesis.Envelope.hull_le hg _) h.infer1)]
end
open Topology
section
variable {M} [CommMonoid M] {p q : FnR M}
def _root_.Function.OrbitCone (p q : FnR M) :=
  ∀ {I : Type} [Fintype I] a (b : FnR I) x (y : I → M),
    (∀ t, a * p (x * t) ≤ ∑ i, b i * p (y i * t)) → a * q x ≤ ∑ i, b i * q (y i)
section
variable (h : p.OrbitCone q)
include h
lemma _root_.Function.OrbitCone.coeff_le {a b x y} (hh : ∀ t, a * p (x * t) ≤ b * p (y * t)) :
    a * q x ≤ b * q y := by simpa using h a (Function.const Unit b) x y (by simpa)
lemma _root_.Function.OrbitCone.le_mul {b x y} (hh : ∀ t, p (x * t) ≤ b * p (y * t)) :
    q x ≤ b * q y :=
  one_mul q x ▸ h.coeff_le (by simpa)
def _root_.Function.OrbitCone.le {x y} (hh : ∀ t, p (x * t) ≤ _) :=
  one_mul (q y) ▸ h.le_mul (by simpa)
lemma _root_.Function.OrbitCone.bound (hq : q 1 = 1) {x b} (hh : ∀ t, p (x * t) ≤ b * p t) :
    q x ≤ b :=
  mul_one b ▸ hq ▸ h.le_mul (by grind)
lemma _root_.Function.OrbitCone.nonneg (hp : ∀ x, 0 ≤ p x) x : 0 ≤ q x := by
  rw [← one_mul q, ← MulZeroClass.zero_mul <| q x]
  exact h.coeff_le <| by simp_all
end
lemma _root_.Function.orbitConeRefl (p : FnR M) : p.OrbitCone p := @fun I _ a b x y h => by
  simpa using h 1
lemma _root_.Function.OrbitCone.shift (h : p.OrbitCone q) z :
    p.OrbitCone fun ξ₁ => q (ξ₁ * z) := fun a b x y hh =>
  by
  apply h
  grind [mul_assoc]
lemma _root_.Function.OrbitCone.trans {r} : p.OrbitCone q → q.OrbitCone r → p.OrbitCone r :=
  fun h g => fun a b x y hh => g a b x y (h.shift · a b x y hh)
def _root_.Function.orbitConeSlice (p : FnR M) :=
  {q | p.OrbitCone q ∧ q 1 = 1}
lemma _root_.Function.OrbitCone.compact (hn : ∀ x, 0 ≤ p x)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) : p.orbitConeSlice.IsCompact := by
  choose C h using hb
  exact
    (isCompact_univ_pi fun x => CompactIccSpace.isCompact_Icc).of_isClosed_subset
      ((by  simp [Function.OrbitCone, Set.ofPred_forall]
            repeat'
              apply isClosed_iInter
              intro
            apply isClosed_le
            fun_prop
            fun_prop : IsClosed {q | Function.OrbitCone.infer2}).inter
        (isClosed_eq (continuous_apply 1) continuous_const)) fun _ hq x _ =>
      ⟨Function.OrbitCone.nonneg hq.1 hn x, Function.OrbitCone.bound hq.1 hq.2 <| h x⟩
variable (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1) (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t)
def _root_.Eq.orbitConeStep x :
    ∃ q ∈ p.orbitConeSlice,
      (∀ y, q (x * y) = q x * q y) ∧ ∀ b, q x < b → ∀ᶠ n in Filter.atTop, p (x ^ n) < b ^ n := by
  let := {a | ∃ r, p.OrbitCone r ∧ p ≤ r ∧ ∀ y, r (x * y) ≤ a * r y}
  let m := InfSet.sInf this
  let ⟨C, hC⟩ := hb x
  have ne : this.Nonempty := .intro C <| .intro p ⟨p.orbitConeRefl, le_rfl, hC⟩
  have lo : 0 ∈ this.lowerBounds := fun a ⟨r, _, hr, h⟩ => by
    exact
    nonneg_of_mul_nonneg_left (Trans.trans hn.infer1 (Trans.trans hr.infer1 (h 1))) <| by
      linarith [hr 1]
  suffices goal : (p.orbitConeSlice ∩ ⋂ y, {q | q (x * y) = m * q y}).Nonempty
    by
    let ⟨q, hq, e⟩ := goal

    have := by simpa [hq.2] using (Set.mem_iInter.mp e) 1
    refine ⟨q, hq, by simp_all, fun b h => ?_⟩
    rw [this] at h
    let ⟨a, ⟨r, ho, hr, g⟩, ha⟩ := exists_lt_of_csInf_lt ne h
    have := lo ⟨r, ho, hr, g⟩
    have pos := Trans.trans this ha
    filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (this.div_nonneg pos.le)
                (pos.div_lt_one.mpr ha)).mul_const
            _).eventually
        (gt_mem_nhds (by simp : 0 * r 1 < 1))] with
      n h
    rw [div_pow, div_mul_eq_mul_div, div_lt_one (pos.pow_pos n)] at h
    apply h.lt_of_le_of_lt.infer1
    apply le_trans hr.infer1
    clear h
    induction n
    simp
    rename_i ih
    simpa [pow_succ', mul_assoc] using g.infer1.trans (ih.mul_le_mul_of_nonneg_left this)
  apply
    (Function.OrbitCone.compact hn hb).inter_iInter_nonempty _ fun _ =>
      isClosed_eq (by fun_prop) <| by fun_prop
  intro s
  let Y := Insert.insert 1 s
  have approx ε (he : 0 < ε) :
    ∃ q ∈ p.orbitConeSlice,
      (∀ y, q (x * y) ≤ (m + ε) * q y) ∧ (m - ε) * Y.sum q ≤ ∑ y ∈ Y, q (x * y)
  let ⟨a, ⟨r, ho, hr, g⟩, ha⟩ := exists_lt_of_csInf_lt ne (he.lt_add_of_pos_right m)
  let T z := ∑ y ∈ Y, r (z * y)
  have hT z := by
    simpa using
      Trans.trans (hr _)
        (Finset.single_le_sum (f := (fun ξ₁ => r (z * ξ₁))) (fun y _ => ho.nonneg hn _)
          (s.mem_insert_self 1))
  let ⟨z, hz⟩ :=
    Classical.not_forall.mp fun h =>
      (he.sub_lt_self m).not_ge
        (csInf_le ⟨0, lo⟩
          <| .intro T
            <| .intro (@fun I _ c d u v h => by
              simp [T, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_le_sum fun y _ => ho.shift y c d u v h)
            <| .intro hT h)
  have : 0 < r z
  by_contra! h
  have this y : r (y * z) = 0 :=
    (hb y).elim fun B hB => by
    apply le_antisymm _ (ho.nonneg hn _)
    simpa [h.le_antisymm (ho.nonneg hn _)] using Function.OrbitCone.le_mul (ho.shift z) (y := 1)
        (by simpa)
  simp [T, mul_comm z, mul_right_comm x z, this] at hz
  refine ⟨fun t => r (t * z) / r z, ⟨?_, by simp [this.ne']⟩, .intro ?_ ?_⟩
  intro I _ c d u v h
  simp [mul_div_assoc.infer3.symm, Finset.sum_div.infer3.symm]
  gcongr
  exact ho.shift z c d u v h
  intro
  simp [mul_div_assoc.infer3.symm, mul_assoc]
  grw [g, ha]
  exact ho.nonneg hn _
  simp [Finset.sum_div.infer3.symm, mul_div_assoc.infer3.symm]
  gcongr
  simpa [T, mul_comm z, mul_right_comm x z] using hz.le_of_not_ge
  choose! r hr hle hge using approx
  have := Ultrafilter.of_le <| 𝓝[>] (0 : ℝ)
  have hp := eventually_mem_nhdsWithin.filter_mono this
  have h0 := Filter.tendsto_id'.mpr <| this.trans nhdsWithin_le_nhds
  let ⟨q, hq, h⟩ :=
    (Function.OrbitCone.compact hn hb).ultrafilter_le_nhds (Ultrafilter.map r _)
      (Filter.le_principal_iff.mpr (hp.mono hr))
  have := tendsto_pi_nhds.mp h
  have up y := by
    simpa using
      le_of_tendsto_of_tendsto (this _) ((h0.const_add m).mul (this y)) (hp.mono (by solve_by_elim))
  have := by
    simpa using
      le_of_tendsto_of_tendsto ((h0.const_sub m).mul (Y.tendsto_finsetSum fun y _ => this y))
        (Y.tendsto_finsetSum (by solve_by_elim)) (hp.mono hge)
  rw [Finset.mul_sum] at this
  use q, hq,
    Set.mem_iInter₂.mpr fun y hy =>
      Finset.sum_eq_sum_iff_of_le (fun y _ => up y)
        (le_antisymm (Finset.sum_le_sum (by solve_by_elim)) this) y hy.mem_insert_of_mem
lemma _root_.Function.OrbitCone.inherit_eq {x a} (h : p.OrbitCone q)
    (e : ∀ z, p (x * z) = a * p z) y : q (x * y) = a * q y := by
  apply le_antisymm <| h.le_mul fun z => by grind
  exact one_mul (q (x * y)) ▸ h.coeff_le fun z => by grind
def _root_.Function.OrbitCone.extract x :
    ∃ q : M →* ℝ, p.OrbitCone q ∧ ∀ b, q x < b → ∀ᶠ n in Filter.atTop, p (x ^ n) < b ^ n := by
  let ⟨q, ⟨hq, e, g⟩⟩ := hu.orbitConeStep hn hb x
  let t y := {r : FnR M | ∀ z, r (y * z) = r y * r z}
  have : Function.OrbitCone .. := hq.1
  have bound {r} (h : p.OrbitCone r) y : ∃ C, ∀ z, r .. ≤ C * r z
  let ⟨C, hC⟩ := hb y
  use C
  intro z
  simpa using Function.OrbitCone.le_mul (h.shift z) (y := 1) (by simpa)
  suffices goal : (q.orbitConeSlice ∩ ⋂ y, t y).Nonempty
    by
    let ⟨r, ⟨hr, h1⟩, hm⟩ := goal
    use ⟨.mk r h1, Set.mem_iInter.mp hm⟩, this.trans hr
    simpa [by simpa [h1] using Function.OrbitCone.inherit_eq hr e 1] using g
  apply (Function.OrbitCone.compact (this.nonneg hn) (bound this)).inter_iInter_nonempty.infer1
  intro
  unfold t
  simpa [Set.ofPred_forall] using isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  intro s
  induction s using Finset.induction_on
  exact .intro q ⟨.intro q.orbitConeRefl hq.2, by simp⟩
  rename_i y _ _ ih
  let ⟨r, ⟨hr, h1⟩, old⟩ := ih
  have : Function.OrbitCone .. := this.trans hr
  let ⟨u, ⟨⟨h, h1⟩, new, _⟩⟩ := h1.orbitConeStep (this.nonneg hn) (bound this) y
  use u, ⟨Function.OrbitCone.trans hr h, h1⟩, Set.mem_iInter₂.mpr fun z hz => ?_
  rcases Finset.mem_insert.mp hz with rfl | hz
  assumption
  have := Function.OrbitCone.inherit_eq h <| Set.mem_iInter₂.mp old z hz
  intro
  rw [this, (by simpa [h1] using this 1 :)]
end
section
def _root_.Real.expW w x :=
  WithBot.expBot <| Real.scaleBot w⁻¹ x
lemma _root_.ExtendedRiemannHypothesis.Envelope.expW_add w x y :
    w.expW (x + y) = w.expW x * Real.expW w y := by
  simp [Real.expW, ExtendedRiemannHypothesis.scaleBot_add, ExtendedRiemannHypothesis.expBot_add]
lemma _root_.Real.expW_zero w : Real.expW w 0 = 1 := by simp [Real.expW]
lemma _root_.Real.expW_bot w : Real.expW w ⊥ = 0 :=
  rfl
lemma _root_.Real.expW_nonneg w x : 0 ≤ Real.expW w x :=
  WithBot.expBot_nonneg.infer1
lemma _root_.LT.lt.expW_strictMono {w} : 0 < w → StrictMono (Real.expW w) := fun hw =>
  ExtendedRiemannHypothesis.expBot_strictMono.comp (LT.lt.scaleBot_strictMono (inv_pos.mpr hw))
variable {K} [Field K] {v : AbsoluteValue K ℝ} (p : v.FlexPrice S)
variable [Finite X₁] in
abbrev _root_.Layout.chip (L : Layout S X₁) (T : X₁ → K) :=
  (L.rawOf T).obj
def _root_.AbsoluteValue.FlexPrice.envelopeRate (w : ℝ) [Finite X₁] :
    Layout S X₁ → FnR (X₁ → K) := fun L => Function.hull (w.expW <| p.val L ·)
section
variable (w) [Finite X₁] (L : Layout S X₁)
lemma _root_.ExtendedRiemannHypothesis.Envelope.rate_zero : p.envelopeRate w L 0 = 0 :=
  ExtendedRiemannHypothesis.Envelope.hull_zero fun _ => Real.expW_nonneg ..
end
variable {w : ℝ} (hw : 0 < w)
include hw
section
variable [Finite X₁] [Finite R] {L : Layout S X₁} {M : Layout S R}
  (e : (X₁ → K) →+ R → K)
def _root_.AbsoluteValue.FlexPrice.rate_map (h : ∀ T, p.val M (e T) ≤ p.val L T)
    T :=
  (e.hull_map_le_mul (fun _ => Real.expW_nonneg ..) (fun _ => Real.expW_nonneg ..) zero_le_one
        (fun x => (hw.expW_strictMono.monotone (h x)).trans_eq one_mul.infer1.symm) T).trans_eq
    one_mul.infer1
def _root_.AbsoluteValue.FlexPrice.rate_map_mul {a}
    (h : ∀ T, p.val M (e T) ≤ a + p.val L T) T :=
  e.hull_map_le_mul (fun _ => Real.expW_nonneg ..) (fun _ => Real.expW_nonneg ..)
    (Real.expW_nonneg ..)
    (fun _ =>
      (hw.expW_strictMono.monotone (h _)).trans_eq
        (ExtendedRiemannHypothesis.Envelope.expW_add ..))
    T
def _root_.AbsoluteValue.FlexPrice.rate_pull {f} (hf : M.Local L f) T :=
  p.rate_map hw ⟨.mk _ rfl, fun _ _ => rfl⟩ (fun _ => p.val_le_of_pull hf fun _ => rfl) T
lemma _root_.AbsoluteValue.FlexPrice.rate_smul L c (T : X₁ → K) :
    p.envelopeRate w L (c • T) =
      w.expW (Real.logBot (v c)) * p.envelopeRate w L T := by
  have h d U : p.envelopeRate w L (d • U) ≤ _ :=
    p.rate_map_mul hw ⟨.mk _ smul_zero.infer1, smul_add.infer1⟩ (p.val_smul L d · |>.le) U
  by_cases hc : c = 0
  simp [hc, ExtendedRiemannHypothesis.Envelope.rate_zero, Real.expW_bot]
  apply le_antisymm h.infer2
  have := mul_le_mul_of_nonneg_left (h c⁻¹ <| c • T) <| Real.expW_nonneg w (Real.logBot (v c))
  rwa [hc.inv_smul_smul₀, mul_assoc.infer3.symm,
      ExtendedRiemannHypothesis.Envelope.expW_add.infer3.symm,
      ExtendedRiemannHypothesis.logBot_mul.infer2.symm, map_mul.infer3.symm, hc.mul_inv_cancel₀,
      map_one,
    ExtendedRiemannHypothesis.logBot_one, Real.expW_zero, one_mul] at this
end
def _root_.AbsoluteValue.FlexPrice.envelope : TensorPrice.Obj K S → ℝ :=
  Quotient.lift.infer1 fun _ _ h =>
    by
    have aux {r s : TensorPrice.Raw ..} :
      r.Rel s → p.envelopeRate w r.lay r.val ≤ p.envelopeRate w s.lay s.val
    rintro (⟨e, he, h⟩ | hr)
    exact funext h ▸ p.rate_pull hw he _
    simpa [hr, ExtendedRiemannHypothesis.Envelope.rate_zero]
    exact le_antisymm (aux h) (aux h.symm)
lemma _root_.AbsoluteValue.FlexPrice.envelope_nonneg x : 0 ≤ p.envelope hw x := by
  induction x using TensorPrice.Obj.induct
  exact (ExtendedRiemannHypothesis.Envelope.hull_nonneg fun _ => Real.expW_nonneg.infer2) <| _
variable [Finite X₁]
lemma _root_.AbsoluteValue.FlexPrice.envelope_bound (L : Layout S X₁) T t :
    p.envelope hw (L.chip T * t) ≤ w.expW (p.val L T) * p.envelope hw t := by
  induction t using TensorPrice.Obj.induct
  exact
    (p.rate_map_mul hw
        ⟨.mk _ <| funext fun _ => MulZeroClass.mul_zero.infer1, fun _ _ => funext fun _ =>
            mul_add.infer3⟩
        fun _ => p.val_tmul .. |>.le)
      _
variable {q : TensorPrice.Obj K S →* ℝ} (hq : Function.OrbitCone (p.envelope hw) q)
  (L : Layout S X₁) {p hw}
include hq
lemma _root_.ExtendedRiemannHypothesis.Envelope.q_nonneg x : 0 ≤ q x :=
  hq.nonneg (p.envelope_nonneg hw) _
def _root_.Layout.q_upper T :=
  hq.bound (map_one q) (p.envelope_bound hw L T)
def _root_.ExtendedRiemannHypothesis.Envelope.minorant : v.FlexPrice S
    where
  val L T := w.scaleBot (Real.logBot (q (L.chip T)))
  ultra := p.ultra
  val_eq_bot := by
    intro X _ L T
    rw [ExtendedRiemannHypothesis.scaleBot_eq_bot, ExtendedRiemannHypothesis.logBot_eq_bot]
    constructor
    refine fun h => funext fun x => ?_
    have : w.expW (Real.logBot (v (T x))) * q 1 ≤ 1 * q (L.chip T)
    exact hq.coeff_le fun t => by
      obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
      simp
      change _ * AbsoluteValue.FlexPrice.envelopeRate .. ≤ AbsoluteValue.FlexPrice.envelopeRate ..
      rw [← p.rate_smul hw]
      exact p.rate_pull hw ((M.local_const L x).prod M.local_id) (T.tensorTmul U)
    simp [h] at this
    rwa [w.expW_bot.symm, hw.expW_strictMono.le_iff_le, le_bot_iff,
      ExtendedRiemannHypothesis.logBot_eq_bot, v.eq_zero] at this
    rintro rfl
    apply le_antisymm.infer1 <| ExtendedRiemannHypothesis.Envelope.q_nonneg hq _
    simpa [Real.expW_bot] using L.q_upper hq 0
  val_tmul L M T
    U := by
    rw [← show L.chip T * M.chip U = Layout.chip (L.prod M) (T.tensorTmul U) from rfl,
      map_mul, ExtendedRiemannHypothesis.logBot_mul, ExtendedRiemannHypothesis.scaleBot_add]
  val_smul L c
    T := by
    have he t :
      p.envelope hw (L.chip (c • T) * t) = Real.expW .. * p.envelope hw (L.chip T * t)
    obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
    change
      p.envelopeRate w _ (Function.tensorTmul _ U) =
        _ * AbsoluteValue.FlexPrice.envelopeRate ..
    rw [show Function.tensorTmul _ U = c • T.tensorTmul U from funext fun _ => mul_assoc ..,
      p.rate_smul hw]
    have : q (L.chip (c • T)) = w.expW (Real.logBot (v c)) * q (L.chip T)
    apply le_antisymm (hq.le_mul (by simp_all))
    exact one_mul (q (L.chip (c • T))) ▸ hq.coeff_le (by simp_all)
    rw [this, ExtendedRiemannHypothesis.logBot_mul, ExtendedRiemannHypothesis.scaleBot_add,
      Real.expW, WithBot.logBot_expBot, ExtendedRiemannHypothesis.scaleBot_scaleBot,
      hw.ne'.mul_inv_cancel₀, ExtendedRiemannHypothesis.scaleBot_one]
  mono_kernel hf hi
    h :=
    hw.le.scaleBot_mono <|
      LE.le.logBot_mono (ExtendedRiemannHypothesis.Envelope.q_nonneg hq _) <|
        by
        rename_i X Y _ _ L M T U f
        exact hq.le fun t => by
          obtain ⟨@⟨Z, _, N, V⟩, rfl⟩ := t.exists_rep
          change p.envelopeRate w _ (U.tensorTmul V) ≤ AbsoluteValue.FlexPrice.envelopeRate ..
          let : (X × Z → K) →+ Y × Z → K :=
            { toFun A yz := ∑ x, A (x, yz.2) * f (x, yz.1)
              map_zero' := by simp [funext_iff]
              map_add' := by simp [funext_iff, add_mul, Finset.sum_add_distrib] }
          rw [show U.tensorTmul V = this (T.tensorTmul V) from
              funext fun yz => by
                let ⟨y, z⟩ := yz
                rw [Tensor.tmul_apply, h, Finset.sum_mul]
                exact rfl.sum_congr fun _ _ => mul_right_comm.infer3]
          apply p.rate_map hw this
          intro
          exact
            p.val_le_of_pull_contract L (fun t => (t.2, t.1.2)) _ fun _ => by simp_all
              (hf.pull
                (fun _ => by simp_all :
                  ((M.prod N).prod L).Local (L.prod M) fun t => (t.2, t.1.1)))
              (by solve_by_elim) fun _ => rfl
end
variable [Field R] (v₁ : AbsoluteValue R ℝ)
def _root_.AbsoluteValue.logSup (T : S → R) :=
  ⨆ x, Real.logBot (v₁ (T x))
variable [Finite S]
lemma _root_.AbsoluteValue.entry_le_logSup T (x : S) :
    Real.logBot (v₁ (T x)) ≤ v₁.logSup T :=
  Finite.le_ciSup (fun x => Real.logBot (v₁ _)) x
def _root_.AbsoluteValue.logSup_le {T : S → R} {a} : (∀ x, Real.logBot (v₁ (T x)) ≤ a) →
    v₁.logSup T ≤ a :=
  ciSup_le'
section
variable (H : ExtendedRiemannHypothesis.ColdPrice R) {v : AbsoluteValue R ℝ}
  (p : v.FlexPrice Plane)
def _root_.ExtendedRiemannHypothesis.ColdPrice.BelowCost :=
  ∀ {X} [Finite X] L (T : X → R), p.val L T ≤ H.val L T + v.logSup T
def _root_.ExtendedRiemannHypothesis.ColdPrice.envelopeAdmissible :=
  H.BelowCost p ∧ ∀ s, s.Nonempty → p.Fold s s.flatWidth
abbrev _root_.ExtendedRiemannHypothesis.ColdPrice.Points v :=
  { p : AbsoluteValue.FlexPrice Plane v // H.envelopeAdmissible p }
instance : CompactSpace (H.Points v) := by
  apply (isCompact_iff_compactSpace (s := {p | H.envelopeAdmissible p})).mp
  refine ((by refine ⟨AbsoluteValue.FlexPrice.isEmbedding_pointwise, isClosed_iff_frequently.mpr
      fun y hy => ?_⟩
              have := Filter.comap_neBot_iff_frequently.2 hy
              exact
                (.intro ((by constructor <;> simp : Filter.Model.infer2).flexPriceOfTendsto
                    (fun _ => tendsto_const_nhds) id _ fun L T =>
                    tendsto_pi_nhds.mp
                        (Filter.tendsto_comap :
                          Filter.Tendsto AbsoluteValue.FlexPrice.pointwise ..) <|
                      Layout.rawOf.infer2)
                  rfl) :
              IsClosedEmbedding AbsoluteValue.FlexPrice.pointwise).isCompact_preimage <|
          isCompact_univ_pi fun r =>
            CompactIccSpace.isCompact_Icc (b :=
              H.val r.lay r.val + v.logSup r.val)).of_isClosed_subset
      ?_ fun p hp r => fun _ => .intro bot_le <| hp.1 ..
  simp [ExtendedRiemannHypothesis.ColdPrice.envelopeAdmissible,
    ExtendedRiemannHypothesis.ColdPrice.BelowCost, AbsoluteValue.FlexPrice.Fold, Set.ofPred_and,
    Set.ofPred_forall]
  apply IsClosed.inter.infer1 <| isClosed_iInter fun s => isClosed_iInter fun hs => ?_
  repeat'
    apply isClosed_iInter
    intro
  apply isClosed_le <;> fun_prop
  exact
    isClosed_le AbsoluteValue.FlexPrice.continuous_val.infer2
      ((LE.le.continuous_soft (H.width_nonneg s hs)).comp
        (continuous_pi fun _ => AbsoluteValue.FlexPrice.continuous_val.infer2))
variable (hv : IsNonarchimedean v) {H p}
lemma _root_.Layout.envelopeUpper (hp : ExtendedRiemannHypothesis.ColdPrice.BelowCost H p) L
    {T : S → R} (h : ∀ x, v (T x) ≤ 1) : p.val L T ≤ H.val L T :=
  Trans.trans (hp ..)
    (add_le_of_nonpos_right
      (v.logSup_le fun x =>
        Trans.trans (LE.le.logBot_mono v.nonneg.infer1 h.infer1)
          ExtendedRiemannHypothesis.logBot_one))
lemma _root_.ExtendedRiemannHypothesis.Envelope.admissible_of_crude :
    H.BelowCost p →
      (∀ s, s.Nonempty → p.Crude s) →
        ExtendedRiemannHypothesis.ColdPrice.envelopeAdmissible H p := fun hp hc => by
          use hp, fun s hs => (hc s hs).fold_of_shared hs (H.width_nonneg _ hs) fun I => ?_
          intros
          have := hs.to_subtype
          simpa [H.val_shared] using
            Layout.envelopeUpper hp (Subtype.val.layoutShared I) (T := Function.tensorShared s I R)
              fun _ => by grind [Function.tensorShared]
end
/-!# Product formula inequality for admissible flexible prices

Fix the setting for the product formula inequality: a cold price
with the height property, a finite set of finite places, and a
positive thermal parameter.

Our point space consists of a choice of admissible flexible price
for each selected place. Assertions provided by the height property,
applied to the decompositions coming from `exists_approx`, imply
that each nonzero integral test tensor gives a score (on our point
space), the desired product formula expression, that wins — i.e.
is nonnegative — somewhere.

This would be enough if our points were actual collections of
`Price`s. As it stands we don't have the direct sum **lower**
bound; in subsequent files we upgrade to that.

Some code for the rescaled absolute value adapted from
`OAI.NumberTheory.Transcendence.Arith.Place.Defs`.
-/
structure _root_.ExtendedRiemannHypothesis.Envelope.Setting K [Field K]
    [NumberField K] where
  H : ExtendedRiemannHypothesis.ColdPrice K
  height : H.height
  s : Finset <| FinPlace K
  t : ℝ
  pos : 0 < t
variable [NumberField R] (C : ExtendedRiemannHypothesis.Envelope.Setting R) (v : C.s)
lemma _root_.ExtendedRiemannHypothesis.Envelope.Setting.ultra_aux :
    IsNonarchimedean (v.val.abv · ^ C.t) := fun x y => by
      rcases le_max_iff.mp (v.val.isNonarchimedean ..) with h | h
      exact le_max_of_le_left <| Real.rpow_le_rpow v.val.abv.nonneg.infer1 h C.pos.le
      exact le_max_of_le_right <| Real.rpow_le_rpow v.val.abv.nonneg.infer1 h C.pos.le
def _root_.ExtendedRiemannHypothesis.Envelope.Setting.av : AbsoluteValue R ℝ
    where
  toFun x := _
  map_mul' := by simp [Real.mul_rpow]
  nonneg' x := by positivity
  eq_zero' := by simp [C.pos.ne']
  add_le' _ _ := C.ultra_aux v |>.add_le fun _ => by positivity
lemma _root_.ExtendedRiemannHypothesis.Envelope.Setting.av_apply x :
    C.av v x = v.val.abv x ^ C.t :=
  rfl
abbrev _root_.ExtendedRiemannHypothesis.Envelope.Setting.Space :=
  (v : C.s) → C.H.Points (C.av v)
variable {X} [Finite X]
section
variable (L) (T : X → R)
def _root_.ExtendedRiemannHypothesis.Envelope.Setting.gap v (p : C.Space) :=
  (p v).val.real L T - C.H.real L T
def _root_.ExtendedRiemannHypothesis.Envelope.Setting.balance p :=
  ∑ v, v.val.place.weight * C.gap L T v p
def _root_.ExtendedRiemannHypothesis.Envelope.Setting.score p :=
  C.balance L T p + C.t * T.priceArch
end
variable (L : Layout Plane X)
@[fun_prop]
lemma _root_.ExtendedRiemannHypothesis.Envelope.Setting.continuous_balance T :
    Continuous <| C.balance L T := by
  unfold ExtendedRiemannHypothesis.Envelope.Setting.balance
    ExtendedRiemannHypothesis.Envelope.Setting.gap
  fun_prop
def _root_.ExtendedRiemannHypothesis.Envelope.Setting.scores : AddSubmonoid <| C.Space → ℝ
    where
  carrier :=
    {f |
      ∃ (X : Type) (_ : Finite X) (L : _) (T : X → R),
        T ≠ 0 ∧ (∀ x, IsIntegral ℤ <| T x) ∧ C.score L T = f}
  add_mem' := by
    rintro _ _ ⟨X, _, L, T, hT, ht, rfl⟩ ⟨Y, _, M, U, hU, hu, rfl⟩
    use X × Y, inferInstance, L.prod M, T.tensorTmul U, hT.tmul_ne_zero hU, fun _ =>
      ht.infer1.mul hu.infer1
    funext p
    have add v : C.gap (L.prod M) .. = C.gap L .. + C.gap M ..
    unfold ExtendedRiemannHypothesis.Envelope.Setting.gap
    rw [p v |>.val.real_tmul L M hT hU, C.H.real_tmul L M hT hU, add_sub_add_comm]
    have : Function.priceArch (T.tensorTmul U) = T.priceArch + U.priceArch
    unfold Function.priceArch
    rw [Finset.sum_add_distrib.symm]
    congr with v
    rw [Function.Price.archEu_tmul, Real.log_mul (hT.archEu_pos v) (hU.archEu_pos v), mul_add]
    simp [ExtendedRiemannHypothesis.Envelope.Setting.score,
      ExtendedRiemannHypothesis.Envelope.Setting.balance, add, this, mul_add,
      Finset.sum_add_distrib, add_add_add_comm.infer1]
  zero_mem' := by
    use Unit, inferInstance, .subsingle .., 1, one_ne_zero, fun _ => isIntegral_one
    funext
    simp [ExtendedRiemannHypothesis.Envelope.Setting.score, Function.priceArch,
      Function.Price.archEu_unit]
    simp [ExtendedRiemannHypothesis.Envelope.Setting.balance,
      ExtendedRiemannHypothesis.Envelope.Setting.gap, AbsoluteValue.FlexPrice.real,
      show (1 : Unit → R) = fun _ => 1 from rfl, AbsoluteValue.FlexPrice.val_one]
theorem _root_.ExtendedRiemannHypothesis.Envelope.Setting.win {f} :
    f ∈ C.scores → ∃ p, 0 ≤ f p := by
  rintro ⟨X, _, L, T, hT, ht, rfl⟩
  have aux z :
    ∃ p : C.H.Points (C.av z),
      ∀ δ,
        0 < δ →
          ∀ᶠ n in Filter.atTop,
            ∃ Z,
              C.H.val (L.pow n) Z ≤ ↑(n * (C.H.real L T - δ)) ∧
                (C.av z).logSup (n.tpow T - Z) ≤
                  ↑(n * (p.val.real L T - C.H.real L T + 2 * δ))
  let v := C.av z
  let s := Insert.insert 0 L.finite_supp.toFinset
  let ⟨w, hw⟩ := NoMaxOrder.exists_gt s.flatWidth
  have hss : s.Nonempty := Finset.insert_nonempty.infer2
  have hpos := Trans.trans (C.H.width_nonneg _ hss) hw
  have dist {I : Type} [Finite I] (a : WithBot ℝ) (g : I → WithBot ℝ) :
    a + ⨆ i, g i = ⨆ i, a + g i := by
    simp only [Finset.sup_univ_eq_ciSup.infer1.symm]
    exact Finset.apply_sup_eq_sup_comp_of_linearOrder _ (monotone_id.const_add a) (by simp)
  have sum {I} [Fintype I] {t : I → R} {a} (h : ∀ i, Real.logBot (v (t i)) ≤ a) :
    Real.logBot (v (∑ i, t i)) ≤ a := by
    rcases isEmpty_or_nonempty I
    simp
    let ⟨i, _, hi⟩ := (C.ultra_aux z).finset_image_add_of_nonempty t Finset.univ_nonempty
    exact Trans.trans (LE.le.logBot_mono v.nonneg.infer1 hi) (h i)
  let raw : v.FlexPrice Plane :=
    { ultra := C.ultra_aux z
      val L T := C.H.val L T + v.logSup T
      val_eq_bot := @fun I _ _ _ => by
        simp [C.H.val_eq_bot, AbsoluteValue.logSup, ← Finset.sup_univ_eq_ciSup, funext_iff]
      val_tmul L M T
        U := by
        rw [C.H.val_tmul, add_add_add_comm]
        congr
        unfold AbsoluteValue.logSup
        rw [ciSup_prod Finite.bddAbove_range.infer1]
        simp_rw [Tensor.tmul_apply, map_mul, ExtendedRiemannHypothesis.logBot_mul, dist.infer2.symm]
        rw [add_comm, dist]
        simp [add_comm]
      val_smul L c
        T := by
        rw [C.H.val_smul]
        by_cases hc : c = 0
        simp [hc]
        simp [hc.trivAV_eq_one, AbsoluteValue.logSup, ExtendedRiemannHypothesis.logBot_mul,
          ← dist, add_left_comm]
      mono_kernel hk hi
        h := by
        apply
          add_le_add
            (C.H.mono_kernel hk (fun _ => ExtendedRiemannHypothesis.trivAV_le_one.infer1) h)
        refine v.logSup_le fun _ => ?_
        rw [h]
        apply sum
        intro
        simp
        exact
          Trans.trans
            (LE.le.logBot_mono (by positivity) (mul_le_of_le_one_right v.nonneg.infer1 hi.infer1))
            (AbsoluteValue.entry_le_logSup ..) }
  let localVal := hpos.expW_strictMono
  let ⟨q, hq, hg⟩ :=
    Function.OrbitCone.extract (raw.envelope_nonneg hpos)
      (by
        apply le_antisymm
        apply
          (ExtendedRiemannHypothesis.Envelope.hull_le (fun _ => Real.expW_nonneg.infer2) _).trans_eq
        rw [raw.val_one, Real.expW_zero]
        apply ExtendedRiemannHypothesis.Envelope.hull_glb (fun _ => Real.expW_nonneg.infer2) _ |>.2
        rintro _ ⟨I, _, U, h, rfl⟩
        have := h.congrFun ()
        simp at this
        rcases isEmpty_or_nonempty I
        simp_all
        let ⟨i, _, hi⟩ :=
          raw.ultra.finset_image_add_of_nonempty (fun xc => U xc ()) Finset.univ_nonempty
        rw [this, map_one] at hi
        apply
          le_trans _ ((Finset.single_le_sum fun _ _ => Real.expW_nonneg.infer2) (Finset.mem_univ i))
        exact
          w.expW_zero ▸
            localVal.monotone
              ((ExtendedRiemannHypothesis.logBot_one.symm.trans_le
                    (zero_le_one.logBot_mono hi)).trans
                raw.entry_le_val.infer3))
      fun x => by
        induction x using TensorPrice.Obj.induct
        rename_i r
        exact .intro _ <| raw.envelope_bound hpos r.lay r.val
      (L.chip T)
  have eq {Y} [Finite Y] (L : Layout Plane Y) U :
    w.expW ((ExtendedRiemannHypothesis.Envelope.minorant hq).val L U) = q (L.chip U)
  simp [ExtendedRiemannHypothesis.Envelope.minorant, Real.expW,
    ExtendedRiemannHypothesis.scaleBot_scaleBot, hpos.ne'.inv_mul_cancel₀,
    LE.le.expBot_logBot <| ExtendedRiemannHypothesis.Envelope.q_nonneg hq _]
  use
    ⟨ExtendedRiemannHypothesis.Envelope.minorant hq,
      by
      apply ExtendedRiemannHypothesis.Envelope.admissible_of_crude
      intro _ _ _ _
      rw [localVal.le_iff_le.symm, eq]
      exact Layout.q_upper hq ..
      intro _ _
      apply AbsoluteValue.FlexPrice.Fold.crude _ hpos.le
      intro _ _ _ _ M _ U
      rw [localVal.le_iff_le.symm, eq, Real.expW, hpos.ne'.expBot_soft]
      simp_rw [Real.expW.eq_def.infer2.symm, eq]
      simpa using
        hq 1 (Function.const _ 1) (M.chip (∑ i, U i)) (fun i => M.chip (U i)) <|
          by
          simp
          intro t
          obtain ⟨@⟨Y, _, M, Vv⟩, rfl⟩ := t.exists_rep
          change
            raw.envelopeRate w _ (Function.tensorTmul _ Vv) ≤
              ∑ i, AbsoluteValue.FlexPrice.envelopeRate ..
          exact
            show Function.tensorTmul (∑ i, U i) Vv = ∑ i, Function.tensorTmul (U i) Vv
                by
                ext
                simp [Finset.sum_mul] ▸
              ExtendedRiemannHypothesis.Envelope.hull_sum_le (fun _ => Real.expW_nonneg.infer2) ..⟩
  let p := ExtendedRiemannHypothesis.Envelope.minorant hq
  intro δ hδ
  filter_upwards [hg _
      (by
        rw [eq.infer2.symm, localVal.lt_iff_lt, p.val_eq_real L hT, WithBot.coe_lt_coe]
        linarith : _ < w.expW ↑(p.real L T + δ))] with
    n hn
  rw [← Layout.rawOf .. |>.power_obj n] at hn
  let ⟨_, ⟨I, _, U, hUeq, rfl⟩, h⟩ :=
    exists_lt_of_csInf_lt ExtendedRiemannHypothesis.Envelope.offers_nonempty.infer2 hn
  change ∑ i, U i = n.tpow T at hUeq
  rw [hUeq.symm]
  let b := n * (p.real L T - C.H.real L T + 2 * δ)
  let := fun i => if ↑b ≤ v.logSup (U i) then U i else 0
  use ∑ i, this i
  constructor
  apply WithBot.le_of_add_le_add_right <| WithBot.coe_ne_bot (a := b)
  apply
    le_trans
      (add_le_add
        ((by
            have h : C.H.Fold .. := C.H.val_sum_le_soft hss
            have := C.H.width_nonneg s hss
            apply h.crude this |>.fold_of_shared hss <| this.trans hw.le
            intro I _ _
            have := hss.to_subtype
            simp [C.H.val_shared]
            exact WithBot.coe_le_coe.mpr (hw.le.mul_le_mul_of_nonneg_right (by positivity)) :
            C.H.Fold.infer2) ((L.supp_pow n).trans (by simp [s])) this) le_rfl)
  rw [localVal.le_iff_le.symm, ExtendedRiemannHypothesis.Envelope.expW_add,
    WithBot.coe_add.infer2.symm]
  have e : n * (C.H.real L T - δ) + b = n * (p.real L T + δ) := by linarith
  rw [e, Real.expW, hpos.ne'.expBot_soft, Finset.sum_mul]
  apply le_trans _ h.le.trans_eq.infer1
  exact Finset.sum_le_sum fun i _ => by
    rw [Real.expW.eq_def.infer2.symm, ExtendedRiemannHypothesis.Envelope.expW_add.infer3.symm]
    apply localVal.monotone
    dsimp [this, raw]
    split
    gcongr
    simp
  simp only [Real.expW, Real.scaleBot_coe, ExtendedRiemannHypothesis.expBot_coe,
    ← Real.exp_nat_mul, mul_left_comm]
  rw [Finset.sum_sub_distrib.infer2.symm]
  refine v.logSup_le fun _ => ?_
  rw [Finset.sum_apply]
  refine sum fun i => AbsoluteValue.entry_le_logSup .. |>.trans ?_
  dsimp [this]
  split
  simp [AbsoluteValue.logSup]
  rw [sub_zero]
  exact le_of_not_ge ‹_›
  choose p hp using aux
  use p
  let a δ v := ((C.gap L T) v p + 2 * δ) / C.t
  let b δ := ∑ v, v.val.place.weight * a δ v + T.priceArch
  rw [(by
      simp [ExtendedRiemannHypothesis.Envelope.Setting.score,
        ExtendedRiemannHypothesis.Envelope.Setting.balance, b, a, mul_add, Finset.mul_sum,
        C.pos.ne'.mul_div_cancel₀, mul_left_comm C.t] :
      C.score .. = C.t * b 0)]
  refine
    mul_nonneg C.pos.le <|
      ge_of_tendsto ((by fun_prop : Continuous b).continuousWithinAt (s := Set.Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  refine C.height L hT ht C.s _ hδ <| Filter.Eventually.frequently
      <| Filter.eventually_all.mpr fun v =>
      (hp v δ hδ).mono fun n ⟨Z, hZ, he⟩ => ⟨Z, hZ, fun x => ?_⟩
  rw [mul_div_assoc.infer3.symm]
  have := Trans.trans (AbsoluteValue.entry_le_logSup _ _ x) he
  rwa [← C.pos.rpow_le_rpow_iff v.val.abv.nonneg.infer1 (by positivity), Real.exp_mul.infer2.symm,
    C.pos.ne'.div_mul_cancel₀.infer1, C.av_apply.infer2.symm, ←
    ExtendedRiemannHypothesis.logBot_le_logBot (by simp) <| by positivity,
    ExtendedRiemannHypothesis.logBot_exp]
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (A : Type*) [AddCommMonoid A]
structure _root_.ThermalPrice.ScoreSystem X where
  shift : A → X → X
  base x : shift 0 x = x
  compose a b x : shift (a + b) x = shift a (shift b x)
  score : AddSubmonoid <| X → ℝ
  stable {f} : f ∈ score → ∀ a, f ∘ shift a ∈ score
  win {f} : f ∈ score → ∃ x, 0 ≤ f x
variable {X A} (E : ThermalPrice.ScoreSystem A X)
def _root_.ThermalPrice.ScoreSystem.ScoreApprox (f : FnR X) :=
  ∀ ε,
    0 < ε →
      ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → A),
        ∃ g ∈ E.score, ∀ x, g x ≤ ∑ i, (f ((E.shift (a i)) x) + ε)
lemma _root_.ThermalPrice.ScoreSystem.score_approx {f} : f ∈ E.score → E.ScoreApprox f :=
    fun h ε he => ⟨Unit, inferInstance, inferInstance, 0, f, h, by simp [E.base, he.le]⟩
lemma _root_.ThermalPrice.ScoreSystem.add {f g} :
    E.ScoreApprox f → E.ScoreApprox g → E.ScoreApprox (f + g) := by
  intro hf hg ε he
  let ⟨I, _, ⟨_, a, ⟨F, hF, fF⟩⟩⟩ := hf.infer1 he.half_pos
  let ⟨J, _, ⟨_, b, ⟨G, hG, gG⟩⟩⟩ := hg _ he.half_pos
  use I × J, inferInstance, inferInstance, fun p => a p.1 + b p.2,
    ∑ j, F ∘ E.shift (b j) + ∑ i, G ∘ E.shift (a i),
    E.score.add_mem (E.score.sum_mem fun _ _ => E.stable hF _) <|
      E.score.sum_mem fun _ _ => E.stable hG _
  intro
  simp
  apply
    (add_le_add (Finset.sum_le_sum fun _ _ => fF.infer1) <|
        Finset.sum_le_sum fun _ _ => gG.infer1).trans
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp_rw [Finset.sum_add_distrib.symm, E.compose.infer3.symm]
  grind
def _root_.ThermalPrice.ScoreSystem.penalties [TopologicalSpace X] : AddSubmonoid <| X → ℝ
    where
  carrier := {g | _ ∧ _ ∧ ∀ x, g x ≤ 0}
  zero_mem' := ⟨E.score_approx E.score.zero_mem, continuous_const, fun _ => le_rfl⟩
  add_mem' hf
    hg := ⟨E.add hf.1 hg.1, hf.2.1.add hg.2.1, fun x => add_nonpos (hf.2.2 x) <| hg.2.2 x⟩
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable [Field X₁] {v : AbsoluteValue X₁ ℝ}
def _root_.AbsoluteValue.FlexPrice.onSites (p : v.FlexPrice S) (f : R → S) :
    v.FlexPrice R where
  val L T := p.val (L.map f) T
  ultra := p.ultra
  val_eq_bot := p.val_eq_bot
  val_tmul L M T U := by simp [p.val_tmul]
  val_smul L c T := p.val_smul ..
  mono_kernel hk hi he := p.mono_kernel (by simpa using hk.map f) hi he
def _root_.ExtendedRiemannHypothesis.ColdPrice.WireTight
    (H : ExtendedRiemannHypothesis.ColdPrice X₁) (p : v.FlexPrice Plane) :=
  ∀ a b X [Finite X] [Nonempty X],
    p.val (Layout.wire a b X) (wire X X₁) = H.val (Layout.wire a b X) (wire X X₁)
variable [NumberField X₁] (C : ExtendedRiemannHypothesis.Envelope.Setting X₁) {X} [Finite X]
def _root_.ExtendedRiemannHypothesis.Envelope.Setting.shift : Plane → C.Space → C.Space :=
  fun z p v =>
  ⟨(p v).val.onSites _, by
    have hp := (p v).property
    apply ExtendedRiemannHypothesis.Envelope.admissible_of_crude
    intro X _ L T
    by_cases h : T = 0
    simp_all
    simpa [AbsoluteValue.FlexPrice.onSites, C.H.val_eq_real _ h, C.H.translation] using
      hp.1 (L.map (· + z)) T
    intro s hs
    let := s.image (· + z)
    apply AbsoluteValue.FlexPrice.Fold.crude.infer1 (C.H.width_nonneg this hs.image.infer1)
    intro X I _ _ L hL
    apply hp.2 this hs.image.infer1
    rw [Layout.supp_map]
    grind⟩
lemma _root_.ExtendedRiemannHypothesis.Envelope.Setting.balance_shift L (T : X → X₁) p z :
    C.balance L T (C.shift z p) = C.balance (L.map (· + z)) T p := by
  simp only [ExtendedRiemannHypothesis.Envelope.Setting.balance,
      ExtendedRiemannHypothesis.Envelope.Setting.gap, C.H.translation]
  rfl
def _root_.ExtendedRiemannHypothesis.Envelope.Setting.scoreSystem :
    ThermalPrice.ScoreSystem Plane C.Space
    where
  shift := C.shift
  base
    p := funext fun _ => by
      simp [ExtendedRiemannHypothesis.Envelope.Setting.shift, AbsoluteValue.FlexPrice.onSites,
      show (·) = id from rfl]
  compose a b
    p := funext fun _ => by
      simp [ExtendedRiemannHypothesis.Envelope.Setting.shift, AbsoluteValue.FlexPrice.onSites,
      ← Layout.map_comp]
  score := C.scores
  stable hf
    z := by
    obtain ⟨X, _, L, T, hT, ht, rfl⟩ := hf
    exact ⟨X, inferInstance, L.map (· + z), T, hT, ht, funext fun _ => by simp
        [ExtendedRiemannHypothesis.Envelope.Setting.score, C.balance_shift]⟩
  win := C.win
variable (X)
abbrev _root_.ExtendedRiemannHypothesis.Envelope.Setting.wireBal a b :=
  C.balance (Layout.wire a b X) <| wire X X₁
end
variable {K} [Field K]
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable [NumberField K]
def _root_.ExtendedRiemannHypothesis.Envelope.upgrade {H} {v : AbsoluteValue K ℝ}
    (p : H.Points v) : ExtendedRiemannHypothesis.ColdPrice.WireTight H p.val → v.PlanePrice :=
  fun hw =>
  .mk p.val H.width_nonneg H.width_singleton fun hs hL hb =>
    le_antisymm (p.property.2.infer1 hs hL _) <|
      p.val.le_block_of_shared hs (H.width_nonneg _ hs)
        fun I _ _ => by
          apply hs.capLe_shared I
          intro X _ _ L k r hi tp
          exact
            Trans.trans (Layout.envelopeUpper p.property.1 _ (by grind))
              (tp H.toPrice Plane.width_pair)
          exact fun a b J _ _ => by rw [hw, H.val_wire, Plane.width_pair]
        hL hb
def _root_.ExtendedRiemannHypothesis.Envelope.Setting.samples
    (C : ExtendedRiemannHypothesis.Envelope.Setting K) (p : C.Space)
    (hw : ∀ v, C.H.WireTight (p v).val) (v : C.s) : C.H.Sample (RingHom.id K) C.t v :=
  ⟨_, ExtendedRiemannHypothesis.Envelope.upgrade _ (hw v), C.av_apply v, fun L _ =>
    Layout.envelopeUpper (p v).property.1 L⟩
theorem _root_.ExtendedRiemannHypothesis.Envelope.localProductFormula_of_height :
    Function.Price.HeightInput → Function.Price.LocalProductFormula := @fun h K _ _ => by
  let ⟨H, height⟩ := h K
  use H, @fun X _ L T hT h s t ht => by
    let C : ExtendedRiemannHypothesis.Envelope.Setting K := .mk H height s t ht
    let := C.score L T
    have cf : Continuous this := C.continuous_balance.infer2 |>.add continuous_const
    let t (p : C.scoreSystem.penalties) := {x | 0 ≤ this x + p.1 x}
    have htc p : IsClosed <| t p := isClosed_le continuous_const <| cf.add p.property.2.1
    let ⟨p, hx⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
        fun p q => by
          refine ⟨p + q, ?_, ?_⟩ <;> intro x h <;> simp [t] at * <;>
          linarith [p.property.2.2 x, q.property.2.2 x]
        fun p => by
          let r := this + p.val
          have := C.scoreSystem.win C.scoreSystem.score.zero_mem
          let ⟨x, _, hx⟩ :=
            isCompact_univ.exists_isMaxOn ⟨this.choose, Set.mem_univ.infer1⟩
              (cf.add p.property.2.1).continuousOn
          use x
          change 0 ≤ r x
          by_contra!
          let ⟨I, _, ⟨_, a, ⟨g, hg, hgf⟩⟩⟩ :=
            C.scoreSystem.add
                (C.scoreSystem.score_approx ⟨_, inferInstance, ⟨L, T, ⟨hT, h, rfl⟩⟩⟩)
                p.property.1 (-r x / 2) <|
              by linarith
          let ⟨z, hz⟩ := C.scoreSystem.win hg
          apply not_lt_of_ge (hz.trans (hgf z))
          apply Finset.univ_nonempty.sum_neg.infer1
          intro i _
          have : r (C.scoreSystem.shift (a i) z) ≤ r x := hx trivial
          linarith
        (htc · |>.isCompact) htc
    replace hx := Set.mem_iInter.mp hx
    have sat g (hg : g ∈ C.scoreSystem.penalties) : g p = 0
    by_contra! he
    obtain ⟨n, hn⟩ := exists_nat_gt <| this p / -g p
    rw [div_lt_iff₀ (neg_pos.mpr (hg.2.2.infer1.lt_of_ne he))] at hn
    have : 0 ≤ this p + (n • g) p := hx ⟨_, C.scoreSystem.penalties.nsmul_mem hg n⟩
    simp at this
    linarith
    suffices hw : ∀ v, C.H.WireTight (p v).val
      by
      exact ⟨C.samples p hw, by simpa [t] using! hx 0⟩
    intro v a b J _ _
    have hw0 := TensorPrice.Raw.obj_ne.mp <| TensorPrice.Raw.edge_ne K () () J
    rw [(p v).val.val_eq_real _ hw0, C.H.val_eq_real _ hw0, WithBot.coe_eq_coe]
    have hnz a b p v : C.gap (Layout.wire a b J) (wire J K) v p ≤ 0
    unfold ExtendedRiemannHypothesis.Envelope.Setting.gap
    rw [sub_nonpos, WithBot.coe_le_coe.symm, ← (p v).val.val_eq_real _ hw0, ←
      C.H.val_eq_real _ hw0]
    exact Layout.envelopeUpper (p v).property.1 _ fun _ => by grind [wire]
    have hnp b p : C.wireBal J a b p ≤ 0 :=
      Finset.sum_nonpos fun v _ =>
        v.val.place.weight_pos.le.mul_nonpos_of_nonneg_of_nonpos (hnz ..)
    have :=
      sat.infer1 <| by
        refine ⟨?_, C.continuous_balance .., hnp b⟩
        obtain ⟨d, rfl⟩ : ∃ d, b = a + d := .intro _ <| add_sub_cancel.infer2 |>.symm
        intro ε hε
        let ⟨n, hn, h⟩ :=
          exists_nat_gt (Max.max 0 (C.t * Function.priceArch (wire J K) / ε)) |>.imp
            fun _ => max_lt_iff.mp
        have : NeZero n := ⟨by exact_mod_cast hn.ne'⟩
        refine
          .intro n.Fin <| .intro inferInstance
            <| .intro inferInstance <| .intro (fun i => i.val • d)
              ⟨_, .intro _ <| .intro inferInstance ⟨Layout.wire a (a
                  + n • d) J, _, ⟨hw0, ?_, rfl⟩⟩,
                fun p => ?_⟩
        grind [wire, isIntegral_one, isIntegral_zero]
        simp [Finset.sum_add_distrib]
        refine add_le_add ?_ (hε.div_lt_iff₀.mp h)
        clear this hn h
        unfold ExtendedRiemannHypothesis.Envelope.Setting.scoreSystem
        induction n
        simpa only [Fintype.sum_empty] using hnp (a + 0 • d) p
        rename_i n ih
        have : a + d + n • d = a + (n + 1) • d := by rw [succ_nsmul', add_assoc]
        rw [Fin.sum_univ_castSucc]
        refine le_trans ?_ <| add_le_add ih le_rfl
        simp [C.balance_shift, this]
        unfold ExtendedRiemannHypothesis.Envelope.Setting.balance
        rw [Finset.sum_add_distrib.symm]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [mul_add.infer3.symm]
        apply mul_le_mul_of_nonneg_left _ v.val.place.weight_pos.le
        unfold ExtendedRiemannHypothesis.Envelope.Setting.gap
        simp only [AbsoluteValue.FlexPrice.real, C.H.val_wire, Plane.width_pair,
          WithBot.unbotD_coe]
        rw [← add_sub_add_comm]
        refine sub_le_sub ?_ ?_
        rw [WithBot.coe_le_coe.symm]
        simp [← AbsoluteValue.FlexPrice.real.eq_def, ← (p v).val.val_eq_real _ hw0,
          ← (p v).val.val_tmul]
        exact
          (p v).val.val_le_of_pull_contract _ (fun ((x, z), y) => ((x, y), (y, z)))
              (Function.const _ 1) (fun _ _ _ h => ⟨by simp_all, h.2, h.1.2⟩)
              Layout.pure_const.infer2 (by simp) <|
            by simp [wire]
        rw [add_mul.infer3.symm, dist_self_add_right, dist_self_add_right, this.symm,
            dist_add_right,
          dist_self_add_right]
        simp [← Nat.cast_smul_eq_nsmul ℝ, norm_smul]
        rw [abs_of_nonneg (by positivity)]
        grind
    unfold ExtendedRiemannHypothesis.Envelope.Setting.wireBal
      ExtendedRiemannHypothesis.Envelope.Setting.balance at this
    rw [Finset.sum_eq_zero_iff_of_nonpos fun w _ =>
        w.val.place.weight_pos.le.mul_nonpos_of_nonneg_of_nonpos (hnz ..)] at this
    exact
      sub_eq_zero.mp <|
        (mul_eq_zero.mp (this v Finset.mem_univ.infer1)).resolve_left v.val.place.weight_pos.ne'
end
  -- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.Function.Price.Height.exists_of_heightObstruction
    (hp : TensorHeight.HeightObstruction) K [Field K] [NumberField K] :
    ∃ H : ExtendedRiemannHypothesis.ColdPrice K, H.height := by
  let ⟨P, metric, hom, fence⟩ := hp K
  have widths s (hs : s.Nonempty) : P.overhead s = s.flatWidth
  let p := P.asPrice
  have : P.overhead.Tight
  refine fun a b => P.overhead_pair.infer2 |>.trans ?_
  tauto
  have hp : p.toFlexPrice.Masks := by tauto
  have : p.toFlexPrice.capWires := fun a b J _ _ => by rw [p.val_wire, this]
  have coeff t (ht : t.Nonempty) : p.toFlexPrice.capPrice Bool t = P.overhead t := by
    simp [AbsoluteValue.FlexPrice.capPrice, AbsoluteValue.FlexPrice.real, p.val_sh ht,
    Flat.log_two.ne'.mul_div_cancel_right₀.infer1]
  have := hs.capLe_shared Bool hp this
  rw [p.val_sh hs, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat,
    WithBot.coe_le_coe, Flat.log_two.mul_le_mul_iff_left₀] at this
  apply le_antisymm _ this
  clear this
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let ⟨z, hz, hm⟩ := s.exists_max_image Norm.norm hs
    rw [hz.insert_erase.symm]
    rcases s.erase z |>.eq_empty_or_nonempty with he | hne
    rw [he]
    simpa [by simpa using z.width_pair z] using p.width_singleton z |>.le
    have := (this.pays Bool hp).insert_le hne fun x hx => hm x hx.mem_of_mem_erase
    rw [Tensor.bits_bool] at this
    grind
  let H : ExtendedRiemannHypothesis.ColdPrice K :=
    { toFlexPrice := P.flex
      width_nonneg s hs := widths s hs ▸ P.asPrice.width_nonneg _ hs
      width_singleton a := by simpa [← widths.infer1] using P.asPrice.width_singleton.infer1
      direct hs hL h := widths _ hs ▸ P.asPrice.direct hs hL h
      hom := by
        intro X _ L T a ha
        rcases eq_or_ne T 0 with rfl | hT
        simp
        simp only [TensorPrice.Price.flex, TensorPrice.Price.logVal]
        rw [ite_eq_right <| TensorPrice.Raw.obj_ne.mpr hT,
          ite_eq_right <| TensorPrice.Raw.obj_ne.mpr hT, Real.scaleBot_coe, mul_assoc.infer3.symm]
        exact
          congrArg (fun x => (↑x * Real.log 2 : WithBot ℝ)) (hom a ha.le (L.rawOf T).obj) }
  use H
  intro X _ L T hT hi s a δ hd hall
  by_contra!
  let : TensorHeight.Places K := .mk s
  have hp := Flat.log_two
  let r := Sum.elim a (Real.log <| NumberField.InfinitePlace.archEu · T)
  let := (r · / Real.log 2)
  apply
    fence L T hT hi this
      (by
        rw [Function.tax_neg_iff]
        simp only [this, mul_div_assoc.infer3.symm, Finset.sum_div.infer3.symm]
        apply div_neg_of_neg_of_pos _ hp
        rwa [Fintype.sum_sum_type])
      (δ / Real.log 2) (by positivity)
  refine hall.mono fun n hn t => ?_
  have unit i : 2 ^ (n * this i) = Real.exp (n * r i)
  rw [Real.rpow_def_of_pos (by norm_num), mul_left_comm]
  simp [this, hp.ne'.mul_div_cancel₀.infer1]
  cases t
  rename_i w
  let ⟨Z, hz, he⟩ := hn w
  use n.tpow T - Z
  constructor
  rwa [TensorHeight.LocalIndex.LocalBound, unit]
  simp
  intro nz
  simp [H, TensorPrice.Price.flex, TensorPrice.Price.logVal] at hz
  erw [nz.ite_eq_right, WithBot.coe_le_coe,
    WithBot.coe_eq_coe.mp <|
      H.val_eq_real L hT |>.symm.trans (ite_eq_right (TensorPrice.Raw.obj_ne.mpr hT))] at hz
  apply hp.le_of_mul_le_mul_right.infer1
  rwa [mul_assoc.infer1, sub_mul, hp.ne'.div_mul_cancel₀.infer1]
  rename_i σ
  refine ⟨n.tpow T, ⟨by
    simp [TensorHeight.LocalIndex.LocalBound, unit, Function.Price.archEu_tpi, Real.exp_nat_mul, r,
    Real.exp_log (hT.archEu_pos σ)], ?_⟩⟩
  simp
  exact fun nz => (nz (TensorPrice.Raw.obj_zero.mpr rfl)).elim
section
open Finset BigOperators
  -- Revised for ShortFLT9, adapted from OpenAI.
variable [Fintype S] (c : Schanuel.Cube.Challenge K S)
structure _root_.Schanuel.Cube.Challenge.Ready (A : ℝ) (r : Schanuel.Cube.Batch) where
  nn : 0 ≤ A
  motion {X} (p : TensorPrice.Price ..) (f g : S → X) {W} :
    W ∈ c.L → p.pull f W ≤ p.pull g W + (∑ i, p.d (f i) (g i)) * A
  pay : c.price c.T ≤ c.η ^ 2 * A
  small : c.v.billBound (c.v.cubeTol c.allowance r.h) * A ≤ 1 / 4
  core : c.price c.T - 3 / 4 ≤ (1 - r.h) ^ Fintype.card S * (c.price c.T - 1 / 2)
variable {c}
lemma _root_.Schanuel.Cube.Challenge.Ready.frame {A r b} (ok : c.Ready A r) {X}
    [MetricSpace X] [CAT.Space X] {p : TensorPrice.Price ..} (e : p.d = Dist.dist) {a}
    (near : c.Near <| p.pull a) (D : c.v.Frame r b (c.v.cubeTol c.allowance r.h) X) :
    D.F = a ∘ r.cubeFar →
      ∃ err : FnR _,
        (∀ x, 0 ≤ err x) ∧
          𝔼 x ∈ D.m.cubeGrid S, err x ≤ 1 / 2 ∧
            ∀ x,
              c.price c.T ≤ r.cubeN b * p.pull (D.g.stencil x) c.T + err x ∧
                ∀ W ∈ c.L, r.cubeN b * p.pull (D.g.stencil x) W ≤ c.price W + err x := by
  refine fun hF => ⟨(1 / 4 + D.bill · * A), fun x => by nlinarith [D.bill_nonneg x, ok.nn], ?_⟩
  constructor
  rw [expect_add_distrib, D.m_pos.grid_nonempty.expect_const, expect_mul.infer3.symm]
  linarith [(D.bill_avg.mul_le_mul_of_nonneg_right ok.nn).trans ok.small]
  intro x
  let q := p.scale (r.cubeN b) (by positivity)
  let f := D.g.stencil x
  let g := D.y x
  have up W hW : q.pull g W ≤ c.price W + c.η
  have := p.geodesicJoint (D.g x) D.F (D.y x) (by simp) (fun _ => e ▸ Set.Elem.between.infer3) W
  rw [show p.pull.infer1 W = 0 from TensorPrice.Price.colocate.infer3] at this
  apply (this.mul_le_mul_of_nonneg_left (by positivity)).trans
  simpa [← mul_assoc, Function.Frame.n_mul_time, hF, TensorPrice.Price.pull_comp] using
    near.remote _ hW
  have d i j : q.d i j = Schanuel.Cube.Batch.cubeN .. * Dist.dist i j
  rw [e.symm]
  rfl
  have : (∑ i, q.d (f i) ..) * A ≤ D.bill x * A
  simp_rw [d]
  exact mul_le_mul_of_nonneg_right (D.loss_le_bill x) ok.nn
  constructor
  change c.price c.T ≤ q.pull f c.T + _
  rcases le_total (D.bill x) (c.η ^ 2) with small | big
  have : c.price c.T - 1 / 8 ≤ q.pull g c.T
  apply c.cert _ _ up
  intro i j
  simp [d]
  apply le_of_sq_le_sq.infer1 c.pos.le
  simp
  refine le_trans ?_ small
  apply le_add_of_nonneg_of_le <| sum_nonneg fun _ _ => by unfold Function.Frame.loss; positivity
  refine le_trans ?_ <| single_le_sum (fun _ _ => by positivity) <| mem_univ i
  apply single_le_sum.infer1 <| mem_univ j
  intros
  positivity
  have := ok.motion q g f c.target
  simp_rw [q.wirelaws.comm.infer1] at this
  linarith
  linarith [ok.pay.trans (big.mul_le_mul_of_nonneg_right ok.nn), q.pull f |>.nonneg c.T]
  exact fun W hW => (by linarith [ok.motion q f g hW, up W hW, c.le] : q.pull f W ≤ _)
lemma _root_.Schanuel.Cube.Challenge.wins [Nonempty S] (c : Schanuel.Cube.Challenge K S) :
    c.Won := by
  obtain ⟨_, r, ok⟩ : ∃ A r, Schanuel.Cube.Challenge.Ready c A r
  have motion x :
    ∃ C,
      0 ≤ C ∧
        ∀ {T} (p : TensorPrice.Price K T) (f g : S → T),
          p (f.objMap x) ≤ p (g.objMap x) + (∑ i, p.d (f i) (g i)) * C
  obtain ⟨r, rfl⟩ := x.exists_rep
  use bits r.X, Tensor.bits_nonneg.infer1, fun p f g => by
      apply TensorPrice.Price.ship
      simp
      exact fun i _ => Nat.card_le_card_of_surjective.infer1 Quotient.mk_surjective
  choose m nn move using motion
  let := Max.max (∑ W ∈ c.L, m W) <| c.price c.T / c.η ^ 2
  let «fee» h := Function.billBound c.v (Function.cubeTol c.v c.allowance h) * this
  let floor h := (1 - h) ^ Fintype.card S * (c.price c.T - 1 / 2)
  have tend : Filter.atTop.Tendsto (Nat.batchOf · |>.h) (nhds 0)
  apply Filter.Tendsto.inv_tendsto_atTop
  exact
    tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_id.tendsto_atTop_mono fun k =>
        le_trans Nat.le_succ.infer1 Nat.lt_two_pow_self.le)
  have lim (f : FnR ℝ) (hf : Continuous f) := hf.tendsto.infer1 |>.comp tend
  let ⟨k, hs, hc⟩ :=
    (((lim «fee» <| by unfold «fee» Function.cubeTol; fun_prop).eventually <|
            ge_mem_nhds <|
              show «fee» 0 < 1 / 4 by
                norm_num [«fee», Function.cubeTol, Function.Frame.billBound_zero]).and <|
        (lim floor (by fun_prop)).eventually <|
          le_mem_nhds (by norm_num [floor] : c.price c.T - 3 / 4 < floor 0)).exists
  refine ⟨this, _, ?_, ?_, ?_, hs, hc⟩
  exact (sum_nonneg (by solve_by_elim)).trans le_max_left.infer2
  refine @fun X p f g W hW =>
    Trans.trans (move ..) (le_rfl.add_le_add ?_)
  gcongr
  exact sum_nonneg fun _ _ => p.nonneg.infer1
  exact Trans.trans (single_le_sum (by solve_by_elim) hW) le_max_left.infer2
  rw [← div_le_iff₀' <| pow_pos c.pos _]
  exact le_max_right.infer2
  refine ⟨c.outline r, fun t => ?_⟩
  let b := t.batchOf
  refine
    ⟨r.device K S b,
      Trans.trans Nat.le_succ.infer1
        (Trans.trans Nat.lt_two_pow_self.le (Schanuel.Cube.Batch.n_le_N r b)),
      ?_⟩
  have ex (q : TensorPrice.Price ..) :
    q (r.cubeScaffold K S b).obj =
      Schanuel.Cube.Batch.cubeJ S r b *
        (r.side * ∑ c, q.width (Schanuel.Cube.Batch.Cell.cubeSpan b c))
  rw [TensorPrice.Raw.pi_obj, q.prod, Fintype.sum_prod_type]
  change ∑ c, ∑ _, q.width (Schanuel.Cube.Batch.Cell.cubeSpan b c) = _
  simp [← mul_sum]
  ring
  exact fun _ _ => TensorPrice.Raw.label_ne _ _ _
  have tr : #(Nat.cubeGrid S (r.cubeN b)) = r.cubeN b * (Schanuel.Cube.Batch.cubeJ S r b : ℝ) :=
      Fintype.card_coe.infer1.symm ▸ mod_cast Schanuel.Cube.tiles.infer2
  refine .mk ?_ ?_ ?_ ?_
  refine
    Trans.trans
      (Set.ncard_le_ncard
        (@fun x hx => by
          obtain ⟨f, rfl⟩ := r.cubeSupport K S b x hx |>.2
          exact ⟨f, trivial, rfl⟩))
      ((Set.ncard_image_le Set.finite_univ).trans ?_)
  simp [Schanuel.Cube.Batch.cubeBudget, mul_assoc]
  · intro q h
    dsimp only [Schanuel.Cube.Batch.device] at h ⊢
    change _ * (_ + c.price c.T - 1) ≤ _
    have := abs_le.mp h.estimate
    rcases
      le_total _ <|
        Schanuel.Cube.Batch.cubeJ S .. *
          (TensorPrice.Price.cubeBaseline (q.pull Sum.inl) + c.price c.T) with
      cheap | expensive
    swap
    refine le_add_of_le_of_nonneg (le_trans ?_ expensive) <| sum_nonneg fun _ _ => q.nonneg _
    gcongr
    linarith
    have pins c : (q.pull Sum.inl).width c.pins ≤ q.width (Schanuel.Cube.Batch.Cell.cubeSpan b c)
    simp
    refine TensorPrice.Price.res.infer1 <| LE.le.label_drop _ ?_
    rintro _ ⟨z, rfl⟩
    tauto
    refine
      le_trans ?_
        (add_le_add (a := r.cubeJ S b * TensorPrice.Price.cubeBaseline (q.pull Sum.inl)) (c :=
          r.cubeJ S b * (c.price c.T - 3 / 4)) ?_ ?_)
    rw [mul_add.infer3.symm]
    gcongr
    linarith
    rw [ex, TensorPrice.Price.cubeBaseline]
    gcongr
    exact pins.infer1
    have auxLemma :
      #(Nat.cubeGrid S (r.cubeCore b)) =
        r.cubeN b * r.cubeJ S b * (1 - r.h) ^ Fintype.card S
    simp [tr.symm, Nat.cubeGrid]
    rw [mul_pow.infer3.symm, Schanuel.Cube.L_div_N.infer2.symm, mul_sub, mul_one,
      mul_div_cancel₀.infer1 <| by exact_mod_cast Schanuel.Cube.Batch.N_pos.infer2 |>.ne',
      Schanuel.Cube.core_L.infer2.symm, Nat.cast_add, add_sub_cancel_right]
    have close (x : r.Hidden S b) :
      q.d (.inr x) (.inl (Schanuel.Cube.Batch.cubeMark r b x.val)) ≤ r.h ^ 2 * c.allowance
    let : Schanuel.Cube.Batch.Cell .. := .mk _ <| b.pos.cell_box x.2
    apply q.d_width (this.cubeSpan b) (.inr <| .mk x rfl) (.inl Schanuel.Cube.boxZero) |>.trans
    rw [Schanuel.Cube.Challenge.allowance, mul_add]
    exact
      Trans.trans
        (sub_le_iff_le_add'.mp
          (by
            rw [ex, mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Schanuel.Cube.J_pos ..)), ←
              sub_le_iff_le_add', TensorPrice.Price.cubeBaseline, ← mul_sub, ←
              sum_sub_distrib] at cheap
            rw [← r.inv_side, le_inv_mul_iff₀ <| Nat.cast_pos.mpr r.side_pos]
            refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) cheap
            exact single_le_sum (fun this _ => sub_nonneg.mpr (pins this)) (mem_univ this)))
        (add_le_add
          (by
            apply ((TensorPrice.Price.width_star _ _) (Schanuel.Cube.Batch.cubeAnchor ..)).trans
            calc
              _ ≤ ∑ _, (r.h ^ 2 * c.v.extent + r.h ^ 2) := by
                apply sum_le_sum
                intro z _
                apply (sub_le_iff_le_add'.mp (abs_le.mp (h.pairs ..)).2).trans
                refine add_le_add ?_ <| r.hpos.le.pow_le_pow_of_le_one r.h_le (by decide)
                rw [Schanuel.Cube.ref_anchor _
                    (Schanuel.Cube.mem_box.mpr fun i =>
                      Nat.le_succ_of_le <| (Schanuel.Cube.mem_box.mp this.property) i),
                  Schanuel.Cube.Batch.Cell.pins,
                  Schanuel.Cube.ref_anchor.infer1 Schanuel.Cube.pins_mem.infer2, ← r.inv_side]
                simpa [Schanuel.Cube.pos_add, this] using z.property.norm_pos c.v r.side
              _ = _ := by
                simp
                ring)
          le_rfl)
    obtain ⟨X, _, p, t, e, rfl, seg⟩ := q.segments
    let := p.space_of_segments e seg
    let a := t ∘ Sum.inl
    let f x := t (.inr (Function.cubeClip.infer1 x))
    have eq : Function.fill b a f = t
    exact funext fun i => by cases i <;> simp [Function.fill, a, f, Function.cubeClip]
    rw [eq.symm] at h close ⊢
    rw [TensorPrice.Price.pull_comp.infer3.symm] at h
    let ⟨D, hm, hF, smooth⟩ :=
      (show Function.Net c.v a from fun i j => by simpa [e] using! h.pairs i j).frame_aux (b := b)
        Schanuel.Cube.core_le.infer2 Schanuel.Cube.core_twice.infer2 Schanuel.Cube.L_pow.infer2
        ⟨r.n, rfl⟩
        (by
          rw [Schanuel.Cube.core_L]
          omega)
        (by
          rw [Schanuel.Cube.L_div_N]
          exact r.sq_le)
        Schanuel.Cube.L_div_N.infer2.le c.allowance_nonneg (f := f)
        (by
          rw [Schanuel.Cube.core_L, Schanuel.Cube.L_div_N, mul_left_comm, sq.infer1.symm, mul_comm]
          exact fun x hx => by simpa [e] using! close <| .mk x hx)
    let ⟨err, _, avg, good⟩ := ok.frame e h D hF
    refine le_trans (b := ∑ x ∈ D.m.cubeGrid S, p.pull (D.g.stencil x) c.T) ?_ ?_
    rw [card_mul_expect.infer2.symm, hm, auxLemma, mul_assoc, mul_assoc, mul_left_comm,
      mul_left_comm (r.cubeN b : ℝ), hm.symm]
    gcongr
    apply ok.core.trans
    have := r.h_le
    gcongr
    have := expect_le_expect (s := D.m.cubeGrid S) fun x _ => good x |>.1
    rw [D.m_pos.grid_nonempty.expect_const, expect_add_distrib, mul_expect.infer3.symm] at this
    linarith
    calc
      _ ≤ ∑ x ∈ (r.cubeN b).cubeGrid S, p.pull (f.stencil x) c.T := by
        apply smooth <| fun g => ∑ x ∈ D.m.cubeGrid S, p.pull (g.stencil x) c.T ≤ _
        intro y hy
        refine
          sum_le_sum_of_injOn (· + y) (by simp) ?_ ?_ fun _ _ _ =>
            TensorPrice.Price.nonneg.infer2
        refine image_subset_iff.mpr fun x hx => Schanuel.Cube.mem_grid.mpr fun i => ?_
        apply
          (add_lt_add_of_lt_of_le (Schanuel.Cube.mem_grid.mp hx i)
              (Schanuel.Cube.mem_box.mp hy i)).trans_le
        rw [hm, Schanuel.Cube.core_L]
        intro x _
        rw [show Function.stencil (fun t => f.infer1) x = f.stencil.infer1 from
            funext fun i => congrArg f add_right_comm.infer3]
        intro u v hu hv
        apply
          (sum_le_sum fun x _ =>
              (((p.geodesicJoint (u.stencil x)) (v.stencil x)) _ CAT.halfTime.2 fun _ =>
                  e ▸ Set.Elem.between.infer3)
                _).trans
        rw [sum_add_distrib, mul_sum.infer3.symm, mul_sum.infer3.symm, CAT.coe_halfTime]
        linarith
      _ = _ := by
        rw [sum_attach.infer2.symm]
        exact
          rfl.sum_congr fun x _ => by
            simp only [Schanuel.Cube.Device.place, TensorPrice.Price.pull_apply,
              Function.objMap_map];
            rfl
  · intro B' _ f q h
    have : Nonempty B' := ⟨f (r.cubeAnchor 0)⟩
    obtain ⟨X, _, p, k, e, rfl, seg⟩ := q.segments
    let := p.space_of_segments e seg
    rw [TensorPrice.Price.pull_comp.infer3.symm] at h
    let ⟨D, hm, hF, smooth⟩ :=
      (show Function.Net c.v (k ∘ f) from fun i j => by simpa [e] using! h.pairs i j).frame_aux
        le_rfl (by omega) b.pow ⟨1, by simp⟩ le_rfl Schanuel.Cube.cell_div_N.infer2.ge
        (Trans.trans Schanuel.Cube.cell_div_N.infer2 r.sq_le) c.allowance_nonneg (f :=
        k ∘ f ∘ r.cubeMark b)
        fun x _ => by
          simp
          have := r.hpos
          have := c.allowance_nonneg
          positivity
    let ⟨err, nn, avg, good⟩ := ok.frame e h D hF
    let : B' ⊕ r.Hidden S b → X := Sum.elim k fun x => D.g x.val
    use p.pull this, TensorPrice.Price.pull_comp.infer3.symm
    rw [(by
        rw [TensorPrice.Price.pull_comp.infer3.symm]
        congr 1
        funext i
        cases i <;> rfl : (p.pull this).pull _ = p.pull (Function.fill b _ D.g))]
    refine ⟨?_, fun x => err x.val, fun x => nn.infer1, ?_, ?_⟩
    let A := k ∘ f
    refine
      le_trans (b := r.cubeJ S b * TensorPrice.Price.cubeBaseline (p.pull A)) ?_
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply
      smooth
        fun g => p.pull (A.fill b g) (Schanuel.Cube.Batch.cubeScaffold K S ..).obj ≤ _
    intro y hy
    rw [ex, TensorPrice.Price.cubeBaseline]
    gcongr
    rename_i c _
    simp
    refine TensorPrice.Price.res.infer1 <| LE.le.label_drop _ ?_
    rintro _ ⟨z | x, rfl⟩
    tauto
    let d := x.val.val
    refine
      ⟨.mk (b.n.cubeCell (d + y) - b.n.cubeCell d) (Schanuel.Cube.mem_box.mpr fun i => ?_), ?_⟩
    rw [Pi.sub_apply, tsub_le_iff_right, add_comm 1, Nat.cubeCell, Nat.cubeCell, ←
      Nat.add_div_right _ b.pos]
    exact Nat.div_le_div_right <| Nat.add_le_add_left (Schanuel.Cube.mem_box.mp hy i) _
    change A (Schanuel.Cube.Batch.cubeAnchor ..) = A (Schanuel.Cube.Batch.cubeAnchor ..)
    simp only [← x.property]
    congr 2
    exact add_tsub_cancel_of_le fun i => Nat.div_le_div_right Nat.le_add_right.infer2
    intro u v hu hv
    apply
      (p.geodesicJoint (Function.fill b A u) (Function.fill b A v) _ CAT.halfTime.2 _ _).trans
    exact CAT.coe_halfTime ▸ by linarith
    refine fun i => e ▸ ?_
    cases i
    simp [Function.fill, Function.wireGeometryBetween]
    exact Set.Elem.between.infer3
    linarith [abs_le.mp h.estimate]
    apply le_trans sum_attach.infer2.le
    rw [tr.symm, hm.symm, card_mul_expect.infer2.symm]
    nlinarith
    intro x W hW
    rw [Schanuel.Cube.Device.place, TensorPrice.Price.pull_apply, Function.objMap_map]
    exact good x.val |>.2 W hW
  intro B' f p
  let := r.cubeAnchor (E' := S) 0
  use p.pull (Sum.elim id fun _ => f this)
  constructor
  rw [TensorPrice.Price.pull_comp.infer3.symm]
  exact p.geodesicPull_id
  rw [TensorPrice.Price.pull_comp.infer3.symm]
  constructor
  rw [ex]
  calc
    _ ≤ Schanuel.Cube.Batch.cubeJ .. * (r.side * ∑ _, p.width f) := by
      gcongr
      rename_i c _
      rw [TensorPrice.Price.width_pull]
      refine TensorPrice.Price.res.infer1 <| LE.le.label_drop _ ?_
      rintro _ ⟨z | x, rfl⟩
      exact ⟨c.pins z, rfl⟩
      tauto
    _ = _ := by
      simp [Schanuel.Cube.Batch.cubeBudget]
      ring
  intros
  rw [TensorPrice.Price.pull_apply, Schanuel.Cube.Device.place, Function.objMap_map]
  exact TensorPrice.Price.colocate.infer3
end
  -- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Descent.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Global.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
variable [Field R] [NumberField R]
open IntermediateField
variable [Field S] [CharZero S] [Algebra.IsAlgebraic ℚ S] {F : TyOn X₁} [Field.Each F] {u}
  {φ : ∀ i, S → F i} (s : Finset S)
def _root_.Ultrafilter.Grows (u : Ultrafilter X₁) (φ : ∀ i, _) :=
  ∀ {K : Type} [Field K] [NumberField K] (j : K →+* S), ∀ᶠ i in u, ∃ e : K →+* F i, φ i ∘ j = e
lemma _root_.Function.Price.Tower.in_number_field x y :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* S) (a b : K),
      x = j a ∧ y = j b := by
  let K := adjoin ℚ { x, y }
  exact
    .intro K <| .intro inferInstance
      ⟨.mk, K.val.toRingHom,
        ⟨.mk x <| subset_adjoin _ _ <| by simp, ⟨y, subset_adjoin _ _ <| by simp⟩, .intro rfl rfl⟩⟩
lemma _root_.Ultrafilter.Grows.model : Ultrafilter.Grows u φ → Filter.Model u φ := fun g => by
  have aux x y :
    ∀ᶠ i in u, φ i 0 = 0 ∧ φ i 1 = 1 ∧ φ i (x + y) = φ i x + φ i y ∧ φ i (x * y) = φ i x * φ i y
  obtain ⟨K, _, _, j, a, b, rfl, rfl⟩ := Function.Price.Tower.in_number_field x y
  filter_upwards [g j] with i ⟨e, h⟩
  have h' z := h.congrFun z
  rw [← map_zero j, ← map_one j, map_add.infer3.symm, map_mul.infer3.symm]
  grind
  have := aux 0 0
  constructor <;> simp_all
abbrev _root_.Real.towerLocal (p : ExtendedRiemannHypothesis.ColdPrice R) t :=
  Σ w, p.Sample (.id R) t w
lemma _root_.Ultrafilter.Grows.pf [∀ i, NumberField <| F i] (g : Ultrafilter.Grows u φ)
    (h :
      ∀ i,
        ∃ q : ExtendedRiemannHypothesis.ColdPrice (F i), q.ProductFormulaAt (.id _) (.id _)) :
    ∃ q : ExtendedRiemannHypothesis.ColdPrice S, q.ProductFormula := by
  choose p hp using h
  let ⟨Q, hQ⟩ :=
    g.model.price_limit
      (fun x => (g.model.eq_zero x).mono fun i h => rfl.if_congr h rfl :
        AbsoluteValue.Tracks _ φ _ <| ExtendedRiemannHypothesis.trivAV S)
      (p · |>.toPrice)
  let : ExtendedRiemannHypothesis.ColdPrice S :=
    ⟨Q,
      @fun X _ L T a ha => by
        exact
          tendsto_nhds_unique_of_eventuallyEq hQ.infer2
            (ha.continuous_scaleBot.tendsto.infer1.comp hQ.infer2)
            (.of_forall fun i => ((p i).hom _ _) ha)⟩
  use this
  intro K E _ _ _ _ j k X _ L T hn hi s t ht
  obtain ⟨B, hB, h⟩ :=
    Filter.eventually_iff_exists_mem.mp
      (by
        filter_upwards [g j, g k] with i ⟨e, he⟩ ⟨f, hf⟩
        rw [Function.comp_assoc.infer3.symm, he, hf]
        have auxLemma v : ∑ w : e.finPlaceAbove v, w.val.place.weight = v.place.weight
        rw [← e.sum_weight_above v.place, FinPlace.aboveEquiv.infer2.sum_comp.infer1.symm]
        rfl
        have : Function.Injective fun k : Σ v : s, RingHom.finPlaceAbove e v => k.2.val :=
            fun _ _ => by grind
        let ⟨P, hP⟩ :=
          Layout.query (hp i) (T := f ∘ T) L (by simpa [funext_iff] using hn)
            (fun x => (hi x).map_of_comp_eq (.id ℤ) f Subsingleton.elim.infer2) this ht
        have : Function.priceArch (f ∘ T) = T.priceArch
        unfold Function.priceArch
        rw [Function.Price.expect_mk.infer1.symm, Function.Price.expect_mk.infer1.symm,
            f.expect_comp.infer1.symm]
        rfl
        rw [this, Fintype.sum_sigma] at hP
        choose w hw using fun v => Finite.exists_max fun w => P ⟨v, w⟩ |>.price.real L _
        use fun v => .mk _ <| P ⟨v, w v⟩
        constructor
        refine fun v x => P.infer1 |>.av_map _ |>.trans ?_
        erw [FinPlace.abv_comap.infer1.infer2.symm, w v |>.property]
        apply hP.trans
        gcongr with v
        rw [auxLemma.infer1.symm, Finset.sum_mul]
        gcongr with z
        exact z.val.place.weight_pos.le
        exact hw v z
        rfl :
        ∀ᶠ i in u,
          ∃ P : s → Real.towerLocal (p i) t,
            (∀ v x, (P v).2.av ((φ i ∘ j) x) = v.val.abv x ^ t) ∧
              0 ≤
                ∑ v,
                    v.val.place.weight *
                      ((P v).2.price.real L (φ i ∘ k ∘ T) -
                        (p i).real L (φ i ∘ k ∘ T)) +
                  t * Function.priceArch T)
  have aux i : Nonempty (Real.towerLocal (p i) t)
  let ⟨w, h⟩ := Place.base_surjective (K := F i) <| Option.some <| .mk 2 Nat.prime_two
  cases w
  tauto
  rename_i w
  exact .intro ⟨w, LT.lt.sample_nonempty (hp i) ht w |>.some⟩
  choose! P hP using h
  have sample (v) :
    ∃ Q : this.Sample j t v.val,
      AbsoluteValue.FlexPrice.Converges u φ (fun i => P i v |>.2.price.toFlexPrice)
        Q.price.toFlexPrice
  have hv : ∀ᶠ i in u, ∀ x, (P i v).2.av ((φ i ∘ j) x) = v.val.abv x ^ t :=
    Filter.mem_of_superset hB fun i hi => (hP i hi).1 v
  have hs x : ∃ b, ∀ᶠ i in u, (P i v).2.av (φ i x) = b
  obtain ⟨E, _, _, j, a, _, rfl, _⟩ := Function.Price.Tower.in_number_field x 0
  have : (Set.range fun v : Place E => v.abv a).Finite
  rcases eq_or_ne a 0 with rfl | hx
  apply Set.finite_singleton 0 |>.subset
  simp
  apply (Filter.eventually_cofinite.mp (Not.eventually_one hx)).image _ |>.insert 1 |>.subset
  rintro _ ⟨v, rfl⟩
  tauto
  simp_rw [Ultrafilter.frequently_iff_eventually.symm]
  refine
    (Exists.imp fun _ => And.right) <|
      (this.image (· ^ t)).frequently_exists.mp (Filter.Eventually.frequently ?_)
  filter_upwards [g j] with i ⟨e, h⟩
  erw [P i v |>.2.av_map, show φ .. = e a from congrFun h a, FinPlace.abv_comap.infer3.symm]
  exact ⟨_, ⟨_, .intro Place.fin.infer1 rfl, rfl⟩, rfl⟩
  choose f hf using hs
  let ⟨av, ha⟩ :=
    g.model.av_of_tendsto fun ξ₁ => tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (hf ξ₁))
  have : AbsoluteValue.Tracks u φ _ av
  simpa [AbsoluteValue.Tracks, ha] using hf
  let ⟨Q, hR⟩ := g.model.price_limit this fun i => (P i v).2.price
  use (.mk av Q ?_ ?_)
  intro x
  let ⟨i, hi, h⟩ := (Filter.Eventually.and hv <| this (j x)).exists
  exact Trans.trans h.symm (hi x)
  exact @fun X _ L T h =>
    le_of_tendsto_of_tendsto hR.infer2 hQ.infer2 <| (Filter.eventually_all.mpr fun x => this
      <| T x).mono fun i hi => (P i v).2.upper L fun x => (hi x).le.trans (h x)
  choose Q hR using sample
  use Q,
    ge_of_tendsto
        ((tendsto_finsetSum _ fun v _ =>
              ((AbsoluteValue.FlexPrice.Converges.real (hR v) g.model ..).sub
                    (hQ.real g.model ..)).const_mul
                _).add_const
          _) <|
      Filter.mem_of_superset hB fun i hi => hP i hi |>.2
abbrev _root_.Finset.towerStage :=
  adjoin ℚ (s : Set S)
instance : NumberField s.towerStage :=
  letI : FiniteDimensional ℚ s.towerStage :=
    finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  .mk
def _root_.Function.Price.Tower.project : S → s.towerStage := fun x =>
  if h : x ∈ s.towerStage then .mk x h else 0
def _root_.Function.Price.Tower.grows_project :
    Ultrafilter.Grows (Ultrafilter.of Filter.atTop) Function.Price.Tower.project (S := S) := by
  intro K _ _ j
  let ⟨a, ha⟩ := Field.exists_primitive_element ℚ K
  filter_upwards [(Filter.eventually_finset_mem_atTop.infer1).filter_mono
      (Ultrafilter.of_le _)] with
    s hs
  have : ℚ⟮a⟯ ≤ s.towerStage.comap j.toRatAlgHom :=
    adjoin_simple_le_iff.mpr <| (subset_adjoin _ _) hs
  rw [ha] at this
  have he x : j x ∈ s.towerStage := this IntermediateField.mem_top
  use j.codRestrict.infer1 he, funext fun x => dite_eq_left.infer1
