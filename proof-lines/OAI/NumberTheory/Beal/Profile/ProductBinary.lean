-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.Profile.RasterDensity
noncomputable section
open Classical
variable {p} {S : Profile.Shape} {f₁ : ℝ → ℝ}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {B} [Field B] [CharZero B]
section
variable {L : Nat.Primes.LocalModel B p} {I} {a₁ k : ℝ} {g₁} {P R : L.Screen I S}
structure _root_.Real.Completion a f (P : L.Screen I S) where
  radial : Real.Radial a f
  step ε :
    0 < ε →
      ∃ g R,
        a.Cert g R ∧
          f.gCost (L.μShape I S 1) g ≤ ε ∧
            g.gCost (L.μShape I S 1) f ≤ ε ∧
              R.Close P ((Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B)) ε)
variable [Bose]
def _root_.Real.Completion.of_cert : a₁.Cert f₁ P → a₁.Completion f₁ P := fun hf => by
  use hf.radial, fun ε hε => .intro _ <| .intro _ <| .intro hf ?_
  simp [Cone.Sector.Probe.Close, hε.le]
variable (hf : a₁.Completion f₁ P)
include hf
lemma _root_.Real.Completion.defect :
    a₁.Completion g₁ R →
      P.defect R =
        Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B)
          (f₁.gCost (L.μShape I S 1) g₁) := by
  refine fun hg => eq_of_abs_sub_nonpos
      <| Ultrafilter.Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  let d := ε / 4
  have hd : 0 < d := by positivity
  have : d + d + d + d = ε := by grind
  let ⟨f', P', ⟨cf, ff, ⟨ff', pf, pf'⟩⟩⟩ := hf.step d hd
  let ⟨g', R', ⟨cg, gg, ⟨gg', pg, pg'⟩⟩⟩ := hg.step d hd
  have cc {x y x' y'} hx hy (hx' : a₁.Radial x') (hy' : a₁.Radial y') h₁
    (h₂ : y'.gCost (L.μShape I S 1) y ≤ d) :
    (Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B))
        (Function.gCost (L.μShape I S 1) x y) ≤
      (Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B)) d +
        ((Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B))
            (x'.gCost (L.μShape I S 1) y') +
          (Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B)) d)
  rw [map_add.infer3.symm, map_add.infer3.symm, Ultrafilter.Asymptotic.const_le]
  exact
    Trans.trans (Real.Radial.cost_triangle _ hx hx' hy)
      (add_le_add h₁ (((hx'.cost_triangle _) hy' hy).trans (by simp_all)))
  have := cf.defect cg
  have := cc hf.radial hg.radial cf.radial cg.radial
  have := cc cf.radial cg.radial hf.radial hg.radial
  have pc (x y z w : L.Screen I S) :=
    Trans.trans (x.defect_triangle y w) (le_rfl.add_le_add (y.defect_triangle z w))
  have := pc P P'
  have := pc P' P
  grind
def _root_.Real.Completion.uniq (hg : a₁.Completion f₁ R) := le_antisymm
    (by simpa using hf.defect hg) (by simpa using hg.defect hf)
end
def _root_.Nat.Primes.LocalModel.raster (L : Nat.Primes.LocalModel B p) I S :
    ℝ → FnR ℝ → L.Screen I S := fun a f =>
  haveI : Nonempty <| L.Screen I S := ⟨a.coneUp.probeTap⟩
  Classical.epsilon (a.Completion f)
lemma _root_.Real.Radial.raster_completion {L : Nat.Primes.LocalModel B p} {I S a} [Bose]
    (hf : a.Radial f₁) : Real.Completion a f₁ <| L.raster I S a f₁ := by
  apply Classical.epsilon_spec
  let K := L.μShape I S 1
  let ⟨δ, hδ, hδt⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hex n :
    ∃ g, ∃ R : L.Screen I S, a.Cert g R ∧ f₁.gCost K g ≤ δ n ∧ g.gCost K f₁ ≤ δ n
  have := hδt.1 n
  let ⟨g, hg, ⟨hg', hgf, hgε⟩⟩ := hf.exists_lsc K this
  let p j := (∃ P : L.Screen I S, a.Cert j P) ∧ ∀ r, 0 < r → j r ≤ g r
  let ⟨j, hj, ⟨⟨⟨_, c⟩, h⟩, k⟩⟩ :=
    hf.approx_of_local K p ⟨.intro _ .const, fun _ hr => hg.le hr⟩
      (by
        intro _ _ _ _ ⟨.intro x cx, h⟩ ⟨.intro y d, k⟩
        refine ⟨⟨x ⊔ y, ?_⟩, by simp_all⟩
        let ⟨h, s, ⟨c, k, ⟨hs, ⟨hc, hk, he⟩⟩⟩⟩ := cx.common d
        use cx.radial.sup d.radial, h, s, c, k, hs, hc, hk
        filter_upwards [he]
        intro b ⟨⟨X, xl, xu, xa, xp⟩, Y, .intro _ ⟨yu, ya, yp⟩⟩
        refine ⟨X ⊔ Y, xl.trans le_sup_left, xu.sup_le yu, ⟨by grind, ?_⟩⟩
        rw [Cone.Sector.Probe.pull_sup]
        apply (xp.sup yp).congr
        grind [Real.bend, Pi.sup_apply])
      fun r hr t ha ht => by
        let ⟨_, ⟨⟨_, _, _, hs, rfl⟩, h, k⟩⟩ := hg.local_tent hg' hr ha (by grind)
        exact .intro _ <| .intro hs.radial_tent <| .intro (.intro hs.cert_tent h) k
      this
  exact .intro _ <| .intro _ ⟨c, k, hj.cost_triangle K hg hf |>.trans (by rwa
      [Nat.Primes.LocalModel.G.cost_of_le _ h, zero_add])⟩
  choose g R hc hfε hgε using hex
  let G n := R n |>.rep
  let t n := δ n + δ n + δ n
  let p j n i :=
    Real.Good ((G n).b i) (δ j) ∧
      I.defectAt (G j) (G n) i ≤ t j ∧ I.defectAt (G n) (G j) i ≤ t j
  let q i n := ∀ j : n.Fin, p j n i
  have hh n : ∀ᶠ i in Nat.Primes.LocalModel.U B, q i n
  simp [q, Filter.eventually_all, p, Filter.eventually_and]
  intro j
  have := hδ.antitone j.isLt.le
  have pair a b (ha : δ a ≤ δ j) (hb : δ b ≤ δ j) := by
    have : (R a).defect (R b) ≤ Ultrafilter.asymptoticConst.infer1 (δ j + δ j)
    rw [(hc a).defect (hc b), Ultrafilter.Asymptotic.const_le]
    exact
      Trans.trans (Real.Radial.cost_triangle K (hc a).radial hf (hc b).radial)
        (add_le_add (by grind) (Trans.trans (hfε b) hb))
    rw [← Cone.Sector.Probe.mk_rep (R a), ← Cone.Sector.Probe.mk_rep (R b),
      Cone.Sector.Probe.defect_eq_mk] at this
    exact Ultrafilter.Asymptotic.mk_le.mp this _ (hδt.1 j)
  exact ⟨(G n).7 _ (hδt.1 j), pair _ _ le_rfl this, pair _ _ this le_rfl⟩
  let m i := Nat.findGreatest (q i) i.prec
  have hk j : ∀ᶠ i in Nat.Primes.LocalModel.U B, p j (m i) i
  filter_upwards [hh _,
    Nat.Primes.LocalModel.tendsto_prec.eventually (Filter.eventually_ge_atTop _)] with i hi hni
  exact (Nat.findGreatest_spec hni hi) ⟨j, Nat.le_findGreatest hni hi⟩
  use
    I.probeMk
      ⟨fun i => G _ |>.Y i, fun i => G _ |>.B i, fun i => G.infer1 |>.addB i, fun i =>
        G _ |>.b i, by
        intro ε this
        let ⟨j, hj⟩ := (hδt.2.eventually this.ge_mem_nhds).exists
        filter_upwards [hk j] with i this
        exact .mk this.1.sep this.1.taps <| this.1.shear.mono hj⟩,
    hf
  intro ε this
  let ⟨j, hj⟩ := (hδt.2.eventually (ge_mem_nhds (this.div_pos three_pos))).exists
  have : t j ≤ ε := by linarith
  refine ⟨_, _, hc j, by grind, by grind, ?_⟩
  rw [← Cone.Sector.Probe.mk_rep (R j), Cone.Sector.Probe.Close, Cone.Sector.Probe.defect_eq_mk,
    Cone.Sector.Probe.defect_eq_mk]
  constructor <;>
    refine
      Ultrafilter.Asymptotic.mk_mono <| Filter.Eventually.mono (hk j) fun _ hi => le_trans ?_ this
  exact hi.2.1
  exact hi.2.2
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {I₁} {S₁ : Profile.Shape}
section
variable {B} [Field B] [CharZero B] {L : Nat.Primes.LocalModel B p} [Bose]
section
abbrev _root_.Nat.Primes.LocalModel.layer (L : p.LocalModel B) (D : Beal.Cut) S₁ :
    ℝ → FnR ℝ → L.Screen D.I S₁ := fun a f => L.raster D.J S₁ a f |>.focus D.I a.coneUp
variable {a b k : ℝ} {c D} (hf : a.Radial f₁)
lemma _root_.Nat.Primes.LocalModel.raster_const : L.raster I₁ S₁ a a = a.coneUp.probeTap :=
  (Real.Radial.raster_completion Real.radialConst.infer1).uniq <| .of_cert .const
lemma _root_.LT.lt.raster_line :
    0 < k → L.raster I₁ S₁ a (a.gLine b k) = L.gQ I₁ S₁ a b k := by
  intro hs
  refine hs.radial_line.raster_completion.uniq (.of_cert ?_)
  let ⟨c, hc⟩ := L.exists_score one_pos
  use hs.radial_line, b, k, c, 1, hs, hc, one_pos
  refine (Filter.eventually_le_atBot a).mono fun b hb => .intro _ <| .intro le_sup_left ⟨le_rfl, ?_,
      hs.upper_pull hc one_pos⟩
  rw [sup_comm (L.gQ ..), sup_assoc, sup_eq_right.mpr (le_rfl.q_le_tap hb le_rfl),
    hs.le.q_floor hb]
section
include hf
lemma _root_.Real.Radial.raster_defect (hg : a.Radial c) : (L.raster I₁ S₁ a f₁).defect
    ((L.raster I₁ S₁) a c) =
        Ultrafilter.asymptoticConst _ (Function.gCost (L.μShape I₁ S₁ 1) f₁ c) :=
            hf.raster_completion.defect hg.raster_completion
lemma _root_.LE.le.raster_pull :
    a ≤ b →
      L.Score c k →
        (L.raster I₁ S₁ a f₁).pull b.coneUp (L.sc S₁ c) =
          L.raster I₁ S₁ b (b.bend k f₁) := by
  refine fun hh hc => Real.Completion.uniq ?_ <| Real.Radial.raster_completion
      (hf.radial_bend hh hc.nonneg)
  have : a.Completion f₁ (L.raster I₁ S₁ a f₁) := hf.raster_completion
  refine ⟨this.radial.radial_bend hh hc.nonneg, fun ε hε => ?_⟩
  let ⟨g, R, ⟨cg, h₁, ⟨h₂, h₃, h₄⟩⟩⟩ := this.step ε hε
  use b.bend k g, R.pull b.coneUp (L.sc S₁ c), ?_, le_trans ?_ h₁, le_trans ?_ h₂,
    Trans.trans (Cone.Sector.Probe.defect_pull_le _ _ _ _) h₃,
    Trans.trans (Cone.Sector.Probe.defect_pull_le.infer2 _ _) h₄
  let ⟨h₀, s, ⟨c₀, k₀, ⟨hs, hc₀, ⟨hk, he⟩⟩⟩⟩ := cg.test
  use cg.radial.radial_bend hh hc.nonneg, h₀, s, c₀, k₀, hs, hc₀, hk
  filter_upwards [he, Filter.eventually_le_atBot b]
  rintro z ⟨X, _, xu, xa, xp⟩ hb
  use L.gQ I₁ S₁ z b 0 ⊔ X.pull z.coneUp (L.sc S₁ c), le_sup_left
  constructor
  refine le_sup_left.sup_le <| xu.probePull_mono.infer1.trans ?_
  rw [Cone.Sector.Probe.pull_sup, L.bose.pull_query_scale le_rfl hc.mem hc.av,
    L.bose.pull_query_scale hs.le hc.mem hc.av]
  exact
    sup_le_sup (hh.gQ_mono le_rfl hc.nonneg.le_add_of_nonneg_right)
      (le_rfl.gQ_mono hs.le hc.nonneg.le_add_of_nonneg_right)
  constructor
  rw [sup_comm <| L.gQ I₁ S₁ z .., sup_assoc, sup_eq_right.mpr
      (le_rfl.q_le_tap hb le_rfl), xa.symm, hh.pull_sc_sup_tap,
      Cone.Sector.Probe.pull_raise.infer2 hb.up_le]
  rw [Cone.Sector.Probe.pull_sup, hc.pull_sc_mul hc₀, mul_comm.infer2, ← hc₀.pull_sc_mul hc]
  exact ((hc₀.lower_pull hk).sup (xp.pull le_rfl hc)).congr fun r hr => by
    have := hc.nonneg.div_nonneg hr.le
    simp [Real.bend]
    grind
  all_goals
    have := cg.radial
    apply MeasureTheory.Measure.integral_le
    apply Real.Radial.cost_int <;> exact Real.Radial.radial_bend (by solve_by_elim) hh hc.nonneg
    exact Real.Radial.cost_int.infer1 (by solve_by_elim) (by solve_by_elim)
    grind [Real.bend]
lemma _root_.Real.Radial.raster_shift t :
    (L.raster I₁ S₁ a f₁).shift t.coneUp = L.raster I₁ S₁ (a + t) (f₁ · + t) := by
  refine Real.Completion.uniq ?_ (Real.Radial.raster_completion (hf.shift t))
  have : a.Completion f₁ (L.raster I₁ S₁ a f₁) := hf.raster_completion
  use this.radial.shift.infer1
  intro ε hε
  let ⟨g, R, ⟨cg, h₁, h₃⟩⟩ := this.step ε hε
  refine ⟨(g · + t), R.shift t.coneUp, ?_, ?_⟩
  let ⟨h, s, ⟨c, k, ⟨hs, hc, ⟨hk, he⟩⟩⟩⟩ := cg.test
  use cg.radial.shift t, h + t, s, c, k, hs, hc, hk
  filter_upwards [(Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id :
          Filter.Tendsto (· - t) ..).eventually
      he] with
    b ⟨X, xl, ⟨xu, xa, xp⟩⟩
  rw [← sub_add_cancel b]
  use X.shift t.coneUp
  constructor
  rwa [← le_rfl.shift_q, Cone.Sector.Probe.shift_le_shift_iff]
  refine ⟨by
    rwa [le_rfl.shift_q.infer1.symm, hs.le.shift_q.infer1.symm,
        Cone.Sector.Probe.shift_sup.infer3.symm,
    Cone.Sector.Probe.shift_le_shift_iff], ⟨by rw
        [xa.symm, Cone.up_add, Cone.Sector.Probe.shift_sup, Cone.Sector.Probe.shift_tap], ?_⟩⟩
  rw [Cone.up_add, ← Cone.Sector.Probe.shift_pull]
  apply xp.shift.infer1.congr
  grind [Real.bend]
  simp_all [Function.gCost, Cone.Sector.Probe.Close]
lemma _root_.LE.le.raster_raise (hab : a ≤ b) : L.raster I₁ S₁ a f₁ ⊔ b.coneUp.probeTap
    = L.raster I₁ S₁ b (Max.max b <| f₁ ·) := by
  rw [Nat.Primes.LocalModel.G.pull_one.infer2.symm,
    hab.raster_pull hf Nat.Primes.LocalModel.G.score_one]
  unfold Real.bend
  simp
lemma _root_.Real.Radial.raster_mono_ae : b.Radial c → a ≤ b → (∀ᵐ r ∂L.μShape I₁ S₁ 1, f₁ r
    ≤ c r) → L.raster I₁ S₁ a f₁ ≤ L.raster I₁ S₁ b c :=
  fun hg hab h => le_sup_left.trans <| by
    rw [hab.raster_raise hf, Cone.Sector.Probe.defect_eq_zero.symm,
      Real.Radial.raster_defect (hf.raise hab) hg, Ultrafilter.Asymptotic.const_eq_zero]
    apply MeasureTheory.integral_eq_zero_of_ae
    filter_upwards [h, MeasureTheory.Measure.Spectrum.positive] with r h hr
    simp_all [hg.le]
lemma _root_.Real.Radial.raster_mono (hg : b.Radial c) (h : (∀ r, 0 < r → f₁ r ≤ c r)) :
    L.raster I₁ S₁ a f₁ ≤ L.raster I₁ S₁ b c := by
  let ⟨r, e, hr⟩ := hg.near.and self_mem_nhdsWithin |>.exists
  exact
    hf.raster_mono_ae hg (Trans.trans (hf.le hr) (Trans.trans (h r hr) e))
      (MeasureTheory.Measure.Spectrum.positive.mono h)
lemma _root_.Nat.Primes.LocalModel.raster_congr (hg : b.Radial c) (h : (∀ r, 0 < r → f₁ r = c r)) :
    L.raster I₁ S₁ a f₁ = L.raster I₁ S₁ b c := le_antisymm (hf.raster_mono hg (by simp_all))
    <| hg.raster_mono hf (by simp_all)
lemma _root_.Real.Radial.tap_le_raster : a.coneUp.probeTap ≤ L.raster I₁ S₁ a f₁ :=
  Nat.Primes.LocalModel.raster_const.ge.trans <|
    Real.Radial.raster_mono Real.radialConst.infer1 hf fun _ hr => hf.le hr
lemma _root_.Real.Radial.raster_cap' :
    (L.raster I₁ S₁ a f₁).cap a.coneUp =
      Ultrafilter.asymptoticConst.infer1 (f₁.gCost (L.μShape I₁ S₁ 1) a) := by
  rw [hf.tap_le_raster.defect_tap_right.symm, Nat.Primes.LocalModel.raster_const.symm,
    hf.raster_defect Real.radialConst.infer1]
lemma _root_.Real.Radial.raster_sup (hg : a.Radial c) : L.raster I₁ S₁ a f₁ ⊔ L.raster I₁ S₁ a c
    = L.raster I₁ S₁ a (f₁ ⊔ c) := by
  have : a.Radial <| f₁ ⊔ c := hf.sup hg
  apply
    LE.le.eq_of_len
      (sup_le (hf.raster_mono this fun _ _ => le_max_left.infer2)
        (hg.raster_mono this fun _ _ => le_max_right.infer2))
  exact sub_left_inj.mp <| by rw [← Cone.Sector.Probe.defect, hf.raster_defect hg,
      Real.Radial.cost_eq_sub.infer1 hf hg,
    map_sub, this.raster_cap'.symm, ← hg.raster_cap', Cone.Sector.Probe.cap,
    Cone.Sector.Probe.cap, sub_sub_sub_cancel_right]
lemma _root_.Real.Radial.raster_inf (hg : a.Radial c) : L.raster I₁ S₁ a f₁ ⊓ L.raster I₁ S₁ a c
    = L.raster I₁ S₁ a (f₁ ⊓ c) := by
  have := hf.inf hg
  symm
  apply
    LE.le.eq_of_len
      (le_inf (this.raster_mono hf fun _ _ => min_le_left.infer2)
        (this.raster_mono hg fun _ _ => min_le_right.infer2))
  apply sub_right_inj.mp
  rw [← LE.le.probeDefect_of_ge (this.raster_mono hf fun _ _ => min_le_left.infer2), ←
    Cone.Sector.Probe.defect_eq_sub_inf, hf.raster_defect this, hf.raster_defect hg]
  exact congrArg.infer1 (Nat.Primes.LocalModel.G.cost_congr _ fun _ => by grind)
end
lemma _root_.Nat.Primes.LocalModel.layer_const : L.layer D S₁ a a = a.coneUp.probeTap := by
  grind [Nat.Primes.LocalModel.raster_const, D.le.focus_tap]
include hf
lemma _root_.Real.Radial.layer_shift t :
    (L.layer D S₁ a f₁).shift t.coneUp = L.layer D S₁ (a + t) (f₁ · + t) := by
  rw [Cone.Sector.Probe.shift_focus _ _ _ D.le, hf.raster_shift, Cone.up_add.infer2.symm]
lemma _root_.Real.Radial.layer_raise :
    a ≤ b → L.layer D S₁ a f₁ ⊔ b.coneUp.probeTap = L.layer D S₁ b (Max.max b <| f₁ ·) := by
  exact fun hab => by rw [D.le.focus_raise.infer1 hab.up_le, hab.raster_raise hf]
end
variable {a h k s t c}
lemma _root_.Nat.Primes.LocalModel.Score.eventual_transfer :
    L.Score c k →
      0 < s →
        Measurable f₁ →
          (∀ b, Real.Radial b (b.bend k f₁)) →
            ∀ᶠ b in Filter.atBot,
              (L.raster I₁ S₁ b (b.gLine h s)).transfer (L.sc S₁ c)
                    ((L.raster I₁ S₁) b (b.bend k f₁)) ⊔
                  a.coneUp.probeTap =
                L.raster I₁ S₁ a (a.gLine h s ⊓ (Max.max a <| f₁ ·)) := by
  intro hc hs hm hf
  have hd : a.Radial (a.gLine h s) := hs.radial_line
  let ⟨l, hl, he⟩ := hd.lower
  filter_upwards [Filter.eventually_le_atBot a, Filter.eventually_le_atBot.infer1] with b ha hb
  have he' : b.Radial (b.gLine h s) := hs.radial_line
  let localVal := hf b
  have : b.Radial fun r => Min.min (b.gLine h s r) <| b.bend k f₁ r + k / r :=
    he'.of_le (he'.measurable.min (localVal.measurable.add (measurable_const.div measurable_id')))
      (fun _ hr =>
        le_min (he'.le hr) <|
          Trans.trans (localVal.le hr) (le_add_of_nonneg_right (hc.nonneg.div_nonneg hr.le)))
      fun _ _ => min_le_left.infer2
  rw [(by
      have hl : (L.raster I₁ S₁) _ _ ≤ (L.raster I₁ S₁) _ _ :=
        this.raster_mono he' fun _ _ => min_le_left.infer2
      symm
      apply LE.le.eq_of_len
      rw [localVal.tap_le_raster.le_transfer_iff.infer3, le_rfl.raster_pull this hc]
      use hl,
        Real.Radial.raster_mono (this.radial_bend le_rfl hc.nonneg) localVal fun _ hr =>
          max_le (localVal.le hr) (sub_le_iff_le_add.mpr min_le_right.infer2)
      rw [localVal.tap_le_raster.len_transfer.infer2, eq_sub_iff_add_eq, eq_sub_iff_add_eq'.symm,
        hl.probeDefect_of_ge.symm, le_rfl.raster_pull he' hc, he'.raster_defect this,
        Real.Radial.raster_defect (he'.radial_bend le_rfl hc.nonneg) localVal]
      refine congrArg.infer1 <| Nat.Primes.LocalModel.G.cost_congr _ ?_
      unfold Real.bend
      grind :
      (L.raster I₁ S₁ _ _).transfer (Nat.Primes.LocalModel.sc L S₁ c) .. =
        L.raster I₁ S₁ _ ..),
    ha.raster_raise this]
  apply
    Nat.Primes.LocalModel.raster_congr (this.raise ha)
      (hd.of_le (hd.measurable.min (measurable_const.max hm))
        (fun _ hp => le_min (hd.le hp) le_max_left.infer2) fun _ _ => min_le_left.infer2)
  intro r hp
  simp [Real.gLine, Real.bend, ← max_add_add_right, sup_inf_left, ← max_assoc, ha.max_eq_left]
  rcases lt_or_ge r l with hlt | hrl
  have : Max.max .. = a := he r hp hlt
  simp_all
  rw [max_eq_left <|
      Trans.trans (le_rfl.add_le_add (hl.div_le_div_of_nonneg_left hc.nonneg hrl))
        (le_sub_iff_add_le.mp hb)]
lemma _root_.Nat.Primes.LocalModel.Score.eventual_transfer_lines (hc : L.Score c k)
    (hs : 0 < s) (ht : 0 < t + k) {j} :
    ∀ᶠ b in Filter.atBot,
      (L.raster I₁ S₁ b (b.gLine h s)).transfer (L.sc S₁ c)
            ((L.raster I₁ S₁) b (b.gLine j (t + k))) ⊔
          a.coneUp.probeTap =
        L.raster I₁ S₁ a (a.gLine h s ⊓ a.gLine j t) := by
  let f := (j - t / ·)
  have : ∀ b, b.bend k f = Real.gLine b j (t + k)
  unfold Real.gLine Real.bend
  grind
  simpa [this] using!
    hc.eventual_transfer (f₁ := f) hs (by fun_prop) fun b => this b ▸ ht.radial_line
end
variable {B} [Field B] [CharZero B] {L : Nat.Primes.LocalModel B p} {a₁ d₁}
  {φ₁ : ∀ i, S₁.X (L.R i) →+ S.X (L.R i)}
def _root_.Real.hRe d (f : FnR ℝ) r :=
  f (d * r)
lemma _root_.Nat.Primes.LocalModel.H.re_line a b s d :
    d.hRe (a.gLine b s) = Real.gLine a b (s / d) := funext fun _ => by simp
        [Real.hRe, Real.gLine, Real.bend, div_div]
structure _root_.Cone.Sector.Law I (d : ℝ) (φ : ∀ i, S₁.X (L.R i) →+ S.X (L.R i)) where
  pos : 0 < d
  pull {a b s} : 0 < s → (L.gQ I S a b s).pull a.coneUp φ ≤ L.gQ I S₁ a b (s / d)
  homogeneous {k} :
    0 < k →
      ∃ c c',
        L.Score c k ∧
          L.Score c' (k / d) ∧
            ∀ᶠ i in Nat.Primes.LocalModel.U B,
              ∀ x, φ i ((L.sc S₁ c' i) x) = L.sc S c i (φ i x)
variable [Bose] {m n} (hm : 0 < m) (hn : 0 < n)
lemma _root_.Cone.Sector.Law.le (law : Cone.Sector.Law I₁ d₁ φ₁) (hf : Real.Radial a₁ f₁) :
    (L.raster I₁ S a₁ f₁).pull a₁.coneUp φ₁ ≤ L.raster I₁ S₁ a₁ (d₁.hRe f₁) := by
  refine Cone.Sector.Probe.defect_le_zero.mp
      <| Ultrafilter.Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  have : a₁.Radial (d₁.hRe f₁) := hf.dilate law.pos
  obtain ⟨g, hg, hg', hle, hc⟩ := this.exists_lsc (L.μShape ..) hε
  apply le_trans <| LE.le.probeDefect_mono ?_ le_rfl
  rwa [hg.raster_defect this, zero_add, Ultrafilter.Asymptotic.const_le]
  have hd := inv_pos.mpr law.pos
  rw [←
    (funext fun _ => by
        unfold Real.hRe
        rw [law.pos.ne'.inv_mul_cancel_left₀] :
      d₁.hRe (Real.hRe _ g) = g)]
  have hf₁ := hg.dilate hd
  refine LE.le.probePull_mono φ₁ (hf.raster_mono hf₁ ?_) |>.trans ?_
  intro r hr
  simpa [Real.hRe, law.pos.ne'.mul_inv_cancel_left₀] using hle.infer1 (hd.mul_pos hr)
  have auxLemma {s b h} (hs : 0 < s) :
    ((L.raster I₁ S) a₁ <| Real.gLine a₁ b s ⊓ Real.gLine a₁ h _).pull .. ≤
      (L.raster I₁ S₁) a₁ (d₁.hRe (a₁.gLine b s ⊓ a₁.gLine h _))
  change _ ≤ (L.raster I₁ S₁) a₁ (d₁.hRe (a₁.gLine b s) ⊓ d₁.hRe (a₁.gLine h _))
  simp only [Nat.Primes.LocalModel.H.re_line]
  let ⟨k, hk⟩ := NoMaxOrder.exists_gt s
  let ⟨c, c', ⟨hc, hc', scale⟩⟩ := law.homogeneous <| hs.trans hk
  have := lt_neg_add_iff_lt.mpr hk
  obtain ⟨e, h₁, h₂⟩ :=
    (Nat.Primes.LocalModel.Score.eventual_transfer_lines hc hs this |>.and <|
        hc'.eventual_transfer_lines (hs.div_pos law.pos) <| by
          rw [add_div.infer3.symm]
          exact this.div_pos law.pos).exists
  rw [← h₁, ← h₂, add_div.infer3.symm]
  intro W x
  simp only [Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.has_sup,
    Ultrafilter.Series.World.has_transfer, Ultrafilter.Series.World.has_tap]
  intro ⟨⟨y, hy, hx⟩, ht⟩
  simp only [this.raster_line, hs.raster_line, LT.lt.raster_line (this.div_pos law.pos),
    LT.lt.raster_line (hs.div_pos law.pos)] at hy hx ⊢
  refine
    ⟨ht,
      ⟨_, (Ultrafilter.Series.World.has_pull.mp (hy.mono (law.pull this))).2,
        Ultrafilter.Series.World.has_pull.mp (hx.mono (law.pull hs)) |>.2.congr ?_⟩,
      ht.1.map _, ht.2.map _⟩
  filter_upwards [scale] with i hi
  funext
  rw [map_sub, hi]
  intro W x hx
  have hf₂ := hf₁.dilate law.pos
  have := hx.mono hf₂.tap_le_raster
  rw [Ultrafilter.Series.World.has_pull]
  use this, Ultrafilter.Series.World.Typed.has_of_approx hx.typed.map.infer1 fun ε hε => ?_
  refine
    Exists.elim
      (hf₁.approx_of_local (L.μShape I₁ S 1)
        (fun j => W.Has (L.raster I₁ S a₁ j) fun i w => φ₁ i <| x i w) ?_ ?_ ?_ hε)
      ?_
  rw [Nat.Primes.LocalModel.raster_const, Ultrafilter.Series.World.has_tap]
  exact .intro hx.typed.map.infer1 <| (Ultrafilter.Series.World.has_tap.mp this).2.map _
  intro _ _ hg hj pg pj
  rw [← hg.raster_sup hj, Ultrafilter.Series.World.has_sup]
  tauto
  intro r hr t ha this
  let ⟨_, ⟨⟨_, _, _, hs, rfl⟩, hle, k⟩⟩ :=
    hf₁.local_tent (hg'.comp (continuous_const.mul continuous_id')) hr ha this
  exact
    .intro _ <| .intro hs.radial_tent
      ⟨Ultrafilter.Series.World.has_pull.mp
          (hx.mono
            (Trans.trans (auxLemma hs)
              (Real.Radial.raster_mono (hs.radial_tent.dilate law.pos) hf₂ fun _ hr =>
                hle _ (law.pos.mul_pos hr)))),
        k⟩
  exact fun j ⟨hj, hj', hc⟩ => ⟨_, hj', by rwa
      [hf₁.raster_defect hj, Ultrafilter.Asymptotic.const_le]⟩
def _root_.LT.lt.unary_law (g : S₁.Unary m n S) :
    Cone.Sector.Law (L := L) I₁ (n / m) fun _ => g.f
    where
  pos := by positivity
  pull
    hs := by
    have : (0 : ℝ) < n := by positivity
    simpa [this.ne'.mul_div_cancel₀, div_div_eq_mul_div, ← mul_div_assoc,
      mul_comm.infer1 (m : ℝ)] using L.bose.pull_query_unary_le g (hs.div_pos this).le
  homogeneous
    hk := by
    have : (0 : ℝ) < n := by positivity
    let ⟨c, hc⟩ := L.exists_score (hk.div_pos this)
    have pow (i : ℕ) : L.Score (c ^ i) (i * (_ / n))
    constructor
    exact L.O.pow_mem hc.mem _
    rw [map_pow, hc.av, Real.exp_nat_mul.infer2.symm, mul_neg]
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
    refine ⟨c ^ n, _, by simpa [this.ne'.mul_div_cancel₀] using pow n, pow m, ?_⟩
    exact (L.eventually_mem_S hc.mem).mono fun i hi x => by
      rw [Nat.Primes.LocalModel.sc, Nat.Primes.LocalModel.sc, L.red_pow hi, L.red_pow hi,
      g.f_scale]
variable (hf : Real.Radial a₁ f₁) (g : Profile.Shape.Unary m n ..)
def _root_.LT.lt.raster_pull_unary_le :
    (((L.raster I₁ S) a₁ f₁).pull a₁.coneUp fun _ => g.f) ≤
      L.raster I₁ S₁ a₁ (f₁ <| n / m * ·) :=
  (hm.unary_law hn g).le hf
def _root_.Real.Radial.raster_pull_unary (reflg : g.Reflects) :
    (((L.raster I₁ S) a₁ f₁).pull a₁.coneUp fun _ => g.f) =
        L.raster I₁ S₁ a₁ (f₁ <| n / m * ·) := by
  let law := hm.unary_law (I₁ := I₁) (L := L) hn g
  let d : ℝ := n / m
  let line' (b : ℚ) := a₁.gLine b 1
  let s b := {r | line' b r ≤ f₁ r}
  let j b := (s b).piecewise (line' b) a₁
  apply le_antisymm <| law.le hf
  rw [Cone.Sector.Probe.defect_le_zero.symm]
  refine Ultrafilter.Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  let p j := L.raster I₁ S₁ a₁ j ≤ (L.raster I₁ S a₁ f₁).pull a₁.coneUp fun _ => g.f
  have : a₁.Radial (d.hRe f₁) := hf.dilate law.pos
  refine
    Exists.elim
      (hε.approx_of_countable (L.μShape I₁ S₁ 1) this p ?_ (fun xc => d.hRe
          (j xc)) ?_ ?_) ?_
  intro _ _ hi hj pi pj
  unfold p
  simpa only [← hi.raster_sup hj] using pi.sup_le pj
  intro b
  let s := s b
  let f₁ := line' b
  have hf' := hf
  have hf : a₁.Radial f₁ := one_pos.radial_line
  have : s.MeasurableSet := measurableSet_le hf.measurable hf'.measurable
  let gg (u : Set ℝ) := u.piecewise f₁ a₁
  have lo u r (hr : 0 < r) : gg u r ≤ f₁ r
  simp [gg, Set.piecewise]
  grind [Real.Radial.le]
  have rad u hu :=
    (hf.of_le (hf.measurable.piecewise hu measurable_const) fun _ hr =>
        iteInduction (hf.le hr) fun _ => le_rfl) <|
      lo u
  have hg := rad s this
  have hh := rad.infer1 this.compl
  let localVal := hg.dilate law.pos
  have hl : L.raster I₁ S₁ a₁ (d.hRe (gg s)) ≤ L.raster I₁ S₁ a₁ (d.hRe f₁) :=
    localVal.raster_mono (hf.dilate law.pos) fun _ hr => lo s _ (law.pos.mul_pos hr)
  rw [show
      L.raster I₁ S₁ a₁ (d.hRe f₁) = (L.raster I₁ S a₁ f₁).pull a₁.coneUp fun _ => g.f
      by
      rw [Nat.Primes.LocalModel.H.re_line, one_pos.raster_line,
        LT.lt.raster_line <| one_div_pos.mpr law.pos]
      have : (0 : ℝ) < n := by positivity
      symm
      simpa [this.ne', div_eq_mul_inv] using
        L.bose.pull_query_unary reflg (one_div_pos.mpr this).le,
    ←
    (by
      rw [hg.raster_sup hh]
      apply Nat.Primes.LocalModel.raster_congr (hg.sup hh) hf
      exact fun x hx => by by_cases h : x ∈ s <;> simp [h, hf.le hx] :
      L.raster I₁ S a₁ _ ⊔ L.raster I₁ S a₁ _ = L.raster I₁ S a₁ f₁),
    Cone.Sector.Probe.pull_sup] at hl
  refine .intro localVal <| le_trans ?_ (LE.le.probePull_mono _ (hg.raster_mono hf' ?_))
  intro W x hx
  have := hx.mono (Plane.tap_le_pull.infer2 _)
  rw [←
    (by
      rw [inf_comm, localVal.raster_inf (hh.dilate law.pos),
        Nat.Primes.LocalModel.raster_const.symm]
      apply
        Nat.Primes.LocalModel.raster_congr (localVal.inf (hh.dilate law.pos))
            Real.radialConst.infer1
      intro x hx
      by_cases h : n / m * x ∈ s <;> simp [h, hf.le (law.pos.mul_pos hx)] :
      _ ⊓ _ = Plane.probeTap _)] at this
  let ⟨y, hy, hz⟩ := Ultrafilter.Series.World.has_inf.mp this
  refine
    Ultrafilter.Series.World.Has.mono
      (Ultrafilter.Series.World.has_inf.mpr
        ⟨y, Ultrafilter.Series.World.has_sup.mpr <| .intro ?_ hy, hz⟩)
      (le_inf (hl.trans (le_rfl.sup_le_sup (law.le hh))) le_rfl)
  simpa using hx.sub (hz.mono (law.le hg))
  simp [Set.piecewise, s, f₁]
  grind [Real.Radial.le]
  intro r hr t _ this
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn <| add_lt_add_left this _
  have : d * r ∈ s b := max_le (hf.le (law.pos.mul_pos hr)) (sub_le_iff_le_add.mpr hb'.le)
  use b
  unfold Real.hRe j
  exact
    Set.piecewise_eq_of_mem _ _ _ this ▸
        (le_sub_iff_add_le.mpr hb.le).trans le_max_right.infer2
  refine fun j ⟨hj, hj', hc⟩ => le_trans (le_rfl.probeDefect_mono hj') ?_
  rwa [this.raster_defect hj, zero_add, Ultrafilter.Asymptotic.const_le]
end
section
open Topology Pointwise
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (I J K : Cone.Sector) (f g h : ℝ → ℝ)
def _root_.Cone.Sector.EnergyLe :=
  ∀ x ∈ I,
    ∀ y ∈ J,
      ∀ z ∈ K,
        ∀ r₁ r₂ r,
          0 ≤ r₁ →
            0 ≤ r₂ →
              0 < r → r₁ + r₂ = r → r₁ * x + r₂ * y = r * z → r * h r ≤ r₁ * f r₁ + r₂ * g r₂
variable {B I J K f g h} [Field B] [CharZero B] {L : Nat.Primes.LocalModel B p}
  (W : L.series.World) (T : Profile.Shape)
lemma _root_.Cone.Sector.EnergyLe.dilate (e : Cone.Sector.EnergyLe I J K f g h) {t} (ht : 0 < t) :
    I.EnergyLe J K (fun r => f (t * r)) (fun ξ₁ => g (t * ξ₁)) fun ξ₁ => h (t * ξ₁) := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr
  grind [ht.le_of_mul_le_mul_left, e x hx y hy z hz _ _ _ (ht.le.mul_nonneg h₁)
  (ht.le.mul_nonneg h₂) (ht.mul_pos hr)]
structure _root_.Nat.Primes.LocalModel.H.Demand where
  height : ℝ
  score : ℝ
def _root_.Nat.Primes.LocalModel.H.Demand.eligible (d : Nat.Primes.LocalModel.H.Demand)
    (f : FnR ℝ) r :=
  r * (d.height - f r) < d.score
abbrev _root_.Ultrafilter.Series.World.hVal :=
  W.Val fun xc => T.X (L.R xc)
variable (I J K f h) {W T}
structure _root_.Cone.Sector.Pair where
  site : Plane
  left : Nat.Primes.LocalModel.H.Demand
  right : Nat.Primes.LocalModel.H.Demand
  height : ℝ
  temp_left : ∀ x ∈ I, x.temp site ≤ left.height
  temp_right : ∀ x ∈ J, x.temp site ≤ right.height
  temp_lower : ∀ x ∈ K, height ≤ x.temp site
lemma _root_.LowerSemicontinuous.demandEventual {f u} (d : Nat.Primes.LocalModel.H.Demand) (hf :
    LowerSemicontinuous f) (h : d.eligible f u) : ∀ᶠ x in 𝓝 u, 0 ≤ x → d.eligible f x := by
  let ⟨c, hc, hc'⟩ := exists_pos_mul_lt (sub_pos.mpr h) u
  have : ContinuousAt (· * (d.height - (f u - c))) u := by fun_prop
  filter_upwards [hf u _ (sub_lt_self _ hc),
    this.eventually_lt_const (by grind : _ < d.score)] with x hx hx' h0
  unfold Nat.Primes.LocalModel.H.Demand.eligible
  nlinarith
lemma _root_.Real.Radial.low_eligible {f u a b w} :
    w.Radial f →
      a ≤ w → 0 ≤ u → -u < b → Nat.Primes.LocalModel.H.Demand.eligible ⟨a - 1, b⟩ f u := by
  intro hf ha hu hb
  unfold Nat.Primes.LocalModel.H.Demand.eligible
  rcases hu.eq_or_lt with rfl | h
  simp_all
  nlinarith [hf.le h]
abbrev _root_.Profile.Shape.Bilin.product {V} :
    T.Bilin S V → W.hVal T → W.hVal S → W.hVal V := fun β x y i w =>
  β.f (x i w) <| y i w
lemma _root_.Profile.Shape.Bilin.product_lsc {I J} [Bose] {V D a u v f g}
    (β : Profile.Shape.Bilin S T V) {x y} :
    Real.Radial u f →
      Real.Radial v g →
        Real.Radial a f₁ →
          a ≤ u →
            a ≤ v →
              I ≤ D.I →
                J ≤ D.I →
                  Cone.Sector.EnergyLe I J D.J f g f₁ →
                    LowerSemicontinuous f →
                      LowerSemicontinuous g →
                        W.Has (L.raster I S u f) x →
                          W.Has (L.raster J T v g) y →
                            W.Has (L.layer D V a f₁) (β.product x y) := by
  intro hf hg hh hu hv hI hJ he hf' hg' hx hy
  have := by
    let ⟨h₁, h₂⟩ :=
      Ultrafilter.Series.World.has_tap.mp
        (hx.mono (Trans.trans (Cone.Sector.Probe.tap_mono hu.up_le) hf.tap_le_raster))
    let ⟨k₁, k₂⟩ :=
      Ultrafilter.Series.World.has_tap.mp <|
        hy.mono <| Trans.trans (Cone.Sector.Probe.tap_mono hv.up_le) hg.tap_le_raster
    exact
      Ultrafilter.Series.World.has_tap.mpr
        ⟨h₁.mono hI |>.map₂ (k₁.mono hJ) fun _ x => β.f x, h₂.map₂ k₂ fun _ x => β.f x⟩
  refine this.typed.has_of_approx fun ε hε => ?_
  let p j := W.Has (L.layer D V a j) (β.product x y)
  refine
    Exists.elim (hh.approx_of_local _ p ?_ ?_ ?_ hε)
      (by
        rintro j ⟨hj, hj', hne⟩
        refine ⟨_, hj', ?_⟩
        rwa [Cone.Sector.Probe.defect_focus.infer2 _ D.le, hh.raster_defect hj,
          Ultrafilter.Asymptotic.const_le])
  unfold p
  rwa [Nat.Primes.LocalModel.layer_const]
  intro _ _ hi hj
  simp [p, Nat.Primes.LocalModel.layer, ← hi.raster_sup hj,
    Cone.Sector.Probe.focus_sup.infer2 _ D.le]
  tauto
  intro r hr t _ ht
  let opens (p : Cone.Sector.Pair I J D.J) :=
    interior {x : ℝ × ℝ | 0 ≤ x.1 → 0 ≤ x.2 → p.left.eligible f x.1 ∧ p.right.eligible g x.2}
  let B r :=
    {p : Cone.Sector.Pair I J D.J | p.left.score + p.right.score < r * (p.height - t)}
  let localVal' := Min.min u v - 1
  let := r * (localVal' - t)
  let ⟨M, hM⟩ := NoMaxOrder.exists_gt (1 - this)
  have hcov : Set.Icc 0 M ×ˢ Set.Icc 0 M ⊆ ⋃ p ∈ B r, opens p
  intro x hx
  have H : ∃ p ∈ B r, p.left.eligible f x.1 ∧ p.right.eligible g x.2
  have hu := hx.1.1
  have hv := hx.2.1
  by_contra hn
  let ok S c a b :=
    (∀ x ∈ I, x.temp S ≤ a) ∧ (∀ x ∈ J, x.temp S ≤ b) ∧ ∀ x ∈ D.J, c ≤ x.temp S
  have hfail {S c a b} (f₁ : ok ..) : r * (c - t) ≤ x.1 * (a - f x.1) + x.2 * (b - g x.2)
  by_contra! hx
  let ⟨d, hd, hd'⟩ := exists_between <| lt_sub_iff_add_lt.mpr hx
  let ⟨e, he, he'⟩ := exists_between <| lt_sub_comm.mp hd'
  exact hn ⟨.mk S ⟨a, d⟩ ⟨b, e⟩ c f₁.1 f₁.2.1 f₁.2.2, lt_sub_iff_add_lt'.mp he', hd, he⟩
  have test {S c a b} (f₁ : ok S c a b) : r * c ≤ x.1 * a + x.2 * b
  by_contra! hx
  let ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr hx) <| r * t - x.1 * f x.1 - x.2 * g x.2
  simp at hn
  have hm {x y : ℝ} (le : x ≤ y) := le.mul_le_mul_of_nonneg_left n.cast_nonneg
  linarith [hfail
      (by
        simp [ok]
        exact ⟨fun _ h => hm (f₁.1 _ h), fun _ h => hm (f₁.2.1 _ h),
          fun _ h => hm (f₁.2.2 _ h)⟩ : ok ((n : ℝ) • S) (n * c) (n * a) (n * b))]
  have hup c : ok c.coneUp c c c := by simp [ok]
  let S : Plane := PiLp.single 2 0 1
  obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, z, hz, e⟩ :=
    (by
      have hI := I.lt.le.mul_le_mul_of_nonneg_left hu
      have := J.lt.le.mul_le_mul_of_nonneg_left hv
      rw [hu.image_mul_left_Icc I.lt.le, hv.image_mul_left_Icc J.lt.le,
        hr.le.image_mul_left_Icc D.J.lt.le, Set.Icc_add_Icc hI this, Set.Icc_inter_Icc,
        Set.nonempty_Icc]
      exact
        max_le
          (le_min (hI.add_le_add this)
            (by
              linarith [test
                  (by
                    simp [ok, S, Real.temp, Cone.Sector.mem_iff]
                    grind : ok (-S) (-D.J.hi) (-I.lo) <| -J.lo)]))
          (le_min
            (test
              (by
                simp [ok, S, Real.temp, Cone.Sector.mem_iff]
                grind : ok S D.J.lo I.hi J.hi))
            (D.J.lt.le.mul_le_mul_of_nonneg_left hr.le)) :
      (_ '' Set.Icc I.lo I.hi + _ '' Set.Icc J.lo J.hi) ∩
          (r * ·) '' Set.Icc D.J.lo D.J.hi |>.Nonempty)
  linarith [ht.mul_lt_mul_of_pos_left hr,
    he x hx y hy z hz _ _ _ hu hv hr (by linarith [test <| hup 1, test (hup (-1))]) e.symm,
    hfail <| hup 0]
  let ⟨p, hp, ⟨h₁, h₂⟩⟩ := H
  refine Set.mem_iUnion₂.mpr ⟨p, hp, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [(continuous_fst.tendsto x).eventually (hf'.demandEventual _ h₁),
    (continuous_snd.tendsto x).eventually (hg'.demandEventual _ h₂)]
  tauto
  let ⟨D₁, hDB, ⟨hD, hcov⟩⟩ :=
    CompactIccSpace.isCompact_Icc.prod CompactIccSpace.isCompact_Icc |>.elim_finite_subcover_image
      (fun _ _ => isOpen_interior) hcov
  let vert b c : Cone.Sector.Pair I J D.J :=
    ⟨localVal'.coneUp, .mk localVal' b, .mk localVal' c, localVal', by simp, by simp,
      by simp⟩
  let E := Insert.insert (vert (-M) 1) (Insert.insert (vert 1 (-M)) D₁)
  have hE : E.Finite := hD.insert.infer1 |>.insert _
  have : ∀ᶠ x in 𝓝 r, E ⊆ B x
  have H := sub_lt_comm.mp hM
  exact
    hE.eventually_all.mpr fun p hp =>
      Filter.tendsto_id.mul_const.infer1.eventually
        (lt_mem_nhds
          ((Set.insert_subset ((add_comm (-M) 1).trans_lt H) (Set.insert_subset H hDB))
            hp))
  let ⟨l, d, ⟨hld, hs', near⟩⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (Filter.inter_mem hr.Ioi_mem_nhds this)
  let s := Set.Icc l d
  have hs := LT.lt.isBand_Icc (near (Set.left_mem_Icc.mpr (hld.1.trans hld.2))).1 d
  have hcov :
    ∀ x y, 0 ≤ x → 0 ≤ y → ∃ p ∈ E, p.left.eligible f x ∧ p.right.eligible g y
  intro x y hx hy
  rcases lt_or_ge M x with f₁ | hx'
  exact
    ⟨_, Or.inl rfl, hf.low_eligible min_le_left.infer2 hx f₁.neg_lt_neg,
      hg.low_eligible min_le_right.infer2 hy <| by linarith⟩
  rcases lt_or_ge M y with f₁ | hy'
  exact
    ⟨_, Or.inr <| Or.inl rfl, hf.low_eligible min_le_left.infer2 hx <| by linarith,
      hg.low_eligible min_le_right.infer2 hy f₁.neg_lt_neg⟩
  let ⟨z, hz, f₁⟩ := Set.mem_iUnion₂.mp (hcov (a := (x, y)) ⟨.intro hx hx', hy, hy'⟩)
  exact .intro z ⟨by tauto, f₁.interior_subset hx hy⟩
  have H : ∀ᶠ b in Filter.atBot, W.Has (L.layer D V b (b.rise t s)) (β.product x y)
  let := hE.fintype
  have loc {a f} (hf : Real.Radial a f) (d : ↥E → Nat.Primes.LocalModel.H.Demand) I S :
    ∀ᶠ b in Filter.atBot,
      ∀ p : Ultrafilter.Series.World.hVal .. → Prop,
        (∀ x y, p x → p y → p (x + y)) →
          (∀ r,
              0 ≤ r →
                ∀ c k,
                    Nat.Primes.LocalModel.Score L c k →
                      ∀ x,
                        (∀ j,
                            (d j).eligible f r →
                              0 < (d j).score + k ∧
                                W.Has ((L.gQ I S b) (d j).height ((d j).score + k)) x) →
                          p fun i w => L.sc S c i (x i w)) →
            ∀ x,
              (W.Has ((L.raster I S a) f)) x →
                p
                  x
                    -- Choose a score shift making every score positive.

  let ⟨n, hn⟩ := _root_.Finite.exists_le fun j => -(d j).score
  let ⟨k, hk⟩ := NoMaxOrder.exists_gt (Max.max 0 n)
  have hk' j : 0 < (d j).score + k := by grind
  have hk : 0 < k := by grind
  let ⟨c, hc⟩ :=
    L.exists_score
      hk
        -- Choose a single query dominating all positive-score demands.

  let ⟨f₁, hh⟩ := _root_.Finite.exists_le (d · |>.height)
  let ⟨s, hs, hs'⟩ :=
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
        (Filter.eventually_all.mpr fun j =>
          Filter.eventually_imp_distrib_left.mpr fun (f₁ : 0 < (d j).score) =>
            (ge_mem_nhds f₁).filter_mono nhdsWithin_le_nhds) |>.exists
  filter_upwards [hc.eventual_transfer (h := f₁) (S₁ := S) hs hf.measurable fun _ =>
      hf.radial_bend_pos hk] with
    b hb p add test x hx
  let ⟨y, hy, hy'⟩ :=
    Ultrafilter.Series.World.has_transfer.mp
      (hx.mono
        (Trans.trans (le_sup_left.trans_eq hb)
          (Real.Radial.raster_mono (hs.radial_line.inf (hf.raise le_rfl)) hf fun _ hr =>
            Trans.trans (min_le_right ..) (max_le (hf.le hr) le_rfl))))
  let scale (z : W.hVal S) := fun i w => L.sc S c i (z i w)
  have hr : p (x - scale y)
  rw [hs.raster_line] at hy'
  simpa [Nat.Primes.LocalModel.sc] using!
    test 0 le_rfl 1 0 Nat.Primes.LocalModel.G.score_one _
      fun j e => by
        simp [Nat.Primes.LocalModel.H.Demand.eligible] at e
        simpa only [add_zero] using .intro e <| hy'.mono (LE.le.gQ_mono (hh _) hs.le (hs' _ e))
        -- For y itself, use the lattice rule and the tests at all positive radii.

  let good g := ∀ z, (W.Has ((L.raster I S b) g)) z → p (scale z)
  let F' := b.bend k f
  suffices good F' by simpa using add.infer2 hr (this y hy)
  have : Real.Radial b F' := hf.radial_bend_pos hk
  let g := fun j => b.gLine (d j).height ((d j).score + k)
  let sig r := {i | g i r ≤ F' r}
  let v (d : ↥(sig '' Set.Ioi 0)) (i : Option ↥d.val) := i.elim (Function.const _ b) (g ·)
  let j d := Finset.univ.sup' Finset.univ_nonempty <| v d
  have hj d := by
    apply Finset.univ_nonempty.sup'_induction (p := Real.Radial b) (v d) fun _ h₁ _ => h₁.sup
    rintro (_ | i) _
    exact Real.radialConst.infer1
    exact LT.lt.radial_line hk'.infer1
  have hc d : good <| j d
  obtain ⟨d, r, hr, rfl⟩ := d
  refine fun z hz => test r hr.le c k hc z fun j hjj => ?_
  let := hk' j
  refine .intro this ?_
  rw [this.raster_line.symm]
  refine hz.mono <| this.radial_line.raster_mono hj.infer1 fun x _ => Finset.le_sup'
      (v ⟨_, r, hr, rfl⟩) (Finset.mem_univ (Option.some ⟨j, (?_ : g j r ≤ F' r)⟩)) x
  apply max_le_max_left
  rw [add_div, sub_sub.infer3.symm]
  exact sub_le_sub_right (sub_le_comm.mpr (hr.le_div_iff₀'.mpr hjj.le)) _
  have H :=
    Finset.inf'_induction (p := fun x => Real.Radial b x ∧ good x) Finset.univ_nonempty j
      (by
        refine fun x hx y hy => ⟨hx.1.inf hy.1, fun z hz => ?_⟩
        rw [← hx.1.raster_inf hy.1, Ultrafilter.Series.World.has_inf] at hz
        let ⟨w, uw, vw⟩ := hz
        convert add.infer2 ((hx.2 _) uw) ((hy.2 _) vw) using 1
        ext
        simp [scale])
      (by solve_by_elim)
  refine fun z hz => H.2 z (hz.mono (H.1.raster_mono this fun r hr => ?_))
  apply Finset.inf'_le j (Finset.mem_univ ⟨_, r, hr, rfl⟩) r |>.trans
  unfold j
  rw [Finset.sup'_apply]
  apply Finset.sup'_le
  rintro (_ | i) _
  exact this.le hr
  exact i.property
  filter_upwards [loc hf (·.val.left) .., loc hg (·.val.right) ..] with b h₁ h₂
  apply (h₁ _ _) _ x hx
  swap
  intro r hr c k hc x hx
  apply (h₂ _ _) _ y hy
  all_goals
    try
      intro i j hi hj
      exact
        hi.add hj |>.congr <|
          Filter.Eventually.of_forall fun i => funext fun _ => by simp [Profile.Shape.Bilin.product]
  intro s₁ hs' d l hd y hy
  let ⟨z, hz, ⟨h₁, h₂⟩⟩ :=
    hcov r s₁ hr
      hs'
        -- One term of the localized product.

  specialize hx ⟨z, hz⟩ h₁
  specialize hy ⟨z, hz⟩ h₂
  have H :=
    L.bose.has_query_bilin (a := b.coneUp) (c := z.site) β hx.1.le hy.1.le
      (by
        refine hI.has_res.mp (hx.2.mono ?_) |>.2
        exact
          L.bose.res_query hx.1.le hI ▸
            L.bose.query_mono hx.1.le le_rfl (by simpa using z.temp_left))
      (by
        refine hJ.has_res.mp (hy.2.mono ?_) |>.2
        exact
          L.bose.res_query hy.1.le hJ ▸
            L.bose.query_mono hy.1.le le_rfl (by simpa using z.temp_right))
  have ht := hx.1.add_pos hy.1
  have hc' := hc.mul hd
  refine
    Ultrafilter.Series.World.has_pull (f := L.sc V (c * d)) (a := b.coneUp)
            (H.mono ?_) |>.2.congr
      ?_
  have := hs.window_rise b t |>.toRadial
  rw [Cone.Sector.Probe.pull_raise.infer2 le_rfl.up_le,
    Cone.Sector.Probe.pull_focus.infer2 _ D.le, D.le.focus_raise _ le_rfl.up_le, ←
    Cone.Sector.Probe.pull_raise.infer2 le_rfl.up_le, le_rfl.raster_pull this hc',
    D.le.focus_le_iff (L.bose.tap_le_query ht.le), L.bose.res_query ht.le D.le]
  apply
    le_trans (b := Nat.Primes.LocalModel.gQ ..) _ <|
      L.bose.query_mono ht.le le_rfl <| by simpa using z.temp_lower
  rw [ht.raster_line.symm]
  exact Real.Radial.raster_mono (this.radial_bend le_rfl hc'.nonneg) ht.radial_line fun r hr => by
    have := sub_le_self b (hc'.nonneg.div_nonneg hr.le)
    unfold Real.bend
    by_cases hrs : r ∈ s
    rw [Real.rise_of_mem.infer2 hrs, max_sub_sub_right.infer3.symm, max_assoc.infer3.symm,
      this.max_eq_left]
    apply max_le_max_left
    have := hr.div_le_iff₀'.mpr (le_of_lt ((near hrs).2 hz))
    rw [add_add_add_comm, add_div _ (k + l), sub_sub.infer3.symm]
    exact sub_le_sub_right (le_sub_comm.mpr this) _
    rw [Real.rise_of_notMem.infer2 hrs, this.max_eq_left]
    exact le_max_left.infer2
  filter_upwards [L.eventually_mem_S hc.mem, L.eventually_mem_S hd.mem] with i hc hd
  exact funext fun _ => by
    simp [Nat.Primes.LocalModel.sc, β.scale_l, β.scale_r,
    L.red_mul hc hd, V.scale_mul_apply]
  let ⟨b, hb, hb'⟩ := (Filter.eventually_le_atBot a).and H |>.exists
  have := hs.window_rise b t |>.toRadial
  refine ⟨_, this.raise hb, .intro ?_ ?_⟩
  unfold p
  rw [← this.layer_raise hb, Ultrafilter.Series.World.has_sup]
  tauto
  filter_upwards [hs'] with x hx
  simpa [Real.rise_of_mem.infer2 hx]
end
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {J₁} [Fintype J₁] [Nonempty J₁] (h₅ s₂ : FnR J₁)
def _root_.Function.roof r :=
  Finset.univ.sup' Finset.univ_nonempty fun j => Max.max 0 <| h₅ j - s₂ j / r
lemma _root_.Function.hinge_le_roof j r : Max.max 0 (h₅ j - s₂ j / r) ≤ h₅.roof s₂ r :=
  Finset.le_sup' (fun j => Max.max 0 <| _ - _ / r) <| Finset.mem_univ j
def _root_.Segre.roof_nonneg r :=
  Trans.trans le_max_left.infer2 (h₅.hinge_le_roof s₂ Classical.ofNonempty r)
lemma _root_.Function.roof_choice r :
    h₅.roof s₂ r = 0 ∨ ∃ j, h₅.roof s₂ r = h₅ j - s₂ j / r := by
  unfold Function.roof
  obtain := Finset.univ_nonempty.exists_mem_eq_sup' fun j => Max.max 0 <| h₅ j - s₂ j / r
  grind
lemma _root_.Segre.roof_as_sup :
    h₅.roof s₂ = Finset.univ.sup' Finset.univ_nonempty fun j r => Max.max 0 <| h₅ j - s₂ j / r :=
  funext fun _ => Eq.symm Finset.sup'_apply.infer3
lemma _root_.Function.radial_roof (hs : ∀ j, 0 < s₂ j) : Real.Radial 0 (h₅.roof s₂) := by
  rw [Segre.roof_as_sup]
  exact
    Finset.sup'_induction.infer2 (fun _ hx _ => hx.sup) fun j _ =>
      LT.lt.hinge.infer2 <| hs j
lemma _root_.Segre.measurable_roof : Measurable (h₅.roof s₂) := by
  unfold Function.roof
  fun_prop
def _root_.Function.segreLoad j r :=
  if h₅.roof s₂ r = h₅ j - s₂ j / r then r⁻¹ else 0
variable [DecidableEq J₁]
def _root_.Function.segreRest j :=
  Function.roof (Function.update h₅ j 0) <| Function.update s₂ j 0
lemma _root_.Function.roof_single j t r :
    h₅.roof (s₂ + Pi.single j t) r = Max.max (h₅.segreRest s₂ j r) (h₅ j - (s₂ j + t) / r) := by
  apply le_antisymm
  refine Finset.sup'_le.infer2 fun i _ => max_le (le_max_of_le_left Segre.roof_nonneg.infer3) ?_
  by_cases hij : i = j
  simp_all
  apply le_max_of_le_left
  simpa [hij, Function.segreRest] using
    Trans.trans le_max_right.infer2
      (Function.hinge_le_roof (Function.update h₅ j 0) (Function.update s₂ j 0) i r)
  refine max_le (Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_) ?_
  by_cases hij : i = j
  simp [hij, Segre.roof_nonneg]
  apply le_trans.infer1 <| Function.hinge_le_roof.infer2 i _
  simp_all
  apply le_trans.infer1 <| Function.hinge_le_roof.infer2 j _
  simp
lemma _root_.Function.roof_lip j t u {r} (hr : 0 < r) : |h₅.roof (s₂ + Pi.single j t) r - h₅.roof
    (s₂ + Pi.single j u) r| ≤ |t - u| / r := by
  simp_all [Function.roof_single, max_comm (h₅.segreRest s₂ j r),
  abs_max_sub_max_le_abs.infer3.trans, ← sub_div, abs_div, hr.abs_of_pos, abs_sub_comm]
lemma _root_.Function.segreExposure (hh : h₅.Injective) j (hp : 0 < h₅ j) (hs : 0 < s₂ j) :
    Profile.logHaar.Integrable (h₅.segreLoad s₂ j) ∧
          HasDerivAt
            (fun t => ∫ r, h₅.roof (s₂ + Pi.single j t) r - (h₅.roof s₂) r ∂Profile.logHaar)
            (-∫ r, h₅.segreLoad s₂ j r ∂Profile.logHaar) 0 := by
  have :
    ∀ᵐ r ∂Profile.logHaar,
      HasDerivAt (fun t => h₅.roof (s₂ + Pi.single j t) r) (-h₅.segreLoad s₂ j r) 0
  filter_upwards [MeasureTheory.ae_all_iff.mpr fun i =>
      MeasureTheory.Measure.ae_ne Profile.logHaar <|
        (s₂ j - Function.update s₂ j 0 i) / (h₅ j - Function.update h₅ j 0 i)] with
    r hr
  have hr : h₅ j - s₂ j / r ≠ h₅.segreRest s₂ j r
  have := by simpa using hr j
  unfold Function.segreRest
  grind [Function.roof_choice]
  have := by simpa using (((hasDerivAt_id' 0).const_add (s₂ j)).div_const r).const_sub (h₅ j)
  rw [Function.segreLoad, (by simpa using h₅.roof_single s₂ j 0 r :)]
  rcases hr.lt_or_gt with hr | hr
  simp [hr.le.max_eq_left, hr.ne'.ite_eq_right]
  apply hasDerivAt_const.infer2 |>.congr_of_eventuallyEq
  filter_upwards [this.continuousAt.eventually_lt continuousAt_const <| by simpa using hr] with t
    ht
  exact Trans.trans (Function.roof_single ..) ht.le.max_eq_left
  simp [hr.le.max_eq_right]
  exact this.congr_of_eventuallyEq <| (continuousAt_const.eventually_lt this.continuousAt
      <| by simpa using hr).mono fun t ht => Trans.trans
      (Function.roof_single ..) ht.le.max_eq_right
  let := s₂ j / 2 / h₅ j
  rw [MeasureTheory.integrable_neg_iff.symm, MeasureTheory.integral_neg.infer1.symm]
  apply
    hasDerivAt_integral_of_dominated_loc_of_lip (bound := Set.Ici.infer1.indicator _)
      (Ici_mem_nhds (neg_lt_zero.mpr hs.half_pos))
  exact
    Filter.Eventually.of_forall fun _ =>
      Segre.measurable_roof.infer2 |>.sub Segre.measurable_roof.infer2 |>.aestronglyMeasurable
  simp
  exact
    MeasurableInv.measurable_inv.ite
        (measurableSet_eq_fun Segre.measurable_roof.infer2 (by fun_prop))
        measurable_const |>.neg.aestronglyMeasurable
  filter_upwards [Profile.logHaar_ae_pos] with r hr
  refine .of_dist_le_mul fun t ht u hu => ?_
  simp
  rcases lt_or_ge r this with hr' | hr'
  have he v (hv : -(s₂ j / 2) ≤ v) : h₅.roof (s₂ + Pi.single j v) r = h₅.segreRest s₂ j r
  rw [Function.roof_single, max_eq_left]
  exact le_trans (sub_nonpos.mpr (hr.le_div_iff₀.mpr (by linarith [lt_div_iff₀ hp hr'])))
      Segre.roof_nonneg.infer3
  simp [he.infer1 ht, he.infer1 hu, mul_nonneg]
  rw [Set.indicator_of_mem <| Set.mem_Ici.mpr hr', abs_inv, hr.abs_of_pos, mul_comm]
  exact (Function.roof_lip.infer1 _ _) _ _ hr
  exact
    measurableSet_Ici.integrable_indicator_iff.mpr
      (LT.lt.logHaar_integrableOn_Ici_inv (hs.half_pos.div_pos hp))
  simp_all
    -- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.Segre.Mesh where
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  (h s e : FnR J)
  inj : h.Injective
  hpos : ∀ j, 0 < h j
  spos : ∀ j, 0 < s j
  enonneg : ∀ j, 0 ≤ e j
  ele : ∀ j, e j ≤ s j
attribute [instance] Segre.Mesh.fin Segre.Mesh.ne
variable (M : Segre.Mesh) (j)
def _root_.Segre.Mesh.so :=
  2 * M.s j - M.e j
lemma _root_.Segre.Mesh.sopos : 0 < M.so j := by
  unfold Segre.Mesh.so
  linarith [M.spos j, M.ele j]
def _root_.Segre.Mesh.G :=
  M.h.roof M.s
def _root_.Segre.Mesh.F :=
  M.h.roof M.so
def _root_.Segre.Mesh.G2 :=
  2 * M.G j
def _root_.Segre.Mesh.residual (w : FnR ℝ) r :=
  Max.max 0 <| 2 * M.F r - w r
lemma _root_.Segre.Mesh.radial_G : Real.Radial 0 M.G :=
  M.h.radial_roof M.s M.spos
lemma _root_.Segre.Mesh.radial_F : Real.Radial 0 M.F :=
  M.h.radial_roof M.so M.sopos
lemma _root_.Segre.Mesh.radial_G2 : Real.Radial 0 M.G2 := by
  unfold Segre.Mesh.G2
  simpa using M.radial_G.const_mul (by simp)
def _root_.Segre.Mesh.exposure :=
  ∫ r, M.h.segreLoad M.s j r ∂Profile.logHaar
lemma _root_.Segre.Mesh.exposure_nonneg : 0 ≤ M.exposure j :=
  MeasureTheory.integral_nonneg_of_ae <|
    Profile.logHaar_ae_pos.mono fun r hr =>
      by
      unfold Function.segreLoad
      positivity
def _root_.Segre.Mesh.gain :=
  ∑ j, M.e j * M.exposure j
def _root_.Segre.Mesh.gap r :=
  r * M.G r - (r * M.h j - M.s j)
lemma _root_.Segre.Mesh.gap_nonneg {r} : 0 ≤ r → 0 ≤ M.gap j r := fun hr => by
  unfold Segre.Mesh.gap
  rcases hr.eq_or_lt with rfl | hr
  simpa using M.spos.infer1.le
  have := Trans.trans le_max_right.infer2 (M.h.hinge_le_roof M.s j r)
  field_simp at this
  unfold Segre.Mesh.G
  linarith
def _root_.Segre.Mesh.Fits (g : Angle) (D : Band) t :=
  ∀ x ∈ g.left,
    ∀ y ∈ g.right,
      ∀ z r₁ r₂ r,
        0 ≤ r₁ →
          0 ≤ r₂ →
            0 < r →
              r₁ + r₂ = r →
                r₁ * x + r₂ * y = r * z →
                  ∀ j,
                    M.gap j r₁ + M.gap j r₂ < M.e j →
                      z ∈ Set.Ioo g.wide.lo g.wide.hi ∧ r ∈ D ∧ 2 * M.e j ≤ r * t
