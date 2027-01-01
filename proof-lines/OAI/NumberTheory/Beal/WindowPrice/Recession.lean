-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.SectorTap.Sweep
import OAI.NumberTheory.Beal.PowerPrice.Zoom
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 45000
noncomputable section
open Classical
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {ι}
section
variable {u : Ultrafilter ι} (L : u.Series) {X} [FiniteNE X] (A : Cone.Env X)
def _root_.WindowPrice.TapList.read : WindowPrice.TapList X → L.Read fun _ => A := fun t =>
  (t.map fun b => b.h.coneUp.readTap fun _ => b.f).sup
theorem _root_.WindowPrice.TapList.read_zero : (0 : WindowPrice.TapList X).read L A = ⊥ :=
  rfl
theorem _root_.WindowPrice.TapList.read_ask {Y} (f : X → Y) h :
    WindowPrice.TapList.read L A (f.tapListAsk h) = h.coneUp.readTap fun _ => f := by
  simp [WindowPrice.TapList.read, Function.tapListAsk]
theorem _root_.WindowPrice.TapList.read_add (s : WindowPrice.TapList X) t :
    (s + t).read .. = s.read .. ⊔ t.read L A := by simp [WindowPrice.TapList.read]
end
variable [Field ι] [NumberField ι] {X} [FiniteNE X] {A : Cone.Env X} {J D N}
  (P : A.Mux ι J D N) {v : FinPlace ι} {κ} (L : v.ScaledModel κ) (δ : FnR D)
def _root_.Cone.Env.Mux.slot i j :=
  P.win i |>.read L (P.band i j) (P.top i j) <| δ i + (P.win i).slope v κ
variable [Fintype D]
def _root_.Cone.Env.Mux.read s :=
  (P.tap s).read .. ⊔
    Finset.univ.sup fun i =>
      Finset.univ.sup fun j => if P.page i j = s then P.slot L δ i j else ⊥
def _root_.Cone.Env.Mux.cost [Fintype J] :=
  ∑ s, Ultrafilter.Asymptotic.st (P.read L δ s).cost
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K} [Field K] [NumberField K] {X} {A : Cone.Env X} {J D N} [Fintype J] [Fintype D]
  [Finite X] [Nonempty X] (P : A.Mux K J D N) {v : FinPlace K} {κ₁}
def _root_.Cone.Env.Mux.curve (h T : ℝ) (γ : Fin (N + 1) → ℝ) i : P.Piece i → N.Curve :=
  fun a =>
  .mk (h.muxHeight T) (P.floorScore h T i) (fun j => P.level h T ⟨i, j, a⟩) fun j =>
    P.coeffScore h T i j + γ j
def _root_.Cone.Env.Mux.baseCost h T b (γ μ : _ → _) :=
  ∑ s, A.drift (Real.coneUp (P.off s * (h * T))) +
      ∑ u,
        (Cone.Sector.atom u.2.2.val (Real.Seed b)).drift (Real.coneUp (P.level h T u)) +
    ∑ i, ∑ a, ∫ r, (P.curve h T (γ i) i a).resid r ∂μ a.val
def _root_.Cone.Env.Mux.baseline h T (L : v.ScaledModel κ₁) (b : FnR L.I) :=
  L.u.asymptoticMk fun k =>
    P.baseCost h T (b k) 0 fun I => L.lab k |>.μ I <| L.b k
def _root_.Cone.Env.Mux.correction v κ (β : D → Fin (N + 1) → ℝ) :=
  ∑ i, P.weight i * (∑ j, j.prob (P.base i) * β i j + (P.win i).slope v κ)
def _root_.Cone.Env.Mux.bid {F} [Field F] [CharZero F] [IsAlgClosed F] h δ β live (e : K →+* F)
    (L : v.ScaledModel κ₁) a (b : FnR L.I) T :=
  L.u.asymptoticMk fun i =>
    P.rig e h T live (b i) |>.bid a (L.lab i).toPriceAt
      ((Real.powerPriceWt ((P.score h T δ) β)) (L.b i))
def _root_.Cone.Env.Mux.core i : P.Piece i :=
  .mk _ <| P.win i |>.cut.mem_parts
structure _root_.Cone.Env.Mux.Schedule (P : A.Mux K J D N) (v : FinPlace K) (κ : ℝ) where
  h : ℝ
  pos : 0 < h
  δ : D → ℝ
  β : D → Fin (N + 1) → ℝ
variable (S : P.Schedule v κ₁) (T : ℝ) {P}
def _root_.Cone.Env.Mux.Schedule.γ i j :=
  S.β i j + (P.win i).slope v κ₁
def _root_.Cone.Env.Mux.Schedule.η i (j : N.Fin) :=
  S.β i j.castSucc - S.δ i
def _root_.Cone.Env.Mux.Schedule.target i j :=
  P.band i j |>.lid 0 (P.top i j) <| S.δ i + (P.win i).slope v κ₁
def _root_.Cone.Env.Mux.Schedule.raiseBy s :=
  P.off s * (S.h * T)
def _root_.Cone.Env.Mux.Schedule.port (i : D) : N.Port
    where
  level j := (P.start i - j.val) * (S.h * T)
  slope j := P.coeffScore S.h T i j.castSucc + S.η i j
abbrev _root_.Cone.Env.Mux.Schedule.curve i a :=
  P.curve S.h T (S.γ i) i a
def _root_.Cone.Env.Mux.Schedule.depth lower i j :=
  S.port T i |>.depth (S.curve T i (P.core i)) lower j
structure _root_.Cone.Env.Mux.Schedule.OK where
  t_pos : 0 < T
  score_gt i t : P.floorScore S.h T i < P.score S.h T S.δ S.β i t
  curve i a : S.curve T i a |>.Valid
  nominal i a : P.curve S.h T 0 i a |>.Valid
  port i : S.port T i |>.Valid
  window lower i j : Function.Window 0 <| S.depth T lower i j
  exterior i j {a} :
    a ≠ P.core i → ∀ r, 0 < r → (S.curve T i a).cap r ≤ (S.port T i).line j r
def _root_.Cone.Env.Mux.Schedule.slotErr lower i j :=
  (P.win i).cut.J.mass * ∫ r, |S.depth T lower i j r - S.target i j r| ∂Profile.logHaar
variable [Fintype D] [Fintype J]
def _root_.Cone.Env.Mux.Schedule.error lower :=
  ∑ _s : J, ∑ i, ∑ j, S.slotErr T lower i j
structure _root_.Cone.Env.Mux.Schedule.Run (L : v.ScaledModel κ₁) where
  ok : S.OK T
  live : Bool
  b : L.I → ℝ
  scale : ∃ g > 0, ∀ k, L.b k = g * b k
  F : Type
  [field : Field F]
  [charZero : CharZero F]
  [isAlgClosed : IsAlgClosed F]
  e : K →+* F
  σ : F →+* L.B
  emb : σ.comp e = L.emb
  z : L.I → ∀ i, P.Term i → L.B
  av k i t :
    (L.lab k).av (z k i t) = Real.exp (-(P.score S.h T S.δ S.β i t / L.b k))
attribute [instance] Cone.Env.Mux.Schedule.Run.field Cone.Env.Mux.Schedule.Run.charZero
  Cone.Env.Mux.Schedule.Run.isAlgClosed
variable {L S T} (R : S.Run T L) [FiniteNE X]
def _root_.Cone.Env.Mux.Schedule.Run.raw :=
  L.u.asymptoticMk fun k =>
    P.rig R.e S.h T R.live (R.b k) |>.cost (L.lab k).toPriceAt R.σ (R.z k)
def _root_.Cone.Env.Mux.Schedule.Run.protocol :=
  if R.live then P.cost L S.δ else 0
def _root_.Cone.Env.Mux.Schedule.Run.backing :=
  L.u.asymptoticMk fun k =>
    P.baseCost S.h T (R.b k) S.γ fun I => L.lab k |>.μ I <| L.b k
def _root_.Cone.Env.Mux.Schedule.Run.Bracket :=
  R.raw - R.backing - L.u.asymptoticConst R.protocol ∈
    Set.Icc (-L.u.asymptoticConst (S.error T Bool.true))
      (L.u.asymptoticConst (S.error T Bool.false))
end
  -- Revised for ShortFLT9, adapted from OpenAI.
abbrev _root_.WindowPrice.Factor :=
  { x : ℝ // 0 < x }
def _root_.WindowPrice.targets :=
  {f |
    Function.Bdd f ∧
      ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (w : J → WindowPrice.Factor),
        ∀ g, 0 ≤ ∑ j, (g * w j).val * f (g * w j)}
lemma _root_.WindowPrice.exists_targets :
    ∃ m : Mean WindowPrice.Factor, ∀ f ∈ WindowPrice.targets, 0 ≤ m f := by
  refine
    Set.meanSolve.infer1 ⟨Real.bddConst 0, Unit, inferInstance, inferInstance, by simp⟩
      (fun _ hf _ hh =>
        ⟨_,
          by
            let ⟨bf, I, ⟨_, ⟨_, u, hf⟩⟩⟩ := hf
            let ⟨bh, J, ⟨_, ⟨_, v, hh⟩⟩⟩ := hh
            use bf.add bh, I × J, inferInstance, inferInstance, fun p => u p.1 * v p.2
            intro g
            simp only [mul_add, Finset.sum_add_distrib]
            apply add_nonneg
            rw [Fintype.sum_prod_type_right]
            refine Finset.sum_nonneg fun j _ => ?_
            simpa only [mul_comm.infer1 <| v j, mul_assoc.infer3.symm] using hf.infer1
            rw [Fintype.sum_prod_type]
            exact Finset.sum_nonneg fun i => by simpa [mul_assoc] using hh <| g * u i,
          fun _ => le_rfl⟩)
      ?_ fun _ h => h.1
  rintro f ⟨-, J, _, _, w, hf⟩
  by_contra!
  refine
    (hf 1).not_gt
      (Finset.univ_nonempty.sum_neg fun j _ => mul_neg_of_pos_of_neg (by grind) (by grind))
def _root_.WindowPrice.factorMean :=
  WindowPrice.exists_targets.choose
variable {κ₁ : ℝ}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
section
variable {K}
abbrev _root_.WindowPrice.TestPrice.At [Field K] [NumberField K]
    (b : WindowPrice.TestPrice K) v κ :=
  b.Transfer fun L : FinPlace.ScaledModel v κ => L.testPrice
structure _root_.WindowPrice.System K [Field K] [NumberField K] where
  C : WindowPrice.TestPrice K
  W v κ : WindowPrice.TestPrice K
  v₀
  /-- Cold simulation. Even by labs agreeing *exactly* on tap-only tests. -/
  C_transfer' :
    C.Transfer fun L : { L : FinPlace.ScaledModel v₀ 0 // L.testPrice.SameTaps C } =>
      L.val.testPrice
  W_transfer v {κ} (h : 0 < κ) : W v κ |>.At v κ
  C_scale {X} [Finite X] [Nonempty X] {A : Cone.Env X} {g} (hg : 0 < g) (t : A.Test K) :
    C.cost (t.scale g) = g * C.cost t
  dom {X} [Finite X] [Nonempty X] {A : Cone.Env X} v {κ} (h : 0 < κ) {t : A.Test K} :
    t.Pure → (W v κ).cost t ≤ C.cost t
  pf {X} [Finite X] [Nonempty X] {A : Cone.Env X} {κ} (h : 0 < κ) {s} {t : A.Test K} :
    t.Covered s →
      ∑ v ∈ s, v.place.weight * (C.cost t - (W v κ).cost t) ≤
        C.cost (t.discount κ) - C.cost t + κ * t.fee
variable [Field K] [NumberField K]
theorem _root_.FinPlace.ScaledModel.testPrice_at {v : FinPlace K} (L : v.ScaledModel κ₁) :
    L.testPrice.At v κ₁ :=
  rfl.transfer_of_eq
section
variable (P : WindowPrice.System K) {X} [FiniteNE X] {A : Cone.Env X} {t : A.Test K}
theorem _root_.WindowPrice.System.C_transfer : P.C.At P.v₀ 0 :=
  P.C_transfer'.trans fun i => rfl.transfer_of_eq
theorem _root_.WindowPrice.System.pf_pure (h : 0 < κ₁) s :
    t.Pure → ∑ v ∈ s, v.place.weight * (P.C.cost t - (P.W v κ₁).cost t) ≤ κ₁ * t.fee := by
  exact fun ht => by simpa [ht.discount] using P.pf h (fun w D h hmem => by simp [ht w D h hmem] :
      t.Covered s)
theorem _root_.WindowPrice.System.pf_single v (h : 0 < κ₁) (ht : t.Pure) : P.C.cost t -
    (P.W v κ₁).cost t ≤ κ₁ * (t.fee / v.place.weight) := by
  simpa [mul_div_assoc.infer3.symm, v.place.weight_pos.le_div_iff₀'] using P.pf_pure h { v } ht
end
open Topology
structure _root_.WindowPrice.Frame K [Field K] [NumberField K] where
  C : WindowPrice.TestPrice K
  W : FinPlace K → ℝ → WindowPrice.TestPrice K
  v₀ : FinPlace K
  ι : Type
  lab : ι → v₀.ScaledModel 0
  ice : C.Transfer (lab · |>.testPrice)
  warm v {κ₁} (hk : 0 < κ₁) : W v κ₁ |>.At v κ₁
variable (F : WindowPrice.Frame K) {X₁ Y} [FiniteNE X₁] [FiniteNE Y] {A₁ : Cone.Env X₁}
  {E : Cone.Env Y} (t₂ : A₁.Test K)
def _root_.WindowPrice.Frame.cold :=
  F.ice.trans fun i => rfl.transfer_of_eq
structure _root_.WindowPrice.Frame.OK {X} [Finite X] [Nonempty X] {A : Cone.Env X}
    (t : A.Test K) where
  same i : t.Taps → (F.lab i).testPrice.cost t = F.C.cost t
  hom {g} : 0 < g → F.C.cost (t.scale g) = g * F.C.cost t
  dom v {κ} : 0 < κ → t.Pure → (F.W v κ).cost t ≤ F.C.cost t
  pf {κ : ℝ} (hk : 0 < κ) {s} :
    t.Covered s →
      ∑ v ∈ s, v.place.weight * (F.C.cost t - (F.W v κ).cost t) ≤
        F.C.cost (t.discount κ) - F.C.cost t + κ * t.fee
def _root_.WindowPrice.Frame.discount_zero : t₂.discount 0 = t₂ := by
  induction t₂ using Cone.Env.Test.induct <;> simp_all
lemma _root_.WindowPrice.Frame.ok_limit (t' : ℕ → Cone.Env.Test K E)
    (h : Function.Each F.OK t') τ (htaps : ∀ n, t₂.Taps → (t' n).Taps)
    (hpure : ∀ n, t₂.Pure → (t' n).Pure) (hcov : ∀ n s, t₂.Covered s → (t' n).Covered s)
    (hfee : ∀ n, (t' n).fee = t₂.fee)
    (lim :
      ∀ {b : WindowPrice.TestPrice K} {v κ},
        b.At v κ →
          ∀ d {g},
            0 < g →
              Filter.Tendsto (fun n => b.cost <| t' n |>.discount d |>.scale g) Filter.atTop
                (𝓝 (b.cost (t₂.discount d |>.scale g) + g * τ))) :
    F.OK t₂ := by
  have price {b : WindowPrice.TestPrice K} {v κ} (hb : b.At v κ) := by
    simpa [WindowPrice.Frame.discount_zero] using lim hb 0 one_pos
  constructor
  intro i ht
  simpa using
    tendsto_nhds_unique_of_eventuallyEq (price (F.lab i).testPrice_at) (price F.cold) <|
      .of_forall fun n => h.infer1.same i <| htaps n ht
  intro g hg
  have := lim F.cold 0 hg
  simp [WindowPrice.Frame.discount_zero] at this
  simpa [mul_add] using
    tendsto_nhds_unique_of_eventuallyEq this ((price F.cold).const_mul g) <|
      .of_forall fun n => h.infer1.hom hg
  intro v κ hk ht
  simpa using
    le_of_tendsto_of_tendsto' (price (F.warm v hk)) (price F.cold) fun n =>
      h n |>.dom v hk <| hpure n ht
  intro κ hk s ht
  simpa using
    le_of_tendsto_of_tendsto'
      (tendsto_finsetSum s fun v _ =>
        ((price F.cold).sub (price (F.warm v hk))).const_mul v.place.weight)
      (((lim F.cold κ one_pos).sub (price F.cold)).add_const _) fun n => by
      simpa [hfee] using h n |>.pf hk <| hcov n s ht
end
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ} (L : v.ScaledModel κ) {X}
  {A : Cone.Env X} {b₁ : WindowPrice.TestPrice K}
section
variable [FiniteNE X] (hb : b₁.At v κ)
include hb
def _root_.WindowPrice.TestPrice.At.cost_congr {t t' : A.Test K}
    (h : ∀ L, t.read L = t'.read L) :=
  hb.eq (.cost t) (.cost t') fun L => (congrArg fun r => Ultrafilter.Asymptotic.st _) <| h L
variable [pr : Profiles] {t t' : A.Test K}
def _root_.WindowPrice.TestPrice.At.cost_le (h : ∀ L, t.read L ≤ t'.read L) :=
  hb.le (.cost t) (.cost t') fun L => L.testPrice_le <| h L
def _root_.WindowPrice.TestPrice.At.cost_le_of_ub {c}
    (h : ∀ L, (t.read L).UB (t'.read L) (L.U.asymptoticConst c)) :=
  hb.le (.cost t) (.add (.cost t') (.const c)) fun L => L.testPrice_le_of_ub <| h L
theorem _root_.WindowPrice.TestPrice.At.cost_zero : b₁.cost (0 : A.Test K) = 0 := (hb.eq
    (.cost _) <| .const 0) fun L => by simp [← Ultrafilter.Asymptotic.const_inj (u :=
    L.U), L.const_testPrice]
variable (t)
theorem _root_.WindowPrice.TestPrice.At.cost_nonneg : 0 ≤ b₁.cost t :=
  hb.cost_zero (A := A) ▸ hb.cost_le (by simp)
variable {t}
theorem _root_.WindowPrice.TestPrice.At.cost_interp {b s} :
    s ∈ Set.Icc 0 1 →
      (∀ L : v.ScaledModel κ,
          Ultrafilter.Series.Read.Interp s (t.read L) (t'.read L) (b.read L)) →
        b₁.cost b ≤ (1 - s) * b₁.cost t + s * b₁.cost t' := fun hs h => (hb.le (.cost b) <| .add
            (.const_mul _ (.cost t)) <| .const_mul s <| .cost t') fun L => by
          rw [Ultrafilter.Asymptotic.const_le.symm, map_add, Ultrafilter.Asymptotic.const_mul,
            Ultrafilter.Asymptotic.const_mul, L.const_testPrice, L.const_testPrice,
            L.const_testPrice]
          exact h.infer1.cost hs
end
inductive _root_.Cone.Env.Test.Mix a b : A.Test K → A.Test K → A.Test K → Prop
  | zero : Mix a b 0 0 0
  |
  run {c h h' H} (hle : H ≤ a * h + b * h') :
    Mix a b (c.testRun h) (c.testRun h') (Cone.Env.Cmd.testRun c H)
  | add {x y z x' y' z'} : Mix a b x y z → Mix a b x' y' z' → Mix a b (x + x') (y + y') (z + z')
section
omit [NumberField K]
variable {a b} (x : A.Test K)
theorem _root_.Cone.Env.Test.mixScale {r s t} (h : t = a * r + b * s) : Cone.Env.Test.Mix a b
    (x.scale r) (x.scale s) (x.scale t) := by
  induction x using Cone.Env.Test.induct
  tauto
  exact h ▸ .run (le_of_eq (by linarith))
  rename_i hx hy
  simpa using hx.add hy
theorem _root_.Cone.Env.Test.Mix.refl s : x.Mix (1 - s) s x x := by
  simpa using x.mixScale (r := 1) (s := 1) (t := 1) <| by grind
theorem _root_.Cone.Env.Test.pad_left : Cone.Env.Test.Mix 1 1 (x.scale 0) x x := by
  simpa using x.mixScale (s := 1) (t := 1) <| by simp
end
variable [FiniteNE X] {x y z : A.Test K}
def _root_.WindowPrice.TestPrice.At.mix [Profiles] (hb : b₁.At v κ) hs (h : x.Mix _ κ₁ y z) :=
  hb.cost_interp hs fun L =>
    (by
      induction h
      exact Real.interp_refl.infer2
      rename_i c _ _ _ h
      cases c
      simpa using Cone.Env.Tap.interp_read L _ h
      simpa using Cone.Env.Win.interp_read_top L _ hs fun _ => by grind
      rename_i hx hy
      simpa using hx.sup hy :
      Ultrafilter.Series.Read.Interp κ₁ (x.read L) (y.read L) <| z.read L)
theorem _root_.FinPlace.ScaledModel.read_scale_zero_of [L.WindowLaws] :
    x.All (fun w => w.slope v κ = 0) → Cone.Env.Test.read L (x.scale 0) = ⊥ := by
  induction x using Cone.Env.Test.induct2 <;> simp_all
def _root_.Cone.Env.Test.Pure.read_scale_zero [L.WindowLaws] (hx : x.Pure) :=
  L.read_scale_zero_of fun _ _ _ h => Eq.slope_one (hx _ _ _ h)
variable [Profiles] (P : WindowPrice.System K) (hκ : 0 < κ) (v)
theorem _root_.WindowPrice.System.C_scale_nonneg (ha : 0 ≤ κ) (x : A.Test K) :
    P.C.cost (x.scale κ) = κ * P.C.cost x := by
  rcases ha.eq_or_lt with rfl | h
  simp
  apply Eq.trans.infer1 <| P.C_transfer.cost_zero (A := A)
  exact P.C_transfer.cost_congr fun L => by rw [L.read_scale_zero_of fun _ =>
      by simp, Cone.Env.Test.read_zero]
  exact P.C_scale h x
include hκ
open Topology
theorem _root_.WindowPrice.System.recession {x y z : A.Test K} (h : x.Mix 1 1 y z) :
    (P.W v κ).cost z ≤ (P.W v κ).cost x + P.C.cost y := by
  obtain ⟨m, hm⟩ :
    ∃ m : Cone.Env.Test ..,
      ∀ t ∈ Set.Ioc 0 1,
        ∃ r : Cone.Env.Test ..,
          r.Pure ∧
            (∀ L : v.ScaledModel κ,
                Ultrafilter.Series.Read.Interp t (x.read L) (r.read L) <| z.read L) ∧
              ∀ L : P.v₀.ScaledModel 0,
                Ultrafilter.Series.Read.Interp (1 / 2) (m.read L)
                    ((y.scale <| 2 * t⁻¹).read L) <|
                  r.read L
  induction h
  use 0,
    fun _ _ =>
      ⟨0, by simp, fun _ => Real.interp_refl.infer2, fun _ => Real.interp_refl.infer2⟩
  rename_i c a b _ _
  cases c
  rename_i u
  use Real.testTap u (2 * a), fun t ht => ⟨Real.testTap u (a + t⁻¹ * b), by simp, ?_, ?_⟩
  intro
  simp
  apply u.interp_read
  grind
  intro L
  simp
  apply u.interp_read L
  grind
  rename_i w D
  let u := { w with d := 1, ne := one_ne_zero, tau := 0, nonneg := le_rfl }
  let := a + w.slope v κ / D.lo
  use Real.testWin u D (2 * this), fun t ht =>
    ⟨Real.testWin u D <| this + t⁻¹ * b, by simp [u], ?_, ?_⟩
  intro L
  simp [rfl.slope_one (w := u)]
  exact w.interp_read_top L ⟨ht.1.le, ht.2⟩ fun r hr => by
    simp [mul_add t, ht.1.ne'.mul_inv_cancel_left₀]
    linarith [mul_le_mul_of_nonneg_left
        (D.pos.div_le_div_of_nonneg_left (L.val_glob w.ne).nonneg hr.1 :
          w.slope.infer2 / r ≤ w.slope.infer2 / D.lo)
        ht.1.le]
  intro L
  simp
  refine w.interp_read_top L (by norm_num) ?_
  grind
  rename_i i j
  let ⟨m, h⟩ := i
  let ⟨n, k⟩ := j
  use m + n
  intro t ht
  let ⟨r, hr, fr, gr⟩ := h t ht
  let ⟨s, hs, fs, gs⟩ := k t ht
  use r + s, Cone.Env.Test.all_add.infer3 |>.mpr ⟨hr, hs⟩
  constructor <;> intro L
  simpa using (fr L).sup (fs L)
  simpa using (gr L).sup (gs L)
  let f t := (1 - t) * (P.W v κ).cost x + P.C.cost y + t * P.C.cost m / 2
  rw [← show f 0 = P.W.infer2.cost x + P.C.cost y by grind]
  apply
    ge_of_tendsto <|
      (by fun_prop : Continuous f).continuousAt.tendsto.mono_left <|
        nhdsWithin_le_nhds (s := Set.Ioi 0)
  filter_upwards [zero_lt_one.Ioc_mem_nhdsGT] with t ht
  let ⟨r, hr, hw, hc⟩ := hm t ht
  have := ht.1
  have := Trans.trans (P.dom v hκ hr) (P.C_transfer.cost_interp (by norm_num) hc)
  rw [P.C_scale (by positivity)] at this
  apply ((P.W_transfer v hκ).cost_interp ⟨ht.1.le, ht.2⟩ hw).trans
  apply (add_le_add_right (this.mul_le_mul_of_nonneg_left ht.1.le) _).trans_eq
  grind
end
variable {K D}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
section
variable {ι} {u : Ultrafilter ι} {L : u.Series} {X} [FiniteNE X] {A : Cone.Env X}
  {G} [AddCommGroup G] [Finite G] {I J T} (R : L.Read fun _ => A) {f}
  (hf : A.Typed I f)
include hf
lemma _root_.LE.le.windowPriceFresh (h : T ≤ I) {P Q : Cone.Sector.Probe L I _} :
    P ≤ Q →
      P.res T = Plane.probeTap 0 →
        Q.defect P = (Q.res T).defect (Plane.probeTap 0) →
          (R.left (fun _ => Cone.Sector.atom T G) ⊔ Q.read fun _ z => f z.1 + z.2).cost =
            (R ⊔ P.read fun _ => f).cost + Q.defect P := fun hle hfresh hdef => by
              let B := Cone.Sector.atom T G
              let g (z : X × G) := f z.1 + z.2
              have hg : ∀ᶠ _ in u.toFilter, (A.prod B).Typed I g :=
                .of_forall fun _ _ _ e => congrArg₂.infer1 (hf e.1) (e.2 h)
              have hfst : ∀ᶠ _ in u.toFilter, (A.prod B).Local .. :=
                .of_forall fun _ => Cone.Env.local_fst
              have : P.read.infer1.left _ = P.read fun _ => g
              apply Ultrafilter.Series.Read.ext
              intro W z hz
              rw [Filter.Eventually.sees_comap hfst,
                Filter.Eventually.worldSees_read (.of_forall fun _ => hf),
                Filter.Eventually.worldSees_read hg]
              have :=
                ((LE.le.has_res h).mp
                    (by
                      rw [hfresh, Ultrafilter.Series.World.has_tap]
                      exact
                        Ultrafilter.Series.World.assigns_atom.mp
                          (Ultrafilter.Series.World.assigns_prod.mp hz).2)).2
              use fun ⟨_, _, hx⟩ => .intro hz <| hx.add this, fun ⟨_, hx⟩ =>
                ⟨hz, (Ultrafilter.Series.World.assigns_prod.mp hz).1,
                  (hx.sub this).congr
                    (.of_forall fun _ => funext fun _ => by simp [g])⟩
              unfold Ultrafilter.Series.Read.left at this
              apply le_antisymm
              rw [← (Ultrafilter.Series.Read.cost_left fun _ => B) <| R ⊔ _]
              simpa [Filter.Eventually.comap_sup hfst, this] using Filter.Eventually.probeRead_ub
                  hg .. |>.sup_left _ |>.cost
              rw [hdef, Cone.Sector.Probe.cost_read_id.infer1.symm]
              refine LE.le.cost_decouple' ?_ (Q.read fun _ => f) ?_
              rw [Ultrafilter.Series.Read.left, Filter.Eventually.comap_sup hfst, this]
              exact sup_le_sup_left (Filter.Eventually.read_mono hg hle) _
              intro W z hz
              rw [Filter.Eventually.sees_comap (.of_forall fun _ => Cone.Env.local_snd),
                Filter.Eventually.worldSees_read (.of_forall fun _ => Cone.Env.typed_atom),
                    LE.le.has_res h]
              have hy := Ultrafilter.Series.World.assigns_prod.mp hz.assigns |>.2
              let := Ultrafilter.Series.World.sees_sup.mp hz
              use hz.assigns, hy, Ultrafilter.Series.World.assigns_atom.mp hy |>.1,
                ((Filter.Eventually.worldSees_read hg
                    (Ultrafilter.Series.World.sees_sup.mp this.1).2).2.sub
                      (Filter.Eventually.worldSees_read (by simp_all)
                          (Filter.Eventually.sees_comap hfst this.2).2).2).congr
                  (.of_forall fun _ => funext fun _ => by simp [g])
end
variable [Field K] [NumberField K] {A : Cone.Env D} {J' T : Cone.Sector} (a : A.Tap K) (s :
  J'.Bisect a.cut.J T) (hi) (t : A.Test K)
def _root_.Cone.Env.Tap.Literal :=
  a.m ≠ 0 ∧ a.cut.J = a.cut.I
def _root_.Cone.Env.Test.Literal :=
  ∀ a h, (.tap a, h) ∈ t → a.Literal
def _root_.Cone.Env.Tap.grow : Cone.Env.Tap K (A.prod (T.atom (a.m.ModO K))) :=
  .mk (.mk a.cut.I J' hi) (fun z => (Nat.ModO.modO_surjective (a.m.modO (a.x z.1) + z.2)).choose)
    (fun x y e => by simp_all [a.typed e.1, s.right_le.trans]) a.m
variable {Y} {E : Cone.Env Y} {f} (hf : E.Local A f)
def _root_.WindowPrice.all_pull p : (t.pull hf).All p ↔ t.All fun w => p <| w.pull hf :=
  by induction t using Cone.Env.Test.induct2 <;> simp_all
def _root_.WindowPrice.discount_pull d : (t.pull hf).discount d = (t.discount d).pull hf := by
  induction t using Cone.Env.Test.induct2 <;> simp_all
variable [Finite D] [FiniteNE Y]
lemma _root_.WindowPrice.fee_left : (t.pull <| Cone.Env.local_fst (B := E)).fee = t.fee := by
  have (w : A.Win K) : (w.pull <| Cone.Env.local_fst (B := E)).rms = w.rms
  let := Fintype.ofFinite D
  let := Fintype.ofFinite Y
  simp only [Cone.Env.Win.rms,
    (by grind :
        @Finset.univ _ Fintype.ofFinite.infer1 =
          (Finset.univ : Finset D) ×ˢ (Finset.univ : Finset Y)),
    Finset.expect_product]
  simp
  induction t using Cone.Env.Test.induct2 <;> simp_all
def _root_.Cone.Sector.gaps (I J : Cone.Sector) :=
  (if J.lo = I.lo then 0 else 1) + if J.hi = I.hi then 0 else 1
def _root_.Cone.Env.Cmd.windowPriceWeight : A.Cmd K → ℕ
  | .win .. => 0
  | .tap a => a.cut.I.gaps a.cut.J + if a.m = 0 then 1 else 0
def _root_.WindowPrice.fuel : A.Test K →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => ch.1.windowPriceWeight)
def _root_.WindowPrice.fuel_run (c : A.Cmd K) h :
    WindowPrice.fuel (c.testRun h) = c.windowPriceWeight :=
  rfl
def _root_.WindowPrice.fuel_pull (hf : E.Local A f) :
    WindowPrice.fuel (t.pull hf) = WindowPrice.fuel t := by
  induction t using Cone.Env.Test.induct2 <;>
    simp_all [WindowPrice.fuel_run, Cone.Env.Cmd.windowPriceWeight]
end
  -- Revised for ShortFLT9, adapted from OpenAI.
variable [Field K] {X} {A : Cone.Env X} (P : A.Mux K Unit D 1)
section
variable [NumberField K]
section
variable [Fintype D]
def _root_.Cone.Env.Mux.windows g d :=
  ∑ i,
    Real.testWin (P.win i) (P.base i)
      (g * (P.top i 0 - d * ((P.win i).tau / (P.base i).hi)))
variable [FiniteNE X]
structure _root_.Cone.Env.Mux.Match (t : Cone.Env.Test K A) where
  win : ∀ p, t.All p → ∀ i, p <| P.win i
  «fee» : ∑ i, (Cone.Env.Cmd.win (P.win i) (P.base i)).fee = t.fee
  read {v κ} (L : FinPlace.ScaledModel v κ) g d :
    (t.discount d |>.scale g).read L =
      (P.tap () |>.scale g).read .. ⊔ Cone.Env.Test.read L (P.windows g d)
end
def _root_.Function.muxSolo (tap : WindowPrice.TapList X) (win : D → A.Win K)
    (base : D → Band) (top : FnR D) : A.Mux K Unit D 1
    where
  off _ := 2
  off_pos := by norm_num
  tap
  win
  base
  start _ := 2
  start_gt := by norm_num
  page := ()
  page_off := by simp
  top i := top i
variable [FiniteNE X]
def _root_.Cone.Env.Mux.solo_scale_one : P.scale 1 1 one_pos = P := by
  have tx (t : WindowPrice.TapList X) : t.scale 1 = t :=
      by induction t using WindowPrice.TapList.induct <;> simp_all
  simp [Cone.Env.Mux.scale, tx]
def _root_.Cone.Env.Mux.solo_scale_comm g h d hd :
    (P.scale h 1 one_pos).scale g d hd = (P.scale g d hd).scale h 1 one_pos := by
  have tx (t : WindowPrice.TapList X) : (t.scale h).scale g = (t.scale g).scale h
  induction t using WindowPrice.TapList.induct <;> simp_all [mul_left_comm]
  simp [Cone.Env.Mux.scale, tx, mul_left_comm]
def _root_.Cone.Env.Mux.solo_scale_empty (he : D → False) g d hd :
    P.scale g d hd = P.scale g 1 one_pos := by
  have : IsEmpty D := .mk he
  simp [Cone.Env.Mux.scale, funext_iff]
variable [Fintype D] {v : FinPlace K} (L : v.ScaledModel κ₁) {t P} (h : P.Match t)
include h
lemma _root_.Cone.Env.Mux.Match.scaled g :
    (P.scale g 1 one_pos).cost L 0 = L.testPrice.cost (t.scale g) := by
  simp [Cone.Env.Mux.cost, FinPlace.ScaledModel.testPrice,
    WindowPrice.Frame.discount_zero t ▸ h.read L g 0, Cone.Env.Mux.read, Cone.Env.Mux.slot,
    Cone.Env.Mux.band, Cone.Env.Mux.windows]
lemma _root_.Cone.Env.Mux.Match.cost₀ : P.cost L 0 = L.testPrice.cost t := by
  simpa [Cone.Env.Mux.solo_scale_one] using h.scaled L 1
end
open Topology
variable {n}
abbrev _root_.Nat.WindowProtocol (D : Type) n :=
  D → Fin (n + 1)
abbrev _root_.Nat.muxFiber n i :=
  Nat.WindowProtocol { i' : D // i' ≠ i } n
variable [DecidableEq D] (i : D)
def _root_.Cone.Env.Mux.line : Fin (n + 1) × n.muxFiber i ≃ n.WindowProtocol D :=
  (Equiv.piSplitAt i (Fin _)).symm
variable [Fintype D] (s : Nat.WindowProtocol D n) (g : WindowPrice.Factor)
  (s₁ : n.WindowProtocol D)
def _root_.Nat.WindowProtocol.gridOffset :=
  (n + 1 :) + 1 + ∑ i, (((n + 1 :) : ℝ) - s i)
def _root_.Nat.WindowProtocol.lt_gridOffset : (n + 1 :) < s.gridOffset :=
  lt_add_of_lt_of_nonneg lt_add_one.infer1
    (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))
def _root_.Cone.Env.Mux.ratioProd : WindowPrice.Factor :=
  ⟨∏ i, Band.ratio (P.base i) ^ (s₁ i).val,
    Finset.prod_pos fun _ _ => pow_pos Band.sensorRatio_pos.infer1 _⟩
def _root_.Cone.Env.Mux.factor :=
  g * P.ratioProd s₁
def _root_.Cone.Env.Mux.stretch :=
  P.scale g.val g.val⁻¹ <| inv_pos.mpr g.property
def _root_.Cone.Env.Mux.grid n : A.Mux K (n.WindowProtocol D) (Σ i : D, n.muxFiber i) (n + 1)
    where
  off := Nat.WindowProtocol.gridOffset
  off_pos s := lt_trans (by positivity) s.lt_gridOffset
  tap s := (P.stretch (P.factor g s)).tap ()
  win F := P.win F.1
  base F := (P.stretch (P.factor g (Cone.Env.Mux.line F.1 (0, F.2)))).base F.1
  start F := Nat.WindowProtocol.gridOffset (Cone.Env.Mux.line F.fst (0, F.snd))
  start_gt F := Nat.WindowProtocol.lt_gridOffset.infer1
  page F j := Cone.Env.Mux.line F.1 (j, F.snd)
  page_off F
    j := by
    simp [Nat.WindowProtocol.gridOffset, Fintype.sum_eq_add_sum_subtype_ne.infer1 F.fst,
      Cone.Env.Mux.line, show ∀ x : { i // i ≠ F.1 }, x.val ≠ F.1 from fun x => x.property]
    ring
  top F j := (P.stretch (P.factor g (Cone.Env.Mux.line F.1 (j, F.2)))).top F.1 0
variable [NumberField K] [Finite X]
def _root_.Cone.Env.Mux.gridFee n :=
  ∑ i,
    P.weight i * (Real.windowPricePsi (Band.ratio (P.base i)) + (P.win i).rms) /
      ∑ j : Fin (n + 1), Band.ratio (P.base i) ^ j.val
def _root_.Cone.Env.Mux.limit_gridFee [Nonempty X] {t} (hm : P.Match t) :
    Filter.atTop.Tendsto P.gridFee (𝓝 t.fee) := hm.fee ▸ tendsto_finsetSum _ fun i _ => by
      let localVal := P.base i
      let q := localVal.ratio
      let := 1 - q
      exact
        (show
              (Cone.Env.Cmd.win _ localVal).fee =
                P.weight i * (q.windowPricePsi + (P.win i).rms) / this⁻¹
              by
              simp [(by
                    rw [Band.width, sub_div, show q = _ / _ from rfl, div_right_comm,
                      localVal.pos.ne'.div_self] :
                    localVal.width = this / localVal.lo),
                Cone.Env.Mux.weight, q, Band.ratio];
              ring ▸
            tendsto_const_nhds.div
              (by
                simp [Fin.sum_univ_eq_sum_range.infer1]
                exact
                  hasSum_geometric_of_lt_one Band.sensorRatio_pos.infer1.le
                      Band.ratio_lt.infer1 |>.tendsto_sum_nat.comp
                    Filter.tendsto_add_atTop_nat.infer1))
          (inv_ne_zero (sub_pos.mpr Band.ratio_lt.infer1).ne')
attribute [simp] WindowPrice.TapList.read_zero WindowPrice.TapList.read_ask
  WindowPrice.TapList.read_add
