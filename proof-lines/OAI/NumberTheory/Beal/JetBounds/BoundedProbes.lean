-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.Profile.RasterDensity
noncomputable section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {ι u} {L : Ultrafilter.Series u} {I} {X Y : TyOn ι} [Finite.Each X]
  [AddCommGroup.Each X] [Finite.Each Y] [AddCommGroup.Each Y] {a}
  {P₁ : Cone.Sector.Probe L I X} (f : ∀ i, X i →+ Y i)
theorem _root_.LE.le.pull_push_of_kernel :
    (∀ i, Function.Surjective <| f i) →
      a.probeTap ≤ P₁ →
        (∀ (W : L.World) x,
            W.Has (a.probeTap : Cone.Sector.Probe L I X) x →
              (∀ i w, f i (x i w) = 0) → W.Has P₁ x) →
          (P₁.push f).pull a f = P₁ := fun hf hp hk => le_antisymm
              ((hp.pull_le_iff_le_push hf).mpr le_rfl) fun W x hx => by
              let ⟨ht, hy⟩ := Ultrafilter.Series.World.has_pull.mp hx
              let ⟨y, hy, he⟩ := Ultrafilter.Series.World.has_push hf hy
              simpa using
                (hk.infer2 (ht.sub (hy.mono hp)) fun j ω => by
                      simpa [sub_eq_zero] using he.symm.congrFun j ω).add
                  hy
@[ext]
structure _root_.Ultrafilter.Series.BProbe {ι u} L I (X : TyOn ι) [Finite.Each X]
    [AddCommGroup.Each X] where
  raw : Cone.Sector.Probe L I X
  floor : Plane.probeTap 0 ≤ raw
  bd : ∃ r, raw.len ≤ Ultrafilter.asymptoticConst u r
theorem _root_.Eq.raw_injective :
    Function.Injective (Ultrafilter.Series.BProbe.raw : L.BProbe I X → _) := fun _ _ =>
  Ultrafilter.Series.BProbe.ext
instance : PartialOrder (L.BProbe I X) :=
  PartialOrder.lift.infer1 Eq.raw_injective
variable {P Q : L.BProbe I X}
theorem _root_.Ultrafilter.Series.BProbe.raw_le : P.raw ≤ Q.raw ↔ P ≤ Q :=
  .rfl
theorem _root_.Ultrafilter.Series.BProbe.raw_mono :
    Monotone (Ultrafilter.Series.BProbe.raw : L.BProbe I X → _) :=
  by solve_by_elim
theorem _root_.Ultrafilter.Series.BProbe.le_iff :
    P ≤ Q ↔ ∀ (W : L.World) x, W.Has Q.raw x → W.Has P.raw x :=
  Iff.rfl
instance : OrderBot (L.BProbe I X)
    where
  bot := .mk _ le_rfl ⟨0, by simp⟩
  bot_le := Ultrafilter.Series.BProbe.floor
theorem _root_.Ultrafilter.Series.BProbe.raw_bot :
    (⊥ : Ultrafilter.Series.BProbe L I X).raw = Plane.probeTap 0 :=
  rfl
theorem _root_.LE.le.bd_of_le : a ≤ P.raw → ∃ r, a.len ≤ u.asymptoticConst r := fun h =>
  let .intro r hr := P.bd
  ⟨r, h.len_mono.trans hr⟩
instance : Min (L.BProbe I X) := ⟨fun P Q => .mk _ (P.floor.le_inf Q.floor) inf_le_left.bd_of_le⟩
variable (P)
theorem _root_.Ultrafilter.Series.BProbe.len_nonneg : 0 ≤ P.raw.len := by
  simpa using P.floor.len_mono
instance : Max (L.BProbe I X) where
  max P
    Q :=
    ⟨_, P.floor.trans le_sup_left, by
      let ⟨a, ha⟩ := P.bd
      let ⟨b, hb⟩ := Q.bd
      use a + b
      exact (le_add_of_nonneg_right (Ultrafilter.Series.BProbe.len_nonneg (P ⊓ Q))).trans
          <| Trans.trans Cone.Sector.Probe.len_sup_add_len_inf.infer2 (ha.add_le_add hb)⟩
instance : Lattice (L.BProbe I X) :=
  (Eq.raw_injective.lattice _) Ultrafilter.Series.BProbe.raw_le .rfl (fun _ _ => rfl) fun _ _ =>
    rfl
variable {κ : Type*} {s : Finset κ} (u₁ : Ultrafilter ι) (Q)
theorem _root_.Ultrafilter.Series.BProbe.raw_sup : (P ⊔ Q).raw = P.raw ⊔ Q.raw :=
  rfl
theorem _root_.Ultrafilter.Series.BProbe.raw_inf : (P ⊓ Q).raw = P.raw ⊓ Q.raw :=
  rfl
theorem _root_.Finset.Nonempty.raw_finset_sup hne (p : κ → L.BProbe I X) :
    (s.sup p).raw = s.sup' hne (p · |>.raw) := by
  rw [Finset.sup'_eq_sup.infer2.symm]
  exact map_finset_sup' (SupHom.mk.infer1 Ultrafilter.Series.BProbe.raw_sup) ..
def _root_.Ultrafilter.bProbeScale (u : Ultrafilter ι) (I : Cone.Sector) :=
  u.asymptoticConst.comp <| I.mass • LinearMap.id
theorem _root_.Ultrafilter.Series.BProbe.scale_apply r :
    u.bProbeScale I r = u.asymptoticConst (I.mass * r) :=
  rfl
theorem _root_.Ultrafilter.Series.BProbe.scale_strictMono : StrictMono (u.bProbeScale I) :=
  fun _ _ h => Ultrafilter.Asymptotic.const_strictMono (h.mul_lt_mul_of_pos_left I.mass_pos)
theorem _root_.Ultrafilter.scale_inj I : Function.Injective (u₁.bProbeScale I) :=
  Ultrafilter.Series.BProbe.scale_strictMono.injective
theorem _root_.Ultrafilter.Series.BProbe.scale_le I {r s} :
    u₁.bProbeScale I r ≤ u₁.bProbeScale I s ↔ r ≤ s :=
  Ultrafilter.Series.BProbe.scale_strictMono.le_iff_le
def _root_.Ultrafilter.Series.BProbe.cap :=
  Ultrafilter.Asymptotic.st P.raw.len / I.mass
theorem _root_.Ultrafilter.Series.BProbe.scale_cap : u.bProbeScale I P.cap = P.raw.len := by
  grind [P.bd, Ultrafilter.Series.BProbe.cap, Ultrafilter.Series.BProbe.scale_apply,
    I.mass_pos.ne'.mul_div_cancel₀, P.len_nonneg.const_st_of_nonneg]
attribute [simp] Ultrafilter.Series.BProbe.raw_bot Ultrafilter.Series.BProbe.raw_sup
  Ultrafilter.Series.BProbe.raw_inf Ultrafilter.Series.BProbe.scale_cap
@[simp]
theorem _root_.Ultrafilter.Series.BProbe.cap_bot :
    ((⊥ : Ultrafilter.Series.BProbe L I X) |>.cap) = 0 := by
  simp [Ultrafilter.Series.BProbe.cap]
variable {P Q}
theorem _root_.LE.le.cap_mono : P ≤ Q → P.cap ≤ Q.cap := fun h => by
  rw [Ultrafilter.Series.BProbe.scale_le.infer2.symm, Ultrafilter.Series.BProbe.scale_cap,
    Ultrafilter.Series.BProbe.scale_cap]
  exact h.len_mono
variable (P Q)
theorem _root_.Ultrafilter.Series.BProbe.cap_nonneg : 0 ≤ P.cap :=
  Ultrafilter.Series.BProbe.cap_bot (X := X) ▸ bot_le.cap_mono
variable {P Q}
def _root_.LE.le.eq_of_cap_le (h : P ≤ Q) (hc : Q.cap ≤ P.cap) := by
  rw [Ultrafilter.Series.BProbe.scale_le.infer2.symm, Ultrafilter.Series.BProbe.scale_cap,
    Ultrafilter.Series.BProbe.scale_cap] at hc
  exact Eq.raw_injective (h.eq_of_len_le hc)
theorem _root_.Ultrafilter.Series.BProbe.cap_le_zero : P.cap ≤ 0 ↔ P = ⊥ := ⟨fun h =>
    (bot_le.eq_of_cap_le (by simpa)).symm, by simp_all⟩
@[simp]
theorem _root_.Ultrafilter.Series.BProbe.cap_eq_zero : P.cap = 0 ↔ P = ⊥ := by
  rw [Ultrafilter.Series.BProbe.cap_le_zero.symm, le_antisymm_iff, and_iff_left P.cap_nonneg]
variable (P Q)
def _root_.Ultrafilter.Series.BProbe.defect :=
  (P ⊔ Q).cap - Q.cap
theorem _root_.Ultrafilter.Series.BProbe.scale_defect :
    u.bProbeScale I (P.defect Q) = P.raw.defect Q.raw := by
  simp [Ultrafilter.Series.BProbe.defect, Cone.Sector.Probe.defect]
variable {P Q}
theorem _root_.LE.le.bProbeDefect_of_ge : Q ≤ P → P.defect Q = P.cap - Q.cap := by
  simp_all [Ultrafilter.Series.BProbe.defect]
variable (P Q)
theorem _root_.Ultrafilter.Series.BProbe.defect_inf :
    P.defect Q = P.cap - (P ⊓ Q).cap := by
  simpa [Ultrafilter.Series.BProbe.defect, sub_eq_sub_iff_add_eq_add] using u.scale_inj I
      <| by simp [Cone.Sector.Probe.len_sup_add_len_inf]
@[simp]
theorem _root_.Ultrafilter.Series.BProbe.defect_bot : P.defect ⊥ = P.cap := by
  simp [Ultrafilter.Series.BProbe.defect]
theorem _root_.Ultrafilter.Series.BProbe.defect_triangle R :
    P.defect R ≤ P.defect Q + Q.defect R := by
  rw [Ultrafilter.Series.BProbe.scale_le.infer2.symm, map_add,
      Ultrafilter.Series.BProbe.scale_defect,
    Ultrafilter.Series.BProbe.scale_defect, Ultrafilter.Series.BProbe.scale_defect]
  grind [Cone.Sector.Probe.defect_triangle]
variable {P Q} (F : L.BProbe I Y)
theorem _root_.LE.le.bProbeDefect_mono {P' Q'} :
    P ≤ P' → Q' ≤ Q → P.defect Q ≤ P'.defect Q' := fun hp hq => by
      rw [Ultrafilter.Series.BProbe.scale_le.infer2.symm, Ultrafilter.Series.BProbe.scale_defect,
        Ultrafilter.Series.BProbe.scale_defect]
      exact hp.probeDefect_mono hq
theorem _root_.Finset.defect_finset_sup s (p : κ → L.BProbe I X) q :
    (s.sup p).defect (s.sup q) ≤ ∑ i ∈ s, (p i).defect (q i) := by
  classical
  induction s using Finset.induction_on
  simp
  rename_i hi ih
  have h {A B C : L.BProbe I X} : (A ⊔ C).defect (B ⊔ C) ≤ A.defect B
  rw [Ultrafilter.Series.BProbe.scale_le.infer2.symm, Ultrafilter.Series.BProbe.scale_defect,
    Ultrafilter.Series.BProbe.scale_defect]
  apply Cone.Sector.Probe.defect_sup_right
  simp [hi.sum_insert]
  refine Trans.trans Ultrafilter.Series.BProbe.defect_triangle.infer3 (h.add_le_add ?_)
  simp [sup_comm q.infer1]
  grind
def _root_.Ultrafilter.Series.BProbe.pull (f : ∀ i, X i →+ Y i) : L.BProbe I X :=
  ⟨_, Plane.tap_le_pull.infer2 _,
    let .intro r h := F.bd;
    ⟨r, Trans.trans (by simpa using F.raw.cap_pull_le f F.floor) h⟩⟩
theorem _root_.Ultrafilter.Series.BProbe.raw_pull : (F.pull f).raw = F.raw.pull 0 f :=
  rfl
@[simp]
theorem _root_.Ultrafilter.Series.BProbe.pull_bot :
    (⊥ : Ultrafilter.Series.BProbe L I Y).pull f = ⊥ :=
  Eq.raw_injective Plane.pull_tap.infer2
variable (G : L.BProbe I Y)
theorem _root_.Ultrafilter.Series.BProbe.pull_sup :
    (F ⊔ G).pull f = F.pull f ⊔ G.pull f :=
  Eq.raw_injective (Cone.Sector.Probe.pull_sup ..)
variable (f₂ : ∀ i, X i →+ Y i) {F G}
theorem _root_.LE.le.bProbePull_mono : F ≤ G → F.pull f₂ ≤ G.pull f₂ :=
  LE.le.probePull_mono f₂
theorem _root_.Ultrafilter.Series.BProbe.pull_finset_sup (s : Finset κ)
    (p : κ → L.BProbe I Y) : (s.sup p).pull f₂ = s.sup fun i => p i |>.pull f₂ :=
  map_finset_sup
    (.mk ⟨fun xc => Ultrafilter.Series.BProbe.pull xc f₂, Ultrafilter.Series.BProbe.pull_sup f₂⟩
        (by simp) :
      SupBotHom ..)
    ..
variable (F G)
theorem _root_.Ultrafilter.Series.BProbe.defect_pull_le :
    (F.pull f).defect (G.pull f) ≤ F.defect G := by
  rw [Ultrafilter.Series.BProbe.scale_le.infer2.symm, Ultrafilter.Series.BProbe.scale_defect,
    Ultrafilter.Series.BProbe.scale_defect]
  apply Cone.Sector.Probe.defect_pull_le
theorem _root_.Ultrafilter.Series.BProbe.cap_pull_le : (F.pull f).cap ≤ F.cap := by
  simpa using F.defect_pull_le f ⊥
theorem _root_.Ultrafilter.Series.BProbe.cap_pull (hf : ∀ᶠ i in u, Function.Surjective <| f i) :
    (F.pull f).cap = F.cap := by
  apply Ultrafilter.scale_inj
  rw [Ultrafilter.Series.BProbe.scale_cap, Ultrafilter.Series.BProbe.raw_pull]
  simpa using F.floor.cap_pull_of_surjective f F.raw hf
variable {W : L.World} {x F G} (f₁ : ∀ i, X i →+ Y i)
theorem _root_.Ultrafilter.Series.BProbe.pull_inj
    (hf : ∀ᶠ i in u, Function.Surjective <| f₁ i) : F.pull f₁ = G.pull f₁ → F = G :=
        fun h => LE.le.eq_of_cap_le (sup_eq_right.mp <| .symm <| le_sup_right.eq_of_cap_le (by simp
        [← Ultrafilter.Series.BProbe.cap_pull.infer2 hf, Ultrafilter.Series.BProbe.pull_sup, h]))
            (by grind [F.cap_pull, G.cap_pull f₁ hf])
theorem _root_.Ultrafilter.Series.BProbe.pull_loss_mono :
    F ≤ G → F.cap - (F.pull f₁).cap ≤ G.cap - (G.pull f₁).cap := fun h => by
      grind [h.bProbeDefect_of_ge ▸
      LE.le.bProbeDefect_of_ge (h.bProbePull_mono f₁) ▸
        Ultrafilter.Series.BProbe.defect_pull_le.infer3]
section
variable {f₁}
theorem _root_.Ultrafilter.Series.BProbe.has_pull :
    W.Has (F.pull f₁).raw x ↔
      W.Has (Plane.probeTap 0 : I.Probe L X) x ∧
        W.Has F.raw fun i w => f₁ i <| x i w :=
  Ultrafilter.Series.World.has_pull
theorem _root_.Ultrafilter.Series.BProbe.cap_tuple [Fintype a] (Q : a → L.BProbe I X) :
    (Finset.univ.sup fun i => Q i |>.pull fun j => Pi.evalAddMonoidHom _ i).cap =
      ∑ i, (Q i).cap := by
  apply le_antisymm
  apply
    le_trans <| by
      simpa using
        Finset.univ.defect_finset_sup
          (fun i => (Q i).pull fun j => Pi.evalAddMonoidHom.infer1 i) fun _ => ⊥
  exact Finset.sum_le_sum fun _ _ => Ultrafilter.Series.BProbe.cap_pull_le.infer2
  rw [Ultrafilter.Series.BProbe.scale_le.infer2.symm, map_sum, Ultrafilter.Series.BProbe.scale_cap]
  simp_rw [Ultrafilter.Series.BProbe.scale_cap]
  let p j := (Q j).raw
  rw [←
    (by
      let q j := (p j).rep
      have : I.probeMk (Ultrafilter.Series.Raw.pi q) = Cone.Sector.Probe.pi p
      apply Cone.Sector.Probe.ext
      simp [Ultrafilter.Series.World.has_mk, Ultrafilter.Series.World.supplies_pi,
        Cone.Sector.Probe.pi, q]
      simp_rw [this.symm, Cone.Sector.Probe.len_mk, Cone.Sector.Probe.len_def]
      unfold Ultrafilter.Series.Raw.len
      rw [((.mk (.of_forall fun i _ _ _ =>
                by
                constructor
                intro h j
                simp_all
                tauto
                exact fun h => ⟨fun k => funext fun j => h j |>.1 k, (h · |>.2)⟩)
              <| .of_forall fun i => by
                simp
                rfl) :
            (Ultrafilter.Series.Ctx.pi fun j => (q j).port I).Iso _ fun _ =>
              Equiv.arrowProdEquivProdArrow.infer3 |>.symm).price,
        Ultrafilter.Series.Ctx.price_pi, Ultrafilter.Series.Raw.seed_price_pi,
        Finset.sum_sub_distrib] :
      (Cone.Sector.Probe.pi p).len = ∑ j, (p j).len)]
  exact LE.le.len_mono <| Iff.rfl.mpr fun W x hx => by
    suffices ∀ i, W.Has (p i) fun j w => x j w i
      by
      simp [Cone.Sector.Probe.pi, Ultrafilter.Series.World.has_mk,
        Ultrafilter.Series.World.known_pi, Ultrafilter.Series.World.supplies_pi]
      simp_all [Ultrafilter.Series.World.has_iff]
    intro
    exact
      (Ultrafilter.Series.BProbe.has_pull.mp
          (hx.mono
            (Ultrafilter.Series.BProbe.raw_mono
              (Finset.le_sup (f := fun i => (Q i).pull _) (by simp))))).2
def _root_.Ultrafilter.Series.BProbe.eq_semantic (h : ∀ (W : L.World) x, _ → (_ ↔ _)) :=
  le_antisymm
    (Ultrafilter.Series.BProbe.le_iff.mpr fun W x hx => h W x (hx.mono Q.floor) |>.mpr hx)
    (Ultrafilter.Series.BProbe.le_iff.mpr fun W x hx => h W x (hx.mono P.floor) hx)
theorem _root_.Ultrafilter.Series.World.Has.tap_map
    (hx : W.Has (a.probeTap : Cone.Sector.Probe L I X) x) (f : ∀ i, X i → _) :
    W.Has (Plane.probeTap a : I.Probe L Y) fun i w => f i <| x i w :=
  Ultrafilter.Series.World.has_tap.mpr
    ⟨hx.typed.map.infer1, Ultrafilter.Series.World.has_tap.mp hx |>.2.map f⟩
variable (P)
theorem _root_.Ultrafilter.Series.BProbe.pull_pull [Finite.Each a] [AddCommGroup.Each a]
    (F : L.BProbe I a) f (g : ∀ i, X i →+ Y i) :
    (F.pull f).pull g = F.pull fun i => (f i).comp (g i) :=
        Ultrafilter.Series.BProbe.eq_semantic fun W x hx => by simp
        [Ultrafilter.Series.BProbe.has_pull, hx.tap_map]
variable {g} (F)
theorem _root_.Ultrafilter.Series.BProbe.pull_congr (h : ∀ᶠ i in u, ∀ x, f₁ i x = g i x) :
    F.pull f₁ = F.pull g := Ultrafilter.Series.BProbe.eq_semantic fun W x hx => by
      simp [Ultrafilter.Series.BProbe.has_pull, hx]
      constructor <;> intro a <;> exact a.congr (h.mono (by grind))
theorem _root_.Ultrafilter.Series.BProbe.pull_zero : F.pull (0 : ∀ i, X i →+ _) = ⊥ :=
  le_bot_iff.mp fun _ _ hx =>
    Ultrafilter.Series.BProbe.has_pull.mpr <| .intro hx Ultrafilter.Series.World.has_zero
variable (f₁ g)
theorem _root_.Ultrafilter.Series.BProbe.pull_add_le :
    F.pull (f₁ + g) ≤ F.pull f₁ ⊔ F.pull g := fun W x hx => by
      simp [Ultrafilter.Series.BProbe.has_pull] at hx
      exact Ultrafilter.Series.BProbe.has_pull.mpr ⟨hx.1.1, hx.1.2.add hx.2.2⟩
def _root_.Ultrafilter.Series.BProbe.Ceil t :=
  P.raw ≤ Plane.probeTap (Real.coneUp t)
end
variable {t A} [Finite A] [AddCommGroup A] (P₂ : L.BProbe I X)
theorem _root_.Ultrafilter.Series.BProbe.Ceil.of_le : Q.Ceil t → P ≤ Q → P.Ceil t :=
  fun h e => le_trans (show P.raw ≤ Q.raw from e) h
theorem _root_.LE.le.ceil_bot : 0 ≤ t → (⊥ : Ultrafilter.Series.BProbe L I X).Ceil t :=
    fun _ => Cone.Sector.Probe.tap_mono <| by simp_all
theorem _root_.Ultrafilter.Series.BProbe.Ceil.sup :
    P.Ceil t → Q.Ceil t → (P ⊔ Q).Ceil t :=
  sup_le
theorem _root_.LE.le.ceil_finset_sup {p : κ → L.BProbe I X} :
    0 ≤ t → (∀ i ∈ s, (p i).Ceil t) → (s.sup p).Ceil t := by
  intro ht h
  rcases s.eq_empty_or_nonempty with rfl | hne
  exact ht.ceil_bot
  simpa [Ultrafilter.Series.BProbe.Ceil, hne.raw_finset_sup]
theorem _root_.Ultrafilter.Series.BProbe.Ceil.pull (h : F.Ceil t) (ht : 0 ≤ t)
    (f : ∀ i, X i →+ _) : F.pull f |>.Ceil t := fun _ _ hx =>
  Ultrafilter.Series.BProbe.has_pull.mpr
    ⟨hx.mono (Cone.Sector.Probe.tap_mono (by simp_all)), hx.tap_map.infer1.mono h⟩
theorem _root_.Ultrafilter.Series.BProbe.len_up t :
    (t.coneUp.probeTap : Cone.Sector.Probe L I A).len =
      u.bProbeScale I (t * Real.log (Nat.card A)) := by
  simp [Cone.Sector.Probe.len_tap, Ultrafilter.Asymptotic.mk_const, mul_assoc,
    Ultrafilter.Series.BProbe.scale_apply]
def _root_.Real.bProbeTap : ℝ → L.BProbe I A := fun t => by
  use Plane.probeTap (Real.coneUp (Max.max t 0)), Cone.Sector.Probe.tap_mono (by simp)
  rw [Ultrafilter.Series.BProbe.len_up, Ultrafilter.Series.BProbe.scale_apply]
  grind
theorem _root_.LE.le.raw_tap :
    0 ≤ t → (Real.bProbeTap t : Ultrafilter.Series.BProbe L I A).raw = t.coneUp.probeTap :=
  fun h => congrArg (Plane.probeTap ∘ Real.coneUp) h.max_eq_left
theorem _root_.LE.le.le_tap {P : L.BProbe I A} : 0 ≤ t → (P ≤ t.bProbeTap ↔ P.Ceil t) :=
  by grind [Ultrafilter.Series.BProbe.raw_le, LE.le.raw_tap, Ultrafilter.Series.BProbe.Ceil]
theorem _root_.LE.le.cap_tap :
    0 ≤ t → (t.bProbeTap : L.BProbe I A).cap = t * Real.log (Nat.card A) :=
        fun _ => u.scale_inj I <| by simp_all [LE.le.raw_tap, Ultrafilter.Series.BProbe.len_up]
theorem _root_.Ultrafilter.Series.BProbe.raw_cool_le :
    0 ≤ t → P₂.raw.shift (-Real.coneUp t) ⊔ Plane.probeTap 0 ≤ P₂.raw := fun _ => by
      apply sup_le.infer1 P₂.floor
      nth_rw 2 [P₂.raw.shift_zero.symm]
      apply Cone.Sector.Probe.shift_mono <;> simp_all
def _root_.Ultrafilter.Series.BProbe.cool : L.BProbe I X → ℝ → L.BProbe I X := fun P₂ t =>
  ⟨P₂.raw.shift (-Real.coneUp (Max.max t 0)) ⊔ Plane.probeTap 0, le_sup_right,
    LE.le.bd_of_le (P₂.raw_cool_le (by simp))⟩
theorem _root_.Ultrafilter.Series.BProbe.cool_le t : P₂.cool t ≤ P₂ := P₂.raw_cool_le <| by simp
theorem _root_.LE.le.raw_cool :
    0 ≤ t → (P₂.cool t).raw = P₂.raw.shift (-t.coneUp) ⊔ Plane.probeTap 0 := by
  simp_all [Ultrafilter.Series.BProbe.cool]
theorem _root_.Ultrafilter.Series.BProbe.cool_bot t :
    (⊥ : Ultrafilter.Series.BProbe L I X).cool t = ⊥ :=
  le_bot_iff.mp Ultrafilter.Series.BProbe.cool_le.infer2
theorem _root_.Ultrafilter.Series.BProbe.cool_sup Q t :
    (P₂ ⊔ Q).cool t = P₂.cool t ⊔ Q.cool t := Eq.raw_injective <| by grind
        [Ultrafilter.Series.BProbe.cool, Ultrafilter.Series.BProbe.raw_sup,
      Cone.Sector.Probe.shift_sup]
variable (s F)
theorem _root_.Ultrafilter.Series.BProbe.cool_finset_sup (p : κ → L.BProbe I X) t :
    (s.sup p).cool t = s.sup fun i => p i |>.cool t :=
  map_finset_sup
    (.mk
        ⟨fun xc => Ultrafilter.Series.BProbe.cool xc t, fun _ _ =>
          Ultrafilter.Series.BProbe.cool_sup ..⟩
        (Ultrafilter.Series.BProbe.cool_bot _) :
      SupBotHom ..)
    ..
theorem _root_.Ultrafilter.Series.BProbe.cool_pull t :
    (F.pull f₁).cool t = (F.cool t).pull f₁ := Eq.raw_injective <| by simp
        [Ultrafilter.Series.BProbe.cool, Ultrafilter.Series.BProbe.raw_pull,
      Cone.Sector.Probe.pull_sup, Cone.Sector.Probe.shift_pull, Plane.pull_tap,
      ← Cone.Sector.Probe.pull_raise]
theorem _root_.Ultrafilter.Series.BProbe.shift_cool :
    0 ≤ t → (P₂.cool t).raw.shift t.coneUp = P₂.raw ⊔ t.coneUp.probeTap := fun ht => by
      simp [ht.raw_cool, Cone.Sector.Probe.shift_sup, Cone.Sector.Probe.shift_tap]
      simp [Cone.Sector.Probe.shift, Cone.Sector.Probe.shiftSeq_shiftSeq, Pi.add_def]
      exact congrArg (· ⊔ _) P₂.raw.shiftSeq_zero
