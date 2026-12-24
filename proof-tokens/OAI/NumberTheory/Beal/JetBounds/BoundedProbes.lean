import OAI.NumberTheory.Beal.Profile.RasterDensity
noncomputable section

-- Revised for ShortFLT9, adapted from OpenAI.

variable {ι «u»} {«L» : Ultrafilter.Series «u»} {I} {«X» Y : ι → Type} [Finite.Each «X»]
    [AddCommGroup.Each «X»] [Finite.Each Y] [AddCommGroup.Each Y] {a} {«P» : Cone.Sector.Probe L I
    «X»} (f : Q i «X» i →+ Y i)
/-- A probe free on all floor-tapped assignments in the kernel descends
along a surjection. The quotient is its pushforward. -/
theorem _root_.LE.le.pull_push_of_kernel : (Q i Function.Surjective <| f i) → a.probeTap ≤ «P» → (∀
    («W» :
    L.World) x, W.Has (a.probeTap : Cone.Sector.Probe L I «X») x →
      (Q i Q «w» f i G x i «w» = 0) → W.Has «P» x) → V P.push f pull a f = «P» := by
  intro hf hp hk
  refine le_antisymm F V hp.pull_le_iff_le_push hf mpr le_rfl F Cone.Sector.Probe.le_iff.mpr names
      «W» x hx J
  let mk ht hy := Ultrafilter.Series.World.has_pull.mp hx
  let receipt y hy he := Ultrafilter.Series.World.has_push hf hy
  simpa   using (hk «W» _ w ht.sub hy.mono hp μ j ω by
    simpa [sub_eq_zero] using he.symm.congrFun j ω).add hy

/-- Probe with bounded length above floor zero. -/
@[ext]
structure _root_.Ultrafilter.Series.BProbe {ι «u» } L I («X» : ι → Type)
    [Finite.Each «X»] [AddCommGroup.Each «X»] where
  raw : Cone.Sector.Probe L I «X»
  floor : Plane.probeTap 0 ≤ raw
  bd : E r raw.len ≤ Ultrafilter.asymptoticConst «u» r

/-! ## Lattice -/

theorem _root_.Eq.raw_injective : Function.Injective (Ultrafilter.Series.BProbe.raw : L.BProbe I
    «X» → _) := cap Ultrafilter.Series.BProbe.ext

instance : PartialOrder G L.BProbe I «X» := PartialOrder.lift _ Eq.raw_injective

variable {«P» «Q» : L.BProbe I «X»}
theorem _root_.Ultrafilter.Series.BProbe.raw_le : P.raw ≤ Q.raw ↔ «P» ≤ «Q» := .rfl

theorem _root_.Ultrafilter.Series.BProbe.raw_mono : Monotone (Ultrafilter.Series.BProbe.raw :
    L.BProbe I «X» → _) := by tauto

theorem _root_.Ultrafilter.Series.BProbe.le_iff :
    «P» ≤ «Q» ↔ ∀ («W» : L.World) x, W.Has Q.raw x → W.Has P.raw x := Cone.Sector.Probe.le_iff

instance : OrderBot G L.BProbe I «X» where
  bot := receipt _ le_rfl mk 0 by simp
  bot_le := Ultrafilter.Series.BProbe.floor

@[simp] theorem _root_.Ultrafilter.Series.BProbe.raw_bot : (⊥ : Ultrafilter.Series.BProbe L I
    «X»).raw = Plane.probeTap 0 := rfl

theorem _root_.LE.le.bd_of_le {q } : q ≤ P.raw → E r q.len ≤ «u».asymptoticConst r :=
    ν h let .intro r hr := P.bd
  mk r h.len_mono.trans hr

instance : Min G L.BProbe I «X» where
  min «P» «Q» := receipt _ F P.floor.le_inf Q.floor inf_le_left.bd_of_le

variable («P»)
theorem _root_.Ultrafilter.Series.BProbe.len_nonneg : Z P.raw.len := by
  simpa   using P.floor.len_mono

instance : Max G L.BProbe I «X» where
  max «P» «Q» := ⟨P.raw ⊔ Q.raw, P.floor.trans le_sup_left, by
    let mk a ha := P.bd
    let mk b hb := Q.bd
    use a+b
    apply (le_add_of_nonneg_right p Ultrafilter.Series.BProbe.len_nonneg «P» ⊓ «Q»).trans
    rw [map_add]
    exact Res Cone.Sector.Probe.len_sup_add_len_inf R ha.add_le_add hb⟩

instance : Lattice G L.BProbe I «X» :=
  Eq.raw_injective.lattice _ Ultrafilter.Series.BProbe.raw_le .rfl (cap rfl) cap rfl

variable («Q»)
@[simp] theorem _root_.Ultrafilter.Series.BProbe.raw_sup : («P» ⊔
    «Q»).raw = P.raw ⊔ Q.raw := rfl

@[simp] theorem _root_.Ultrafilter.Series.BProbe.raw_inf : («P» ⊓
    «Q»).raw = P.raw ⊓ Q.raw := rfl

variable {κ : Type*} {s : Finset κ}
theorem _root_.Finset.Nonempty.raw_finset_sup hne («p» : κ → L.BProbe I «X») :
    V s.sup «p» raw = s.sup' hne J V «p» raw := by
  rw [← Finset.sup'_eq_sup hne]
  exact map_finset_sup' G SupHom.mk Ultrafilter.Series.BProbe.raw Ultrafilter.Series.BProbe.raw_sup
      ..

/-! ## Capacity -/

/-- Convert real capacity (normalized by sector mass) to probe length. -/
def _root_.Ultrafilter.bProbeScale («u» : Ultrafilter ι) (I : Cone.Sector)  :=
  «u».asymptoticConst.comp <| I.mass • LinearMap.id

theorem _root_.Ultrafilter.Series.BProbe.scale_apply r : «u».bProbeScale I r = «u».asymptoticConst
    M I.mass r := rfl

theorem _root_.Ultrafilter.Series.BProbe.scale_strictMono : StrictMono F «u».bProbeScale I :=
  J P h Ultrafilter.Asymptotic.const_strictMono F h.mul_lt_mul_of_pos_left I.mass_pos

theorem _root_.Ultrafilter.scale_inj («u» : Ultrafilter ι) I : Function.Injective F «u».bProbeScale
    I :=
  Ultrafilter.Series.BProbe.scale_strictMono.injective

theorem _root_.Ultrafilter.Series.BProbe.scale_le («u» : Ultrafilter ι) I {r s } : «u».bProbeScale
    I r ≤ «u».bProbeScale I s ↔ r ≤ s
    :=
  Ultrafilter.Series.BProbe.scale_strictMono.le_iff_le

/-- Real length, normalized by sector mass. -/
def _root_.Ultrafilter.Series.BProbe.cap := Ultrafilter.Asymptotic.st
    P.raw.len / I.mass

@[simp] theorem _root_.Ultrafilter.Series.BProbe.scale_cap : «u».bProbeScale
    I P.cap = P.raw.len := by
  let mk _ hb := P.bd
  rw [Ultrafilter.Series.BProbe.cap, Ultrafilter.Series.BProbe.scale_apply,
      I.mass_pos.ne'.mul_div_cancel₀ _]
  exact P.len_nonneg.const_st_of_nonneg hb

@[simp] theorem _root_.Ultrafilter.Series.BProbe.cap_bot : (⊥ : Ultrafilter.Series.BProbe L I
    «X»).«cap» = 0 := by simp [Ultrafilter.Series.BProbe.cap]

section
variable {«P» «Q»}
theorem _root_.LE.le.cap_mono : «P» ≤ «Q» → P.cap ≤ Q.cap := by
  intro h
  rw [← Ultrafilter.Series.BProbe.scale_le .., Ultrafilter.Series.BProbe.scale_cap,
      Ultrafilter.Series.BProbe.scale_cap]
  exact h.len_mono

end
theorem _root_.Ultrafilter.Series.BProbe.cap_nonneg : Z P.cap :=
    Ultrafilter.Series.BProbe.cap_bot   («X» := «X») ▸ bot_le.cap_mono

section
variable {«P» «Q»}
/-- Capacity squeeze. -/
theorem _root_.LE.le.eq_of_cap_le : «P» ≤ «Q» → Q.cap ≤ P.cap → «P» = «Q» := by
  intro h hc
  rw [← Ultrafilter.Series.BProbe.scale_le .., Ultrafilter.Series.BProbe.scale_cap,
      Ultrafilter.Series.BProbe.scale_cap] at hc
  exact Eq.raw_injective F h.eq_of_len_le hc

@[simp] theorem _root_.Ultrafilter.Series.BProbe.cap_le_zero : P.cap ≤ 0 ↔ «P» = ⊥ :=
  by
  constructor
  exact ν h V bot_le.eq_of_cap_le (by simpa) symm
  simp_all

@[simp] theorem _root_.Ultrafilter.Series.BProbe.cap_eq_zero : P.cap = 0 ↔ «P» = ⊥ := by
  rw [← Ultrafilter.Series.BProbe.cap_le_zero, le_antisymm_iff, and_iff_left P.cap_nonneg]

end
/-- Real defect: price for adding `P` given `Q`. -/
def _root_.Ultrafilter.Series.BProbe.defect := («P» ⊔ «Q»).«cap» - Q.cap

@[simp] theorem _root_.Ultrafilter.Series.BProbe.scale_defect :
    «u».bProbeScale I F P.defect «Q» = P.raw.defect Q.raw := by
  rw [Ultrafilter.Series.BProbe.defect, map_sub, Ultrafilter.Series.BProbe.scale_cap,
      Ultrafilter.Series.BProbe.scale_cap, Ultrafilter.Series.BProbe.raw_sup,
      Cone.Sector.Probe.defect]

section
variable {«P» «Q»}
theorem _root_.LE.le.bProbeDefect_of_ge : «Q» ≤ «P» → P.defect «Q» = P.cap - Q.cap := by
    grind [Ultrafilter.Series.BProbe.defect, sup_eq_left]

end
theorem _root_.Ultrafilter.Series.BProbe.defect_inf : P.defect «Q» =
    P.cap - («P» ⊓ «Q»).«cap» := by
  rw [Ultrafilter.Series.BProbe.defect, sub_eq_sub_iff_add_eq_add]
  apply «u».scale_inj I
  simp [Cone.Sector.Probe.len_sup_add_len_inf]

@[simp] theorem _root_.Ultrafilter.Series.BProbe.defect_bot : P.defect ⊥ =
    P.cap := by simp [Ultrafilter.Series.BProbe.defect]

theorem _root_.Ultrafilter.Series.BProbe.defect_triangle («R»: L.BProbe I «X»): P.defect
    «R» ≤ P.defect «Q»
    + Q.defect «R»:= by
  rw [← Ultrafilter.Series.BProbe.scale_le .., map_add, Ultrafilter.Series.BProbe.scale_defect,
      Ultrafilter.Series.BProbe.scale_defect, Ultrafilter.Series.BProbe.scale_defect]
  grind [Cone.Sector.Probe.defect_triangle]

variable {«P» «Q»}
theorem _root_.LE.le.bProbeDefect_mono {P' Q' } : «P» ≤ P' → Q' ≤ «Q» → P.defect «Q» ≤ P'.defect Q'
    := by
  intro hp hq
  rw [← Ultrafilter.Series.BProbe.scale_le .., Ultrafilter.Series.BProbe.scale_defect,
      Ultrafilter.Series.BProbe.scale_defect]
  exact hp.probeDefect_mono hq

theorem _root_.Finset.defect_finset_sup s («p» q : κ → L.BProbe I «X») :
    V s.sup «p» defect F s.sup q ≤ ∑ i ∈  s, V «p» i defect F q i := by
  classical
  induction s using Finset.induction_on
  simp
  rename_i hi ih
  have h {A «B» «C» : L.BProbe I «X»} : (A ⊔ «C»).defect («B» ⊔ «C») ≤ A.defect «B»
  rw [← Ultrafilter.Series.BProbe.scale_le .., Ultrafilter.Series.BProbe.scale_defect,
      Ultrafilter.Series.BProbe.scale_defect]
  apply Cone.Sector.Probe.defect_sup_right
  rw [hi.sum_insert, Finset.sup_insert, Finset.sup_insert]
  refine Ultrafilter.Series.BProbe.defect_triangle .. R h.add_le_add J
  rw [sup_comm, sup_comm eK q]
  grind

/-! ## Pull -/

variable («F» : L.BProbe I Y)
def _root_.Ultrafilter.Series.BProbe.pull (f : Q i «X» i →+ Y i) : L.BProbe I
    «X» :=
  receipt _ eK P Plane.tap_le_pull let .intro r h := F.bd; mk r (by
      simpa   using F.raw.cap_pull_le f F.floor : X F.raw.pull 0 f len ≤ F.raw.len) R h

theorem _root_.Ultrafilter.Series.BProbe.raw_pull : V F.pull f raw =
    F.raw.pull 0 f := rfl

@[simp] theorem _root_.Ultrafilter.Series.BProbe.pull_bot : (⊥ : Ultrafilter.Series.BProbe L I
    Y).pull f = ⊥ := Eq.raw_injective Res
    Plane.pull_tap

variable («G» : L.BProbe I Y)
theorem _root_.Ultrafilter.Series.BProbe.pull_sup : («F» ⊔ «G»).pull f =
    F.pull f ⊔ G.pull f :=
  Eq.raw_injective Res Cone.Sector.Probe.pull_sup

section
variable {«F» «G»} (f : Q i «X» i →+ Y i)
theorem _root_.LE.le.bProbePull_mono : «F» ≤ «G» → F.pull f ≤ G.pull f := LE.le.probePull_mono f

theorem _root_.Ultrafilter.Series.BProbe.pull_finset_sup (s : Finset κ) («p» : κ → L.BProbe I Y) :
    V s.sup «p» pull f = s.sup ν i «p» i |>.pull f :=
  map_finset_sup T G .«mk» ⟨J F Ultrafilter.Series.BProbe.pull f,
      Ultrafilter.Series.BProbe.pull_sup f⟩ F Ultrafilter.Series.BProbe.pull_bot f Res SupBotHom ..

end
theorem _root_.Ultrafilter.Series.BProbe.defect_pull_le : V F.pull f
    defect F G.pull f ≤ F.defect «G» := by
  rw [← Ultrafilter.Series.BProbe.scale_le .., Ultrafilter.Series.BProbe.scale_defect,
      Ultrafilter.Series.BProbe.scale_defect]
  apply Cone.Sector.Probe.defect_pull_le

theorem _root_.Ultrafilter.Series.BProbe.cap_pull_le : V F.pull f «cap» ≤
    F.cap := by
  simpa   using «F».defect_pull_le f ⊥

theorem _root_.Ultrafilter.Series.BProbe.cap_pull (hf : tail i «u»
    Function.Surjective <| f i) :
    V F.pull f «cap» = F.cap := by
  apply Ultrafilter.scale_inj ..
  rw [Ultrafilter.Series.BProbe.scale_cap,  Ultrafilter.Series.BProbe.raw_pull]
  simpa   using F.floor.cap_pull_of_surjective f F.raw hf

variable {«F» «G»} {«W» : L.World} {x} (f : Q i «X» i →+ Y i)
theorem _root_.Ultrafilter.Series.BProbe.pull_inj (hf: tail i «u» Function.Surjective <| f i) :
    F.pull f = G.pull f ↔ «F» = «G» := by
  refine mk (ν h J) by grind
  apply LE.le.eq_of_cap_le
  apply sup_eq_right.mp
  symm
  apply le_sup_right.eq_of_cap_le
  rw [← Ultrafilter.Series.BProbe.cap_pull f _ hf, ← «G».cap_pull f hf,
      Ultrafilter.Series.BProbe.pull_sup, h, sup_idem]
  rw [← «F».cap_pull f hf, ← «G».cap_pull f hf, h]

theorem _root_.Ultrafilter.Series.BProbe.pull_loss_mono : «F» ≤ «G» → F.cap - V F.pull f «cap» ≤
    G.cap - V G.pull f «cap» := by
  intro h
  rw [sub_le_sub_iff, add_comm, ← sub_le_sub_iff, ← h.bProbeDefect_of_ge, ←
      LE.le.bProbeDefect_of_ge F h.bProbePull_mono f]
  exact Ultrafilter.Series.BProbe.defect_pull_le ..

section
variable {f}
theorem _root_.Ultrafilter.Series.BProbe.has_pull :
    W.Has V F.pull f raw x ↔
      W.Has (Plane.probeTap 0 : I.Probe L «X») x ∧
      W.Has F.raw μ i «w» f i <| x i «w» := Ultrafilter.Series.World.has_pull

/-- Capacity of a tuple with independent probes on its coordinates. -/
theorem _root_.Ultrafilter.Series.BProbe.cap_tuple {α } [Fintype α] («Q» : α → L.BProbe I «X») :
    (Finset.univ.sup ν i «Q» i |>.pull
      ν j Pi.evalAddMonoidHom _ i).«cap» =
      S i V «Q» i «cap» := by
  apply le_antisymm
  apply le_trans <| by simpa using Finset.univ.defect_finset_sup (ν i V «Q» i pull ν j
      Pi.evalAddMonoidHom F «X» j i) k ⊥
  exact Finset.sum_le_sum cap Ultrafilter.Series.BProbe.cap_pull_le ..
  rw [← Ultrafilter.Series.BProbe.scale_le .., map_sum, Ultrafilter.Series.BProbe.scale_cap]
  simp_rw [Ultrafilter.Series.BProbe.scale_cap]
  let «p» j := V «Q» j raw
  have : V Cone.Sector.Probe.pi «p» len = S j V «p» j len := by
    let q j := V «p» j rep
    have : I.probeMk F Ultrafilter.Series.Raw.pi q = Cone.Sector.Probe.pi «p»
    apply Cone.Sector.Probe.ext
    intros
    simp [Ultrafilter.Series.World.has_mk, Ultrafilter.Series.World.known_pi,
        Ultrafilter.Series.World.supplies_pi, Cone.Sector.Probe.pi, q]
    rw [← this, Cone.Sector.Probe.len_mk]
    simp_rw [Cone.Sector.Probe.len_def]
    unfold Ultrafilter.Series.Raw.len
    rw [(⟨.of_forall ν i k cap
          by
    constructor
    intro h j
    simp_all
    tauto
    exact ν h ⟨ν «k» funext ν j h j |>.1 «k», J X h⟩,
      .of_forall ν i by
          simp
          rfl⟩ : (Ultrafilter.Series.Ctx.pi ν j V q j port I).Iso _ k Equiv.arrowProdEquivProdArrow
              .. |>.symm).price,
              Ultrafilter.Series.Ctx.price_pi, Ultrafilter.Series.Raw.seed_price_pi,
                  Finset.sum_sub_distrib]
  rw [← this]
  apply LE.le.len_mono
  refine Cone.Sector.Probe.le_iff.mpr names «W» x hx J
  suffices Q i W.Has F «p» i μ j «w» x j «w» i by
    simp only [Cone.Sector.Probe.pi, Ultrafilter.Series.World.has_mk,
        Ultrafilter.Series.World.known_pi, Ultrafilter.Series.World.supplies_pi]
    simpa only [Ultrafilter.Series.World.has_iff, forall_and] using this
  intro i
  exact Ultrafilter.Series.BProbe.has_pull.mp w hx.mono Ultrafilter.Series.BProbe.raw_mono
      (Finset.le_sup (f := ν i «Q» i |>.pull _) F Finset.mem_univ
      i) |>.2

def _root_.Ultrafilter.Series.BProbe.eq_semantic (h : ∀ («W» : L.World) x, W.Has _ x →
      (W.Has P.raw x ↔ W.Has Q.raw x)) := le_antisymm (Ultrafilter.Series.BProbe.le_iff.mpr names
          «W» x hx h «W» x F hx.mono
          Q.floor |>.mpr hx) F Ultrafilter.Series.BProbe.le_iff.mpr names «W» x hx h «W» x F
              hx.mono P.floor hx

/-- Tap image (also for non-homogeneous maps). -/
theorem _root_.Ultrafilter.Series.World.Has.tap_map {a } (hx : W.Has (a.probeTap :
    Cone.Sector.Probe L I «X») x) (f : J Q i «X» Y i) :
    W.Has (Plane.probeTap a : I.Probe L Y) μ i «w» f i <| x i «w» :=
  Ultrafilter.Series.World.has_tap.mpr mk F hx.typed.map f (Ultrafilter.Series.World.has_tap.mp
      hx).2.map f

variable («P»)
@[simp] theorem _root_.Ultrafilter.Series.BProbe.pull_id : P.pull (ν i .id
    _) = «P» := by
  apply Ultrafilter.Series.BProbe.eq_semantic
  simp_all [Ultrafilter.Series.BProbe.has_pull]

theorem _root_.Ultrafilter.Series.BProbe.pull_pull {«X» Y «Z» : TyOn ι} [Finite.Each «X»]
    [AddCommGroup.Each «X»] [Finite.Each Y] [AddCommGroup.Each Y] [Finite.Each «Z»]
    [AddCommGroup.Each «Z»] («F» : L.BProbe I «Z») f (g : Q i «X» i →+ Y i) :
    V F.pull f pull g = F.pull ν i f i K comp g i := by
  apply Ultrafilter.Series.BProbe.eq_semantic
  intro «W» x hx
  simp [Ultrafilter.Series.BProbe.has_pull, hx, hx.tap_map]

variable («F») {g : Q i «X» i →+ Y i}
theorem _root_.Ultrafilter.Series.BProbe.pull_congr (h
    : tail i «u» Q x f i x = g i x) :
    F.pull f = F.pull g := by
  apply Ultrafilter.Series.BProbe.eq_semantic
  intro «W» x hx
  simp only [Ultrafilter.Series.BProbe.has_pull,hx,true_and]
  constructor <;> intro a <;> exact a.congr p h.mono by grind

theorem _root_.Ultrafilter.Series.BProbe.pull_zero : F.pull (0 : Q i «X» i →+
    Y i) = ⊥ :=
  le_bot_iff.mp <| Ultrafilter.Series.BProbe.le_iff.mpr J P hx
      Ultrafilter.Series.BProbe.has_pull.mpr mk hx Ultrafilter.Series.World.has_zero

variable (f g)
theorem _root_.Ultrafilter.Series.BProbe.pull_add_le :
    F.pull B f g ≤ F.pull f ⊔ F.pull g := by
  intro «W» x hx
  simp only [Ultrafilter.Series.BProbe.raw_sup, Ultrafilter.Series.World.has_sup,
      Ultrafilter.Series.BProbe.has_pull] at hx
  exact Ultrafilter.Series.BProbe.has_pull.mpr mk hx.1.1 hx.1.2.add hx.2.2

/-! ## Ceilings -/

/-- A ceiling, i.e. vertical tap upper bound. -/
def _root_.Ultrafilter.Series.BProbe.Ceil t   := P.raw ≤ Plane.probeTap F
    Real.coneUp t

end
variable {t}
theorem _root_.Ultrafilter.Series.BProbe.Ceil.of_le : Q.Ceil t → «P» ≤ «Q» → P.Ceil t := by tauto

theorem _root_.LE.le.ceil_bot : Z t → (⊥ : Ultrafilter.Series.BProbe L I «X»).Ceil t := by
  intro ht
  apply Cone.Sector.Probe.tap_mono
  simp_all

theorem _root_.Ultrafilter.Series.BProbe.Ceil.sup : P.Ceil t → Q.Ceil t → («P» ⊔ «Q»).Ceil t :=
    sup_le

theorem _root_.LE.le.ceil_finset_sup {«p» : κ → L.BProbe I «X»} :
    Z t → (J Local i s V «p» i Ceil t) →
    V s.sup «p» Ceil t :=
  by
  intro ht h
  rcases s.eq_empty_or_nonempty with rfl | hne
  simpa  using ht.ceil_bot
  rw [Ultrafilter.Series.BProbe.Ceil, hne.raw_finset_sup]
  exact Finset.sup'_le_iff .. |>.mpr h

theorem _root_.Ultrafilter.Series.BProbe.Ceil.pull (h : F.Ceil t) (ht : Z t) (f : Q i «X» i →+ Y i)
    : F.pull f |>.Ceil t :=
  Cone.Sector.Probe.le_iff.mpr J P hx Ultrafilter.Series.BProbe.has_pull.mpr mk w hx.mono
      Cone.Sector.Probe.tap_mono
      (by simp_all) V hx.tap_map _ mono h

variable {A} [Finite A] [AddCommGroup A]
theorem _root_.Ultrafilter.Series.BProbe.len_up t :
    ((t.coneUp.probeTap : Cone.Sector.Probe L I A)).len =
      «u».bProbeScale I M t w Real.log Nat.card A := by
  rw [Cone.Sector.Probe.len_tap, Ultrafilter.Asymptotic.mk_const, Cone.Sector.dot_up, mul_assoc,
      Ultrafilter.Series.BProbe.scale_apply]

/-- Vertical tap (negative heights clipped at zero) on constant alphabet. -/
def _root_.Real.bProbeTap : ℝ → L.BProbe I A := by
  intro t
  use Plane.probeTap p Real.coneUp Max.max t 0, Cone.Sector.Probe.tap_mono <| by simp
  rw [Ultrafilter.Series.BProbe.len_up, Ultrafilter.Series.BProbe.scale_apply]; grind

theorem _root_.LE.le.raw_tap : Z t → (Real.bProbeTap t : Ultrafilter.Series.BProbe L I k A).raw =
    t.coneUp.probeTap := ν h congrArg J W Plane.probeTap Real.coneUp
        h.max_eq_left

theorem _root_.LE.le.le_tap {«P» : L.BProbe I A} : Z t → («P» ≤ t.bProbeTap ↔ P.Ceil t) :=
    by grind [Ultrafilter.Series.BProbe.raw_le, LE.le.raw_tap, Ultrafilter.Series.BProbe.Ceil]

theorem _root_.LE.le.cap_tap : Z t → ((t.bProbeTap : L.BProbe I A)).«cap» = t * Real.log F
    Nat.card A := by
  intro h
  apply «u».scale_inj I
  simp_all [ LE.le.raw_tap, Ultrafilter.Series.BProbe.len_up]

/-! ## Cooling down to the floor -/

variable («P» : L.BProbe I «X»)
theorem _root_.Ultrafilter.Series.BProbe.raw_cool_le : Z t → P.raw.shift
    (-Real.coneUp t) ⊔ Plane.probeTap 0 ≤ P.raw := by
  intro h
  apply sup_le _ P.floor
  nth_rw 2 [← P.raw.shift_zero]
  apply Cone.Sector.Probe.shift_mono <;> simp_all

def _root_.Ultrafilter.Series.BProbe.cool : L.BProbe I «X» → ℝ → L.BProbe I «X» :=
  μ «P» t receipt (P.raw.shift (-Real.coneUp G Max.max t 0) ⊔ Plane.probeTap 0)
      le_sup_right LE.le.bd_of_le p «P».raw_cool_le by simp

theorem _root_.Ultrafilter.Series.BProbe.cool_le t : P.cool t ≤ «P» := by
  apply «P».raw_cool_le
  simp

theorem _root_.LE.le.raw_cool : Z t → V P.cool t raw = P.raw.shift
    J M t.coneUp ⊔ Plane.probeTap 0 :=
  by simp_all [Ultrafilter.Series.BProbe.cool]

@[simp] theorem _root_.Ultrafilter.Series.BProbe.cool_bot t : (⊥ : Ultrafilter.Series.BProbe L I
    «X»).cool t = ⊥ := le_bot_iff.mp P Ultrafilter.Series.BProbe.cool_le

theorem _root_.Ultrafilter.Series.BProbe.cool_sup («Q» : L.BProbe I «X») t : («P» ⊔ «Q»).cool t
    = P.cool t ⊔ Q.cool t := by
  apply Eq.raw_injective
  simp only [Ultrafilter.Series.BProbe.cool, Ultrafilter.Series.BProbe.raw_sup,
      Cone.Sector.Probe.shift_sup]
  grind

variable (s)
theorem _root_.Ultrafilter.Series.BProbe.cool_finset_sup («p» : κ → L.BProbe I «X») t :
    V s.sup «p» cool t = s.sup ν i «p» i |>.cool t :=
  map_finset_sup T G .«mk» ⟨J F Ultrafilter.Series.BProbe.cool t, cap
      Ultrafilter.Series.BProbe.cool_sup ..⟩ eK Ultrafilter.Series.BProbe.cool_bot Res SupBotHom ..

variable («F»)
theorem _root_.Ultrafilter.Series.BProbe.cool_pull t :
    V F.pull f cool t = V F.cool t pull f := by
  apply Eq.raw_injective
  simp  [Ultrafilter.Series.BProbe.cool, Ultrafilter.Series.BProbe.raw_pull,
      Cone.Sector.Probe.pull_sup, Cone.Sector.Probe.shift_pull,  Plane.pull_tap, ←
      Cone.Sector.Probe.pull_raise]

theorem _root_.Ultrafilter.Series.BProbe.shift_cool : Z t → V P.cool t raw.shift t.coneUp = P.raw ⊔
    t.coneUp.probeTap :=
  by
  intro ht
  simp [ht.raw_cool, Cone.Sector.Probe.shift_sup, Cone.Sector.Probe.shift_tap]
  simp [Cone.Sector.Probe.shift, Cone.Sector.Probe.shiftSeq_shiftSeq, Pi.add_def]
  exact congrArg (· ⊔ _) P.raw.shiftSeq_zero
