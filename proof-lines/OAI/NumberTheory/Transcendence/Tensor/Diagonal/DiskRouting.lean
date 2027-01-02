-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic
open Finset
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {I : Type} (G : Map I)
structure _root_.Map.Routing (l : List _) where
  route : (Dart I → ℚ) →ₗ[ℚ] Dart I → ℚ
  agree x d : d ∈ l → route x d = x d
  flow x : (l.map x).sum = 0 → G.Flow l (route x)
  area_eq x y :
    (l.map x).sum = 0 →
      (l.map y).sum = 0 →
        Function.totalArea (Function.mapPair (route x) (route y)) =
          List.mapArea (l.map (x.mapPair y))
variable {G}
set_option maxHeartbeats 400000 in
theorem _root_.Map.Preconn.exists_routing [Finite I] (conn : G.Preconn) (p : _ → Prop)
    (fixed : ∀ d, p d → G.flip d = d) :
    ∃ l, l.Nodup ∧ (∀ d, d ∈ l ↔ p d) ∧ Nonempty (G.Routing l) := by
  classical
  have sums {M : Type} [AddMonoid M] (l : List (Dart I)) (f : Dart I → M) :
    (l.map fun a => if p a then f a else 0).sum = (l.filter (p ·) |>.map f).sum
  induction l
  rfl
  grind
  have auxLemma (l : List (Dart I)) f :
    List.mapArea (l.map fun a => if p a then f a else 0) =
      List.mapArea ((l.filter (p ·)).map f)
  induction l
  rfl
  rename_i a _ ih
  by_cases h : p a <;> simp [h, Map.area_cons, ih, sums]
  let := Fintype.ofFinite I
  rcases isEmpty_or_nonempty I
  exact
    ⟨[], List.nodup_nil, isEmptyElim, 0, by simp, fun _ _ => .mk isEmptyElim isEmptyElim, by
      simp [Map.totalArea_eq]⟩
  let a : Dart I := (Classical.arbitrary I, 0)
  let (σ : Equiv.Perm _) := ∀ d, σ d = Map.Euler.rot d ∨ σ d = Map.Euler.rot (G.flip d)
  let orbit (σ : Equiv.Perm _) := Finset.univ.filter <| σ.SameCycle a
  let ⟨σ, hσ, hmax⟩ :=
    Finset.univ.filter this |>.exists_max_image (orbit · |>.card) ⟨Map.Euler.rot, by grind⟩
  replace hσ := Finset.mem_filter.mp hσ |>.2
  have choice d :
    σ d = Map.Euler.rot d ∧ σ (G.flip d) = Map.Euler.rot (G.flip d) ∨
      σ d = Map.Euler.rot (G.flip d) ∧ σ (G.flip d) = Map.Euler.rot d
  have := hσ <| G.flip d
  simp at this
  have := σ.injective
  grind
  have closed d (hd : σ.SameCycle a d) : σ.SameCycle a <| G.flip d
  by_contra he
  let τ := σ * Equiv.swap d (G.flip d)
  have wide x (hx : σ.SameCycle a x) : τ.SameCycle (G.flip d) x
  obtain ⟨n, rfl⟩ := hd.symm.apply_left.trans hx |>.exists_nat_pow_eq
  clear hx
  have := by simpa [τ] using (Equiv.Perm.SameCycle.refl τ (G.flip d)).apply_right
  induction n
  simpa
  rename_i n ih
  simp [pow_succ']
  by_cases h : (σ ^ n) (σ d) = d
  grind
  simpa [τ, Equiv.swap_apply_of_ne_of_ne h (fun e => he <| e ▸ by simpa : _ ≠ G.flip d)] using
    ih.apply_right
  have inc x hx := wide a (.refl ..) |>.symm.trans (wide x hx)
  apply
    (hmax τ
        (Finset.mem_filter.mpr
          <| .intro Finset.mem_univ.infer1 fun x => by
            simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
            grind [G.flip_flip d])).not_gt
  apply Finset.card_lt_card
  simp only [Finset.ssubset_def, Finset.subset_iff, orbit, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact .intro inc fun h => he (h (wide a (by solve_by_elim)).symm)
  have vertex d (hd : σ.SameCycle a d) r := by
    simpa using
      Fin.cycle_induction (P := fun i : Port => σ.SameCycle a (d.1, d.2 + i)) (by simpa)
          (fun i hi => by
            rw [add_assoc.infer3.symm]
            change σ.SameCycle a <| Map.Euler.rot (d.1, d.2 + i)
            rcases choice _ with h | h
            exact h.1 ▸ hi.apply_right
            exact h.2 ▸ (closed _ hi).apply_right) <|
        r - d.2
  have full d : σ.SameCycle a d :=
    conn.infer2 |>.induct (P := fun v => ∀ r, σ.SameCycle.infer2) (by solve_by_elim)
      (fun u i hu => vertex.infer1 <| by solve_by_elim) d.2
  have : σ.IsCycleOn ↑(Finset.univ : Finset (Dart I)) :=
    ⟨by simp, fun x _ y _ => (full x).symm.trans (full y)⟩
  let f (i : Fin (Fintype.card (Dart I))) := (σ ^ i.val) a
  let e :=
    Equiv.ofBijective f <|
      Fintype.bijective_iff_surjective_and_card f |>.mpr
        ⟨fun b => by
          let _ := this.exists_pow_eq (Finset.mem_univ a) <| Finset.mem_univ b
          tauto, by simp⟩
  have next_eq i : e (i + 1) = σ (e i)
  change (σ ^ (i + 1).val) a = σ ((σ ^ i.val) a)
  simp [← Equiv.Perm.mul_apply, ← pow_succ', this.pow_apply_eq_pow_apply (by simp), Nat.ModEq,
    Fin.add_def]
  let l := List.ofFn e |>.filter (p ·)
  have hl : l.Nodup := List.nodup_ofFn.mpr e.injective |>.filter _
  have mem d : d ∈ l ↔ p d := by simp only
      [l, List.mem_filter, decide_eq_true_eq, List.mem_ofFn, e.surjective d, true_and]
  let Z d : (Dart I → ℚ) →ₗ[ℚ] ℚ := if p d then LinearMap.proj d else 0
  have z d x : Z d x = if p d then x d else 0
  unfold Z; split <;> rfl
  have sumZ x (hx : (l.map x).sum = 0) : ∑ i, Z (e i) x = 0
  grind [List.sum_ofFn]
  let ⟨C, hC⟩ := Map.Euler.linear_potential fun i => Z <| e i
  let c d := C <| e.symm d
  have arc x hx i : c (e (i + 1)) x - c (e i) x = Z (e i) x
  simpa [c] using (by solve_by_elim)
  have delta x hx d : c (σ d) x - c d x = Z d x
  simpa [next_eq] using arc x hx <| e.symm d
  let := LinearMap.pi fun d => if p d then LinearMap.proj d else c (Map.Euler.rot d) - c d
  have agree x d (hd : p d) : this x d = x d := by simp [this, hd]
  have grad x hx d : c (Map.Euler.rot d) x - c d x = this x d
  by_cases hd : p d
  have := by simpa [fixed d hd] using hσ d
  simpa [this, z, hd, agree] using delta x hx d
  simp [this, hd]
  have edge d (hd : d ∉ l) x hx : c (σ d) x = c d x ∧ c (σ (G.flip d)) x = c (G.flip d) x
  have := delta x hx d
  have := delta x hx (G.flip d)
  have := G.flip_flip d
  have := mem d
  grind only
  have flow x (hx) : G.Flow l <| this x
  constructor
  intro v
  simp [← grad x hx]
  exact sub_eq_zero.mpr <| Equiv.sum_comp.infer1 fun p => c _ x
  intro d hd
  have := edge d hd x hx
  have := choice d
  simp only [← grad x hx]
  grind only
  refine ⟨l, hl, mem, this, by grind, flow, ?_⟩
  intro x y hx hy
  let g d := (2 * c d x + this x d) * this y d
  have neg d (hd) : g (G.flip d) = -g d
  have := edge d hd x hx
  have := edge d hd y hy
  have := choice d
  simp only [g, ← grad x hx, ← grad y hy]
  grind only
  rw [Nat.eulerNet.totalFormula _ _ (fun d => c d x) (funext (grad x hx)) (flow y hy),
    Fintype.sum_prod_type]
  apply hl.sum_boundary_eq (by grind) neg |>.symm.trans
  rw [sums.infer2.symm, auxLemma.infer2.symm,
    (funext fun d => by
      rw [z, z]; split <;> rfl :
      (fun d => if p d then Function.mapPair x y d else 0) = fun d => (Z d x, Z d y)),
    List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  apply Eq.trans _ (Map.Euler.area_formula (fun i => Z (e i) x) _ (fun i => c (e i) x)
    (arc x hx) (sumZ y hy)).symm
  congr with i
  by_cases h : p (e i) <;> simp [g, z, h, agree]
theorem _root_.HasOpenLift.assemblyStep : HasOpenLift where
  order G h S
    fixed := by
    let ⟨l, ⟨hl, mem, ⟨r⟩⟩⟩ := h.exists_routing S fixed
    use l.length, l.get, hl.injective_get
    simp_all
    intro u hu hb
    obtain ⟨f, rfl⟩ : ∃ f, l.map f = u
    refine ⟨l.get.extend (u.get ∘ Fin.cast hu.symm) 0, List.ext_get (by simp_all) ?_⟩
    intros
    simp
    exact hl.injective_get.extend_apply.infer3
    have hx := congrArg (AddMonoidHom.fst ..) hb
    have := congrArg (AddMonoidHom.snd ..) hb
    simp [map_list_sum] at hx this
    exact
      ⟨_, (r.flow.infer1 hx).pair (r.flow _ this),
        List.map_congr_left fun d hd => Prod.ext (r.agree _ d hd) (r.agree _ d hd),
        r.area_eq _ _ hx this⟩
def _root_.Function.Skew (x : I → I → ℚ) :=
  ∀ i j, x j i = -x i j
def _root_.Function.minorBalanced (l : I → List I) (x : I → I → ℚ) :=
  ∀ i, ((l i).map (x i) |>.sum) = 0
def _root_.Function.LowRank [Fintype I] l k :=
  ∃ r : (I → _) →ₗ[ℚ] Fin k → ℚ,
    ∀ x y,
        Function.Skew x →
          Function.Skew y →
            Function.minorBalanced l x →
              Function.minorBalanced l y →
                r x = 0 → ∑ i, List.mapArea ((l i).map (Function.mapPair (x i) (y i))) = 0
def _root_.Function.minorSlots (c : I → Fin 3) (i : I) : List I → ℕ
  | [] | [_] => 0
  | a :: b :: l => Function.minorSlots c i l + if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0
structure _root_.Function.RowOk (c : I → Fin 3) (l : List I) {n}
    (r : (Fin n → ℚ) →ₗ[ℚ] I → Map.Plane) where
  green t j : c j ≠ 1 → (r t j).1 = 0
  blue t j : c j ≠ 2 → (r t j).2 = 0
  outside t j : j ∉ l → r t j = 0
  diagonal t : (l.map <| r t).sum.1 = (l.map <| r t).sum.2
  area_sq t : List.mapArea (l.map (r t)) = ∑ k, t k ^ 2
def _root_.Finset.checks (s : Finset I) (l : I → List I) : (I → I → ℚ) →ₗ[ℚ] s → ℚ
    where
  toFun x i := ((l i).map (x i)).sum
  map_add' _ _ := funext fun _ => List.sum_map_add
  map_smul' _ _ := funext fun _ => List.sum_map_mul_left ..
theorem _root_.SparseGenus.assemblyStep : SparseGenus where
  sparse := by
    intro V _ G k hg I _ p hp s
    classical
    let := Fintype.ofFinite I
    let ⟨l, nod, mem, low⟩ :=
      (by
        let := Fintype.ofFinite V
        have flip := G.flip_flip
        obtain ⟨use, hu, hflip, he⟩ :
          ∃ use : Dart V → Prop,
            (∀ d, use d → (p d.1, p (G.flip d |>.1)) ∈ G.arcs p s) ∧
              (∀ d, use d → use (G.flip d)) ∧
                ∀ i j,
                    (i, j) ∈ G.arcs p s →
                      ∃! d, use d ∧ p d.1 = i ∧ p (G.flip d |>.1) = j
        let := Fintype.equivFin I
        choose f src tgt using fun i j h => Map.mem_arcs .. |>.mp h |>.2.2.2
        have rev i j (h : (i, j) ∈ G.arcs p s) : (j, i) ∈ G.arcs p s
        obtain ⟨hi, hj, ne, _⟩ := (Map.mem_arcs ..) h
        exact Map.mem_arcs .. |>.mpr ⟨hj, hi, ⟨ne.symm, _, ⟨((tgt _ _) h), by simp [src]⟩⟩⟩
        refine
          ⟨fun d => ∃ i j h, this i < this j ∧ (d = f i j h ∨ d = G.flip (f i j h)), ?_, ?_, ?_⟩
        grind
        grind
        intro i j hij
        rcases lt_or_gt_of_ne <| this.injective.ne (Map.mem_arcs .. |>.mp hij).2.2.1 with h | h
        refine .intro (f i j hij) ?_ ?_ <;> grind
        refine .intro (G.flip (f j i ((rev _ _) hij))) ?_ ?_ <;> grind
        let W i := { v // p v = i }
        let H i := G.induce (p · = i)
        let emb i : Dart (W i) → Dart V := Subtype.val.onDart
        let tgt i d := p (G.flip (emb i d) |>.1)
        have src i d : p (emb i d).1 = i := d.1.property
        have arc i d (hd : use <| emb i d) : (i, tgt i d) ∈ G.arcs p s := by grind
        have fixed i d nd : (H i).flip d = d := (G.induce_flip_of_neg _ _) nd
        choose b nod mem routing using fun i =>
          Map.Preconn.exists_routing (hp i) _ fun d hd =>
            fixed i d <| (Map.mem_arcs .. |>.mp <| (arc _ _) hd).2.2.1.symm
        let l i := b i |>.map <| tgt i
        refine .intro l ⟨?_, ?_, ?_⟩
        refine fun i => (nod i |>.map_on) fun d hd this he' eq => ?_
        have := (mem ..) hd
        have := ((he _ _) (by solve_by_elim)).unique (by solve_by_elim)
          ⟨(mem ..) he', src .., eq.symm⟩
        exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) <| congrArg (·.2) this
        refine fun i j => ⟨by grind, fun h => ?_⟩
        let ⟨d, ⟨hd, eq, eq'⟩, _⟩ := he i j h
        exact List.mem_map.mpr ⟨(⟨d.1, eq⟩, d.2), (mem .. |>.mpr hd), eq'⟩
        let r i := routing i |>.some
        let inpt i (x : I → I → ℚ) d := x i <| tgt i d
        let piece i :=
          r i |>.route.comp (⟨⟨inpt i, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : _ →ₗ[ℚ] Dart _ → ℚ)
        let «mk» (d : Dart V) : Dart (W (p d.1)) := (.mk _ rfl, d.2)
        let := LinearMap.pi fun d => (LinearMap.proj («mk» d)).comp <| piece _
        have restrict x i d : this x (emb i d) = piece i x d
        obtain ⟨⟨⟩, q⟩ := d
        subst i
        rfl
        have bal x (hx : l.minorBalanced x) i := by simpa [l] using hx i
        have flow x (sk : x.Skew) (hx : l.minorBalanced x) : G.Flow [] <| this x
        have localFlow i := r i |>.flow _ <| bal _ hx _
        have value d hd : this x d = x _ (p (G.flip d |>.1)) :=
          (r _).agree _ _ <| mem .. |>.mpr hd
        have zer d hd (cut : p (G.flip d).1 ≠ p d.1) : this x d = 0 :=
          (localFlow _).zero _ (mt (mem ..) hd) ((fixed _ _) cut)
        refine ⟨fun v => localFlow _ |>.sum _, fun d _ => ?_⟩
        by_cases hd : use d
        simpa [value _ <| hflip d hd, value d hd] using sk ..
        by_cases cut : p (G.flip d).1 ≠ p d.1
        grind
        rw [←
          (by rw [G.induce_flip_of_pos _ _ <| Classical.not_not.mp cut] :
            emb _ ((H _).flip («mk» d)) = G.flip d),
          restrict]
        exact (localFlow _).neg _ (hd.mt (mem ..))
        let ⟨test, htest⟩ := hg
        use test.comp this
        intro x y sx sy hx hy ker
        rw [← htest _ (flow x sx hx |>.pair <| flow y sy hy) ker, Map.totalArea_eq, ←
          Fintype.sum_fiberwise p]
        congr with i
        calc
          _ = Function.totalArea (Function.mapPair (piece i x) (piece i y)) :=
            List.map_map ▸ (((r i).area_eq _ _) (by solve_by_elim) (by solve_by_elim)).symm
          _ = Function.totalArea (Function.mapPair _ _ ∘ emb i) := by
            congr 1
            exact funext fun _ => by simp [restrict]
          _ = _ := Map.totalArea_eq.infer1 :
        ∃ l : I → List I,
          (∀ i, l i |>.Nodup) ∧ (∀ i j, j ∈ l i ↔ (i, j) ∈ G.arcs p s) ∧ l.LowRank k)
    have off i (hi : i ∉ s) : l i = [] := by simp [List.eq_nil_iff_forall_not_mem, mem, hi]
    refine le_trans ?_ <| show ∑ i, (l i).length ≤ 200 * (s.card + k) from ?_
    apply le_of_eq
    calc
      _ = ∑ x, if x ∈ G.arcs p s then 1 else 0 := by rw [sum_ite_mem]; simp
      _ = ∑ i, (l i).length := by
        rw [Fintype.sum_prod_type]
        congr with i
        rw [sum_boole,
          show univ.filter _ = (l i).toFinset by
            ext j
            simp_all,
          List.toFinset_card_of_nodup <| nod i, Nat.cast_id]
    rw [← s.subset_univ.sum_subset (by simp_all)]
    apply Nat.le_of_mul_le_mul_left _ <| Fintype.card_pos (α := I → Fin 3)
    have many i l :
      l.Nodup →
        i ∉ l →
          Fintype.card (I → Fin 3) * l.length ≤
            54 * ∑ c : I → Fin 3, c.minorSlots i l + Fintype.card (I → Fin 3)
    induction l using List.twoStepInduction
    simp
    simp
    rename_i a b l ih _
    intro nod hi
    simp at nod hi
    have := ih nod.2.2 hi.2.2
    simp only [List.length_cons, Function.minorSlots, sum_add_distrib]
    let success (c : I → Fin 3) := c i = 0 ∧ c a = 1 ∧ c b = 2
    have : Fintype.card (I → Fin 3) ≤ 27 * ∑ c, if success c then 1 else 0 := by
      let force (c : I → Fin 3) j :=
        if j = i then 0 else if j = a then 1 else if j = b then 2 else c j
      let f c : _ × Subtype success := ((c i, c a, c b), ⟨_, ((by grind) : success (force c))⟩)
      simpa [Fintype.card_subtype, success] using
        Fintype.card_le_of_injective f <| fun c d h => by
          simp [f] at h
          funext j
          grind [h.2.congrFun j]
    unfold success at this
    linarith
    have := sum_le_sum (s := s) fun i _ => many i _ (nod i) <| (by simp_all)
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm, sum_const] at this
    have :=
      sum_le_sum (s := univ) fun c _ =>
        Trans.trans (sum_le_sum_of_subset s.subset_univ)
          (by
            have auxLemma {x y} (l : List I) (h : x = 0 ∨ y = 0) :
              List.mapArea (l.map (Function.mapPair x y)) = 0
            induction l
            rfl
            rename_i a t ih
            rw [List.map_cons, Map.area_cons, ih]
            clear ih
            rcases h with rfl | rfl <;> simp [Map.Plane.wedge, Pi.zero_def] <;> induction t <;>
              simp_all
            let ⟨test, htest⟩ := low
            have rows i (l : List I) (hn : l.Nodup) :
              ∃ r : (Fin (c.minorSlots i l) → ℚ) →ₗ[ℚ] I → Map.Plane, c.RowOk l r := by
              induction l using List.twoStepInduction
              all_goals rw [Function.minorSlots]
              · exact ⟨0, by constructor <;> simp⟩
              · exact ⟨0, by constructor <;> simp⟩
              rename_i a b l ih _
              simp at hn
              let ⟨r, h⟩ := ih hn.2.2
              by_cases success : c i = 0 ∧ c a = 1 ∧ c b = 2
              rw [ite_eq_left success]
              let «tail» : (Fin _ → ℚ) →ₗ[ℚ] Fin (c.minorSlots i l) → ℚ :=
                .mk ⟨fun t k => t k.succ, fun _ _ => rfl⟩ fun _ _ => rfl
              let :=
                LinearMap.pi fun j =>
                  if j = a then (LinearMap.proj 0).prod 0
                  else
                    if j = b then (0 : _ →ₗ[ℚ] ℚ).prod (LinearMap.proj 0)
                    else (LinearMap.proj j).comp (r.comp «tail»)
              have at_j t j :
                this t j = if j = a then (t 0, 0) else if j = b then (0, t 0) else r («tail» t) j
              simp [this]
              split_ifs <;> rfl
              have map_eq t :
                (a :: b :: l).map (this t) = (t 0, 0) :: (0, t 0) :: l.map (r («tail» t))
              simp [at_j, ((by grind) : b ≠ a)]
              grind
              use this
              constructor
              grind [h.green]
              grind [h.blue]
              grind [h.outside]
              simp [map_eq, h.diagonal]
              intro t
              rw [map_eq, Map.area_cons, Map.area_cons, h.area_sq, Fin.sum_univ_succ]
              have : ∀ j, t _ = «tail» t j := fun _ => rfl
              simp [this, Map.Plane.wedge, h.diagonal]
              ring
              refine success.ite_eq_right ▸ ⟨r, ?_⟩
              refine (.mk h.green h.blue (fun t j hj => h.outside t j <| (by grind)) ?_ ?_) <;>
                  intro t <;>
                simp [h.outside t a (by grind), h.outside t b hn.2.1, h.diagonal, h.area_sq]
            choose r hr using fun i => rows i _ (nod i)
            let w i j : ((i : I) → Fin (c.minorSlots i (l i)) → ℚ) →ₗ[ℚ] Map.Plane :=
              (LinearMap.proj j).comp ((r i).comp (LinearMap.proj i))
            let X :=
              LinearMap.pi fun i =>
                LinearMap.pi fun j => LinearMap.fst .. |>.comp <| w i j - w j i
            let Y :=
              LinearMap.pi fun i =>
                LinearMap.pi fun j => LinearMap.snd .. |>.comp <| w i j - w j i
            suffices inj :
              Function.Injective
                ((((s.checks l).comp X).prod ((s.checks l).comp Y)).prod (test.comp X))
              by
              have := LinearMap.finrank_le_finrank_of_injective inj
              rw [Module.finrank_pi_fintype] at this
              simpa
            refine LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr fun t ht => ?_
            have bal x (h : s.checks l x = 0) : l.minorBalanced x := fun i => by
              by_cases hi : i ∈ s
              exact h.congrFun <| .mk i hi
              exact off i hi ▸ rfl
            simp at ht
            have :=
              (htest _ _) (fun i j => by simp [X, w]) (fun i j => by simp [Y, w])
                (bal _ ht.1.1) (bal _ ht.1.2) ht.2
            have ar i :
              List.mapArea ((l i).map (Function.mapPair (X t i) (Y t i))) = ∑ j, t i j ^ 2
            by_cases hi : c i = 0
            rw [(funext fun j => by
              simp [Function.mapPair, X, Y, w, ((hr j).green _ _) (by omega : c i ≠ 1),
              ((hr j).blue _ _) (by omega : c i ≠ 2)] :
                Function.mapPair _ _ = r i (t i)),
              hr i |>.area_sq]
            have : t i = 0 :=
              funext fun j => by
                have := j.isLt
                have : c.minorSlots i (l i) = 0
                induction l i using List.twoStepInduction <;> simp_all [Function.minorSlots]
                omega
            rw [auxLemma]
            simp [this]
            by_cases g : c i = 1
            exact
              .inr
                (funext fun j => by simp [Y, w, this, (hr j).blue _ _ <| show c i ≠ 2 by omega])
            exact .inl (funext fun j => by simp [X, w, this, ((hr j).green _ _) g])
            simp_rw [ar] at this
            funext i j
            simp [sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg.infer1,
              sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg.infer1] at this
            tauto : ∑ i, Function.minorSlots c i (l i) ≤ s.card + s.card + k)
    rw [sum_const, card_univ] at this
    grind
