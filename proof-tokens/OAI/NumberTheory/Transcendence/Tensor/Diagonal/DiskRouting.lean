import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic
open Finset

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

We maximize the orbit of a dart under local switches. Connectivity forces
the resulting tour to visit every dart. Integrating along that tour gives
the routing and its area formula.
-/

variable {«V»} («G» : Map «V»)
structure _root_.Map.Routing (l : List _) where
  route : (Dart «V» → ℚ) →ₗ[ℚ] Dart «V» → ℚ
  agree x d : d ∈ l → route x d = x d

  flow x : V l.map x sum = 0 → G.Flow l F route x
  area_eq x y : V l.map x sum = 0 → V l.map y sum = 0 → Function.totalArea G Function.mapPair F
      route x F route y
      = List.mapArea w l.map x.mapPair y

variable {«G»}
set_option maxHeartbeats 400000 in
theorem _root_.Map.Preconn.exists_routing [Finite
    «V»] (conn : G.Preconn)
    («p» : Dart «V» → Prop) (fixed : J Q d «p» G.flip d = d) :
    E l l.Nodup ∧ (Q d d ∈ l ↔ «p» d) ∧ Nonempty F G.Routing l := by
  classical
  have sums {«M» : Type} [AddMonoid «M»] (l : List (Dart «V»)) (f : Dart «V» → «M») :
    (l.map ν a if «p» a then f a else 0).sum =
      (l.filter («p» ·)|>.map f).sum
  induction l
  rfl
  grind
  have auxLemma (l : List (Dart «V»)) f :
    List.mapArea (l.map ν a if «p» a then f a else 0) =
      List.mapArea F V l.filter («p» ·) map f
  induction l
  rfl
  rename_i a _ ih
  by_cases h : «p» a <;> simp [h,Map.area_cons,ih,sums]
  let := Fintype.ofFinite «V»
  rcases isEmpty_or_nonempty «V»
  exact ⟨[], by simp, isEmptyElim,
    0, by simp, cap mk isEmptyElim isEmptyElim,
      by simp [Map.totalArea_eq]⟩
  let a : Dart «V» := (Classical.arbitrary «V»,0)
  let legal (σ : Equiv.Perm _) := Q d σ d = Map.Euler.rot d ∨ σ d = Map.Euler.rot F G.flip d
  let orbit (σ : Equiv.Perm _) := Finset.univ.filter <| σ.SameCycle a
  let receipt σ hσ hmax := Finset.univ.filter legal |>.exists_max_image
    J V orbit card mk Map.Euler.rot (by simp [legal])
  replace hσ := Finset.mem_filter.mp hσ |>.2
  have choice d : σ d = Map.Euler.rot d ∧ σ F G.flip d = Map.Euler.rot F G.flip d ∨
      σ d = Map.Euler.rot F G.flip d ∧ σ F G.flip d = Map.Euler.rot d
  have := hσ <| G.flip d
  simp at this
  have := σ.injective
  grind
  have closed d (hd : σ.SameCycle a d) : σ.SameCycle a <| G.flip d
  by_contra he
  let τ := σ * Equiv.swap d F G.flip d
  have wide x (hx : σ.SameCycle a x) : τ.SameCycle F G.flip d x
  obtain ⟨n,rfl⟩ := hd.symm.apply_left.trans hx |>.exists_nat_pow_eq
  clear hx
  have  := by
    simpa [τ] using X Equiv.Perm.SameCycle.refl τ F G.flip d apply_right
  induction n
  simpa
  rename_i n ih
  rw [pow_succ', Equiv.Perm.mul_apply]
  by_cases h : J G σ n F σ d = d
  rwa [h]
  simpa [τ, Equiv.swap_apply_of_ne_of_ne h (ν e he <| e ▸ by simpa  :  _ ≠ G.flip d)] using
    ih.apply_right
  have inc x hx := wide a Res .refl |>.symm.trans G wide x hx
  apply (hmax τ F Finset.mem_filter.mpr mk eK Finset.mem_univ by
    intro x
    simp only [τ,Equiv.Perm.mul_apply,Equiv.swap_apply_def]
    have := choice x
    have := choice d
    have := G.flip_flip d
    grind only).not_gt
  apply Finset.card_lt_card
  simp only [Finset.ssubset_def, Finset.subset_iff,orbit,Finset.mem_filter,Finset.mem_univ,true_and]
  exact mk inc ν h he F h X wide a Res .refl symm
  have vertex d (hd : σ.SameCycle a d) r  := by
    simpa using Fin.cycle_induction («P» := fun i : Port => σ.SameCycle a (d.1,d.2+i))
      (by simpa ) (μ i hi by
        rw [← add_assoc]
        change σ.SameCycle a <| Map.Euler.rot (d.1,d.2+i)
        rcases choice _ with h|h
        exact h.1 ▸ hi.apply_right
        exact h.2 ▸ X closed _ hi apply_right) <| r - d.2
  have full d : σ.SameCycle a d :=
    conn .. |>.induct («P» := ν v Q r σ.SameCycle ..)
      (by tauto) (names «u» i hu vertex _ <| by tauto) d.2
  have : σ.IsCycleOn ↑ T Finset.univ w Finset Dart «V» :=
    ⟨σ.bijOn <| by simp, fun x _ y _ => full x |>.symm.trans <| full y⟩
  let f (i : Fin F Fintype.card F Dart «V») := J G σ i.val a
  let e := Equiv.ofBijective f <| Fintype.bijective_iff_surjective_and_card f |>.mpr
    ⟨by
    intro b
    let receipt m hm h := this.exists_pow_eq F Finset.mem_univ a <| Finset.mem_univ b
    exact .intro ⟨m,by simpa using hm⟩ h, by simp⟩
  have next_eq i : e u i = σ F e i
  change (σ ^ (u i).val) a = σ F J G σ i.val a
  rw [← Equiv.Perm.mul_apply, ← pow_succ', this.pow_apply_eq_pow_apply F Finset.mem_univ a]
  simp [Nat.ModEq,Fin.add_def,Fin.val_one']
  let l := List.ofFn e |>.filter («p» ·)
  have hl : l.Nodup := List.nodup_ofFn.mpr e.injective |>.filter _
  have mem d : d ∈ l ↔ «p» d
  simp only [l,List.mem_filter,decide_eq_true_eq,List.mem_ofFn, e.surjective d,true_and]
  let «Z» d : (Dart «V» → ℚ) →ₗ[ℚ] ℚ := if «p» d then LinearMap.proj d else 0
  have z d x : «Z» d x = if «p» d then x d else 0
  unfold «Z»; split <;> rfl
  have sumZ x (hx : V l.map x sum = 0) : S i «Z» F e i x = 0
  simpa only [z,List.map_ofFn,List.sum_ofFn,Function.comp_apply] using
    sums .. R hx
  let mk «C» hC := Map.Euler.linear_potential ν i «Z» <| e i
  let c d := «C» <| e.symm d
  have arc x (hx ) i : c F e u i x - c F e i x = «Z» F e i x
  simpa  [c] using (by tauto)
  have delta x (hx ) d : c F σ d x - c d x = «Z» d x
  simpa  [next_eq] using arc x hx <| e.symm d
  let  :=
    LinearMap.pi ν d if «p» d then LinearMap.proj d else c F Map.Euler.rot d - c d
  have agree x d (hd : «p» d) : this x d = x d
  simp [this,hd]
  have grad x (hx ) d : c F Map.Euler.rot d x - c d x = this x d
  by_cases hd : «p» d
  have hσ := by simpa [fixed d hd] using hσ d
  simpa [hσ, z, hd, agree ..] using delta x hx d
  simp [this,hd]
  have edge d (hd : d ∉ l) x (hx ) : c F σ d x = c d x ∧ c F σ F G.flip d x = c F G.flip d x
  have := delta x hx d
  have := delta x hx F G.flip d
  have := G.flip_flip d
  have := mem d
  grind only
  have flow x (hx ) : G.Flow l <| this x
  constructor
  intro v
  simp  [← grad x hx]
  exact sub_eq_zero.mpr <| Equiv.sum_comp _ ν «p» c _ x
  intro d hd
  have := edge d hd x hx
  have := choice d
  simp only [← grad x hx]
  grind only
  refine ⟨l,hl,mem,this, names x d hd agree x d G mem d hd,flow,J⟩
  intro x y hx hy
  let g d := (2*c d x + this x d)*this y d
  have neg d (hd ) : g F G.flip d = -g d
  have := edge d hd x hx
  have := edge d hd y hy
  have := choice d
  simp only [g,← grad x hx,← grad y hy]
  grind only
  rw [P Nat.eulerNet.totalFormula J F c x F funext G grad x hx <| flow y hy,
    Fintype.sum_prod_type]
  apply hl.sum_boundary_eq (μ d hd fixed d G mem d hd) neg |>.symm.trans
  rw [← sums, ← auxLemma, (by
    funext ; rw [z,z]; split <;> rfl : (if «p» · then Function.mapPair .. else 0) = ν d («Z» d x,
        «Z»
        d
      y)), List.map_ofFn, List.map_ofFn,
      List.sum_ofFn]
  apply Eq.trans _ (P Map.Euler.area_formula (ν i c _ x)
        G arc x hx <| sumZ y hy).symm
  congr with i
  by_cases h : «p» F e i <;> simp [g,z,h,agree x,agree y]

theorem _root_.HasOpenLift.assemblyStep : HasOpenLift where
  order «G» h «S» fixed := by
    let mk l receipt hl mem ⟨r⟩ := h.exists_routing «S» fixed
    use l.length, l.get, hl.injective_get
    simp [mem]
    intro «u» hu hb
    obtain ⟨f,rfl⟩ : E f l.map f = «u»
    use l.get.extend (u.get ∘ Fin.cast hu.symm) 0
    apply List.ext_get
    simp_all
    intro j h h'
    simp
    exact hl.injective_get.extend_apply ..
    have hx := congrArg Res AddMonoidHom.fst hb
    have := congrArg Res AddMonoidHom.snd hb
    simp [map_list_sum] at hx this
    exact ⟨_, r.flow _ hx K pair r.flow _ this,
      List.map_congr_left μ d hd Prod.ext W r.agree _ d hd <| r.agree _ d hd,
      P r.area_eq hx this⟩

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

variable {I : Type}
def _root_.Function.Skew (x : I → I → ℚ)  := Q i Q j x j i = -x i j

def _root_.Function.minorBalanced (l : I → List I) (x : I → I → ℚ)  := Q i V V l i map F x i sum = 0

def _root_.Function.LowRank [Fintype I] l «k»   :=
  ∃ r: (I → I → ℚ) →ₗ[ℚ] Fin «k» → ℚ, Q x Q y Function.Skew x → Function.Skew y →
      Function.minorBalanced l x → Function.minorBalanced l y → r x = 0 →
    S i List.mapArea (l i K map Function.mapPair F x i F y i) = 0

/-! ## Simple minor edge bound

Here we give a direct proof, bypassing Euler's formula.

Take independent uniform colors (red, green, blue) at vertices. In each red
vertex list, group the neighbors two at a time. A green-blue pair is a slot.
Given parameters, one scalar per slot, we send the first flow (x-coordinate)
along red-green edges corresponding to slots, and the second flow along
red-blue edges, using the slot parameter in both cases.

Crucially, total signed area is **positive definite** in the parameters:
at each red vertex each slot contributes a square and different slots don't
interact. At every other vertex one of the flows is absent, so area is zero.

Thus the linear constraints for balancing and testing the flows must be
injective: if they vanish we'd have total area zero. This bounds the number
of slots by 2·(number of relevant vertices) + k, controlling total list
length after averaging over colors.
-/

def _root_.Function.minorSlots (c : I → Fin 3) (i : I) : List I → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l =>
    Function.minorSlots c i l + if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0

structure _root_.Function.RowOk (c : I → Fin 3) (l : List I) {n }
    (r : (Fin n → ℚ) →ₗ[ℚ] I → Map.Plane)  where
  green t j : c j ≠ 1 → (r t j).1 = 0
  blue t j : c j ≠ 2 → (r t j).2 = 0
  outside t j : j ∉ l → r t j = 0
  diagonal t : (l.map <| r t).sum.1 = (l.map <| r t).sum.2
  area_sq t : List.mapArea w l.map r t = S «k» t «k» ^ 2

def _root_.Finset.checks (s : Finset I) (l : I → List I) : (I → I → ℚ) →ₗ[ℚ] ↥s → ℚ where
  toFun x i := V V l i map F x i sum
  map_add' _ _ := funext k List.sum_map_add
  map_smul' _ _ := funext k List.sum_map_mul_left ..

theorem _root_.SparseGenus.assemblyStep : SparseGenus where
  sparse := by
    intro «V» _ «G» «k» hg I _ «p» hp s
    classical
    let := Fintype.ofFinite I
    let mk l receipt nod mem low := (by
      let := Fintype.ofFinite «V»
      have flip := G.flip_flip
      obtain ⟨use,hu,hflip,he⟩ : ∃ use : Dart «V» → Prop,
        (J Q d use («p» d.1, «p» J mk G.flip d) ∈ G.arcs «p» s) ∧
        (J Q d use use F G.flip d) ∧
        Q i Q j fee i j ∈ G.arcs «p» s →
          ∃! d, use d ∧ «p» d.1 = i ∧ «p» J mk G.flip d = j
      -- Choose one dart in the increasing direction of each edge, then include its reverse.
      let := Fintype.equivFin I
      choose f src tgt using names i j h (Map.mem_arcs .. |>.mp h).2.2.2
      have rev i j (h : fee i j ∈ G.arcs «p» s) : fee j i ∈ G.arcs «p» s
      obtain ⟨hi,hj,ne,_⟩ := Res Map.mem_arcs h
      exact Map.mem_arcs .. |>.mpr ⟨hj,hi,ne.symm,_,P tgt h,by simp [src]⟩
      refine ⟨ν d ∃ i j h, this i < this j ∧ (d = f i j h ∨ d = G.flip W f i j h), J, J, J⟩
      grind
      grind
      intro i j hij
      rcases lt_or_gt_of_ne <| this.injective.ne (Map.mem_arcs .. |>.mp hij).2.2.1 with h|h
      refine .intro W f i j hij J J <;> grind
      refine .intro F G.flip W f j i F P rev hij J J <;> grind
      let «W» i := {v // «p» v = i}
      let H i  := G.induce («p» · = i)
      let emb i : Dart F «W» i → Dart «V» := Subtype.val.onDart
      let tgt i d := «p» (G.flip <| emb i d).1
      have src i d : «p» (emb i d).1 = i := d.1.property
      have arc i d (hd : use <| emb i d) : fee i G tgt i d ∈ G.arcs «p» s
      grind
      have fixed i d nd : V H i flip d = d :=
        P G.induce_flip_of_neg nd
      choose b nod mem routing using ν i Map.Preconn.exists_routing F hp i _ μ d hd fixed i d <|
          (Map.mem_arcs .. |>.mp <| P arc hd).2.2.1.symm
      let l i := b i |>.map <| tgt i
      use l
      refine receipt J J J
      intro i
      apply nod i |>.map_on
      intro d hd this he' eq
      have := Res mem hd
      have := V P he (by tauto) unique (by tauto) receipt F Res mem he' Res src eq.symm
      exact Prod.ext F Subtype.ext G congrArg Prod.fst this <| congrArg (·.2) this
      intro i j
      constructor
      grind
      intro h
      let receipt d ⟨hd, eq, eq'⟩ _ := he i j h
      exact List.mem_map.mpr receipt (mk d.1 eq, d.2) (mem .. |>.mpr hd) eq'
      let r i  := routing i |>.some
      let inpt i (x : I → I → ℚ) d := x i <| tgt i d
      let piece i  := r i |>.route.comp
        (⟨mk F inpt i cap rfl, cap rfl⟩ : _ →ₗ[ℚ] Dart _ → ℚ)
      let «mk» (d : Dart «V») : Dart w «W» «p» d.1 := fee G .«mk» _ rfl d.2
      let  := LinearMap.pi ν d V LinearMap.proj F «mk» d comp <| piece _
      have restrict x i d : this x G emb i d = piece i x d
      obtain ⟨⟨⟩,q⟩ := d
      subst i
      rfl
      have bal x (hx : l.minorBalanced x) i  := by
        simpa  [l] using hx i
      have flow x (sk : x.Skew) (hx : l.minorBalanced x) : G.Flow [] <| this x
      have localFlow i  := r i |>.flow _ <| bal _ hx _
      have value d hd : this x d = x _ F «p» J mk G.flip d :=
        P V r _ agree <| mem .. |>.mpr hd
      have zer d hd (cut : «p» J mk G.flip d ≠ «p» d.1) : this x d = 0 :=
        V localFlow _ zero _ G mt Res mem hd F P fixed cut
      constructor
      exact ν v localFlow _ |>.sum _
      intro d _
      by_cases hd : use d
      simpa  [value _ <| hflip d hd, value d hd] using sk ..
      by_cases cut : «p» J mk G.flip d ≠ «p» d.1
      grind
      rw [← (by
        rw [P G.induce_flip_of_pos <| Classical.not_not.mp cut] : emb _ w V H _ flip «mk» d =
            G.flip d),
          restrict]
      exact V localFlow _ neg _ F hd.mt Res mem
      let mk test htest := hg
      use test.comp this
      intro x y sx sy hx hy ker
      rw [← htest _ (flow x sx hx |>.pair <| flow y sy hy) ker, Map.totalArea_eq, ←
          Fintype.sum_fiberwise «p»]
      congr with i
      calc
        _ = Function.totalArea G Function.mapPair G piece i x G piece i y := List.map_map ▸ X P V r
            i
            area_eq (by tauto) (by tauto) symm
        _ = Function.totalArea (P Function.mapPair ∘ emb i) := by
          congr 1
          funext
          simp [restrict]
        _ = _ := Map.totalArea_eq _ :
    ∃ l : I → List I, (Q i l i |>.Nodup) ∧
      (Q i Q j j ∈ l i ↔ fee i j ∈ G.arcs «p» s) ∧ l.LowRank «k»)
    have off i (hi : i ∉ s) : l i = []
    simp [List.eq_nil_iff_forall_not_mem, mem, hi]
    refine le_trans J <| show S i V l i length ≤ 200*B s.card «k» from J
    apply le_of_eq
    calc
      _ = S x if x ∈ G.arcs «p» s then 1 else 0 := by rw [sum_ite_mem]; simp
      _ = S i V l i length := by
        rw [Fintype.sum_prod_type]
        congr with i
        rw [sum_boole, show univ.filter _ = V l i toFinset by
            ext j; simp_all,
          List.toFinset_card_of_nodup <| nod i, Nat.cast_id]
    rw [← s.subset_univ.sum_subset <| by simp_all]
    apply Nat.le_of_mul_le_mul_left _ <| Fintype.card_pos (α := I → Fin 3)
    have many i l : l.Nodup → i ∉ l →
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
      let f c : _ × Subtype success :=
        ((c i,c a,c b),mk _ (by grind : success F force c))
      simpa [Fintype.card_subtype,success] using Fintype.card_le_of_injective f <| by
        intro c d h
        simp [f] at h
        funext j
        have := h.2.congrFun j
        grind
    unfold success at this
    linarith
    have := sum_le_sum (s := s) Local i many i _ F nod i <| by simp_all
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm, sum_const] at this
    have := sum_le_sum (s := univ) Local c sum_le_sum_of_subset s.subset_univ R (by
        have auxLemma {x y } (l : List I) (h : x = 0 ∨ y = 0) :
          List.mapArea F l.map G Function.mapPair x y = 0
        induction l
        rfl
        rename_i a t ih
        rw [List.map_cons, Map.area_cons, ih]
        clear ih
        rcases h with rfl|rfl <;> simp [Map.Plane.wedge,Pi.zero_def] <;> induction t <;> simp_all
        let mk test htest := low
        have rows i (l : List I) (hn : l.Nodup) :
          ∃ r : (Fin G c.minorSlots i l → ℚ) →ₗ[ℚ] I → Map.Plane, c.RowOk l r := by
          induction l using List.twoStepInduction
          all_goals rw [Function.minorSlots]
          · use 0; constructor <;> simp
          · use 0; constructor <;> simp
          rename_i a b l ih _
          simp at hn
          let mk r h := ih hn.2.2
          by_cases success : c i = 0 ∧ c a = 1 ∧ c b = 2
          rw [ite_eq_left success]
          let «tail» : (Fin _ → ℚ) →ₗ[ℚ] Fin G c.minorSlots i l → ℚ :=
            mk ⟨μ t «k» t k.succ, cap rfl⟩ cap rfl
          let  := LinearMap.pi ν j if j = a then V LinearMap.proj 0 prod 0 else if j =
              b then (0 : _ →ₗ[ℚ] ℚ).prod (LinearMap.proj 0)
              else LinearMap.proj j |>.comp <| r.comp «tail»
          have at_j t j : this t j =
              if j = a then fee F t 0 0 else if j = b then fee 0 F t 0 else r F «tail» t j
          simp  [this]
          split_ifs <;> rfl
          have map_eq t : (a::b::l).map F this t = fee F t 0 0 :: fee 0 F t 0 :: l.map w r «tail» t
          simp [at_j, (by grind : b ≠ a)]
          grind
          use this
          constructor
          grind [h.green]
          grind [h.blue]
          grind [h.outside]
          simp [map_eq, h.diagonal]
          intro t
          rw [map_eq, Map.area_cons, Map.area_cons, h.area_sq, Fin.sum_univ_succ]
          have : Q j t _ = «tail» t j := k rfl
          simp [this, Map.Plane.wedge, h.diagonal]
          ring
          rw [success.ite_eq_right]
          use r
          refine ⟨h.green,h.blue, names t j hj h.outside t j <| by grind, J,
              J⟩ <;> intro t <;> simp [h.outside t a <| by grind, h.outside t b
                  hn.2.1,h.diagonal,h.area_sq]
        choose r hr using ν i rows i _ F nod i
        let «w» i j : ((i : I) → Fin G c.minorSlots i F l i → ℚ) →ₗ[ℚ] Map.Plane := V
            LinearMap.proj j
            comp w V r i comp LinearMap.proj i
        let «X»  :=
          LinearMap.pi ν i LinearMap.pi ν j LinearMap.fst .. |>.comp <| «w» i j - «w» j i
        let Y  :=
          LinearMap.pi ν i LinearMap.pi ν j LinearMap.snd .. |>.comp <| «w» i j - «w» j i
        suffices inj : Function.Injective w V V V s.checks l comp «X» prod F V s.checks l comp Y
            prod
            test.comp «X» by
          have := LinearMap.finrank_le_finrank_of_injective inj
          rw [Module.finrank_pi_fintype] at this
          simpa
        refine LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr μ t ht J
        have bal x (h : s.checks l x = 0) : l.minorBalanced x
        intro i
        by_cases hi : i ∈ s
        exact h.congrFun mk i hi
        rw [off i hi]; rfl
        simp at ht
        have := P htest
          μ i j by simp [«X»,«w»] μ i j by simp [Y,«w»]
          G bal _ ht.1.1 G bal _ ht.1.2 ht.2
        have ar i : List.mapArea F V l i map G Function.mapPair G «X» t i G Y t i = S j t i j ^ 2
        by_cases hi : c i = 0
        rw [(by
          funext j
          simp [Function.mapPair, «X»,Y,«w», P V hr j green (by omega : c i ≠ 1),
            P V hr j blue (by omega : c i ≠ 2)] : P Function.mapPair = r i F t i), hr i
                |>.area_sq]
        have : t i = 0 := funext ν j by
          have := j.isLt
          have : c.minorSlots i F l i = 0
          induction l i using List.twoStepInduction <;> simp_all [Function.minorSlots]
          omega
        rw [auxLemma]
        simp [this]
        by_cases g : c i = 1
        exact .inr F funext ν j by simp [Y,«w», this, P V hr j blue <| show c i ≠ 2 by omega]
        exact .inl F funext ν j by simp [«X»,«w», this, P V hr j green g]
        simp_rw [ar] at this
        funext i j
        simp [sum_eq_zero_iff_of_nonneg cap sum_nonneg cap sq_nonneg _,
            sum_eq_zero_iff_of_nonneg cap
            sq_nonneg _] at this
        tauto : S i Function.minorSlots c i F l i ≤ s.card + s.card + «k»)
    rw [sum_const, card_univ] at this
    grind
