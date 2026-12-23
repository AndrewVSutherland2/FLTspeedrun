import OAI.M271
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Initial polygon

A patch gives a polygon, with strands imposing edge matches and
leg signals. Vertex sites may overlap terminal sites; this only helps
locality. We use s ≤ 4K and a polygon of 4K sites.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch
section
variable {N «w» «X»}
def hit (i p : ℕ)  := if i = p then 1 else 0
theorem Web.link («W» : Web N «X») {i j } (hi : i < N) (hj : j < N)
    {a b : X.el → Msg «w»} : «Local» i a → «Local» j b → ∃ «V» : Web N «X»,
      (Q z V.Ok z ↔ W.Ok z ∧ send F a z = send F b z) ∧
      Q p V.cost F inc p = W.cost F inc p + B «w» «w» * (hit p i + hit p j) := by
  intro ha hb
  simp only [send_inj.eq_iff]
  wlog h : i ≤ j generalizing i j a b
  obtain ⟨«V»,ok,cost⟩ := this hj hi hb ha <| by omega
  use «V»
  constructor
  intro z
  rw [eq_comm]; simpa  using ok z
  intro p
  rw [add_comm <| hit ..]; exact cost p
  obtain ⟨«V»,ok,cost⟩ := W.add (e := .«mk» i j h hj) ⟨_,_,_,ha.post <| pack ..,hb.post <| pack ..⟩
  use «V»
  constructor
  simpa [Strand.Ok] using ok
  exact k cost _

variable {I : Type}

theorem Web.links («W» : Web N «X») (s : Finset I)
    (f g : I → Dart ℕ) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfN : Q i (f i).1 < N) (hgN : Q i (g i).1 < N)
    {a b : I → X.el → Msg «w»} (ha : Q i «Local» (f i).1 <| a i) (hb : Q i «Local» (g i).1 <| b i) :
    ∃ «V» : Web N «X»,
      (Q z V.Ok z ↔ W.Ok z ∧ Local i s send G a i z = send G b i z) ∧
      Q p V.cost F inc p ≤ W.cost F inc p + 16*«w» := by
  have auxLemma {f : I → Dart ℕ} (hf : Function.Injective f) s p :
    fee i  s hit p (f i).1 ≤ 4
  unfold hit
  simpa  using Fintype.card_le_of_injective _ (names i j e Subtype.ext <| hf <| Prod.ext
      F (Finset.mem_filter.mp i.property).2.symm.trans (Finset.mem_filter.mp j.property).2 e :
        Function.Injective fun i : s.filter _ => f i |>.2)
  classical
  let localVal := «w»+«w»
  suffices ∃ «V» : Web ..,
      (Q z V.Ok z ↔ W.Ok z ∧ Local i s send _ = send _) ∧
      Q p V.cost _ =
        W.cost _ + localVal * fee i  s B Res hit Res hit by
    obtain ⟨«V»,ok,cost⟩ := this
    use «V», ok
    intro p
    rw [cost,Finset.sum_add_distrib, show 16*«w» = localVal*B 4 4 by omega]
    exact add_le_add le_rfl <| Nat.mul_le_mul_left _ <| add_le_add W auxLemma hf s p
        <| auxLemma hg s p
  induction s using Finset.induction_on with
  | empty => use «W»
             constructor
             simp
             simp
  | insert i s hi ih =>
    obtain ⟨«V»,ok,cost⟩ := ih
    obtain ⟨V',ok',cost'⟩ := V.link F hfN i F hgN i F ha i <| hb i
    refine ⟨V',ν z J,ν p J⟩
    grind
    grind

variable {«V»} [Finite «V»] {s K}
theorem leg_bound (hK : Nat.card «V» ≤ K)
    {leg : Fin s → Dart «V»} : Function.Injective leg → s ≤ 4*K := by
  intro hinj
  have := Nat.card_le_card_of_injective _ hinj
  grind [Nat.card_prod, Nat.card_fin]

end

/-!
## From bounded integer tests to an exact patch

Average products of Fejér kernels over a complete period to find
simultaneous modular approximations. Round the coefficients only once,
after all crossings have been resolved. Both the error and the modular
carry have bounded height and can be decoded at the two edges.
-/
open Finset
  ComplexConjugate Real Classical
variable {«X» I «G» : Type} [Fintype «X»] [Fintype I] [Fintype «G»]
def phase (t : ℝ) := Complex.exp <| t * (2 * ↑π * Complex.I)
lemma pha_add x y : phase B x y = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

lemma pha_nat x (n : ℕ) : phase M n x = phase x ^ n := by
  simp [phase,mul_assoc,Complex.exp_nat_mul]

lemma pha_near (x : ℝ) : |x - round x| ≤ ‖phase x - 1‖ := by
  have h := Real.le_sin_mul (by positivity : Z 2 * |x - round x|) <| by linarith [abs_sub_round x]
  rw [(by
    let localVal := 2 * ↑π * Complex.I
    rw [show Complex.I * (2 * π * C x F round x : ) =
        x * localVal - round x * localVal by push_cast; ring,
      Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]
    rfl : phase x = Complex.exp M Complex.I _),
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    Real.abs_sin_eq_sin_abs_of_abs_le_pi, show |2 * π * C x F round x / 2| = π/2 * (2 * |x - round
      x|) by
    rw [abs_div, abs_mul, abs_of_pos <| by positivity]
    ring]
  linarith [abs_nonneg <| x - round x]
  rw [abs_div, abs_mul, abs_of_pos <| by positivity]
  nlinarith [abs_sub_round x, Real.pi_pos]

/-- Unnormalized Fejér kernel for a phase measured in turns. -/
def ker «T» t   := ‖∑ i ∈ range «T», phase t ^ i‖^2

/-- Nonnegative correlations on a finite frequency box force simultaneous
approximation to the origin. Each extra Fejér factor increases the total
mass by at least T. A bad coordinate costs at most 4 Q² times the mass
with that factor omitted, so even the union of all bad sets misses a point. -/
lemma simultaneous [Nonempty «G»] (L: «G»→«X»→ℝ)
    {«T» «Q»: ℕ}: OVal «Q»→4*Fintype.card «X»*T «Q» ℝ ^2
    < «T» → (∀ f : «X» → ℤ, (Q x |f x| ≤ «T») →
      Z S c (phase <| S x f x * L c x).re) → E c Q x ‖phase G L c x - 1‖ ≤ («Q»:ℝ)⁻¹ := by
  have auxLemma' «T» t : ker «T» t * ‖phase t - 1‖ ^ 2 ≤ 4
  have auxLemma x : ‖phase x‖ = 1
  simp [phase, Complex.norm_exp]
  rw [ker, ← mul_pow, ← norm_mul, geom_sum_mul]
  have h := norm_sub_le (phase t ^ «T») 1
  rw [norm_pow, auxLemma,one_pow,norm_one] at h
  nlinarith [norm_nonneg <| phase t ^ «T» - 1]
  have auxLemma «T» t «u» :
    ker «T» t * V phase «u» re =
    ∑ i ∈ range «T», ∑ j ∈ range «T», V phase B «u» M C i j t re
  have auxLemma x : phase (-x) = conj F phase x
  simp [phase, ← Complex.exp_conj,map_ofNat]
  rw [ker, Complex.sq_norm]
  simp  [← Complex.re_sum, sub_mul]
  simp only [sub_eq_add_neg, pha_add, auxLemma, pha_nat, ← Finset.mul_sum, ← Finset.sum_mul, ←
    map_sum, Complex.mul_conj]
  simp [ mul_comm]
  intro hq ht corr
  let p s c := ∏ x ∈ s, ker «T» G L c x
  let m s (f : «X» → ℤ) := S c p s c * (phase <| S x f x * L c x).re
  let ok s := Q f (Q x |f x| ≤ T «T» ℤ) → (Local x s f x = 0) → Z m s f
  have step s (hs : ok s) x (hx )
      f (hf : Q x |f x| ≤ T «T» ℤ) (hz : Local y G insert x s f y = 0) :
      «T» * m s f ≤ m G insert x s f
  let g i j y := f y + if y=x then i-j else 0
  rw [(by
    conv_rhs =>
      enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm ]
    apply sum_congr rfl
    intro c _
    unfold p
    rw [prod_insert hx, mul_comm Res ker _, mul_assoc,auxLemma]
    simp  [
      mul_sum, g, Int.cast_add, Int.cast_ite, Int.cast_sub, Int.cast_natCast,
      Int.cast_zero, add_mul, sum_add_distrib, ite_mul,zero_mul,sum_ite_eq',mem_univ, ite_true] : m
        Res insert f = ∑ i ∈ range «T»,∑ j ∈ range «T»,m s G g i j),← nsmul_eq_mul,← card_range «T»,
          ← sum_const, card_range]
  apply sum_le_sum
  intro i hi
  exact le_trans (by simp [show g i i = f by simp [g]])
    <| single_le_sum (by
    refine μ j hj hs _ (ν y J) μ y hy J
    grind
    simp [g, hz y <| mem_insert_of_mem hy, show y ≠ x from (hx <| · ▸ hy)]) hi
  have good s : ok s
  induction s using Finset.induction_on with
  | empty => intro f hf _; simpa [m,p] using corr f hf
  | insert x s hx ih =>
    intro f hf hz
    exact le_trans (mul_nonneg F Nat.cast_nonneg _ <| ih f hf μ y hy hz _
        <| mem_insert_of_mem hy) <| step s ih x hx f hf hz
  have growth s x (hx )  := by
    simpa [m,phase] using step s F good s x hx 0  <| by simp
  have tp  := lt_of_le_of_lt (by positivity) ht
  have pos s : OVal S c p s c
  induction s using Finset.induction_on with
  | empty => simp [p, Fintype.card_pos]
  | insert x s hx ih => exact mul_pos tp ih |>.trans_le <| growth s x hx
  by_contra! bad
  have h c : p univ c ≤ 4 * «Q»^2 * S x p F univ.erase x c
  obtain ⟨x,hx⟩ := bad c
  have pw x : Z p F univ.erase x c := prod_nonneg μ _ _ sq_nonneg _
  apply le_trans _ <| mul_le_mul_of_nonneg_left
    G single_le_sum (μ y _ pw y) F mem_univ x <| by positivity
  exact (mul_prod_erase _ _ <| mem_univ _).symm.trans_le <| mul_le_mul_of_nonneg_right (by
    have z := (mul_le_mul_of_nonneg_left W pow_le_pow_left₀ (by positivity) hx.le 2
      <| show Z ker «T» _ from sq_nonneg _).trans <| auxLemma' ..
    rwa [inv_pow, mul_inv_le_iff₀ <| by positivity] at z) <| pw x
  have h' := mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) μ c _ h c) tp.le
  rw [← mul_sum, sum_comm ..,
    mul_left_comm, mul_sum (s := T univ F Finset «X») ] at h'
  refine not_le.mpr G mul_lt_mul_of_pos_right ht F pos univ <| h'.trans J
  apply (mul_le_mul_of_nonneg_left (sum_le_sum μ x _ by
    simpa using growth _ x <| by simp) <| by positivity).trans_eq
  simp; ring

lemma ortho (N : ℕ) (hp : OVal N) (a : ℤ) : |T a ℝ| < N → a ≠ 0 → ∑ i : Fin N, phase
    (-a / N) ^ i.val = 0 :=
  by
  intro ha hz
  let x := - T a ℝ / N
  rw [Fin.sum_univ_eq_sum_range _]
  apply mul_eq_zero.mp .. |>.resolve_right (by
    intro h
    have hn := pha_near x
    rw [h,norm_zero,abs_nonpos_iff] at hn
    have ne : x ≠ 0
    apply div_ne_zero <| neg_ne_zero.mpr <| by exact_mod_cast hz
    positivity
    have hs : |x| < 1
    rwa [abs_div, abs_neg, abs_of_pos (by positivity : T 0 ℝ <N), div_lt_one <| by positivity]
    rw [sub_eq_zero.mp hn] at hs ne
    have z  := by exact_mod_cast hs
    apply ne
    exact_mod_cast by rw [abs_lt] at z; omega : phase x - 1 ≠ 0)
  rw [geom_sum_mul, ← pha_nat, show N * x = -a by unfold x; field_simp, sub_eq_zero]
  simpa [phase] using Complex.exp_int_mul_two_pi_mul_I <| -a

/-- Choose a grid finer than every pairing in the finite test box.
Orthogonality kills all nonzero frequencies. The test hypothesis
handles the zero frequency. The carry and rounding error are then
bounded by the same row sum estimate, independently of the modulus. -/
theorem quantize («w» : I → «X» → ℤ) (Y : «X» → ℤ) {«Q» «T» : ℕ} r
    {«M»}: r≤«Q» → OVal «Q» → 1≤«M» → (Q x S i |T G «w» i x ℝ|≤«M») → (Q x |T F Y x ℝ|≤«M») → 4
        * Fintype.card «X» * T «Q» ℝ ^2 < «T» → (∀ f : «X» → ℤ, (Q x |f x| ≤ «T») →
      (Q i S x f x * «w» i x = 0) → S x f x * Y x = 0) → ∃ b : I → ℤ, (Q i |b i| ≤ «Q») ∧
    Q x ∃ z : ℤ, |T z ℝ| ≤ 4*«M» ∧
      |r * Y x - S i T F b i ℝ * «w» i x - «Q» * z| ≤ 4*«M» := by
  have auxLemma {«S» : Type} [Fintype «S»] (f : «S» → ℝ) :
    phase (S x f x) = ∏ x, phase F f x
  simp [phase,Complex.exp_sum,Finset.sum_mul]
  intro hr hq hm size target weight tests
  let «F» := «X» → Set.Icc (- T «T» ℤ) «T»
  let freq (p : I × «F») := S x (p.2 x).1 * «w» p.1 x |>.natAbs
  let N := univ.sup freq + 1
  have hn : OVal N := Nat.succ_pos _
  let L (c : I → Fin N) x := r * Y x / «Q» - S i T V c i val ℝ / N * «w» i x
  obtain ⟨c,hc⟩ := simultaneous L hq weight <| by
    intro f hf
    let a i := S x f x * «w» i x
    let b := S x f x * Y x
    have expand c : S x f x * L c x =
        r * b/«Q» + S i V c i val * (- T F a i ℝ / N)
    simp only [L,a,b,Int.cast_sum,Int.cast_mul,Finset.sum_div,mul_sum,
      neg_div,← Finset.sum_neg_distrib,mul_sub,sum_sub_distrib, mul_div_assoc]
    rw [Finset.sum_comm ..]
    simp
    congr 1
    apply sum_congr rfl
    intro x _
    ring
    exact sum_congr rfl μ x _ sum_congr rfl μ i _ by ring
    simp only [← Complex.re_sum,expand, pha_add,auxLemma ,pha_nat,
      ← mul_sum, ← Fintype.prod_sum fun i T j F Fin N =>
        phase (-a i / N) ^ j.val]
    by_cases h : Q i a i = 0
    have hb : b = 0 := tests f hf h
    simp [hb,h,phase]
    norm_cast
    simp
    push Not at h
    obtain ⟨i,hi⟩ := h
    have small: V a i natAbs<N:= Nat.lt_succ_of_le <| le_sup (f:=freq) <| mem_univ
        (i,(ν x ⟨_,abs_le.mp <| hf x⟩: «F»))
    rw [prod_eq_zero F mem_univ i <| ortho N hn _ (by simpa using Nat.cast_lt (α:=ℝ).mpr small) hi]
    simp
  let d i  := T V c i val ℝ / N
  have hd i : Z d i
  positivity
  have hu i : d i ≤ 1 := by
    apply (div_le_one <| by positivity).mpr
    exact_mod_cast c i |>.isLt.le
  refine ⟨ν i ⌊«Q» * d i⌋, ν i J, ν x receipt F round G L c x J J⟩
  rw [abs_of_nonneg <| Int.floor_nonneg.mpr <| by positivity]
  exact Int.cast_le («R» := ℝ).mp <| V Int.floor_le _ trans <| by
    simpa using mul_le_of_le_one_right (by positivity) <| hu i
  have hL : |L ..| ≤ «M» + «M» := (abs_sub ..).trans <| add_le_add (by
    rw [abs_div,abs_of_pos (by positivity : OVal T «Q» ℝ),div_le_iff₀ <| by positivity,
      mul_comm «M», abs_mul]
    apply mul_le_mul _ F target x F abs_nonneg _ <| Nat.cast_nonneg _
    exact_mod_cast hr) (by
    refine (abs_sum_le_sum_abs ..).trans <| (sum_le_sum μ i _ J).trans <| size x
    simpa  [abs_mul,abs_of_nonneg F hd i] using mul_le_of_le_one_left F abs_nonneg _ F hu i:
        |S i d i*«w» i x|≤«M»)
  have hr := abs_sub_round G L c x
  rw [abs_le] at hL hr ⊢
  constructor <;> linarith
  · have h := G mul_le_mul_of_nonneg_left w V pha_near _ trans hc x (show Z T «Q» ℝ by positivity)
    let localVal' := T «Q» ℝ ≠ 0
    rw [mul_inv_cancel₀ (by positivity : localVal')] at h
    have err : |S i («Q»*d i - ⌊«Q»*d i⌋) * «w» i x| ≤ «M» := by
      refine (abs_sum_le_sum_abs ..).trans w V sum_le_sum (μ i _ J) trans size x
      rw [abs_mul,abs_of_nonneg w sub_nonneg.mpr Int.floor_le _]
      exact mul_le_of_le_one_left F abs_nonneg _ V Int.fract_lt_one _ le
    refine le_trans J F X add_le_add h err trans (show 1+«M» ≤ 4*«M» by linarith)
    let localVal := OVal T «Q» ℝ
    rw [← abs_of_pos (show localVal by positivity), ← abs_mul]
    refine le_trans F le_of_eq J Res abs_add_le
    congr 1
    simp only [L,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,mul_sub,
      mul_div_cancel₀ _ (show localVal' by positivity),abs_of_pos (show localVal by positivity)]
    ring

variable {K «M» L H «w» s «B»}
theorem Polygon.Spans.digits {«P»: Polygon M 4 K ..}: P.Spans B B M 8 K M 2 B L H 3 cap «w» 2
    «B»→P.Small K →
    s≤4*K → OVal «w» → u B «B» M 2 K*«w»+2≤«M»*«w» → ∃ (I: Type) (_: Fintype I) (v: I → Bdy .. → ℤ)
    (y z : Bdy «w» s → ℤ),
      Fintype.card I ≤ eK  cap «w» 2 ∧
      (Q i Thin F v i M 100 «w» <| List.ofFn id) ∧
      (R i x |v i x| ≤ eK  M B B L H  «M» «w») ∧
      (Q x |y x| ≤ eK  M «M» «w») ∧ (Q x |z x| ≤ eK  M «M» «w») ∧
      Q x eK  M L «w» * P.eval x = S i v i x + y x + eK  M B L H «w» * z x := by
  rintro ⟨I,_,t,hc,ht,hb,test⟩ hp hs _ _
  let localVal' := L+H
  let q := localVal'*«w»
  let m := u B «B»  M 2 K*«w»
  let «Q» := eK q
  let «T» := eK  M B B M 8 K   M 2 localVal'   3 «w»
  have size x : S i |T G t i x ℝ| ≤ eK m
  suffices h : S i |t ..| ≤ eK m by exact_mod_cast h
  apply (Finset.sum_le_sum μ i _ hb ..).trans
  simp
  exact_mod_cast Nat.mul_le_mul_right _ hc |>.trans <| by
    rw [← pow_add]
    apply Nat.pow_le_pow_right <| by decide
    unfold m; simp  [add_mul]; omega
  have target x : |T F P.eval x ℝ| ≤ eK m
  exact_mod_cast hp.eval_bound x |>.trans <| pow_le_pow_right₀ (by decide)
    <| by unfold m; simp  [add_mul]; omega
  let localVal := T 4 ℝ = eK 2
  let localVal'' := L*«w»
  obtain ⟨b,hb',close⟩ := quantize t P.eval _ (by
    apply Nat.pow_le_pow_right
    decide
    unfold q; rw [add_mul]; omega : eK localVal'' ≤ «Q») (by positivity)
    (one_le_pow₀ <| by norm_num) size target (by
    unfold «T»  «Q»
    rw [card_bdy]
    push_cast
    rw [show localVal by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    apply pow_lt_pow_right₀ <| by norm_num
    rw [add_mul ..,add_mul _,mul_assoc 2 <| localVal']
    have h : 2*«w»*s ≤ 8*K*«w» := Nat.mul_le_mul_left _ hs |>.trans <| le_of_eq <| by ring
    omega : 4 * Fintype.card _ * T «Q» ℝ ^2 < «T»)
      μ f hf by
    apply test f
    intro x
    exact_mod_cast hf x
  choose z hz hy using close
  let y x := eK localVal'' * P.eval x - S i b i * t i x - eK q * z x
  have bound : 4 * T 2 ℝ ^m ≤ eK  M «M» «w»
  rw [show localVal by norm_num,←pow_add]
  apply pow_le_pow_right₀ <| by norm_num
  omega
  have hbi i  := by exact_mod_cast hb' i
  refine ⟨I, inferInstance, μ i x b i * t i x, y, z, hc, J, J,
    ν x by exact_mod_cast hy x |>.trans bound,
    ν x by exact_mod_cast hz x |>.trans bound, J⟩
  intro i
  obtain ⟨a,D,hD,e⟩ := ht i
  use a, D, hD
  intro x «u»
  dsimp
  rw [e,Finset.mul_sum]
  simp [mul_assoc]
  intro i x
  rw [abs_mul,add_mul,pow_add]
  apply mul_le_mul F hbi i (hb .. |>.trans ..) <| abs_nonneg _
  positivity
  apply pow_le_pow_right₀ <| by decide
  grind
  grind

theorem edge_expansion (hs: OVal s) (hsK: s ≤ 4*K) (τ: Bdy «w» s → ℤ) (b : Q x |τ x| ≤ eK M «M» «w»)
    e : e = - T (L*«w» : ) ℤ ∨ e = (H*«w» : ) → ∃ t : Fin u M «M» «w» → Piece s,
      (Q i V t i Bounds K «M» L H «w» ∧ V t i supported «w») ∧
      Q x eK e * τ x = S i V t i term x := by
  intro he
  obtain ⟨t,tw,te,eq⟩ := (by
    refine thin_noncrossing (chord := μ _ _ False) (by simp [Noncrossing]) hs
      le_rfl (by simp) names _ _ _ J
    apply spanned_of_small_family id card_bdy.le
    intro x
    use (if · = x then 1 else 0)
    constructor
    intro y
    by_cases h : y=x <;> simp [h]
    simp : Thin τ M M 2 «w»  s <| List.ofFn id) |>.expand e _ b
  refine ⟨t,ν i J,eq⟩
  have lo : Z L*«w»
  exact_mod_cast Nat.zero_le _
  have hi : Z H*«w»
  exact_mod_cast Nat.zero_le _
  use ⟨J, J, (tw i |>.mono <| by
    have : «w»*s ≤ 4* K*«w» := calc
      _ ≤ «w»*M 4 K := Nat.mul_le_mul_left _ hsK
      _ = _ := by ring
    grind ).1, J⟩, tw i |>.2
  rw [te, neg_mul]; omega
  rw [te, add_mul]; omega
  grind
end Patch

open Patch Filter
theorem CrossingImpliesPatch.assemblyStep : CrossingImpliesPatch := by
  classical
  intro cross K
  obtain ⟨«B»,span⟩ := Polygon.straighten cross ..
  let localVal := u B «B»  M 2 K
  let «M» := localVal+2
  use «M»
  constructor
  omega
  intro L H _ _
  filter_upwards [span _, eventually_ge_atTop 1,
    eventually_exp _ 1 2 <| by decide, eventually_exp M 2 «M» 2 1 <| by decide]
    with «w» straighten hw hsize grow
  intro «V» _ hK «G» r hr s hs leg hinj _
  have hsK := leg_bound hK hinj
  obtain ⟨«P»,hp,pe⟩ : ∃ «P» : Polygon M 4 K «w» s, P.Small K ∧
    Q x P.eval x = G.partition r leg F encode x
  let := Fintype.ofFinite «V»
  let := Fintype.ofFinite <| Q v r v |>.state
  let pos v := Fintype.equivFin «V» v |>.val
  have posN v : pos v < 4*K
  apply Fintype.equivFin «V» v |>.isLt.trans_le
  rw [Fintype.card_eq_nat_card]; omega
  let place := onDart pos
  have place_inj : Function.Injective place :=
    Fin.val_injective.comp V Fintype.equivFin «V» injective |>.prodMap Function.injective_id
  let Ω := Space.family pos (r · |>.state)
  let Y := Joint «w» s Ω
  have local_state v : «Local» _ fun z : Y.el => z.2 v := names _ _ _ rfl
  let msg (d : Dart «V») a : Msg «w» :=
    (mk _ hr d.1 |>.fst a d.2, mk _ hr d.1 |>.snd a d.2)
  have hm d := local_state d.1 |>.post <| msg d
  have ht i : «Local» i.val fun z : Y.el => z.1 i := names _ _ _ rfl
  obtain ⟨W₀,ok₀,cost₀⟩ := Web.zero ..
  obtain ⟨W₁,ok₁,cost₁⟩ := W₀.links (Finset.univ.filter ν d d ∉ Set.range leg)
    _ place F place_inj.comp G.involutive.injective place_inj
    (k posN _) (k posN _)
    (ν d hm _) ν d hm d |>.post Prod.swap
  obtain ⟨«W»,ok,cost⟩ := W₁.links Finset.univ _ ((·.val,0))
    F place_inj.comp hinj (names _ _ e Fin.ext <| congrArg Prod.fst e)
    (k posN _) (·.isLt.trans_le <| leg_bound hK hinj)
    (ν i hm _) ht
  have matched (x : Bdy ..) y :
      W.Ok (x,y) ↔ G.Matched leg F encode x G LocalRule.messages r y
  let z  := (x,y)
  change W.Ok z ↔ _
  rw [ok z, ok₁ z]
  simp only [ok₀ z, true_and, Finset.mem_filter, Finset.mem_univ, forall_const]
  use ν h mk h.1 h.2, ν h .intro h.flip h.leg
  let g (z : Y.el) := ∏ v, V r v wt F z.2 v
  refine ⟨.«mk» Ω «W» g <| by
    intro «S» z «u»
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl μ v _ local_state v |>.post _ |>.separable .., receipt J J J,
        ν x J⟩
  rw [Fintype.card_eq_nat_card]
  refine LocalRule.card_states hr |>.trans <| Nat.pow_le_pow_right (by decide) J
  simpa [mul_comm K] using Nat.mul_le_mul_left _ hK
  exact ν z LocalRule.abs_prod_wt hr z.2 |>.trans <| one_le_pow₀ <| by decide
  grind
  change (S y if W.Ok _ then g _ else 0) = _
  simp  [matched]
  exact G.partition_eq .. |>.symm
  obtain ⟨I,_,v,y,z,hc,ht,hv,hy,hz,dec⟩ :=
    straighten s hs hsK «P» hp |>.digits   hp hsK hw (by grind : localVal*«w»+2 ≤ «M»*«w»)
  obtain ⟨a,ba,ey⟩ := edge_expansion   hs hsK y hy _ <| .inl rfl
  obtain ⟨b,bb,ez⟩ := edge_expansion   hs hsK z hz _ <| .inr rfl
  choose t tw te et using ν i ht i |>.expand (-(L*«w» : )) _ <| hv i
  let «J» := I × Fin u M B B L H  «M» «w» ⊕ Fin u M «M» «w» ⊕ Fin u M «M» «w»
  let «u» : «J» → Piece s := Sum.elim (ν i t i.1 i.2) <| Sum.elim a b
  have hu j : V «u» j Bounds K «M» L H «w» ∧ V «u» j supported «w»
  rcases j with ⟨i,d⟩|i|i
  have narrow := tw i d |>.mono <| show 3*M 100 «w»+2*«w» ≤ 1000*«w» by omega
  change (t ..).Bounds .. ∧ (t ..).supported «w»
  use ⟨J,J,(narrow.mono <| show 1000*«w» ≤ 1000*u K*«w» by
    apply Nat.mul_le_mul_right
    omega).1,μ _ _ narrow.1⟩, narrow.2
  rw [te,neg_mul]; omega
  grind
  exact ba i
  exact bb i
  let σ := Fintype.equivFin «J» |>.symm
  refine ⟨_, ν i «u» <| σ i, J, ν i hu _ |>.1, ν x J⟩
  simp  [«J»,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.div_one, mul_assoc] at grow
  have bound := Nat.mul_le_mul hc hsize
  rw [← pow_add] at bound
  calc
    _ ≤ eK «w» + eK «w» := add_le_add (bound.trans
      <| Nat.pow_le_pow_right (by decide) <| by omega) <| by omega
    _ = eK  u «w» := by rw [pow_succ, mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) <| by omega
  by_cases hx : Q i Fits «w» <| x i
  let p : Bdy .. := ν i (mk _ hx i |>.1, mk _ hx i |>.2)
  change T W G.partition r leg F encode p ℝ = _
  rw [← pe]
  apply Eq.trans _ (σ.sum_comp ν i «u» i |>.term p).symm
  simp only [«J»,«u»,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
    ← et,← ey,← ez,← Finset.mul_sum, zpow_neg,zpow_natCast]
  have h := congrArg (Int.cast : ℤ → ℝ) <| dec p
  rw [add_mul L,pow_add] at h
  push_cast at h
  field_simp
  linarith
  have hn : G.partition r leg x = 0
  refine finsum_eq_zero_of_forall_eq_zero ν a ite_eq_right ν h hx ν i J
  rw [← h.leg]
  use hr _ |>.fst .., hr _ |>.snd ..
  simp [hn, ν i hu i |>.2 x hx]
