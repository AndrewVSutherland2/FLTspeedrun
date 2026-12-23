-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

/-! # Bit costs of reading and testing separator labels

Carry the length bound along with each encoded value. This lets the ordinary
DSL infer the total cost of a test directly from its constituents.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Graded
structure Source σ where
  scale : Scale
  inputs : Signals σ

variable {σ α β I}
abbrev Query («S» : Source σ) := Test S.scale.mesoWidth S.inputs
structure Access («S» : Source σ) n (c : Codec α) x  where
  len : c.len ≤ n
  easy : c.Easy S.scale.mesoWidth S.inputs n x

structure Amount («S» : Source σ) n (x : σ → ℕ)  where
  bound : Q s x s ≤ eK n
  digits : NDigits S.scale.mesoWidth S.inputs n x

variable {«S» : Source σ} {n m l : ℕ} {«P» : σ → Prop}
  {c : Codec α} {d : Codec β}
namespace Access
variable {x y}
theorem mono (h: Access «S» n c x) (le: n
    ≤ m): Access «S» m c x:= mk F h.len.trans le h.easy.mono le
theorem prod {z}: Access «S» n c x → Access «S» m d z → Access «S» B n m F c.prod d ν s (x s,z s) :=
  by
  intro h g
  constructor
  simp; exact Nat.add_le_add h.len g.len
  exact (h.easy.mono <| by omega).prod <| g.easy.mono <| by omega

section
variable {z } (h : Access «S» n F c.prod d z)
include h
theorem fst : Access «S» n c (z · |>.1) :=
  mk F (by rw [Codec.len_prod]; omega : _ ≤ V c.prod d len).trans h.len h.easy.fst
theorem snd : Access «S» n d (z · |>.2) :=
  mk F (by rw [Codec.len_prod]; omega : _ ≤ V c.prod d len).trans h.len h.easy.snd
end
theorem get [Finite I] {z } (h : Access «S» n (Codec.pi k c) z) (i : I) :
    Access «S» n c (z · i) := by
  use le_trans J h.len, h.easy.apply i
  exact Nat.card_le_card_of_injective (.«mk» i ·) names _ _ he congrArg (·.2) he

theorem eq (h : Access «S» n c x) (g : Access «S» m c y) : Query «S» M n B B n m  2 ν s x s = y s :=
  h.easy.eq g.easy |>.mono <| Nat.mul_le_mul_right _ h.len

theorem ite [DecidablePred «P»] : Query «S» n «P» → Access «S» m c x → Access «S» l c y → Access «S»
    u B B n m  l c ν s if «P» s then x s else y s :=
  names h g f ⟨g.len.trans <| by omega, Codec.Easy.ite h g.easy f.easy⟩

theorem val {«k»} {x } (h : Access «S» n F Codec.fin «k» x) :
    Amount «S» n (x · |>.val) := by
  have len := h.len
  rw [Codec.len_fin, Nat.clog_le_iff_le_pow <| by decide] at len
  use ν s x s |>.isLt.le.trans len, h.easy.fin_val
end Access

namespace Amount
variable {x y}
theorem tiny «k» (hk : «k» ≤ 2 := by decide) : Amount «S» 1 k «k» :=
  by
  constructor
  intro
  simpa
  exact .const _
theorem mono (h : Amount «S» n x) (le : n ≤ m) : Amount «S» m x :=
  ⟨ν s h.bound s |>.trans <| Nat.pow_le_pow_right (by decide) le, h.digits.mono le⟩
theorem ite [DecidablePred «P»] : Query «S» n «P» → Amount «S» m x → Amount «S» l y → Amount «S»
    u B B n m  l ν s if «P» s then x s else y s :=
  by
  intro h g f
  constructor
  intro s
  split
  exact (g.mono <| by omega).bound s
  exact (f.mono <| by omega).bound s
  apply Digits.ite h g.digits.cast f.digits.cast |>.congr
  simp

theorem scale (h : Amount «S» n x) {«k» } (hk : «k» ≤ eK m) :
    Amount «S» M B B m n  2 B B 0 n   M 3 B B m n  2 («k» * x ·) := by
  have bd s : «k» * x s ≤ eK B m n
  simpa  [pow_add] using Nat.mul_le_mul hk <| h.bound s
  use ν s bd s |>.trans <| Nat.pow_le_pow_right (by decide)
    <| le_trans (by omega) <| Nat.le_mul_of_pos_right _
        <| by omega, NDigits.const  «k» |>.mul h.digits
      _ bd

variable (h : Amount «S» n x) (g : Amount «S» m y)
include h g
theorem add :
    Amount «S» M B u B n m   2 B B n m  2 ν s x s + y s := by
  have bd s : x s + y s ≤ eK u B n m
  rw [pow_succ, mul_two]
  exact Nat.add_le_add F (h.mono <| by omega).bound s <| (g.mono <| by omega).bound s
  use ν s bd s |>.trans <| Nat.pow_le_pow_right (by decide)
    <| le_trans (by omega) <| Nat.le_mul_of_pos_right _ <| by omega, h.digits.add g.digits _ bd

def lt :=
  h.digits.lt g.digits B n m (h.mono <| by omega).bound (g.mono <| by omega).bound
theorem le :
    Query «S» u M B B n m  3 B B n m  3 ν s x s ≤ y s :=
  h.digits.le g.digits _ (h.mono <| by omega).bound (g.mono <| by omega).bound

theorem eq : Query «S» M B B n m  2 B B n m  2 ν s x s = y s :=
  h.digits.eq g.digits _ (h.mono <| by omega).bound (g.mono <| by omega).bound
end Amount
end Graded

/-!
## The separator tests in the DSL

They involve only bounded scans and arithmetic on unsigned quantities. We
assume (very generous) budgets; see `room` hypotheses in the final results
here.
-/

namespace Separator.Fast
open Graded
variable {«M» «Q» t σ} {«S» : Source σ}
abbrev port := Codec.fin 4
structure Info «S» n {α } c (e : σ → Env α)  where
  self : Access «S» n c (e · |>.self)
  nbr i : Access «S» n c ν s e s |>.nbr i |>.1
  side i : Access «S» n port ν s e s |>.nbr i |>.2

set_option exponentiation.threshold 6000
abbrev cost (s : Scale) n := s.B <| 10^ B 24 n
local notation "K" => cost S.scale
section
variable («M»)
/-- Codec for sum labels. -/
abbrev label := Codec.fin «M» |>.prod port
abbrev sumRow : Codec V Round.sums «M» alphabet :=
  let total := Codec.fin _
  label «M» |>.prod <| total.prod total

abbrev header : Codec <| Round.Header «M» :=
  Codec.fin «M» |>.prod <| Codec.fin _ |>.prod <| Codec.fin _ |>.prod
    <| Codec.pi k Codec.fin «M»

abbrev round : Codec <| Round.Label «M» :=
  header «M» |>.prod <| Codec.pi k sumRow «M»
abbrev roundInput := Codec.fin «M» |>.prod <| Codec.fin «M» |>.prod <| round «M»
abbrev alphabet t : Codec <| Label «M» t :=
  (Codec.pi k Codec.fin «M»).prod
    <| Codec.pi k round «M»

abbrev input t := Codec.fin «M» |>.prod <| alphabet «M» t
end

abbrev addPair n := B u B n n   2*B B n n  2
theorem add4 {n} {x : Port → σ → ℕ} (h : Q i Amount «S» n <| x i) :
    Amount «S» w addPair addPair n (S i x i ·) := by
  simp  [Fin.sum_univ_four]
  simpa [add_assoc <| x .. + x ..] using V V h 0 add F h 1 add <| h 2 |>.add <| h 3

/-! ## Tree checks  -/

theorem port_const (i : Port) : Access «S» 2 port k i := mk Codec.len_port.le .const _

theorem sumTest {e } (h : Info «S» F K 14 F sumRow «M» e)
    {r : σ → Bool} (hr : Query «S» F K 14 (r · = true)) {«w»} : Amount «S» F K 24 «w» → Query «S»
        F K 28 ν s Round.sums «M» |>.test F e s F r s <| «w» s :=
  by
  have auxLemma {e : σ → Env F Parent.Label «M»} (h : Info «S» F K 14 F label «M» e)
    {r : σ → Bool} : Query «S» F K 14 (r · = true) → Query «S» F K 23 (ν s Parent.Test
        F e s <| r s)
  intro hr
  have depth := h.self.fst.val
  have up (i) := h.nbr i |>.fst.val.add <| .tiny 1
  have p := h.self.snd

  have atRoot:= hr.imp <| depth.eq F .tiny 0 |>.and
      (F V p.easy.eq_const 0 mono G Nat.mul_le_mul_right _ p.len)
  have chosen:= Diagonal.Test.all ν i w V V p.easy.eq_const i mono G Nat.mul_le_mul_right _ p.len
      imp depth.eq F up i
  have chosen': Query «S» F K 18 ν s Parent.depth V e s self = Parent.depth (e s |>.nbr
      (e s).self.2).1 + 1:= by
    refine chosen.mono (by simp only [Nat.card_fin]; diag_bound S.scale) |>.congr J
    exact ν s ⟨(· _ rfl), names hc i hi hi ▸ hc⟩
  have tie := Diagonal.Test.all ν i depth.eq F up i |>.imp <| p.val.le V port_const i val
  have notRoot : Query «S» F K 15 (r · = false) :=
    hr.not.mono (by diag_bound S.scale) |>.congr <| by simp
  exact V Diagonal.Test.all (ν i depth.le F up i) and w atRoot.and notRoot.imp F chosen'.and tie
      |>.mono <| by
    simp only [Port, Nat.card_fin]; diag_bound S.scale
  intro hw
  have read i : Amount «S» F K 18 ν s Parent.read F e s i
  have p := h.nbr i |>.fst
  apply (Amount.ite ((p.fst.val.eq <| .tiny 0).not.and <| h.side i |>.eq p.snd)
      (h.nbr i).snd.fst.val
    <| .tiny 0).mono
  diag_bound S.scale
  have subtree := h.self.snd.fst
  have total := h.self.snd.snd
  apply ((auxLemma ⟨h.self.fst, (h.nbr · |>.fst), h.side⟩ hr |>.and <| subtree.val.eq <|
    hw.add <| add4 read).and <| V hr.imp F total.val.eq subtree.val and
        <| Diagonal.Test.all ν i total.eq (h.nbr i).snd.snd).mono
  simp; diag_bound S.scale

/-! ## Header stats and checks  -/

theorem load {a} : Access «S» F K 12 F header «M» a → 1024*«Q» ≤ 2 ^ K 0 → Amount «S»
    F K 14 (Round.loadOf «Q» <| a ·) :=
  by
  intro h room
  apply h.snd.snd.fst.val.scale (by omega : «Q» ≤ 2 ^ K 0) |>.add h.snd.fst.val |>.mono
  diag_bound S.scale

/-! ## Iteration  -/

theorem test {e} : Info «S» F K 9 G input «M» t e → 1024*«Q» ≤ 2 ^ K 0 → t ≤ K 0 → Query «S»
    F K 34 ν «u» Separator.Test «Q» <| e «u» :=
  by
  let localVal' := 1024*«Q» ≤ 2 ^ K 0
  have auxLemma {e} : Info «S» F K 11 F roundInput «M» e → localVal' → Query «S»
    F K 31 ν «u» Round.Test «Q» <| e «u»
  have auxLemma' {e} (h : Info «S» F K 12 w V Codec.fin «M» prod header «M» e)
    (room : localVal') s :
    Amount «S» F K 24 ν «u» Round.weight «Q» F e «u» s
  classical
  cases s with
  | none => apply Amount.tiny 1 |>.mono
            diag_bound S.scale
  | some s =>
    have i := h.self.fst
    have j t := h.nbr t |>.fst
    have chosen t := (i.eq <| j t).not.and <| (by
      have target := h.self.snd.snd.snd.snd
      rcases s with _| («k»|(«k»|«k»))
      exact Diagonal.Test.const True
      apply j t |>.val.lt V target.get «k» val |>.mono
      diag_bound S.scale
      apply V V j t eq F target.get «k» mono
      diag_bound S.scale
      have la := load h.self.snd room
      have lb := load V h.nbr t snd room
      apply (V V j t eq F target.get «k» and <| (la.lt lb |>.or <| lb.eq la |>.and <|
          j t |>.val.lt i.val).and <|
        h.nbr t |>.snd |>.fst.eq F j t).mono
      diag_bound S.scale : Query «S» F K 19 ν «u» Round.counts «Q» F (ν s (e s).self.1) «u»
          F (ν s (e s).self.2) «u» F (ν s (e s |>.nbr t).1.1) «u» F (ν s (e s |>.nbr t).1.2) «u» s)
    apply (add4 ν t Amount.ite F chosen t F .tiny 1 <| .tiny 0).mono
    diag_bound S.scale
  have auxLemma {i a} (hi: Access «S» F K 12 F Codec.fin «M» i)
      (ha: Access «S» F K 12 F header «M» a)
    {z : σ → Round.Stat → ℕ} : (Q s Amount «S» F K 12 ν «u» z «u» s) → localVal' → Query «S»
        F K 24 ν «u» Round.Check «Q» F i «u» F a «u» <| z «u»
  intro hz room
  have deg := ha.snd.snd.fst.val
  have target := ha.snd.snd.snd
  have x := ha.fst
  have ok «k» := load ha room |>.lt <| V hz w some Round.eligible «k» scale room
  apply (V ha.snd.fst.val.eq F hz none and <| V deg.eq F hz _ and <| (Diagonal.Test.all ν «k» (by
      have room : 1024 ≤ 2 ^ K 0
      diag_bound S.scale
      have idx := deg.scale <| k.isLt.le.trans room
      have dz := deg.eq <| .tiny 0
      apply ((dz.imp <| target.get «k» |>.eq hi).and <| dz.not.imp <|
          hz _ |>.scale room |>.le idx |>.and <| idx.lt <| hz _ |>.add
        F hz _ |>.scale room).mono
      diag_bound S.scale : Query «S» F K 18 ν «u» Hit F i «u» «k» F (ν s ↑(a s).2.2.1) «u»
          F (ν s (a s).2.2.2 «k») «u» F (ν «u» z «u» w some Round.less «k») «u» <| (ν «u» z «u»
          w some Round.mass «k») «u»)).and <| (Diagonal.Test.all (ok · |>.not) |>.and
      <| x.eq hi).or <| Diagonal.Test.ex ν «k» ok «k» |>.and <| V x.eq F target.get «k» and
    <| Diagonal.Test.all ν l ok l |>.imp <| Diagonal.Test.const («k»:=0) _).mono
  simp; diag_bound S.scale
  intro h room
  have heads : Info «S» F K 12 _
      ν «u» e «u» |>.map ν r (r.2.1, r.2.2.1) :=
    ⟨h.self.snd.fst.prod h.self.snd.snd.fst |>.mono <| by diag_bound S.scale,
      ν t by
    apply h.nbr t |>.snd.fst.prod (h.nbr t).snd.snd.fst |>.mono
    diag_bound S.scale,
      ν t by
    apply h.side t |>.mono
    diag_bound S.scale⟩
  have i := heads.self.fst
  have a := heads.self.snd
  have rows s : Info «S» F K 12 _
      ν «u» e «u» |>.map ν r (r.2.1, r.2.2.2 s) :=
    ⟨V h.self.snd.fst.prod F h.self.snd.snd.snd.get s mono <| by diag_bound S.scale,
      ν t by
    apply (h.nbr t |>.snd.fst.prod <| h.nbr t |>.snd.snd.snd.get s).mono
    diag_bound S.scale,
      ν t by
    apply h.side t |>.mono
    diag_bound S.scale⟩
  apply ((Diagonal.Test.all ν t heads.nbr t |>.fst.eq i |>.imp <| a.eq V heads.nbr t snd).and <|
      (Diagonal.Test.all ν s sumTest (by
        let localVal := rows s
        have next i : Access «S» F K 14 .. :=
          (Access.ite F (localVal.nbr i).fst.eq localVal.self.fst
            w (localVal.nbr i).snd.prod localVal.side i
            <| localVal.self.snd.prod <| port_const i).mono <| by diag_bound S.scale
        use localVal.self.snd.mono <| by diag_bound S.scale,ν i V next i fst,ν i V next i snd)
            ((V h.self.fst.eq h.self.snd.fst mono <| by diag_bound S.scale).congr
        <| by simp : Query «S» _ ν «u» decide ((e «u»).self.1 = (e «u»).self.2.1) = true)
            <| auxLemma' heads room s).and <| auxLemma i a
                (rows · |>.self.snd.snd.snd.val) room).mono
  simp; diag_bound S.scale
  intro h room time
  have rd i : Info «S» F K 11 _
      ν «u» V e «u» map ν r (r.1, r.2.1 i.castSucc, r.2.2 i) :=
    ⟨V h.self.fst.prod w V h.self.snd.fst.get i.castSucc prod h.self.snd.snd.get i mono
      <| by diag_bound S.scale,
      ν j by
    apply V (h.nbr j).fst.prod w V (h.nbr j).snd.fst.get i.castSucc prod
        (h.nbr j).snd.snd.get i mono
    diag_bound S.scale,
      ν j by
    apply V h.side j mono
    diag_bound S.scale⟩
  have p := h.self.snd.fst
  apply (V V p.get 0 eq h.self.fst and <| Diagonal.Test.all
    ν i X auxLemma F rd i room and
      <| V p.get i.succ eq (h.self.snd.snd.get i).fst.fst).mono
  simp; diag_bound S.scale [time]

/-!
## Mesoscopic separator

Apply the local separator scheme at an intermediate scale, with a cheap
test. Combined with the bounded-scale scheme this supports two-stage
diagonalization.
-/

theorem meso s : Nonempty <| MesoScheme s := by
  let «M» := s.mesoNames
  let t := 4096 * (10^905 * s.T)
  let localVal := 2 ^ cost s 0
  have room : u M 4 «M»  ≤ localVal
  diag_bound s
  have time : u t ≤ cost s 0
  diag_bound s
  have abc : alphabet «M» t |>.Fast s.mesoWidth <| cost s 8
  have fin m (hk : m ≤ localVal) : Codec.fin m |>.Fast s.mesoWidth <| cost s 1
  apply Codec.fast_fin m |>.mono
  diag_bound s [(Nat.clog_le_iff_le_pow <| by decide).mpr hk]
  have name := fin «M» <| by omega
  have tot := fin u M «M» 4 <| by omega
  apply ((Codec.Fast.pi k name).prod <| Codec.Fast.pi k V name.prod w (fin _ <| by
    omega).prod X fin _ room prod (Codec.Fast.pi k name) prod <| Codec.Fast.pi k name.prod
      Codec.fast_port |>.prod <| tot.prod tot).mono
  simp
  diag_bound s [time, Nat.le_of_lt time]
  refine .intro ⟨scheme «M» _ _ (by diag_bound s) (by diag_bound s) (by diag_bound s : 1025 ^ t *
    u M (s.B <| 10^902) 4 ≤ s.mesoSize), _, abc.mono <| by diag_bound s, J, J⟩
  exact (Codec.Easy.id <| alphabet ..).fst.apply _
  let src := input «M» t |>.env.src
  have easy : input .. |>.env.Easy s.mesoWidth src G cost s 9 id := .id _
  have len := ((V Codec.fast_fin «M» prod abc).mono (k' := cost s 9) <| by diag_bound
        s [(Nat.clog_le_iff_le_pow <| by decide).mpr <| show «M» ≤ localVal by omega]).len_le
  apply (test (⟨.«mk» len easy.self,ν i mk len easy.nbr i |>.fst,ν i ⟨Codec.len_port.le.trans
      <| by diag_bound s,easy.nbr i |>.snd⟩⟩: Info ⟨s,src⟩ ..) (by
      diag_bound s) <| Nat.le_of_lt time).mono
  diag_bound s
end Separator.Fast

theorem HasMeso.assemblyStep : HasMeso := .«mk» Separator.Fast.meso
