import Mathlib.Algebra.MonoidAlgebra.Defs
namespace X
@[to_additive AddMonoidAlgebra.bar] theorem bar {G : Type} [Group G] (a : G) : a * 1 = a := mul_one a
open AddMonoidAlgebra
theorem foo : 1 = 1 := rfl
end X
