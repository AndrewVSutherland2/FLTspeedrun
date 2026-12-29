import Mathlib.Data.Nat.Basic
import Lean.Util.Trace
open Lean
theorem foo : 1 = 1 := rfl
def M := StateM Name
instance : Monad M := inferInstanceAs (Monad (StateM Name))
def f [Monad m] [MonadTrace m] [MonadRef m] [AddMessageContext m] [MonadOptions m] [MonadLiftT IO m] [MonadAlwaysExcept ε m] [MonadLiftT BaseIO m] : m Unit := do
  trace[«any text of up to one hundred characters as a name»] "x"
theorem bar : (throwNamedError lean.foo "x" : Except String Nat) = (throwNamedError lean.foo "x" : Except String Nat) := rfl
