import Mathlib.Tactic.Eval

def big : Nat := eval% (List.range 2000).foldl (fun a b => a * 31 + b) 7

theorem evals : (eval% (2.5 : Float).toString) = "2.500000" := rfl

def loud : Nat := eval% dbgTrace "CODE RAN AT BUILD TIME" fun _ => (5 : Nat)

theorem five : loud = 5 := rfl
