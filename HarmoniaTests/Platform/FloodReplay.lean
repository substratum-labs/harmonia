import Harmonia.Verification.FloodReplay

open Harmonia.Verification Harmonia.Models.FloodSet Harmonia.Models.FloodSet.Three

example : MinimumWitness false true 1 0 := minimumReplay false true 1 0 (by decide)
example : earlyClaim.Counterexample := projectedCounterexample true false 0 1 (by decide)
example : checkMinimum true false 1 0 = false := by decide
example : checkMinimum true true 0 1 = false := by decide
example : checkMinimum false false 1 1 = false := by decide
example : checkMinimum false true 2 0 = false := by decide
example : decision (minimum 0) (after true false) 2 = none := by decide
example : minimum 0 [1, 2] ≠ singleton 0 [1, 2] := by decide
