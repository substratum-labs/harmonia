import Harmonia.Verification

open Harmonia.Verification Harmonia.Models

example {S A O : Type} : S → List (A × O × S) → History S A O := route
example : MinimumWitness true false 0 1 := minimumReplay true false 0 1 (by decide)
