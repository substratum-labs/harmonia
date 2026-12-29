import Harmonia.Models

open Harmonia.Models

example {S A O : Type} (h : History S A O) : List (A × O) := h.labels
example {I S E M : Type} (r : Round I S E M) : (I → S) → E × Mask I → I → S :=
  r.next

example : FloodSet.Three.earlyClaim.Counterexample := FloodSet.Three.earlyBad
