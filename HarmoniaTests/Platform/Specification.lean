import Harmonia.CS.Specification

namespace HarmoniaTests.Platform.Specification

open Harmonia.Foundation Harmonia.Models Harmonia.Verification

variable {S A O : Type} (T : TransitionSystem S A O)
    (P : S → Prop) (Q : S → A → O → S → Prop)

example (start : Initially T P) (step : Preserved T P) : StateSafe T P :=
  invariant start step

example (safe : StateSafe T P) (h : History S A O) (ok : h.Valid T) : h.Always P :=
  always_of_safe T P safe h ok

example (safe : EdgeSafe T Q) (h : History S A O) (ok : h.Valid T) : h.Every Q :=
  every_of_safe T Q safe h ok

end HarmoniaTests.Platform.Specification
