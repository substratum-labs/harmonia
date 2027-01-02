import Harmonia.Distributed.Core.Consensus

namespace HarmoniaTests.Platform.Consensus
open Harmonia.Distributed.Core.Consensus
theorem blind :
    (∀ x : Input 1, ∃ b, Task x (fun _ => True) (fun _ v => v = b)) ∧
    ¬ ∃ b, ∀ x : Input 1, Task x (fun _ => True) (fun _ v => v = b) := by
  constructor
  · intro x
    exact ⟨x 0,⟨fun _ _ _ _ a b => a.trans b.symm,
      fun _ _ h => ⟨0,h.symm⟩⟩,⟨0,trivial⟩,fun _ _ => ⟨_,rfl⟩⟩
  · rintro ⟨b,h⟩
    obtain ⟨_,e⟩ := (h (fun _ => !b)).1.2 0 b rfl
    cases b <;> cases e
end HarmoniaTests.Platform.Consensus
