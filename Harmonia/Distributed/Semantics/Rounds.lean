import Harmonia.Distributed.Models.Rounds
import Harmonia.Distributed.Core.Joint

namespace Harmonia.Models.Round

open CS.Observation Distributed.Core

variable {I S E M : Type} (R : Round I S E M)

/-- All receivers observe the same admissible delivery mask. -/
def successors (s : I → S) (e : E) : Joint (fun _ : I => S) :=
  Possible (R.Legal s e) (joint (fun j m => R.next s (e, m) j))

theorem successors_iff_step (s t : I → S) (e : E) :
    R.successors s e t ↔ ∃ m, R.system.step s (e, m) () t :=
  ⟨fun ⟨m, legal, eq⟩ => ⟨m, legal, eq.symm⟩,
   fun ⟨m, legal, eq⟩ => ⟨m, legal, eq.symm⟩⟩

theorem local_iff (s : I → S) (e : E) (j : I) (v : S) :
    Joint.Local (R.successors s e) j v ↔ R.Local s e j v := by
  unfold successors
  rw [Joint.local_joint_iff]
  exact ⟨fun ⟨m, legal, eq⟩ => ⟨m, legal, eq.symm⟩,
         fun ⟨m, legal, eq⟩ => ⟨m, legal, eq.symm⟩⟩

theorem rectangular_iff (s : I → S) (e : E) :
    Joint.Rectangular (R.successors s e) ↔
      ∀ t, (∀ j, R.Local s e j (t j)) → ∃ m, R.system.step s (e, m) () t := by
  simp only [Joint.Rectangular, R.local_iff, R.successors_iff_step]

end Harmonia.Models.Round
