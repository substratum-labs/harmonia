import Harmonia.Distributed.Semantics.Rounds

open Harmonia.Models Harmonia.Distributed.Core

variable {I S E M : Type} (R : Round I S E M) (s t : I → S) (e : E)

example (j : I) (v : S) :
    Joint.Local (R.successors s e) j v ↔ R.Local s e j v :=
  R.local_iff s e j v

example (independent : Joint.Rectangular (R.successors s e))
    (localSteps : ∀ i, R.Local s e i (t i)) :
    ∃ m, R.system.step s (e, m) () t :=
  (R.successors_iff_step s t e).mp
    (independent t (fun i => (R.local_iff s e i _).mpr (localSteps i)))

example (m : Mask I) (i j : I)
    (delivered : m i j = true) (blocked : ¬ R.edge i j) :
    ¬ R.system.step s (e, m) () t :=
  fun step => blocked (step.1.2 ⟨i, j⟩ delivered)
