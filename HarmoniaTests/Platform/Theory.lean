import Harmonia.Distributed.Theory.Tasks
import Harmonia.Distributed.Theory.Solvability
import Harmonia.Distributed.Theory.CAP
import Harmonia.Distributed.Theory.Consistency
import Harmonia.Distributed.Theory.Merging
import Harmonia.Distributed.Theory.FLP

namespace HarmoniaTests.Platform.Theory

open Harmonia Harmonia.Distributed Harmonia.Distributed.Core

example {P V : Type} {t : DecisionTask P V} {elapsed : Nat} {answer : P → Option V}
    (h : t.Accepts elapsed answer) :
    ∃ j, t.participates j ∧ ∀ i, t.required i → answer i = some (t.input j) := by
  obtain ⟨j, voter, required, _⟩ := h.common_input
  exact ⟨j, voter, required⟩

example {I E D S A O V : Type} {M : Models.Model I E D S A O} (p : CS.FiniteProblem M V) :
    p.Realizable ↔ Nonempty p.Solutions := p.realizable_iff_nonempty

example {α : Type} (s : α → Prop) (x : α) :
    Grow.deliver s [x, x] = Grow.deliver s [x] := Grow.duplicate s x [] []

example : Weak.Sequential Register.step 0 Register.inversion ∧
    ¬ History.Linearizable Register.step 0 Register.inversion := Weak.inversion_gap

example := @CAP.cap_impossibility_from_witnesses
example := @FLP.no_uniform_decision_bound

end HarmoniaTests.Platform.Theory
