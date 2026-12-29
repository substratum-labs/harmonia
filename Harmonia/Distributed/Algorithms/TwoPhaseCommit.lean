import Harmonia.Distributed.Theory.Tasks
import Harmonia.VerifiedProtocols.Implementation.TwoPhaseCommit

namespace Harmonia.VerifiedProtocols.TwoPhaseCommit

open Distributed Distributed.Core

/-- Recorded outcomes agree for one transaction, and a commit requires a
durable affirmative vote from every member. Outcomes may still be absent. -/
theorem transaction_safety {N : Type} [DecidableEq N] (c : Config N) (coord : Member c)
    (fp : FaultProfile) {s : TwoPCState c} (hr : Foundation.Reachable (sys c coord fp) s)
    (tx : Nat) :
    DecisionTask.Agreement (fun n => (s.nodes n).durable.outcome tx) ∧
    ∀ n, (s.nodes n).durable.outcome tx = some true →
      ∀ m, (s.nodes m).durable.voted tx = some true :=
  ⟨fun _ _ _ _ => twoPC_atomic_agreement c coord fp hr,
   fun _ => twoPC_commit_validity c coord fp hr⟩

end Harmonia.VerifiedProtocols.TwoPhaseCommit
