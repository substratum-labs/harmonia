import Harmonia.Distributed.Algorithms.QuorumLease
import Harmonia.Distributed.Algorithms.TwoPhaseCommit
import Harmonia.Distributed.Algorithms.BFTQuorumCommit

namespace HarmoniaTests.Platform.ProtocolSafety

open Harmonia Harmonia.Distributed Harmonia.VerifiedProtocols
open Harmonia.Distributed.Core

variable {N V : Type} [DecidableEq N] (c : Config N) (fp : FaultProfile)

open QuorumLease in
example (f e : Nat) {s : LeaseState c V} (hr : Foundation.Reachable (sys c f fp) s) :
    DecisionTask.Agreement (fun n => (s.nodes n).durable.committed e) ∧
    ∀ i j, HasQuorumLease c f s e i → HasQuorumLease c f s e j → i = j :=
  epoch_safety c f fp hr e

open TwoPhaseCommit in
example (coord : Member c) (tx : Nat) {s : TwoPCState c}
    (hr : Foundation.Reachable (sys c coord fp) s) :
    DecisionTask.Agreement (fun n => (s.nodes n).durable.outcome tx) ∧
    ∀ n, (s.nodes n).durable.outcome tx = some true →
      ∀ m, (s.nodes m).durable.voted tx = some true :=
  transaction_safety c coord fp hr tx

open BFTQuorumCommit in
example [DecidableEq V] (f e : Nat) (faulty : List (Member c)) (bound : FaultyBounded c f faulty)
    {s : BFTState c V} (hr : Foundation.Reachable (sys c f faulty fp) s) :
    DecisionTask.Agreement (fun n => (s.nodes n).durable.committed e) ∧
    ∀ n leader v, (s.nodes n).durable.committed e = some (leader, v) →
      BFTCertified c f faulty s e leader v :=
  view_safety c f faulty bound fp hr e

end HarmoniaTests.Platform.ProtocolSafety
