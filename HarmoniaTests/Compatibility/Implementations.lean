import Harmonia.VerifiedProtocols.Implementation.QuorumLease
import Harmonia.VerifiedProtocols.Implementation.TwoPhaseCommit
import Harmonia.VerifiedProtocols.Implementation.BFTQuorumCommit

open Harmonia Harmonia.Distributed Harmonia.VerifiedProtocols

variable {N V : Type} [DecidableEq N] [DecidableEq V] (c : Config N) (fp : FaultProfile)

open QuorumLease in
example (f : Nat) : Foundation.ForwardSimulation
    (system c (quorumLeaseProtocol (Val := V) c f) fp)
    (sequentialLeaseSpec c V) (LeaseSimRel c f) obsMap :=
  quorum_lease_refines_spec c f fp

open TwoPhaseCommit in
example (coord : Member c) : Foundation.ForwardSimulation
    (sys c coord fp) sequentialTwoPCSpec (TwoPCSimRel c coord) obsMap :=
  twoPC_refines_spec c coord fp

open BFTQuorumCommit in
example (f : Nat) (faulty : List (Member c)) (hf : FaultyBounded c f faulty) :
    Foundation.ForwardSimulation (system c (bftCommitProtocol (Val := V) c f faulty) fp)
      (sequentialBFTSpec c V) (BFTSimRel c f faulty) obsMap :=
  bft_commit_refines_spec c f faulty hf fp
