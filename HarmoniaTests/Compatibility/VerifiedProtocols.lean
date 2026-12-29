import Harmonia.VerifiedProtocols

open Harmonia.Distributed Harmonia.VerifiedProtocols

variable {N : Type} [DecidableEq N] (c : Config N) (V : Type)

example : Type := QuorumLease.LeaseDurable c V
example : Type := TwoPhaseCommit.TwoPCDurable c
example : Type := BFTQuorumCommit.BFTDurable c V
