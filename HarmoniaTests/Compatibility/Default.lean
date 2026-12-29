import Harmonia

open Harmonia

example : String := welcomeBanner
example {S A O : Type} (T : Foundation.TransitionSystem S A O) : S → Prop :=
  Foundation.Reachable T

example {N : Type} [DecidableEq N] (a b : List N) :
    (Quorum.inter a b).length + (Quorum.diff a b).length = a.length :=
  Quorum.partition_length a b

example {N : Type} [DecidableEq N] (c : Distributed.Config N) : Type :=
  VerifiedProtocols.TwoPhaseCommit.TwoPCDurable c
