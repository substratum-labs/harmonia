import Harmonia.Distributed.Mechanisms.Quorum
import Harmonia.Distributed.Mechanisms.Ballots
import Harmonia.Distributed.Mechanisms.Commit
import Harmonia.Distributed.Mechanisms.Tags
import Harmonia.Distributed.Mechanisms.Fencing

namespace HarmoniaTests.Platform.Coordination

open Harmonia.Distributed Harmonia.Distributed.Ballots

variable {N I : Type} [DecidableEq N] {u : List N} {f : Nat}

example {logs : I → Log N Bool} (size : u.length ≤ 2*f+1)
    (valid : ∀ i, Valid (Majority u f) (logs i)) (yes : Commit (Majority u f) logs) :
    ¬ Abort (Majority u f) logs :=
  incompatible valid (majority_cross size) yes

example {D : Tags.Store N} {s t u' x y : Nat} (size : u.length ≤ 2*f+1) (m : Tags.Durable D)
    (read : Tags.Read (Majority u f) (Majority u f) D u' s x)
    (q : Tags.Query (Majority u f) D t y) (order : s ≤ t) : x ≤ y :=
  Tags.read_query m (majority_cross size) read q order

example (s : Local Nat Nat) (e : Nat) (old : e < s.durable) :
    ¬ Fencing.Allows (Fencing.recover (Fencing.crash s)) e :=
  Fencing.reject_after_recovery s e old

end HarmoniaTests.Platform.Coordination
