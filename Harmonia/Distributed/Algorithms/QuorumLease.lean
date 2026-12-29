import Harmonia.Distributed.Theory.Tasks
import Harmonia.VerifiedProtocols.Implementation.QuorumLease

namespace Harmonia.VerifiedProtocols.QuorumLease

open Distributed Distributed.Core

/-- Per epoch, all durable commits agree on the leader and value. At most one
member currently holds a quorum lease, even if nobody has committed. -/
theorem epoch_safety {N V : Type} [DecidableEq N] (c : Config N) (f : Nat) (fp : FaultProfile)
    {s : LeaseState c V} (hr : Foundation.Reachable (sys c f fp) s) (e : Nat) :
    DecisionTask.Agreement (fun n => (s.nodes n).durable.committed e) ∧
    ∀ i j, HasQuorumLease c f s e i → HasQuorumLease c f s e j → i = j := by
  have inv := reachable_leaseInv c f fp hr
  refine ⟨?_, fun _ _ => lease_mutual_exclusion_of_inv inv⟩
  rintro i j ⟨a, x⟩ ⟨b, y⟩ h₁ h₂
  exact Prod.mk.injEq .. |>.mpr (fenced_commit_safety_of_inv inv h₁ h₂)

end Harmonia.VerifiedProtocols.QuorumLease
