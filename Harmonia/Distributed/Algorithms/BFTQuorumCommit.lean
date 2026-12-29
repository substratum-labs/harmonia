import Harmonia.Distributed.Theory.Tasks
import Harmonia.VerifiedProtocols.Implementation.BFTQuorumCommit

namespace Harmonia.VerifiedProtocols.BFTQuorumCommit

open Distributed Distributed.Core

/-- Under the fault bound, each recorded commit has a certificate and all
commits in this view agree on the proposer and value. -/
theorem view_safety {N V : Type} [DecidableEq N] [DecidableEq V] (c : Config N)
    (f : Nat) (faulty : List (Member c)) (bound : FaultyBounded c f faulty) (fp : FaultProfile)
    {s : BFTState c V} (hr : Foundation.Reachable (sys c f faulty fp) s) (e : Nat) :
    DecisionTask.Agreement (fun n => (s.nodes n).durable.committed e) ∧
    ∀ n leader v, (s.nodes n).durable.committed e = some (leader, v) →
      BFTCertified c f faulty s e leader v := by
  have cert := (reachable_bftCommitInv c f faulty fp hr).qc_has_quorum.2
  refine ⟨?_, fun n => cert n e⟩
  rintro i j ⟨a, x⟩ ⟨b, y⟩ h₁ h₂
  exact Prod.mk.injEq .. |>.mpr (bft_qc_unique bound (cert i e a x h₁) (cert j e b y h₂))

end Harmonia.VerifiedProtocols.BFTQuorumCommit
