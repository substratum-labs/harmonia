-- Generic transition systems, executions, invariants, and refinement.
import Harmonia.CS.Dynamics.TransitionSystem
import Harmonia.CS.Execution.Finite
import Harmonia.CS.Dynamics.Invariant
import Harmonia.CS.Simulation.Forward
import Harmonia.CS.Behavior.Projection
import Harmonia.CS.Simulation.Weak

-- Distributed semantics and certified distributed systems theorems.
import Harmonia.Distributed
import Harmonia.Theorems.Quorum
import Harmonia.Theorems.CAP
import Harmonia.Theorems.FLP
import Harmonia.Theorems.FLPBounds
import Harmonia.Theorems.Causal
import Harmonia.Theorems.Lamport
import Harmonia.Theorems.VectorClock

import Harmonia.VerifiedProtocols

namespace Harmonia

def version : String := "0.3.0"

def welcomeBanner : String :=
  s!"Harmonia {version} - Formal Foundations of Distributed Systems (Lean 4)"

end Harmonia
