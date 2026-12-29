import Harmonia.CS
import Harmonia.Composition
import Harmonia.Models
import Harmonia.Verification
import HarmoniaTests.AuditPolicy
import HarmoniaTests.Platform.Evidence
import HarmoniaTests.Platform.FloodReplay
import HarmoniaTests.Platform.IOA
import HarmoniaTests.Platform.Interface
import HarmoniaTests.Platform.Problems
import HarmoniaTests.Platform.Rounds
import HarmoniaTests.Platform.Services

open Lean HarmoniaAudit

-- Select by source, even when a theorem lives outside the expected namespace.
run_cmd do
  let env ← getEnv
  for root in [`Harmonia.CS, `Harmonia.Composition, `Harmonia.Models, `Harmonia.Verification,
               `HarmoniaTests.Platform] do
    auditSelected (fun n => root.isPrefixOf (sourceModule env n))
      root.toString true (root.toString ++ " PASS") false
