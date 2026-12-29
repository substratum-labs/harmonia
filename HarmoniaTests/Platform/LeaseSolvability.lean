import Harmonia.Models.Cases.Lease.Solvability
import Harmonia.Verification.Lease.Evidence

namespace HarmoniaTests.Platform.LeaseSolvability

open Harmonia.Models Harmonia.Models.Lease Harmonia.Verification

theorem arbitrary_worker (a : Candidate (storage .cached))
    (normal : (Claim.mk a (fun _ _ _ => True) (fun _ _ => History.Every Current)).Serves
      (fun _ _ => True) (fun _ _ => Normal)) :
    (Claim.mk a (fun _ _ _ => True) (fun _ _ => History.Every Current)).Counterexample :=
  cached_counterexample a normal

theorem cached_failure : (problem .cached).Impossible := cached_impossible
theorem strict_solution : (problem .strict).Realizable := strict_realizable
theorem strict_scope : (problem .strict).InScope := problem_in_scope _

theorem normal_history (p : Policy) (a : Candidate (storage p)) :
    (writeTask.claim a).Serves (problem p).useful (problem p).success ↔
      ∃ h : History State Call Reply, h.Valid ((storage p).build () p a.algorithm) ∧
        h.labels = [(.worker .read, .observed .first), (.worker (.commit .first), .accepted)] :=
  normal_service_iff a

-- A compatible read-only worker is safe but cannot realize normal service.
private def readOnly : Candidate (storage .cached) where
  algorithm _ request := request = .read
  compatible := by rintro _ _ _ _ _ rfl; trivial

theorem read_only : writeTask.Safe readOnly ∧ ¬ (problem .cached).Solves readOnly := by
  constructor
  · apply (writeTask.safe_iff_holds _).mpr
    rintro _ _ _ ⟨_, ⟨_, steps⟩, _⟩
    apply History.Every.mono steps
    rintro s a r t step g rfl _
    cases step.1
  · intro solves
    obtain ⟨h, ok, normal⟩ := solves.2 () .cached rfl trivial
    cases (normal_permissions readOnly ok.2.1 normal).2

-- Handoff preserves the cache, but changes which grant is current at acceptance.
theorem cache_unchanged : ready.cached = late.cached ∧ ready.current ≠ late.current :=
  ⟨rfl, by decide⟩
theorem stale_prestate : ¬ Current late (.worker (.commit .first)) .accepted committed :=
  fun ok => Grant.noConfusion (ok .first rfl rfl)

-- The stale write occurs before a fresh write with the same reply and poststate.
private def refreshed : History State Call Reply := route start [
  (.worker .read, .observed .first, ready), (.environment (), .transferred, late),
  (.worker (.commit .first), .accepted, committed),
  (.worker .read, .observed .second, {committed with cached := some .second}),
  (.worker (.commit .second), .accepted, committed)]

theorem earlier_violation : leaseReplay .cached refreshed = .edgeViolation ∧
    ¬ writeTask.accepts () .cached (writeTask.obs () .cached refreshed) :=
  ⟨by decide, fun ok => stale_prestate ok.2.2.1⟩

-- Same normal labels, but an illegal intermediate state cannot supply service.
private def forged : History State Call Reply := route start [(.worker .read, .observed .first, late),
  (.worker (.commit .first), .accepted, committed)]

theorem forged_replay : Normal forged ∧ leaseReplay .cached forged = .invalid := ⟨rfl, by decide⟩
theorem forged_excluded (a : Candidate (storage .cached)) :
    ¬ (writeTask.claim a).Admits () .cached forged := by
  intro ok
  have bad : late = ready := ok.2.1.2.1.2.2
  cases bad

theorem replay_policy : leaseReplay .cached stale = .edgeViolation ∧ leaseReplay .strict stale = .invalid :=
  by decide

end HarmoniaTests.Platform.LeaseSolvability
