import Harmonia.CS.Solvability
import Harmonia.Models.Cases.Lease

namespace Harmonia.Models.Lease

open CS

/-- Both policies require a successful read and commit of the first grant.
This obligation never restricts the histories checked for safety. -/
def problem (p : Policy) : FiniteProblem (storage p) (History State Call Reply) where
  task := writeTask
  success _ _ := Normal

theorem problem_in_scope (p : Policy) : (problem p).InScope :=
  ⟨(), p, rfl, trivial⟩

/-- The only allowed policy is the specified one, so service is exactly the
existence of an initialized legal history with the normal labels. -/
theorem normal_service_iff {p : Policy} (a : Candidate (storage p)) :
    (writeTask.claim a).Serves (problem p).useful (problem p).success ↔
      ∃ h : History State Call Reply, h.Valid ((storage p).build () p a.algorithm) ∧ Normal h := by
  constructor
  · intro serves
    obtain ⟨h, ok, normal⟩ := serves () p rfl trivial
    exact ⟨h, ok.2.1, normal⟩
  · rintro ⟨h, valid, normal⟩ _ e allowed _
    change e = p at allowed
    subst e
    exact ⟨h, ⟨rfl, valid, trivial⟩, normal⟩

/-- Compatibility only restricts permissions. A legal normal execution
reveals which two permissions the worker actually grants. -/
theorem normal_permissions {p : Policy} (a : Candidate (storage p))
    {h : History State Call Reply} (valid : h.Valid ((storage p).build () p a.algorithm))
    (normal : Normal h) :
    a.algorithm start.cached .read ∧ a.algorithm ready.cached (.commit .first) := by
  have path := History.execution valid.2
  rw [show h.first = start from valid.1, show h.labels = _ from normal] at path
  cases path with
  | cons read tail =>
    rw [show _ = ready from read.2.2] at tail
    cases tail with
    | cons commit _ => exact ⟨read.1, commit.1⟩

/-- Replay the normal worker calls around the uncontrolled handoff. The
worker sees the same cache at the second call, while authority has changed. -/
theorem cached_replay (a : Candidate (storage .cached))
    (normal : ∃ h : History State Call Reply,
      h.Valid ((storage .cached).build () .cached a.algorithm) ∧ Normal h) :
    (writeTask.claim a).Admits () .cached stale ∧ ¬ (writeTask.claim a).goal () .cached stale := by
  obtain ⟨h, valid, labels⟩ := normal
  obtain ⟨read, commit⟩ := normal_permissions a valid labels
  have unchanged : ready.cached = late.cached := rfl
  rw [unchanged] at commit
  refine ⟨⟨rfl, ⟨rfl, ⟨read, (read_first (p := .cached)).2⟩,
    handoff (p := .cached), ⟨commit, cached_success.2⟩, trivial⟩, trivial⟩, ?_⟩
  exact fun current => Grant.noConfusion (current.2.2.1 .first rfl rfl)

theorem cached_counterexample (a : Candidate (storage .cached))
    (normal : (writeTask.claim a).Serves (fun _ _ => True) (fun _ _ => Normal)) :
    (writeTask.claim a).Counterexample :=
  ⟨(), .cached, stale, cached_replay a ((normal_service_iff a).mp normal)⟩

theorem cached_impossible : (problem .cached).Impossible :=
  (problem .cached).impossible_of_counterexample cached_counterexample

theorem strict_solves : (problem .strict).Solves (writeClaim .strict).candidate :=
  ((problem .strict).solves_iff _).mpr ⟨strict_safe, strict_useful⟩

theorem strict_realizable : (problem .strict).Realizable :=
  ⟨(writeClaim .strict).candidate, strict_solves⟩

end Harmonia.Models.Lease
