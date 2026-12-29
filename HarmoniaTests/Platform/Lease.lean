import Harmonia.Verification.Lease.Evidence

open Harmonia.Models Harmonia.Models.Lease Harmonia.Verification

example : ¬ (writeClaim .cached).Holds :=
  (leaseCounterexample .cached stale (by decide)).refute

example : (writeClaim .strict).Holds ∧ Useful .strict := ⟨strict_safe, strict_useful⟩

example : (writeClaim .strict).Admits () .strict
    (.cons start (.worker .read) (.observed .first)
      (.cons ready (.environment ()) .transferred
        (.cons late (.worker (.commit .first)) .refused (.nil late)))) :=
  ⟨rfl, ⟨rfl, read_first (p := .strict), handoff (p := .strict), late_refusal, trivial⟩, trivial⟩

example : ¬ (writeClaim (.token fun _ => 0)).Holds := by
  intro safe
  have h := safe () (.token fun _ => 0) stale
    ⟨rfl, ⟨rfl, read_first (p := .token fun _ => 0),
      handoff (p := .token fun _ => 0), token_reuse, trivial⟩, trivial⟩
  exact Grant.noConfusion (h.2.2.1 .first rfl rfl)
