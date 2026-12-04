import Harmonia

open Harmonia.Foundation
open Harmonia.Quorum (cft_intersection inter)

namespace FencedLeaseExample

def cluster : List Nat := [0, 1, 2]

-- Each voter stores at most one leader per epoch on durable storage.
abbrev Votes := Nat → Nat → Option Nat

inductive Action where
  | vote (voter epoch leader : Nat)
  | restart (voter : Nat)

def recordVote (s : Votes) (voter epoch leader : Nat) : Votes :=
  fun v e => if v = voter ∧ e = epoch then some leader else s v e

-- Only durable votes are modeled, so a restart leaves this state intact.
inductive Step : Votes → Action → Votes → Prop where
  | vote {s : Votes} {voter epoch leader : Nat}
      (member : voter ∈ cluster) (unused : s voter epoch = none) :
      Step s (.vote voter epoch leader) (recordVote s voter epoch leader)
  | restart {s : Votes} {voter : Nat} : Step s (.restart voter) s

def protocol : TransitionSystem Votes Action Unit where
  init s := ∀ voter epoch, s voter epoch = none
  step s action _ t := Step s action t

-- Two distinct members of the three-node cluster must vote for the leader.
def Certificate (s : Votes) (epoch leader : Nat) : Prop :=
  ∃ voters : List Nat,
    voters.Nodup ∧ 2 ≤ voters.length ∧
    (∀ v ∈ voters, v ∈ cluster) ∧
    (∀ v ∈ voters, s v epoch = some leader)

theorem stepPreservesVote {s t : Votes} {action : Action}
    {voter epoch leader : Nat} (step : protocol.step s action () t)
    (recorded : s voter epoch = some leader) : t voter epoch = some leader := by
  change Step s action t at step
  cases step with
  | restart => exact recorded
  | vote _ unused =>
    simp only [recordVote]
    split
    · rename_i same
      obtain ⟨rfl, rfl⟩ := same
      simp [unused] at recorded
    · exact recorded

theorem executionPreservesVote {s t : Votes} {labels : List (Action × Unit)}
    {voter epoch leader : Nat} (path : Execution protocol s labels t)
    (recorded : s voter epoch = some leader) : t voter epoch = some leader := by
  induction path with
  | nil => exact recorded
  | cons step _ later => exact later (stepPreservesVote step recorded)

theorem noConflictingLeaders {s t : Votes} {labels : List (Action × Unit)}
    {epoch leaderA leaderB : Nat} (path : Execution protocol s labels t)
    (earlier : Certificate s epoch leaderA) (later : Certificate t epoch leaderB) :
    leaderA = leaderB := by
  obtain ⟨a, uniqueA, sizeA, membersA, votesA⟩ := earlier
  obtain ⟨b, uniqueB, sizeB, membersB, votesB⟩ := later
  have overlap := cft_intersection a b cluster 1
    uniqueA uniqueB membersA membersB (by decide) sizeA sizeB
  obtain ⟨v, inBoth⟩ := List.length_pos_iff_exists_mem.mp overlap
  change v ∈ a.filter (fun x => decide (x ∈ b)) at inBoth
  obtain ⟨inA, inB⟩ := List.mem_filter.mp inBoth
  have persisted := executionPreservesVote path (votesA v inA)
  exact Option.some.inj (persisted.symm.trans (votesB v (of_decide_eq_true inB)))

end FencedLeaseExample

#check FencedLeaseExample.noConflictingLeaders
