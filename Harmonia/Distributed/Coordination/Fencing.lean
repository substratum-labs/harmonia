import Harmonia.Distributed.Semantics

namespace Harmonia.Distributed.Ballots
variable {N : Type}

namespace Fencing
/-- The resource checks every request against its persistent epoch. -/
def Allows (s : Local Nat Nat) (epoch : Nat) :=
  s.status = .running ∧ s.durable ≤ epoch

def crash (s : Local Nat Nat) : Local Nat Nat := ⟨s.durable, 0, .crashed⟩
def recover (s : Local Nat Nat) : Local Nat Nat := ⟨s.durable, s.durable, .running⟩

/-- An accepted request installs its epoch before acknowledging. -/
def applyRequest (s : Local Nat Nat) (epoch : Nat) : Local Nat Nat :=
  if s.status = .running ∧ s.durable ≤ epoch then ⟨epoch, epoch, .running⟩ else s

theorem reject_after_recovery (s : Local Nat Nat) (e : Nat) (old : e < s.durable) :
    ¬ Allows (recover (crash s)) e := fun h => Nat.not_le_of_lt old h.2

theorem late_unchanged {s : Local Nat Nat} {e old : Nat} (accepted : Allows s e)
    (late : old < e) :
    let r := recover (crash (applyRequest s e))
    r.durable = e ∧ applyRequest r old = r := by
  unfold Allows at accepted
  simp [applyRequest, accepted, recover, crash, Nat.not_le_of_lt late]

/-- The distributed crash and recovery rules preserve the same fence
even if the protocol chooses different volatile reset functions. -/
theorem step_rejection {L M C K : Type} [DecidableEq N] {c : Config N}
    {p : Protocol (Member c) Nat Nat L M C K} {f : FaultProfile}
    {s t u : State (Member c) Nat Nat L M} {n : Member c} {e : Nat}
    (down : Step c p f s (.crash n) t) (up : Step c p f t (.recover n) u)
    (late : e < (s.nodes n).durable) : ¬ Allows (u.nodes n) e := by
  cases down
  cases up
  simp [Allows, Nat.not_le_of_lt late]

end Fencing

end Harmonia.Distributed.Ballots
