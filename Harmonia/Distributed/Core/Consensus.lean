import Harmonia.Distributed.Core.DecisionTask

/-! Binary consensus with all actors contributing an input. Correctness is
provided by the execution model. A decision is a fact about an actor and
a value, so decisions in different rounds can be compared directly. -/
namespace Harmonia.Distributed.Core.Consensus
variable {n : Nat}

abbrev Input (n : Nat) := Fin n → Bool
abbrev Decisions (n : Nat) := Fin n → Bool → Prop

/-- All decisions, including those made before a crash. No selected common time. -/
def Safe (x : Input n) (decides : Decisions n) :=
  (∀ p q b c, decides p b → decides q c → b = c) ∧
  ∀ p b, decides p b → ∃ q, x q = b

def Done (correct : Fin n → Prop) (decides : Decisions n) :=
  (∃ p, correct p) ∧ ∀ p, correct p → ∃ b, decides p b

def Task (x : Input n) (correct : Fin n → Prop) (decides : Decisions n) :=
  Safe x decides ∧ Done correct decides

def atCut (ans : Fin n → Option Bool) : Decisions n := fun p b => ans p = some b

theorem decision_iff (x : Input n) (correct : Fin n → Prop)
    (ans : Fin n → Option Bool) (k : Nat) :
    (Harmonia.Distributed.Core.DecisionTask.mk x (fun _ => True) correct k).Accepts k ans ↔
      Task x correct (atCut ans) := by
  constructor
  · rintro ⟨valid,agree,_,ne,_,all⟩
    refine ⟨⟨agree,?_⟩,ne,all⟩
    intro p b h
    obtain ⟨q,_,eq⟩ := valid p b h
    exact ⟨q,eq⟩
  · rintro ⟨⟨agree,valid⟩,ne,all⟩
    refine ⟨?_,agree,fun _ _ _ => trivial,ne,Nat.le_refl k,all⟩
    intro p b h
    obtain ⟨q,eq⟩ := valid p b h
    exact ⟨q,trivial,eq⟩

theorem reject_silence (x : Input n) (correct : Fin n → Prop) :
    ¬ Task x correct (fun _ _ => False) := by
  rintro ⟨_,⟨p,hp⟩,h⟩
  exact (h p hp).elim (fun _ bad => bad)

end Harmonia.Distributed.Core.Consensus
