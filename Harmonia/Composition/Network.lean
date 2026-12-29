import Harmonia.CS.Occurrence
import Harmonia.Distributed.Network

/-! Send occurrences and permitted communication edges. -/

namespace Harmonia.Composition

open Distributed

universe u

variable {M L P : Type u}

/-- A transmission retains its identity even when two sends carry identical envelopes. -/
def sendOccurrence (e : Transmission M L P) : Occurrence M (Transmission M L P) :=
  ⟨e.envelope.sender, e⟩

/-- Checking outgoing destinations suffices for every allocated send, regardless of its id. -/
theorem allocate_permitted {edge : M → M → Prop} {actor : M} {n : Nat}
    {outs : List (Outgoing M L P)} {e : Transmission M L P}
    (allowed : ∀ out ∈ outs, edge actor out.recipient) (he : e ∈ allocate actor n outs) :
    edge (sendOccurrence e).actor (sendOccurrence e).action.envelope.recipient := by
  induction outs generalizing n with
  | nil => cases he
  | cons out tail ih =>
    simp only [allocate, List.mem_cons] at he
    rcases he with rfl | rest
    · exact allowed out List.mem_cons_self
    · exact ih (fun o ho => allowed o (List.mem_cons_of_mem _ ho)) rest

end Harmonia.Composition
