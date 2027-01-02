import Harmonia.Distributed.Algorithms.FIFO.Expansion

namespace HarmoniaTests.Platform.Expansion
open Harmonia.CS Harmonia.Distributed.FIFO Harmonia.Distributed.Mechanisms Harmonia.Distributed.FIFO.Expansion
variable {α : Type}
def acceptsOnly (α : Type) : TransitionSystem (List α) Unit (Event α) :=
  ⟨(· = []),fun q _ e t => QueueStep q e t ∧ ∃ x, e = .accept x⟩

theorem forget {q t : List α} {xs} (h : Execution (acceptsOnly α) q xs t) :
    Execution ideal q xs t ∧ ∀ x, Event.deliver x ∉ observations xs := by
  induction h with
  | nil => exact ⟨.nil,by simp [observations]⟩
  | cons edge _ ih =>
    obtain ⟨legal,_,rfl⟩ := edge
    refine ⟨.cons legal ih.1,fun x => ?_⟩
    simpa [observations] using ih.2 x

theorem safe_only : Implements (acceptsOnly α) some contract := by
  rintro _ ⟨q,xs,t,init,h,rfl⟩
  exact ⟨q,xs,t,init,(forget h).1,rfl⟩

theorem gap (x : α) :
    VisibleTrace (acceptsOnly α) some [.accept x] ∧
    VisibleTrace serialSystem id [.accept x,.deliver x] ∧
    ¬ VisibleTrace (acceptsOnly α) some [.accept x,.deliver x] := by
  refine ⟨⟨[],[((),.accept x)],_,rfl,.cons ⟨QueueStep.accept,x,rfl⟩ .nil,rfl⟩,
    (exact_language _).mpr ⟨[],[((),.accept x),((),.deliver x)],_,rfl,
      .cons QueueStep.accept (.cons QueueStep.deliver .nil),rfl⟩,?_⟩
  rintro ⟨q,xs,t,_,h,eq⟩
  rw [projectedObservations_some] at eq
  exact (forget h).2 x (by rw [eq]; simp)

theorem repeats (x : α) :
    VisibleTrace serialSystem id [.accept x,.accept x,.deliver x,.deliver x] := by
  apply (exact_language _).mpr
  exact ⟨[],[((),.accept x),((),.accept x),((),.deliver x),((),.deliver x)],_,rfl,
    .cons QueueStep.accept (.cons QueueStep.accept
      (.cons QueueStep.deliver (.cons QueueStep.deliver .nil))),rfl⟩
end HarmoniaTests.Platform.Expansion
