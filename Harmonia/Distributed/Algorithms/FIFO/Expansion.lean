import Harmonia.Distributed.Algorithms.FIFO

namespace Harmonia.Distributed.FIFO.Expansion
open Harmonia.CS Harmonia.Distributed.FIFO Harmonia.Distributed.Mechanisms
variable {α : Type}

def embed (q : List α) : Serial α := ⟨[],q⟩

/-- An eager witness keeps the upstream queue empty at every visible cut
    *after completing the lifted block*. No scheduler is required to do so. -/
theorem expand {q t : List α} {xs} (h : Execution ideal q xs t) :
    ∃ ys, Execution serialSystem (embed q) ys (embed t) ∧
      projectedObservations id ys = projectedObservations some xs ∧
      ys.length ≤ 2 * xs.length := by
  induction h with
  | nil => exact ⟨[],.nil,rfl,Nat.le_refl _⟩
  | @cons s a o m xs t edge _ ih =>
    obtain ⟨ys,run,vis,cost⟩ := ih
    change QueueStep s o m at edge
    cases edge with
    | @accept q x =>
      refine ⟨((),some (.accept x)) :: ((),none) :: ys,
        .cons SerialStep.accept (.cons SerialStep.pass run),?_,?_⟩
      · rw [projectedObservations_cons,projectedObservations_cons,
          projectedObservations_cons,vis]
        rfl
      · simp only [List.length_cons]; omega
    | @deliver x q =>
      refine ⟨((),some (.deliver x)) :: ys,.cons SerialStep.deliver run,?_,?_⟩
      · rw [projectedObservations_cons,projectedObservations_cons,vis]
        rfl
      · simp only [List.length_cons]; omega

theorem exact_language (w : List (Event α)) :
    VisibleTrace serialSystem id w ↔ contract w := by
  refine ⟨serial_trace_inclusion,?_⟩
  rintro ⟨q,xs,t,init,h,rfl⟩
  change q = [] at init
  subst q
  obtain ⟨ys,path,e,_⟩ := expand h
  exact ⟨_,ys,_,rfl,path,e⟩
end Harmonia.Distributed.FIFO.Expansion
