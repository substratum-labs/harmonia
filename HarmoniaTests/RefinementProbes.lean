import Harmonia
import Harmonia.Examples.Foundation
namespace Harmonia.Foundation.Tests.Refinement
open Harmonia.Foundation Harmonia.Foundation.Examples

theorem witnessed : ∃ c, concrete.init c := concrete_initial

theorem path : Execution concrete (0, false)
    [((), (1, true)), ((), (2, false))] (2, false) :=
  .cons ⟨by decide, rfl, rfl⟩ (.cons ⟨by decide, rfl, rfl⟩ .nil)

theorem mapped_path : ∃ b' labels,
    Execution counter 0 labels b' ∧ (2, false).1 = b' ∧
      observations labels = [1, 2] := by
  exact ForwardSimulation.lift simulation rfl path

theorem zero_lift : ∃ b' labels,
    Execution counter 0 labels b' ∧ (0, false).1 = b' ∧
      observations labels = [] :=
  ForwardSimulation.lift simulation rfl (Execution.nil (s := (0, false)))

theorem concrete_reachable : Reachable concrete (2, false) :=
  execution_reachable rfl path

theorem safety (h : Reachable concrete c) : c.1 ≤ 2 :=
  ForwardSimulation.transfer_invariant simulation
    (fun _ hb => counter_safe hb) (fun _ _ hr hi => hr ▸ hi) h

theorem wrong_mapping : ¬ ForwardSimulation concrete counter
    (fun c b => c.1 = b) (fun _ => 99) := by
  intro sim
  obtain ⟨a, b, hs, hr⟩ := sim.matchStep (0, false) () (1, true) (1, true) 0
    rfl ⟨by decide, rfl, rfl⟩
  have hb : b = 1 := hs.2.1
  have ho : 99 = b := hs.2.2
  rw [hb] at ho
  cases ho

def emptyCounter : TransitionSystem Nat Unit Nat where
  init _ := False
  step := counter.step

theorem missing_abstract_initial : ¬ ForwardSimulation concrete emptyCounter
    (fun c b => c.1 = b) Prod.fst := by
  intro sim
  obtain ⟨b, hi, _⟩ := sim.initial (0, false) rfl
  exact hi

theorem lifted_reachability (h : Reachable concrete c) :
    ∃ b, Reachable counter b ∧ c.1 = b := simulation.reachable h

namespace Finite

-- The first component is a message identity, the second its payload.
theorem ordered_duplicates :
    projectedObservations id
      [((), some (1, 7)), ((), none), ((), some (2, 7)), ((), some (1, 7))] =
      [(1, 7), (2, 7), (1, 7)] := rfl

theorem keep_all (xs ys : List (Unit × Nat)) :
    projectedObservations some (xs ++ ys) = observations xs ++ observations ys := by
  rw [projectedObservations_append, projectedObservations_some, projectedObservations_some]

theorem no_initial (w : List Nat) : ¬ VisibleTrace emptyCounter some w := by
  rintro ⟨_, _, _, hi, _⟩
  exact hi

theorem empty_trace : VisibleTrace counter some [] :=
  ⟨0, [], 0, rfl, .nil, rfl⟩

def frozen : TransitionSystem Nat Unit Nat where
  init s := s = 0
  step _ _ _ _ := False

def hide (_ : Nat) : Option Nat := none

theorem stutter : WeakForwardSimulation counter frozen (fun _ b => b = 0) hide some where
  initial _ _ := ⟨0, rfl, rfl⟩
  matchStep _ _ _ _ b hr _ := ⟨b, [], .nil, hr, rfl⟩

-- Hiding the same update cannot preserve equality with a frozen state.
theorem hidden_drop : ¬ WeakForwardSimulation counter frozen Eq hide some := by
  intro sim
  obtain ⟨_, _, segment, hr, _⟩ := sim.matchStep 0 () 1 1 0 rfl ⟨by decide, rfl, rfl⟩
  cases segment with
  | nil => cases hr
  | cons hs _ => exact hs

def jump : TransitionSystem Nat Bool Unit where
  init s := s = 0
  step s _ _ t := s = 0 ∧ t = 2

def finish (n : Nat) : Option Unit := if n = 2 then some () else none

theorem two_steps : WeakForwardSimulation jump counter Eq some finish where
  initial c hi := ⟨c, hi, rfl⟩
  matchStep := by
    rintro c a ⟨⟩ t b rfl ⟨rfl, rfl⟩
    exact ⟨2, [((), 1), ((), 2)],
      .cons ⟨by decide, rfl, rfl⟩ (.cons ⟨by decide, rfl, rfl⟩ .nil), rfl, rfl⟩

theorem requires_two (h : Execution counter 0 xs 2) : 2 ≤ xs.length := by
  cases h with
  | cons hs tail =>
    cases tail with
    | nil => cases hs.2.1
    | cons => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem lifted :
    ∃ t xs, Execution counter 0 xs t ∧ 2 = t ∧ projectedObservations finish xs = [()] :=
  two_steps.liftExecution (c := 0) rfl
    (Execution.cons (a := true) (o := ()) ⟨rfl, rfl⟩ .nil)

theorem reached : ∃ b, Reachable counter b ∧ 2 = b :=
  two_steps.liftReachable (.step (s := 0) (a := true) (o := ()) (.init rfl) ⟨rfl, rfl⟩)

theorem included : VisibleTrace counter finish [()] :=
  two_steps.visibleTrace_inclusion
    ⟨0, [(true, ())], 2, rfl, .cons ⟨rfl, rfl⟩ .nil, rfl⟩

theorem coherent : WeakForwardSimulation concrete counter (fun c b => c.1 = b)
    (fun o => finish o.1) finish :=
  simulation.toWeak (fun _ => rfl)

theorem incoherent : ¬ WeakForwardSimulation concrete counter (fun c b => c.1 = b)
    (fun o => some o.1) hide := by
  intro sim
  obtain ⟨_, xs, _, _, he⟩ := sim.matchStep (0, false) () (1, true) (1, true) 0
    rfl concrete_choices.1
  have hidden (ys : List (Unit × Nat)) : projectedObservations hide ys = [] := by
    induction ys with
    | nil => exact projectedObservations_nil _
    | cons x _ ih => rw [projectedObservations_cons, ih]; rfl
  rw [hidden] at he
  cases he

end Finite
end Harmonia.Foundation.Tests.Refinement
