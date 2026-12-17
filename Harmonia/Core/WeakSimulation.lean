import Harmonia.Core.Projection
import Harmonia.Core.Refinement
namespace Harmonia.Foundation

/-- Each step matches a finite segment. Even an empty match must relate the
successor to the unchanged abstract state. No progress condition is imposed. -/
structure WeakForwardSimulation (C : TransitionSystem CS CA CO)
    (B : TransitionSystem BS BA BO) (R : CS → BS → Prop)
    (pC : CO → Option V) (pB : BO → Option V) : Prop where
  initial : ∀ c, C.init c → ∃ b, B.init b ∧ R c b
  matchStep : ∀ c a o c' b, R c b → C.step c a o c' →
    ∃ b' ys, Execution B b ys b' ∧ R c' b' ∧ projectedObservations pB ys = (pC o).toList

variable {C : TransitionSystem CS CA CO} {B : TransitionSystem BS BA BO}
    {R : CS → BS → Prop} {pC : CO → Option V} {pB : BO → Option V}

namespace WeakForwardSimulation

theorem liftExecution (sim : WeakForwardSimulation C B R pC pB) (hr : R c b)
    (path : Execution C c xs c') :
    ∃ b' ys, Execution B b ys b' ∧ R c' b' ∧
      projectedObservations pB ys = projectedObservations pC xs := by
  induction path generalizing b with
  | nil => exact ⟨b, [], .nil, hr, rfl⟩
  | cons hs _ ih =>
    obtain ⟨m, ys, segment, hm, head⟩ := sim.matchStep _ _ _ _ b hr hs
    obtain ⟨b', zs, tail, hend, rest⟩ := ih hm
    refine ⟨b', ys ++ zs, segment.append tail, hend, ?_⟩
    rw [projectedObservations_append, head, rest, projectedObservations_cons]

theorem liftReachable (sim : WeakForwardSimulation C B R pC pB) (h : Reachable C c) :
    ∃ b, Reachable B b ∧ R c b := by
  obtain ⟨ci, _, hi, path⟩ := reachable_iff_execution.mp h
  obtain ⟨bi, hbi, hr⟩ := sim.initial ci hi
  obtain ⟨b, _, lifted, hend, _⟩ := sim.liftExecution hr path
  exact ⟨b, execution_reachable hbi lifted, hend⟩

theorem visibleTrace_inclusion (sim : WeakForwardSimulation C B R pC pB)
    (h : VisibleTrace C pC w) : VisibleTrace B pB w := by
  obtain ⟨ci, _, _, hi, path, hw⟩ := h
  obtain ⟨bi, hbi, hr⟩ := sim.initial ci hi
  obtain ⟨b, ys, lifted, _, he⟩ := sim.liftExecution hr path
  exact ⟨bi, ys, b, hbi, lifted, he.trans hw⟩

end WeakForwardSimulation

/-- A coherent observation map gives singleton matching segments. -/
theorem ForwardSimulation.toWeak {f : CO → BO} (sim : ForwardSimulation C B R f)
    (coherent : ∀ o, pB (f o) = pC o) : WeakForwardSimulation C B R pC pB where
  initial := sim.initial
  matchStep := by
    intro c a o c' b hr hs
    obtain ⟨ba, b', hb, hend⟩ := sim.matchStep c a o c' b hr hs
    refine ⟨b', [(ba, f o)], .cons hb .nil, hend, ?_⟩
    rw [projectedObservations_singleton, coherent]

end Harmonia.Foundation
