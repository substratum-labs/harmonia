import Harmonia.CS.Simulation.Weak
import Harmonia.Distributed.Properties
import Harmonia.Distributed.Mechanisms.Service
import Harmonia.CS.Solvability
import Harmonia.Verification.Safety

namespace Harmonia.Verification
open Harmonia.CS Harmonia.Distributed.Mechanisms
open Harmonia.Models Harmonia.CS

section Trace
variable {S A O U B P W D Q V : Type}
  {C : TransitionSystem S A O} {M : TransitionSystem U B P}
  {N : TransitionSystem W D Q}
  {p : O → Option V} {q : P → Option V} {r : Q → Option V}

/-- Inclusion of finite traces after each system projects its own observations. -/
def TraceInclusion (C : TransitionSystem S A O) (p : O → Option V)
    (M : TransitionSystem U B P) (q : P → Option V) :=
  ∀ w, VisibleTrace C p w → VisibleTrace M q w

theorem traceInclusion_iff_contracts : TraceInclusion C p M q ↔
    ∀ K : List V → Prop, Implements M q K → Implements C p K := by
  constructor
  · intro h K valid w hw
    exact valid (h w hw)
  · intro h w hw
    exact h (VisibleTrace M q) (fun _ hx => hx) hw

/-- Compose through an intermediate state, allowing silent steps on both sides. -/
theorem composeWeakSimulations {R : S → U → Prop} {T : U → W → Prop}
    (f : WeakForwardSimulation C M R p q)
    (g : WeakForwardSimulation M N T q r) :
    WeakForwardSimulation C N (fun s w => ∃ u, R s u ∧ T u w) p r where
  initial := by
    intro s hs
    obtain ⟨u, hu, rs⟩ := f.initial s hs
    obtain ⟨w, hw, tu⟩ := g.initial u hu
    exact ⟨w, hw, u, rs, tu⟩
  matchStep := by
    rintro s a o s' w ⟨u, rs, tu⟩ step
    obtain ⟨u', ys, run, rs', obs⟩ := f.matchStep s a o s' u rs step
    obtain ⟨w', zs, other, tu', eq⟩ := g.liftExecution tu run
    exact ⟨w', zs, other, ⟨u', rs', tu'⟩, eq.trans obs⟩

end Trace

section Pool
open Harmonia.Distributed
variable {N D V L P C K : Type} [DecidableEq N] {c : Config N}
  (p : Protocol (Member c) D V L P C K) (f : FaultProfile)

/-- The same symmetric relation simulates steps in either direction with unchanged labels. -/
theorem poolEq_bisimulation :
  ForwardSimulation (system c p f) (system c p f) PoolEq id ∧
  ForwardSimulation (system c p f) (system c p f) (fun x y => PoolEq y x) id := by
  constructor
  · constructor
    · intro s hs
      exact ⟨s, hs, PoolEq.refl s⟩
    · intro s a o t u eq step
      obtain ⟨v, hv, rel⟩ := Step.permutation_lift eq step.1
      exact ⟨a, v, ⟨hv, step.2⟩, rel⟩
  · constructor
    · intro s hs
      exact ⟨s, hs, PoolEq.refl s⟩
    · intro s a o t u eq step
      obtain ⟨v, hv, rel⟩ := Step.permutation_lift eq.symm step.1
      exact ⟨a, v, ⟨hv, step.2⟩, rel.symm⟩
end Pool

section TaskTransport
variable {I E D S A O J F G U B W V Z : Type}
    {M : Model I E D S A O} {N : Model J F G U B W}

/-- Each required concrete context has a useful abstract context whose successful
histories lift to concrete successes. The safety relation need not witness service. -/
def ServiceCoverage (C : FiniteProblem M V) (L : FiniteProblem N Z)
    (a : Candidate M) (b : Candidate N) : Prop :=
  ∀ i e, M.allowed i e → C.useful i e →
    ∃ j f, N.allowed j f ∧ L.useful j f ∧
      ∀ k, (L.task.claim b).Admits j f k → L.success j f k →
        ∃ h, (C.task.claim a).Admits i e h ∧ C.success i e h

variable {C : FiniteProblem M V} {L : FiniteProblem N Z} {a : Candidate M} {b : Candidate N}

theorem transport_service (supply : ServiceCoverage C L a b)
    (served : (L.task.claim b).Serves L.useful L.success) :
    (C.task.claim a).Serves C.useful C.success := by
  intro i e allowed useful
  obtain ⟨j, f, ok, needed, back⟩ := supply i e allowed useful
  obtain ⟨k, hk, success⟩ := served j f ok needed
  exact back k hk success

/-- Safety follows by goal reflection on covered histories. Service additionally
requires successful witnesses for every required concrete context. -/
theorem solves_of_transport
    {rel : I → E → History S A O → J → F → History U B W → Prop}
    (cover : Covers (C.task.claim a) (L.task.claim b) rel)
    (reflect : ∀ i e h j f k, rel i e h j f k →
      (L.task.claim b).goal j f k → (C.task.claim a).goal i e h)
    (supply : ServiceCoverage C L a b) (solved : L.Solves b) : C.Solves a := by
  obtain ⟨safe, served⟩ := (L.solves_iff b).mp solved
  exact (C.solves_iff a).mpr ⟨transport_safe cover reflect safe, transport_service supply served⟩

end TaskTransport
end Harmonia.Verification
