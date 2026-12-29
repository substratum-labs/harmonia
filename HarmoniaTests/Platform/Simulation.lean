import Harmonia.CS.Refinement

namespace HarmoniaTests.Platform.Simulation

open Harmonia.Foundation

universe u v w x y z r

example {S : Type u} {A : Type v} {O : Type w} {T : Type x} {B : Type y} {P : Type z}
    {V : Type r} {C : TransitionSystem S A O} {L : TransitionSystem T B P} {R : S → T → Prop}
    {f : O → P} {p : O → Option V} {q : P → Option V} {word : List V}
    (sim : ForwardSimulation C L R f) (coherent : ∀ o, q (f o) = p o)
    (trace : VisibleTrace C p word) : VisibleTrace L q word :=
  (sim.toWeak coherent).visibleTrace_inclusion trace

end HarmoniaTests.Platform.Simulation
