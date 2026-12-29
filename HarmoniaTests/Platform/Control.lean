import Harmonia.CS.Control

namespace HarmoniaTests.Platform.Control

open Harmonia.CS Harmonia.Composition Harmonia.Distributed.Information

universe u v w

variable {W : Type u} {V : Type v} {D : Type w} {view : W → V} {legal : W → D → Prop}

example (σ : Strategy view legal) : Respects (SameView view Eq) (σ.choose ∘ view) :=
  σ.respects

example (σ : Strategy view legal) (x : W) :
    Knows (SameView view Eq) (fun y => legal y (σ.choose (view x))) x :=
  σ.knows_legal x

example {X : Type} (σ : Strategy view legal) (possible : X → Prop) (plays : X → W → D → Prop) :
    Agrees (SameView view Eq) (fun x d => ∃ o, σ.Outcome possible plays o ∧ plays o x d) :=
  σ.agrees possible plays

-- Each world has a legal move, but no single move is legal at this view.
example : ¬ Nonempty (Strategy (fun _ : Bool => ()) Eq) := by
  rintro ⟨σ⟩
  exact Bool.noConfusion ((σ.legal false).trans (σ.legal true).symm)

def keep : Strategy (fun _ : Unit => ()) (fun _ b => b = true) :=
  ⟨fun _ => true, fun _ => rfl⟩

-- Only the first bit is controlled. The environment may return either reply.
def plays (out : Bool × Bool) (_ : Unit) (a : Bool) := out.1 = a

example (reply : Bool) : keep.Outcome (fun _ => True) plays (true, reply) :=
  ⟨trivial, fun _ _ h => h.symm⟩

example (reply : Bool) : ¬ keep.Outcome (fun _ => True) plays (false, reply) :=
  fun h => Bool.noConfusion (h.2 () false rfl)

example : ¬ keep.Outcome (fun out => out.2 = true) plays (true, false) :=
  fun h => Bool.noConfusion h.1

end HarmoniaTests.Platform.Control
