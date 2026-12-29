import Harmonia.CS.Respects

namespace Harmonia.CS

open Distributed.Information Composition

universe u v w z

variable {W : Type u} {V : Type v} {D : Type w} {X : Type z}

/-- A world is a decision point. Only its view is supplied to the decision
rule, but legality is checked at every point where the rule must act. -/
structure Strategy (view : W → V) (permitted : W → D → Prop) where
  choose : V → D
  legal : ∀ x, permitted x (choose (view x))

namespace Strategy

variable {view : W → V} {permitted : W → D → Prop} (σ : Strategy view permitted)

theorem respects : Respects (SameView view Eq) (σ.choose ∘ view) :=
  respects_view view σ.choose

/-- The chosen move is legal throughout the current information set. -/
theorem knows_legal (x : W) :
    Knows (SameView view Eq) (fun y => permitted y (σ.choose (view x))) x := by
  intro y same
  have eq : σ.choose (view x) = σ.choose (view y) := σ.respects same
  exact eq.symm ▸ σ.legal y

/-- Restrict possible outcomes by every recorded decision. For finite histories,
`plays h x d` can mark a move at a prefix of `h`. Uncontrolled events and
responses remain subject to the original relation. -/
def Outcome (possible : X → Prop) (plays : X → W → D → Prop) (out : X) : Prop :=
  possible out ∧ ∀ x d, plays out x d → d = σ.choose (view x)

theorem Outcome.legal {σ : Strategy view permitted} {possible : X → Prop}
    {plays : X → W → D → Prop} {out : X} {x : W} {d : D}
    (ok : σ.Outcome possible plays out) (move : plays out x d) : permitted x d :=
  (ok.2 x d move).symm ▸ σ.legal x

/-- Even across different outcomes, recorded moves agree at equal views. -/
theorem agrees (possible : X → Prop) (plays : X → W → D → Prop) :
    Agrees (SameView view Eq) (fun x d => ∃ o, σ.Outcome possible plays o ∧ plays o x d) := by
  rintro x y a b same ⟨_, left, move⟩ ⟨_, right, move'⟩
  exact (left.2 x a move).trans ((σ.respects same).trans (right.2 y b move').symm)

end Strategy
end Harmonia.CS
