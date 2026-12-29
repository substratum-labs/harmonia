import Harmonia.CS.Execution.Finite

/-! Local commutation of fully observed moves in a relational transition system. -/

namespace Harmonia.CS

variable {S A O : Type}

/-- A move records both the requested action and its particular reply. -/
abbrev Move (A O : Type) := A × O

def Move.Enabled (T : TransitionSystem S A O) (s : S) (x : Move A O) : Prop :=
  ∃ t, T.step s x.1 x.2 t

/-- Both moves are enabled at the source and each remains possible after the other.
The relation compares the two outcomes, allowing different representations of state.
A square witnesses particular paths, without requiring determinism. -/
inductive CommutingSquare (T : TransitionSystem S A O) (R : S → S → Prop)
    (s : S) (x y : Move A O) (xy yx : S) : Prop where
  | intro (sx sy : S)
      (left : T.step s x.1 x.2 sx) (right : T.step s y.1 y.2 sy)
      (afterLeft : T.step sx y.1 y.2 xy) (afterRight : T.step sy x.1 x.2 yx)
      (related : R xy yx)

variable {T : TransitionSystem S A O} {R : S → S → Prop}
    {s xy yx t : S} {x y : Move A O}

theorem CommutingSquare.enabled (sq : CommutingSquare T R s x y xy yx) :
    Move.Enabled T s x ∧ Move.Enabled T s y := by
  cases sq with
  | intro _ _ a b _ _ _ => exact ⟨⟨_, a⟩, ⟨_, b⟩⟩

/-- A residual map translates each subsequent action and reply across related states. -/
def Transports (T : TransitionSystem S A O) (R : S → S → Prop)
    (ρ : Move A O → Move A O) : Prop :=
  ∀ ⦃s u : S⦄ ⦃m : Move A O⦄ ⦃t : S⦄, R s u → T.step s m.1 m.2 t →
    ∃ v, T.step u (ρ m).1 (ρ m).2 v ∧ R t v

theorem Transports.execution {ρ : Move A O → Move A O} (lift : Transports T R ρ)
    {u : S} {xs} (rel : R s u) (run : Execution T s xs t) :
    ∃ v, Execution T u (xs.map ρ) v ∧ R t v := by
  induction run generalizing u with
  | nil => exact ⟨_, .nil, rel⟩
  | @cons s a o m _ _ edge _ ih =>
    obtain ⟨v, step, post⟩ := lift (m := (a, o)) rel edge
    obtain ⟨w, tail, final⟩ := ih post
    exact ⟨w, .cons step tail, final⟩

/-- Swap the first two moves and replay the residual suffix from the other corner. -/
theorem CommutingSquare.swapSuffix (sq : CommutingSquare T R s x y xy yx)
    (ρ : Move A O → Move A O) (lift : Transports T R ρ)
    {xs} (tail : Execution T xy xs t) :
    ∃ v, Execution T s (y :: x :: xs.map ρ) v ∧ R t v := by
  cases sq with
  | intro _ _ _ b _ a rel =>
    obtain ⟨v, run, post⟩ := lift.execution rel tail
    exact ⟨v, .cons b (.cons a run), post⟩

/-- The listing x, y, z respects every precedence constraint between distinct positions. -/
def ExtendsOrder {E : Type} (r : E → E → Prop) (x y z : E) : Prop :=
  ¬ r y x ∧ ¬ r z x ∧ ¬ r z y

/-- Disjunctive enabling cannot be expressed by a single precedence relation.
Accepting all four orders where c follows a or b also admits both orders starting with c. -/
theorem noSingleOrder {E : Type} (r : E → E → Prop) {a b c : E}
    (abc : ExtendsOrder r a b c) (acb : ExtendsOrder r a c b)
    (bac : ExtendsOrder r b a c) (bca : ExtendsOrder r b c a) :
    ExtendsOrder r c a b ∧ ExtendsOrder r c b a :=
  ⟨⟨bca.2.2, acb.2.2, abc.1⟩, ⟨acb.2.2, bca.2.2, bac.1⟩⟩

end Harmonia.CS
