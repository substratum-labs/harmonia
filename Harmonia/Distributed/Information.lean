/-!
# Local information and partial decisions

Choose worlds for the claim at hand, for example legal histories pointed at a
process and a time. The relation `R x y` says the observer at `x` considers `y`
possible. Its direction matters. A view induces such a relation without any
assumption about the transition system, scheduling, or replay of actions.

Knowledge ranges over all related worlds. Reflexivity supplies factivity.
Agreement constrains two answers when both exist. It allows an observer to
decide in one world while abstaining in another.
-/

namespace Harmonia.Distributed.Information

universe u v w

variable {W : Type u} {V : Type v} {A : Type w}

/-- Compare worlds through an observer's view. -/
def SameView (view : W → V) (E : V → V → Prop) (x y : W) : Prop :=
  E (view x) (view y)

/-- Finer information leaves fewer possible worlds. -/
def Refines (fine coarse : W → W → Prop) : Prop :=
  ∀ ⦃x y⦄, fine x y → coarse x y

/-- A fact holds throughout the alternatives at the current world. -/
def Knows (R : W → W → Prop) (P : W → Prop) (x : W) : Prop :=
  ∀ y, R x y → P y

/-- Related worlds agree whenever both have decisions. -/
def Agrees (R : W → W → Prop) (D : W → A → Prop) : Prop :=
  ∀ ⦃x y a b⦄, R x y → D x a → D y b → a = b

theorem sameView_equivalence (view : W → V) {E : V → V → Prop} (h : Equivalence E) :
    Equivalence (SameView view E) :=
  ⟨fun x => h.refl (view x), fun e => h.symm e, fun e f => h.trans e f⟩

variable {R fine coarse : W → W → Prop} {P : W → Prop} {x : W}

theorem Knows.factive (refl : ∀ y, R y y) (h : Knows R P x) : P x :=
  h x (refl x)

theorem Refines.knows (h : Refines fine coarse) (k : Knows coarse P x) : Knows fine P x :=
  fun y e => k y (h e)

/-- Every coarse fact survives refinement. The predicates `coarse x` suffice for the converse. -/
theorem refines_iff_knows :
    Refines fine coarse ↔ ∀ (P : W → Prop) (x : W), Knows coarse P x → Knows fine P x :=
  ⟨fun h _ _ => h.knows, fun h x y e => h (coarse x) x (fun _ p => p) y e⟩

variable {D : W → A → Prop}

theorem agrees_iff_knows :
    Agrees R D ↔ ∀ ⦃x a⦄, D x a → Knows R (fun y => ∀ b, D y b → a = b) x :=
  ⟨fun h _ _ d _ e _ d' => h e d d', fun h _ y _ b e d d' => h d y e b d'⟩

/-- A partial decision may implement only a subset of the view rule. -/
theorem agrees_of_view {view : W → V} {E : V → V → Prop} {rule : V → A → Prop}
    (refines : Refines R (SameView view E))
    (sound : ∀ ⦃x a⦄, D x a → rule (view x) a) (unique : Agrees E rule) :
    Agrees R D :=
  fun _ _ _ _ e d d' => unique (refines e) (sound d) (sound d')

/-- A necessary condition is known if the decision persists across alternatives. -/
theorem knows_precondition {Q : A → W → Prop} {a : A}
    (persist : ∀ ⦃x y a⦄, R x y → D x a → D y a)
    (necessary : ∀ ⦃x a⦄, D x a → Q a x) (d : D x a) : Knows R (Q a) x :=
  fun _ e => necessary (persist e d)

end Harmonia.Distributed.Information
