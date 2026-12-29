import Harmonia.CS.Specification
import Harmonia.CS.Solvability

/-!
# Satisfaction and refinement

A concrete object refines an abstract one when it preserves every satisfied test.
Universal and existential tests induce opposite inclusions on behavior sets.
-/
namespace Harmonia.CS.Satisfaction

universe u v w z
abbrev Sat (X : Type u) (F : Type v) := X → F → Prop

variable {X : Type u} {F : Type v} {Y : Type w} {G : Type z}

/-- Every test passed by the abstract object is passed by the concrete one. -/
def Refines (sat : Sat X F) (c a : X) : Prop :=
  ∀ q, sat a q → sat c q

def Entails (sat : Sat X F) (p q : F) : Prop :=
  ∀ x, sat x p → sat x q

theorem refl (s : Sat X F) (x : X) : Refines s x x := fun _ h => h

theorem trans {s : Sat X F} {x y z : X} (a : Refines s x y) (b : Refines s y z) :
    Refines s x z := fun q h => a q (b q h)

def Theory (sat : Sat X F) (objects : X → Prop) (q : F) :=
  ∀ x, objects x → sat x q

def ModelsOf (sat : Sat X F) (specs : F → Prop) (x : X) :=
  ∀ q, specs q → sat x q

theorem models_theory (sat : Sat X F) (B : X → Prop) (P : F → Prop) :
    (∀ x, B x → ModelsOf sat P x) ↔ (∀ q, P q → Theory sat B q) :=
  ⟨fun h q hq x hx => h x hx q hq, fun h x hx q hq => h q hq x hx⟩

theorem restrict {s : Sat X F} (tr : G → F) {c a : X} (h : Refines s c a) :
    Refines (fun x q => s x (tr q)) c a := fun q => h (tr q)

/-- Allowing all predicates on implementations distinguishes even their identities. -/
theorem unrestricted (c a : X) :
    Refines (fun x (p : X → Prop) => p x) c a ↔ c = a :=
  ⟨fun h => h (fun x => x = a) rfl, fun e _ h => e.symm ▸ h⟩

def Must (b p : X → Prop) := ∀ x, b x → p x

def May (b p : X → Prop) := ∃ x, b x ∧ p x

theorem must_ref (c a : X → Prop) : Refines Must c a ↔ ∀ x, c x → a x :=
  ⟨fun h => h a (fun _ ha => ha), fun sub _ h x hx => h x (sub x hx)⟩

theorem may_ref (c a : X → Prop) : Refines May c a ↔ ∀ x, a x → c x := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := h (fun y => y = x) ⟨x, hx, rfl⟩
    exact hy
  · rintro sub p ⟨x, hx, hp⟩
    exact ⟨x, sub x hx, hp⟩

theorem both_ref (c a : X → Prop) :
    (Refines Must c a ∧ Refines May c a) ↔ ∀ x, c x ↔ a x := by
  rw [must_ref, may_ref]
  exact ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

open Harmonia.Models

theorem must_obs (b : X → Prop) (view : X → Y) (q : Y → Prop) :
    Must (Observation.Possible b view) q ↔ Must b (q ∘ view) := by
  constructor
  · exact fun h x hx => h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

theorem may_obs (b : X → Prop) (view : X → Y) (q : Y → Prop) :
    May (Observation.Possible b view) q ↔ May b (q ∘ view) := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, ok⟩
    exact ⟨x, hx, ok⟩
  · rintro ⟨x, hx, ok⟩
    exact ⟨_, ⟨x, hx, rfl⟩, ok⟩

theorem view_ref (c a : X → Prop) (view : X → Y) :
    Refines (fun b q => Must b (q ∘ view)) c a ↔
      ∀ y, Observation.Possible c view y → Observation.Possible a view y := by
  rw [← must_ref]
  exact ⟨fun h q ha => (must_obs c view q).mpr (h q ((must_obs a view q).mp ha)),
    fun h q ha => (must_obs c view q).mp (h q ((must_obs a view q).mpr ha))⟩

section Task

variable {I E D S A O : Type} {M : Model I E D S A O} {V : Type u}

/-- Keep the very same algorithm across all inputs and environments. -/
theorem task_iff (p : FiniteProblem M V) (a : Candidate M) :
    p.Solves a ↔ ∀ i e, M.allowed i e →
      Must ((p.task.claim a).Admits i e) ((p.task.claim a).goal i e) ∧
      (p.useful i e → May ((p.task.claim a).Admits i e) (p.success i e)) := by
  rw [p.solves_iff]
  constructor
  · rintro ⟨safe, serve⟩ i e allowed
    exact ⟨safe i e, serve i e allowed⟩
  · intro h
    exact ⟨fun i e k ok => (h i e ok.1).1 k ok, fun i e ok => (h i e ok).2⟩
end Task

end Harmonia.CS.Satisfaction
