import Harmonia.CS.Observation

namespace Harmonia.Distributed.Core

open CS.Observation

universe u v w

variable {I : Type u}

/-- Feasible tuples, with a possibly different coordinate type for each participant. -/
abbrev Joint (X : I → Type v) := (∀ i, X i) → Prop

namespace Joint

variable {X : I → Type v} {R : Joint X}

/-- A local value extends to at least one feasible tuple. -/
def Local (R : Joint X) (i : I) : X i → Prop :=
  Possible R (fun x => x i)

theorem project {x : ∀ i, X i} (h : R x) (i : I) : R.Local i (x i) :=
  ⟨x, h, rfl⟩

/-- Projections suffice precisely when all combinations of local possibilities are feasible. -/
def Rectangular (R : Joint X) : Prop :=
  ∀ x, (∀ i, R.Local i (x i)) → R x

theorem rectangular_iff :
    R.Rectangular ↔ ∃ p : ∀ i, X i → Prop, ∀ x, R x ↔ ∀ i, p i (x i) := by
  constructor
  · exact fun h => ⟨R.Local, fun x => ⟨project, h x⟩⟩
  · rintro ⟨p, spec⟩ x localValues
    apply (spec x).mpr
    intro i
    obtain ⟨y, hy, eq⟩ := localValues i
    exact eq ▸ (spec y).mp hy i

/-- Projecting observations of a common witness recovers the individual image. -/
theorem local_joint_iff {W : Type w} (P : W → Prop) (view : ∀ i, W → X i)
    (i : I) (v : X i) :
    Local (Possible P (joint view)) i v ↔ Possible P (view i) v := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, eq⟩
    exact ⟨x, hx, eq⟩
  · rintro ⟨x, hx, eq⟩
    exact ⟨joint view x, ⟨x, hx, rfl⟩, eq⟩

end Joint
end Harmonia.Distributed.Core
