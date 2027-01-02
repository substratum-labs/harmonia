import Init

/- A binary split at fixed background. Keys are deterministic on each record.
   Neither side is assumed live, finite, decidable or able to see the other. -/
namespace Harmonia.CS.Keyed
universe u v w z
variable {X : Type u} {Y : Type v} {K : Type w} {Z : Type z}
variable (R : X → Y → Prop) (l : X → K) (r : Y → K)

/-- Both records must be supported, even on an empty relation. -/
def Rebuild (x : X) (y : Y) :=
  (∃ b, R x b) ∧ (∃ a, R a y) ∧ l x = r y

/-- Equality of tags reconstructs precisely the legal combinations on support. -/
def Exact : Prop := ∀ x y, R x y ↔ Rebuild R l r x y

/-- Sound labels and closure under a single equal-key splice are necessary
    and sufficient, including empty projections. -/
theorem criterion : Exact R l r ↔
    (∀ x y, R x y → l x = r y) ∧
    (∀ x b a y, R x b → R a y → l x = r y → R x y) := by
  constructor
  · intro h
    exact ⟨fun x y xy => ((h x y).mp xy).2.2,
      fun x b a y xb ay eq => (h x y).mpr ⟨⟨b,xb⟩,⟨a,ay⟩,eq⟩⟩
  · rintro ⟨labels,splice⟩ x y
    exact ⟨fun xy => ⟨⟨y,xy⟩,⟨x,xy⟩,labels x y xy⟩,
      fun ⟨⟨b,xb⟩,⟨a,ay⟩,eq⟩ => splice x b a y xb ay eq⟩

theorem factor (L : X → Prop) (M : Y → Prop)
    (eq : ∀ x y, R x y ↔ L x ∧ M y ∧ l x = r y) : Exact R l r := by
  apply (criterion R l r).mpr
  exact ⟨fun x y xy => ((eq x y).mp xy).2.2,
    fun x b a y xb ay e => (eq x y).mpr
      ⟨((eq x b).mp xb).1,((eq a y).mp ay).2.1,e⟩⟩

end Harmonia.CS.Keyed
