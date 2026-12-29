namespace Harmonia.Models.RequestResponse

/-- Token equality need only distinguish grants that can meet at a check. -/
def Separates {G T : Type} (meet : G → G → Prop) (token : G → T) :=
  ∀ g h, meet g h → g ≠ h → token g ≠ token h

theorem grant_eq_of_token {G T : Type} [DecidableEq G] {meet : G → G → Prop}
    {token : G → T} (safe : Separates meet token) {g h : G}
    (possible : meet g h) (same : token g = token h) : g = h := by
  by_cases eq : g = h
  · exact eq
  · exact False.elim (safe g h possible eq same)

end Harmonia.Models.RequestResponse
