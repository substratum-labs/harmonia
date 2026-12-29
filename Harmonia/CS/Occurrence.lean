namespace Harmonia.Composition

universe u v

/-- Label event identities separately from any dependency or conflict relations on them. -/
structure Occurrence (Actor : Type u) (Action : Type v) where
  actor : Actor
  action : Action

end Harmonia.Composition
