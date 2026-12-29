import Harmonia.Composition

open Harmonia.Composition Harmonia.Foundation

universe u v

example {S : Type u} {A : Type v} (L : IOA S A) : RoleMap A := L.roles
example {S : Type u} {A : Type v} (L : IOA S A) : TransitionSystem S A Unit := L.system
