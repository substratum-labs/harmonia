import Harmonia.Distributed

open Harmonia.Distributed

example {α : Type} (s : α → Prop) : Grow.join s s = s := Grow.join_idem s

example {M L P : Type} (m : M) (outs : List (Outgoing M L P)) :
    List (Transmission M L P) :=
  allocate m 0 outs
