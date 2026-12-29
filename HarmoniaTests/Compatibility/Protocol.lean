import Harmonia.Distributed.Protocol

open Harmonia.Distributed

universe u

example {M D V L P C K : Type u} (p : Protocol M D V L P C K) :
    M → D → V → Input M L P C K → D → V → List (Outgoing M L P) → Prop :=
  p.react
