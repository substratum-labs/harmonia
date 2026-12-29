import Harmonia.Distributed.Semantics.Buffered

open Harmonia.Models.Buffered Harmonia.Distributed

universe u

variable {N D V L P C K : Type u} [DecidableEq N]
  {c : Config N} {p : Protocol (Member c) D V L P C K} {f : FaultProfile}
  {s t : State (Member c) D V L P} {a : Label (Member c) L P C K}

example : Joint c p f s a t ↔ Step c p f s a t := joint_iff_step

example (h : Joint c p f s a t) (none : actorOf a = Option.none) : t.nodes = s.nodes := by
  funext i
  exact h.supported i (by simp [none])
