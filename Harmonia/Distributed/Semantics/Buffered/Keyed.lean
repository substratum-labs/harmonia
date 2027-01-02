import Harmonia.CS.Keyed
import Harmonia.Distributed.Semantics.Buffered

namespace Harmonia.Models.Buffered.Keyed

open Harmonia.CS.Keyed Harmonia.Distributed

universe u

/-- A delivered envelope and one proposed actor reaction. -/
structure Offer (M D V L P : Type u) where
  msg : Envelope M L P
  sent : List (Outgoing M L P)
  d : D
  v : V

/-- A transmission and its proposed buffer update. -/
structure Dispatch (M L P : Type u) where
  e : Transmission M L P
  outs : List (Outgoing M L P)
  pool : List (Transmission M L P)
  next : Nat

variable {N M D V L P C K : Type u}
def left (a : Offer M D V L P) := (a.msg,a.sent)
def right (b : Dispatch M L P) := (b.e.envelope,b.outs)

variable [DecidableEq N] {c : Config N}
    (p : Protocol (Member c) D V L P C K)
    (s : State (Member c) D V L P)

/-- Compatibility is checked at one protocol and one fixed pre-state. -/
def LocalPair (a : Offer (Member c) D V L P) (b : Dispatch (Member c) L P) :=
  Actor p (s.nodes a.msg.recipient) a.msg a.sent a.d a.v ∧
  Medium s.pending s.next b.e b.outs b.pool ∧ b.next = s.next + b.outs.length ∧
  Compatible a.msg a.sent b.e b.outs

omit [DecidableEq N] in
theorem delivery : Exact (LocalPair p s) left right := by
  apply factor _ _ _
    (fun a => Actor p (s.nodes a.msg.recipient) a.msg a.sent a.d a.v)
    (fun b => Medium s.pending s.next b.e b.outs b.pool ∧ b.next = s.next + b.outs.length)
  intro a b
  simp only [LocalPair, Compatible, Prod.mk.injEq, left, right, and_assoc]

/-- Reattach the unmodified node frame, the exact label, and the entire post-state.
    No post-state, step truth or medium identifier is placed in the shared key. -/
theorem to_step (f : FaultProfile) (t : State (Member c) D V L P)
    (e : Transmission (Member c) L P) (outs : List (Outgoing (Member c) L P)) :
    Step c p f s (.deliver e outs) t ↔
    ∃ a, Rebuild (LocalPair p s) left right a ⟨e,outs,t.pending,t.next⟩ ∧
      t.nodes = setNode s.nodes a.msg.recipient ⟨a.d,a.v,.running⟩ := by
  rw [← joint_iff_step]
  unfold Harmonia.Models.Buffered.Joint
  constructor
  · rintro ⟨msg,sent,d,v,actor,medium,compat,frame,n⟩
    exact ⟨⟨msg,sent,d,v⟩,(delivery p s _ _).mp ⟨actor,medium,n,compat⟩,frame⟩
  · rintro ⟨a,h,frame⟩
    obtain ⟨actor,medium,n,compat⟩ := (delivery p s _ _).mpr h
    exact ⟨a.msg,a.sent,a.d,a.v,actor,medium,compat,frame,n⟩

end Harmonia.Models.Buffered.Keyed
