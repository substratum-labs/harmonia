import Harmonia.Distributed.Properties
import Harmonia.Distributed.Core.Participation

/-! Asynchronous delivery synchronizes a local reaction with a buffer update. -/

namespace Harmonia.Models.Buffered

open Distributed

universe u

variable {M D V L P C K : Type u}

/-- A local reaction receives an envelope, without transport ids or buffer access. -/
def Actor (p : Protocol M D V L P C K) (before : Local D V) (msg : Envelope M L P)
    (outs : List (Outgoing M L P)) (d : D) (v : V) :=
  before.status = .running ∧
    p.react msg.recipient before.durable before.volatile (.message msg) d v outs

/-- Remove exactly one occurrence and publish sends against the remaining pool. -/
def Medium (pool : List (Transmission M L P)) (n : Nat) (e : Transmission M L P)
    (outs : List (Outgoing M L P)) (result : List (Transmission M L P)) :=
  ∃ rest, Take pool e rest ∧ Publish e.envelope.recipient n outs rest result

/-- The selected transmission must carry the input used by the recipient.
The buffer must publish exactly the sends chosen by that reaction. -/
def Compatible (msg : Envelope M L P) (sent : List (Outgoing M L P))
    (e : Transmission M L P) (published : List (Outgoing M L P)) :=
  msg = e.envelope ∧ sent = published

variable {N : Type u} [DecidableEq N]

/-- Delivery is factored into actor and medium witnesses. Scheduled processing
and fault actions retain the underlying protocol and fault profile. -/
def Joint (c : Config N) (p : Protocol (Member c) D V L P C K) (f : FaultProfile)
    (s : State (Member c) D V L P) (a : Label (Member c) L P C K)
    (t : State (Member c) D V L P) : Prop :=
  match a with
  | .deliver e outs =>
    ∃ msg sent d v,
      Actor p (s.nodes msg.recipient) msg sent d v ∧
      Medium s.pending s.next e outs t.pending ∧
      Compatible msg sent e outs ∧
      t.nodes = setNode s.nodes msg.recipient ⟨d,v,.running⟩ ∧
      t.next = s.next + outs.length
  | _ => Step c p f s a t

variable {c : Config N} {p : Protocol (Member c) D V L P C K} {f : FaultProfile}
  {s t : State (Member c) D V L P} {a : Label (Member c) L P C K}
  {e : Transmission (Member c) L P} {outs : List (Outgoing (Member c) L P)}

/-- Project a global delivery to the actual input, reaction and publication. -/
theorem project (h : Step c p f s a t) : Joint c p f s a t := by
  cases a with
  | deliver e outs =>
    cases h with
    | deliver run take react publish =>
      exact ⟨e.envelope, outs, _, _, ⟨run, react⟩, ⟨_, take, publish⟩,
        ⟨rfl, rfl⟩, rfl, rfl⟩
  | _ => exact h

/-- Agreement on input and sends lets the independent moves form one step. -/
theorem reconstruct (h : Joint c p f s a t) : Step c p f s a t := by
  cases a with
  | deliver e outs =>
    obtain ⟨msg, sent, d, v, ⟨run, react⟩, ⟨rest, take, publish⟩,
      ⟨rfl, rfl⟩, nodes, next⟩ := h
    cases t
    dsimp at nodes next
    subst_vars
    exact .deliver run take react publish
  | _ => exact h

theorem joint_iff_step : Joint c p f s a t ↔ Step c p f s a t :=
  ⟨reconstruct, project⟩

/-- Local readiness cannot manufacture an absent transmission. -/
theorem missing (absent : e ∉ s.pending) : ¬ Joint c p f s (.deliver e outs) t := by
  rintro ⟨_, _, _, _, _, ⟨_, take, _⟩, _⟩
  exact absent (take.symm.subset List.mem_cons_self)

/-- A buffer event can only change the local state of its designated actor. -/
theorem Joint.supported (h : Joint c p f s a t) :
    Core.Supported (fun event i => actorOf event = some i) a s.nodes t.nodes :=
  (reconstruct h).frame

end Harmonia.Models.Buffered
