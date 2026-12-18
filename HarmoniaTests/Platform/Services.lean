import Harmonia.Models.RequestResponse
import Harmonia.Models.Buffered

namespace HarmoniaTests.Platform.Services

open Harmonia Harmonia.Models Harmonia.Distributed

section
open Lease RequestResponse

example (p : Policy) : Foundation.Reachable (service p) late :=
  .step (.step (.init rfl) read_first) handoff

example : Foundation.Reachable (service .strict) ⟨.first, none, true⟩ :=
  .step (.step (.init rfl) read_first) normal_success

example : (service .strict).step late (.worker (.commit .first)) .refused late :=
  late_refusal

example (t : Lease.State) :
    ¬ (service .strict).step late (.worker (.commit .first)) .accepted t := by
  intro h
  have bad : Grant.first = Grant.second := current_of_success h
  cases bad

-- Even the weaker store cannot authorize a request the worker has never read.
example (t : Lease.State) :
    ¬ (service .cached).step start (.worker (.commit .first)) .accepted t := by
  intro h
  have bad : (none : Option Grant) = some .first := h.1
  cases bad

example : Foundation.Reachable (service (.token fun _ => 0)) committed :=
  .step (.step (.step (.init rfl) read_first) handoff) token_reuse

example : ¬ Separates (fun g h => g = Grant.first ∧ h = Grant.second) (fun _ => 0) :=
  fun safe => safe .first .second ⟨rfl, rfl⟩ (by decide) rfl

example {s t : Lease.State} {g : Grant}
    (h : (service (.token fun x => match x with | .first => 0 | .second => 1)).step
      s (.worker (.commit g)) .accepted t) : g = s.current := by
  apply current_of_token_success (meet := fun _ _ => True) _ trivial h
  intro x y _ diff
  cases x <;> cases y <;> simp_all

-- The two requests differ, but the reply and every field of the poststate coincide.
example :
    Request.commit .first ≠ Request.commit .second ∧
    (service .cached).step late (.worker (.commit .first)) .accepted committed ∧
    (service .strict).step ⟨.second, some .second, false⟩
      (.worker (.commit .second)) .accepted committed :=
  ⟨by decide, cached_success, fresh_success⟩

example : ¬ History.Linearizable (spec .strict) ready (race .accepted) := strict_impossible
example : History.Linearizable (spec .strict) ready (race .refused) := refusal_legal
example : History.Linearizable (spec .cached) ready (race .accepted) := cached_legal

end

namespace Delivery

def cfg : Config Unit := ⟨[()], by simp⟩
abbrev Node := Member cfg
def node : Node := ⟨(), List.mem_cons_self⟩
def packet (bit : Bool) : Transmission Node Unit Bool := ⟨0, ⟨node, node, (), bit⟩⟩
def sends : List (Outgoing Node Unit Bool) := [⟨node, (), false⟩]

def protocol : Protocol Node Bool Unit Unit Bool Unit Unit where
  initial _ d _ := d = false
  react _ _ _ i d _ outs := i = .message (packet true).envelope ∧ d = true ∧ outs = sends
  crashReset _ _ := ()
  recover _ := ()

def queue (pool : List (Transmission Node Unit Bool)) : State Node Bool Unit Unit Bool :=
  ⟨fun _ => ⟨false, (), .running⟩, pool, 1⟩

def result : State Node Bool Unit Unit Bool :=
  ⟨setNode (queue []).nodes node ⟨true, (), .running⟩, allocate node 1 sends, 2⟩

theorem reaction : Buffered.Actor protocol ((queue []).nodes node)
    (packet true).envelope sends true () := ⟨rfl, rfl, rfl, rfl⟩

theorem medium (b : Bool) :
    Buffered.Medium [packet b] 1 (packet b) sends result.pending :=
  ⟨[], .refl _, .refl _⟩

example : Step cfg protocol .reliable (queue [packet true]) (.deliver (packet true) sends)
    result :=
  Buffered.reconstruct ⟨_, _, _, _, reaction, medium true, ⟨rfl, rfl⟩, rfl, rfl⟩

example (t : State Node Bool Unit Unit Bool) :
    ¬ Step cfg protocol .reliable (queue []) (.deliver (packet true) sends) t :=
  fun h => Buffered.missing (by simp [queue]) (Buffered.project h)

example : ¬ Buffered.Compatible (packet true).envelope sends (packet false) sends :=
  fun h => Bool.noConfusion (congrArg Envelope.payload h.1)

-- The buffer can take the other packet, but its payload cannot trigger this reaction.
example (t : State Node Bool Unit Unit Bool) :
    ¬ Buffered.Joint cfg protocol .reliable (queue [packet false])
      (.deliver (packet false) sends) t := by
  intro h
  cases Buffered.reconstruct h with
  | deliver _ _ react _ =>
    have bad : Input.message (packet false).envelope =
        (Input.message (packet true).envelope : Input Node Unit Bool Unit Unit) := react.1
    cases bad

example (t : State Node Bool Unit Unit Bool) :
    ¬ Buffered.Joint cfg protocol .reliable (queue [packet true]) (.drop (packet true)) t :=
  fun h => reliable_no_drop (Buffered.reconstruct h)

end Delivery
end HarmoniaTests.Platform.Services

namespace HarmoniaTests.Platform.Services

open Harmonia.Distributed.History

/-- A completed earlier call rules out a replay in reverse order. -/
theorem reverse_excluded {I O : Type} (a b : Op I O) (h : Before a b) :
    ¬ Extends Before [b, a] := by
  intro ord
  have neg : ∀ z ∈ [a], ¬ Before z b := (List.pairwise_cons.mp ord).1
  exact neg a List.mem_cons_self h

end HarmoniaTests.Platform.Services
