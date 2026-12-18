import Harmonia.Composition.Interface

namespace HarmoniaTests.Platform.Interface

open Harmonia.Composition Harmonia.Distributed Harmonia.Distributed.Information
open Harmonia.Foundation

abbrev Message := Envelope Bool Unit Bool

def packet (b : Bool) : Message := ⟨false, true, (), b⟩

def port (node : Bool) : RoleMap Message := fun m =>
  if node = m.sender then .output else if node = m.recipient then .input else .absent

example : Compatible (port false) (port true) := by
  rintro ⟨s, r, l, b⟩
  cases s <;> cases r <;> simp [port]

example : ¬ Compatible (port false) (port false) :=
  fun h => (h (packet true)).1 rfl rfl

example : ¬ Compatible (port true) (fun _ => .internal) := by
  intro h
  have bad : Role.input = .absent := (h (packet false)).2.2 rfl
  cases bad

/-- The same closed step relation allows either bit at both endpoints. -/
def channel : TransitionSystem Bool Message Bool where
  init s := s = true
  step s m o t := s = true ∧ m = packet o ∧ t = false

example (b : Bool) :
    channel.step true (packet b) b false ∧
    LocallyControlled (port false) (packet b) ∧
    ExternallySupplied (port true) (packet b) ∧
    ¬ LocallyControlled (port true) (packet b) :=
  ⟨⟨rfl, rfl, rfl⟩, Or.inl rfl, rfl, by simp [LocallyControlled, port, packet]⟩

example (b : Bool) : Enabled channel true (packet b) ∧ ¬ Enabled channel false (packet b) := by
  refine ⟨⟨b, false, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, h, _⟩
  cases h

def endpoints (m : Message) := (m.sender, m.recipient)

example : Respects (SameView endpoints Eq) (fun m => m.recipient) :=
  respects_view endpoints Prod.snd

example : Respects (SameView (@id Message) Eq) (fun m => m.recipient) :=
  (respects_view endpoints Prod.snd).refine (fun _ _ h => congrArg endpoints h)

example : ¬ ∃ f : Message → Bool, Respects (SameView endpoints Eq) f ∧
    ∀ m, f m = m.payload :=
  no_unseen_bit (x := packet false) (y := packet true) rfl (by decide)

abbrev Send := Transmission Bool Unit Bool

def send (b : Bool) : Send := ⟨0, packet b⟩

example (e : Send) (he : e ∈ allocate false 0 [⟨true, (), true⟩]) :
    (sendOccurrence e).actor ≠ e.envelope.recipient := by
  apply allocate_permitted (edge := fun a b => a ≠ b) _ he
  intro out ho
  simp only [List.mem_singleton] at ho
  subst out
  decide

/-- A permitted reverse edge need never be used by this batch. -/
example : true ≠ false ∧
    ¬ ∃ e : Send, e ∈ allocate false 0 [⟨true, (), true⟩] ∧
      e.envelope.sender = true ∧ e.envelope.recipient = false := by
  refine ⟨by decide, ?_⟩
  rintro ⟨e, he, hs, _⟩
  exact Bool.noConfusion (hs.symm.trans (allocate_sender _ _ _ he))

/-- Alternative contents of one send slot conflict even without causal dependencies. -/
def conflict (e f : Send) := e.tid = f.tid ∧ e.envelope.payload ≠ f.envelope.payload

def precedes (_ _ : Send) : Prop := False

example : ¬ precedes (send false) (send true) ∧ ¬ precedes (send true) (send false) ∧
    conflict (send false) (send true) :=
  ⟨id, id, rfl, by decide⟩

example (out : Outgoing Bool Unit Bool) (e f : Send)
    (he : e ∈ allocate false 0 [out]) (hf : f ∈ allocate false 0 [out]) :
    ¬ conflict e f := by
  simp only [allocate, List.mem_singleton] at he hf
  subst e
  subst f
  exact fun h => h.2 rfl

end HarmoniaTests.Platform.Interface
