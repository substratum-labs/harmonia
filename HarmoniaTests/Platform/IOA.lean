import Harmonia.Composition.IOA

namespace HarmoniaTests.IOA

open Harmonia.Composition Harmonia.Composition.IOA

inductive Event where
  | send | ack | tick | request | missing
  deriving DecidableEq

open Event

def sender : RoleMap Event
  | send => .output
  | ack | request => .input
  | tick => .internal
  | missing => .absent

def receiver : RoleMap Event
  | send | request => .input
  | ack => .output
  | tick | missing => .absent

/-- Record the local history in reverse chronological order. -/
def recorder (roles : RoleMap Event) : IOA (List Event) Event where
  roles := roles
  init s := s = []
  initial := ⟨[], rfl⟩
  step s a t := roles a ≠ .absent ∧ t = a :: s
  present h := h.1
  inputEnabled s a h := ⟨a :: s, by rw [h]; decide, rfl⟩

abbrev L := recorder sender
abbrev R := recorder receiver

theorem compatible : Compatible L.roles R.roles := by
  intro a
  cases a <;> decide

abbrev pair := product L R compatible

example : ¬ Compatible sender sender := fun h => (h send).1 rfl rfl

example : ¬ Compatible sender (fun _ => .input) := by
  intro h
  cases (h tick).2.1 rfl

example (s : List Event × List Event) : Enabled pair.system s request :=
  let ⟨t, ht⟩ := pair.inputEnabled s request rfl
  ⟨(), t, ht⟩

example : ¬ ∃ M : IOA Unit Event, M.roles request = .input ∧
    ∀ t, ¬ M.step () request t := by
  rintro ⟨M, input, blocked⟩
  obtain ⟨t, step⟩ := M.inputEnabled () request input
  exact blocked t step

example (s t : List Event × List Event) (h : pair.step s tick t) : s.2 = t.2 :=
  h.2.2

example (s t : List Event × List Event) (h : pair.step s send t) :
    t.1 = send :: s.1 ∧ t.2 = send :: s.2 := by
  have left : L.step s.1 send t.1 := h.2.1
  have right : R.step s.2 send t.2 := h.2.2
  exact ⟨left.2, right.2⟩

example (s t : List Event × List Event) : ¬ pair.Schedule s [missing] t := by
  intro h
  have covered := ((product_schedule_iff L R compatible s [missing] t).mp h).1
  exact (covered missing List.mem_cons_self).elim (· rfl) (· rfl)

example : pair.roles send = .output ∧ pair.roles tick = .internal := ⟨rfl, rfl⟩

example : pair.Schedule ([], []) [send, tick, ack] ([ack, tick, send], [ack, send]) := by
  apply (product_schedule_iff L R compatible _ _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> decide
  · exact .cons ⟨by decide, rfl⟩ (.cons ⟨by decide, rfl⟩ (.cons ⟨by decide, rfl⟩ .nil))
  · exact .cons ⟨by decide, rfl⟩ (.cons ⟨by decide, rfl⟩ .nil)

example : (pair.hide (fun _ => true)).external [request, send, tick, ack] = [request] := rfl

/-- Both paths are legal, but private insertions cannot reverse shared events. -/
example : L.Schedule [] [send, ack] [ack, send] ∧
    R.Schedule [] [ack, send] [send, ack] ∧
    ¬ ∃ w, L.project w = [send, ack] ∧ R.project w = [ack, send] := by
  refine ⟨.cons ⟨by decide, rfl⟩ (.cons ⟨by decide, rfl⟩ .nil),
    .cons ⟨by decide, rfl⟩ (.cons ⟨by decide, rfl⟩ .nil), ?_⟩
  rintro ⟨w, hl, hr⟩
  have same : R.project (L.project w) = R.project w := by
    unfold project
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    cases a <;> rfl
  rw [hl, hr] at same
  contradiction

example {S T : Type} {X : IOA S Event} {Y : IOA T Event} (p : Simulation L X)
    (q : Simulation R Y) {v : List Event} (h : pair.Trace v) :
    (product X Y (p.compatible q compatible)).Trace v :=
  (p.product q compatible (p.compatible q compatible)).trace h


end HarmoniaTests.IOA
