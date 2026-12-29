import Harmonia.CS.IOA

open Harmonia.Composition Harmonia.Foundation

universe u v w

variable {S : Type u} {A : Type v} {T : Type w} (L : IOA S A) (R : IOA T A)

example (s : S) (a : A) : Enabled L.system s a ↔ ∃ t, L.step s a t :=
  ⟨fun ⟨_, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨(), t, h⟩⟩

example (c : Compatible L.roles R.roles) (s t : S × T) (w : List A) :
    (L.product R c).Schedule s w t ↔
      (∀ a ∈ w, L.roles a ≠ .absent ∨ R.roles a ≠ .absent) ∧
      L.Schedule s.1 (L.project w) t.1 ∧ R.Schedule s.2 (R.project w) t.2 :=
  IOA.product_schedule_iff L R c s w t

example (f : A → Bool) (v : List A) :
    (L.hide f).Trace v ↔ ∃ w, L.Trace w ∧
      w.filter (fun a => !(f a && L.roles a == .output)) = v :=
  L.hide_trace_iff f v
