import Harmonia.Distributed.Models.RequestResponse

open Harmonia.Models.RequestResponse

variable {S V Q E R : Type} (c : Contract S V Q E R) (s t : S) (q : Q) (r : R)

example (source : S) (same : c.view source = c.view s)
    (permitted : c.permit (c.view source) q) (stored : c.store s q r t) :
    (compose c).step s (.worker q) r t :=
  ⟨Eq.mp (congrFun (permission_respects c (x := source) (y := s) same) q) permitted, stored⟩

example (blocked : ¬ c.permit (c.view s) q) : ¬ (compose c).step s (.worker q) r t :=
  fun step => blocked step.1

example (e : E) : (compose c).step s (.environment e) r t ↔ c.external s e r t :=
  Iff.rfl
