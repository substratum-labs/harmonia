import Harmonia.Distributed.Semantics.Bounded

namespace Harmonia.Distributed.Semantics.Bounded
open Harmonia.CS Harmonia.CS.Challenges Harmonia.CS.Satisfaction

variable {A E I O : Type} (t : Spec I O) (r : Reading A E I O)

def live (a : A) := ∀ e, r.game.required e → ∃ o, r.game.result a e o
def collect (a : A) (i : I) (o : O) :=
  ∃ e, r.game.required e ∧ r.index e = i ∧ r.game.result a e o

theorem at_cases (a : A) :
    Pass t r a ↔ Covered t r ∧ live r a ∧
      ∀ i, t.domain i → Must (collect r a i) (ok t i) := by
  constructor
  · rintro ⟨cov,win⟩
    refine ⟨cov,fun e h => (win e h).1,?_⟩
    rintro _ _ o ⟨e,h,rfl,run⟩
    exact (win e h).2 o run
  · rintro ⟨cov,alive,good⟩
    refine ⟨cov,fun e he => ⟨alive e he,fun o run => ?_⟩⟩
    exact good _ ((cov.2 _).mpr ⟨e,he,rfl⟩) o ⟨e,he,rfl,run⟩

/-- A reindexing must cover required challenges, not just the input cases.
    The translation of candidates is chosen independently of e. -/
theorem transfer {B F : Type} (s : Reading B F I O) (map : A → B) (f : F → E)
    (cov : Covered t s)
    (req : ∀ z, s.game.required z → r.game.required (f z))
    (onto : ∀ e, r.game.required e → ∃ z, s.game.required z ∧ f z = e)
    (idx : ∀ z, s.game.required z → s.index z = r.index (f z))
    (exactRun : ∀ a z, s.game.required z → ∀ o,
      s.game.result (map a) z o ↔ r.game.result a (f z) o) (a : A) :
    Pass t r a ↔ Pass t s (map a) := by
  have eq (z) (hz : s.game.required z) :
      test t s z (s.game.result (map a) z) ↔ test t r (f z) (r.game.result a (f z)) := by
    have same := funext (fun o => propext (exactRun a z hz o))
    unfold test
    rw [same,idx z hz]
  constructor
  · exact fun h => ⟨cov,fun z hz => (eq z hz).mpr (h.2 _ (req z hz))⟩
  · rintro ⟨_,h⟩
    refine ⟨⟨cov.1,fun i => ?_⟩,fun e he => ?_⟩
    · rw [cov.2 i]
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨_,req z hz,(idx z hz).symm⟩
      · rintro ⟨e,he,rfl⟩
        obtain ⟨z,hz,rfl⟩ := onto e he
        exact ⟨_,hz,idx z hz⟩
    · obtain ⟨z,hz,rfl⟩ := onto e he
      exact (eq z hz).mp (h z hz)

end Harmonia.Distributed.Semantics.Bounded
