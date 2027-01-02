import Harmonia.Distributed.Semantics.Bounded.Laws
import Harmonia.Distributed.Semantics.Bounded.Histories

namespace HarmoniaTests.Platform.Bounded.Challenges
open Harmonia.CS Harmonia.CS.Challenges Harmonia.CS.Satisfaction Harmonia.Distributed.Semantics.Bounded
variable {A E I O : Type} (t : Spec I O) (r : Reading A E I O)
/-- Empty task and missing challenges are not winning arguments. -/
theorem empty (a : A) (h : ∀ i, ¬ t.domain i) : ¬ Pass t r a := by
  rintro ⟨⟨⟨i,hi⟩,_⟩,_⟩
  exact h i hi

theorem missing (a : A) (i : I) (hi : t.domain i)
    (lost : ∀ e, r.game.required e → r.index e ≠ i) : ¬ Pass t r a := by
  intro h
  obtain ⟨e,he,eq⟩ := (h.1.2 i).mp hi
  exact lost e he eq

def serve : Spec Unit Bool := ⟨fun _ => True,fun _ _ => True,fun _ b => b = true⟩
def trial (p : Bool → Bool → Prop) : Reading Unit Bool Unit Bool :=
  ⟨⟨fun _ => True,fun _ => p⟩,fun _ => ()⟩

theorem lost_schedule :
    let r := trial (fun e o => e = true ∧ o = true)
    Covered serve r ∧ (∃ o, collect r () () o) ∧
      Must (collect r () ()) (ok serve ()) ∧ ¬ Pass serve r () := by
  refine ⟨⟨⟨(),trivial⟩,fun _ => ⟨fun _ => ⟨true,trivial,rfl⟩,fun _ => trivial⟩⟩,
    ⟨true,true,trivial,rfl,rfl,rfl⟩,?_,?_⟩
  · rintro o ⟨_,_,_,_,ho⟩
    exact ⟨trivial,ho⟩
  · intro h
    obtain ⟨_,bad,_⟩ := (h.2 false trivial).1
    cases bad

theorem refusal : ¬ Pass serve (trial (fun _ o => o = false)) () := by
  intro h
  exact Bool.noConfusion ((h.2 true trivial).2 false rfl).2

theorem mixed :
    May (fun _ : Bool => True) (fun b => b = true) ∧
    ¬ Pass serve (trial (fun _ _ => True)) () := by
  exact ⟨⟨true,trivial,rfl⟩,fun h => Bool.noConfusion ((h.2 true trivial).2 false trivial).2⟩

/- Preserve the original finite problem quantifiers, scoped separately. -/
open Harmonia.Models
theorem finite_scope {J D S L V : Type} {m : Model I J D S L O}
    (p : FiniteProblem m V) (a : Candidate m) :
    (p.InScope ∧ (finite p).Solves (finiteTest p) a) ↔ p.InScope ∧ p.Solves a :=
  and_congr_right fun _ => finite_solves p a
end HarmoniaTests.Platform.Bounded.Challenges
