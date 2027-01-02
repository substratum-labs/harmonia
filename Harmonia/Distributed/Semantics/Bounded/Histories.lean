import Harmonia.Distributed.Semantics.Bounded

/- The observable outcomes must cover the full image of admitted histories.
   Challenge coverage alone cannot detect a missing terminal outcome. -/
namespace Harmonia.Distributed.Semantics.Bounded.Histories
open Harmonia.Models Harmonia.CS Harmonia.Distributed.Semantics.Bounded

variable {I E D S A O V : Type} {M : Model I E D S A O}
variable (t : Spec I V) (p : FiniteTask I E S A O V)

/-- Keep the history assumption and observation, replace the acceptance
predicate by safety and due, and require a history for every allowed pair. -/
def strict : FiniteProblem M V where
  task := { p with accepts := fun i _ => ok t i }

def image : Reading (Candidate M) (I × E) I V where
  index := Prod.fst
  game := ⟨fun x => M.allowed x.1 x.2, fun c x v =>
    ∃ h, (p.claim c).Admits x.1 x.2 h ∧ p.obs x.1 x.2 h = v⟩

theorem bridge (c : Candidate M) :
    Pass t (image p) c ↔
    Covered t (image (M := M) p) ∧ (strict t p).Solves c := by
  rw [FiniteProblem.solves_iff]
  constructor
  · intro pass
    refine ⟨pass.1, ?_, ?_⟩
    · intro i e h adm
      exact (pass.2 (i,e) adm.1).2 _ ⟨h,adm,rfl⟩
    · intro i e allowed _
      obtain ⟨_,h,adm,_⟩ := (pass.2 (i,e) allowed).1
      exact ⟨h,adm,trivial⟩
  · rintro ⟨cov,all,live⟩
    refine ⟨cov,?_⟩
    rintro ⟨i,e⟩ allowed
    obtain ⟨h,adm,_⟩ := live i e allowed trivial
    refine ⟨⟨_,h,adm,rfl⟩,?_⟩
    rintro _ ⟨k,valid,rfl⟩
    exact all i e k valid

/-- Different representation, same challenges. Only observations matter.
    Neither direction requires recovering hidden states from a report. -/
theorem replace (c : Candidate M) (r : Reading (Candidate M) (I × E) I V)
    (dom : ∀ z, r.game.required z ↔ M.allowed z.1 z.2)
    (idx : ∀ z, r.game.required z → r.index z = z.1)
    (results : ∀ z, r.game.required z → ∀ v,
      r.game.result c z v ↔ (image p).game.result c z v) :
    Pass t r c ↔ Pass t (image p) c := by
  have coverage : Covered t r ↔ Covered t (image (M := M) p) := by
    apply and_congr_right'
    apply forall_congr'
    intro i
    apply iff_congr Iff.rfl
    constructor
    · rintro ⟨z,h,e⟩
      exact ⟨z,(dom z).mp h,(idx z h).symm.trans e⟩
    · rintro ⟨z,h,e⟩
      exact ⟨z,(dom z).mpr h,(idx z ((dom z).mpr h)).trans e⟩
  constructor
  · intro a
    refine ⟨coverage.mp a.1,fun z hz => ?_⟩
    have req := (dom z).mpr hz
    obtain ⟨⟨v,h⟩,safe⟩ := a.2 z req
    refine ⟨⟨v,(results z req v).mp h⟩,fun w hw => ?_⟩
    have hit := safe w ((results z req w).mpr hw)
    rw [idx z req] at hit
    exact hit
  · intro a
    refine ⟨coverage.mpr a.1,fun z hz => ?_⟩
    obtain ⟨⟨v,h⟩,safe⟩ := a.2 z ((dom z).mp hz)
    refine ⟨⟨v,(results z hz v).mpr h⟩,fun w hw => ?_⟩
    rw [idx z hz]
    exact safe w ((results z hz w).mp hw)
end Harmonia.Distributed.Semantics.Bounded.Histories
