import Harmonia.Distributed.Algorithms.FloodSet
import Harmonia.Distributed.Semantics.Rounds
import Harmonia.CS.Respects

namespace Harmonia.Models.FloodSet.Three

open Distributed.Core

def input (i : Fin 3) : Nat := if i = 2 then 0 else 1
def start := initial input

/-- Grouping requires the two surviving receivers to see the same send from node two. -/
def protocol (grouped : Bool) (b : Nat) :=
  rounds input b (fun m => grouped = true → m 2 0 = m 2 1)

def model (grouped : Bool) (b : Nat) := (protocol grouped b).system

def crash : Crash 3 := fun i => decide (i = 2)

def first (x y : Bool) : Action 3 :=
  (crash, fun i j => if i = 2 then if j = 0 then x else if j = 1 then y else false else true)

def later : Action 3 := (fun _ => false, fun i _ => decide (i ≠ 2))

def after (x y : Bool) := (protocol false 1).next start (first x y)

def schedule (x y : Bool) : Nat → Action 3
  | 0 => first x y
  | _ + 1 => later

/-- Only active nodes decide at the specified deadline. -/
def verdict (r : Nat) (x y : Bool) :=
  decision (singleton 0) ((protocol false 1).run start (schedule x y) r)

theorem first_legal (x y : Bool) :
    (model false 1).step start (first x y) () (after x y) := by
  refine ⟨⟨⟨?_, fun h => Bool.noConfusion h⟩, fun _ _ => trivial⟩, rfl⟩
  cases x <;> cases y <;> decide

theorem grouped_equal {x y : Bool} {t : State 3 Nat}
    (h : (model true 1).step start (first x y) () t) : x = y :=
  h.1.1.2 rfl

theorem grouped_legal (x : Bool) :
    (model true 1).step start (first x x) () (after x x) :=
  ⟨⟨⟨(first_legal x x).1.1.1, fun _ => rfl⟩, fun _ _ => trivial⟩, rfl⟩

theorem second_legal (x y : Bool) :
    (model false 1).step (after x y) later ()
      ((protocol false 1).run start (schedule x y) 2) := by
  refine ⟨⟨⟨?_, fun h => Bool.noConfusion h⟩, fun _ _ => trivial⟩, rfl⟩
  cases x <;> cases y <;> decide

theorem early_iff (x y : Bool) :
    verdict 1 x y 0 ≠ verdict 1 x y 1 ↔ x ≠ y := by
  cases x <;> cases y <;> decide

theorem repaired (x y : Bool) : verdict 2 x y 0 = verdict 2 x y 1 := by
  cases x <;> cases y <;> decide

/-- The only delivery bits relevant to the surviving views are the two crash sends. -/
theorem classify {g : Bool} {m : Mask (Fin 3)} {t : State 3 Nat}
    (h : (model g 1).step start (crash, m) () t) :
    t = after (m 2 0) (m 2 1) := by
  have a (j : Fin 3) : m 0 j = true := (h.1.1.1.2 0).2 rfl j
  have b (j : Fin 3) : m 1 j = true := (h.1.1.1.2 1).2 rfl j
  rw [h.2]
  funext j
  have split : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases split with rfl | rfl | rfl
  · apply congrArg (receive 0 (start 0) crash)
    funext i
    have split : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases split with rfl | rfl | rfl <;> simp [a, b, first, protocol, rounds]
  · apply congrArg (receive 1 (start 1) crash)
    funext i
    have split : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases split with rfl | rfl | rfl <;> simp [a, b, first, protocol, rounds]
  · rfl

/-- Every receiver has identical possible local successors under both policies. -/
theorem same_local (j : Fin 3) (v : Cell Nat) :
    (protocol true 1).Local start crash j v ↔ (protocol false 1).Local start crash j v := by
  constructor
  · rintro ⟨m, ⟨⟨ok, _⟩, edges⟩, eq⟩
    exact ⟨m, ⟨⟨ok, fun h => Bool.noConfusion h⟩, edges⟩, eq⟩
  · rintro ⟨m, ok, rfl⟩
    have eq := classify (g := false) (m := m)
      (t := (protocol false 1).next start (crash, m)) ⟨ok, rfl⟩
    rw [eq]
    have split : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases split with rfl | rfl | rfl
    · exact (protocol true 1).project (grouped_legal (m 2 0)) 0
    · exact (protocol true 1).project (grouped_legal (m 2 1)) 1
    · exact (protocol true 1).project (grouped_legal false) 2

/-- For these inputs and the crash of node two, the survivors agree for
every legal first mask exactly under grouped delivery. -/
theorem first_agreement_iff (g : Bool) :
    (∀ m t, (model g 1).step start (crash, m) () t →
      decision (singleton 0) t 0 = decision (singleton 0) t 1) ↔ g = true := by
  constructor
  · intro agree
    cases g with
    | true => rfl
    | false => exact False.elim ((early_iff true false).mpr (by decide)
        (agree _ _ (first_legal true false)))
  · rintro rfl m t step
    have diag : m 2 0 = m 2 1 := step.1.1.2 rfl
    rw [classify step, diag]
    cases m 2 1 <;> decide

/-- No common grouped mask realizes the asymmetric successor. -/
theorem no_grouped_replay :
    ¬ ∃ m, (model true 1).step start (crash, m) () (after true false) := by
  rintro ⟨m, h⟩
  exact (early_iff true false).mpr (by decide) ((first_agreement_iff true).mpr rfl m _ h)

/-- Every coordinate has a grouped witness, but they cannot share a mask. -/
theorem asymmetric :
    (∀ j, Joint.Local ((protocol true 1).successors start crash) j (after true false j)) ∧
    ¬ (protocol true 1).successors start crash (after true false) :=
  ⟨fun j => ((protocol true 1).local_iff _ _ _ _).mpr
    ((same_local j _).mpr ((protocol false 1).project (first_legal true false) j)),
   fun h => no_grouped_replay (((protocol true 1).successors_iff_step _ _ _).mp h)⟩

/-- Node two retains its list on stopping. Actual answers agree on equal
lists, but the list alone cannot predict abstention. -/
theorem stopped_observer :
    Distributed.Information.Agrees
      (Distributed.Information.SameView (fun s : State 3 Nat => (s 2).view) Eq)
      (fun s v => decision (singleton 0) s 2 = some v) ∧
    ¬ Composition.Respects
      (Distributed.Information.SameView (fun s : State 3 Nat => (s 2).view) Eq)
      (fun s => decision (singleton 0) s 2) := by
  constructor
  · intro s t a b same ha hb
    unfold decision at ha hb
    split at ha <;> try contradiction
    split at hb <;> try contradiction
    exact Option.some.inj (ha.symm.trans ((congrArg (fun xs => some (singleton 0 xs)) same).trans hb))
  · intro respects
    exact (by decide : (some 0 : Option Nat) ≠ none) (respects (x := start) (y := after true false) rfl)

/-- A reachable first step with two actual, distinct decisions. -/
theorem disagreement :
    (model false 1).init start ∧
    (model false 1).step start (first true false) () (after true false) ∧
    decision (singleton 0) (after true false) 0 = some 0 ∧
    decision (singleton 0) (after true false) 1 = some 1 :=
  ⟨rfl, first_legal true false, by decide, by decide⟩

/-- The event uses the actual first-round decisions in each draw. -/
def disagree (p : Bool × Bool) : Bool := verdict 1 p.1 p.2 0 != verdict 1 p.1 p.2 1

end Harmonia.Models.FloodSet.Three
