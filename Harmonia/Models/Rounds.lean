import Harmonia.Composition.Interface
import Harmonia.Distributed.RandomProgress

/-! Synchronous rounds with joint delivery constraints and a stopping broadcast model. -/

namespace Harmonia.Models

open Foundation Composition

/-- Delivery bits are indexed by sender, then receiver. -/
abbrev Mask (I : Type) := I → I → Bool

/-- A round event selects a joint mask. Each receiver sees its own state and
the delivered messages computed from the old snapshot. -/
structure Round (I S E M : Type) where
  initial : (I → S) → Prop
  edge : I → I → Prop
  allowed : (I → S) → E → Mask I → Prop
  send : I → S → M
  update : I → S → E → (I → Option M) → S

namespace Round

variable {I S E M : Type} (R : Round I S E M)

/-- Each delivered occurrence must follow a directed edge. -/
def Legal (s : I → S) (e : E) (m : Mask I) : Prop :=
  R.allowed s e m ∧ ∀ a : Occurrence I I, m a.actor a.action = true → R.edge a.actor a.action

/-- All columns read the same pre-round state. -/
def next (s : I → S) (a : E × Mask I) (j : I) : S :=
  R.update j (s j) a.1 (fun i => if a.2 i j then some (R.send i (s i)) else none)

/-- Retain the full delivery label for checking individual transitions. -/
def system : TransitionSystem (I → S) (E × Mask I) Unit where
  init := R.initial
  step s a _ t := R.Legal s a.1 a.2 ∧ t = R.next s a

/-- A local projection may forget the other receivers' delivery choices. -/
def Local (s : I → S) (e : E) (j : I) (v : S) : Prop :=
  ∃ m, R.Legal s e m ∧ v = R.next s (e, m) j

theorem project {s t : I → S} {e : E} {m : Mask I}
    (h : R.system.step s (e, m) () t) (j : I) : R.Local s e j (t j) :=
  ⟨m, h.1, congrFun h.2 j⟩

/-- Reconstruction requires a single admissible mask for all receivers. -/
theorem step_iff (s t : I → S) (e : E) :
    (∃ m, R.system.step s (e, m) () t) ↔
    ∃ m, R.Legal s e m ∧ ∀ j, t j = R.next s (e, m) j := by
  constructor
  · rintro ⟨m, h, eq⟩
    exact ⟨m, h, congrFun eq⟩
  · rintro ⟨m, h, eq⟩
    exact ⟨m, h, funext eq⟩

/-- Evaluate a supplied schedule for a deadline of r rounds, starting at index zero.
Legality is checked separately by the transition relation. -/
def run (s : I → S) (schedule : Nat → E × Mask I) : Nat → I → S
  | 0 => s
  | r + 1 => R.next (run s schedule r) (schedule r)

end Round

namespace FloodSet

variable {n : Nat} {V : Type}

/-- A stopped node retains its last pre-crash view. -/
structure Cell (V : Type) where
  stopped : Bool
  view : List V
  deriving DecidableEq

abbrev State (n : Nat) (V : Type) := Fin n → Cell V
abbrev Crash (n : Nat) := Fin n → Bool
abbrev Action (n : Nat) := Crash n × Mask (Fin n)

def initial (input : Fin n → V) : State n V := fun i => ⟨false, [input i]⟩

/-- Count cumulative failures, including the newly stopped nodes. -/
def failures (s : State n V) (c : Crash n) : Nat :=
  ((List.finRange n).filter fun i => (s i).stopped || c i).length

/-- Fresh crashes may send to any subset. Previous failures stay silent and
every sender surviving this round broadcasts to all receivers. -/
def Allowed (b : Nat) (s : State n V) (c : Crash n) (m : Mask (Fin n)) : Prop :=
  failures s c ≤ b ∧ ∀ i, (c i = true → (s i).stopped = false) ∧
    (c i = false → ∀ j, m i j = !(s i).stopped)

instance (b : Nat) (s : State n V) (c : Crash n) (m : Mask (Fin n)) :
    Decidable (Allowed b s c m) := by
  unfold Allowed
  infer_instance

/-- Retain the old view first, then collect delivered views in sender order. -/
def receive [DecidableEq V] (i : Fin n) (old : Cell V) (c : Crash n)
    (inbox : Fin n → Option (List V)) : Cell V :=
  if old.stopped || c i then ⟨true, old.view⟩
  else ⟨false, (old.view ++ (List.finRange n).flatMap
    (fun j => (inbox j).getD [])).eraseDups⟩

/-- Additional joint constraints can restrict partial sends independently of the budget. -/
def rounds [DecidableEq V] (input : Fin n → V) (b : Nat)
    (joint : Mask (Fin n) → Prop := fun _ => True) :
    Round (Fin n) (Cell V) (Crash n) (List V) where
  initial s := s = initial input
  edge _ _ := True
  allowed s c m := Allowed b s c m ∧ joint m
  send _ x := x.view
  update := receive

/-- Return the sole distinct value, using the supplied default otherwise. -/
def singleton (d : V) : List V → V
  | [x] => x
  | _ => d

/-- Minimum on nonempty views, with an explicit fallback for empty input. -/
def minimum [Min V] (d : V) : List V → V
  | [] => d
  | x :: xs => xs.foldl min x

/-- Evaluate at the decision deadline. A later crash cannot erase this observation. -/
def decision (rule : List V → V) (s : State n V) (i : Fin n) : Option V :=
  if (s i).stopped then none else some (rule (s i).view)

namespace Three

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

/-- No common grouped mask realizes the asymmetric successor. -/
theorem no_grouped_replay :
    ¬ ∃ m, (model true 1).step start (crash, m) () (after true false) := by
  rintro ⟨m, h⟩
  have eq := classify h
  have diag : m 2 0 = m 2 1 := h.1.1.2 rfl
  rw [diag] at eq
  have bad := (early_iff true false).2 (by decide)
  change decision (singleton 0) (after true false) 0 ≠
    decision (singleton 0) (after true false) 1 at bad
  rw [eq] at bad
  exact bad (by cases m 2 1 <;> decide)

/-- A reachable first step with two actual, distinct decisions. -/
theorem disagreement :
    (model false 1).init start ∧
    (model false 1).step start (first true false) () (after true false) ∧
    decision (singleton 0) (after true false) 0 = some 0 ∧
    decision (singleton 0) (after true false) 1 = some 1 :=
  ⟨rfl, first_legal true false, by decide, by decide⟩

open Distributed.RandomProgress

/-- Illustrative equally weighted draws of the two crash sends. Repetition
gives both experiments the same denominator. -/
def draws (grouped : Bool) : Sample (Bool × Bool) :=
  if grouped then ⟨[(false,false), (false,false), (true,true), (true,true)], by decide⟩
  else ⟨[(false,false), (false,true), (true,false), (true,true)], by decide⟩

/-- The support consists exactly of legal first-round bit pairs. -/
theorem support (g x y : Bool) :
    (x, y) ∈ (draws g).draws ↔ (model g 1).step start (first x y) () (after x y) := by
  cases g
  · exact ⟨fun _ => first_legal x y, fun _ => by cases x <;> cases y <;> decide⟩
  · have diag : (x, y) ∈ (draws true).draws ↔ x = y := by
      cases x <;> cases y <;> decide
    rw [diag]
    exact ⟨fun eq => by subst y; exact grouped_legal x, grouped_equal⟩

theorem marginals (g : Bool) :
    mass (draws g) Prod.fst = (2, 4) ∧ mass (draws g) Prod.snd = (2, 4) := by
  cases g <;> decide

/-- The event uses the actual first-round decisions in each draw. -/
def disagree (p : Bool × Bool) : Bool := verdict 1 p.1 p.2 0 != verdict 1 p.1 p.2 1

theorem disagreement_mass :
    mass (draws true) disagree = (0, 4) ∧ mass (draws false) disagree = (2, 4) := by
  decide

end Three
end FloodSet
end Harmonia.Models
