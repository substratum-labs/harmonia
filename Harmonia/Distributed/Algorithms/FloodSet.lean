import Harmonia.Distributed.Models.Rounds

namespace Harmonia.Models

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

end FloodSet
end Harmonia.Models
