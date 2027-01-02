import Harmonia.Distributed.Semantics.Bounded.Laws
import Harmonia.Distributed.Algorithms.FloodSet.Keyed
import Harmonia.Models.Cases.FloodSet.Solvability

namespace Harmonia.Models.FloodSet.Three.Bounded
open Harmonia.Models Harmonia.Models.FloodSet Harmonia.Models.FloodSet.Three Harmonia.Distributed.Semantics.Bounded

abbrev Report := Option Nat × Option Nat
abbrev Rule := List Nat → Nat
abbrev M := Mask (Fin 3)

/-- Unit denotes the fixed instance, not the system of all inputs. -/
def spec : Spec Unit Report where
  domain _ := True
  safe _ z := z.1 = z.2
  due _ z := ∃ i : Fin 3, z.1 = some (input i) ∧ z.2 = some (input i)

def observe (a : Rule) (s : State 3 Nat) : Report := (decision a s 0, decision a s 1)
def reading (g : Bool) : Reading Rule M Unit Report where
  index _ := ()
  game := ⟨(protocol g 1).Legal start crash,fun a m z =>
    ∃ t, (model g 1).step start (crash,m) () t ∧ observe a t = z⟩

theorem covered (g : Bool) : Covered spec (reading g) := by
  refine ⟨⟨(),trivial⟩,fun _ => ⟨fun _ => ?_,fun _ => trivial⟩⟩
  cases g
  · exact ⟨_,(first_legal true false).1,rfl⟩
  · exact ⟨_,(grouped_legal true).1,rfl⟩

theorem enabled (g : Bool) (a : Rule) : live (reading g) a :=
  fun m h => ⟨_,(protocol g 1).next start (crash,m),⟨h,rfl⟩,rfl⟩

/-- The task at every allowed mask checks precisely the terminal reports
    of the public round relation. No scheduler is selected by the rule. -/
theorem step_iff (g : Bool) (a : Rule) :
    Pass spec (reading g) a ↔
      ∀ m t, (model g 1).step start (crash,m) () t → ok spec () (observe a t) := by
  constructor
  · exact fun h m t step => (h.2 m step.1).2 _ ⟨t,step,rfl⟩
  · intro all
    refine ⟨covered g,fun m hm => ⟨enabled g a m hm,?_⟩⟩
    rintro _ ⟨t,step,rfl⟩
    exact all _ _ step

theorem joint_iff (g : Bool) (a : Rule) :
    Pass spec (reading g) a ↔
      ∀ t, (protocol g 1).successors start crash t → ok spec () (observe a t) := by
  rw [step_iff]
  constructor
  · intro h t mem
    obtain ⟨m,step⟩ := ((protocol g 1).successors_iff_step _ _ _).mp mem
    exact h m t step
  · exact fun h m t step => h t (((protocol g 1).successors_iff_step _ _ _).mpr ⟨m,step⟩)

open Harmonia.Models.FloodSet.Three.Keyed

def bits (m : M) := (m 2 0,m 2 1)
def reduced (g : Bool) : Reading Rule (Bool × Bool) Unit Report :=
  ⟨⟨fun b => BitPair g b.1 b.2,fun a b z => observe a (after b.1 b.2) = z⟩,fun _ => ()⟩

theorem legal_bits (g : Bool) (m : M) (h : (reading g).game.required m) :
    (reduced g).game.required (bits m) := by
  cases g
  · exact ⟨_,first_legal _ _⟩
  · have e : m 2 0 = m 2 1 := h.1.2 rfl
    change BitPair true (m 2 0) (m 2 1)
    rw [← e]
    exact ⟨_,grouped_legal _⟩

theorem lifts (g : Bool) (b : Bool × Bool) (h : (reduced g).game.required b) :
    ∃ m, (reading g).game.required m ∧ bits m = b := by
  obtain ⟨t,step⟩ := h
  exact ⟨(first b.1 b.2).2,step.1,rfl⟩

theorem reports (g : Bool) (a : Rule) (m : M) (h : (reading g).game.required m)
    (z : Report) :
    (reading g).game.result a m z ↔ (reduced g).game.result a (bits m) z := by
  constructor
  · rintro ⟨t,step,rfl⟩
    rw [classify step]
    rfl
  · intro eq
    let t := (protocol g 1).next start (crash,m)
    have step : (model g 1).step start (crash,m) () t := ⟨h,rfl⟩
    exact ⟨t,step,by rw [classify step]; exact eq⟩

/-- All local decision rules are transported unchanged. A rule reading
    the entire mask is outside the quantified candidate type. -/
theorem lossless (g : Bool) (a : Rule) :
    Pass spec (reduced g) a ↔ Pass spec (reading g) a :=
  transfer spec (reduced g) (reading g) id bits (covered g)
    (legal_bits g) (lifts g) (fun _ _ => rfl) (reports g) a

def dueAt (d : Nat) := {deadlineDecision with deadline := d}

/-- Projection to two replies preserves the public contract at the declared
    deadline if the exempt third voter actually abstained. -/
theorem projection (d : Nat) (z : Fin 3 → Option Nat) (silent : z 2 = none) :
    (dueAt d).Accepts d z ↔ ok spec () (z 0,z 1) := by
  constructor
  · rintro ⟨valid,agree,_,_,_,done⟩
    obtain ⟨v,hv⟩ := done 0 (show (0 : Fin 3) ≠ 2 by decide)
    obtain ⟨w,hw⟩ := done 1 (show (1 : Fin 3) ≠ 2 by decide)
    obtain ⟨j,_,hj⟩ := valid _ _ hv
    have eq := agree _ _ _ _ hv hw
    subst w
    change input j = v at hj
    subst v
    exact ⟨hv.trans hw.symm,j,hv,hw⟩
  · rintro ⟨_,j,h0,h1⟩
    change z 0 = some (input j) at h0
    change z 1 = some (input j) at h1
    have only (i : Fin 3) (v : Nat) (h : z i = some v) : input j = v := by
      have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases cases3 with rfl|rfl|rfl
      · exact Option.some.inj (h0.symm.trans h)
      · exact Option.some.inj (h1.symm.trans h)
      · rw [silent] at h
        cases h
    refine ⟨fun i v h => ⟨j,trivial,only i v h⟩,
      fun i k v w h g => (only i v h).symm.trans (only k w g),
      fun _ _ _ => trivial,⟨0,show (0 : Fin 3) ≠ 2 by decide⟩,Nat.le_refl _,?_⟩
    intro i hi
    change i ≠ 2 at hi
    have cases2 : i = 0 ∨ i = 1 := by omega
    rcases cases2 with rfl|rfl
    · exact ⟨_,h0⟩
    · exact ⟨_,h1⟩

theorem original (g : Bool) (a : Rule) :
    Pass spec (reduced g) a ↔
      ∀ m t, (model g 1).step start (crash,m) () t →
        (dueAt 1).Accepts 1 (decision a t) := by
  rw [lossless,step_iff]
  apply forall_congr'
  intro m
  apply forall_congr'
  intro t
  apply forall_congr'
  intro step
  have silent : decision a t 2 = none := by
    rw [classify step]
    rfl
  exact (projection 1 _ silent).symm
end Harmonia.Models.FloodSet.Three.Bounded
