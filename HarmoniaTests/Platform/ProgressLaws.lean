import Harmonia.CS.Fairness
import Harmonia.CS.Time
import Harmonia.CS.Probability
import Harmonia.Distributed.FIFORecovery
import Harmonia.Distributed.RandomProgress

namespace HarmoniaTests.Platform.ProgressLaws

open Harmonia.CS.Temporal
open Harmonia.Distributed.FIFO Harmonia.Distributed.FIFO.Progress

variable {α : Type}

def recovered (r : Run α) : Prop :=
  Stable r ∧ RetryFair r ∧ LinkFair r ∧ CommitFair r

example (i : Nat) (p : Packet α) :
    Progress recovered (fun r t => (r.state t).accepted[i]? = some p)
      (fun r t => (r.state t).delivered[i]? = some p) := by
  rintro r ⟨hs, hr, hl, hc⟩ t h
  exact eventual_delivery r hs hr hl hc t i p h

example (x : α) :
    ¬ Progress (fun r : Run α => Stable r ∧ RetryFair r ∧ CommitFair r)
      (fun r t => (r.state t).accepted[0]? = some ⟨0, x⟩)
      (fun r t => (r.state t).delivered[0]? = some ⟨0, x⟩) := by
  intro h
  obtain ⟨r, hs, hr, hc, _, ha, hd⟩ := endless_loss x
  obtain ⟨u, _, hu⟩ := h r ⟨hs, hr, hc⟩ 1 (by simp [ha])
  simp [hd] at hu

example (r : Run α) (hc : CommitFair r) (p : Packet α) :
    WeakFair (fun s : Run α => fun t => Enabled (s.state t) p)
      (fun s t => s.event t = some (.deliver p)) r := by
  intro t h
  obtain ⟨u, le, off | done⟩ := hc t p
  · exact False.elim (off (h u le))
  · exact ⟨u, le, done⟩

example {e a : α → Nat → Prop} {r : α} (h : StrongFair e a r) : WeakFair e a r :=
  h.weak

/-- The first two source positions share the initial target index. -/
private def paused : Clock where
  atTime n := n - 1
  mono := fun h => Nat.sub_le_sub_right h _
  cofinal j := ⟨j + 1, by omega⟩

example {p q : α → Nat → Prop} {fair : α → Prop} (h : Progress fair p q)
    (stable : ∀ r i j, i ≤ j → q r i → q r j) :
    Progress fair (fun r t => p r (t - 1)) (fun r t => q r (t - 1)) := by
  apply h.pullback id (fun _ => paused) (fun _ hr => hr) (fun _ _ _ hp => hp)
  intro r t j _ _ hj
  exact paused.reflectPersistent (stable r) (fun _ hu => hu) t j hj

open Harmonia.CS.Timed

example (x y : Execution α) (n : Nat) (h : x.time n ≤ y.time 0)
    (d : Diverges y) : Diverges (splice x y n h) :=
  splice_diverges x y n h d

example : ¬ Diverges frozen := frozen_zeno.not_diverges

private def ticks : Execution Nat := ⟨id, id, fun h => h⟩

example : Diverges (splice frozen ticks 4 (Nat.le_refl 0)) := by
  apply splice_diverges
  exact fun b => ⟨b + 1, fun _ hi => hi⟩

open Harmonia.CS.Probability

example (p : Scheduler Bool) :
    AlmostSure (uniform [fun _ => false, fun _ => true] (by decide))
      (fun t => act p t 0 = p []) := by
  apply uniform_iff.mpr
  intro t _
  rfl

private def twoTapes : Law := uniform [fun _ => false, fun _ => true] (by decide)

private def bits : System Bool Tape := fun _ t => t

/-- The first two bits agree on support, but a legal tape can disagree. -/
example : AlmostSureProgress twoTapes bits (fun t => t 0 = t 1) ∧
    ¬ Safe bits (fun t => t 0 = t 1) := by
  constructor
  · intro s
    apply uniform_iff.mpr
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  · intro h
    exact Bool.noConfusion (h (fun _ => true) (fun i => decide (i = 0)))

example {μ : Law} {a b : Event} (ha : AlmostSure μ a) (hb : AlmostSure μ b) :
    AlmostSure μ (fun t => ∀ e ∈ [a, b], e t) := by
  apply almostSure_finite
  intro e he
  simp at he
  rcases he with rfl | rfl <;> assumption

/-- Complementing every bit exchanges the two support points. -/
example {p : Tape → Prop} (h : AlmostSureProgress twoTapes bits p) :
    AlmostSureProgress twoTapes bits (fun t => p (fun i => !t i)) := by
  apply h.pullback id (fun _ t i => !t i)
  · intro _ e he t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact he (fun _ => true) (by simp)
    · exact he (fun _ => false) (by simp)
  · exact fun _ _ hp => hp

open Harmonia.Distributed.RandomProgress

/-- Finite word counts alone make no assertion about a law on tapes. -/
example (p : Scheduler Bool) (k : Nat) (t : Tape) :
    act p t k = p (history t k) ∧
    ((words k).filter (miss (blind p))).length = 1 ∧ (words k).length = 2 ^ k := by
  refine ⟨congrArg p ?_, exact_tail p k⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [past, history, ih]

/-- After fixing a tape one can hard-code a whole blind policy for that tape.
This is not a policy selected before random sampling. -/
theorem every_tape_has_a_bad_policy (t : Nat → Bool) :
    ∃ p : List Bool → Bool, ∀ k, miss (blind p) (history t k) = true := by
  let p := fun h : List Bool => !t h.length
  have len : ∀ k, (history t k).length = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [history,ih]
  refine ⟨p,?_⟩
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [history, miss, ih]
    simp only [blind, p, len]
    cases t k <;> rfl

theorem cannot_reverse_uniformity :
    (∀ p : List Bool → Bool, ∀ k,
      ((words k).filter (miss (blind p))).length = 1 ∧ (words k).length = 2^k) ∧
    ¬ (∃ t : Nat → Bool, ∀ p : List Bool → Bool, ∃ k, miss (blind p) (history t k) = false) := by
  refine ⟨exact_tail,?_⟩
  rintro ⟨t,h⟩
  obtain ⟨p,hp⟩ := every_tape_has_a_bad_policy t
  obtain ⟨k,hk⟩ := h p
  exact Bool.noConfusion ((hk.symm).trans (hp k))

end HarmoniaTests.Platform.ProgressLaws
