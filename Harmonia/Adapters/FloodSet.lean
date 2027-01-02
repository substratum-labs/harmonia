import Harmonia.Verification.FloodSet.Evidence

namespace Harmonia.Adapters.FloodSet
open Harmonia.Verification Harmonia.Models.FloodSet Harmonia.Models.FloodSet.Three

inductive Tag where
  | earlyIndependent | earlyGrouped | deadline
  deriving DecidableEq

/-- The checker reconstructs the whole allowed label and state. No
    externally supplied poststate is silently trusted. -/
structure Packet where
  tag : Tag
  x : Bool
  y : Bool
  left : Option Nat
  right : Option Nat

def report (b : Bool) := some (if b then 0 else 1 : Nat)

def check (p : Packet) : Bool :=
  decide (p.tag = .earlyIndependent ∧ p.left = report p.x ∧ p.right = report p.y ∧
    p.left ≠ p.right)

theorem at_route (x y : Bool) :
    earlyClaim.Admits () () (earlyRoute x y) ∧
    verdict 1 x y 0 = report x ∧ verdict 1 x y 1 = report y :=
  ⟨early_witness x y,by cases x <;> cases y <;> decide,
    by cases x <;> cases y <;> decide⟩

theorem exact_check (p : Packet) :
    check p = true ↔ p.tag = .earlyIndependent ∧
      earlyClaim.Admits () () (earlyRoute p.x p.y) ∧
      p.left = verdict 1 p.x p.y 0 ∧ p.right = verdict 1 p.x p.y 1 ∧ p.left ≠ p.right := by
  obtain ⟨ok,l,r⟩ := at_route p.x p.y
  simp only [check,decide_eq_true_eq,ok,l,r,true_and]

theorem same_history (p : Packet) (hit : check p = true) :
    earlyClaim.Admits () () (earlyRoute p.x p.y) ∧
    ¬ earlyClaim.goal () () (earlyRoute p.x p.y) := by
  obtain ⟨_,valid,l,r,ne⟩ := (exact_check p).mp hit
  refine ⟨valid,?_⟩
  have bad : p.x ≠ p.y :=
    (early_iff p.x p.y).mp (fun eq => ne (l.trans (eq.trans r.symm)))
  intro agree
  cases hx : p.x <;> cases hy : p.y
  · exact bad (hx.trans hy.symm)
  · rw [hx,hy] at agree
    exact Nat.zero_ne_one (agree 1 0 0 1 (by decide) (by decide))
  · rw [hx,hy] at agree
    exact Nat.zero_ne_one (agree 0 1 0 1 (by decide) (by decide))
  · exact bad (hx.trans hy.symm)

def evidence (p : Packet) : Evidence earlyClaim :=
  if hit : check p = true then
    .refuted ⟨(),(),earlyRoute p.x p.y,same_history p hit⟩
  else .unknown

open Harmonia.Models
theorem canonical (h : History (State 3 Nat) (Action 3) Unit)
    (adm : earlyClaim.Admits () () h) : ∃ x y, h = earlyRoute x y := by
  obtain ⟨_,valid,x,y,shape⟩ := adm
  refine ⟨x,y,?_⟩
  cases h with
  | nil => cases shape
  | cons s a o rest =>
    have init : s = start := valid.1
    subst s
    cases rest with
    | cons => simp [History.labels] at shape
    | nil t =>
      have eq : a = first x y := by simpa [History.labels] using shape
      subst a
      have post : t = after x y := valid.2.1.2
      subst t
      rfl

theorem diagonal (x : Bool) : earlyClaim.goal () () (earlyRoute x x) := by
  have common (i : Fin 3) (v : Nat) (h : verdict 1 x x i = some v) :
      report x = some v := by
    have three : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases three with rfl | rfl | rfl
    · exact (at_route x x).2.1.symm.trans h
    · exact (at_route x x).2.2.symm.trans h
    · cases x <;> cases h
  intro i j v w hv hw
  exact Option.some.inj ((common i v hv).symm.trans (common j w hw))

/-- Every individual bad history of this precise early claim has a packet.
    No assertion about other claims or arbitrary delivery masks. -/
theorem replay_iff (h : History (State 3 Nat) (Action 3) Unit) :
    (earlyClaim.Admits () () h ∧ ¬ earlyClaim.goal () () h) ↔
      ∃ p : Packet, check p = true ∧ h = earlyRoute p.x p.y := by
  constructor
  · rintro ⟨adm,fail⟩
    obtain ⟨x,y,rfl⟩ := canonical h adm
    have ne : x ≠ y := fun e => fail (e ▸ diagonal x)
    refine ⟨⟨.earlyIndependent,x,y,report x,report y⟩,?_,rfl⟩
    cases x <;> cases y <;> first | contradiction | rfl
  · rintro ⟨p,hit,rfl⟩
    exact same_history p hit
end Harmonia.Adapters.FloodSet
