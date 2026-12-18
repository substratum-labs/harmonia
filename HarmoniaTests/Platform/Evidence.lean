import Harmonia.Verification.Evidence

namespace HarmoniaTests.Platform.Evidence

open Harmonia.Foundation Harmonia.Models Harmonia.Verification
open Lease

-- Both grants have exactly the same reply and successor.
private def grants : TransitionSystem Nat Grant Unit :=
  ⟨fun s => s = 0, fun _ _ _ t => t = 1⟩

private def labels : Enumeration grants where
  initials := [0]
  outgoing _ := [(.first, (), 1), (.second, (), 1)]
  initial_iff := by intro s; simp [grants]
  step_iff := by intro s a o t; cases a <;> simp [grants]

example : ¬ (∀ s a o t, (a, o, t) ∈ [(Grant.first, (), 1)] ↔ grants.step s a o t) := by
  intro cover
  have h := (cover 0 .second () 1).2 rfl
  contradiction

example : certificate labels [0, 1] (fun s => s ≤ 1) (fun _ g _ _ => g = .first) = false :=
  by decide
example : certificate labels [1] (fun s => s ≤ 1) (fun _ _ _ t => t = 1) = false := by decide
example : certificate labels [0] (fun s => s ≤ 1) (fun _ _ _ t => t = 1) = false := by decide

private theorem bounded : StateSafe grants (fun s => s ≤ 1) ∧
    EdgeSafe grants (fun _ _ _ t => t = 1) :=
  certificate_sound labels [0, 1] (fun s => s ≤ 1) (fun _ _ _ t => t = 1) (by decide)

-- Adding an unreachable state fails induction checking despite reachable safety.
example : certificate labels [0, 1, 2] (fun s => s ≤ 1) (fun _ _ _ t => t = 1) = false ∧
    StateSafe grants (fun s => s ≤ 1) := ⟨by decide, bounded.1⟩

private def boundClaim := direct grants (fun _ => True) (History.Always (fun s => s ≤ 1))

private theorem checked : boundClaim.Holds :=
  (direct_iff _ _ _).2 fun h ok _ => always_of_safe grants _ bounded.1 h ok

example : Evidence boundClaim := .verified checked
example : Evidence boundClaim := .limited 1
example : Evidence boundClaim := .unknown

private instance (s : Nat) : Decidable (grants.init s) := inferInstanceAs (Decidable (s = 0))
private instance (s : Nat) (g : Grant) (o : Unit) (t : Nat) :
    Decidable (grants.step s g o t) := inferInstanceAs (Decidable (t = 1))

private def race : History Nat Grant Unit := route 0 [(.second, (), 1), (.first, (), 1)]

example : replay grants (fun s => s = 1) (fun _ _ _ _ => True) race = .stateViolation :=
  by decide
example : replay grants (fun s => s = 1) (fun _ _ _ _ => True) (.nil 0) = .stateViolation :=
  by decide
example : ∃ s, Reachable grants s ∧ ¬ s = 0 :=
  badState grants (fun s => s = 0) (fun _ _ _ _ => True) race (by decide)
example : ∃ s g o t, Reachable grants s ∧ grants.step s g o t ∧ ¬ g = .first :=
  badEdge grants (fun _ => True) (fun _ g _ _ => g = .first) race (by decide)
example : replay grants (fun _ => True) (fun _ g _ _ => g = .first)
    (route 0 [(.second, (), 1), (.first, (), 2)]) = .invalid := by decide

private def pulse : TransitionSystem Bool Unit Unit :=
  ⟨fun s => s = false, fun s _ _ t => t = !s⟩

private instance (s : Bool) : Decidable (pulse.init s) :=
  inferInstanceAs (Decidable (s = false))
private instance (s : Bool) (a o : Unit) (t : Bool) : Decidable (pulse.step s a o t) :=
  inferInstanceAs (Decidable (t = !s))

private def excursion : History Bool Unit Unit := route false [((), (), true), ((), (), false)]

example : ¬ (direct pulse (fun _ => True) (History.Always (fun s => s = false))).Holds := by
  apply Claim.Counterexample.refute
  refine replayCounterexample pulse (fun s => s = false) (fun _ _ _ _ => True)
    _ () () excursion rfl trivial trivial (fun ok => ⟨ok, ?_⟩) (.inl (by decide))
  exact ⟨trivial, trivial, trivial⟩

private def extended (reply : Reply) : History State Call Reply :=
  route start [(.worker .read, .observed .first, ready), (.environment (), .transferred, late),
    (.worker (.commit .first), .accepted, committed),
    (.worker .read, reply, {committed with cached := some .second})]

example : leaseReplay .cached (extended (.observed .second)) = .edgeViolation := by decide
example : leaseReplay .cached (extended (.observed .first)) = .invalid := by decide
example : leaseReplay .cached stale = .edgeViolation := by decide
example : leaseReplay .strict stale = .invalid := by decide
example : leaseReplay .cached (.nil late) = .invalid := by decide
example : leaseReplay .cached (.nil start) = .clear := by decide
example : leaseReplay .cached (route start [(.worker .read, .accepted, ready)]) = .invalid :=
  by decide
example : leaseReplay .cached (route start [(.worker .read, .observed .first, late)]) =
    .invalid := by decide
example : leaseReplay .cached (route start [(.worker .read, .observed .first, ready),
    (.worker (.commit .second), .accepted, committed)]) = .invalid := by decide
example : leaseReplay .strict (route start [(.worker .read, .observed .first, ready),
    (.environment (), .transferred, late), (.worker (.commit .first), .refused, late)]) =
    .clear := by decide
example : ¬ (writeClaim .cached).Holds :=
  (leaseCounterexample .cached stale (by decide)).refute
example : Useful .cached := cached_useful

-- Transport between the fixed service and the policy-indexed model.
private def fixed (p : Policy) := direct (service p) (fun _ => True) (History.Every Current)

private theorem cover (p : Policy) :
    Covers (fixed p) (writeClaim p) (fun _ _ h _ _ k => h = k) :=
  fun _ _ h ok => ⟨(), p, h, ⟨rfl, ok.2⟩, rfl⟩

example : (fixed .strict).Holds :=
  transport_safe (cover .strict) (by rintro _ _ _ _ _ _ rfl; exact id) strict_safe

example : (writeClaim .cached).Counterexample := by
  apply transport_bad (C := writeClaim .cached) (L := fixed .cached)
    (rel := fun _ _ h _ _ k => k = h) (cover .cached)
  · rintro _ _ _ _ _ _ rfl
    exact id
  · have spec := leaseReplay_spec .cached stale
    rw [show leaseReplay .cached stale = .edgeViolation by decide] at spec
    exact ⟨(), (), stale, ⟨trivial, spec.1, trivial⟩, spec.2.2⟩

open FloodSet.Three in
example : ¬ earlyClaim.Holds := (earlyCounterexample true false (by decide)).refute

open FloodSet.Three in
example : ¬ (earlyRoute true false).Valid (model true 1) :=
  fun h => Bool.noConfusion (grouped_equal h.2.1)

open FloodSet.Three in
example : disagree (true, true) = false ∧ deadlineClaim.Holds := ⟨by decide, deadline_safe⟩

end HarmoniaTests.Platform.Evidence
