import Harmonia.CS.Control

/-!
# Finite memory and residual policies

Total deterministic local reactions. A history contains *past local inputs*.
The next input is supplied separately. The machine reads one input at a time.
Finite means finitely many reachable memory states, not effective extraction.
-/
namespace Harmonia.CS.Realization

abbrev Policy (I O : Type) := List I → I → O

structure Machine (I O Q : Type) where
  init : Q
  next : Q → I → Q
  emit : Q → I → O

variable {I O Q : Type}

def Machine.mem (m : Machine I O Q) (h : List I) := h.foldl m.next m.init

def Machine.act (m : Machine I O Q) : Policy I O := fun h => m.emit (m.mem h)

/-- Future responses after the input history `h`. -/
def residual (s : Policy I O) (h : List I) : Policy I O := fun u => s (h ++ u)

theorem shift (s : Policy I O) (h u : List I) :
    residual (residual s h) u = residual s (h ++ u) := by
  funext v i
  simp [residual, List.append_assoc]

theorem stable (s : Policy I O) {h k : List I} (eq : residual s h = residual s k) (i : I) :
    s h i = s k i ∧ residual s (h ++ [i]) = residual s (k ++ [i]) := by
  constructor
  · simpa only [residual, List.append_nil] using congrArg (fun p : Policy I O => p [] i) eq
  · rw [← shift, ← shift, eq]

def Machine.future (m : Machine I O Q) (q : Q) : Policy I O :=
  fun u => m.emit (u.foldl m.next q)

theorem factors (m : Machine I O Q) (h : List I) :
    residual m.act h = m.future (m.mem h) := by
  funext u i
  simp [Machine.act, Machine.future, Machine.mem, residual, List.foldl_append]

theorem cannot_merge (m : Machine I O Q) {h k : List I} (same : m.mem h = m.mem k) :
    residual m.act h = residual m.act k := by
  rw [factors, factors, same]

/-- The mathematical machine stores the future response function itself. -/
def canonical (s : Policy I O) : Machine I O (Policy I O) where
  init := s
  next q i := residual q [i]
  emit q i := q [] i

theorem canonical_mem (s : Policy I O) (h : List I) :
    (canonical s).mem h = residual s h := by
  induction h generalizing s with
  | nil => rfl
  | cons i h ih =>
    change (canonical (residual s [i])).mem h = residual s (i :: h)
    rw [ih, shift]
    rfl

theorem canonical_realizes (s : Policy I O) : (canonical s).act = s := by
  funext h i
  unfold Machine.act
  rw [canonical_mem]
  simp [canonical, residual]

def FiniteReach (m : Machine I O Q) : Prop :=
  ∃ cover : List Q, ∀ h, m.mem h ∈ cover

def FiniteResiduals (s : Policy I O) : Prop :=
  ∃ cover : List (Policy I O), ∀ h, residual s h ∈ cover

/-- Finite reachable memory suffices exactly when finitely many futures cover all pasts. -/
theorem finite_iff (s : Policy I O) :
    (∃ (Q : Type) (m : Machine I O Q), FiniteReach m ∧ m.act = s) ↔
    FiniteResiduals s := by
  constructor
  · rintro ⟨Q, m, ⟨cover, all⟩, rfl⟩
    refine ⟨cover.map m.future, fun h => ?_⟩
    rw [factors]
    exact List.mem_map.mpr ⟨_, all h, rfl⟩
  · rintro ⟨cover, all⟩
    refine ⟨_, canonical s, ⟨cover, fun h => ?_⟩, canonical_realizes s⟩
    rw [canonical_mem]
    exact all h

/-- A concrete finite implementation can be checked locally. The summary
need only be a mathematical witness, but next and emit must be executable
when we want to run the controller. -/
theorem by_summary (s : Policy I O) (m : Machine I O Q) (summ : List I → Q)
    (start : summ [] = m.init)
    (advance : ∀ h i, summ (h ++ [i]) = m.next (summ h) i)
    (output : ∀ h i, s h i = m.emit (summ h) i) :
    m.act = s := by
  have walk : ∀ u h, u.foldl m.next (summ h) = summ (h ++ u) := by
    intro u
    induction u with
    | nil => intro h; simp
    | cons i u ih =>
      intro h
      rw [List.foldl_cons, ←advance, ih]
      simp [List.append_assoc]
  funext h i
  unfold Machine.act Machine.mem
  rw [←start, walk, List.nil_append, output]

/-- A Harmonia strategy whose view gives the past local inputs and current input. -/
def policyOf {W : Type} {view : W → List I × I} {legal : W → O → Prop}
    (s : Strategy view legal) : Policy I O := fun h i => s.choose (h, i)

theorem realized_legal {W : Type} {view : W → List I × I} {legal : W → O → Prop}
    (s : Strategy view legal) (m : Machine I O Q) (matchAll : m.act = policyOf s) (w : W) :
    legal w (m.act (view w).1 (view w).2) := by
  rw [matchAll]
  exact s.legal w

end Harmonia.CS.Realization
