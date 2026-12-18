import Init

/-! Completed calls are stored in arbitrary enumeration order. Only a replay
list is interpreted sequentially. Positions belong to one global event trace. -/
namespace Harmonia.Distributed.History

/-- Invocation and matching response share one identity and endpoint pair. -/
structure Op (I O : Type) where
  id : Nat
  client : Nat
  object : Nat
  invoke : Nat
  response : Nat
  input : I
  output : O

variable {I O S : Type} {xs ys : List (Op I O)} {a b : Op I O}

/-- Real time includes calls made by different clients. -/
def Before (a b : Op I O) := a.response < b.invoke

/-- Synchronous clients finish each call before issuing their next one. -/
def Program (a b : Op I O) := a.client = b.client ∧ Before a b

/-- Different calls occupy disjoint event positions, even during overlap. -/
def Separate (a b : Op I O) :=
  a.id ≠ b.id ∧ a.invoke ≠ b.invoke ∧ a.response ≠ b.response ∧
  a.invoke ≠ b.response ∧ a.response ≠ b.invoke ∧
  (a.client = b.client → Before a b ∨ Before b a)

/-- Event positions may have gaps, for example after projection. -/
def WellFormed (xs : List (Op I O)) :=
  (∀ a ∈ xs, a.invoke < a.response) ∧ xs.Pairwise Separate

/-- Lookup by id determines the entire call, including its return value. -/
theorem unique_id (h : WellFormed xs) (ha : a ∈ xs) (hb : b ∈ xs)
    (e : a.id = b.id) : a = b := by
  apply List.Pairwise.forall_of_forall_of_flip
    (R := fun x y : Op I O => x.id = y.id → x = y) (fun _ _ _ => rfl)
    (h.2.imp fun sep eq => False.elim (sep.1 eq))
    (h.2.imp fun sep eq => False.elim (sep.1 eq.symm)) ha hb e

/-- A total list order extends a relation when no later entry must precede
an earlier one. Identity uniqueness excludes duplicate occurrences. -/
def Extends (rel : Op I O → Op I O → Prop) (xs : List (Op I O)) :=
  xs.Pairwise (fun x y => ¬ rel y x)

/-- Sequential execution checks each recorded response against a transition. -/
def Replay (step : S → Nat → I → O → S → Prop) (s : S) : List (Op I O) → Prop
  | [] => True
  | x :: rest => ∃ t, step s x.object x.input x.output t ∧ Replay step t rest

/-- A serialization preserves each client's program order. -/
def Serializable (step : S → Nat → I → O → S → Prop) (s : S) (xs : List (Op I O)) :=
  WellFormed xs ∧ ∃ ys, xs.Perm ys ∧ Extends Program ys ∧ Replay step s ys

/-- A linearization must also preserve cross-client real time. -/
def Linearizable (step : S → Nat → I → O → S → Prop) (s : S) (xs : List (Op I O)) :=
  WellFormed xs ∧ ∃ ys, xs.Perm ys ∧ Extends Before ys ∧ Replay step s ys

theorem linearizable_serializable {step : S → Nat → I → O → S → Prop} {s : S}
    (h : Linearizable step s xs) : Serializable step s xs := by
  obtain ⟨wf, ys, p, ord, legal⟩ := h
  exact ⟨wf, ys, p, List.Pairwise.imp (fun h e => h e.2) ord, legal⟩

/-- Retain the complete records of calls to one object in their list order. -/
def project (k : Nat) (xs : List (Op I O)) := xs.filter fun x => x.object == k

theorem mem_project (k : Nat) : a ∈ project k xs ↔ a ∈ xs ∧ a.object = k := by
  simp [project]

theorem project_perm (k : Nat) (p : xs.Perm ys) : (project k xs).Perm (project k ys) :=
  p.filter _

theorem project_order (k : Nat) {rel : Op I O → Op I O → Prop} (h : Extends rel xs) :
    Extends rel (project k xs) := List.Pairwise.filter _ h

theorem project_wellFormed (k : Nat) (h : WellFormed xs) : WellFormed (project k xs) :=
  ⟨fun x hx => h.1 x ((mem_project k).mp hx).1, h.2.filter _⟩

/-- Product transition with a frame condition for every other object. -/
def localStep (step : S → Nat → I → O → S → Prop)
    (s : Nat → S) (k : Nat) (i : I) (o : O) (t : Nat → S) :=
  step (s k) k i o (t k) ∧ ∀ j, j ≠ k → t j = s j

/-- Filtering drops exactly the steps that leave the selected state unchanged. -/
theorem replay_project (k : Nat) {step : S → Nat → I → O → S → Prop} {s : Nat → S}
    (h : Replay (localStep step) s xs) : Replay step (s k) (project k xs) := by
  induction xs generalizing s with
  | nil => trivial
  | cons x rest ih =>
    obtain ⟨t, ⟨move, frame⟩, tail⟩ := h
    rcases Decidable.em (x.object = k) with eq | eq
    · subst k
      unfold project
      rw [List.filter_cons, ite_eq_left (beq_iff_eq.mpr rfl)]
      exact ⟨_, move, ih tail⟩
    · unfold project
      rw [List.filter_cons, ite_eq_right (fun h => eq (eq_of_beq h))]
      rw [← frame k (Ne.symm eq)]
      exact ih tail

theorem linearizable_project (k : Nat) {step : S → Nat → I → O → S → Prop} {s : Nat → S}
    (h : Linearizable (localStep step) s xs) : Linearizable step (s k) (project k xs) := by
  obtain ⟨wf, ys, p, ord, legal⟩ := h
  exact ⟨project_wellFormed k wf, project k ys, project_perm k p,
    project_order k ord, replay_project k legal⟩

theorem serializable_project (k : Nat) {step : S → Nat → I → O → S → Prop} {s : Nat → S}
    (h : Serializable (localStep step) s xs) : Serializable step (s k) (project k xs) := by
  obtain ⟨wf, ys, p, ord, legal⟩ := h
  exact ⟨project_wellFormed k wf, project k ys, project_perm k p,
    project_order k ord, replay_project k legal⟩

/-- Deterministic command execution from an agreed initial state. -/
def run (f : S → I → S) (s : S) (commands : List I) := commands.foldl f s

/-- Terminal state of an execution that checks the recorded replies. -/
def Executes (step : S → Nat → I → O → S → Prop) (s : S) :
    List (Op I O) → S → Prop
  | [], t => s = t
  | x :: rest, t => ∃ u, step s x.object x.input x.output u ∧ Executes step u rest t

theorem replay_iff_executes {step : S → Nat → I → O → S → Prop} {s : S} :
    Replay step s xs ↔ ∃ t, Executes step s xs t := by
  induction xs generalizing s with
  | nil => exact ⟨fun _ => ⟨s, rfl⟩, fun _ => trivial⟩
  | cons x rest ih =>
    constructor
    · rintro ⟨u, move, tail⟩
      obtain ⟨t, done⟩ := ih.mp tail
      exact ⟨t, u, move, done⟩
    · rintro ⟨t, u, move, done⟩
      exact ⟨u, move, ih.mpr ⟨t, done⟩⟩

/-- For deterministic state updates, the ordered object-command pairs
determine the terminal state even if replies admit several encodings. -/
theorem executes_run {step : S → Nat → I → O → S → Prop} {s t : S}
    (f : S → Nat × I → S)
    (update : ∀ s k i o u, step s k i o u → u = f s (k, i))
    (h : Executes step s xs t) :
    t = run f s (xs.map fun x => (x.object, x.input)) := by
  induction xs generalizing s with
  | nil => exact Eq.symm h
  | cons x rest ih =>
    obtain ⟨u, move, tail⟩ := h
    rw [update _ _ _ _ _ move] at tail
    exact ih tail

/-- Two independent executions agree when they start together and deliver
the same ordered commands. Their operation metadata may differ. -/
theorem replica_agreement {step : S → Nat → I → O → S → Prop} {s t u : S}
    (f : S → Nat × I → S)
    (update : ∀ s k i o v, step s k i o v → v = f s (k, i))
    (left : Executes step s xs t) (right : Executes step s ys u)
    (order : xs.map (fun x => (x.object, x.input)) =
      ys.map (fun x => (x.object, x.input))) : t = u := by
  rw [executes_run f update left, executes_run f update right, order]

/-- Both replicas can resume from the common prefix state with independent suffixes. -/
theorem prefix_agreement (f : S → I → S) (s : S) (p l r : List I) :
    (run f s (p ++ l), run f s (p ++ r)) =
    (run f (run f s p) l, run f (run f s p) r) := by
  simp [run]

/-- Assignment commands do not commute. -/
theorem noncommuting :
    run (fun _ x : Nat => x) 0 [1,2] ≠ run (fun _ x : Nat => x) 0 [2,1] := by decide

end Harmonia.Distributed.History
