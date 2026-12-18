import Harmonia.Distributed.Register

/-! Program order, causal dependencies and register views. -/
namespace Harmonia.Distributed.Weak
open History Register

/-- The existing serialization checks program order and replays a permutation
of the complete paired calls. -/
abbrev Sequential {S I O : Type} (move : S → Nat → I → O → S → Prop) :=
  Serializable move

theorem linearizable_sequential {S I O : Type} {move : S → Nat → I → O → S → Prop}
    {s : S} {xs : List (Op I O)} (h : Linearizable move s xs) :
    Sequential move s xs := linearizable_serializable h

/-- The old read can move ahead of both calls by the other clients. -/
theorem inversion_gap : Sequential step 0 inversion ∧ ¬ Linearizable step 0 inversion := by
  obtain ⟨regular, bad⟩ := inversion_separation
  refine ⟨⟨regular.1.1, [oldRead, writeOne, newRead], ?_, ?_, ?_⟩,
    fun h => bad ⟨regular.1, h⟩⟩
  · exact (List.Perm.swap oldRead newRead []).cons writeOne |>.trans
      (List.Perm.swap oldRead writeOne [newRead])
  · simp [Extends, Program, oldRead, writeOne, newRead]
  · exact ⟨0, ⟨rfl, rfl⟩, 1, ⟨rfl, rfl⟩, 1, ⟨rfl, rfl⟩, trivial⟩

abbrev Relation := Operation → Operation → Prop

/-- Nonempty paths of session and read-from edges. Session edges use valid
call intervals so that their composition respects program order. -/
inductive Cause (rf : Relation) : Relation where
  | session {a b} : Program a b → b.invoke < b.response → Cause rf a b
  | source {a b} : rf a b → Cause rf a b
  | trans {a b c} : Cause rf a b → Cause rf b c → Cause rf a c

def noSource : Relation := fun _ _ => False

theorem session_only {a b} (h : Cause noSource a b) : Program a b ∧ b.invoke < b.response := by
  induction h with
  | session p v => exact ⟨p, v⟩
  | source e => contradiction
  | trans _ _ left right =>
    exact ⟨⟨left.1.1.trans right.1.1,
      Nat.lt_trans left.1.2 (Nat.lt_trans left.2 right.1.2)⟩, right.2⟩

/-- Track the identity of the last write to each key, even for repeated
values. A read of the initial state has no source. -/
def Sources (rf : Relation) (last : Nat → Option Operation) : List Operation → Prop
  | [] => True
  | a :: rest =>
    match a.input with
    | none => (∀ w, rf w a ↔ last a.object = some w) ∧ Sources rf last rest
    | some _ => (∀ w, ¬ rf w a) ∧
        Sources rf (fun k => if k = a.object then some a else last k) rest

/-- A client orders all writes and exactly its own reads. Dependencies
through omitted reads still constrain the view. -/
def View (xs : List Operation) (rf : Relation) (client : Nat) (ys : List Operation) :=
  (xs.filter fun a => a.input.isSome || a.client == client).Perm ys ∧
  Extends (Cause rf) ys ∧ Replay (localStep step) (fun _ => 0) ys ∧
  Sources rf (fun _ => none) ys

/-- Each participating client has a legal view with the same read sources. -/
def CausalViews (xs : List Operation) (rf : Relation) :=
  WellFormed xs ∧ (∀ w r, rf w r → w ∈ xs ∧ r ∈ xs) ∧
  ∀ a ∈ xs, ∃ ys, View xs rf a.client ys

def wx : Operation := ⟨0, 1, 0, 0, 2, some 1, 1⟩
def wy : Operation := ⟨1, 2, 1, 1, 3, some 1, 1⟩
def ry : Operation := ⟨2, 1, 1, 4, 6, none, 0⟩
def rx : Operation := ⟨3, 2, 0, 5, 7, none, 0⟩
def crossed := [wx, wy, ry, rx]

private theorem session_order {ys : List Operation} (h : Extends Program ys) :
    Extends (Cause noSource) ys := List.Pairwise.imp (fun e c => e (session_only c).1) h

private def oneAt (k j : Nat) := if j = k then 1 else 0

/-- The first client reads y before placing the remote write to y. -/
theorem left_view : View crossed noSource 1 [wx, ry, wy] := by
  refine ⟨(List.Perm.swap ry wy []).cons wx, session_order ?_, ?_, ?_⟩
  · simp [Extends, Program, Before, wx, ry, wy]
  · refine ⟨oneAt 0, ⟨⟨rfl, rfl⟩, ?_⟩, oneAt 0, ⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩,
      (fun j => if j = 1 then 1 else oneAt 0 j), ⟨⟨rfl, rfl⟩, ?_⟩, trivial⟩
    · exact fun j hj => ite_eq_right hj
    · exact fun j hj => ite_eq_right hj
  · simp [Sources, noSource, wx, ry, wy]

/-- The second client places the remote write to x last. -/
theorem right_view : View crossed noSource 2 [wy, rx, wx] := by
  refine ⟨(List.Perm.swap wy wx [rx]).trans ((List.Perm.swap rx wx []).cons wy),
    session_order ?_, ?_, ?_⟩
  · simp [Extends, Program, Before, wy, rx, wx]
  · refine ⟨oneAt 1, ⟨⟨rfl, rfl⟩, ?_⟩, oneAt 1, ⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩,
      (fun j => if j = 0 then 1 else oneAt 1 j), ⟨⟨rfl, rfl⟩, ?_⟩, trivial⟩
    · exact fun j hj => ite_eq_right hj
    · exact fun j hj => ite_eq_right hj
  · simp [Sources, noSource, wy, rx, wx]

theorem crossed_views : CausalViews crossed noSource := by
  refine ⟨?_, fun _ _ h => False.elim h, ?_⟩
  · simp [WellFormed, Separate, Before, crossed, wx, wy, ry, rx]
  · intro a ha
    simp [crossed] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨_, left_view⟩
    · exact ⟨_, right_view⟩
    · exact ⟨_, left_view⟩
    · exact ⟨_, right_view⟩

/-- Once a key is written, projecting the suffix onto it rules out a zero read. -/
private theorem after_write {s : Nat → Nat} {ys : List Operation} {r : Operation}
    (legal : Replay (localStep step) s ys) (sub : ∀ a ∈ ys, a ∈ crossed)
    (mem : r ∈ ys) (one : s r.object = 1) : r.output = 1 := by
  have projected := replay_project r.object legal
  rw [one] at projected
  apply stable_one projected _ ((mem_project _).mpr ⟨mem, rfl⟩)
  intro a ha
  have h := sub a ((mem_project _).mp ha).1
  simp [crossed] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [wx, wy, ry, rx]

/-- The first call cannot be a read by program order, and either first
write contradicts the other client's read of its key. -/
theorem crossed_impossible : ¬ Sequential (localStep step) (fun _ => 0) crossed := by
  rintro ⟨_, ys, p, ord, legal⟩
  cases ys with
  | nil => have : wx ∈ ([] : List Operation) := p.mem_iff.mp (by simp [crossed]); contradiction
  | cons a rest =>
    have later (b : Operation) (hb : b ∈ crossed) (ne : b.id ≠ a.id) : b ∈ rest :=
      (List.mem_cons.mp (p.mem_iff.mp hb)).resolve_left fun e => ne (congrArg Op.id e)
    have sub := fun b (hb : b ∈ rest) => p.mem_iff.mpr (List.mem_cons_of_mem a hb)
    have first := (List.pairwise_cons.mp ord).1
    obtain ⟨s, move, tail⟩ := legal
    have ha : a ∈ crossed := p.mem_iff.mpr (by simp)
    simp [crossed] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · have := after_write tail sub (later rx (by simp [crossed]) (by decide)) move.1.2
      contradiction
    · have := after_write tail sub (later ry (by simp [crossed]) (by decide)) move.1.2
      contradiction
    · exact first wx (later wx (by simp [crossed]) (by decide)) ⟨rfl, by unfold Before; decide⟩
    · exact first wy (later wy (by simp [crossed]) (by decide)) ⟨rfl, by unfold Before; decide⟩

/-- Only the recorded calls participate in visibility obligations. -/
structure Visibility where
  calls : List Operation
  sees : Relation

/-- Visibility of writes at operations includes the causal past and is
downward closed even for additional visible writes. -/
def Closed (rf : Relation) (v : Visibility) :=
  (∀ w ∈ v.calls, ∀ r ∈ v.calls, w.input ≠ none → Cause rf w r → v.sees w r) ∧
  ∀ w ∈ v.calls, ∀ d ∈ v.calls, ∀ r ∈ v.calls,
    w.input ≠ none → Cause rf w d → v.sees d r → v.sees w r

/-- Read semantics for flags initially zero with only writes of one.
Every positive read names a supplying write in the history, and seeing
any write to the key suffices for a positive reply. -/
def Flags (xs : List Operation) (rf visible : Relation) :=
  WellFormed xs ∧
  (∀ w ∈ xs, w.input ≠ none → w.input = some 1 ∧ w.output = 1) ∧
  (∀ w r, rf w r → w ∈ xs ∧ r ∈ xs ∧ w.input = some 1 ∧ r.input = none ∧
    w.object = r.object ∧ visible w r ∧ r.output = 1) ∧
  ∀ r ∈ xs, r.input = none →
    (r.output = 0 ∨ r.output = 1) ∧
    (r.output = 1 → ∃ w, rf w r) ∧
    (∀ w ∈ xs, w.input ≠ none → w.object = r.object → visible w r → r.output = 1)

def ReadYourWrites (xs : List Operation) :=
  ∀ w ∈ xs, ∀ r ∈ xs, w.input ≠ none → r.input = none →
    w.object = r.object → Program w r → r.output = w.output

def MonotonicReads (xs : List Operation) :=
  ∀ a ∈ xs, ∀ b ∈ xs, a.input = none → b.input = none →
    a.object = b.object → Program a b → a.output ≤ b.output

variable {xs : List Operation} {rf visible : Relation}

/-- A session's own earlier write is in the read's causal past. -/
theorem read_your_writes (f : Flags xs rf visible) (c : Closed rf ⟨xs, visible⟩) :
    ReadYourWrites xs := by
  intro w hw r hr write read key order
  rw [(f.2.1 w hw write).2]
  exact (f.2.2.2 r hr read).2.2 w hw write key
    (c.1 w hw r hr write (.session order (f.1.1 r hr)))

/-- A positive read carries its supplying write forward through the session. -/
theorem monotonic_reads (f : Flags xs rf visible) (c : Closed rf ⟨xs, visible⟩) :
    MonotonicReads xs := by
  intro a ha b hb ra rb key order
  obtain ⟨values, source, _⟩ := f.2.2.2 a ha ra
  rcases values with zero | one
  · rw [zero]; exact Nat.zero_le _
  obtain ⟨w, edge⟩ := source one
  obtain ⟨hw, _, write, _, same, _, _⟩ := f.2.2.1 w a edge
  have ne : w.input ≠ none := by simp [write]
  have seen := c.1 w hw b hb ne (.trans (.source edge) (.session order (f.1.1 b hb)))
  rw [one, (f.2.2.2 b hb rb).2.2 w hw ne (same.trans key) seen]
  exact Nat.le_refl _

/-- A second client learns x, then publishes y. A third client observes
y twice but still reads zero for x. The publisher also reads its own y. -/
def learn : Operation := ⟨4, 2, 0, 3, 4, none, 1⟩
def publish : Operation := ⟨5, 2, 1, 5, 6, some 1, 1⟩
def own : Operation := ⟨6, 2, 1, 7, 8, none, 1⟩
def observe : Operation := ⟨7, 3, 1, 9, 10, none, 1⟩
def again : Operation := ⟨8, 3, 1, 11, 12, none, 1⟩
def stale : Operation := ⟨9, 3, 0, 13, 14, none, 0⟩
def chain := [wx, learn, publish, own, observe, again, stale]

def chainSource : Relation := fun w r =>
  (w = wx ∧ r = learn) ∨ (w = publish ∧ (r = own ∨ r = observe ∨ r = again))

/-- The publisher remembers x, but its reader receives only y. -/
def partialEdges : Relation := fun w r =>
  chainSource w r ∨ (w = wx ∧ (r = publish ∨ r = own)) ∨
    (w = publish ∧ r = stale)

def partialView : Visibility := ⟨chain, partialEdges⟩

theorem dependency : Cause chainSource wx publish :=
  .trans (.source (.inl ⟨rfl, rfl⟩) : Cause chainSource wx learn)
    (.session ⟨rfl, by unfold Before; decide⟩ (by decide))

theorem missing_predecessor : ¬ Closed chainSource partialView := by
  intro closed
  have bad := closed.2 wx (by simp [partialView, chain]) publish (by simp [partialView, chain])
    observe (by simp [partialView, chain]) (by simp [wx]) dependency
    (.inl (.inr ⟨rfl, .inr (.inl rfl)⟩))
  simp [partialView, partialEdges, chainSource, wx, publish, observe, learn, own] at bad

theorem chain_flags : Flags chain chainSource partialEdges := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [WellFormed, Separate, Before, chain, wx, learn, publish, own, observe, again, stale]
  · simp [chain, wx, learn, publish, own, observe, again, stale]
  · intro w r edge
    refine ⟨?_, ?_, ?_, ?_, ?_, .inl edge, ?_⟩ <;>
      rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;> first | rfl | simp [chain]
  · intro r hr read
    simp [chain] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [chain, partialEdges, chainSource, wx, learn, publish, own, observe, again, stale] at *

/-- Even both session tests together miss the inter-client dependency. -/
theorem session_gap : ReadYourWrites chain ∧ MonotonicReads chain ∧
    ¬ Closed chainSource partialView := by
  refine ⟨?_, ?_, missing_predecessor⟩ <;>
    simp [ReadYourWrites, MonotonicReads, Program, Before, chain, wx, learn, publish,
      own, observe, again, stale]

/-- The stale reply also prevents repairing visibility while keeping
the same calls and read sources. -/
theorem stale_impossible (f : Flags chain chainSource visible) :
    ¬ Closed chainSource ⟨chain, visible⟩ := by
  intro c
  have path : Cause chainSource wx stale :=
    .trans (.trans dependency (.source (.inr ⟨rfl, .inr (.inl rfl)⟩) :
      Cause chainSource publish observe)) (.session ⟨rfl, by unfold Before; decide⟩ (by decide))
  have seen := c.1 wx (by simp [chain]) stale (by simp [chain]) (by simp [wx]) path
  have bad := (f.2.2.2 stale (by simp [chain]) rfl).2.2 wx
    (by simp [chain]) (by simp [wx]) rfl seen
  contradiction

/-- Taking exactly the causal past as visibility is downward closed. -/
theorem past_closed (xs : List Operation) (rf : Relation) :
    Closed rf ⟨xs, fun w r => w.input ≠ none ∧ Cause rf w r⟩ :=
  ⟨fun _ _ _ _ write path => ⟨write, path⟩,
    fun _ _ _ _ _ _ write path seen => ⟨write, .trans path seen.2⟩⟩

/-- Each crossed read sees its own client's write to the other key only. -/
theorem crossed_flags :
    Flags crossed noSource (fun w r => w.input ≠ none ∧ Cause noSource w r) := by
  refine ⟨crossed_views.1, ?_, fun _ _ e => False.elim e, ?_⟩
  · simp [crossed, wx, wy, rx, ry]
  · intro r hr read
    have zero : r.output = 0 := by
      simp [crossed] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> first | rfl | contradiction
    refine ⟨.inl zero, by simp [zero], ?_⟩
    intro w hw write key seen
    have same := (session_only seen.2).1.1
    simp [crossed] at hw hr
    rcases hw with rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl <;> contradiction

end Harmonia.Distributed.Weak
