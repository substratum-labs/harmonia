import Harmonia.Distributed.Ballots
import Harmonia.Distributed.Semantics

namespace Harmonia.Distributed.Ballots
variable {N I : Type} {P A : List N → Prop} {logs : I → Log N Bool}

/-- Each participant has a separate decree. True records preparation,
false an explicit negative decision. -/
def Commit (A : List N → Prop) (logs : I → Log N Bool) :=
  ∀ i, ∃ b, Chosen A (logs i) b true

def Abort (A : List N → Prop) (logs : I → Log N Bool) :=
  ∃ i b, Chosen A (logs i) b false

/-- The application must authorize affirmative proposals with local evidence. -/
def Authorized (prepared : I → Prop) (logs : I → Log N Bool) :=
  ∀ i b, (logs i).proposal b true → prepared i

theorem commit_valid {prepared : I → Prop} (v : ∀ i, Valid P (logs i))
    (auth : Authorized prepared logs) (yes : Commit A logs) : ∀ i, prepared i := by
  intro i
  obtain ⟨b, w⟩ := yes i
  exact auth i b (chosen_proposed (v i) w)

theorem incompatible (v : ∀ i, Valid P (logs i)) (cross : Cross P A)
    (yes : Commit A logs) (no : Abort A logs) : False := by
  obtain ⟨i, _, negative⟩ := no
  obtain ⟨_, positive⟩ := yes i
  cases agreement (v i) cross positive negative

/-- An undecided participant blocks commit. Without a negative certificate
the transaction can remain unresolved indefinitely. -/
theorem unresolved {i : I} (missing : ∀ b, ¬ Chosen A (logs i) b true)
    (noneNegative : ∀ j b, ¬ Chosen A (logs j) b false) :
    ¬ Commit A logs ∧ ¬ Abort A logs := by
  constructor
  · intro yes
    obtain ⟨b, h⟩ := yes i
    exact missing b h
  · rintro ⟨j, b, h⟩
    exact noneNegative j b h

namespace Tags
/-- Durable tag at a replica and logical time. -/
abbrev Store (N : Type) := N → Nat → Nat

def Durable (D : Store N) := ∀ n s t, s ≤ t → D n s ≤ D n t

/-- A write or write-back has acknowledgments by the completion time. -/
def Publish (A : List N → Prop) (D : Store N) (finish tag : Nat) :=
  ∃ a, A a ∧ a ≠ [] ∧ ∀ n ∈ a, ∃ t ≤ finish, tag ≤ D n t

/-- Replies can be sampled at different times. The result is their maximum. -/
def Sample (P : List N → Prop) (D : Store N) (start tag : Nat) (time : N → Nat) :=
  ∃ p, P p ∧ (∀ n ∈ p, start ≤ time n ∧ D n (time n) ≤ tag) ∧
    ∃ m ∈ p, D m (time m) = tag

def Query (P : List N → Prop) (D : Store N) (start tag : Nat) :=
  ∃ time, Sample P D start tag time

variable {D : Store N} {s t u x y : Nat}

theorem publish_query (m : Durable D) (i : Cross P A) (w : Publish A D s x)
    (q : Query P D t y) (order : s ≤ t) : x ≤ y := by
  obtain ⟨a, ha, _, ack⟩ := w
  obtain ⟨time, p, hp, samples, _⟩ := q
  obtain ⟨n, hn, mem⟩ := i p a hp ha
  obtain ⟨r, early, bound⟩ := ack n mem
  obtain ⟨late, upper⟩ := samples n hn
  exact Nat.le_trans bound (Nat.le_trans
    (m n r _ (Nat.le_trans early (Nat.le_trans order late))) upper)

/-- The read publishes the exact tag observed, after collecting its replies. -/
def Read (P A : List N → Prop) (D : Store N) (start finish tag : Nat) :=
  ∃ time cut, Sample P D start tag time ∧ (∀ n, time n ≤ cut) ∧
    ∃ a, A a ∧ a ≠ [] ∧ ∀ n ∈ a, ∃ r, cut ≤ r ∧ r ≤ finish ∧ tag ≤ D n r

theorem write_back (read : Read P A D u s x) : Publish A D s x := by
  obtain ⟨_, _, _, _, a, ha, ne, ack⟩ := read
  refine ⟨a, ha, ne, fun n hn => ?_⟩
  obtain ⟨r, _, early, bound⟩ := ack n hn
  exact ⟨r, early, bound⟩

theorem read_query (m : Durable D) (i : Cross P A) (read : Read P A D u s x)
    (q : Query P D t y) (order : s ≤ t) : x ≤ y :=
  publish_query m i (write_back read) q order

/-- A partial write reached replica zero only. Two intersecting queries
sample in strict time order and see different maxima without repair. -/
theorem without_write_back : ∃ (Q : List Nat → Prop) (D : Store Nat),
    Cross Q Q ∧ Durable D ∧ Query Q D 0 1 ∧ Query Q D 1 0 ∧ ¬ Publish Q D 0 1 := by
  let Q : List Nat → Prop := fun q => q = [0,1] ∨ q = [1,2]
  let D : Store Nat := fun n _ => if n = 0 then 1 else 0
  have cross : Cross Q Q := by
    intro p a hp ha
    exact ⟨1, by rcases hp with rfl | rfl <;> decide, by rcases ha with rfl | rfl <;> decide⟩
  have durable : Durable D := fun _ _ _ _ => Nat.le_refl _
  have next : Query Q D 1 0 := by
    refine ⟨fun _ => 1, [1,2], .inr rfl, ?_, 1, by decide, rfl⟩
    simp [D]
  refine ⟨Q, D, cross, durable, ⟨fun _ => 0, [0,1], .inl rfl, ?_, 0, by decide, rfl⟩,
    next, fun w => Nat.not_succ_le_zero 0 (publish_query durable cross w next (by decide))⟩
  simp [D]

end Tags

namespace Fencing
/-- The resource checks every request against its persistent epoch. -/
def Allows (s : Local Nat Nat) (epoch : Nat) :=
  s.status = .running ∧ s.durable ≤ epoch

def crash (s : Local Nat Nat) : Local Nat Nat := ⟨s.durable, 0, .crashed⟩
def recover (s : Local Nat Nat) : Local Nat Nat := ⟨s.durable, s.durable, .running⟩

/-- An accepted request installs its epoch before acknowledging. -/
def applyRequest (s : Local Nat Nat) (epoch : Nat) : Local Nat Nat :=
  if s.status = .running ∧ s.durable ≤ epoch then ⟨epoch, epoch, .running⟩ else s

theorem reject_after_recovery (s : Local Nat Nat) (e : Nat) (old : e < s.durable) :
    ¬ Allows (recover (crash s)) e := fun h => Nat.not_le_of_lt old h.2

theorem late_unchanged {s : Local Nat Nat} {e old : Nat} (accepted : Allows s e)
    (late : old < e) :
    let r := recover (crash (applyRequest s e))
    r.durable = e ∧ applyRequest r old = r := by
  unfold Allows at accepted
  simp [applyRequest, accepted, recover, crash, Nat.not_le_of_lt late]

/-- The distributed crash and recovery rules preserve the same fence
even if the protocol chooses different volatile reset functions. -/
theorem step_rejection {L M C K : Type} [DecidableEq N] {c : Config N}
    {p : Protocol (Member c) Nat Nat L M C K} {f : FaultProfile}
    {s t u : State (Member c) Nat Nat L M} {n : Member c} {e : Nat}
    (down : Step c p f s (.crash n) t) (up : Step c p f t (.recover n) u)
    (late : e < (s.nodes n).durable) : ¬ Allows (u.nodes n) e := by
  cases down
  cases up
  simp [Allows, Nat.not_le_of_lt late]

end Fencing
end Harmonia.Distributed.Ballots
