import Harmonia.Distributed.Semantics.Bounded.Histories
import Harmonia.Distributed.Algorithms.FIFO.Expansion

namespace HarmoniaTests.Platform.Delivery
open Harmonia.CS Harmonia.Models Harmonia.Distributed.Semantics.Bounded
open Harmonia.Distributed.FIFO

-- A fixed provider. Both Boolean inputs must work. The environment may stop
-- at any prefix within the bound after acceptance of two equal payloads.
abbrev H := History (Serial Bool) Unit (Option (Event Bool))
def model : Model Bool Unit Unit (Serial Bool) Unit (Option (Event Bool)) :=
  ⟨fun _ _ => True, fun _ _ _ => True, fun _ _ _ => serialSystem⟩
def client : Candidate model := ⟨(),fun _ _ _ => trivial⟩
def word (h : H) := projectedObservations id h.labels
def out (h : H) := deliveredItems (word h)
def scope (x : Bool) (h : H) :=
  h.labels.length ≤ 6 ∧ acceptedItems (word h) = [x,x]

def spec : Spec Bool (List Bool) :=
  ⟨fun _ => True,fun x ys => ys <+: [x,x],fun x ys => ys = [x,x]⟩

def task : FiniteTask Bool Unit (Serial Bool) Unit (Option (Event Bool)) (List Bool) :=
  ⟨fun x _ => scope x,fun _ _ => out,fun x _ => spec.safe x⟩

def possible : FiniteProblem model (List Bool) where
  task := task
  success x _ h := out h = [x,x]

-- Three real serial steps per delivery. The shorter history is a valid
-- prefix which has already accepted both requests.
def sample (x : Bool) (finish : Bool) : H :=
  .cons ⟨[],[]⟩ () (some (.accept x))
  (.cons ⟨[x],[]⟩ () none
  (.cons ⟨[],[x]⟩ () (some (.deliver x))
  (.cons ⟨[],[]⟩ () (some (.accept x))
  (if finish then
    .cons ⟨[x],[]⟩ () none (.cons ⟨[],[x]⟩ () (some (.deliver x)) (.nil ⟨[],[]⟩))
   else .nil ⟨[x],[]⟩))))

theorem admitted (x b : Bool) :
    (task.claim client).Admits x () (sample x b) := by
  cases b
  · exact ⟨trivial,⟨rfl,SerialStep.accept,SerialStep.pass,SerialStep.deliver,
      SerialStep.accept,trivial⟩,by change 4 ≤ 6; decide,rfl⟩
  · exact ⟨trivial,⟨rfl,SerialStep.accept,SerialStep.pass,SerialStep.deliver,
      SerialStep.accept,SerialStep.pass,SerialStep.deliver,trivial⟩,Nat.le_refl 6,rfl⟩

theorem may_deliver : possible.Solves client := by
  apply (possible.solves_iff client).mpr
  constructor
  · rintro x ⟨⟩ h ⟨_,valid,_,accepted⟩
    have trace : VisibleTrace serialSystem id (word h) :=
      ⟨_,_,_,valid.1,History.execution (T := serialSystem) valid.2,rfl⟩
    have pref := ideal_delivery_prefix ((Expansion.exact_language _).mp trace)
    rw [accepted] at pref
    exact pref
  · exact fun x _ _ _ => ⟨sample x true,admitted x true,rfl⟩

abbrev actual := Harmonia.Distributed.Semantics.Bounded.Histories.image (M := model) task
theorem covered : Covered spec actual :=
  ⟨⟨false,trivial⟩,fun i => ⟨fun _ => ⟨(i,()),trivial,rfl⟩,fun _ => trivial⟩⟩

theorem misses (x : Bool) :
    actual.game.result client (x,()) [x] ∧ ¬ spec.due x [x] :=
  ⟨⟨sample x false,admitted x false,rfl⟩,by intro h; cases h⟩

theorem deadline_fails : ¬ Pass spec actual client :=
  fun p => (misses false).2 ((p.2 (false,()) trivial).2 _ (misses false).1).2

theorem strict_fails : ¬ (Harmonia.Distributed.Semantics.Bounded.Histories.strict spec task).Solves client :=
  fun h => deadline_fails ((Harmonia.Distributed.Semantics.Bounded.Histories.bridge spec task client).mpr ⟨covered,h⟩)

-- Report an actual, successful observation at each challenge, omitting
-- another actual observation. A right domain and no fake hits do not suffice.
def filtered : Reading (Candidate model) (Bool × Unit) Bool (List Bool) :=
  ⟨⟨actual.game.required,fun _ z v => out (sample z.1 true) = v⟩,Prod.fst⟩

theorem reports_real (z : Bool × Unit) (v : List Bool)
    (h : filtered.game.result client z v) : actual.game.result client z v :=
  ⟨sample z.1 true,admitted z.1 true,h⟩

theorem spurious_pass : Pass spec filtered client := by
  refine ⟨covered, fun z _ => ⟨⟨_,rfl⟩,?_⟩⟩
  rintro _ rfl
  exact ⟨List.prefix_refl _,rfl⟩

theorem multiplicity (x : Bool) :
    (out (sample x false)).head? = (out (sample x true)).head? ∧
    out (sample x false) ≠ out (sample x true) :=
  ⟨rfl,fun h => (misses x).2 h⟩

theorem vacuity (r : Reading (Candidate model) (Bool × Unit) Bool (List Bool))
    (stop : ∀ v, ¬ r.game.result client (false,()) v)
    (req : r.game.required (false,())) : ¬ Pass spec r client := by
  intro h
  obtain ⟨v,hv⟩ := (h.2 _ req).1
  exact stop v hv

theorem no_inputs : ¬ Pass {spec with domain := fun _ => False} actual client := by
  rintro ⟨⟨⟨_,h⟩,_⟩,_⟩
  exact h
end HarmoniaTests.Platform.Delivery

namespace HarmoniaTests.Platform.Delivery
open Harmonia.CS Harmonia.Models Harmonia.Distributed.Semantics.Bounded
open Harmonia.Distributed.FIFO

/-- A real step accepts, passes or delivers. A pass consumes an upstream
item and acceptance creates one. No uncounted idle step. -/
theorem accounting {α : Type} {s t : Serial α} {xs}
    (run : Execution serialSystem s xs t) :
    xs.length + t.up.length =
    2 * (acceptedItems (projectedObservations id xs)).length +
      (deliveredItems (projectedObservations id xs)).length + s.up.length := by
  induction run with
  | nil => simp [acceptedItems,deliveredItems,projectedObservations_nil]
  | cons step _ ih =>
    change SerialStep _ _ _ at step
    cases step <;>
      simp [projectedObservations_cons,acceptedItems,deliveredItems] at ih ⊢ <;> omega

/-- Bound in actual serial steps, conditional on the accepted word.
No claim about scheduling, elapsed time or the occurrence of a next step. -/
theorem enough {α : Type} {xs} {t : Serial α}
    (run : Execution serialSystem ⟨[],[]⟩ xs t)
    (budget : 3 * (acceptedItems (projectedObservations id xs)).length ≤ xs.length) :
    deliveredItems (projectedObservations id xs) =
      acceptedItems (projectedObservations id xs) := by
  have count := accounting run
  simp only [List.length_nil,Nat.add_zero] at count
  have path : VisibleTrace serialSystem id (projectedObservations id xs) :=
    ⟨_,_,_,rfl,run,rfl⟩
  obtain ⟨r,e⟩ := ideal_delivery_prefix ((Expansion.exact_language _).mp path)
  have l := congrArg List.length e
  rw [List.length_append] at l
  have z : r.length = 0 := by omega
  rw [List.length_eq_zero_iff.mp z,List.append_nil] at e
  exact e

def six : FiniteTask Bool Unit (Serial Bool) Unit (Option (Event Bool)) (List Bool) :=
  { task with assumption := fun x _ h =>
      h.labels.length = 6 ∧ acceptedItems (word h) = [x,x] }

theorem six_pass : Pass spec (Harmonia.Distributed.Semantics.Bounded.Histories.image six) client := by
  refine ⟨covered,?_⟩
  rintro ⟨x,⟨⟩⟩ _
  have witness : (six.claim client).Admits x () (sample x true) :=
    ⟨trivial,(admitted x true).2.1,rfl,rfl⟩
  refine ⟨⟨_,sample x true,witness,rfl⟩,?_⟩
  rintro _ ⟨h,⟨_,⟨init,steps⟩,len,acc⟩,rfl⟩
  change h.first = ⟨[],[]⟩ at init
  have path := History.execution (T := serialSystem) steps
  rw [init] at path
  have enoughTime : 3 * (acceptedItems (word h)).length ≤ h.labels.length := by
    rw [len,acc]
    exact Nat.le_refl 6
  have done : out h = [x,x] := (enough path enoughTime).trans acc
  change out h <+: [x,x] ∧ out h = [x,x]
  rw [done]
  exact ⟨List.prefix_refl _,rfl⟩

theorem five_may_miss (x : Bool) :
    ∃ h : H, (task.claim client).Admits x () h ∧ h.labels.length = 5 ∧ out h ≠ [x,x] := by
  let h : H := .cons ⟨[],[]⟩ () (some (.accept x))
    (.cons ⟨[x],[]⟩ () none
    (.cons ⟨[],[x]⟩ () (some (.deliver x))
    (.cons ⟨[],[]⟩ () (some (.accept x))
    (.cons ⟨[x],[]⟩ () none (.nil ⟨[],[x]⟩)))))
  exact ⟨h,⟨trivial,⟨rfl,SerialStep.accept,SerialStep.pass,SerialStep.deliver,
    SerialStep.accept,SerialStep.pass,trivial⟩,by change 5 ≤ 6; decide,rfl⟩,rfl,(misses x).2⟩
end HarmoniaTests.Platform.Delivery
