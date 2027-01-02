import Harmonia.Distributed.Semantics.Buffered.Keyed
import Harmonia.Distributed.Algorithms.FloodSet.Keyed
import Harmonia.Distributed.Core.Joint

namespace HarmoniaTests.Platform.JoinExamples
open Harmonia.CS.Keyed Harmonia.Distributed.Core
section

universe u v w z
variable {X : Type u} {Y : Type v} {K : Type w} {Z : Type z}
variable (R : X → Y → Prop) (l : X → K) (r : Y → K)

/-- Tags used by at least one legal pair. -/
def Live (k : K) := ∃ x y, R x y ∧ l x = k

/-- Exactly which dictionary compressions remain lossless? Only distinguish
    keys occurring in the fixed background. This is not a wire-cost theorem. -/
theorem compress (h : Exact R l r) (f : K → Z) :
    Exact R (f ∘ l) (f ∘ r) ↔
      ∀ i j, Live R l i → Live R l j → f i = f j → i = j := by
  obtain ⟨labels,splice⟩ := (criterion R l r).mp h
  constructor
  · rintro small _ _ ⟨x,b,xb,rfl⟩ ⟨a,y,ay,rfl⟩ same
    have xy : R x y := (small x y).mpr
      ⟨⟨b,xb⟩,⟨a,ay⟩,same.trans (congrArg f (labels a y ay))⟩
    exact (labels x y xy).trans (labels a y ay).symm
  · intro inj
    apply (criterion _ _ _).mpr
    exact ⟨fun x y xy => congrArg f (labels x y xy),
      fun x b a y xb ay eq => splice x b a y xb ay
        (inj _ _ ⟨x,b,xb,rfl⟩ ⟨a,y,ay,labels a y ay⟩ eq)⟩

/-- For two supported rows, a common column means an actual element of Y
    with both incidences in R. Row identity is not required. -/
theorem common_column (h : Exact R l r) {x x' : X} {y : Y} (xy : R x y) (support : ∃ b, R x' b) :
    l x = l x' ↔ ∃ b, R x b ∧ R x' b := by
  constructor
  · intro e
    -- x' also needs support. Key equality alone would not give it.
    exact ⟨y,xy,(h x' y).mpr ⟨support,⟨x,xy⟩,
      e.symm.trans ((h x y).mp xy).2.2⟩⟩
  · rintro ⟨b,u,v⟩
    exact ((h x b).mp u).2.2.trans ((h x' b).mp v).2.2.symm

/-- On support, each exact deterministic equality scheme induces
    the same row partition. -/
theorem same_partition (h : Exact R l r) {a : X → Z} {b : Y → Z}
    (g : Exact R a b) {x x' : X} {y y' : Y} (xy : R x y) (xy' : R x' y') :
    l x = l x' ↔ a x = a x' :=
  (common_column _ _ _ h xy ⟨y',xy'⟩).trans (common_column _ _ _ g xy ⟨y',xy'⟩).symm

end

/-- The existing unary product check is the constant-key case.
    Both coordinates use one common carrier here. -/
theorem unit_iff {X : Type} (R : X → X → Prop) :
    Exact R (fun _ => ()) (fun _ => ()) ↔
      Joint.Rectangular (X := fun _ : Bool => X) (fun z => R (z false) (z true)) := by
  constructor
  · intro h z views
    obtain ⟨u,hu,eu⟩ := views false
    obtain ⟨v,hv,ev⟩ := views true
    change u false = z false at eu
    change v true = z true at ev
    rw [← eu, ← ev]
    exact (h _ _).mpr ⟨⟨_,hu⟩,⟨_,hv⟩,rfl⟩
  · intro h x y
    constructor
    · intro xy
      exact ⟨⟨y,xy⟩,⟨x,xy⟩,rfl⟩
    · rintro ⟨⟨b,hb⟩,⟨a,ha⟩,_⟩
      apply h (fun i => if i then y else x)
      intro i
      cases i
      · exact ⟨(fun i => if i then b else x),hb,rfl⟩
      · exact ⟨(fun i => if i then y else a),ha,rfl⟩

-- A three-corner relation cannot be reconstructed by deterministic equality tags.
theorem missing_corner {K : Type} (l r : Bool → K) :
    ¬ Exact (fun x y : Bool => x = false ∨ y = false) l r := by
  intro h
  obtain ⟨sound, splice⟩ := (criterion _ _ _).mp h
  have a := sound true false (Or.inr rfl)
  have b := sound false false (Or.inl rfl)
  have c := sound false true (Or.inl rfl)
  have bad := splice true false false true (Or.inr rfl) (Or.inl rfl)
    (a.trans (b.symm.trans c))
  cases bad with
  | inl e => cases e
  | inr e => cases e

namespace Flood
open Harmonia.Models.FloodSet.Three Harmonia.Models.FloodSet.Three.Keyed

theorem split_bits :
    ¬ BitPair true false true ∧ BitPair false false true ∧
    Rebuild (BitPair true) (fun _ => ()) (fun _ => ()) false true := by
  refine ⟨?_, ⟨_,first_legal false true⟩, ⟨⟨false,_,grouped_legal false⟩,
    ⟨true,_,grouped_legal true⟩, rfl⟩⟩
  rintro ⟨_,h⟩
  cases grouped_equal h

theorem no_collapse {K : Type} (tag : Bool → K) :
    Exact (BitPair true) tag tag ↔ ∀ x y, tag x = tag y → x = y := by
  constructor
  · intro h x y e
    obtain ⟨_,step⟩ := (h x y).mpr ⟨⟨x,_,grouped_legal x⟩,⟨y,_,grouped_legal y⟩,e⟩
    exact grouped_equal step
  · intro inj
    exact (compress _ _ _ grouped tag).mpr (fun x y _ _ => inj x y)

end Flood

namespace Buffer
open Harmonia.Distributed Harmonia.Models.Buffered Harmonia.Models.Buffered.Keyed
def c : Config Bool := ⟨[false], by simp⟩
abbrev M := Member c
def i : M := ⟨false,by simp [c]⟩
abbrev D := Bool × Bool
abbrev S := State M D Unit Unit Bool
abbrev E := Transmission M Unit Bool
def send (b : Bool) : Outgoing M Unit Bool := ⟨i,(),b⟩
def packet (id : Nat) (b : Bool) : E := ⟨id,⟨i,i,(),b⟩⟩

/-- A process publishes two messages. On reception it records the payload
    and its chosen reply, then sends precisely its chosen bit. -/
def p : Protocol M D Unit Unit Bool Unit Unit where
  initial _ d _ := d = (false,false)
  react _ _ _ input d _ outs := match input with
    | .scheduled _ => d = (false,false) ∧ outs = [send false,send true]
    | .message msg => d.1 = msg.payload ∧ outs = [send d.2]
  crashReset _ _ := ()
  recover _ := ()

def initial : S := ⟨fun _ => ⟨(false,false),(),.running⟩,[],0⟩
def pool : S :=
  ⟨setNode initial.nodes i ⟨(false,false),(),.running⟩,[packet 0 false,packet 1 true],2⟩
def boot : Label M Unit Bool Unit Unit := .process i (.local ()) [send false,send true]

theorem reachable : Harmonia.CS.Reachable (system c p .omission) pool := by
  have root : (system c p .omission).init initial := ⟨rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
  have go : Step c p .omission initial boot pool :=
    .process (actor := i) (d := (false,false)) (v := ()) rfl ⟨rfl,rfl⟩ (.refl _)
  exact .step (.init root) (a := boot) (o := boot) ⟨go,rfl⟩

def offer (x y : Bool) : Offer M D Unit Unit Bool :=
  ⟨⟨i,i,(),x⟩,[send y],(x,y),()⟩
def dispatch (x y : Bool) : Dispatch M Unit Bool :=
  ⟨if x then packet 1 true else packet 0 false, [send y],
    [if x then packet 0 false else packet 1 true, packet 2 y],3⟩

theorem real (x y : Bool) :
    LocalPair p pool (offer x y) (dispatch x y) := by
  cases x
  · exact ⟨⟨rfl,rfl,rfl⟩,⟨[packet 1 true],.refl _,.refl _⟩,rfl,rfl,rfl⟩
  · exact ⟨⟨rfl,rfl,rfl⟩,⟨[packet 0 false],List.Perm.swap _ _ [],.refl _⟩,rfl,rfl,rfl⟩

def applyPair (x y : Bool) (b : Dispatch M Unit Bool) : S :=
  ⟨setNode pool.nodes i ⟨(x,y),(),.running⟩,b.pool,b.next⟩

/-- Positive and negative results at the original Step boundary, even
    allowing the implementation to search for another reaction. -/
theorem actual_iff (x y a b : Bool) :
    Step c p .omission pool (.deliver (dispatch a b).e [send b])
      (applyPair x y (dispatch a b)) ↔ x = a ∧ y = b := by
  constructor
  · intro h
    obtain ⟨msg,sent,d,v,actor,_,⟨rfl,rfl⟩,frame,_⟩ := project h
    cases a <;> simp [dispatch,applyPair,packet] at frame actor
    all_goals
      have same := congrArg Local.durable (congrFun frame i)
      simp only [setNode_self] at same
      change (x,y) = d at same
      rw [← same] at actor
      simpa [p,send,eq_comm] using actor.2
  · rintro ⟨rfl,rfl⟩
    exact (to_step p pool _ _ _ _).mpr
      ⟨offer x y,(delivery p pool _ _).mp (real x y),rfl⟩

theorem envelope_only :
    Rebuild (LocalPair p pool) (fun a => a.msg) (fun b => b.e.envelope)
      (offer false false) (dispatch false true) ∧
    ¬ Step c p .omission pool (.deliver (packet 0 false) [send true])
      (applyPair false false (dispatch false true)) :=
  ⟨⟨⟨_,real false false⟩,⟨_,real false true⟩,rfl⟩,
    fun h => Bool.noConfusion (((actual_iff false false false true).mp h).2)⟩

theorem list_only :
    Rebuild (LocalPair p pool) (fun a => a.sent) (fun b => b.outs)
      (offer false false) (dispatch true false) ∧
    ¬ Step c p .omission pool (.deliver (packet 1 true) [send false])
      (applyPair false false (dispatch true false)) :=
  ⟨⟨⟨_,real false false⟩,⟨_,real true false⟩,rfl⟩,
    fun h => Bool.noConfusion (((actual_iff false false true false).mp h).1)⟩

/-- Four distinct keys are forced even if the two replacement functions
    are chosen independently. This lower bound concerns these four records. -/
theorem separate {W : Type} (f : Offer M D Unit Unit Bool → W)
    (g : Dispatch M Unit Bool → W) (exactKeys : Exact (LocalPair p pool) f g)
    (x y a b : Bool) (equal : f (offer x y) = f (offer a b)) : x = a ∧ y = b := by
  have eq := (same_partition _ _ _ (delivery p pool) exactKeys
    (real x y) (real a b)).mpr equal
  simpa [left,offer,send] using eq

theorem stale_counter : ¬ LocalPair p pool (offer false false)
    {dispatch false false with next := 2} := fun h => (by decide : (2:Nat) ≠ 3) h.2.2.1

theorem wrong_occurrence :
    left (offer false false) = right {dispatch false false with e := packet 9 false} ∧
    ¬ LocalPair p pool (offer false false) {dispatch false false with e := packet 9 false} := by
  refine ⟨rfl,?_⟩
  rintro ⟨_,⟨_,take,_⟩,_⟩
  have mem := take.symm.subset List.mem_cons_self
  simp [pool,packet] at mem

theorem same_label :
    Step c p .omission pool (.deliver (packet 0 false) [send true])
      (applyPair false true (dispatch false true)) ∧
    ¬ Step c p .omission pool (.deliver (packet 0 false) [send true])
      (applyPair false false (dispatch false true)) :=
  ⟨(actual_iff false true false true).mpr ⟨rfl,rfl⟩,envelope_only.2⟩

end Buffer
end HarmoniaTests.Platform.JoinExamples
