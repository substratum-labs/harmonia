import Harmonia.Examples.Distributed
import Harmonia.Distributed
namespace Harmonia.Distributed.Tests.Traces
open Harmonia.Distributed Harmonia.Distributed.Examples
theorem initial_witness : ∃ s, (system pair counting .crashRecovery).init s := ⟨start,initial⟩
theorem inflight : Foundation.Execution (system pair counting .crashRecovery) start
    [(sendLabel,sendLabel),(.crash right,.crash right),(.recover right,.recover right),
     (.deliver e0 [],.deliver e0 [])] deliveredState := send_crash_recover_deliver
theorem duplicate_twice : Foundation.Execution (system pair counting .omission) start
    [(sendLabel,sendLabel),(.duplicate e0,.duplicate e0),(.deliver e1 [],.deliver e1 []),
     (.deliver e0 [],.deliver e0 [])] twiceState := duplicated_delivery
theorem duplicated_count : (twiceState.nodes right).durable = 2 := by decide
theorem volatile_lost : (lostState.nodes right).durable = 1 ∧ (lostState.nodes right).volatile = 0 := by decide
theorem rebuilt : (rebuiltState.nodes right).durable = 1 ∧ (rebuiltState.nodes right).volatile = 1 := by decide
end Harmonia.Distributed.Tests.Traces
namespace Harmonia.Distributed.Tests.Traces
open Harmonia.Distributed Harmonia.Distributed.Examples
theorem retry_trace : Foundation.Execution (system pair counting .reliable) start
  [(sendLabel,sendLabel),(sendLabel,sendLabel),(.deliver e1 [],.deliver e1 []),
   (.deliver e0 [],.deliver e0 [])] retryTwice := retry_delivery
theorem third_frame : (tripleAfter.nodes third).durable = 0 := by decide
theorem raw_malformed_replay : ∃ t r, Step pair counting .reliable malformed (.deliver e0 []) t ∧
    Step pair counting .reliable t (.deliver e0 []) r := malformed_replay
end Harmonia.Distributed.Tests.Traces
namespace Harmonia.Distributed.Tests.Traces
open Harmonia.Distributed Harmonia.Distributed.Examples
theorem inflight_survives : crashedState.pending = sentState.pending ∧ recoveredState.pending = sentState.pending := ⟨rfl,rfl⟩
theorem durable_trace : Foundation.Execution (system pair counting .crashRecovery) start
  [(sendLabel,sendLabel),(.deliver e0 [],.deliver e0 []),(.crash right,.crash right),
   (.recover right,.recover right)] rebuiltState := durable_recovery_trace
theorem duplicate_identity : e1.envelope = e0.envelope ∧ e1.tid ≠ e0.tid := ⟨rfl,by decide⟩
theorem reliable_retry_ids : retryState.pending.map (fun e => (e.tid,e.envelope.logical)) = [(0,7),(1,7)] := rfl
theorem peer_running_timeout : Step pair counting .reliable start (.process left (.timeout ()) [])
    ⟨setNode start.nodes left ⟨0,1,.running⟩,[],0⟩ ∧ (start.nodes right).status = .running :=
  ⟨.process rfl ⟨rfl,rfl,rfl⟩ (.refl _),rfl⟩
theorem nonhead_drop : Step pair counting .omission retryState (.drop e1)
    ⟨retryState.nodes,[e0],2⟩ := .drop rfl (List.Perm.swap e1 e0 [])
def reorderedState : S := ⟨retryState.nodes,[e1,e0],2⟩
theorem reordered_eq : PoolEq retryState reorderedState := ⟨rfl,rfl,List.Perm.swap e1 e0 []⟩
theorem reordered_receive : ∃ t, Step pair counting .reliable reorderedState (.deliver e1 []) t ∧ PoolEq retryOnce t :=
  Step.permutation_lift reordered_eq nonhead_receive

theorem sent_reachable : Foundation.Reachable (system pair counting .reliable) sentState :=
  .step (a := sendLabel) (.init initial) ⟨send_step,rfl⟩
theorem no_spent_replay (r : S) : ¬ Step pair counting .reliable receivedState (.deliver e0 []) r :=
  Step.no_replay_reachable sent_reachable first_receive
theorem malformed_not_reachable : ¬ Foundation.Reachable (system pair counting .reliable) malformed := by
  intro hr
  have hw := reachable_wf hr
  simp [WF,malformed] at hw

theorem receive_keeps_sender : receivedState.nodes left = sentState.nodes left :=
  Step.frame (first_receive (f := .reliable)) left (by decide)
theorem third_unchanged_send : tripleSent.nodes third = tripleStart.nodes third :=
  Step.frame (triple_send (f := .reliable)) third (by decide)
theorem third_unchanged_receive : tripleReceived.nodes third = tripleSent.nodes third :=
  Step.frame (triple_receive (f := .reliable)) third (by decide)
theorem third_unchanged_crash : tripleLost.nodes third = tripleReceived.nodes third :=
  Step.frame triple_crash third (by decide)
theorem third_unchanged_recover : tripleAfter.nodes third = tripleLost.nodes third :=
  Step.frame triple_recover third (by decide)

theorem self_send : Step pair counting .reliable start (.process left (.local left) [⟨left,7,()⟩])
    ⟨setNode start.nodes left ⟨1,1,.running⟩,[⟨0,⟨left,left,7,()⟩⟩],1⟩ :=
  .process rfl ⟨rfl,rfl,rfl⟩ (.refl _)
def multi : Protocol M Nat Nat Nat Unit Unit Unit where
  initial _ d v := d=0 ∧ v=0
  react _ d v _ d' v' outs := d'=d ∧ v'=v ∧ outs=[⟨left,7,()⟩,⟨right,7,()⟩]
  crashReset _ _ := 0
  recover := id
theorem multiple_sends : Step pair multi .reliable start (.process left (.local ()) [⟨left,7,()⟩,⟨right,7,()⟩])
    ⟨setNode start.nodes left ⟨0,0,.running⟩,[⟨0,⟨left,left,7,()⟩⟩,⟨1,⟨left,right,7,()⟩⟩],2⟩ :=
  .process rfl ⟨rfl,rfl,rfl⟩ (.refl _)
def nondeterministic : Protocol M Nat Nat Nat Unit Unit Unit where
  initial _ d v := d=0 ∧ v=0
  react _ d v _ d' v' outs := (d'=d ∨ d'=d+1) ∧ v'=v ∧ outs=[]
  crashReset _ _ := 0
  recover := id
theorem choice_zero : Step pair nondeterministic .reliable start (.process left (.local ()) [])
    ⟨setNode start.nodes left ⟨0,0,.running⟩,[],0⟩ := .process rfl ⟨.inl rfl,rfl,rfl⟩ (.refl _)
theorem choice_one : Step pair nondeterministic .reliable start (.process left (.local ()) [])
    ⟨setNode start.nodes left ⟨1,0,.running⟩,[],0⟩ := .process rfl ⟨.inr rfl,rfl,rfl⟩ (.refl _)
theorem choices_differ : (setNode start.nodes left ⟨0,0,.running⟩ left).durable ≠
    (setNode start.nodes left ⟨1,0,.running⟩ left).durable := by decide
end Harmonia.Distributed.Tests.Traces

namespace Harmonia.Distributed.FIFO.Tests
open Harmonia.Foundation

def first : Packet Nat := ⟨0, 7⟩
def second : Packet Nat := ⟨1, 7⟩

theorem distinct : first.payload = second.payload ∧ first.seq ≠ second.seq :=
  ⟨rfl, by decide⟩

def early : State Nat := ⟨[first, second], [], [first], [second], false, true⟩
def replay : State Nat := ⟨[first, second], [first], [], [first], true, true⟩
def doneState : State Nat := ⟨[first, second], [first, second], [], [], true, true⟩

abbrev Label := Unit × Option (Event (Packet Nat))

def arrival : List Label :=
  [((), some (.accept first)), ((), some (.accept second)), ((), none), ((), none)]

theorem nonhead : Execution concrete initial arrival early :=
  .cons (Step.accept 7 rfl) (.cons (Step.accept 7 rfl) (.cons (Step.txCrash rfl)
    (.cons (Step.receive [first] [] second rfl rfl) .nil)))

theorem skip_refused (t : State Nat) : ¬ Step early (some (.deliver second)) t := by
  intro h
  cases h with
  | commit _ _ _ _ _ hseq => cases hseq

def restart : List Label :=
  [((), none), ((), none), ((), none), ((), none), ((), some (.deliver first)),
   ((), none), ((), none), ((), none), ((), none)]

theorem crash_before_and_after : Execution concrete early restart replay :=
  .cons (Step.rxCrash rfl) (.cons (Step.rxRecover rfl) (.cons (Step.txRecover rfl)
    (.cons (Step.receive [] [] first rfl rfl) (.cons (Step.commit [] [] first rfl rfl rfl)
    (.cons (Step.rxCrash rfl) (.cons (Step.rxRecover rfl) (.cons (Step.retry first rfl (by decide))
    (.cons (Step.receive [] [] first rfl rfl) .nil))))))))

theorem duplicate_refused (t : State Nat) : ¬ Step replay (some (.deliver first)) t := by
  intro h
  cases h with
  | commit _ _ _ _ _ hseq => cases hseq

def finishLabels : List Label :=
  [((), none), ((), none), ((), none), ((), none), ((), none), ((), some (.deliver second))]

theorem successful : Execution concrete replay finishLabels doneState :=
  .cons (Step.discard [] [] first rfl rfl (by decide))
    (.cons (Step.retry second rfl (by decide)) (.cons (Step.duplicate second (by decide))
    (.cons (Step.drop [second] [] second rfl) (.cons (Step.receive [] [] second rfl rfl)
    (.cons (Step.commit [] [] second rfl rfl rfl) .nil)))))

theorem projected : VisibleTrace (ideal (α := Packet Nat)) some
    [.accept first, .accept second, .deliver first, .deliver second] :=
  trace_inclusion ⟨initial, _, doneState, rfl,
    (nonhead.append crash_before_and_after).append successful, rfl⟩

theorem safe {s : State Nat} (h : Reachable concrete s) : s.delivered <+: s.accepted :=
  delivered_prefix h

theorem serial {w : List (Event Nat)} (h : VisibleTrace serialSystem id w) :
    VisibleTrace ideal some w := serial_trace_inclusion h

end Harmonia.Distributed.FIFO.Tests

namespace Harmonia.Distributed.Information.Tests

def visible := SameView (id : Bool → Bool) Eq
def hidden := SameView (fun _ : Bool => ()) Eq

theorem hidden_equivalence : Equivalence hidden :=
  sameView_equivalence _ ⟨Eq.refl, Eq.symm, Eq.trans⟩

theorem strict_refinement : Refines visible hidden ∧ ¬ Refines hidden visible := by
  refine ⟨refines_iff_knows.mpr (fun _ _ k y _ => k y rfl), ?_⟩
  intro h
  have k : Knows visible (fun y => true = y) true := fun _ e => e
  exact Bool.noConfusion (h.knows k false rfl)

theorem no_successors :
    ∃ P : Bool → Prop, Knows (fun _ _ => False) P true ∧ ¬ P true :=
  ⟨fun _ => False, fun _ e => e, fun h => h⟩

/-- Only the true world decides, even though both worlds have the same view. -/
def decides (x a : Bool) : Prop := x = true ∧ a = true

theorem compatible : Agrees hidden decides :=
  agrees_of_view (view := fun _ : Bool => ()) (E := Eq) (rule := fun _ a => a = true)
    (fun _ _ e => e) (fun _ _ d => d.2) (fun _ _ _ _ _ ha hb => ha.trans hb.symm)

theorem compatibility_without_existence :
    decides true true ∧ Knows hidden (fun y => ∀ b, decides y b → true = b) true ∧
    ¬ Knows hidden (fun y => ∃ b, decides y b) true := by
  refine ⟨⟨rfl, rfl⟩, agrees_iff_knows.mp compatible ⟨rfl, rfl⟩, ?_⟩
  intro k
  obtain ⟨_, e, _⟩ := k false rfl
  exact Bool.noConfusion e

theorem necessary_but_unknown :
    (∀ x a, decides x a → x = a) ∧ ¬ Knows hidden (fun y => y = true) true :=
  ⟨fun _ _ d => d.1.trans d.2.symm, fun k => Bool.noConfusion (k false rfl)⟩

theorem visible_precondition {x a : Bool} (d : decides x a) :
    Knows visible (fun y => y = a) x :=
  knows_precondition (D := decides) (Q := fun b y => y = b)
    (fun x y _ e h => ⟨(show x = y from e).symm.trans h.1, h.2⟩)
    (fun _ _ h => h.1.trans h.2.symm) d

theorem conflicting_answers : ¬ Agrees hidden (fun x a => x = a) := by
  intro h
  have k := agrees_iff_knows.mp h (x := true) rfl
  exact Bool.noConfusion (k false rfl false rfl)

end Harmonia.Distributed.Information.Tests

namespace Harmonia.Distributed.History.Tests
open Register

/-- Even an identical record cannot occur twice. -/
theorem duplicate (x : Operation) : ¬ WellFormed [x, x] := by
  simp [WellFormed, Separate]

theorem reversed : ¬ WellFormed [{ newRead with response := 0 }] := by
  simp [WellFormed, newRead]

theorem reused_endpoint : ¬ WellFormed [newRead, { oldRead with invoke := 2 }] := by
  simp [WellFormed, Separate, newRead, oldRead]

theorem client_overlap : ¬ WellFormed [writeOne, { newRead with client := 0 }] := by
  simp [WellFormed, Separate, Before, writeOne, newRead]

/-- A different client reads zero strictly after the assignment of one. -/
def lateRead : Operation := { oldRead with invoke := 6, response := 7 }

theorem stale_serializable : Serializable step 0 [writeOne, lateRead] := by
  refine ⟨?_, [lateRead, writeOne], List.Perm.swap _ _ _, ?_, ?_⟩
  · simp [WellFormed, Separate, writeOne, lateRead, oldRead]
  · simp [Extends, Program, lateRead, oldRead, writeOne]
  · exact ⟨0, ⟨rfl, rfl⟩, 1, ⟨rfl, rfl⟩, trivial⟩

theorem stale_rejected : ¬ Linearizable step 0 [writeOne, lateRead] := by
  intro h
  have shape : SWMR [writeOne, lateRead] := by
    refine ⟨h.1, 0, 0, ?_⟩
    simp [writeOne, lateRead, oldRead]
  have bad := (atomic_regular ⟨shape, h⟩).2 lateRead (by simp) rfl
  simp [Allowed, Latest, Before, writeOne, lateRead, oldRead] at bad

theorem overlap_strict : Safe 0 garbage ∧ ¬ Regular 0 garbage := garbage_separation

theorem inversion_strict : Regular 0 inversion ∧ ¬ Atomic 0 inversion := inversion_separation

/-- Filtering retains both calls in order across an unrelated write. -/
theorem interleaved :
    project 0 [newRead, { writeOne with object := 1 }, oldRead] = [newRead, oldRead] := rfl

theorem reordered :
    [1,2].Perm [2,1] ∧
    run (fun _ x : Nat => x) 0 [1,2] ≠ run (fun _ x : Nat => x) 0 [2,1] :=
  ⟨List.Perm.swap _ _ _, noncommuting⟩

end Harmonia.Distributed.History.Tests

namespace Harmonia.Distributed.Ballots.Tests
variable {N V : Type} {l : Log N V} {P A : List N → Prop}

/-- A promise cannot hide a lower acceptance by placing it at the reply instant. -/
theorem simultaneous_vote {p : List N} {n : N} {x y : V} (r : Prepare l p 7 y)
    (mem : n ∈ p) : ¬ l.vote n 6 x (r.time n) := by
  intro vote
  exact (by decide : ¬ 7 ≤ 6) (r.promise n mem 6 x _ vote (Nat.le_refl _))

/-- A silent reply at an intersection rules out the alleged lower decision. -/
theorem silent_intersection {p : List N} {x y : V} (r : Prepare l p 8 y)
    (hp : P p) (cross : Cross P A) (silent : ∀ n ∈ p, r.reply n = none) :
    ¬ Chosen A l 2 x := by
  rintro ⟨a, ha, _, votes⟩
  obtain ⟨n, hn, mem⟩ := cross p a hp ha
  obtain ⟨_, vote⟩ := votes n mem
  obtain ⟨_, _, rep, _⟩ := r.covers hn vote (by decide)
  rw [silent n hn] at rep
  contradiction

theorem split_without_overlap : ∃ (P A : List Bool → Prop) (h : Log Bool Bool),
    Valid P h ∧ ¬ Cross P A ∧ Chosen A h 0 false ∧ Chosen A h 1 true := split_decisions

theorem same_phase_disjoint : ∃ (P A : List (Bool × Bool) → Prop),
    Cross P A ∧ DisjointPair P ∧ DisjointPair A := grid_quorums

theorem later_proposal_bound {h : Log Nat V} {x y : V} (valid : Valid (Majority [0,1,2] 1)
    h) (chosen : Chosen (Majority [0,1,2] 1) h 1 x)
    (proposal : h.proposal 99 y) : y = x :=
  later valid (majority_cross (by decide)) chosen (by decide) proposal

/-- A completely empty history authorizes neither conclusion. -/
theorem absent_votes (A : List Nat → Prop) :
    let logs : Unit → Log Nat Bool := fun _ => ⟨fun _ _ => False, fun _ _ _ _ => False⟩
    ¬ Commit A logs ∧ ¬ Abort A logs := by
  intro logs
  have absent : ∀ b v, ¬ Chosen A (logs ()) b v := by
    rintro b v ⟨a, _, ne, votes⟩
    obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil a ne
    obtain ⟨_, bad⟩ := votes n hn
    exact bad
  exact unresolved (i := ()) (fun b => absent b true) (fun _ b => absent b false)

theorem repaired_read {D : Tags.Store N} (m : Tags.Durable D) (i : Cross P A)
    (r : Tags.Read P A D 0 4 10) (q : Tags.Query P D 5 9) : False :=
  (by decide : ¬ 10 ≤ 9) (Tags.read_query m i r q (by decide))

theorem unprotected_read : ∃ (Q : List Nat → Prop) (D : Tags.Store Nat),
    Cross Q Q ∧ Tags.Durable D ∧ Tags.Query Q D 0 1 ∧ Tags.Query Q D 1 0 ∧
    ¬ Tags.Publish Q D 0 1 := Tags.without_write_back

theorem stale_request :
    let s := Fencing.recover (Fencing.crash (Fencing.applyRequest ⟨2,0,.running⟩ 5))
    s.durable = 5 ∧ Fencing.applyRequest s 4 = s ∧ Fencing.Allows s 5 := by
  exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩

end Harmonia.Distributed.Ballots.Tests
