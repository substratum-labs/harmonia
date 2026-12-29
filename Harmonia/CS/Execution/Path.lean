import Harmonia.CS.Execution.History

/-!
# Paths and coherent finite histories

An empty slot ends the path permanently. Cutting a snapshot at its own
index bounds its size, so coherence also excludes hidden extra events.
-/
namespace Harmonia.CS.Execution

open Harmonia.CS Harmonia.Models

variable {S A O : Type}

/-- A starting state and a possibly infinite sequence of labeled transitions. -/
structure Path (S A O : Type) where
  start : S
  ev : Nat → Option (A × O × S)
  stop : ∀ i, ev i = none → ev (i + 1) = none

namespace Path

variable (p : Path S A O) (T : TransitionSystem S A O)

/-- State before slot `i`, held fixed after termination. -/
def st : Nat → S
  | 0 => p.start
  | i + 1 => match p.ev i with
    | none => st i
    | some (_, _, s) => s

/-- Read at most `n` events starting at slot `i`. -/
def seg (i : Nat) : Nat → History S A O
  | 0 => .nil (p.st i)
  | n + 1 => match p.ev i with
    | none => .nil (p.st i)
    | some (a, o, _) => .cons (p.st i) a o (seg (i + 1) n)

theorem seg_first (i n : Nat) : (p.seg i n).first = p.st i := by
  cases n with
  | zero => rfl
  | succ n => rw [seg]; cases p.ev i <;> rfl

def LegalFrom (i : Nat) := ∀ j, i ≤ j → ∀ a o t, p.ev j = some (a, o, t) → T.step (p.st j) a o t

def Valid := T.init p.start ∧ p.LegalFrom T 0

theorem forward (n i : Nat) (h : p.LegalFrom T i) : (p.seg i n).Every T.step := by
  induction n generalizing i with
  | zero => exact True.intro
  | succ n ih =>
    rw [seg]
    cases e : p.ev i with
    | none => exact True.intro
    | some x =>
      obtain ⟨a, o, t⟩ := x
      exact ⟨by rw [seg_first, st, e]; exact h i (Nat.le_refl i) a o t e,
        ih (i + 1) (fun j hj => h j (Nat.le_trans (Nat.le_succ i) hj))⟩

theorem absent (i j : Nat) (h : i ≤ j) (e : p.ev i = none) : p.ev j = none := by
  induction h with
  | refl => exact e
  | step _ ih => exact p.stop _ ih

/-- Legality on all finite segments witnesses the step at any occupied slot. -/
theorem backward (j i : Nat) (hij : i ≤ j) (h : ∀ n, (p.seg i n).Every T.step)
    (a : A) (o : O) (t : S) (e : p.ev j = some (a, o, t)) : T.step (p.st j) a o t := by
  revert i
  suffices aux : ∀ k i, i + k = j → (∀ n, (p.seg i n).Every T.step) → T.step (p.st j) a o t from
    fun i hi hn => aux (j - i) i (Nat.add_sub_of_le hi) hn
  intro k
  induction k with
  | zero =>
    intro i eq hn
    have h1 := hn 1
    rw [Nat.add_zero] at eq
    subst i
    rw [seg, e] at h1
    have ht : T.step (p.st j) a o (p.seg (j + 1) 0).first := h1.1
    rw [seg_first, st, e] at ht
    exact ht
  | succ k hk =>
    intro i eq hn
    cases ex : p.ev i with
    | none =>
      have z := p.absent i j (by omega) ex
      rw [e] at z
      contradiction
    | some x =>
      apply hk (i + 1) (by omega)
      intro n
      have h1 := hn (n + 1)
      rw [seg, ex] at h1
      exact h1.2

theorem valid_iff : p.Valid T ↔ ∀ n, (p.seg 0 n).Valid T := by
  constructor
  · intro h n
    exact ⟨by rw [seg_first]; exact h.1, p.forward T n 0 h.2⟩
  · intro h
    exact ⟨(h 0).1, fun j hj => p.backward T j 0 hj (fun n => (h n).2)⟩

def cut (h : History S A O) (n : Nat) : History S A O :=
  match n, h with
  | 0, x => .nil x.first
  | _ + 1, .nil s => .nil s
  | k + 1, .cons s a o t => .cons s a o (cut t k)

def atEv (h : History S A O) (n : Nat) : Option (A × O × S) :=
  match h, n with
  | .nil _, _ => none
  | .cons _ a o t, 0 => some (a, o, t.first)
  | .cons _ _ _ t, k + 1 => atEv t k

theorem cutFirst (h : History S A O) (n : Nat) : (cut h n).first = h.first := by
  cases h <;> cases n <;> rfl

theorem readCut (h : History S A O) (n i : Nat) :
    atEv (cut h n) i = if i < n then atEv h i else none := by
  induction n generalizing h i with
  | zero => simp [cut, atEv]
  | succ n ih =>
    cases h <;> cases i <;> simp [cut, atEv, cutFirst, ih]

theorem endEvt (h : History S A O) (i : Nat) (e : atEv h i = none) : atEv h (i + 1) = none := by
  induction i generalizing h with
  | zero => cases h <;> simp_all [atEv]
  | succ i ih =>
    cases h with
    | nil => rfl
    | cons s a o t => exact ih t e

theorem extHist (h g : History S A O) (eq : h.first = g.first)
    (ev : ∀ i, atEv h i = atEv g i) : h = g := by
  induction h generalizing g with
  | nil s =>
    cases g with
    | nil t => rw [show s = t from eq]
    | cons => have h0 := ev 0; contradiction
  | cons s a o r ih =>
    cases g with
    | nil => have h0 := ev 0; contradiction
    | cons t b u w =>
      have h0 := ev 0
      simp [atEv] at h0
      obtain ⟨rfl, rfl, hf⟩ := h0
      rw [show s = t from eq, ih w hf (fun i => ev (i + 1))]

theorem readSeg (i n k : Nat) :
    atEv (p.seg i n) k = if k < n then p.ev (i + k) else none := by
  induction n generalizing i k with
  | zero => simp [seg, atEv]
  | succ n ih =>
    rw [seg]
    cases e : p.ev i with
    | none => simp [atEv, p.absent i (i + k) (Nat.le_add_right ..) e]
    | some x =>
      obtain ⟨a, o, s⟩ := x
      cases k with
      | zero => simp [atEv, seg_first, st, e]
      | succ k => simp [atEv, ih, show i + 1 + k = i + k.succ by omega]

/-- The snapshot after at most `n` events. -/
def fam (n : Nat) := p.seg 0 n

theorem atFam (n i : Nat) : atEv (p.fam n) i = if i < n then p.ev i else none := by
  simp [fam, readSeg]

/-- Each earlier snapshot is exactly the corresponding cut of every later one. -/
def Coherent (H : Nat → History S A O) := ∀ m n, m ≤ n → cut (H n) m = H m

theorem coherentFam : Coherent p.fam := by
  intro m n le
  apply extHist
  · simp [cutFirst, fam, seg_first]
  · intro i
    rw [readCut, atFam, atFam]
    by_cases b : i < m
    · simp [b, Nat.lt_of_lt_of_le b le]
    · simp [b]

variable (H : Nat → History S A O)

/-- Recover each event from the first snapshot large enough to contain it. -/
def glue (hc : Coherent H) : Path S A O where
  start := (H 0).first
  ev := fun i => atEv (H (i + 1)) i
  stop := by
    intro i en
    have t := hc (i + 1) (i + 2) (by omega)
    change atEv (H (i + 1)) i = none at en
    rw [←t, readCut, ite_eq_left (Nat.lt_succ_self _)] at en
    exact endEvt (H (i + 2)) i en

theorem from_to (hc : Coherent H) : (glue H hc).fam = H := by
  funext n
  apply extHist
  · rw [fam, seg_first]
    exact (congrArg History.first (hc 0 n (Nat.zero_le _))).symm.trans (cutFirst (H n) 0)
  · intro i
    rw [atFam]
    by_cases hi : i < n
    · rw [ite_eq_left hi]
      change atEv (H (i + 1)) i = _
      rw [←hc (i + 1) n hi, readCut, ite_eq_left (Nat.lt_succ_self _)]
    · have aux := congrArg (fun h => atEv h i) (hc n n (Nat.le_refl _))
      simp only [readCut, ite_eq_right hi] at aux
      rw [ite_eq_right hi]
      exact aux

theorem to_from : glue p.fam p.coherentFam = p := by
  have e : (fun i => atEv (p.fam (i + 1)) i) = p.ev := by
    funext i
    simp [atFam]
  cases p
  unfold glue
  congr 1

/-- The order on full paths is exactly the coordinatewise prefix order. -/
def Below (q : Path S A O) :=
  p.start = q.start ∧ ∀ i x, p.ev i = some x → q.ev i = some x

def Prefix (h k : History S A O) :=
  h.first = k.first ∧ ∀ i x, atEv h i = some x → atEv k i = some x

theorem order_iff (q : Path S A O) :
    p.Below q ↔ ∀ n, Prefix (p.fam n) (q.fam n) := by
  constructor
  · intro le n
    refine ⟨by simp only [fam, seg_first]; exact le.1, ?_⟩
    intro i x h
    rw [atFam] at h ⊢
    by_cases hi : i < n
    · rw [ite_eq_left hi] at h ⊢
      exact le.2 i x h
    · rw [ite_eq_right hi] at h
      contradiction
  · intro le
    refine ⟨(le 0).1, ?_⟩
    intro i x h
    have aux := (le (i + 1)).2 i x
    rw [atFam, atFam, ite_eq_left (Nat.lt_succ_self _), ite_eq_left (Nat.lt_succ_self _)] at aux
    exact aux h

/-- A specified coherent family of valid histories has one valid realization. -/
theorem representation (hc : Coherent H) (ok : ∀ n, (H n).Valid T) :
    ∃ q : Path S A O, q.Valid T ∧ q.fam = H ∧ ∀ r : Path S A O, r.fam = H → r = q := by
  refine ⟨glue H hc, ?_, from_to H hc, ?_⟩
  · rw [valid_iff]
    change ∀ n, ((glue H hc).fam n).Valid T
    rwa [from_to]
  · intro r e
    subst H
    exact r.to_from.symm

/-- Every slot contains a transition. -/
def Infinite : Prop := ∀ i, ∃ x, p.ev i = some x

/-- The first empty slot is `i`. -/
def StoppedAt (i : Nat) : Prop :=
  p.ev i = none ∧ ∀ j, j < i → ∃ x, p.ev j = some x

def Stopped : Prop := ∃ i, p.StoppedAt i

/-- A valid path may stop only at a state without an outgoing transition. -/
def Maximal : Prop :=
  p.Valid T ∧ ∀ i, p.StoppedAt i → ∀ a o t, ¬ T.step (p.st i) a o t

/-- Infinitude can be read entirely from the finite snapshots. -/
theorem infinite_iff :
    p.Infinite ↔ ∀ n i, i < n → ∃ x, atEv (p.fam n) i = some x := by
  constructor
  · intro h n i hi
    rw [atFam, ite_eq_left hi]
    exact h i
  · intro h i
    have present := h (i + 1) i (Nat.lt_succ_self i)
    rwa [atFam, ite_eq_left (Nat.lt_succ_self i)] at present

theorem Infinite.maximal {p : Path S A O} {T : TransitionSystem S A O}
    (h : p.Infinite) (valid : p.Valid T) : p.Maximal T := by
  refine ⟨valid, ?_⟩
  intro i stop
  obtain ⟨x, hx⟩ := h i
  rw [stop.1] at hx
  contradiction

end Path
end Harmonia.CS.Execution
