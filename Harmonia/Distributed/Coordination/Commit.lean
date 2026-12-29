import Harmonia.Distributed.Ballots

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

end Harmonia.Distributed.Ballots
