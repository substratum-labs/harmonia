import Harmonia.CS.Keyed

namespace HarmoniaTests.Platform.Keyed
open Harmonia.CS.Keyed

theorem diagonal : Exact (fun x y : Bool => x = y) id id :=
  factor _ _ _ (fun _ => True) (fun _ => True)
    (fun _ _ => ⟨fun h => ⟨trivial,trivial,h⟩,fun h => h.2.2⟩)

theorem missing_key : ¬ Exact (fun x y : Bool => x = y) (fun _ => ()) (fun _ => ()) := by
  intro h
  have bad : false = true := (h false true).mpr ⟨⟨false,rfl⟩,⟨true,rfl⟩,rfl⟩
  cases bad

theorem empty_support : ¬ Rebuild (fun _ _ : Bool => False) id id false false := by
  rintro ⟨⟨_,h⟩,_⟩
  exact h

end HarmoniaTests.Platform.Keyed

namespace HarmoniaTests.Platform.Keyed
open Harmonia.CS.Keyed

-- The left support is the actual projection, not the entire key domain.
theorem isolated_left : ¬ Rebuild (fun a _ : Bool => a = true)
    (fun _ => ()) (fun _ => ()) false true := by
  rintro ⟨⟨_,h⟩,_⟩
  cases h

theorem isolated_right : ¬ Rebuild (fun _ b : Bool => b = true)
    (fun _ => ()) (fun _ => ()) true false := by
  rintro ⟨_,⟨_,h⟩,_⟩
  cases h

theorem mismatch : ¬ Rebuild (fun _ _ : Bool => True) id id false true := by
  rintro ⟨_,_,h⟩
  cases h
end HarmoniaTests.Platform.Keyed
