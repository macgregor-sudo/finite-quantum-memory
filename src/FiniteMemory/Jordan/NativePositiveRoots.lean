module

public import FiniteMemory.Jordan.RestrictedRootSpaces

/-! The positive part of the Albert restricted root decomposition. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Jordan.Native

local notation "𝔤" => data.reducedStructureLie

abbrev PositiveRootIndex := {ij : Fin 3 × Fin 3 // ij.1 < ij.2}

def positiveRootIndex (ij : PositiveRootIndex) : RootIndex :=
  ⟨ij.val, ij.property.ne⟩

private theorem positiveRootIndex_injective : Function.Injective positiveRootIndex :=
  fun _ _ h => Subtype.ext (congrArg (fun ij : RootIndex => ij.val) h)

def positiveRootSubmodule (ij : PositiveRootIndex) : Submodule ℝ 𝔤 :=
  rootSubmodule (positiveRootIndex ij)

set_option maxHeartbeats 1200000 in
/-- The positive restricted part is the sum of the raising root spaces in frame order. -/
theorem positiveRestrictedRootSpaceSum_eq (a : SplitDiagonal 3) (ha : StrictAnti a.val) :
    (⨆ β : positiveRestrictedRoots a, standardFrame.restrictedWeightSpace β.val) =
      ⨆ ij : PositiveRootIndex, positiveRootSubmodule ij := by
  apply le_antisymm
  · refine iSup_le fun β => ?_
    obtain ⟨p, hp⟩ := restrictedWeightSpace_ne_bot_iff β.val |>.mp β.property.1
    have hpos : 0 < restrictedRootFamilyWeight p a := hp ▸ β.property.2
    cases p with
    | none => simp [restrictedRootFamilyWeight] at hpos
    | some ij =>
      have hij : ij.val.1 < ij.val.2 :=
        (ordered_differenceWeight_pos_iff a ha ij.val.1 ij.val.2).mp hpos
      rw [← hp, ← restrictedRootFamily_eq_weightSpace]
      let k : PositiveRootIndex := ⟨ij.val, hij⟩
      have he : positiveRootIndex k = ij := Subtype.ext rfl
      have hEq : positiveRootSubmodule k = restrictedRootFamily (some ij) := congrArg rootSubmodule he
      rw [← hEq]
      exact le_iSup positiveRootSubmodule k
  · refine iSup_le fun ij => ?_
    let p := some (positiveRootIndex ij)
    have hne := (restrictedWeightSpace_ne_bot_iff (restrictedRootFamilyWeight p)).mpr ⟨p, rfl⟩
    have hpos := (ordered_differenceWeight_pos_iff a ha ij.val.1 ij.val.2).mpr ij.property
    refine le_iSup_of_le ⟨restrictedRootFamilyWeight p, hne, hpos⟩ ?_
    exact (restrictedRootFamily_eq_weightSpace p).le

/-- The ordered raising root spaces are independent, so their sum is direct. -/
theorem positiveRootSubmodules_iSupIndep :
    iSupIndep positiveRootSubmodule :=
  restrictedRootFamily_iSupIndep.comp ((Option.some_injective RootIndex).comp positiveRootIndex_injective)

end FiniteMemory.Jordan.Native
