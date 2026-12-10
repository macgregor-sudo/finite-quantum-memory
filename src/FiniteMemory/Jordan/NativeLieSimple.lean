module

public import FiniteMemory.Jordan.FrameRootGeneration
public import FiniteMemory.Jordan.StructureSemisimple

/-! Simplicity of the Albert reduced structure Lie algebra.
Its six restricted root spaces interact through each frame difference. -/

@[expose] public section
noncomputable section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.Native

local notation "E" => Glennie.Albert
local notation "𝔤" => data.reducedStructureLie

private def integerDifferenceCoefficients (p q k : Fin 3) : ℤ :=
  (if k = p then 1 else 0) - if k = q then 1 else 0

private theorem integerDifferenceCoefficients_sep :
    ∀ p q i j : Fin 3, p ≠ q → i ≠ j →
      integerDifferenceCoefficients p q i ≠ integerDifferenceCoefficients p q j := by decide

private theorem integerDifferenceCoefficients_cast (p q k : Fin 3) :
    (integerDifferenceCoefficients p q k : ℝ) = EuclideanJordanData.Frame.differenceCoefficients p q k := by
  by_cases hp : k = p <;> by_cases hq : k = q <;>
    norm_num [integerDifferenceCoefficients, EuclideanJordanData.Frame.differenceCoefficients, hp, hq]

set_option maxHeartbeats 1600000 in
private theorem ideal_eq_top_of_nonzero_root (I : LieIdeal ℝ 𝔤) (p : RootIndex)
    {X : 𝔤} (hX : X ∈ I) (hXr : X ∈ rootSubmodule p) (hX0 : X ≠ 0) : I = ⊤ := by
  obtain ⟨z, hz⟩ := hXr
  have hz0 : z.val ≠ 0 := by
    intro h
    have hz' : z = 0 := Subtype.ext h
    apply hX0
    rw [← hz, hz', map_zero]
  have hdiff := standardFrame.differenceElement_mem_of_raiseSlot_mem I p.property hz0 (hz.symm ▸ hX)
  let a : SplitDiagonal 3 := ⟨EuclideanJordanData.Frame.differenceCoefficients p.val.1 p.val.2,
    EuclideanJordanData.Frame.differenceCoefficients_sum p.val.1 p.val.2⟩
  have ha : standardFrame.diagonalLieMap a = standardFrame.differenceElement p.val.1 p.val.2 :=
    standardFrame.diagonalElement_differenceCoefficients p.val.1 p.val.2
  let H : LieSubalgebra ℝ 𝔤 := I
  have hH : H = ⊤ := by
    apply standardFrame.eq_top_of_contains_rootSubmodules isSimple
    intro q Y hY
    let β := EuclideanJordanData.Frame.differenceWeight q.val.1 q.val.2
    have hβ : β a ≠ 0 := by
      change EuclideanJordanData.Frame.differenceCoefficients p.val.1 p.val.2 q.val.1 -
        EuclideanJordanData.Frame.differenceCoefficients p.val.1 p.val.2 q.val.2 ≠ 0
      rw [← integerDifferenceCoefficients_cast, ← integerDifferenceCoefficients_cast]
      exact sub_ne_zero.mpr fun h =>
        integerDifferenceCoefficients_sep _ _ _ _ p.property q.property (Int.cast_injective h)
    have hq : rootSubmodule q = standardFrame.restrictedWeightSpace β :=
      restrictedRootFamily_eq_weightSpace (some q)
    have hbr : ⁅standardFrame.diagonalLieMap a, Y⁆ = β a • Y :=
      (standardFrame.mem_restrictedWeightSpace β).mp (hq ▸ hY) a
    have hIm : ⁅standardFrame.diagonalLieMap a, Y⁆ ∈ I := by
      rw [ha, ← lie_skew, ← neg_lie]
      exact I.lie_mem hdiff
    rw [hbr] at hIm
    change Y ∈ I.toSubmodule
    simpa only [smul_smul, inv_mul_cancel₀ hβ, one_smul] using I.toSubmodule.smul_mem (β a)⁻¹ hIm
  apply top_unique
  intro Y _
  exact (show Y ∈ H from hH ▸ LieSubalgebra.mem_top Y)

set_option maxHeartbeats 800000 in
private theorem ideal_eq_top_of_nonzero_zeroWeight (I : LieIdeal ℝ 𝔤)
    {X : 𝔤} (hX : X ∈ I) (hC : X ∈ standardFrame.restrictedWeightSpace 0) (hX0 : X ≠ 0) : I = ⊤ := by
  have hdiag : ∀ a : SplitDiagonal 3, ⁅standardFrame.diagonalLieMap a, X⁆ = 0 := by
    intro a
    simpa only [LinearMap.zero_apply, zero_smul] using (standardFrame.mem_restrictedWeightSpace 0).mp hC a
  by_cases h : ∃ (p : RootIndex) (Y : 𝔤), Y ∈ rootSubmodule p ∧ ⁅X, Y⁆ ≠ 0
  · obtain ⟨p, Y, hY, hXY⟩ := h
    let β := EuclideanJordanData.Frame.differenceWeight p.val.1 p.val.2
    have he : rootSubmodule p = standardFrame.restrictedWeightSpace β :=
      restrictedRootFamily_eq_weightSpace (some p)
    have hYw := (standardFrame.mem_restrictedWeightSpace β).mp (he ▸ hY)
    have hXYr : ⁅X, Y⁆ ∈ rootSubmodule p := by
      rw [he, standardFrame.mem_restrictedWeightSpace]
      intro a
      rw [leibniz_lie, hdiag, zero_lie, zero_add, hYw a, lie_smul]
    have hXYI : ⁅X, Y⁆ ∈ I := by
      rw [← lie_skew, ← neg_lie]
      exact I.lie_mem hX
    exact ideal_eq_top_of_nonzero_root I p hXYI hXYr hXY
  · exfalso
    let H : LieSubalgebra ℝ 𝔤 :=
      { carrier := {Y | ⁅X, Y⁆ = 0}
        zero_mem' := lie_zero X
        add_mem' := fun {Y Z} hY hZ => by change ⁅X, Y + Z⁆ = 0; rw [lie_add, hY, hZ, add_zero]
        smul_mem' := fun a {Y} hY => by change ⁅X, a • Y⁆ = 0; rw [lie_smul, hY, smul_zero]
        lie_mem' := fun {Y Z} hY hZ => by
          change ⁅X, ⁅Y, Z⁆⁆ = 0
          rw [leibniz_lie, hY, hZ, zero_lie, lie_zero, add_zero] }
    have hH : H = ⊤ := by
      apply standardFrame.eq_top_of_contains_rootSubmodules isSimple
      intro p Y hY
      change ⁅X, Y⁆ = 0
      by_contra hbr
      exact h ⟨p, Y, hY, hbr⟩
    apply hX0
    apply data.reducedStructure_center_eq_zero isSimple
    intro Y
    exact (show Y ∈ H from hH ▸ LieSubalgebra.mem_top Y)

/-- The real reduced structure Lie algebra of Albert is simple. -/
theorem isSimple_reducedStructureLie : LieAlgebra.IsSimple ℝ 𝔤 := by
  constructor
  · intro I
    by_cases hI : I = ⊥
    · exact Or.inl hI
    right
    have hI' : I.toSubmodule ≠ ⊥ := by
      intro h
      apply hI
      exact LieSubmodule.toSubmodule_injective h
    obtain ⟨p, X, hX, hp, hX0⟩ := exists_restrictedRootComponent_in_invariantSubmodule I.toSubmodule hI'
      (fun _ _ h => I.lie_mem h)
    cases p with
    | none => exact ideal_eq_top_of_nonzero_zeroWeight I hX hp hX0
    | some p => exact ideal_eq_top_of_nonzero_root I p hX hp hX0
  · intro hab
    let : LieAlgebra.HasTrivialRadical ℝ 𝔤 := hasTrivialRadical_reducedStructureLie
    let := hab
    let : Subsingleton 𝔤 := LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian ℝ 𝔤
    exact (by decide : 78 ≠ 0) (finrank_reducedStructureLie.symm.trans Module.finrank_zero_of_subsingleton)

end FiniteMemory.Jordan.Native
