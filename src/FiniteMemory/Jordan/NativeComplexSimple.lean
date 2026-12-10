module

public import FiniteMemory.Jordan.NativeCentralizerLie
public import FiniteMemory.Jordan.NativeLieSimple
public import FiniteMemory.Tools.CompactLieCentroid

/-! The real Albert reduced structure Lie algebra is absolutely simple. -/

public section
noncomputable section

namespace FiniteMemory.Jordan.Native

open LieComplexification
open scoped TensorProduct

local notation "𝔤" => data.reducedStructureLie
local notation "𝔞" => standardFrame.splitCartan
local notation "𝔪" => frameFixedLie
local notation "𝔠" => standardFrame.frameDiagonalCentralizer
local notation "𝔰" => (LieAlgebra.Orthogonal.so (Fin 8) ℝ)

/-- A centroid operator preserves the centralizer of the split elements `H_a`. -/
theorem centroid_preserves_frameDiagonalCentralizer (J : CentroidComplexStructure 𝔤)
    (x : 𝔤) (hx : x ∈ 𝔠) : J.toLinearMap x ∈ 𝔠 := by
  apply (standardFrame.mem_frameDiagonalCentralizer _).mpr
  intro a
  rw [← J.map_lie_right, (standardFrame.mem_frameDiagonalCentralizer x).mp hx a, map_zero]

/-- The compact factor of the split centralizer excludes a complex structure in the
real adjoint commutant. -/
theorem no_centroidComplexStructure_reducedStructureLie :
    ¬ Nonempty (CentroidComplexStructure 𝔤) := by
  let E := frameDiagonalCentralizerEquiv
  let F := frameFixedOrthogonalEquiv
  let i : 𝔰 →ₗ⁅ℝ⁆ 𝔠 := E.toLieHom.comp ((LieHom.inl ℝ 𝔪 𝔞).comp F.symm.toLieHom)
  let p : 𝔠 →ₗ⁅ℝ⁆ 𝔰 := F.toLieHom.comp ((LieHom.fst ℝ 𝔪 𝔞).comp E.symm.toLieHom)
  refine no_centroidComplexStructure_of_stable_soEight_retract 𝔠
    centroid_preserves_frameDiagonalCentralizer i p ?_
  intro x
  change F ((E.symm (E (F.symm x,0))).1) = x
  rw [LieEquiv.symm_apply_apply]
  exact F.apply_symm_apply x

/-- The complexification of the Albert reduced structure Lie algebra is simple. -/
theorem isSimple_complexified_reducedStructureLie :
    LieAlgebra.IsSimple ℂ (ℂ ⊗[ℝ] 𝔤) := by
  let : LieAlgebra.IsSimple ℝ 𝔤 := isSimple_reducedStructureLie
  exact isSimple_of_no_centroidComplexStructure 𝔤 no_centroidComplexStructure_reducedStructureLie

end FiniteMemory.Jordan.Native
