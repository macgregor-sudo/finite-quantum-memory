module

public import FiniteMemory.Jordan.NativeRoots
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The frame-fixed derivations are compact skew matrices on the first off-diagonal Peirce space. -/

public section
noncomputable section

open AlbertSequential AlbertSequential.NativeAnalysis Module Matrix
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.Native

local notation "E" => Glennie.Albert

abbrev frameFixedLie : LieSubalgebra ℝ data.derivations where
  toSubmodule := frameFixedDerivations
  lie_mem' {D A} hD hA i := by
    change (D.val * A.val - A.val * D.val) (standardFrame.atom i) = 0
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hD i, hA i, map_zero, sub_self]

private def nativeUpperSlot : Octonion →ₗ[ℝ] E := coordinateEquiv.toLinearMap.comp (derivationUpperSlot 0)

private theorem nativeUpperSlot_injective : Function.Injective nativeUpperSlot := by
  intro x y h
  have he := congrArg (derivationSlotCoord 0) (coordinateEquiv.injective h)
  simpa only [derivationSlotCoord_upperSlot, ite_true] using he

private def slotAction : frameFixedLie →ₗ[ℝ] End ℝ Octonion where
  toFun D := albertFrameFixedSlotAction (frameFixedDerivationEquiv.symm D) 0
  map_add' D A := by
    change albertFrameFixedSlotAction (frameFixedDerivationEquiv.symm (D + A)) 0 =
      albertFrameFixedSlotAction (frameFixedDerivationEquiv.symm D) 0 +
        albertFrameFixedSlotAction (frameFixedDerivationEquiv.symm A) 0
    rw [map_add]
    ext x
    simp only [albertFrameFixedSlotAction, LinearMap.comp_apply, LinearMap.add_apply]
    rfl
  map_smul' r D := by
    change albertFrameFixedSlotAction (frameFixedDerivationEquiv.symm (r • D)) 0 =
      r • albertFrameFixedSlotAction (frameFixedDerivationEquiv.symm D) 0
    rw [map_smul]
    ext x
    simp only [albertFrameFixedSlotAction, LinearMap.comp_apply, LinearMap.smul_apply]
    rfl

private theorem slotAction_injective : Function.Injective slotAction := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro D hD
  apply frameFixedDerivationEquiv.symm.injective
  have h0 : frameFixedDerivationEquiv.symm (0 : frameFixedDerivations) = 0 := LinearEquiv.map_zero _
  rw [h0]
  apply albertFrameFixed_zero_of_firstSlot_zero
  intro x
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hD) x
  exact h

private theorem nativeUpperSlot_slotAction (D : frameFixedLie) (x : Octonion) :
    D.val.val (nativeUpperSlot x) = nativeUpperSlot (slotAction D x) := by
  let A := frameFixedDerivationEquiv.symm D
  have h := congrArg (fun D : frameFixedDerivations => D.val.val) (frameFixedDerivationEquiv.apply_symm_apply D)
  change coordinateEquiv.conj A.val.val = D.val.val at h
  change D.val.val (coordinateEquiv (derivationUpperSlot 0 x)) =
    coordinateEquiv (derivationUpperSlot 0 (albertFrameFixedSlotAction A 0 x))
  rw [← h, LinearEquiv.conj_apply_apply, coordinateEquiv.symm_apply_apply, albertFrameFixedSlotAction_mul]

private theorem slotAction_lie (D A : frameFixedLie) : slotAction ⁅D, A⁆ = ⁅slotAction D, slotAction A⁆ := by
  ext x
  apply nativeUpperSlot_injective
  rw [← nativeUpperSlot_slotAction, Ring.lie_def, LinearMap.sub_apply, map_sub, mul_apply_eq_comp,
    mul_apply_eq_comp, ← nativeUpperSlot_slotAction, ← nativeUpperSlot_slotAction,
    ← nativeUpperSlot_slotAction, ← nativeUpperSlot_slotAction]
  rfl

private def octFinCoordinates : Octonion ≃ₗ[ℝ] (Fin 8 → ℝ) :=
  octonionRealCoordinates.trans (LinearEquiv.funCongrLeft ℝ ℝ
    ((Fintype.equivFin OctonionCoordinate).trans (finCongr (by decide))).symm)

private theorem octDot_octFinCoordinates (x y : Octonion) :
    octDot x y = ∑ i, octFinCoordinates x i * octFinCoordinates y i := by
  rw [octonionRealCoordinates_pairing]
  exact (Equiv.sum_comp ((Fintype.equivFin OctonionCoordinate).trans (finCongr (by decide : Fintype.card OctonionCoordinate = 8))).symm
    (fun i => octonionRealCoordinates x i * octonionRealCoordinates y i)).symm

private def slotMatrixAlg : End ℝ Octonion ≃ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ :=
  (octFinCoordinates.conjAlgEquiv ℝ).trans LinearMap.toMatrixAlgEquiv'

private theorem slotMatrixAlg_apply (A : End ℝ Octonion) (i j : Fin 8) :
    slotMatrixAlg A i j = octFinCoordinates (A (octFinCoordinates.symm (Pi.single j 1))) i := by
  change LinearMap.toMatrixAlgEquiv' (octFinCoordinates.conj A) i j = _
  rw [LinearMap.toMatrixAlgEquiv'_apply, LinearEquiv.conj_apply_apply]

private theorem slotMatrix_mem_so (D : frameFixedLie) :
    slotMatrixAlg (slotAction D) ∈ LieAlgebra.Orthogonal.so (Fin 8) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext i j
  let v (k : Fin 8) := octFinCoordinates.symm (Pi.single k 1)
  have h := albertFrameFixedSlotAction_skew (frameFixedDerivationEquiv.symm D) 0 (v j) (v i)
  change octDot (slotAction D (v j)) (v i) + octDot (v j) (slotAction D (v i)) = 0 at h
  rw [octDot_octFinCoordinates, octDot_octFinCoordinates] at h
  simp only [v, octFinCoordinates.apply_symm_apply, Pi.single_apply, mul_ite, ite_mul, mul_one,
    one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simpa only [Matrix.transpose_apply, Matrix.neg_apply, slotMatrixAlg_apply] using eq_neg_of_add_eq_zero_right h

def frameFixedOrthogonalHom : frameFixedLie →ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 8) ℝ where
  toLinearMap := (slotMatrixAlg.toLinearMap.comp slotAction).codRestrict _ slotMatrix_mem_so
  map_lie' := by
    intro D A
    apply Subtype.ext
    change slotMatrixAlg (slotAction ⁅D, A⁆) = ⁅slotMatrixAlg (slotAction D), slotMatrixAlg (slotAction A)⁆
    rw [slotAction_lie, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]

private def upperEntries : LieAlgebra.Orthogonal.so (Fin 8) ℝ →ₗ[ℝ] (AlbertSkewCoordinate → ℝ) where
  toFun A ij := A.val ij.val.1 ij.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem upperEntries_injective : Function.Injective upperEntries := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro A ha
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have h := (LieAlgebra.Orthogonal.mem_so _ _ A.val).mp A.property
  have hv := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M i j) h
  change A.val j i = -A.val i j at hv
  change A.val i j = 0
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact congrFun (LinearMap.mem_ker.mp ha) ⟨(i, j), hij⟩
  · linarith
  · have he := congrFun (LinearMap.mem_ker.mp ha) ⟨(j, i), hji⟩
    change A.val j i = 0 at he
    linarith

/-- The action on the first off-diagonal Peirce space identifies the compact centralizer part with
`so(8, ℝ)`. -/
def frameFixedOrthogonalEquiv : frameFixedLie ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 8) ℝ := by
  have hinj : Function.Injective frameFixedOrthogonalHom := by
    intro D A h
    exact slotAction_injective (slotMatrixAlg.injective (congrArg Subtype.val h))
  have hDimF : finrank ℝ frameFixedLie = 28 := finrank_frameFixedDerivations
  have hDimO : finrank ℝ (LieAlgebra.Orthogonal.so (Fin 8) ℝ) = 28 := by
    apply le_antisymm
    · have h := LinearMap.finrank_le_finrank_of_injective upperEntries_injective
      rw [Module.finrank_fintype_fun_eq_card, show Fintype.card AlbertSkewCoordinate = 28 by decide] at h
      exact h
    · rw [← hDimF]
      exact LinearMap.finrank_le_finrank_of_injective hinj
  have hsurj : Function.Surjective frameFixedOrthogonalHom :=
    (LinearEquiv.ofInjectiveOfFinrankEq frameFixedOrthogonalHom.toLinearMap hinj (hDimF.trans hDimO.symm)).surjective
  exact LieEquiv.ofBijective frameFixedOrthogonalHom ⟨hinj, hsurj⟩

end FiniteMemory.Jordan.Native
