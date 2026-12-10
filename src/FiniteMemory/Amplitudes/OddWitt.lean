module

public import FiniteMemory.Amplitudes.WittBoost

@[expose] public section
namespace FiniteMemory.Amplitudes
open Matrix LieAlgebra.Orthogonal TauCeti
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem oddWitt_boost (j : ι) :
    typeBDiagonalMatrix (Pi.single j (1:ℂ)) * oddWitt j = oddWitt j * oddBoost j := by
  have h (d : ι → ℂ) : typeBDiagonalMatrix d =
      fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (typeDDiagonalMatrix d) := by
    ext (i|i) (k|k) <;> simp [typeBDiagonalMatrix_apply,typeDDiagonalMatrix_apply]
    cases i <;> cases k <;> simp
  rw [h]
  simp [oddWitt,oddBoost,Matrix.fromBlocks_multiply,markedWitt_boost]

instance invertibleOddWitt (j : ι) : Invertible (oddWitt j) :=
  invertibleOfRightInverse _ (fromBlocks ((-Complex.I) • (1 : Matrix Unit Unit ℂ)) 0 0
    (⅟(wittMatrix * wick j))) (by
    rw [oddWitt,Matrix.fromBlocks_multiply]
    simp only [mul_invOf_self]
    simp [Matrix.mul_smul,smul_smul])

def markedLorentzB (j : ι) :=
  skewAdjointMatricesLieSubalgebra (fromBlocks (-1 : Matrix Unit Unit ℂ) 0 0 (diagonal (lorentzSigns j)))

def markedSplitB (j : ι) : typeB ι ℂ ≃ₗ⁅ℂ⁆ markedLorentzB j := by
  apply (skewAdjointMatricesLieSubalgebraEquiv (JB ι ℂ) (oddWitt j) (by infer_instance)).trans
  apply LieEquiv.ofEq
  ext A
  rw [oddWitt_gram, ← val_unitOfInvertible (2:ℂ), ← Units.smul_def,
    LieSubalgebra.mem_coe,mem_skewAdjointMatricesLieSubalgebra_unit_smul]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem markedSplitB_boost (j : ι) :
    ((markedSplitB j (typeBDiagonalCartanBasis (K := ℂ) j).val).val) = oddBoost j := by
  rw [markedSplitB,LieEquiv.trans_apply,LieEquiv.ofEq_apply]
  let A : skewAdjointMatricesLieSubalgebra (JB ι ℂ) := (typeBDiagonalCartanBasis (K := ℂ) j).val
  refine (skewAdjointMatricesLieSubalgebraEquiv_apply (JB ι ℂ) (oddWitt j) inferInstance A).trans ?_
  have ha : A.val = typeBDiagonalMatrix (Pi.single j 1) :=
    congrArg Subtype.val (coe_typeBDiagonalCartanBasis_apply (K := ℂ) j)
  rw [ha,mul_assoc,oddWitt_boost,← mul_assoc,Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_invertible _),one_mul]

end
end FiniteMemory.Amplitudes
