module

public import FiniteMemory.Amplitudes.LorentzComplex

@[expose] public section

namespace FiniteMemory.Amplitudes
open Matrix LieAlgebra.Orthogonal TauCeti
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- On the two real coordinates of each hyperbolic plane this is the
positive-sign Witt change of basis. -/
def wittMatrix : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks 1 1 1 (-1)

/-- Matrix of the normalized real boost, supported on its time/spatial plane. -/
def markedBoost (j : ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  let d := diagonal (Pi.single j (1:ℂ))
  fromBlocks 0 d d 0

theorem witt_intertwines (j : ι) :
    typeDDiagonalMatrix (Pi.single j (1 : ℂ)) * wittMatrix =
      wittMatrix * markedBoost j := by
  rw [typeDDiagonalMatrix_eq_fromBlocks]
  simp only [wittMatrix,markedBoost,Matrix.fromBlocks_multiply]
  simp

theorem witt_gram : (wittMatrix (ι := ι))ᵀ * JD ι ℂ * wittMatrix =
    (2:ℂ) • S ι ℂ := by
  rw [s_as_blocks]
  simp [wittMatrix,JD,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,
    two_smul]
  ext (i|i) (j|j) <;> simp

theorem witt_square : wittMatrix (ι := ι) * wittMatrix = (2:ℂ) • 1 := by
  simp [wittMatrix,Matrix.fromBlocks_multiply,two_smul]
  ext (i|i) (j|j) <;> simp [Matrix.one_apply]

/-- Only the chosen left coordinate is timelike. -/
def lorentzSigns (j : ι) : ι ⊕ ι → ℂ := Sum.elim (fun i => if i = j then 1 else -1) (fun _ => -1)

def wick (j : ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  diagonal (Sum.elim (fun i => if i = j then 1 else Complex.I) (fun _ => 1))

theorem wick_gram (j : ι) : (wick j)ᵀ * S ι ℂ * wick j = diagonal (lorentzSigns j) := by
  rw [S,indefiniteDiagonal,wick,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  cases i with
  | inl i => by_cases h : i = j <;> simp [lorentzSigns,h]
  | inr i => simp [lorentzSigns]

theorem wick_commutes (j : ι) : markedBoost j * wick j = wick j * markedBoost j := by
  ext (i|i) (k|k) <;> simp [wick,markedBoost,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.diagonal_apply,Pi.single_apply] <;> split_ifs <;> simp_all

theorem markedWitt_gram (j : ι) :
    (wittMatrix * wick j)ᵀ * JD ι ℂ * (wittMatrix * wick j) =
      (2:ℂ) • diagonal (lorentzSigns j) := by
  rw [Matrix.transpose_mul]
  calc
    _ = (wick j)ᵀ * (wittMatrixᵀ * JD ι ℂ * wittMatrix) * wick j := by simp only [mul_assoc]
    _ = _ := by rw [witt_gram,Matrix.mul_smul,Matrix.smul_mul,wick_gram]

theorem markedWitt_boost (j : ι) :
    typeDDiagonalMatrix (Pi.single j (1 : ℂ)) * (wittMatrix * wick j) =
      (wittMatrix * wick j) * markedBoost j := by
  rw [← mul_assoc,witt_intertwines,mul_assoc,wick_commutes,← mul_assoc]

instance invertibleWitt : Invertible (wittMatrix (ι := ι)) :=
  invertibleOfRightInverse _ ((1/2:ℂ) • wittMatrix) (by
    rw [Matrix.mul_smul,witt_square,smul_smul]; norm_num)

instance invertibleWick (j : ι) : Invertible (wick j) :=
  invertibleOfRightInverse _ (diagonal (Sum.elim (fun i => if i = j then 1 else -Complex.I) (fun _ => 1))) (by
    rw [wick,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext x
    cases x with
    | inl i => by_cases h : i = j <;> simp [h]
    | inr i => simp)

instance invertibleMarkedWitt (j : ι) : Invertible (wittMatrix * wick j) := invertibleMul _ _

def markedLorentzD (j : ι) :=
  skewAdjointMatricesLieSubalgebra (diagonal (lorentzSigns j))

def markedSplitD (j : ι) : typeD ι ℂ ≃ₗ⁅ℂ⁆ markedLorentzD j := by
  apply (skewAdjointMatricesLieSubalgebraEquiv (JD ι ℂ) (wittMatrix * wick j) (by infer_instance)).trans
  apply LieEquiv.ofEq
  ext A
  rw [markedWitt_gram, ← val_unitOfInvertible (2:ℂ), ← Units.smul_def,
    LieSubalgebra.mem_coe,mem_skewAdjointMatricesLieSubalgebra_unit_smul]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem markedSplitD_boost (j : ι) :
    ((markedSplitD j (typeDDiagonalCartanBasis (K := ℂ) j).val).val) = markedBoost j := by
  rw [markedSplitD,LieEquiv.trans_apply,LieEquiv.ofEq_apply]
  let A : skewAdjointMatricesLieSubalgebra (JD ι ℂ) := (typeDDiagonalCartanBasis (K := ℂ) j).val
  refine (skewAdjointMatricesLieSubalgebraEquiv_apply (JD ι ℂ) (wittMatrix * wick j) inferInstance A).trans ?_
  have ha : A.val = typeDDiagonalMatrix (Pi.single j 1) :=
    congrArg Subtype.val (coe_typeDDiagonalCartanBasis_apply (K := ℂ) j)
  rw [ha]
  rw [mul_assoc]
  change (wittMatrix * wick j)⁻¹ * (typeDDiagonalMatrix _ * _) = _
  rw [markedWitt_boost,← mul_assoc,Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_invertible _),one_mul]

def oddWitt (j : ι) : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) ℂ :=
  fromBlocks (Complex.I • 1) 0 0 (wittMatrix * wick j)

def oddBoost (j : ι) : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) ℂ :=
  fromBlocks 0 0 0 (markedBoost j)

theorem oddWitt_gram (j : ι) :
    (oddWitt j)ᵀ * JB ι ℂ * oddWitt j =
      (2:ℂ) • fromBlocks (-1 : Matrix Unit Unit ℂ) 0 0 (diagonal (lorentzSigns j)) := by
  simp only [oddWitt,JB,Matrix.fromBlocks_transpose,Matrix.transpose_smul,Matrix.transpose_one,
    Matrix.transpose_zero,Matrix.fromBlocks_multiply,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul,markedWitt_gram]
  rw [Matrix.fromBlocks_smul]
  congr 1
  · simp [smul_smul]
    norm_num [←mul_assoc,mul_comm,mul_left_comm]
  · simp
  · simp
  · simpa [mul_assoc] using markedWitt_gram j

end
end FiniteMemory.Amplitudes
