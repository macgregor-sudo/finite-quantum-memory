module

public import FiniteMemory.Lift.WholeCone
public import FiniteMemory.Lift.BlockGram
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The common positive trace extension for the concrete slice. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential AlbertSequential.NativeAnalysis
open scoped BigOperators Matrix ComplexOrder

def blockTraceDiagonal : BlockIndex → ℂ :=
  Sum.elim (fun _ => 1)
    (Sum.elim (fun i => if i = (0 : Fin 7) then 1 / 4 else 1 / 8) (fun _ => 1 / 4))

def blockTraceCertificate : Matrix BlockIndex BlockIndex ℂ :=
  Matrix.diagonal blockTraceDiagonal

def blockToTwelve : Matrix BlockIndex BlockIndex ℂ ≃ₗ[ℝ] ComplexMatrix 12 :=
  Matrix.reindexLinearEquiv ℝ ℂ blockIndexEquiv blockIndexEquiv

def twelveTraceCertificate : ComplexMatrix 12 :=
  blockToTwelve blockTraceCertificate

theorem basis_norm (i : Fin 8) : octNormSq (standardOctonionBasis i) = 1 := by
  rw [octNormSq_eq_coords]
  fin_cases i <;>
    norm_num [standardOctonionBasis, octOne, octonionScalar, octI, octJ, octK, octL, octS, octR, octT]

theorem octNormSq_zero : octNormSq (0 : Octonion) = 0 := octDot_zero_left 0

theorem scalar_one : octonionScalar 1 = octOne := rfl
theorem scalar_zero : octonionScalar 0 = (0 : Octonion) := rfl

@[local simp] private theorem oct_zero_fst : (0 : Octonion).1 = 0 := rfl
@[local simp] private theorem oct_zero_snd : (0 : Octonion).2 = 0 := rfl
@[local simp] theorem rowC_zero (i : Fin 4) : rowC 0 i = 0 := by
  fin_cases i <;> apply Complex.ext <;> simp [rowC]
@[local simp] theorem rowB_zero (i : Fin 7) : rowB 0 i = 0 := by
  fin_cases i <;> apply Complex.ext <;> simp [rowB]
@[local simp] theorem blockA_zero (i : Fin 7) (j : Fin 4) : blockA 0 i j = 0 := by
  simp [blockA, octonionMul_zero_right]

set_option maxHeartbeats 2500000 in
private theorem block_trace_grams :
    rankOneQ 1 0 0 + (1 / 8 : ℝ) •
      (∑ i, (rankOneQ 0 (standardOctonionBasis i) 0 +
        rankOneQ 0 0 (standardOctonionBasis i))) = blockTraceCertificate := by
  ext i j
  rcases i with ⟨⟩ | (i | i) <;> rcases j with ⟨⟩ | (j | j) <;>
    (try fin_cases i) <;> (try fin_cases j) <;>
    apply Complex.ext <;>
    norm_num [rankOneQ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sum_apply, rankOneYAdjoint, Fin.sum_univ_succ,
      rowB, rowC, standardOctonionBasis, octonionConj, octOne,
      octonionScalar, octI, octJ, octK, octL, octS, octR, octT, blockTraceCertificate,
      blockTraceDiagonal, Matrix.diagonal_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.smul_re, Complex.smul_im]


private theorem trace_grams :
    colMatrix (1,0,0) + (1 / 8 : ℝ) •
      (∑ i, (colMatrix (0,standardOctonionBasis i,0) +
        colMatrix (0,0,standardOctonionBasis i))) = twelveTraceCertificate := by
  have h := congrArg blockToTwelve block_trace_grams
  rw [map_add, map_smul, map_sum] at h
  simp only [map_add] at h
  exact h

theorem twelveTraceCertificate_posDef : twelveTraceCertificate.PosDef := by
  have hp : blockTraceCertificate.PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    rcases i with ⟨⟩ | (i | i)
    · change (0 : ℂ) < 1
      exact zero_lt_one
    · change (0 : ℂ) < if i = (0 : Fin 7) then 1 / 4 else 1 / 8
      split_ifs <;> norm_num
    · change (0 : ℂ) < 1 / 4
      norm_num
  exact hp.submatrix blockIndexEquiv.symm.injective

private theorem col_dyad_diag0 : colDyad (1,0,0) = diagAtom 0 := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [colDyad, octDyad, diagAtom, scalar_one, octNormSq_zero, octNormSq_one, octonionConj_zero,
      octonionMul_zero_right]

private theorem col_dyad_diag1 (i : Fin 8) : colDyad (0,standardOctonionBasis i,0) = diagAtom 1 := by
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [colDyad, octDyad, diagAtom, scalar_zero, octNormSq_zero, basis_norm, octonionConj_zero,
      octonionMul_zero_left, octonionMul_zero_right]

private theorem col_dyad_diag2 (i : Fin 8) : colDyad (0,0,standardOctonionBasis i) = diagAtom 2 := by
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [colDyad, octDyad, diagAtom, scalar_zero, octNormSq_zero, basis_norm, octonionConj_zero,
      octonionMul_zero_left, octonionMul_zero_right]

/-- The same positive definite matrix extends the trace to the entire real slice. -/
theorem twelveTraceCertificate_represents_trace (X : twelveSlice) :
    ((twelveTraceCertificate * X.val).trace).re = albertTrace (twelveProjection X) := by
  have hc (c : ColumnParameters) := congrFun (pairProjection X) c
  change ∀ c, tracePairing (colDyad c) (twelveProjection X) = ((colMatrix c * X.val).trace).re at hc
  rw [← trace_grams]
  simp only [Matrix.add_mul, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_sum, Complex.add_re, Complex.smul_re, Complex.re_sum, ← hc,
    col_dyad_diag0, col_dyad_diag1, col_dyad_diag2]
  rw [← tracePairing_unit_right, tracePairing_comm (twelveProjection X) albertUnit,
    ← diagAtom_sum_eq_unit, Fin.sum_univ_three, tracePairing_add_left, tracePairing_add_left]
  simp
  ring

end FiniteMemory.Lift
