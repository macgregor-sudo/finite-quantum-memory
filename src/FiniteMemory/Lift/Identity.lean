module

public import FiniteMemory.Lift.Trace

/-! The lift contains the identity and maps it to the Albert unit. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential
open scoped BigOperators Matrix ComplexOrder

private def selectFirst : BlockIndex → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
private def selectMiddle : BlockIndex → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 8) (fun _ => 0))
private def selectLast : BlockIndex → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))

private theorem rowC_one (j : Fin 4) : rowC octOne j = if j = 0 then 1 else 0 := by
  fin_cases j <;> apply Complex.ext <;> norm_num [rowC, octOne, octonionScalar]

private theorem rankOneR_entry (w v : Octonion) (r : ℝ) (i j : BlockIndex) :
    rankOneR w v r i j =
      ∑ k : Fin 4, rankOneX w v r i k * star (rankOneX w v r j k) := by
  unfold rankOneR
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]

private theorem first_block :
    rankOneR octOne 0 0 = Matrix.diagonal (fun i => (selectFirst i : ℂ)) := by
  ext i j
  rcases i with ⟨⟩ | (i | i) <;> rcases j with ⟨⟩ | (j | j) <;>
    simp only [rankOneR_entry, rankOneX, Sum.elim_inl, Sum.elim_inr] <;>
    simp [rowC_one, blockA_zero, selectFirst, Matrix.diagonal_apply, apply_ite]

private theorem last_block :
    rankOneR 0 0 1 = Matrix.diagonal (fun i => (selectLast i : ℂ)) := by
  ext i j
  rcases i with ⟨⟩ | (i | i) <;> rcases j with ⟨⟩ | (j | j) <;>
    simp only [rankOneR_entry, rankOneX, Sum.elim_inl, Sum.elim_inr] <;>
    simp [rowC_zero, blockA_zero, selectLast, Matrix.diagonal_apply, apply_ite]

private theorem middle_block :
    (∑ i, rankOneR 0 (standardOctonionBasis i) 0) =
      Matrix.diagonal (fun i => (selectMiddle i : ℂ)) := by
  ext i j
  rcases i with ⟨⟩ | (i | i) <;> rcases j with ⟨⟩ | (j | j) <;>
    simp only [Matrix.sum_apply, rankOneR_entry, rankOneX, Sum.elim_inl, Sum.elim_inr] <;>
    simp [rowC_zero, selectMiddle, Matrix.diagonal_apply]
  exact blockA_gram_sum i j

private theorem block_identity_grams :
    rankOneR octOne 0 0 + (1 / 8 : ℝ) • (∑ i, rankOneR 0 (standardOctonionBasis i) 0) +
      rankOneR 0 0 1 = (1 : Matrix BlockIndex BlockIndex ℂ) := by
  rw [first_block, middle_block, last_block]
  ext i j
  by_cases hij : i = j
  · subst j
    rcases i with ⟨⟩ | (i | i) <;>
      norm_num [Matrix.diagonal_apply, selectFirst, selectMiddle, selectLast,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
  · simp [Matrix.add_apply, Matrix.smul_apply, hij]

private theorem blockToTwelve_one :
    blockToTwelve (1 : Matrix BlockIndex BlockIndex ℂ) = 1 := by
  ext i j
  change (1 : Matrix BlockIndex BlockIndex ℂ) (blockIndexEquiv.symm i) (blockIndexEquiv.symm j) =
    (1 : ComplexMatrix 12) i j
  simp [Matrix.one_apply]

private theorem identity_grams :
    rowMatrix (octOne,0,0) + (1 / 8 : ℝ) • (∑ i, rowMatrix (0,standardOctonionBasis i,0)) +
      rowMatrix (0,0,1) = (1 : ComplexMatrix 12) := by
  have h := congrArg blockToTwelve block_identity_grams
  rw [map_add, map_add, map_smul, map_sum, blockToTwelve_one] at h
  exact h

private theorem row_dyad_diag0 : rowDyad (octOne,0,0) = diagAtom 0 := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [rowDyad, octDyad, diagAtom, scalar_zero, octNormSq_zero, octNormSq_one, octonionConj_zero,
      octonionMul_zero_right]

private theorem row_dyad_diag1 (i : Fin 8) : rowDyad (0,standardOctonionBasis i,0) = diagAtom 1 := by
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [rowDyad, octDyad, diagAtom, scalar_zero, octNormSq_zero, basis_norm, octonionConj_zero,
      octonionMul_zero_left, octonionMul_zero_right]

private theorem row_dyad_diag2 : rowDyad (0,0,1) = diagAtom 2 := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [rowDyad, octDyad, diagAtom, scalar_one, octNormSq_zero, octNormSq_one,
      octonionMul_zero_left]

private def rowLift (r : RowParameters) : twelveSlice :=
  ⟨rowMatrix r, Submodule.subset_span (Set.mem_range_self r)⟩

private def liftOfIdentity : twelveSlice :=
  rowLift (octOne,0,0) + (1 / 8 : ℝ) • (∑ i, rowLift (0,standardOctonionBasis i,0)) +
    rowLift (0,0,1)

theorem twelveIdentity_mem : (1 : ComplexMatrix 12) ∈ twelveSlice := by
  have h : liftOfIdentity.val = 1 := identity_grams
  rw [← h]
  exact liftOfIdentity.property

theorem twelveProjection_identity : twelveProjection ⟨1,twelveIdentity_mem⟩ = albertUnit := by
  have h : liftOfIdentity = ⟨1,twelveIdentity_mem⟩ := Subtype.ext identity_grams
  rw [← h]
  change twelveProjection (rowLift (octOne,0,0) +
    (1 / 8 : ℝ) • (∑ i, rowLift (0,standardOctonionBasis i,0)) + rowLift (0,0,1)) = _
  simp only [map_add, map_smul, map_sum, rowLift, twelveProjection_row, row_dyad_diag0,
    row_dyad_diag1, row_dyad_diag2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    show (1 / 8 : ℝ) * (↑(8 : ℕ) : ℝ) = 1 from by norm_num, one_smul]
  simpa only [Fin.sum_univ_three] using diagAtom_sum_eq_unit

end FiniteMemory.Lift
