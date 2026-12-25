module

public import FiniteMemory.Discussion.ComplexConeGroupLie

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator BigOperators MatrixGroups Nat
open Module NormedSpace FiniteMemory.Jordan FiniteMemory.Tools

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℂ n)

local notation "M" => ComplexMatrix n
local notation "SL" => Matrix.SpecialLinearGroup (Fin n) ℂ

private theorem matrix_exp_sq_zero (B : M) (hB : B ^ 2 = 0) : exp B = 1 + B := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  change (∑' k : ℕ, (k !⁻¹ : ℂ) • B ^ k) = _
  rw [tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp
  · intro k hk
    have hk2 : 2 ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    have he : B ^ k = 0 := by
      rw [← Nat.add_sub_of_le hk2, pow_add, hB, zero_mul]
    simp [he]

private theorem transvection_exp {i j : Fin n} (hij : i ≠ j) (z : ℂ) :
    ∃ B : M, B.trace = 0 ∧ exp B = (Matrix.SpecialLinearGroup.transvection hij z : SL) := by
  let B : M := Matrix.single i j z
  refine ⟨B, ?_, ?_⟩
  · exact Matrix.trace_single_eq_of_ne i j z hij
  · have hsq : B ^ 2 = 0 := by
      dsimp [B]
      rw [pow_two, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
    rw [matrix_exp_sq_zero B hsq, Matrix.SpecialLinearGroup.transvection_coe]

private theorem diag2_exp {i j : Fin n} (hij : i ≠ j) {z : ℂ} (hz : z ≠ 0) :
    ∃ B : M, B.trace = 0 ∧ exp B = (Matrix.SpecialLinearGroup.diag2n hij z hz : SL) := by
  let b := (Pi.single i (Complex.log z) : Fin n → ℂ) - Pi.single j (Complex.log z)
  refine ⟨Matrix.diagonal b, ?_, ?_⟩
  · simp [Matrix.trace_diagonal, b, Finset.sum_sub_distrib]
  · rw [Matrix.exp_diagonal, Matrix.SpecialLinearGroup.diag2n_coe]
    congr 1
    funext k
    have hExp := map_exp (Pi.evalAlgHom ℂ (fun _ : Fin n => ℂ) k) (continuous_apply k) b
    change exp b k = exp (b k) at hExp
    rw [hExp, ← Complex.exp_eq_exp_ℂ]
    by_cases hi : k = i
    · subst k
      simp [b, hij, Complex.exp_log hz]
    · by_cases hj : k = j
      · subst k
        simp [b, hi, Complex.exp_neg, Complex.exp_log hz]
      · simp [b, hi, hj]

/-- Every SLₙ(ℂ) congruence belongs to the group `G` of the cone. -/
theorem complexCongruenceSL_range_le_coneGroup (hJ : J.IsSimple) (hn : 2 ≤ n) :
    C.complexCongruenceSL.range ≤ J.coneGroup := by
  rintro _ ⟨V, rfl⟩
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let P (W : SL) : Prop := C.complexCongruenceSL W ∈ J.coneGroup
  have hexp (W : SL) (B : M) (hB : B.trace = 0) (he : exp B = (W : M)) : P W := by
    have hw : W = Matrix.SpecialLinearGroup.mk (exp B) (by rw [Matrix.det_exp, hB, exp_zero]) :=
      Subtype.ext he.symm
    change C.complexCongruenceSL W ∈ J.coneGroup
    rw [hw]
    have hEq := C.complexCone_exp_congruence B hB
    have hMem := J.exp_reducedStructureLie_mem_coneGroup hJ
      (C.complexConeTangent_mem_reduced hJ (by omega) B hB)
    exact hEq.symm ▸ hMem
  apply Matrix.SpecialLinearGroup.diagonal_transvection_induction' P V
  · intro i j hij z hz
    obtain ⟨B, hB, hExp⟩ := diag2_exp hij hz
    exact hexp _ B hB hExp
  · intro i j hij z
    obtain ⟨B, hB, hExp⟩ := transvection_exp hij z
    exact hexp _ B hB hExp
  · intro V W hV hW
    change C.complexCongruenceSL (V * W) ∈ J.coneGroup
    rw [map_mul]
    exact J.coneGroup.mul_mem hV hW

theorem complexCongruenceSL_range_eq_coneGroup (hJ : J.IsSimple) (hn : 2 ≤ n) :
    C.complexCongruenceSL.range = J.coneGroup :=
  le_antisymm (C.complexCongruenceSL_range_le_coneGroup hJ hn)
    (C.coneGroup_le_complexCongruenceSL_range hJ (by omega))

/-- For complex Hermitian matrices the group `G` of the cone is the projective special linear
group. -/
def complexConeGroupEquivPSL (hJ : J.IsSimple) (hn : 2 ≤ n) :
    Matrix.ProjectiveSpecialLinearGroup (Fin n) ℂ ≃* J.coneGroup := by
  have hk := C.complexCongruenceSL_ker (show 0 < n by omega)
  have hr := C.complexCongruenceSL_range_eq_coneGroup hJ hn
  change SL ⧸ Subgroup.center SL ≃* J.coneGroup
  exact (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    ((QuotientGroup.quotientKerEquivRange C.complexCongruenceSL).trans (MulEquiv.subgroupCongr hr))

end FiniteMemory.HermitianMatrixCoordinates
