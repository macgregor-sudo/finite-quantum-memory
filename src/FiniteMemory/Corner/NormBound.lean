/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.MatrixCP
public import FiniteMemory.Corner.LeastRank

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ}

private def repeatDiagonal (k : ℕ) (X : ComplexMatrix d) : AlbertSequential.AncillaMatrix k d :=
  fun i j => if i.1 = j.1 then X i.2 j.2 else 0

private theorem norm_repeatDiagonal_le (k : ℕ) (X : ComplexMatrix d) :
    ‖repeatDiagonal k X‖ ≤ ‖X‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v => ?_)
  let row (i : Fin k) : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun j => v (i, j)
  let F := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin k × Fin d) (repeatDiagonal k X)
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) X
  have hout (i : Fin k) (j : Fin d) :
      (F v) (i, j) = (T (row i)) j := by
    simp [F, T, Matrix.ofLp_toEuclideanCLM, repeatDiagonal, row, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
  have hin : (∑ i, ‖row i‖ ^ 2) = ‖v‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, row]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  calc
    ‖F v‖ ^ 2 = ∑ i, ‖T (row i)‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hout]
    _ ≤ ∑ i, (‖X‖ * ‖row i‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply (sq_le_sq₀ (by positivity) (by positivity)).2
      simpa only [T, Matrix.l2_opNorm_toEuclideanCLM] using T.le_opNorm (row i)
    _ = (‖X‖ * ‖v‖) ^ 2 := by simp [mul_pow, ← Finset.mul_sum, hin]

private def stackedAdjoint {k : ℕ} (K : Fin k → ComplexMatrix d) :
    Matrix (Fin k × Fin d) (Fin d) ℂ := fun i j => star (K i.1 j i.2)

private theorem stackedAdjoint_action {k : ℕ} (K : Fin k → ComplexMatrix d) (X : ComplexMatrix d) :
    (stackedAdjoint K).conjTranspose * repeatDiagonal k X * stackedAdjoint K =
      ∑ i, K i * X * (K i).conjTranspose := by
  classical
  have h (i j : Fin d) (a : Fin k) :
      ((stackedAdjoint K).conjTranspose * repeatDiagonal k X) i (a, j) = (K a * X) i j := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, repeatDiagonal, stackedAdjoint,
      Fintype.sum_prod_type, apply_ite]
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, stackedAdjoint, Fintype.sum_prod_type, ← h]

private theorem repeatDiagonal_one (k : ℕ) :
    repeatDiagonal k (1 : ComplexMatrix d) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h₁ : a = b <;> by_cases h₂ : i = j <;>
    simp [repeatDiagonal, Matrix.one_apply, Prod.ext_iff, h₁, h₂]

theorem IsCP.norm_le_apply_one {T : MatrixMap d} (hT : IsCP T) : ‖T‖ ≤ ‖T 1‖ := by
  obtain ⟨k, K, hK⟩ := hT.exists_kraus_fin
  let B := stackedAdjoint K
  have hTmat (X : ComplexMatrix d) : T X = B.conjTranspose * repeatDiagonal k X * B :=
    (hK X).trans (stackedAdjoint_action K X).symm
  have hT1 : ‖T 1‖ = ‖B‖ * ‖B‖ := by
    rw [hTmat, repeatDiagonal_one, Matrix.mul_one, Matrix.l2_opNorm_conjTranspose_mul_self]
  refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) (fun X => ?_)
  rw [hTmat, hT1]
  calc
    ‖B.conjTranspose * repeatDiagonal k X * B‖ ≤
        (‖B.conjTranspose‖ * ‖repeatDiagonal k X‖) * ‖B‖ := by
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (‖B‖ * ‖X‖) * ‖B‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]
      gcongr
      exact norm_repeatDiagonal_le _ _
    _ = (‖B‖ * ‖B‖) * ‖X‖ := by ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem QuotientDatum.norm_bound (D : QuotientDatum d V) {T : MatrixMap d} {g : V →L[ℝ] V}
    (hT : IsCP T) (h : D.Intertwines T g) :
    ‖T‖ ≤ ‖T 1‖ ∧ ‖T 1‖ ≤ D.μ₀⁻¹ * D.u (g (D.q D.X₀)) := by
  obtain ⟨hR, hq⟩ := h
  have hPSD := hT.pos (D.lower_bound)
  rw [map_sub, map_smul] at hPSD
  have hmono := matrixTrace_mono hPSD
  have hTrace : matrixTrace (T D.X₀) = D.u (g (D.q D.X₀)) := by
    rw [D.trace_eq ⟨T D.X₀, hR D.X₀⟩, hq]
  have hsmul (r : ℝ) (X : ComplexMatrix d) : matrixTrace ((r : ℂ) • X) = r * matrixTrace X := by
    change matrixTraceLinear d (r • X) = _
    rw [map_smul, matrixTraceLinear_apply, smul_eq_mul]
  rw [hsmul, hTrace] at hmono
  refine ⟨hT.norm_le_apply_one, (norm_le_matrixTrace (hT.pos Matrix.PosSemidef.one)).trans ?_⟩
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ D.μ₀_pos, mul_comm]
  exact hmono

namespace IntertwiningSemigroup

variable {D : QuotientDatum d V}

theorem norm_bound (P : IntertwiningSemigroup D) {T : MatrixMap d} {g : V →L[ℝ] V}
    (hT : (T, g) ∈ P.members) :
    ‖T‖ ≤ ‖T 1‖ ∧ ‖T 1‖ ≤ D.μ₀⁻¹ * D.u (g (D.q D.X₀)) :=
  D.norm_bound (P.cp hT) (P.intertwines hT)

theorem isCompact_fiber (P : IntertwiningSemigroup D) : IsCompact (P.fiber : Set (MatrixMap d)) := by
  let _ := FiniteDimensional.proper ℂ (MatrixMap d)
  apply Metric.isCompact_of_isClosed_isBounded
  · exact P.closed.preimage (continuous_id.prodMk continuous_const)
  · apply (Metric.isBounded_iff_subset_closedBall 0).2
    refine ⟨D.μ₀⁻¹ * matrixTrace (D.X₀ : ComplexMatrix d), fun T hT => ?_⟩
    have h := P.norm_bound (g := 1) hT
    simpa [Metric.mem_closedBall, dist_zero_right, D.trace_eq] using h.1.trans h.2

theorem matrixTrace_X₀_pos (D : QuotientDatum d V) :
    0 < matrixTrace (D.X₀ : ComplexMatrix d) := by
  have h := matrixTrace_mono D.lower_bound
  have he : matrixTrace ((D.μ₀ : ℂ) • (1 : ComplexMatrix d)) = D.μ₀ * d := by
    simp [matrixTrace, Matrix.trace_smul, Matrix.trace_one]
  rw [he] at h
  exact (mul_pos D.μ₀_pos (by exact_mod_cast D.dim_pos)).trans_le h

theorem zero_notMem_fiber (P : IntertwiningSemigroup D) : (0 : MatrixMap d) ∉ P.fiber := by
  intro hz
  obtain ⟨hR, hq⟩ := P.intertwines (g := 1) hz
  have hq₀ := hq D.X₀
  have ht := D.trace_eq ⟨(0 : MatrixMap d) D.X₀, hR D.X₀⟩
  rw [hq₀] at ht
  exact (ne_of_gt (matrixTrace_X₀_pos D)) (by
    rw [D.trace_eq]
    simpa [matrixTrace] using ht.symm)

theorem exists_leastRank_fiber_idempotent (P : IntertwiningSemigroup D) :
    ∃ U ∈ P.fiber, IsCP U ∧ U * U = U ∧
      ∀ T ∈ P.fiber, endomorphismRank U ≤ endomorphismRank T := by
  obtain ⟨U, hU, hUU, hRank⟩ := exists_leastRank_idempotent P.fiber P.isCompact_fiber
  exact ⟨U, hU, P.cp (g := 1) hU, hUU, hRank⟩

end IntertwiningSemigroup

end FiniteMemory
