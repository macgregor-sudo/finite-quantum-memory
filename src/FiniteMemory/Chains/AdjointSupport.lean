module

public import FiniteMemory.Chains.SupportFrame

@[expose] public section

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

namespace FiniteMemory.Chains

/-- The adjoint of a CP map, compressed to the support at its initial position. -/
noncomputable def cutAdjoint {d r : ℕ} (K : Rect d r) (T : RectCPMap d d) : RectCPMap r d :=
  (RectCPMap.congruence Kᴴ).comp T.algebraicAdjoint

theorem cutAdjoint_trace {d r : ℕ} {σ : Square d} (K : Rect d r)
    (hK : K * (Kᴴ * σ * K) * Kᴴ = σ) (T : RectCPMap d d) (Y : Square d) :
    Matrix.trace ((Kᴴ * σ * K) * cutAdjoint K T Y) = Matrix.trace (Y * T σ) := by
  change Matrix.trace ((Kᴴ * σ * K) * (Kᴴ * T.algebraicAdjoint Y * (Kᴴ)ᴴ)) = _
  rw [Matrix.conjTranspose_conjTranspose, trace_compress_of_reconstruct K hK,
    Matrix.trace_mul_comm σ _, RectCPMap.trace_duality]

theorem cutAdjoint_kernel_complement {d r s : ℕ} {σ τ : Square d}
    (K : Rect d r) (J : Rect d s) (hJ : Jᴴ * J = 1)
    (hKRec : K * (Kᴴ * σ * K) * Kᴴ = σ) (hJRec : J * (Jᴴ * τ * J) * Jᴴ = τ)
    {μ : ℝ} (hμ : 0 < μ) (hLower : (Kᴴ * σ * K - (μ : ℂ) • (1 : Square r)).PosSemidef)
    (T : RectCPMap d d) (hσ : σ.PosSemidef) (hdom : (τ-T σ).PosSemidef) :
    cutAdjoint K T (1-J*Jᴴ) = 0 := by
  apply trace_pos_mul_eq_zero hμ hLower ((cutAdjoint K T).positive (frameProjection_complement_positive J hJ))
  rw [cutAdjoint_trace K hKRec]
  have hrec := compressed_reconstruct_of_dominated J hJ hJRec (T.positive hσ) hdom
  rw [frame_complement_trace_zero J hJ hrec, Matrix.trace_zero, Complex.zero_re]

theorem cutAdjoint_drop_complement {d r s : ℕ} (K : Rect d r) (J : Rect d s)
    (hK : Kᴴ * K = 1) (hJ : Jᴴ * J = 1) (T : RectCPMap d d)
    (hz : cutAdjoint K T (1-J*Jᴴ) = 0) (Y : Square d) :
    cutAdjoint K T (J * (Jᴴ * Y * J) * Jᴴ) = cutAdjoint K T Y := by
  let P := 1 - J * Jᴴ
  let D := cutAdjoint K T
  let G : RectCPMap d d := (RectCPMap.congruence K).comp D
  let H : MatrixMap d := LinearMap.toContinuousLinearMap G.map
  have hH : IsCP H := (isRectCP_iff_rectAmplifiesPositive _).mp G.isCP
  have hz' : H P = 0 := by
    change K * D P * Kᴴ = 0
    rw [show D P = 0 from hz, Matrix.mul_zero, Matrix.zero_mul]
  have hy (X : Square d) := hH.map_mul_eq_zero_of_pos_kernel (frameProjection_complement_positive J hJ) hz' X
  have hL (X : Square d) : H ((1-P)*X) = H X := by
    rw [Matrix.sub_mul, Matrix.one_mul, map_sub, (hy X).1, sub_zero]
  have hR (X : Square d) : H (X*(1-P)) = H X := by
    rw [Matrix.mul_sub, Matrix.mul_one, map_sub, (hy X).2, sub_zero]
  have hJ' : 1 - P = J * Jᴴ := by dsimp [P]; abel
  have hh : H (J * (Jᴴ * Y * J) * Jᴴ) = H Y := by
    have he : J * (Jᴴ * Y * J) * Jᴴ = (1-P) * Y * (1-P) := by
      rw [hJ']
      simp only [Matrix.mul_assoc]
    rw [he, hR, hL]
  have hi := matrixCongruence_left_inverse K hK
  apply hi.injective
  exact hh

end FiniteMemory.Chains
