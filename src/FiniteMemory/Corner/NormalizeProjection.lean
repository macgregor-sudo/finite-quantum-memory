/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.EffrosProduct
public import FiniteMemory.Corner.Support

@[expose] public section

noncomputable section

namespace FiniteMemory

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ}

theorem IsCP.one_mulVec_eq_zero {U : MatrixMap d} (hU : IsCP U) {v : Fin d → ℂ}
    (hv : (U 1) *ᵥ v = 0) (X : ComplexMatrix d) : (U X) *ᵥ v = 0 := by
  classical
  obtain ⟨k, K, hK⟩ := hU.exists_kraus_fin
  have hSum : U 1 = ∑ i, K i * (K i).conjTranspose := by
    simpa only [Matrix.mul_one] using hK 1
  have hTerm (i : Fin k) : (K i).conjTranspose *ᵥ v = 0 := by
    apply (Matrix.self_mul_conjTranspose_mulVec_eq_zero (K i) v).mp
    refine mulVec_eq_zero_of_pos_bound (Matrix.posSemidef_self_mul_conjTranspose _) ?_ hv
    have he : U 1 - K i * (K i).conjTranspose =
        ∑ j ∈ (Finset.univ : Finset (Fin k)).erase i, K j * (K j).conjTranspose := by
      rw [hSum]
      exact sub_eq_of_eq_add (Finset.sum_erase_add _ (fun j => K j * (K j).conjTranspose)
        (Finset.mem_univ _)).symm
    rw [he]
    exact Matrix.posSemidef_sum _ (fun j _ => Matrix.posSemidef_self_mul_conjTranspose (K j))
  rw [hK X, Matrix.sum_mulVec]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Matrix.mulVec_mulVec, hTerm i, Matrix.mulVec_zero]

/-- Congruence normalization on the positive support of `U 1`, with the two rectangular
congruences and the inverse of `U 1` on that support exposed. -/
structure NormalizedProjection (U : MatrixMap d) where
  dim : ℕ
  dim_pos : 0 < dim
  dim_le : dim ≤ d
  support : Matrix (Fin d) (Fin dim) ℂ
  support_isometry : support.conjTranspose * support = 1
  factor : ComplexMatrix dim
  inverse : ComplexMatrix dim
  left_inverse : inverse * factor = 1
  right_inverse : factor * inverse = 1
  factor_eq : matrixCongruence support.conjTranspose (U 1) = factor * factor.conjTranspose
  roundtrip : ∀ X, matrixCongruence support (matrixCongruence support.conjTranspose (U X)) = U X

namespace NormalizedProjection

variable {U : MatrixMap d}

def embed (N : NormalizedProjection U) : ComplexMatrix N.dim →L[ℂ] ComplexMatrix d :=
  matrixCongruence (N.support * N.factor)

def reduce (N : NormalizedProjection U) : ComplexMatrix d →L[ℂ] ComplexMatrix N.dim :=
  matrixCongruence (N.inverse * N.support.conjTranspose)

def withUnit (N : NormalizedProjection U) : MatrixMap N.dim := N.reduce.comp (U.comp N.embed)

def supportInverse (N : NormalizedProjection U) : ComplexMatrix d :=
  (N.inverse * N.support.conjTranspose).conjTranspose * (N.inverse * N.support.conjTranspose)

theorem reduce_embed (N : NormalizedProjection U) : Function.LeftInverse N.reduce N.embed := by
  intro X
  have h : (N.inverse * N.support.conjTranspose) * (N.support * N.factor) = 1 := by
    calc
      _ = N.inverse * (N.support.conjTranspose * N.support) * N.factor := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [N.support_isometry, Matrix.mul_one, N.left_inverse]
  change matrixCongruence (N.inverse * N.support.conjTranspose) (matrixCongruence (N.support * N.factor) X) = X
  rw [← matrixCongruence_mul, h]
  simp

theorem embed_reduce_output (N : NormalizedProjection U) (X : ComplexMatrix d) :
    N.embed (N.reduce (U X)) = U X := by
  have h : (N.support * N.factor) * (N.inverse * N.support.conjTranspose) =
      N.support * N.support.conjTranspose := by
    calc
      _ = N.support * (N.factor * N.inverse) * N.support.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [N.right_inverse, Matrix.mul_one]
  change matrixCongruence (N.support * N.factor)
    (matrixCongruence (N.inverse * N.support.conjTranspose) (U X)) = U X
  rw [← matrixCongruence_mul, h, matrixCongruence_mul, N.roundtrip]

theorem embed_one (N : NormalizedProjection U) : N.embed 1 = U 1 := by
  change matrixCongruence (N.support * N.factor) 1 = U 1
  rw [matrixCongruence_mul]
  have h : matrixCongruence N.factor 1 = N.factor * N.factor.conjTranspose := by simp
  rw [h, ← N.factor_eq, N.roundtrip]

/-- The element `b` in the twisted Choi–Effros product `U (X * b * Y)` inverts `U 1` on its
support. -/
theorem supportInverse_mul (N : NormalizedProjection U) :
    U 1 * N.supportInverse = N.support * N.support.conjTranspose ∧
      N.supportInverse * U 1 = N.support * N.support.conjTranspose := by
  have h₁ : N.factor.conjTranspose * N.inverse.conjTranspose = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose N.left_inverse
  have h₂ : N.inverse.conjTranspose * N.factor.conjTranspose = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose N.right_inverse
  have hC : U 1 = N.support * (N.factor * N.factor.conjTranspose) * N.support.conjTranspose := by
    rw [← N.embed_one, NormalizedProjection.embed, matrixCongruence_apply, Matrix.mul_one,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hP : N.supportInverse = N.support * (N.inverse.conjTranspose * N.inverse) * N.support.conjTranspose := by
    simp only [NormalizedProjection.supportInverse, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  constructor
  · calc
      _ = N.support * N.factor * (N.factor.conjTranspose *
          (N.support.conjTranspose * N.support) * N.inverse.conjTranspose) * N.inverse *
            N.support.conjTranspose := by rw [hC, hP]; simp only [Matrix.mul_assoc]
      _ = _ := by
        simp only [N.support_isometry, Matrix.mul_one, h₁]
        rw [Matrix.mul_assoc N.support N.factor N.inverse, N.right_inverse, Matrix.mul_one]
  · calc
      _ = N.support * N.inverse.conjTranspose * (N.inverse *
          (N.support.conjTranspose * N.support) * N.factor) * N.factor.conjTranspose *
            N.support.conjTranspose := by rw [hC, hP]; simp only [Matrix.mul_assoc]
      _ = _ := by
        simp only [N.support_isometry, Matrix.mul_one, N.left_inverse]
        rw [Matrix.mul_assoc N.support N.inverse.conjTranspose N.factor.conjTranspose, h₂, Matrix.mul_one]

theorem withUnit_cp (N : NormalizedProjection U) (hU : IsCP U) : IsCP N.withUnit := by
  have h : RectAmplifiesPositive (U : ComplexMatrix d → ComplexMatrix d) := hU
  exact (matrixCongruence_amplifiesPositive _).comp (h.comp (matrixCongruence_amplifiesPositive _))

theorem withUnit_unital (N : NormalizedProjection U) (hUU : U * U = U) : N.withUnit 1 = 1 := by
  change N.reduce (U (N.embed 1)) = 1
  rw [N.embed_one, show U (U 1) = U 1 from congrArg (fun T : MatrixMap d => T 1) hUU,
    ← N.embed_one, N.reduce_embed]

theorem withUnit_idempotent (N : NormalizedProjection U) (hUU : U * U = U) :
    N.withUnit * N.withUnit = N.withUnit := by
  ext1 X
  change N.reduce (U (N.embed (N.reduce (U (N.embed X))))) = N.reduce (U (N.embed X))
  rw [N.embed_reduce_output, show U (U (N.embed X)) = U (N.embed X) from
    congrArg (fun T : MatrixMap d => T (N.embed X)) hUU]

theorem reduce_mul (N : NormalizedProjection U) (X Y : ComplexMatrix d) :
    N.reduce (X * N.supportInverse * Y) = N.reduce X * N.reduce Y := by
  simp only [NormalizedProjection.reduce, NormalizedProjection.supportInverse, matrixCongruence_apply,
    Matrix.mul_assoc]

/-- The congruence transports the twisted Choi–Effros product to the Choi–Effros product of the
unital idempotent. -/
theorem reduce_effrosMul (N : NormalizedProjection U) (X Y : ComplexMatrix d) :
    N.reduce (U (U X * N.supportInverse * U Y)) = N.withUnit (N.reduce (U X) * N.reduce (U Y)) := by
  rw [← N.reduce_mul]
  change _ = N.reduce (U (N.embed (N.reduce (U X * N.supportInverse * U Y))))
  have he (A : ComplexMatrix d) (hA : matrixCongruence N.support
      (matrixCongruence N.support.conjTranspose A) = A) : N.embed (N.reduce A) = A := by
    have h : (N.support * N.factor) * (N.inverse * N.support.conjTranspose) =
        N.support * N.support.conjTranspose := by
      calc
        _ = N.support * (N.factor * N.inverse) * N.support.conjTranspose := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [N.right_inverse, Matrix.mul_one]
    change matrixCongruence (N.support * N.factor) (matrixCongruence (N.inverse * N.support.conjTranspose) A) = A
    rwa [← matrixCongruence_mul, h, matrixCongruence_mul]
  have hm (A : ComplexMatrix d) : matrixCongruence N.support
      (matrixCongruence N.support.conjTranspose A) =
      (N.support * N.support.conjTranspose) * A * (N.support * N.support.conjTranspose) := by
    simp only [matrixCongruence_apply, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hx := N.roundtrip X
  have hy := N.roundtrip Y
  rw [hm] at hx hy
  let Q : ComplexMatrix d := N.support * N.support.conjTranspose
  have hQ : Q * Q = Q := by
    calc
      _ = N.support * (N.support.conjTranspose * N.support) * N.support.conjTranspose := by
        simp only [Q, Matrix.mul_assoc]
      _ = _ := by rw [N.support_isometry, Matrix.mul_one]
  have hleft : Q * U X = U X := by
    calc
      _ = Q * (Q * U X * Q) := congrArg (Q * ·) hx.symm
      _ = (Q * Q) * U X * Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ]; exact hx
  have hright : U Y * Q = U Y := by
    calc
      _ = (Q * U Y * Q) * Q := congrArg (· * Q) hy.symm
      _ = Q * U Y * (Q * Q) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ]; exact hy
  have hproduct : matrixCongruence N.support (matrixCongruence N.support.conjTranspose
      (U X * N.supportInverse * U Y)) = U X * N.supportInverse * U Y := by
    rw [hm]
    change Q * (U X * N.supportInverse * U Y) * Q = _
    calc
      _ = (Q * U X) * N.supportInverse * (U Y * Q) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hleft, hright]
  rw [he _ hproduct]

end NormalizedProjection

theorem IsCP.exists_normalizedProjection {U : MatrixMap d} (hU : IsCP U) (hU₀ : U ≠ 0) :
    Nonempty (NormalizedProjection U) := by
  let R := U.toLinearMap.range.restrictScalars ℝ
  have hStar (X : ComplexMatrix d) (hX : X ∈ R) : X.conjTranspose ∈ R := by
    obtain ⟨Y, hY⟩ := hX
    change U Y = X at hY
    exact ⟨Y.conjTranspose, (hU.map_conjTranspose Y).trans (congrArg Matrix.conjTranspose hY)⟩
  have h1 : U 1 ≠ 0 := by
    intro h
    apply hU₀
    have hn := hU.norm_le_apply_one
    rw [h, norm_zero] at hn
    exact (norm_eq_zero (a := U)).mp (le_antisymm hn (norm_nonneg _))
  have hKer (v : Fin d → ℂ) (hv : (U 1) *ᵥ v = 0) (X : ComplexMatrix d) (hX : X ∈ R) : X *ᵥ v = 0 := by
    obtain ⟨Y, hY⟩ := hX
    change U Y = X at hY
    rw [← hY]
    exact hU.one_mulVec_eq_zero hv Y
  obtain ⟨m, J, μ, hm, hmd, hJ, hμ, hLower, hRound⟩ :=
    exists_faithful_support_of_commonKernel R (hU.pos Matrix.PosSemidef.one) h1 hStar hKer
  let A := matrixCongruence J.conjTranspose (U 1)
  have hA : A.PosDef := by
    have hpos : ((μ : ℂ) • (1 : ComplexMatrix m)).PosDef := Matrix.PosDef.one.smul
      (RCLike.pos_iff.mpr ⟨hμ, Complex.ofReal_im μ⟩)
    have h := hpos.add_posSemidef hLower
    rwa [add_sub_cancel] at h
  obtain ⟨B, hB⟩ := AlbertSequential.exists_complexPositiveFactor hA.posSemidef
  have hdet : IsUnit B.det := by
    have h := (Matrix.isUnit_iff_isUnit_det A).mp ((hA.posSemidef.posDef_iff_isUnit).mp hA)
    rw [hB, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_left h
  exact ⟨⟨m, hm, hmd, J, hJ, B, B⁻¹, Matrix.nonsing_inv_mul B hdet,
    Matrix.mul_nonsing_inv B hdet, hB, fun X => hRound (U X) ⟨X, rfl⟩⟩⟩

end FiniteMemory
