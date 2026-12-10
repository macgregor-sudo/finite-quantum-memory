/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Tools.Vandermonde
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

namespace FiniteMemory.Tools

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The determinant of the real endomorphism exponential is the exponential of its trace.
The matrix identity is `Matrix.det_exp` from Tau Ceti. -/
theorem det_expEnd (X : Module.End ℝ V) :
    LinearMap.det (expEnd X) = Real.exp (LinearMap.trace ℝ V X) := by
  let b := Module.finBasis ℝ V
  rw [← LinearMap.det_toMatrix b, LinearMap.trace_eq_matrix_trace ℝ b, Real.exp_eq_exp_ℝ]
  change Matrix.det (LinearMap.toMatrixAlgEquiv b (expEnd X)) =
    NormedSpace.exp (Matrix.trace (LinearMap.toMatrixAlgEquiv b X))
  rw [matrix_expEnd, Matrix.det_exp]

theorem det_expEnd_eq_one_iff (X : Module.End ℝ V) :
    LinearMap.det (expEnd X) = 1 ↔ LinearMap.trace ℝ V X = 0 := by
  rw [det_expEnd, Real.exp_eq_one_iff]

end FiniteMemory.Tools
