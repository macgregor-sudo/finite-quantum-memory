/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

namespace FiniteMemory.Tools

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Ring K] [StarRing K]

/-- Commuting with all self-adjoint matrices forces a scalar matrix. Diagonal matrix units
and their products with symmetric sums give all the off-diagonal matrix units. -/
theorem mem_range_scalar_of_commutes_selfAdjoint (B : Matrix ι ι K)
    (hB : ∀ X : Matrix ι ι K, star X = X → Commute B X) :
    B ∈ Set.range (Matrix.scalar ι) := by
  have hSingle (i j : ι) : star (Matrix.single i j (1 : K) : Matrix ι ι K) =
      Matrix.single j i 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]
  apply Matrix.mem_range_scalar_of_commute_single
  intro i j hij
  have hdiag := hB _ (hSingle i i)
  have hsym := hB (Matrix.single i j 1 + Matrix.single j i 1) (by
    rw [star_add, hSingle, hSingle, add_comm])
  have h := (hdiag.mul_right hsym).symm
  simpa only [mul_add, Matrix.single_mul_single_same, one_mul,
    Matrix.single_mul_single_of_ne _ _ _ _ hij, add_zero] using h

end FiniteMemory.Tools
