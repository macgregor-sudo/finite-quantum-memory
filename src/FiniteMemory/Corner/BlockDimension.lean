/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.BlockBound
public import FiniteMemory.Corner.StarBlocks
public import Mathlib.Analysis.CStarAlgebra.Spectrum

@[expose] public section

noncomputable section

namespace FiniteMemory.UnitalCPProjection

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d r : ℕ} {n : Fin r → ℕ} {P : UnitalCPProjection d}

private def blockProjection (a : Σ i, Fin (n i)) : ∀ i, ComplexMatrix (n i) :=
  Pi.single a.1 (Matrix.single a.2 a.2 1)

private theorem blockProjection_star_mul (a : Σ i, Fin (n i)) :
    star (blockProjection a) * blockProjection a = blockProjection a := by
  funext i
  by_cases h : i = a.1
  · subst i
    change ((blockProjection a) a.1).conjTranspose * (blockProjection a) a.1 = (blockProjection a) a.1
    simp only [blockProjection, Pi.single_eq_same]
    have h₁ : (Matrix.single a.2 a.2 (1 : ℂ)).conjTranspose = Matrix.single a.2 a.2 1 := by
      ext p q
      simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
    rw [h₁]
    simp
  · simp [blockProjection, Pi.single_eq_of_ne h]

private theorem blockProjection_norm (a : Σ i, Fin (n i)) : ‖blockProjection a‖ = 1 := by
  rw [blockProjection, Pi.norm_single, ← Matrix.diagonal_single, Matrix.l2_opNorm_diagonal, Pi.norm_single]
  exact norm_one

private theorem sum_blockProjection : (∑ a : Σ i, Fin (n i), blockProjection a) = 1 := by
  classical
  funext i
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp only [blockProjection, Pi.single_eq_same, Pi.one_apply]
    exact Matrix.sum_single_one
  · intro j _ hj
    simp [blockProjection, Pi.single_eq_of_ne (Ne.symm hj)]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The sum of all block orders is at most the dimension of the support matrix. -/
theorem BlockCoordinates.blockDimension_le (C : P.BlockCoordinates r n) (hd : 0 < d) :
    ∑ i, n i ≤ d := by
  let e (a : Σ i, Fin (n i)) := C.equiv.symm (blockProjection a)
  let E (a : Σ i, Fin (n i)) := P.toMatrixLinear (e a)
  have hPSD (a : Σ i, Fin (n i)) : (E a).PosSemidef := by
    have h : star (e a) * e a = e a := by
      change star (C.equiv.symm (blockProjection a)) * C.equiv.symm (blockProjection a) = _
      rw [← map_star, ← map_mul, blockProjection_star_mul]
    have hp := P.cp.pos (Matrix.posSemidef_conjTranspose_mul_self (E a))
    change (P.op ((E a).conjTranspose * E a)).PosSemidef at hp
    have heq : P.op ((E a).conjTranspose * E a) = E a := congrArg P.toMatrixLinear h
    rwa [heq] at hp
  have hNorm (a : Σ i, Fin (n i)) : ‖E a‖ = 1 := by
    change ‖C.equiv.symm (blockProjection a)‖ = 1
    rw [StarAlgEquiv.norm_map, blockProjection_norm]
  have hSum : ∑ a, E a = 1 := by
    change (∑ a, P.toMatrixLinear (C.equiv.symm (blockProjection a))) = 1
    rw [← map_sum, ← map_sum, sum_blockProjection, map_one]
    rfl
  simpa only [Fintype.card_sigma, Fintype.card_fin] using
    cardinal_le_of_positive_partition_of_one hd E hPSD hNorm hSum

end FiniteMemory.UnitalCPProjection
