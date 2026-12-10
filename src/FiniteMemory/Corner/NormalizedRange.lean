/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.NormalizeProjection
public import FiniteMemory.Corner.RangeQuotient

@[expose] public section

noncomputable section

namespace FiniteMemory.NormalizedProjection

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} {U : MatrixMap d}

/-- The congruence normalization is a complete order equivalence of the ranges. -/
def rangeEquiv (N : NormalizedProjection U) (hUU : U * U = U) :
    U.toLinearMap.range ≃ₗ[ℂ] N.withUnit.toLinearMap.range := by
  let R := U.toLinearMap.range
  let S := N.withUnit.toLinearMap.range
  have hFix (X : R) : U X = (X : ComplexMatrix d) := by
    obtain ⟨A, hA⟩ := X.property
    change U A = (X : ComplexMatrix d) at hA
    rw [← hA]
    exact congrArg (fun T : MatrixMap d => T A) hUU
  have hRound (X : R) : N.embed (N.reduce X) = (X : ComplexMatrix d) := by
    obtain ⟨A, hA⟩ := X.property
    change U A = (X : ComplexMatrix d) at hA
    rw [← hA, N.embed_reduce_output]
  let f : R →ₗ[ℂ] S := (N.reduce.toLinearMap.comp R.subtype).codRestrict S (by
    intro X
    refine ⟨N.reduce X, ?_⟩
    change N.reduce (U (N.embed (N.reduce X))) = N.reduce X
    rw [hRound X, hFix X])
  let b : S →ₗ[ℂ] R := (N.embed.toLinearMap.comp S.subtype).codRestrict R (by
    intro Y
    obtain ⟨A, hA⟩ := Y.property
    change N.reduce (U (N.embed A)) = (Y : ComplexMatrix N.dim) at hA
    change N.embed Y ∈ R
    rw [← hA, N.embed_reduce_output]
    exact ⟨N.embed A, rfl⟩)
  exact
    { f with
      invFun := b
      left_inv := fun X => Subtype.ext (hRound X)
      right_inv := fun Y => Subtype.ext (N.reduce_embed Y) }

@[simp] theorem rangeEquiv_apply (N : NormalizedProjection U) (hUU : U * U = U)
    (X : U.toLinearMap.range) :
    (N.rangeEquiv hUU X : ComplexMatrix N.dim) = N.reduce X := rfl

@[simp] theorem rangeEquiv_symm_apply (N : NormalizedProjection U) (hUU : U * U = U)
    (X : N.withUnit.toLinearMap.range) :
    ((N.rangeEquiv hUU).symm X : ComplexMatrix d) = N.embed X := rfl

theorem rangeEquiv_cp (N : NormalizedProjection U) (hUU : U * U = U) : IsCPOn (N.rangeEquiv hUU) :=
  IsCPOn.of_rectAmbient (matrixCongruence_amplifiesPositive _) (fun _ => rfl)

theorem rangeEquiv_symm_cp (N : NormalizedProjection U) (hUU : U * U = U) : IsCPOn (N.rangeEquiv hUU).symm :=
  IsCPOn.of_rectAmbient (matrixCongruence_amplifiesPositive _) (fun _ => rfl)

/-- The product on the original nonunital range uses the inverse on the support of `U 1`. -/
def nonunitalEffrosMul (N : NormalizedProjection U) (X Y : U.toLinearMap.range) : U.toLinearMap.range :=
  ⟨U ((X : ComplexMatrix d) * N.supportInverse * (Y : ComplexMatrix d)), ⟨_, rfl⟩⟩

theorem rangeEquiv_mul (N : NormalizedProjection U) (hUU : U * U = U) (X Y : U.toLinearMap.range) :
    N.rangeEquiv hUU (N.nonunitalEffrosMul X Y) =
      effrosMul N.withUnit (N.rangeEquiv hUU X) (N.rangeEquiv hUU Y) := by
  obtain ⟨A, hA⟩ := X.property
  obtain ⟨B, hB⟩ := Y.property
  change U A = (X : ComplexMatrix d) at hA
  change U B = (Y : ComplexMatrix d) at hB
  apply Subtype.ext
  change N.reduce (U ((X : ComplexMatrix d) * N.supportInverse * Y)) = N.withUnit (N.reduce X * N.reduce Y)
  rw [← hA, ← hB]
  exact N.reduce_effrosMul A B

theorem rangeEquiv_unit (N : NormalizedProjection U) (hUU : U * U = U) :
    (N.rangeEquiv hUU ⟨U 1, ⟨1, rfl⟩⟩ : ComplexMatrix N.dim) = 1 := by
  change N.reduce (U 1) = 1
  rw [← N.embed_one, N.reduce_embed]

theorem nonunitalEffrosMul_assoc (N : NormalizedProjection U) (hU : IsCP U) (hUU : U * U = U)
    (X Y Z : U.toLinearMap.range) :
    N.nonunitalEffrosMul (N.nonunitalEffrosMul X Y) Z = N.nonunitalEffrosMul X (N.nonunitalEffrosMul Y Z) := by
  apply (N.rangeEquiv hUU).injective
  simp only [N.rangeEquiv_mul hUU]
  exact (N.withUnit_cp hU).effrosMul_assoc (N.withUnit_idempotent hUU) (N.withUnit_unital hUU) ..

end FiniteMemory.NormalizedProjection
