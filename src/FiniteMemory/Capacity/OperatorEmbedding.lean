/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HermitianJordanEmbedding
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section

namespace AlbertSequential.FaithfulHermitianJordanEmbedding

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {P : UnitalJordanProduct E} {m : ℕ}

/-- Orthonormal coordinates of a faithful unital self-adjoint operator representation. -/
def ofSymmetricLinearMap (b : OrthonormalBasis (Fin m) ℂ V) (φ : E →ₗ[ℝ] Module.End ℂ V)
    (hInj : Function.Injective φ) (hUnit : φ P.unit = 1)
    (hProd : ∀ x y, φ (P.product x y) = (1 / 2 : ℝ) • (φ x * φ y + φ y * φ x))
    (hHerm : ∀ x, (φ x).IsSymmetric) : FaithfulHermitianJordanEmbedding P m := by
  let M := LinearMap.toMatrixOrthonormal b
  let e := M.toAlgEquiv.restrictScalars ℝ
  refine {
    map := e.toLinearMap.comp φ
    injective := e.injective.comp hInj
    hermitian := fun x => ?_
    unit := ?_
    jordan := fun x y => ?_ }
  · have hs : star (φ x) = φ x := (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp (hHerm x)
    change star (M (φ x)) = M (φ x)
    rw [← map_star, hs]
  · change e (φ P.unit) = 1
    rw [hUnit, map_one]
  · change e (φ (P.product x y)) = (1 / 2 : ℝ) • (e (φ x) * e (φ y) + e (φ y) * e (φ x))
    rw [hProd, map_smul, map_add, map_mul, map_mul]

end AlbertSequential.FaithfulHermitianJordanEmbedding
