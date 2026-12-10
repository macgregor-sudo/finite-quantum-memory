module

public import FiniteMemoryTargets.Definitions
public import FiniteMemory.Corner.BlockOrder

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open FiniteMemory Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {m : ℕ} {U : Op m} {hU : IsCP U} {hUU : U*U=U}
    (C : BlockCorner U hU hUU)

def blockTheta : Mat m →ₗ[ℂ] C.algebra := C.theta.toLinearMap.comp U.toLinearMap.rangeRestrict

theorem physicalBlockAlgebra : blockAlgebra C.blockSize U (blockTheta C) := by
  let N := C.normalization
  let A := N.support
  let b := N.supportInverse
  have hid (x : Mat m) : U (U x) = U x := DFunLike.congr_fun hUU x
  have hh (x : Mat m) : blockTheta C (U x) = blockTheta C x :=
    congrArg C.theta (Subtype.ext (hid x))
  refine ⟨C.theta.surjective.comp (fun ⟨v,x,hx⟩ => ⟨x,Subtype.ext hx⟩),?_,?_,?_,b,?_,?_,?_,?_,?_⟩
  · ext x
    change C.theta (U.toLinearMap.rangeRestrict x) = 0 ↔ U x = 0
    rw [← map_zero C.theta, C.theta.injective.eq_iff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  · exact (hh 1).trans C.theta_unit
  · intro x
    refine ⟨hh x,?_⟩
    have h := C.theta_adjoint (U.toLinearMap.rangeRestrict x)
    exact (congrArg C.theta (Subtype.ext (hU.map_conjTranspose x))).trans h
  · rw [N.supportInverse_mul.1,← N.embed_one]
    change A * Aᴴ * (A * N.factor * (1 : Mat N.dim) * (A*N.factor)ᴴ) = A * N.factor * (1 : Mat N.dim) * (A*N.factor)ᴴ
    simp only [Matrix.mul_assoc, Matrix.mul_one]
    rw [← Matrix.mul_assoc Aᴴ A, N.support_isometry,Matrix.one_mul]
  · rw [N.supportInverse_mul.2]
    change A * Aᴴ * ((N.inverse * Aᴴ)ᴴ * (N.inverse * Aᴴ)) = (N.inverse * Aᴴ)ᴴ * (N.inverse * Aᴴ)
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A,N.support_isometry,Matrix.one_mul]
  · rw [N.supportInverse_mul.1]
    exact Matrix.isHermitian_mul_conjTranspose_self _
  · rw [N.supportInverse_mul.2]
    exact Matrix.isHermitian_mul_conjTranspose_self _
  · intro x y
    exact C.theta_mul (U.toLinearMap.rangeRestrict x) (U.toLinearMap.rangeRestrict y)

end FiniteMemoryTargets
