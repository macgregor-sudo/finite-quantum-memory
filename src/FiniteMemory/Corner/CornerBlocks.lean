/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.BlockDimension
public import FiniteMemory.Corner.NormalizedRange

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} {U : MatrixMap d}

def NormalizedProjection.toUnitalCPProjection (N : NormalizedProjection U) (hU : IsCP U)
    (hUU : U * U = U) : UnitalCPProjection N.dim :=
  ⟨N.withUnit, N.withUnit_cp hU, N.withUnit_idempotent hUU, N.withUnit_unital hUU⟩

def UnitalCPProjection.rangeLinearEquiv (P : UnitalCPProjection d) :
    P.op.toLinearMap.range ≃ₗ[ℂ] P.Range :=
  { toFun := P.ofRange
    invFun := P.asRange
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Matrix block data for the range of the CP idempotent `U`. -/
structure BlockCorner (U : MatrixMap d) (hU : IsCP U) (hUU : U * U = U) where
  normalization : NormalizedProjection U
  blockCount : ℕ
  blockSize : Fin blockCount → ℕ
  coordinates : (normalization.toUnitalCPProjection hU hUU).BlockCoordinates blockCount blockSize
  blockSize_sum : ∑ i, blockSize i ≤ d

namespace BlockCorner

variable {hU : IsCP U} {hUU : U * U = U}

abbrev algebra (C : BlockCorner U hU hUU) := ∀ i, ComplexMatrix (C.blockSize i)

/-- The map `Θ` obtained by normalizing the support and then taking block coordinates. -/
def theta (C : BlockCorner U hU hUU) : U.toLinearMap.range ≃ₗ[ℂ] C.algebra :=
  (C.normalization.rangeEquiv hUU).trans
    ((C.normalization.toUnitalCPProjection hU hUU).rangeLinearEquiv.trans C.coordinates.equiv.toAlgEquiv.toLinearEquiv)

def rangeAdjoint (hU : IsCP U) (X : U.toLinearMap.range) : U.toLinearMap.range :=
  ⟨(X : ComplexMatrix d).conjTranspose, by
    obtain ⟨A, hA⟩ := X.property
    change U A = (X : ComplexMatrix d) at hA
    exact ⟨A.conjTranspose, (hU.map_conjTranspose A).trans (congrArg Matrix.conjTranspose hA)⟩⟩

theorem theta_mul (C : BlockCorner U hU hUU) (X Y : U.toLinearMap.range) :
    C.theta (C.normalization.nonunitalEffrosMul X Y) = C.theta X * C.theta Y := by
  change C.coordinates.equiv ((C.normalization.toUnitalCPProjection hU hUU).ofRange
    (C.normalization.rangeEquiv hUU (C.normalization.nonunitalEffrosMul X Y))) = _
  rw [C.normalization.rangeEquiv_mul hUU]
  exact map_mul C.coordinates.equiv _ _

theorem theta_adjoint (C : BlockCorner U hU hUU) (X : U.toLinearMap.range) :
    C.theta (rangeAdjoint hU X) = star (C.theta X) := by
  let N := C.normalization
  let P := N.toUnitalCPProjection hU hUU
  change C.coordinates.equiv (P.ofRange (N.rangeEquiv hUU (rangeAdjoint hU X))) =
    star (C.coordinates.equiv (P.ofRange (N.rangeEquiv hUU X)))
  rw [← map_star]
  apply congrArg C.coordinates.equiv
  apply P.ext
  change N.reduce (X : ComplexMatrix d).conjTranspose = (N.reduce X).conjTranspose
  simp only [NormalizedProjection.reduce, matrixCongruence_apply, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem theta_unit (C : BlockCorner U hU hUU) : C.theta ⟨U 1, ⟨1, rfl⟩⟩ = 1 := by
  let N := C.normalization
  let P := N.toUnitalCPProjection hU hUU
  change C.coordinates.equiv (P.ofRange (N.rangeEquiv hUU ⟨U 1, ⟨1, rfl⟩⟩)) = 1
  rw [show P.ofRange (N.rangeEquiv hUU ⟨U 1, ⟨1, rfl⟩⟩) = 1 from
    P.ext (N.rangeEquiv_unit hUU), map_one]

theorem blockCount_pos (C : BlockCorner U hU hUU) : 0 < C.blockCount := by
  by_contra! hn
  have hZ : IsEmpty (Fin C.blockCount) := by
    rw [Nat.eq_zero_of_le_zero hn]
    exact Fin.isEmpty
  have hzero : C.theta ⟨U 1, ⟨1, rfl⟩⟩ = C.theta 0 := funext fun i => (hZ.false i).elim
  have h := congrArg (fun X : U.toLinearMap.range => (X : ComplexMatrix d)) (C.theta.injective hzero)
  have hs := C.normalization.embed_one
  rw [show U 1 = 0 from h] at hs
  have hn1 := C.normalization.reduce_embed (1 : ComplexMatrix C.normalization.dim)
  rw [hs, map_zero] at hn1
  let j : Fin C.normalization.dim := ⟨0, C.normalization.dim_pos⟩
  have heq := congrArg (fun M : ComplexMatrix C.normalization.dim => M j j) hn1
  simp at heq

end BlockCorner

theorem exists_blockCorner {U : MatrixMap d} (hU : IsCP U) (hUU : U * U = U) (hNZ : U ≠ 0) :
    Nonempty (BlockCorner U hU hUU) := by
  obtain ⟨N⟩ := hU.exists_normalizedProjection hNZ
  let P := N.toUnitalCPProjection hU hUU
  obtain ⟨r, n, ⟨B⟩⟩ := P.exists_starBlocks
  exact ⟨⟨N, r, n, B, (B.blockDimension_le N.dim_pos).trans N.dim_le⟩⟩

end FiniteMemory
