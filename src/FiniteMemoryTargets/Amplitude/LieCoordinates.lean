module

public import FiniteMemoryTargets.PublicJordan
public import FiniteMemoryTargets.WordCoordinates
public import FiniteMemory.Amplitudes.HermitianJordanCorner
public import FiniteMemory.Tools.Vandermonde

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open FiniteMemory FiniteMemory.Tools FiniteMemory.Amplitudes FiniteMemory.Jordan Matrix Module
open scoped Matrix Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} (Q : JordanSpace N)
local notation "J" => publicData Q
local notation "b" => publicBasis N
local notation "E" => PublicHilbert N
local notation "α" => LinearMap.toMatrixAlgEquiv b

theorem coordinate_lieCone (Z : End ℝ E) : α Z ∈ lieCone Q ↔ Z ∈ (publicData Q).reducedStructureLie := by
  let : Nontrivial E := ⟨⟨(publicData Q).unit,0,(publicData_simple Q).1⟩⟩
  rw [← (publicData Q).endLieAlgebra_coneGroup_eq (publicData_simple Q),mem_endLieAlgebra _ (publicData Q).coneGroup_isClosed]
  change (∀ t : ℝ, NormedSpace.exp (t • α Z) ∈ coneGroup Q) ↔ _
  apply forall_congr'
  intro t
  have hh := coordinate_coneGroup b (publicData_square Q) (expEndUnit (t • Z))
  rw [hh]
  change _ ↔ (LinearMap.toMatrixAlgEquiv (publicBasis N)) (expEndUnit (t • Z) : End ℝ E) ∈ _
  rw [coe_expEndUnit,matrix_expEnd,map_smul]

theorem coordinate_leftMul (x : E) : α ((publicData Q).product.product x) = leftMul Q ((publicBasis N).equivFun x) := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := (publicBasis N).equivFun.surjective v
  rw [leftMul, Matrix.toLin'_toMatrix']
  change (α ((publicData Q).product.product x)) *ᵥ (publicBasis N).equivFun z = (Q.mul ((publicBasis N).equivFun x) ((publicBasis N).equivFun z))
  exact (LinearMap.toMatrix_mulVec_repr b b _ z).trans (publicData_product Q x z)

theorem trace_zero_of_leftMul (x : E) (h : (leftMul Q ((publicBasis N).equivFun x)).trace = 0) : (publicData Q).trace x = 0 := by
  let : Nontrivial E := ⟨⟨(publicData Q).unit,0,(publicData_simple Q).1⟩⟩
  have htr : (publicData Q).product.regularTrace x = 0 := by
    change LinearMap.trace ℝ E ((publicData Q).product.product x) = 0
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    exact (congrArg Matrix.trace (coordinate_leftMul Q x)).trans h
  rw [(publicData Q).regularTrace_eq_rank_scaled_trace (publicData_simple Q)] at htr
  exact (mul_eq_zero.mp htr).resolve_left (div_ne_zero
    (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') (Nat.cast_ne_zero.mpr (by have := publicData_rank Q; omega)))

def reducedProjection : EndR N →ₗ[ℝ] (publicData Q).reducedStructureLie :=
  (Classical.choose (LinearMap.id (R := ℝ) (M := (publicData Q).reducedStructureLie.toSubmodule)).exists_extend).comp (LinearMap.toMatrixAlgEquiv (publicBasis N)).symm.toLinearMap

theorem reducedProjection_apply (Z : (publicData Q).reducedStructureLie) : reducedProjection Q (α Z.val) = Z := by
  let f := LinearMap.id (R := ℝ) (M := (publicData Q).reducedStructureLie.toSubmodule)
  have he := Classical.choose_spec f.exists_extend
  change (Classical.choose f.exists_extend) ((LinearMap.toMatrixAlgEquiv (publicBasis N)).symm (α Z.val)) = Z
  rw [(LinearMap.toMatrixAlgEquiv (publicBasis N)).symm_apply_apply]
  exact congrArg (fun g : (publicData Q).reducedStructureLie.toSubmodule →ₗ[ℝ] (publicData Q).reducedStructureLie => g Z) he

end FiniteMemoryTargets
