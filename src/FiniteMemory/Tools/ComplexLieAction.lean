/- SPDX-License-Identifier: Apache-2.0 -/

module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section

namespace FiniteMemory.Tools

open scoped TensorProduct

variable {L A : Type*} [LieRing L] [LieAlgebra ℝ L]
  [LieRing A] [LieAlgebra ℝ A] [LieAlgebra ℂ A] [IsScalarTower ℝ ℂ A]

/-- Scalar extension of a real Lie homomorphism whose target is already a complex Lie algebra. -/
noncomputable def complexifyLieHom (r : L →ₗ⁅ℝ⁆ A) : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ A := by
  let f : (ℂ ⊗[ℝ] L) →ₗ[ℂ] A :=
    TensorProduct.AlgebraTensorModule.lift ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight r.toLinearMap)
  have hf (z : ℂ) (x : L) : f (z ⊗ₜ[ℝ] x) = z • r x := rfl
  refine { toLinearMap := f, map_lie' := fun {X Y} => ?_ }
  change f ⁅X, Y⁆ = ⁅f X, f Y⁆
  induction X using TensorProduct.inductionOn with
  | tmul z x =>
    induction Y using TensorProduct.inductionOn with
    | tmul w y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, hf, hf, hf, r.map_lie,
        smul_lie, lie_smul, smul_smul]
    | add a b ha hb =>
      rw [lie_add (z ⊗ₜ[ℝ] x) a b, map_add, ha, hb, map_add, lie_add]
  | add a b ha hb => simp only [add_lie, map_add, ha, hb]

@[simp] theorem complexifyLieHom_tmul (r : L →ₗ⁅ℝ⁆ A) (z : ℂ) (X : L) :
    complexifyLieHom r (z ⊗ₜ[ℝ] X) = z • r X := rfl

end FiniteMemory.Tools
