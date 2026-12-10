/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.EffrosProduct

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped ComplexOrder Matrix.Norms.L2Operator

structure UnitalCPProjection (d : ℕ) where
  op : MatrixMap d
  cp : IsCP op
  idempotent : op * op = op
  unital : op 1 = 1

namespace UnitalCPProjection

variable {d : ℕ} (P : UnitalCPProjection d)

/-- The range with multiplication given by the Choi–Effros product. -/
def Range : Type := P.op.toLinearMap.range

def asRange (x : P.Range) : P.op.toLinearMap.range := x

def ofRange (x : P.op.toLinearMap.range) : P.Range := x

instance : CoeOut P.Range (ComplexMatrix d) := ⟨fun x => (P.asRange x).1⟩

theorem ext {x y : P.Range} (h : (x : ComplexMatrix d) = (y : ComplexMatrix d)) : x = y :=
  Subtype.ext h

instance : NormedAddCommGroup P.Range :=
  inferInstanceAs (NormedAddCommGroup P.op.toLinearMap.range)

instance : NormedSpace ℂ P.Range :=
  inferInstanceAs (NormedSpace ℂ P.op.toLinearMap.range)

instance : FiniteDimensional ℂ P.Range :=
  inferInstanceAs (FiniteDimensional ℂ P.op.toLinearMap.range)

instance : CompleteSpace P.Range :=
  (Submodule.isClosed_of_finiteDimensional P.op.toLinearMap.range).completeSpace_coe

theorem fix (x : P.Range) : P.op x = (x : ComplexMatrix d) := by
  obtain ⟨y, hy⟩ := (P.asRange x).property
  change P.op y = (x : ComplexMatrix d) at hy
  rw [← hy]
  exact congrArg (fun T : MatrixMap d => T y) P.idempotent

instance : Ring P.Range where
  __ := (inferInstance : NormedAddCommGroup P.Range).toAddCommGroup
  one := P.ofRange ⟨1, ⟨1, P.unital⟩⟩
  mul x y := P.ofRange (effrosMul P.op (P.asRange x) (P.asRange y))
  mul_assoc x y z := (P.cp.effrosMul_assoc P.idempotent P.unital (P.asRange x) (P.asRange y) (P.asRange z))
  one_mul x := P.ext (by change P.op (1 * (x : ComplexMatrix d)) = _; rw [Matrix.one_mul, P.fix x])
  mul_one x := P.ext (by change P.op ((x : ComplexMatrix d) * 1) = _; rw [Matrix.mul_one, P.fix x])
  zero_mul x := P.ext (by change P.op (0 * (x : ComplexMatrix d)) = 0; rw [Matrix.zero_mul, map_zero])
  mul_zero x := P.ext (by change P.op ((x : ComplexMatrix d) * 0) = 0; rw [Matrix.mul_zero, map_zero])
  left_distrib x y z := P.ext (by
    change P.op ((x : ComplexMatrix d) * ((y : ComplexMatrix d) + z)) =
      P.op ((x : ComplexMatrix d) * y) + P.op ((x : ComplexMatrix d) * z)
    rw [Matrix.mul_add, map_add])
  right_distrib x y z := P.ext (by
    change P.op (((x : ComplexMatrix d) + y) * (z : ComplexMatrix d)) =
      P.op ((x : ComplexMatrix d) * z) + P.op ((y : ComplexMatrix d) * z)
    rw [Matrix.add_mul, map_add])

@[simp] theorem coe_mul (x y : P.Range) : ((x * y : P.Range) : ComplexMatrix d) =
    P.op ((x : ComplexMatrix d) * y) := rfl

@[simp] theorem coe_one : ((1 : P.Range) : ComplexMatrix d) = 1 := rfl

@[simp] theorem coe_add (x y : P.Range) : ((x + y : P.Range) : ComplexMatrix d) =
    (x : ComplexMatrix d) + (y : ComplexMatrix d) := rfl

@[simp] theorem coe_smul (c : ℂ) (x : P.Range) : ((c • x : P.Range) : ComplexMatrix d) =
    c • (x : ComplexMatrix d) := rfl

def toMatrixLinear : P.Range →ₗ[ℂ] ComplexMatrix d where
  toFun x := x
  map_add' := P.coe_add
  map_smul' := P.coe_smul

instance : Algebra ℂ P.Range :=
  Algebra.ofModule
    (fun c x y => P.ext (by rw [coe_mul, coe_smul, coe_smul, coe_mul, Matrix.smul_mul, map_smul]))
    (fun c x y => P.ext (by rw [coe_mul, coe_smul, coe_smul, coe_mul, Matrix.mul_smul, map_smul]))

instance : StarRing P.Range where
  star x := P.ofRange ⟨(x : ComplexMatrix d).conjTranspose, ⟨(x : ComplexMatrix d).conjTranspose, by
    change P.op (x : ComplexMatrix d).conjTranspose = (x : ComplexMatrix d).conjTranspose
    rw [P.cp.map_conjTranspose, P.fix x]⟩⟩
  star_involutive x := P.ext (Matrix.conjTranspose_conjTranspose (x : ComplexMatrix d))
  star_add x y := P.ext (Matrix.conjTranspose_add (x : ComplexMatrix d) (y : ComplexMatrix d))
  star_mul x y := P.ext (by
    change (P.op ((x : ComplexMatrix d) * y)).conjTranspose =
      P.op ((y : ComplexMatrix d).conjTranspose * (x : ComplexMatrix d).conjTranspose)
    rw [← P.cp.map_conjTranspose, Matrix.conjTranspose_mul])

@[simp] theorem coe_star (x : P.Range) : ((star x : P.Range) : ComplexMatrix d) =
    (x : ComplexMatrix d).conjTranspose := rfl

instance : StarModule ℂ P.Range where
  star_smul c x := P.ext (Matrix.conjTranspose_smul c (x : ComplexMatrix d))

instance : NormedRing P.Range where
  __ := (inferInstance : Ring P.Range)
  __ := (inferInstance : NormedAddCommGroup P.Range)
  norm_mul_le x y := P.cp.effrosMul_norm_le P.unital (P.asRange x) (P.asRange y)

instance : NormedAlgebra ℂ P.Range where
  __ := (inferInstance : Algebra ℂ P.Range)
  norm_smul_le c x := (norm_smul_le c (P.asRange x))

instance : CStarAlgebra P.Range where
  norm_mul_self_le x := (P.cp.effrosMul_star_norm P.idempotent P.unital (P.asRange x)).ge

end UnitalCPProjection

end FiniteMemory
