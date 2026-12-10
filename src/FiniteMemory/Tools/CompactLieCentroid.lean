module

public import FiniteMemory.Tools.ComplexLieSimplicity
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis

/-! A compact skew-matrix factor obstructs an adjoint-commuting complex structure. -/

public section
noncomputable section

namespace FiniteMemory.LieComplexification

open Matrix
open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem trace_double_bracket (X Y : Matrix n n ℝ) :
    Matrix.trace (⁅X,⁅X,Y⁆⁆ * Y) = -Matrix.trace (⁅X,Y⁆ * ⁅X,Y⁆) := by
  let Z : Matrix n n ℝ := ⁅X,Y⁆
  change Matrix.trace ((X * Z - Z * X) * Y) = -Matrix.trace (Z * Z)
  rw [sub_mul, Matrix.trace_sub]
  have hrot : Matrix.trace ((X * Z) * Y) = Matrix.trace (Z * (Y * X)) := by
    rw [mul_assoc, Matrix.trace_mul_comm X (Z * Y), mul_assoc]
  rw [hrot, mul_assoc, ← Matrix.trace_sub, ← mul_sub,
    show Y*X-X*Y = -Z from (neg_sub _ _).symm, mul_neg, Matrix.trace_neg]

omit [DecidableEq n] in
private theorem skew_trace_square {Z : Matrix n n ℝ} (hz : Zᵀ = -Z) :
    -Matrix.trace (Z * Z) = ∑ i, ∑ j, Z j i * Z j i := by
  calc
    -Matrix.trace (Z * Z) = Matrix.trace (Zᵀ * Z) := by
      rw [hz, neg_mul, Matrix.trace_neg]
    _ = _ := by simp [Matrix.trace, Matrix.mul_apply]

/-- Opposite double brackets with a common vector in the real compact orthogonal algebra
force the first commutator to vanish. -/
theorem so_bracket_eq_zero_of_opposite_double_brackets
    (x y z : LieAlgebra.Orthogonal.so n ℝ)
    (h : ⁅z,⁅z,y⁆⁆ = -⁅x,⁅x,y⁆⁆) : ⁅x,y⁆ = 0 := by
  let X : Matrix n n ℝ := x
  let Y : Matrix n n ℝ := y
  let Z : Matrix n n ℝ := z
  let A : Matrix n n ℝ := ⁅X,Y⁆
  let B : Matrix n n ℝ := ⁅Z,Y⁆
  have hA : Aᵀ = -A := (LieAlgebra.Orthogonal.mem_so n ℝ A).mp ((⁅x,y⁆ :
    LieAlgebra.Orthogonal.so n ℝ).2)
  have hB : Bᵀ = -B := (LieAlgebra.Orthogonal.mem_so n ℝ B).mp ((⁅z,y⁆ :
    LieAlgebra.Orthogonal.so n ℝ).2)
  have htrace := congrArg (fun v : LieAlgebra.Orthogonal.so n ℝ => Matrix.trace ((v : Matrix n n ℝ) * Y)) h
  change Matrix.trace (⁅Z,⁅Z,Y⁆⁆ * Y) = Matrix.trace ((-⁅X,⁅X,Y⁆⁆) * Y) at htrace
  rw [neg_mul, Matrix.trace_neg, trace_double_bracket, trace_double_bracket] at htrace
  change -Matrix.trace (B * B) = -(-Matrix.trace (A * A)) at htrace
  rw [skew_trace_square hA, skew_trace_square hB] at htrace
  have hnonA (i : n) : 0 ≤ ∑ j, A j i * A j i := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hnonB : 0 ≤ ∑ i, ∑ j, B j i * B j i :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hzero : ∑ i, ∑ j, A j i * A j i = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => hnonA i)
  apply Subtype.ext
  change A = 0
  ext j i
  have hzero_i := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnonA i).mp hzero i (Finset.mem_univ i)
  have hzero_ij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (A j i)).mp
    hzero_i j (Finset.mem_univ j)
  exact mul_self_eq_zero.mp hzero_ij

private def skewUnitEight (i j : Fin 8) : LieAlgebra.Orthogonal.so (Fin 8) ℝ :=
  ⟨Matrix.single i j (1 : ℝ) - Matrix.single j i 1,
    (LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mpr (by
      rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub])⟩

/-- Two explicit skew matrices in compact dimension eight do not commute. -/
theorem soEight_exists_ne_zero_bracket :
    ∃ x y : LieAlgebra.Orthogonal.so (Fin 8) ℝ, ⁅x,y⁆ ≠ 0 := by
  refine ⟨skewUnitEight 0 1, skewUnitEight 1 2, ?_⟩
  intro h
  have hentry := congrArg (fun v : LieAlgebra.Orthogonal.so (Fin 8) ℝ =>
    (v : Matrix (Fin 8) (Fin 8) ℝ) 0 2) h
  let X : Matrix (Fin 8) (Fin 8) ℝ := Matrix.single 0 1 1 - Matrix.single 1 0 1
  let Y : Matrix (Fin 8) (Fin 8) ℝ := Matrix.single 1 2 1 - Matrix.single 2 1 1
  change (X*Y - Y*X) 0 2 = 0 at hentry
  norm_num [X, Y, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_succ] at hentry


/-- A real Lie algebra with a compact `so(8)` retract has no adjoint-commuting
complex structure. A retract of any stable Lie subalgebra suffices. -/
theorem no_centroidComplexStructure_of_stable_soEight_retract
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] (S : LieSubalgebra ℝ L)
    (hS : ∀ J : CentroidComplexStructure L, ∀ x ∈ S, J.toLinearMap x ∈ S)
    (i : LieAlgebra.Orthogonal.so (Fin 8) ℝ →ₗ⁅ℝ⁆ S)
    (p : S →ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 8) ℝ)
    (hpi : Function.LeftInverse p i) :
    ¬ Nonempty (CentroidComplexStructure L) := by
  rintro ⟨J⟩
  let J' := J.restrict L S (hS J)
  obtain ⟨x,y,hxy⟩ := soEight_exists_ne_zero_bracket
  have h := congrArg p (J'.double_bracket S (i x) (i y))
  simp only [LieHom.map_lie, map_neg] at h
  rw [hpi x, hpi y] at h
  exact hxy (so_bracket_eq_zero_of_opposite_double_brackets x y (p (J'.toLinearMap (i x))) h)

end FiniteMemory.LieComplexification
