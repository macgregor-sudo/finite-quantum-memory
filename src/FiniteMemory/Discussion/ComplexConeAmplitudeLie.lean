module

public import FiniteMemory.Discussion.ComplexConeGroupLie
public import Mathlib.Algebra.Lie.Classical

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator ComplexStarModule
open Module FiniteMemory.Jordan FiniteMemory.Tools

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℂ n)

local notation "M" => ComplexMatrix n
local notation "H" => selfAdjoint.submodule ℝ M

/-- The complex special linear Lie algebra regarded as a real Lie algebra. -/
def complexTraceless (n : ℕ) : LieSubalgebra ℝ (ComplexMatrix n) where
  __ := ((Matrix.traceLinearMap (Fin n) ℂ ℂ).ker).restrictScalars ℝ
  lie_mem' {a b} _ _ := LieAlgebra.matrix_trace_commutator_zero (Fin n) ℂ a b

theorem mem_complexTraceless (B : M) : B ∈ complexTraceless n ↔ B.trace = 0 := Iff.rfl

/-- Differentiated congruence gives a real Lie homomorphism from traceless complex matrices. -/
def complexTracelessToReduced (hJ : J.IsSimple) (hn : 0 < n) :
    complexTraceless n →ₗ⁅ℝ⁆ J.reducedStructureLie where
  toFun B := ⟨C.complexConeTangent B, C.complexConeTangent_mem_reduced hJ hn B B.property⟩
  map_add' B D := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply C.matrixCoordinates_injective
    change C.matrixCoordinates (C.complexConeTangent (B.val + D.val) x) =
      C.matrixCoordinates (C.complexConeTangent B.val x + C.complexConeTangent D.val x)
    simp only [map_add, complexConeTangent_apply, star_add, add_mul, mul_add]
    abel
  map_smul' r B := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply C.matrixCoordinates_injective
    change C.matrixCoordinates (C.complexConeTangent (r • B.val) x) =
      C.matrixCoordinates (r • C.complexConeTangent B.val x)
    simp only [complexConeTangent_apply, star_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_add, map_smul]
  map_lie' {B D} := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply C.matrixCoordinates_injective
    change C.matrixCoordinates (C.complexConeTangent (B.val * D.val - D.val * B.val) x) =
      C.matrixCoordinates (C.complexConeTangent B.val (C.complexConeTangent D.val x) -
        C.complexConeTangent D.val (C.complexConeTangent B.val x))
    simp only [map_sub, complexConeTangent_apply, star_sub, star_mul, sub_mul, mul_sub,
      add_mul, mul_add, Matrix.mul_assoc]
    abel

theorem complexConeTangent_eq_zero_of_traceZero (hn : 0 < n) (B : M) (htr : B.trace = 0)
    (hZ : C.complexConeTangent B = 0) : B = 0 := by
  have hX (x : E) : B * C.matrixCoordinates x + C.matrixCoordinates x * star B = 0 := by
    rw [← C.complexConeTangent_apply B x, hZ, LinearMap.zero_apply, map_zero]
  have hstar : star B = -B := by
    have h := hX J.unit
    rw [show C.matrixCoordinates J.unit = 1 from C.unit, mul_one, one_mul] at h
    exact eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using h)
  have hMatrix (X : H) : B * (X : M) = (X : M) * B := by
    have h := hX (C.coordinates.symm X)
    change B * (C.coordinates (C.coordinates.symm X) : M) +
      (C.coordinates (C.coordinates.symm X) : M) * star B = 0 at h
    rw [C.coordinates.apply_symm_apply, hstar, mul_neg, ← sub_eq_add_neg, sub_eq_zero] at h
    exact h
  have hAll (X : M) : B * X = X * B := by
    rw [← realPart_add_I_smul_imaginaryPart X, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul, hMatrix (ℜ X), hMatrix (ℑ X)]
  obtain ⟨z, hz⟩ := Matrix.mem_range_scalar_of_commute_single
    (fun i j _ => (hAll (Matrix.single i j 1)).symm)
  have htrace := congrArg Matrix.trace hz
  rw [htr] at htrace
  have hz' : z = 0 := by
    have h : (n : ℂ) * z = 0 := by simpa [Matrix.scalar, Matrix.trace_diagonal, nsmul_eq_mul] using htrace
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  rw [← hz, hz']
  exact map_zero (Matrix.scalar (Fin n))

/-- The reduced structure Lie algebra (the Lie algebra of the group `G`) of the complex Hermitian
cone is the real special linear algebra of its congruence matrices. -/
def complexReducedLieEquiv (hJ : J.IsSimple) (hn : 0 < n) :
    complexTraceless n ≃ₗ⁅ℝ⁆ J.reducedStructureLie :=
  LieEquiv.ofBijective (C.complexTracelessToReduced hJ hn) ⟨by
    apply (injective_iff_map_eq_zero (C.complexTracelessToReduced hJ hn).toLinearMap).mpr
    intro B hB
    apply Subtype.ext
    exact C.complexConeTangent_eq_zero_of_traceZero hn B B.property (congrArg Subtype.val hB), by
    intro Z
    obtain ⟨B, hb, hB⟩ := C.exists_traceless_complex_congruence_lift hJ hn Z Z.property
    refine ⟨⟨B, hb⟩, ?_⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply C.matrixCoordinates_injective
    change C.matrixCoordinates (C.complexConeTangent B x) = C.matrixCoordinates (Z.val x)
    rw [C.complexConeTangent_apply, ← congruenceTangent_apply, hB]⟩

end FiniteMemory.HermitianMatrixCoordinates
