/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Discussion.ComplexConeAmplitudes
public import FiniteMemory.Tools.RealSymmetricConeGroup
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import TauCeti.Algebra.Lie.SpecialLinear.Character

@[expose] public section

noncomputable section

open FiniteMemory.Tools FiniteMemory.Jordan LieAlgebra.SpecialLinear Module
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℝ n)

local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "V" => (Fin n → ℂ)

/-- Differentiated real congruence on the Jordan product. -/
def realTracelessToReduced (hJ : J.IsSimple) (hn : 0 < n) :
    sl (Fin n) ℝ →ₗ⁅ℝ⁆ J.reducedStructureLie where
  toFun B := ⟨C.realConeTangent B, C.realConeTangent_mem_reduced hJ hn B B.property⟩
  map_add' B D := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply C.matrixCoordinates_injective
    change C.matrixCoordinates (C.realConeTangent (B.val + D.val) x) =
      C.matrixCoordinates (C.realConeTangent B.val x + C.realConeTangent D.val x)
    simp only [map_add, realConeTangent_apply, star_add, add_mul, mul_add]
    abel
  map_smul' r B := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply C.matrixCoordinates_injective
    change C.matrixCoordinates (C.realConeTangent (r • B.val) x) =
      C.matrixCoordinates (r • C.realConeTangent B.val x)
    simp only [realConeTangent_apply, star_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_add, map_smul]
  map_lie' {B D} := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply C.matrixCoordinates_injective
    change C.matrixCoordinates (C.realConeTangent (B.val * D.val - D.val * B.val) x) =
      C.matrixCoordinates (C.realConeTangent B.val (C.realConeTangent D.val x) -
        C.realConeTangent D.val (C.realConeTangent B.val x))
    simp only [map_sub, realConeTangent_apply, star_sub, star_mul, sub_mul, mul_sub,
      add_mul, mul_add, Matrix.mul_assoc]
    abel

private theorem realConeTangent_eq_zero_of_traceZero (hn : 0 < n) (B : M) (htr : B.trace = 0)
    (hZ : C.realConeTangent B = 0) : B = 0 := by
  have hX (x : E) : B * C.matrixCoordinates x + C.matrixCoordinates x * star B = 0 := by
    rw [← C.realConeTangent_apply B x, hZ, LinearMap.zero_apply, map_zero]
  have hstar : star B = -B := by
    have h := hX J.unit
    rw [show C.matrixCoordinates J.unit = 1 from C.unit, mul_one, one_mul] at h
    exact eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using h)
  have hMatrix (X : M) (hX' : star X = X) : Commute B X := by
    let Y : selfAdjoint.submodule ℝ M := ⟨X, hX'⟩
    have h := hX (C.coordinates.symm Y)
    change B * (C.coordinates (C.coordinates.symm Y) : M) +
      (C.coordinates (C.coordinates.symm Y) : M) * star B = 0 at h
    rw [C.coordinates.apply_symm_apply, hstar, mul_neg, ← sub_eq_add_neg, sub_eq_zero] at h
    exact h
  obtain ⟨z, hz⟩ := mem_range_scalar_of_commutes_selfAdjoint B hMatrix
  have htrace := congrArg Matrix.trace hz
  rw [htr] at htrace
  have hz' : z = 0 := by
    have h : (n : ℝ) * z = 0 := by
      simpa [Matrix.scalar, Matrix.trace_diagonal, nsmul_eq_mul] using htrace
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  rw [← hz, hz']
  exact map_zero (Matrix.scalar (Fin n))

/-- The reduced structure Lie algebra (the Lie algebra 𝔤 of `G`) of real symmetric matrices is the
real Lie algebra of traceless matrices under differentiated congruence. -/
def realReducedLieEquiv (hJ : J.IsSimple) (hn : 0 < n) :
    sl (Fin n) ℝ ≃ₗ⁅ℝ⁆ J.reducedStructureLie :=
  LieEquiv.ofBijective (C.realTracelessToReduced hJ hn) ⟨by
    apply (injective_iff_map_eq_zero (C.realTracelessToReduced hJ hn).toLinearMap).mpr
    intro B hB
    apply Subtype.ext
    exact C.realConeTangent_eq_zero_of_traceZero hn B B.property (congrArg Subtype.val hB), by
    intro Z
    obtain ⟨B, htr, hB⟩ := C.exists_traceless_real_congruence_lift hJ hn Z Z.property
    exact ⟨⟨B, htr⟩, Subtype.ext hB⟩⟩

def realMatrixAmplitude (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ] End ℂ (Fin n → ℂ) :=
  ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).restrictScalars ℝ).toAlgHom.comp
    (Algebra.ofId ℝ ℂ).mapMatrix

/-- The standard complex representation transports the defining matrix action
to the reduced structure Lie algebra along `realReducedLieEquiv`. -/
def realStandardAmplitudeAction (hJ : J.IsSimple) (hn : 0 < n) :
    J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V :=
  (realMatrixAmplitude n).toLieHom.comp
    ((sl (Fin n) ℝ).incl.comp (C.realReducedLieEquiv hJ hn).symm.toLieHom)

theorem realStandardAmplitude_on_traceless (hJ : J.IsSimple) (hn : 0 < n) (B : sl (Fin n) ℝ) :
    C.realStandardAmplitudeAction hJ hn (C.realTracelessToReduced hJ hn B) =
      (B.val.map Complex.ofReal).toLin' := by
  change (realMatrixAmplitude n) ((C.realReducedLieEquiv hJ hn).symm
    ((C.realReducedLieEquiv hJ hn) B)).val = _
  rw [LieEquiv.symm_apply_apply]
  rfl

private theorem realMatrixCoordinates_frameDiagonal (a : Fin n → ℝ) :
    C.matrixCoordinates (C.diagonalFrame.diagonal a) = Matrix.diagonal a := by
  unfold EuclideanJordanData.Frame.diagonal
  rw [map_sum]
  simp only [map_smul, HermitianMatrixCoordinates.diagonalFrame, diagonalAtom_coordinates]
  rw [← Matrix.sum_single_eq_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ext j k
  by_cases hj : i = j <;> by_cases hk : i = k <;> simp [Matrix.single, hj, hk]

theorem realStandardAmplitude_on_frameDiagonal (hJ : J.IsSimple) (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) :
    C.realStandardAmplitudeAction hJ hn (C.diagonalFrame.diagonalElement a ha) =
      (Matrix.diagonal fun i => (a i : ℂ)).toLin' := by
  let B : sl (Fin n) ℝ := ⟨Matrix.diagonal a, by
    change (Matrix.diagonal a).trace = 0
    rwa [Matrix.trace_diagonal]⟩
  have he : C.realTracelessToReduced hJ hn B = C.diagonalFrame.diagonalElement a ha := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply C.matrixCoordinates_injective
    change C.matrixCoordinates (C.realConeTangent B.val x) =
      C.matrixCoordinates ((2 : ℝ) • J.product.product (C.diagonalFrame.diagonal a) x)
    rw [C.realConeTangent_apply, map_smul]
    have h := C.product (C.diagonalFrame.diagonal a) x
    change C.matrixCoordinates (J.product.product (C.diagonalFrame.diagonal a) x) =
      (1 / 2 : ℝ) • (C.matrixCoordinates (C.diagonalFrame.diagonal a) * C.matrixCoordinates x +
        C.matrixCoordinates x * C.matrixCoordinates (C.diagonalFrame.diagonal a)) at h
    rw [h, C.realMatrixCoordinates_frameDiagonal]
    have hstar : star (Matrix.diagonal a) = Matrix.diagonal a := Matrix.diagonal_transpose a
    simp [B, hstar, smul_smul]
  rw [← he, C.realStandardAmplitude_on_traceless]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [B, Matrix.diagonal, h]

/-- The usual elementary matrix actions make the complex defining module of the
real symmetric matrices irreducible. -/
theorem realStandardAmplitude_irreducible (hJ : J.IsSimple) (hn : 2 ≤ n)
    (W : Submodule ℂ V) (hW : ∀ Z, Set.MapsTo (C.realStandardAmplitudeAction hJ (by omega) Z) W W) :
    W = ⊥ ∨ W = ⊤ := by
  apply stable_under_elementary_eq_bot_or_top hn W
  intro i j hij v hv
  let B : sl (Fin n) ℝ := ⟨Matrix.single i j 1, Matrix.trace_single_eq_of_ne i j 1 hij⟩
  have h := hW (C.realTracelessToReduced hJ (by omega) B) hv
  rw [C.realStandardAmplitude_on_traceless] at h
  have hB : B.val.map Complex.ofReal = Matrix.single i j 1 := by
    ext k l
    by_cases hk : i = k <;> by_cases hl : j = l <;> simp [B, Matrix.single, hk, hl]
  rwa [hB] at h

/-- On every split element `H_a` of a Jordan frame the defining
module has exactly the coordinate weights. -/
theorem realStandardAmplitude_split_weights (hJ : J.IsSimple) (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (z : ℂ) :
    (C.realStandardAmplitudeAction hJ hn (C.diagonalFrame.diagonalElement a ha)).HasEigenvalue z ↔
      ∃ i, (a i : ℂ) = z := by
  rw [C.realStandardAmplitude_on_frameDiagonal hJ hn a ha]
  exact hasEigenvalue_toLin'_diagonal_iff _

include C in
theorem realStandardAmplitude_isLeast_embedding (hJ : J.IsSimple) :
    IsLeast {d : ℕ | Nonempty (AlbertSequential.FaithfulHermitianJordanEmbedding J.product d)} n :=
  C.isLeast_real_embedding_dim hJ

end FiniteMemory.HermitianMatrixCoordinates
