module

public import FiniteMemory.Stationary.ConnectedRealization
public import FiniteMemory.Capacity.SharpFamilies
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Complex.Module

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator ComplexStarModule
open Module FiniteMemory.Jordan FiniteMemory.Tools

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℂ n)

local notation "M" => ComplexMatrix n
local notation "SL" => Matrix.SpecialLinearGroup (Fin n) ℂ
local notation "H" => selfAdjoint.submodule ℝ M

theorem complexEmbedding_map (x : E) :
    C.complexEmbedding.map x = C.matrixCoordinates x := rfl

/-- Pull an ambient linear map that preserves Hermiticity back to the full coordinate space. -/
def pullHermitian (T : M →ₗ[ℝ] M) (hT : ∀ X ∈ H, T X ∈ H) : End ℝ E :=
  C.coordinates.symm.toLinearMap.comp
    (((T.comp (H).subtype).codRestrict H (fun X => hT X X.property)).comp C.coordinates.toLinearMap)

theorem pullHermitian_apply (T : M →ₗ[ℝ] M) (hT : ∀ X ∈ H, T X ∈ H) (x : E) :
    C.matrixCoordinates (C.pullHermitian T hT x) = T (C.matrixCoordinates x) := by
  change ((C.coordinates (C.coordinates.symm ⟨T (C.matrixCoordinates x), _⟩) : H) : M) = _
  rw [C.coordinates.apply_symm_apply]

theorem congruence_mem_hermitian (V X : M) (hX : X ∈ H) : congruenceLinear V X ∈ H := by
  change star (V * X * star V) = V * X * star V
  change star X = X at hX
  rw [star_mul, star_star, star_mul, hX, mul_assoc]

def complexCongruence (V : M) : End ℝ E :=
  C.pullHermitian (congruenceLinear V) (congruence_mem_hermitian V)

theorem complexCongruence_apply (V : M) (x : E) :
    C.matrixCoordinates (C.complexCongruence V x) = V * C.matrixCoordinates x * star V :=
  C.pullHermitian_apply _ _ _

def complexCongruenceMonoidHom : M →* End ℝ E where
  toFun := C.complexCongruence
  map_one' := by
    ext x
    apply C.matrixCoordinates_injective
    simp only [complexCongruence_apply, star_one, one_mul, mul_one, one_apply_eq_self]
  map_mul' V W := by
    ext x
    apply C.matrixCoordinates_injective
    simp only [complexCongruence_apply, mul_apply_eq_comp, star_mul, mul_assoc]

/-- The action of a determinant-one complex matrix on the Hermitian cone coordinates. -/
def complexCongruenceSL : SL →* (End ℝ E)ˣ :=
  (Units.map C.complexCongruenceMonoidHom).comp Matrix.SpecialLinearGroup.toGL

theorem complexCongruenceSL_apply (V : SL) (x : E) :
    C.matrixCoordinates ((C.complexCongruenceSL V).val x) =
      (V : M) * C.matrixCoordinates x * star (V : M) :=
  C.complexCongruence_apply _ _

private theorem congruence_ker_commutes (V : SL) (h : C.complexCongruenceSL V = 1) (X : M) :
    (V : M) * X = X * (V : M) := by
  have hfix (x : E) : (V : M) * C.matrixCoordinates x * star (V : M) =
      C.matrixCoordinates x := by
    rw [← C.complexCongruenceSL_apply V x, h, Units.val_one, one_apply_eq_self]
  have hunit : (V : M) * star (V : M) = 1 := by
    have hu : C.matrixCoordinates J.unit = 1 := C.unit
    simpa only [hu, mul_one] using hfix J.unit
  have hstar : star (V : M) * (V : M) = 1 := mul_eq_one_comm.mp hunit
  have hherm (Y : H) : (V : M) * (Y : M) = (Y : M) * (V : M) := by
    have hy := hfix (C.coordinates.symm Y)
    change (V : M) * (C.coordinates (C.coordinates.symm Y) : M) * star (V : M) =
      (C.coordinates (C.coordinates.symm Y) : M) at hy
    rw [C.coordinates.apply_symm_apply] at hy
    have he := congrArg (fun Z : M => Z * (V : M)) hy
    simpa only [mul_assoc, hstar, mul_one] using he
  rw [← realPart_add_I_smul_imaginaryPart X, mul_add, add_mul,
    Matrix.mul_smul, Matrix.smul_mul, hherm (ℜ X), hherm (ℑ X)]

/-- The projective kernel consists exactly of the scalar roots of unity in SLₙ. -/
theorem complexCongruenceSL_ker (hn : 0 < n) : C.complexCongruenceSL.ker = Subgroup.center SL := by
  ext V
  constructor
  · intro h
    apply Subgroup.mem_center_iff.mpr
    intro W
    apply Subtype.ext
    exact (C.congruence_ker_commutes V h (W : M)).symm
  · intro h
    obtain ⟨z, hz, hV⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
    have hnorm : ‖z‖ = 1 := by
      have h := congrArg norm hz
      rw [Complex.norm_pow, norm_one, Fintype.card_fin] at h
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp (h.trans (one_pow n).symm)
    have hscalar : (V : M) = z • 1 := by
      rw [← hV]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar, hij]
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    ext x
    apply C.matrixCoordinates_injective
    rw [complexCongruenceSL_apply, hscalar, star_smul, star_one,
      Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, smul_smul]
    rw [mul_comm (star z) z]
    change (z * (starRingEnd ℂ) z) • C.matrixCoordinates x = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one, one_smul]
    rfl

end FiniteMemory.HermitianMatrixCoordinates
