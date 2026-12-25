module

public import FiniteMemory.Discussion.ComplexConeGroup
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator ComplexStarModule
open Module NormedSpace FiniteMemory.Jordan FiniteMemory.Tools

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℂ n)

local notation "M" => ComplexMatrix n
local notation "SL" => Matrix.SpecialLinearGroup (Fin n) ℂ
local notation "H" => selfAdjoint.submodule ℝ M

theorem congruenceTangent_mem_hermitian (B X : M) (hX : X ∈ H) : congruenceTangent B X ∈ H := by
  change star (B * X + X * star B) = B * X + X * star B
  change star X = X at hX
  rw [star_add, star_mul, star_mul, star_star, hX, add_comm]

def complexConeTangent (B : M) : End ℝ E :=
  C.pullHermitian (congruenceTangent B) (congruenceTangent_mem_hermitian B)

theorem complexConeTangent_apply (B : M) (x : E) :
    C.matrixCoordinates (C.complexConeTangent B x) =
      B * C.matrixCoordinates x + C.matrixCoordinates x * star B :=
  C.pullHermitian_apply _ _ _

private theorem matrixCoordinates_star (x : E) : star (C.matrixCoordinates x) = C.matrixCoordinates x :=
  (C.coordinates x).property

theorem matrixCoordinateTrace (hJ : J.IsSimple) (hn : 0 < n) (x : E) :
    (C.matrixCoordinates x).trace = (J.trace x : ℂ) := by
  have ht := EuclideanJordanData.embedding_trace C.complexEmbedding hJ x
  rw [C.complexEmbedding_map, C.rank_eq_matrixSize, div_self (Nat.cast_ne_zero.mpr hn.ne'), one_mul] at ht
  apply Complex.ext
  · exact ht
  · have he : star ((C.matrixCoordinates x).trace) = (C.matrixCoordinates x).trace := by
      rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, matrixCoordinates_star]
    have him := congrArg Complex.im he
    change -((C.matrixCoordinates x).trace.im) = ((C.matrixCoordinates x).trace.im) at him
    simp only [Complex.ofReal_im]
    linarith

/-- A traceless infinitesimal complex congruence is in the reduced structure Lie algebra
(the Lie algebra of the group `G` of the cone). -/
theorem complexConeTangent_mem_reduced (hJ : J.IsSimple) (hn : 0 < n)
    (B : M) (hB : B.trace = 0) : C.complexConeTangent B ∈ J.reducedStructureLie := by
  let S : H := ℜ B
  let K : M := Complex.I • (ℑ B : M)
  have hSK : (S : M) + K = B := realPart_add_I_smul_imaginaryPart B
  have hS : star (S : M) = (S : M) := S.property
  have hK : star K = -K := by
    change star (Complex.I • (ℑ B : M)) = _
    rw [star_smul, (ℑ B).property.star_eq]
    simp [K, neg_smul]
  let y := (2 : ℝ) • C.coordinates.symm S
  have hy : C.matrixCoordinates y = (2 : ℝ) • (S : M) := by
    rw [map_smul]
    change (2 : ℝ) • (C.coordinates (C.coordinates.symm S) : M) = _
    rw [C.coordinates.apply_symm_apply]
  have hymat : C.matrixCoordinates y = B + star B := by
    rw [hy, show (S : M) = (2 : ℝ)⁻¹ • (B + star B) from realPart_apply_coe B,
      smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  have hytrace : J.trace y = 0 := by
    have h := C.matrixCoordinateTrace hJ hn y
    rw [hymat, Matrix.trace_add, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, hB,
      star_zero, add_zero] at h
    exact Complex.ofReal_injective (h.symm.trans Complex.ofReal_zero.symm)
  let D := C.complexConeTangent K
  have hD (x : E) : C.matrixCoordinates (D x) = K * C.matrixCoordinates x - C.matrixCoordinates x * K := by
    rw [C.complexConeTangent_apply, hK, mul_neg, sub_eq_add_neg]
  have hProd (x z : E) : C.matrixCoordinates (J.product.product x z) =
      (1 / 2 : ℝ) • (C.matrixCoordinates x * C.matrixCoordinates z +
        C.matrixCoordinates z * C.matrixCoordinates x) := C.product x z
  have hDer : J.IsDerivation D := by
    intro x z
    apply C.matrixCoordinates_injective
    rw [map_add, hD, hProd x z, hProd (D x) z, hProd x (D z), hD x, hD z]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, sub_mul, mul_sub, Matrix.mul_assoc]
    module
  have hL (x : E) : C.matrixCoordinates (J.product.product y x) =
      (S : M) * C.matrixCoordinates x + C.matrixCoordinates x * (S : M) := by
    rw [hProd, hy, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul]
    norm_num
  refine J.mem_reducedStructureLie.mpr ⟨D, y, hDer, hytrace, ?_⟩
  ext x
  apply C.matrixCoordinates_injective
  rw [C.complexConeTangent_apply, LinearMap.add_apply, map_add, hD, hL]
  rw [← hSK, star_add, hS, hK, add_mul, mul_add, mul_neg]
  abel

theorem complexCone_exp_congruence (B : M) (hB : B.trace = 0) :
    C.complexCongruenceSL ⟨exp B, by rw [Matrix.det_exp, hB, exp_zero]⟩ =
      expEndUnit (C.complexConeTangent B) := by
  apply Units.ext
  ext x
  apply C.matrixCoordinates_injective
  let V : SL := Matrix.SpecialLinearGroup.mk (exp B) (by rw [Matrix.det_exp, hB, exp_zero])
  change C.matrixCoordinates ((C.complexCongruenceSL V).val x) = _
  rw [C.complexCongruenceSL_apply V, coe_expEndUnit]
  change exp B * C.matrixCoordinates x * star (exp B) = _
  have h := expEnd_intertwines C.matrixCoordinates (C.complexConeTangent B) (congruenceTangent B)
    (fun y => (C.complexConeTangent_apply B y).symm) x
  rw [expEnd_congruenceTangent] at h
  exact h

/-- Every element of the reduced structure Lie algebra has a traceless complex generator acting
by congruence. -/
theorem exists_traceless_complex_congruence_lift (hJ : J.IsSimple) (hn : 0 < n)
    (Z : End ℝ E) (hZ : Z ∈ J.reducedStructureLie) :
    ∃ B : M, B.trace = 0 ∧ ∀ x, congruenceTangent B (C.matrixCoordinates x) = C.matrixCoordinates (Z x) := by
  obtain ⟨B, hB⟩ := EuclideanJordanData.exists_infinitesimal_congruence_lift C.complexEmbedding Z hZ
  simp only [C.complexEmbedding_map] at hB
  obtain ⟨D, y, hD, hy, hZeq⟩ := J.mem_reducedStructureLie.mp hZ
  have hBe : B + star B = C.matrixCoordinates y := by
    have h := hB J.unit
    rw [congruenceTangent_apply, show C.matrixCoordinates J.unit = 1 from C.unit, mul_one,
      one_mul, hZeq, LinearMap.add_apply, J.derivation_unit hD, zero_add,
      J.product.commutative y J.unit, J.product.unit_left] at h
    exact h
  have hTrace : B.trace + star B.trace = 0 := by
    have h := congrArg Matrix.trace hBe
    rw [Matrix.trace_add, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose,
      C.matrixCoordinateTrace hJ hn, hy, Complex.ofReal_zero] at h
    exact h
  let z : ℂ := B.trace / (n : ℂ)
  have hz : star z = -z := by
    have hstar : star B.trace = -B.trace := by
      linear_combination hTrace
    unfold z
    rw [star_div₀, hstar, star_natCast, neg_div]
  refine ⟨B - z • 1, ?_, ?_⟩
  · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    rw [show z * (n : ℂ) = B.trace from div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), sub_self]
  · intro x
    rw [← hB, congruenceTangent_apply, congruenceTangent_apply, star_sub, star_smul, star_one,
      hz, neg_smul, sub_neg_eq_add, sub_mul, Matrix.smul_mul, one_mul, mul_add, Matrix.mul_smul, mul_one]
    abel

/-- Every element of the group `G` is a determinant-one complex congruence. -/
theorem coneGroup_le_complexCongruenceSL_range (hJ : J.IsSimple) (hn : 0 < n) :
    J.coneGroup ≤ C.complexCongruenceSL.range := by
  let : Nontrivial E := ⟨J.unit, 0, hJ.1⟩
  rw [← J.expGeneratedGroup_eq_coneGroup hJ]
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨Z, hZ, rfl⟩
  obtain ⟨B, htr, hB⟩ := C.exists_traceless_complex_congruence_lift hJ hn Z hZ
  refine ⟨⟨exp B, by rw [Matrix.det_exp, htr, exp_zero]⟩, ?_⟩
  rw [C.complexCone_exp_congruence B htr]
  congr 1
  ext x
  apply C.matrixCoordinates_injective
  rw [C.complexConeTangent_apply, ← congruenceTangent_apply, hB]

end FiniteMemory.HermitianMatrixCoordinates
