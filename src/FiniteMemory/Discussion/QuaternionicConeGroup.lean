module

public import FiniteMemory.Stationary.ConnectedRealization
public import FiniteMemory.Capacity.SharpFamilies
public import FiniteMemory.Jordan.MatrixFamilyDimensions
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! Quaternionic matrix congruence and the complex defining representation. -/

@[expose] public section
noncomputable section

open scoped Quaternion FiniteMemory Matrix.Norms.L2Operator
open Module FiniteMemory.Jordan FiniteMemory.Tools

namespace FiniteMemory.HermitianMatrixCoordinates

/-- The defining complex representation of the whole quaternionic matrix algebra. -/
def quaternionicBlockRepresentation (n : ℕ) :
    Matrix (Fin n) (Fin n) ℍ[ℝ] →⋆ₐ[ℝ] ComplexMatrix (2*n) :=
  (flattenQuaternionBlocks n).toStarAlgHom.comp (starMapMatrix Quaternion.toComplexMatrix n)

theorem quaternionicBlockRepresentation_injective (n : ℕ) :
    Function.Injective (quaternionicBlockRepresentation n) :=
  (flattenQuaternionBlocks n).injective.comp
    (starMapMatrix_injective Quaternion.toComplexMatrix_injective n)

/-- Quaternionic special linear matrices, defined by the reduced determinant in the
standard complex realization. The equivalent positive square-root convention gives the same subgroup. -/
def quaternionicSL (n : ℕ) : Subgroup (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ :=
  ((Matrix.GeneralLinearGroup.det (n := Fin (2*n)) (R := ℂ)).comp
    (Units.map (quaternionicBlockRepresentation n).toAlgHom.toMonoidHom)).ker

theorem mem_quaternionicSL_iff {n : ℕ} (V : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ) :
    V ∈ quaternionicSL n ↔ (quaternionicBlockRepresentation n V.val).det = 1 := by
  rw [quaternionicSL,MonoidHom.mem_ker]
  refine ⟨fun h => congrArg Units.val h,?_⟩
  intro h
  apply Units.ext
  exact h

/-- The negative real scalar identity is a quaternionic special linear matrix. -/
def quaternionicMinusOne (n : ℕ) : quaternionicSL n :=
  ⟨-1, (mem_quaternionicSL_iff _).mpr (by
    change (quaternionicBlockRepresentation n (-1)).det = 1
    rw [map_neg,map_one,Matrix.det_neg,Matrix.det_one,mul_one,Fintype.card_fin]
    simp [pow_mul])⟩

/-- The complex `2n`-dimensional congruence matrix, with determinant one. -/
def quaternionicAmplitude (n : ℕ) : quaternionicSL n →* Matrix.SpecialLinearGroup (Fin (2*n)) ℂ where
  toFun V := ⟨quaternionicBlockRepresentation n V.val.val, (mem_quaternionicSL_iff _).mp V.property⟩
  map_one' := by apply Subtype.ext; exact map_one (quaternionicBlockRepresentation n)
  map_mul' V W := by apply Subtype.ext; exact map_mul (quaternionicBlockRepresentation n) V.val.val W.val.val

theorem quaternionicAmplitude_injective (n : ℕ) : Function.Injective (quaternionicAmplitude n) := by
  intro V W h
  apply Subtype.ext
  apply Units.ext
  exact quaternionicBlockRepresentation_injective n (congrArg Subtype.val h)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℍ[ℝ] n)

local notation "Q" => Matrix (Fin n) (Fin n) ℍ[ℝ]
local notation "H" => selfAdjoint.submodule ℝ Q

/-- Pull back a real linear map preserving quaternionic Hermiticity. -/
def pullQuaternionHermitian (T : Q →ₗ[ℝ] Q) (hT : ∀ X ∈ H, T X ∈ H) : End ℝ E :=
  C.coordinates.symm.toLinearMap.comp
    (((T.comp (H).subtype).codRestrict H (fun X => hT X X.property)).comp C.coordinates.toLinearMap)

theorem pullQuaternionHermitian_apply (T : Q →ₗ[ℝ] Q) (hT : ∀ X ∈ H, T X ∈ H) (x : E) :
    C.matrixCoordinates (C.pullQuaternionHermitian T hT x) = T (C.matrixCoordinates x) := by
  change ((C.coordinates (C.coordinates.symm ⟨T (C.matrixCoordinates x), _⟩) : H) : Q) = _
  rw [C.coordinates.apply_symm_apply]

/-- Congruence in the quaternionic star algebra. -/
def quaternionCongruenceLinear (V : Q) : Q →ₗ[ℝ] Q where
  toFun X := V * X * star V
  map_add' X Y := by simp only [mul_add,add_mul]
  map_smul' s X := by simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

theorem quaternionCongruenceLinear_mem (V X : Q) (hX : X ∈ H) : quaternionCongruenceLinear V X ∈ H := by
  change star (V * X * star V) = V * X * star V
  change star X = X at hX
  rw [star_mul,star_mul,star_star,hX,mul_assoc]

def quaternionCongruence (V : Q) : End ℝ E :=
  C.pullQuaternionHermitian (quaternionCongruenceLinear V) (quaternionCongruenceLinear_mem V)

theorem quaternionCongruence_apply (V : Q) (x : E) :
    C.matrixCoordinates (C.quaternionCongruence V x) = V * C.matrixCoordinates x * star V :=
  C.pullQuaternionHermitian_apply _ _ _

def quaternionCongruenceHom : Q →* End ℝ E where
  toFun := C.quaternionCongruence
  map_one' := by
    ext x
    apply C.matrixCoordinates_injective
    simp only [quaternionCongruence_apply,star_one,one_mul,mul_one,one_apply_eq_self]
  map_mul' V W := by
    ext x
    apply C.matrixCoordinates_injective
    simp only [quaternionCongruence_apply,mul_apply_eq_comp,star_mul,mul_assoc]

/-- Congruence by any invertible quaternionic matrix. -/
def quaternionCongruenceUnits : Qˣ →* (End ℝ E)ˣ := Units.map C.quaternionCongruenceHom

theorem quaternionCongruenceUnits_apply (V : Qˣ) (x : E) :
    C.matrixCoordinates ((C.quaternionCongruenceUnits V).val x) =
      V.val * C.matrixCoordinates x * star V.val := C.quaternionCongruence_apply _ _

/-- The reduced-determinant-one group acting by quaternionic congruence. -/
def quaternionCongruenceSL : quaternionicSL n →* (End ℝ E)ˣ :=
  C.quaternionCongruenceUnits.comp (quaternionicSL n).subtype

theorem quaternionCongruenceSL_apply (V : quaternionicSL n) (x : E) :
    C.matrixCoordinates ((C.quaternionCongruenceSL V).val x) =
      V.val.val * C.matrixCoordinates x * star V.val.val := C.quaternionCongruence_apply _ _

theorem quaternionicEmbedding_eq (x : E) :
    C.quaternionicEmbedding.map x = quaternionicBlockRepresentation n (C.matrixCoordinates x) := rfl

theorem quaternionicUnitAmplitude_intertwines (V : Qˣ) (x : E) :
    C.quaternionicEmbedding.map ((C.quaternionCongruenceUnits V).val x) =
      congruenceLinear (quaternionicBlockRepresentation n V.val) (C.quaternionicEmbedding.map x) := by
  simp only [C.quaternionicEmbedding_eq,C.quaternionCongruenceUnits_apply,
    congruenceLinear_apply,map_mul,map_star]

/-- The complex defining representation induces the quaternionic congruence. -/
theorem quaternionicAmplitude_intertwines (V : quaternionicSL n) (x : E) :
    C.quaternionicEmbedding.map ((C.quaternionCongruenceSL V).val x) =
      congruenceLinear (quaternionicAmplitude n V).val (C.quaternionicEmbedding.map x) := by
  exact C.quaternionicUnitAmplitude_intertwines V.val x

end FiniteMemory.HermitianMatrixCoordinates
