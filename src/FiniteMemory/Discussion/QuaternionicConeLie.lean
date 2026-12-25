module

public import FiniteMemory.Discussion.QuaternionicConeGroup

/-! Every element of the group `G` of the quaternionic Hermitian cone is a congruence by a
quaternionic matrix. -/

@[expose] public section
noncomputable section

open scoped Quaternion FiniteMemory Matrix.Norms.L2Operator
open Module NormedSpace FiniteMemory.Jordan FiniteMemory.Tools

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℍ[ℝ] n)

local notation "M" => ComplexMatrix (2*n)
local notation "Q" => Matrix (Fin n) (Fin n) ℍ[ℝ]
local notation "F" => quaternionicBlockRepresentation n
local notation "ι" => C.quaternionicEmbedding
local notation "S" => AlgHom.range (StarAlgHom.toAlgHom (quaternionicBlockRepresentation n))

private theorem embedding_mem_range (y : E) : (ι).map y ∈ S :=
  ⟨C.matrixCoordinates y,rfl⟩

private theorem embedding_trace_zero (hJ : J.IsSimple) {y : E} (hy : J.trace y = 0) :
    ((ι).map y).trace = 0 := by
  have hre := EuclideanJordanData.embedding_trace ι hJ y
  rw [hy,mul_zero] at hre
  change ((ι).map y).trace.re = 0 at hre
  have hs : star ((ι).map y).trace = ((ι).map y).trace := by
    rw [← Matrix.trace_conjTranspose,(ι).hermitian y]
  have him := congrArg Complex.im hs
  change -(((ι).map y).trace.im) = ((ι).map y).trace.im at him
  apply Complex.ext
  · exact hre
  · change ((ι).map y).trace.im = 0
    linarith

private theorem tangent_add (B D X : M) :
    congruenceTangent (B + D) X = congruenceTangent B X + congruenceTangent D X := by
  simp only [congruenceTangent_apply,star_add,add_mul,mul_add]
  abel

private theorem tangent_smul (r : ℝ) (B X : M) :
    congruenceTangent (r • B) X = r • congruenceTangent B X := by
  simp only [congruenceTangent_apply,star_smul,star_trivial,smul_add,Matrix.mul_smul,Matrix.smul_mul]

private theorem inner_lift_in_quaternionic_range (y z : E) :
    ∃ B : M, B ∈ S ∧ B.trace = 0 ∧
      ∀ x, congruenceTangent B ((ι).map x) = (ι).map (J.product.innerDerivation y z x) := by
  let B := (ι).map y * (ι).map z - (ι).map z * (ι).map y
  have hB : star B = -B := by
    change star ((ι).map y * (ι).map z - (ι).map z * (ι).map y) = _
    rw [star_sub,star_mul,star_mul,show star ((ι).map y) = (ι).map y from (ι).hermitian y,
      show star ((ι).map z) = (ι).map z from (ι).hermitian z,neg_sub]
  refine ⟨(1/4 : ℝ) • B, ?_, ?_, fun x => ?_⟩
  · exact (S).smul_mem ((S).sub_mem ((S).mul_mem (C.embedding_mem_range y) (C.embedding_mem_range z))
      ((S).mul_mem (C.embedding_mem_range z) (C.embedding_mem_range y))) _
  · dsimp only [B]
    rw [Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_mul_comm ((ι).map y) ((ι).map z),sub_self,smul_zero]
  · rw [tangent_smul,congruenceTangent_apply,hB]
    simp only [B,J.product.innerDerivation_apply,map_sub,(ι).jordan,mul_neg,sub_mul,mul_sub,
      Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,smul_add,smul_smul,Matrix.mul_assoc]
    module

/-- An element of the reduced structure Lie algebra (the Lie algebra of `G`) lifts to a
quaternionic complex-traceless generator. -/
theorem exists_quaternionic_infinitesimal_lift (hJ : J.IsSimple) (Z : End ℝ E)
    (hZ : Z ∈ J.reducedStructureLie) :
    ∃ B : M, B ∈ S ∧ B.trace = 0 ∧ ∀ x, congruenceTangent B ((ι).map x) = (ι).map (Z x) := by
  obtain ⟨D,y,hD,hy,rfl⟩ := J.mem_reducedStructureLie.mp hZ
  have hD' : D ∈ J.innerDerivationSpan := J.innerDerivationSpan_eq_derivations ▸ hD
  obtain ⟨B,hBs,hBt,hB⟩ : ∃ B : M, B ∈ S ∧ B.trace = 0 ∧
      ∀ x, congruenceTangent B ((ι).map x) = (ι).map (D x) := by
    apply Submodule.span_induction (p := fun T _ => ∃ B : M, B ∈ S ∧ B.trace = 0 ∧
      ∀ x, congruenceTangent B ((ι).map x) = (ι).map (T x)) _ _ _ _ hD'
    · rintro _ ⟨x,z,rfl⟩
      exact C.inner_lift_in_quaternionic_range x z
    · exact ⟨0,(S).zero_mem,Matrix.trace_zero _ _,fun _ => by simp⟩
    · rintro D R _ _ ⟨B,hBs,hBt,hB⟩ ⟨A,hAs,hAt,hA⟩
      refine ⟨B+A,(S).add_mem hBs hAs,by rw [Matrix.trace_add,hBt,hAt,add_zero],fun x => ?_⟩
      rw [tangent_add,hB,hA,LinearMap.add_apply,map_add]
    · rintro r D _ ⟨B,hBs,hBt,hB⟩
      refine ⟨r • B,(S).smul_mem hBs r,by rw [Matrix.trace_smul,hBt,smul_zero],fun x => ?_⟩
      rw [tangent_smul,hB,LinearMap.smul_apply,map_smul]
  refine ⟨B + (1/2 : ℝ) • (ι).map y,(S).add_mem hBs ((S).smul_mem (C.embedding_mem_range y) _),?_,?_⟩
  · rw [Matrix.trace_add,Matrix.trace_smul,hBt,C.embedding_trace_zero hJ hy,smul_zero,add_zero]
  · intro x
    rw [tangent_add,hB,tangent_smul,congruenceTangent_apply,
      show star ((ι).map y) = (ι).map y from (ι).hermitian y,LinearMap.add_apply,map_add,(ι).jordan]

private theorem exp_in_quaternionic_range {B : M} (hB : B ∈ S) : exp B ∈ S := by
  exact NormedSpace.exp_mem (R := ℝ) (s := S) (S).toSubmodule.isClosed_of_finiteDimensional hB

/-- Exponentials in the complex quaternionic block algebra are invertible quaternionic matrices. -/
theorem exp_exists_quaternionic_unit {B : M} (hB : B ∈ S) :
    ∃ V : Qˣ, F V.val = exp B := by
  let : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ _
  obtain ⟨V,hV⟩ : ∃ V : Q, F V = exp B := exp_in_quaternionic_range hB
  obtain ⟨W,hW⟩ : ∃ W : Q, F W = exp (-B) := exp_in_quaternionic_range ((S).neg_mem hB)
  have hmul : exp B * exp (-B) = (1 : M) := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl B).neg_right,add_neg_cancel,exp_zero]
  have hmul' : exp (-B) * exp B = (1 : M) := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl B).neg_left,neg_add_cancel,exp_zero]
  let U : Qˣ := ⟨V,W,quaternionicBlockRepresentation_injective n (by rw [map_mul,hV,hW,map_one,hmul]),
    quaternionicBlockRepresentation_injective n (by rw [map_mul,hV,hW,map_one,hmul'])⟩
  exact ⟨U,hV⟩

/-- The exponential of a traceless quaternionic generator is a quaternionic SL matrix. -/
theorem exp_exists_quaternionicSL {B : M} (hB : B ∈ S) (ht : B.trace = 0) :
    ∃ V : quaternionicSL n, (quaternionicAmplitude n V).val = exp B := by
  obtain ⟨V,hV⟩ := exp_exists_quaternionic_unit hB
  have hU : V ∈ quaternionicSL n := (mem_quaternionicSL_iff _).mpr (by
    rw [hV,Matrix.det_exp,ht,exp_zero])
  exact ⟨⟨V,hU⟩,hV⟩

/-- The positive factor of cone normalization has its quaternionic exponential lift. -/
theorem quaternionic_exp_multiplication (y : E) :
    ∃ V : Qˣ, C.quaternionCongruenceUnits V = expEndUnit (J.product.product y) ∧
      F V.val = exp ((1/2 : ℝ) • (ι).map y) := by
  let B := (1/2 : ℝ) • (ι).map y
  obtain ⟨V,hV⟩ := exp_exists_quaternionic_unit ((S).smul_mem (C.embedding_mem_range y) (1/2 : ℝ))
  refine ⟨V,?_,hV⟩
  have hB (x : E) : congruenceTangent B ((ι).map x) = (ι).map (J.product.product y x) := by
    rw [tangent_smul,congruenceTangent_apply,show star ((ι).map y) = (ι).map y from (ι).hermitian y,
      (ι).jordan]
  apply Units.ext
  apply LinearMap.ext
  intro x
  apply (ι).injective
  rw [C.quaternionicUnitAmplitude_intertwines,hV]
  have h := expEnd_intertwines (ι).map (J.product.product y) (congruenceTangent B) hB x
  rw [expEnd_congruenceTangent] at h
  exact h

/-- Every element of the group `G` of the cone lifts to quaternionic SL. -/
theorem coneGroup_le_quaternionCongruenceSL_range (hJ : J.IsSimple) :
    J.coneGroup ≤ C.quaternionCongruenceSL.range := by
  let : Nontrivial E := ⟨J.unit,0,hJ.1⟩
  rw [← J.expGeneratedGroup_eq_coneGroup hJ]
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨Z,hZ,rfl⟩
  obtain ⟨B,hBs,hBt,hB⟩ := C.exists_quaternionic_infinitesimal_lift hJ Z hZ
  obtain ⟨V,hV⟩ := exp_exists_quaternionicSL hBs hBt
  refine ⟨V,?_⟩
  apply Units.ext
  apply LinearMap.ext
  intro x
  apply (ι).injective
  rw [C.quaternionicAmplitude_intertwines,hV]
  have h := expEnd_intertwines (ι).map Z (congruenceTangent B) hB x
  rw [expEnd_congruenceTangent] at h
  exact h

end FiniteMemory.HermitianMatrixCoordinates
