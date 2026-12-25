module

public import FiniteMemory.Discussion.QuaternionicConeEquality
public import FiniteMemory.Tools.ComplexLieAction

/-! The real quaternionic traceless Lie algebra acts as the reduced structure Lie algebra
(the Lie algebra of the group `G` of the cone). -/

@[expose] public section
noncomputable section

open scoped Quaternion FiniteMemory Matrix.Norms.L2Operator
open Module FiniteMemory.Jordan FiniteMemory.Tools
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

/-- The quaternionic real form, cut out by the trace of the same complex defining representation. -/
def quaternionicTraceless (n : ℕ) : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]) where
  carrier := {B | (quaternionicBlockRepresentation n B).trace = 0}
  zero_mem' := by simp
  add_mem' {B D} hB hD := by
    change (quaternionicBlockRepresentation n (B+D)).trace = 0
    rw [map_add,Matrix.trace_add,hB,hD,add_zero]
  smul_mem' t B hB := by
    change (quaternionicBlockRepresentation n (t • B)).trace = 0
    rw [map_smul,Matrix.trace_smul,hB,smul_zero]
  lie_mem' {B D} _ _ := by
    change (quaternionicBlockRepresentation n (B*D - D*B)).trace = 0
    rw [map_sub,map_mul,map_mul,Matrix.trace_sub,Matrix.trace_mul_comm
      (quaternionicBlockRepresentation n B) (quaternionicBlockRepresentation n D),sub_self]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℍ[ℝ] n)

local notation "M" => ComplexMatrix (2*n)
local notation "Q" => Matrix (Fin n) (Fin n) ℍ[ℝ]
local notation "H" => selfAdjoint.submodule ℝ Q
local notation "F" => quaternionicBlockRepresentation n
local notation "ι" => C.quaternionicEmbedding

/-- Infinitesimal congruence in the quaternionic matrix algebra. -/
def quaternionicCongruenceTangentLinear (B : Q) : Q →ₗ[ℝ] Q where
  toFun X := B * X + X * star B
  map_add' X Y := by simp only [mul_add,add_mul]; abel
  map_smul' t X := by simp only [Matrix.mul_smul,Matrix.smul_mul,smul_add,RingHom.id_apply]

theorem quaternionicCongruenceTangentLinear_mem (B X : Q) (hX : X ∈ H) :
    quaternionicCongruenceTangentLinear B X ∈ H := by
  change star (B*X + X*star B) = _
  change star X = X at hX
  rw [star_add,star_mul,star_mul,star_star,hX,add_comm]
  rfl

def quaternionicConeTangent (B : Q) : End ℝ E :=
  C.pullQuaternionHermitian (quaternionicCongruenceTangentLinear B)
    (quaternionicCongruenceTangentLinear_mem B)

theorem quaternionicConeTangent_apply (B : Q) (x : E) :
    C.matrixCoordinates (C.quaternionicConeTangent B x) =
      B * C.matrixCoordinates x + C.matrixCoordinates x * star B :=
  C.pullQuaternionHermitian_apply _ _ _

theorem quaternionicConeTangent_intertwines (B : Q) (x : E) :
    (ι).map (C.quaternionicConeTangent B x) = congruenceTangent (F B) ((ι).map x) := by
  rw [C.quaternionicEmbedding_eq,C.quaternionicEmbedding_eq,C.quaternionicConeTangent_apply,
    congruenceTangent_apply,map_add,map_mul,map_mul,map_star]

/-- The Lie action on the original Hermitian carrier. -/
def quaternionicConeTangentHom : Q →ₗ⁅ℝ⁆ End ℝ E where
  toFun := C.quaternionicConeTangent
  map_add' B D := by
    apply LinearMap.ext; intro x; apply C.matrixCoordinates_injective
    simp only [quaternionicConeTangent_apply,LinearMap.add_apply,map_add,star_add,mul_add,add_mul]
    abel
  map_smul' t B := by
    apply LinearMap.ext; intro x; apply C.matrixCoordinates_injective
    simp only [quaternionicConeTangent_apply,LinearMap.smul_apply,map_smul,star_smul,star_trivial,
      Matrix.mul_smul,Matrix.smul_mul,smul_add,RingHom.id_apply]
  map_lie' {B D} := by
    apply LinearMap.ext; intro x; apply C.matrixCoordinates_injective
    change C.matrixCoordinates (C.quaternionicConeTangent (B*D-D*B) x) =
      C.matrixCoordinates (C.quaternionicConeTangent B (C.quaternionicConeTangent D x) -
        C.quaternionicConeTangent D (C.quaternionicConeTangent B x))
    simp only [map_sub,quaternionicConeTangent_apply,star_sub,star_mul,mul_add,add_mul,mul_sub,sub_mul,mul_assoc]
    abel

theorem quaternionicConeTangent_injective (hn : 2 ≤ n) :
    Function.Injective C.quaternionicConeTangentHom := by
  apply (injective_iff_map_eq_zero C.quaternionicConeTangentHom.toLinearMap).mpr
  intro B hB
  have hz (x : E) : B * C.matrixCoordinates x + C.matrixCoordinates x * star B = 0 := by
    rw [← C.quaternionicConeTangent_apply]
    change C.matrixCoordinates (C.quaternionicConeTangentHom.toLinearMap B x) = 0
    rw [hB,LinearMap.zero_apply,map_zero]
  have hsk : star B = -B := by
    have he := hz J.unit
    rw [show C.matrixCoordinates J.unit = 1 from C.unit,mul_one,one_mul] at he
    exact eq_neg_of_add_eq_zero_right he
  have hc (X : H) : B * X.val = X.val * B := by
    have he := hz (C.coordinates.symm X)
    have hX : C.matrixCoordinates (C.coordinates.symm X) = X.val :=
      congrArg Subtype.val (C.coordinates.apply_symm_apply X)
    rw [hX,hsk,mul_neg,← sub_eq_add_neg] at he
    exact sub_eq_zero.mp he
  obtain ⟨r,hr⟩ := quaternionic_commutes_hermitian_real_scalar hn B hc
  have he : star B = B := by rw [hr,star_smul,star_trivial,star_one]
  have h := he.symm.trans hsk
  have hr0 : (2:ℝ) • B = 0 := by
    rw [two_smul]
    exact (congrArg (fun Y : Q => Y+B) h).trans (neg_add_cancel B)
  exact (smul_eq_zero.mp hr0).resolve_left (by norm_num)

theorem quaternionicConeTangent_mem_reduced (hJ : J.IsSimple) (B : quaternionicTraceless n) :
    C.quaternionicConeTangent B.val ∈ J.reducedStructureLie := by
  let : Nontrivial E := ⟨J.unit,0,hJ.1⟩
  rw [← J.endLieAlgebra_coneGroup_eq hJ,mem_endLieAlgebra _ J.coneGroup_isClosed]
  intro t
  let X : M := t • F B.val
  have hX : X ∈ (F).toAlgHom.range := ⟨t • B.val,map_smul F t B.val⟩
  have htr : X.trace = 0 := by
    change (t • F B.val).trace = 0
    rw [Matrix.trace_smul,show (F B.val).trace = 0 from B.property,smul_zero]
  obtain ⟨V,hV⟩ := exp_exists_quaternionicSL hX htr
  have heq : C.quaternionCongruenceSL V = expEndUnit (t • C.quaternionicConeTangent B.val) := by
    apply Units.ext
    apply LinearMap.ext
    intro x
    apply (ι).injective
    rw [C.quaternionicAmplitude_intertwines,hV]
    have hx (x : E) : congruenceTangent X ((ι).map x) =
        (ι).map ((t • C.quaternionicConeTangent B.val) x) := by
      rw [LinearMap.smul_apply,map_smul,C.quaternionicConeTangent_intertwines]
      simp only [X,congruenceTangent_apply,star_smul,star_trivial,Matrix.mul_smul,Matrix.smul_mul,smul_add]
    have h := expEnd_intertwines (ι).map (t • C.quaternionicConeTangent B.val) (congruenceTangent X) hx x
    rw [expEnd_congruenceTangent] at h
    exact h
  rw [← heq,← C.quaternionCongruenceSL_range_eq_coneGroup hJ]
  exact ⟨V,rfl⟩

/-- The reduced structure Lie algebra is the real quaternionic special linear algebra. -/
def quaternionicReducedLieEquiv (hJ : J.IsSimple) (hn : 2 ≤ n) :
    quaternionicTraceless n ≃ₗ⁅ℝ⁆ J.reducedStructureLie := by
  let f : quaternionicTraceless n →ₗ⁅ℝ⁆ J.reducedStructureLie :=
    { toLinearMap := (C.quaternionicConeTangentHom.toLinearMap.comp
        (quaternionicTraceless n).incl.toLinearMap).codRestrict _
        (fun B => C.quaternionicConeTangent_mem_reduced hJ B)
      map_lie' {B D} := Subtype.ext (C.quaternionicConeTangentHom.map_lie B.val D.val) }
  refine LieEquiv.ofBijective f ⟨fun B D h => Subtype.ext
    (C.quaternionicConeTangent_injective hn (congrArg Subtype.val h)),?_⟩
  intro Z
  obtain ⟨X,⟨B,hB⟩,htr,hX⟩ := C.exists_quaternionic_infinitesimal_lift hJ Z.val Z.property
  change F B = X at hB
  have hB0 : (F B).trace = 0 := hB.symm ▸ htr
  refine ⟨⟨B,hB0⟩,Subtype.ext ?_⟩
  change C.quaternionicConeTangent B = Z.val
  apply LinearMap.ext
  intro x
  apply (ι).injective
  rw [C.quaternionicConeTangent_intertwines,hB,hX]

@[simp] theorem quaternionicReducedLieEquiv_apply (hJ : J.IsSimple) (hn : 2 ≤ n)
    (B : quaternionicTraceless n) :
    (C.quaternionicReducedLieEquiv hJ hn B).val = C.quaternionicConeTangent B.val := rfl

end FiniteMemory.HermitianMatrixCoordinates
