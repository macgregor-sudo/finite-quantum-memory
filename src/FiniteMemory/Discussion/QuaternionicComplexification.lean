module

public import FiniteMemory.Discussion.QuaternionicReducedLie
public import FiniteMemory.Discussion.QuaternionicTable
public import FiniteMemory.Jordan.ComplexCartan
public import Mathlib.Algebra.Lie.Classical

/-! Complexification in the same standard quaternionic block coordinates as the group action. -/

@[expose] public section
noncomputable section

open scoped Quaternion FiniteMemory TensorProduct BigOperators
open Module FiniteMemory.Jordan FiniteMemory.Tools LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

local notation "Q2" => Matrix (Fin 2) (Fin 2) ℂ

private def quaternionBlockRe (A : Q2) : ℍ[ℝ] :=
  ⟨((A 0 0).re + (A 1 1).re) / 2, ((A 0 0).im - (A 1 1).im) / 2,
    ((A 0 1).re - (A 1 0).re) / 2, ((A 0 1).im + (A 1 0).im) / 2⟩

private def quaternionBlockIm (A : Q2) : ℍ[ℝ] :=
  ⟨((A 0 0).im + (A 1 1).im) / 2, ((A 1 1).re - (A 0 0).re) / 2,
    ((A 0 1).im - (A 1 0).im) / 2, -((A 0 1).re + (A 1 0).re) / 2⟩

private theorem quaternionBlock_parts (A : Q2) :
    Quaternion.toComplexMatrix (quaternionBlockRe A) + Complex.I •
      Quaternion.toComplexMatrix (quaternionBlockIm A) = A := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Quaternion.toComplexMatrix_apply,quaternionBlockRe,quaternionBlockIm,
      smul_eq_mul,Complex.mul_re,Complex.mul_im] <;> ring

private theorem quaternionBlockRe_add_I (a b : ℍ[ℝ]) :
    quaternionBlockRe (Quaternion.toComplexMatrix a + Complex.I • Quaternion.toComplexMatrix b) = a := by
  apply Quaternion.ext <;>
    simp [Quaternion.toComplexMatrix_apply,quaternionBlockRe,
      smul_eq_mul,Complex.mul_re,Complex.mul_im] <;> ring

private theorem quaternionBlockIm_add_I (a b : ℍ[ℝ]) :
    quaternionBlockIm (Quaternion.toComplexMatrix a + Complex.I • Quaternion.toComplexMatrix b) = b := by
  apply Quaternion.ext <;>
    simp [Quaternion.toComplexMatrix_apply,quaternionBlockIm,
      smul_eq_mul,Complex.mul_re,Complex.mul_im] <;> ring

variable {n : ℕ}
local notation "Q" => Matrix (Fin n) (Fin n) ℍ[ℝ]
local notation "M" => ComplexMatrix (2*n)
local notation "F" => quaternionicBlockRepresentation n
local notation "SL" => SpecialLinear.sl (Fin (2*n)) ℂ
local notation "e" => quaternionicBlockIndex n

/-- Select the 2-by-2 complex block of a congruence matrix. -/
def quaternionicBlock (X : M) (i j : Fin n) : Q2 := fun k l => X (e (i,k)) (e (j,l))

@[simp] theorem quaternionicBlock_representation (A : Q) (i j : Fin n) :
    quaternionicBlock (F A) i j = Quaternion.toComplexMatrix (A i j) := by
  apply Matrix.ext
  intro k l
  change Quaternion.toComplexMatrix (A ((e).symm (e (i,k))).1 ((e).symm (e (j,l))).1)
    ((e).symm (e (i,k))).2 ((e).symm (e (j,l))).2 = _
  simp only [Equiv.symm_apply_apply]

private theorem trace_quaternionicBlock_sum (X : M) :
    X.trace = ∑ i : Fin n, (quaternionicBlock X i i).trace := by
  unfold Matrix.trace Matrix.diag quaternionicBlock
  calc
    (∑ i, X i i) = ∑ a : Fin n × Fin 2, X (e a) (e a) :=
      ((e).sum_comp (fun a => X a a)).symm
    _ = ∑ i : Fin n, ∑ k : Fin 2, X (e (i,k)) (e (i,k)) :=
      Fintype.sum_prod_type (fun a : Fin n × Fin 2 => X (e a) (e a))

theorem trace_quaternionicBlockRepresentation (A : Q) :
    (F A).trace = ((∑ i : Fin n, 2 * (A i i).re : ℝ) : ℂ) := by
  rw [trace_quaternionicBlock_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [quaternionicBlock_representation,Quaternion.trace_toComplexMatrix]

private theorem quaternionicComplex_parts (X : M) :
    ∃ A B : Q, F A + Complex.I • F B = X := by
  let A : Q := fun i j => quaternionBlockRe (quaternionicBlock X i j)
  let B : Q := fun i j => quaternionBlockIm (quaternionicBlock X i j)
  refine ⟨A,B,?_⟩
  apply Matrix.ext
  intro a b
  obtain ⟨⟨i,k⟩,rfl⟩ := (e).surjective a
  obtain ⟨⟨j,l⟩,rfl⟩ := (e).surjective b
  have h := quaternionBlock_parts (quaternionicBlock X i j)
  change (quaternionicBlock (_ + Complex.I • _) i j) k l = (quaternionicBlock X i j) k l
  have h' (A B : M) : quaternionicBlock (A + Complex.I • B) i j =
      quaternionicBlock A i j + Complex.I • quaternionicBlock B i j := rfl
  rw [h',quaternionicBlock_representation,quaternionicBlock_representation]
  exact congrArg (fun Z : Q2 => Z k l) h

theorem quaternionicComplex_parts_unique {A B : Q} (h : F A + Complex.I • F B = 0) :
    A = 0 ∧ B = 0 := by
  have hpart (i j : Fin n) :
      Quaternion.toComplexMatrix (A i j) + Complex.I • Quaternion.toComplexMatrix (B i j) = 0 := by
    have he := congrArg (fun X : M => quaternionicBlock X i j) h
    change quaternionicBlock (F A) i j + Complex.I • quaternionicBlock (F B) i j = 0 at he
    simpa only [quaternionicBlock_representation] using he
  constructor
  · apply Matrix.ext
    intro i j
    have hh := congrArg quaternionBlockRe (hpart i j)
    rw [quaternionBlockRe_add_I] at hh
    exact hh.trans (by apply Quaternion.ext <;> simp [quaternionBlockRe])
  · apply Matrix.ext
    intro i j
    have hh := congrArg quaternionBlockIm (hpart i j)
    rw [quaternionBlockIm_add_I] at hh
    exact hh.trans (by apply Quaternion.ext <;> simp [quaternionBlockIm])

theorem quaternionicTraceless_parts (X : SL) :
    ∃ A B : quaternionicTraceless n, F A.val + Complex.I • F B.val = X.val := by
  obtain ⟨A,B,h⟩ := quaternionicComplex_parts X.val
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_add,Matrix.trace_smul,trace_quaternionicBlockRepresentation,
    trace_quaternionicBlockRepresentation,show X.val.trace = 0 from X.property] at ht
  have hra := congrArg Complex.re ht
  have hrb := congrArg Complex.im ht
  simp [smul_eq_mul,Complex.mul_re,Complex.mul_im] at hra hrb
  have htA : (F A).trace = 0 := by rw [trace_quaternionicBlockRepresentation,hra,Complex.ofReal_zero]
  have htB : (F B).trace = 0 := by rw [trace_quaternionicBlockRepresentation,hrb,Complex.ofReal_zero]
  exact ⟨⟨A,htA⟩,⟨B,htB⟩,h⟩

local instance : LieAlgebra ℝ SL :=
  LieAlgebra.RestrictScalars.lieAlgebra (R := ℝ) (A := ℂ) (L := SL)

/-- The standard inclusion of the real quaternionic form in complex `sl(2n)`. -/
def quaternionicToComplexSl : quaternionicTraceless n →ₗ⁅ℝ⁆ SL where
  toFun A := ⟨F A.val,A.property⟩
  map_add' A B := Subtype.ext (map_add F A.val B.val)
  map_smul' r A := Subtype.ext (map_smul F r A.val)
  map_lie' {A B} := by
    apply Subtype.ext
    change F (A.val*B.val-B.val*A.val) = F A.val * F B.val - F B.val * F A.val
    rw [map_sub,map_mul,map_mul]

/-- Scalar extension of the defining action is all of complex `sl(2n)`. -/
def quaternionicRealFormComplexification :
    (ℂ ⊗[ℝ] quaternionicTraceless n) ≃ₗ⁅ℂ⁆ SL := by
  let f := complexifyLieHom (quaternionicToComplexSl (n := n))
  apply LieEquiv.ofBijective f
  constructor
  · apply (injective_iff_map_eq_zero f.toLinearMap).mpr
    intro t ht
    obtain ⟨A,B,rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul t
    have he := congrArg (fun W : SL => W.val) ht
    change (f ((1 : ℂ) ⊗ₜ[ℝ] A + Complex.I ⊗ₜ[ℝ] B)).val = 0 at he
    simp only [f,map_add,complexifyLieHom_tmul,AddMemClass.coe_add,one_smul,SetLike.val_smul] at he
    have hh : F A.val + Complex.I • F B.val = 0 := he
    obtain ⟨hA,hB⟩ := quaternionicComplex_parts_unique hh
    rw [show A = 0 from Subtype.ext hA,show B = 0 from Subtype.ext hB,
      TensorProduct.tmul_zero,TensorProduct.tmul_zero,add_zero]
  · intro X
    obtain ⟨A,B,h⟩ := quaternionicTraceless_parts X
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] A + Complex.I ⊗ₜ[ℝ] B,Subtype.ext ?_⟩
    simp only [f,map_add,complexifyLieHom_tmul,AddMemClass.coe_add,one_smul,SetLike.val_smul]
    change F A.val + Complex.I • F B.val = X.val
    exact h

@[simp] theorem quaternionicRealFormComplexification_tmul (z : ℂ) (B : quaternionicTraceless n) :
    (quaternionicRealFormComplexification (z ⊗ₜ[ℝ] B)).val = z • F B.val := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} (C : HermitianMatrixCoordinates J.product ℍ[ℝ] n)

/-- The exact complexification of the original reduced structure Lie algebra (the Lie algebra of
the group `G` of the cone). -/
def quaternionicConeComplexification (hJ : J.IsSimple) (hn : 2 ≤ n) :
    (ℂ ⊗[ℝ] J.reducedStructureLie) ≃ₗ⁅ℂ⁆ SL :=
  (FiniteMemory.Jordan.complexifyLieEquiv (C.quaternionicReducedLieEquiv hJ hn).symm).trans
    quaternionicRealFormComplexification

@[simp] theorem quaternionicConeComplexification_tmul (hJ : J.IsSimple) (hn : 2 ≤ n)
    (z : ℂ) (Z : J.reducedStructureLie) :
    (C.quaternionicConeComplexification hJ hn (z ⊗ₜ[ℝ] Z)).val =
      z • F ((C.quaternionicReducedLieEquiv hJ hn).symm Z).val := rfl

end FiniteMemory.HermitianMatrixCoordinates
