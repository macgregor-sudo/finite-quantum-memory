module

public import FiniteMemory.Discussion.QuaternionicComplexification
public import FiniteMemory.Discussion.ComplexConeHighestWeights

/-! Absolute type-A weights (weights of the complexified Lie algebra, not restricted) on the
operators `H_a` of the ordered quaternionic frame. -/

@[expose] public section
noncomputable section

open scoped Quaternion FiniteMemory TensorProduct BigOperators Matrix
open Module FiniteMemory.Jordan FiniteMemory.Tools LieAlgebra LieAlgebra.SpecialLinear TauCeti
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

/-- In paired order, the two complex coordinates of the quaternionic coordinate `i` are
consecutive. -/
def quaternionicPairedIndex (n : ℕ) : (Fin n × Fin 2) ≃ Fin (2*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

def quaternionicPair (n : ℕ) (j : Fin (2*n)) : Fin n := ((quaternionicPairedIndex n).symm j).1

@[simp] theorem quaternionicPairedIndex_val {n : ℕ} (i : Fin n) (j : Fin 2) :
    (quaternionicPairedIndex n (i,j)).val = j.val + 2*i.val := rfl

@[simp] theorem quaternionicPair_val {n : ℕ} (j : Fin (2*n)) :
    (quaternionicPair n j).val = j.val / 2 := rfl

theorem trace_reindexAlgEquiv {m : ℕ} (p : Fin m ≃ Fin m) (B : ComplexMatrix m) :
    (Matrix.reindexAlgEquiv ℂ ℂ p B).trace = B.trace := by
  change (∑ i, B (p.symm i) (p.symm i)) = ∑ i, B i i
  exact p.symm.sum_comp (fun i => B i i)

/-- Reindexing by the permutation between the two quaternionic coordinate orders. -/
def quaternionicPairReindex (n : ℕ) : sl (Fin (2*n)) ℂ ≃ₗ⁅ℂ⁆ sl (Fin (2*n)) ℂ := by
  let p := (quaternionicBlockIndex n).symm.trans (quaternionicPairedIndex n)
  let f := Matrix.reindexAlgEquiv ℂ ℂ p
  refine { toFun := fun B => ⟨f B.val, (trace_reindexAlgEquiv p B.val).trans B.property⟩
           invFun := fun B => ⟨f.symm B.val, (trace_reindexAlgEquiv p.symm B.val).trans B.property⟩
           left_inv := fun B => Subtype.ext (f.symm_apply_apply B.val)
           right_inv := fun B => Subtype.ext (f.apply_symm_apply B.val)
           map_add' := fun B D => Subtype.ext (map_add f B.val D.val)
           map_smul' := fun s B => Subtype.ext (map_smul f s B.val)
           map_lie' := ?_ }
  intro B D
  apply Subtype.ext
  change f (B.val*D.val-D.val*B.val) = f B.val * f D.val - f D.val * f B.val
  rw [map_sub,map_mul,map_mul]

theorem quaternionicPairReindex_apply {n : ℕ} (B : sl (Fin (2*n)) ℂ) (i j : Fin (2*n)) :
    (quaternionicPairReindex n B).val i j =
      B.val (quaternionicBlockIndex n ((quaternionicPairedIndex n).symm i))
        (quaternionicBlockIndex n ((quaternionicPairedIndex n).symm j)) := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℍ[ℝ] n)

local notation "Q" => Matrix (Fin n) (Fin n) ℍ[ℝ]

private theorem quaternionicFrameDiagonal_coordinates (a : Fin n → ℝ) :
    C.matrixCoordinates (C.diagonalFrame.diagonal a) = Matrix.diagonal (fun i => (a i : ℍ[ℝ])) := by
  unfold EuclideanJordanData.Frame.diagonal
  rw [map_sum]
  simp only [map_smul,HermitianMatrixCoordinates.diagonalFrame,diagonalAtom_coordinates]
  rw [← Matrix.sum_single_eq_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  apply Matrix.ext
  intro j k
  by_cases hj : i = j <;> by_cases hk : i = k <;>
    simp [Matrix.single,hj,hk,Matrix.smul_apply,← Quaternion.coe_mul_eq_smul]

private theorem quaternionicDiagonal_traceless (a : Fin n → ℝ) (ha : ∑ i, a i = 0) :
    (quaternionicBlockRepresentation n (Matrix.diagonal (fun i => (a i : ℍ[ℝ])))).trace = 0 := by
  rw [trace_quaternionicBlockRepresentation]
  simp only [Matrix.diagonal_apply_eq,Quaternion.re_coe,← Finset.mul_sum,ha,mul_zero,Complex.ofReal_zero]

/-- The split generator is the same real diagonal in the
quaternionic defining representation. -/
theorem quaternionicReducedLieEquiv_frameDiagonal (hJ : J.IsSimple) (hn : 2 ≤ n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) :
    ((C.quaternionicReducedLieEquiv hJ hn).symm (C.diagonalFrame.diagonalElement a ha)).val =
      Matrix.diagonal (fun i => (a i : ℍ[ℝ])) := by
  let B : quaternionicTraceless n := ⟨Matrix.diagonal (fun i => (a i : ℍ[ℝ])),quaternionicDiagonal_traceless a ha⟩
  have hB : C.quaternionicReducedLieEquiv hJ hn B = C.diagonalFrame.diagonalElement a ha := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply C.matrixCoordinates_injective
    rw [quaternionicReducedLieEquiv_apply,C.quaternionicConeTangent_apply]
    change B.val * C.matrixCoordinates x + C.matrixCoordinates x * star B.val =
      C.matrixCoordinates ((2 : ℝ) • J.product.product (C.diagonalFrame.diagonal a) x)
    have hBstar : star B.val = B.val := by
      apply Matrix.ext
      intro i j
      change star ((Matrix.diagonal fun k => (a k : ℍ[ℝ])) j i) =
        (Matrix.diagonal fun k => (a k : ℍ[ℝ])) i j
      by_cases hij : i = j
      · subst j; simp
      · simp [Matrix.diagonal_apply_ne _ hij,Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    have hp := C.product (C.diagonalFrame.diagonal a) x
    change C.matrixCoordinates (J.product.product (C.diagonalFrame.diagonal a) x) =
      (1/2 : ℝ) • (C.matrixCoordinates (C.diagonalFrame.diagonal a) * C.matrixCoordinates x +
        C.matrixCoordinates x * C.matrixCoordinates (C.diagonalFrame.diagonal a)) at hp
    rw [hBstar,map_smul,hp,C.quaternionicFrameDiagonal_coordinates,smul_smul]
    norm_num
    rfl
  exact congrArg Subtype.val ((C.quaternionicReducedLieEquiv hJ hn).symm_apply_eq.mpr hB.symm)

/-- Complexified Lie coordinates with the members of each quaternionic block adjacent. -/
def quaternionicOrderedConeComplexification (hJ : J.IsSimple) (hn : 2 ≤ n) :
    (ℂ ⊗[ℝ] J.reducedStructureLie) ≃ₗ⁅ℂ⁆ sl (Fin (2*n)) ℂ :=
  (C.quaternionicConeComplexification hJ hn).trans (quaternionicPairReindex n)

theorem quaternionicOrderedConeComplexification_frameDiagonal (hJ : J.IsSimple) (hn : 2 ≤ n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) :
    (C.quaternionicOrderedConeComplexification hJ hn (1 ⊗ₜ[ℝ] C.diagonalFrame.diagonalElement a ha)).val =
      Matrix.diagonal (fun i => (a (quaternionicPair n i) : ℂ)) := by
  apply Matrix.ext
  intro i j
  rw [quaternionicOrderedConeComplexification,LieEquiv.trans_apply,quaternionicPairReindex_apply,
    quaternionicConeComplexification_tmul,one_smul,C.quaternionicReducedLieEquiv_frameDiagonal,
    quaternionicBlockRepresentation_realDiagonal]
  by_cases he : i = j
  · subst j
    simp [quaternionicPair]
  · have hne : quaternionicBlockIndex n ((quaternionicPairedIndex n).symm i) ≠
        quaternionicBlockIndex n ((quaternionicPairedIndex n).symm j) :=
      fun hh => he ((quaternionicPairedIndex n).symm.injective ((quaternionicBlockIndex n).injective hh))
    rw [Matrix.diagonal_apply_ne _ hne,Matrix.diagonal_apply_ne _ he]

section Fundamental

variable {r : ℕ}
local notation "D" => Fin (2*(r+1))
local notation "T" => specialLinearDiagonalCartan (2*r+1) ℂ

/-- The paired traceless diagonal is an element of the standard type-A Cartan. -/
def quaternionicFrameCartan (A : sl D ℂ) (h : A.val.IsDiag) : T :=
  ⟨A,(mem_specialLinearDiagonalCartan_iff (2*r+1) ℂ A).mpr h⟩

/-- The first absolute fundamental weight of the defining module restricts to `t₁`. -/
theorem quaternionicFirstFundamental_restrict
    (A : T) (a : Fin (r+1) → ℝ)
    (hA : A.val.val = Matrix.diagonal (fun i => (a (quaternionicPair (r+1) i) : ℂ))) :
    specialLinearFundamentalWeight (2*r+1) ℂ 0 A = (a (0 : Fin (r+1)) : ℂ) := by
  rw [← typeA_firstCoordinate_eq_fundamental,specialLinearEpsilon_apply,hA,Matrix.diagonal_apply_eq]
  congr 2
  apply Fin.ext
  simp

/-- The first standard vector has absolute highest weight `ω₁` and is killed by the
positive root matrices. -/
theorem quaternionicDefining_ordinaryHighest :
    ∃ v : D → ℂ, v ≠ 0 ∧
      (∀ H : T, H.val.val *ᵥ v = specialLinearFundamentalWeight (2*r+1) ℂ 0 H • v) ∧
      ∀ (X : sl D ℂ), (∀ i j, j ≤ i → X.val i j = 0) → X.val *ᵥ v = 0 := by
  refine ⟨Pi.single (0 : D) 1,by simp,?_,?_⟩
  · intro H
    rw [← typeA_firstCoordinate_eq_fundamental,specialLinearEpsilon_apply]
    have hH : H.val.val.IsDiag := (mem_specialLinearDiagonalCartan_iff _ _ _).mp H.property
    rw [← hH.diagonal_diag,Matrix.diagonal_mulVec_single]
    funext i
    by_cases hi : i = 0 <;> simp [Pi.single_apply,hi]
  · intro X hX
    rw [Matrix.mulVec_single_one]
    funext i
    exact hX i 0 (Nat.zero_le _)

end Fundamental

end FiniteMemory.HermitianMatrixCoordinates
