module

public import FiniteMemory.Discussion.ComplexConeAmplitudeLie
public import FiniteMemory.Amplitudes.IrreducibleJordan
public import HermitianCoordinates

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator BigOperators
open FiniteMemory.Jordan Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℂ n)

local notation "M" => ComplexMatrix n
local notation "V" => Fin n → ℂ

/-- Entrywise complex conjugation on the congruence matrices. -/
def conjugateAmplitudeMatrix (n : ℕ) : ComplexMatrix n →⋆ₐ[ℝ] ComplexMatrix n :=
  starMapMatrix
    { Complex.conjAe.toAlgHom with
      map_star' := fun _ => rfl } n

@[simp] theorem conjugateAmplitudeMatrix_apply (B : M) (i j : Fin n) :
    conjugateAmplitudeMatrix n B i j = star (B i j) := rfl

def amplitudeActionOf (hJ : J.IsSimple) (hn : 0 < n) (f : M →ₐ[ℝ] M) :
    J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V where
  toLinearMap := (Matrix.toLin'.toLinearMap.restrictScalars ℝ).comp
    (f.toLinearMap.comp ((complexTraceless n).toSubmodule.subtype.comp
      (C.complexReducedLieEquiv hJ hn).symm.toLinearEquiv.toLinearMap))
  map_lie' {X Y} := by
    have he := (C.complexReducedLieEquiv hJ hn).symm.map_lie X Y
    let A := (C.complexReducedLieEquiv hJ hn).symm X
    let B := (C.complexReducedLieEquiv hJ hn).symm Y
    change (f ((C.complexReducedLieEquiv hJ hn).symm ⁅X,Y⁆).val).toLin' =
      ⁅(f A.val).toLin', (f B.val).toLin'⁆
    rw [he]
    change (f (A.val * B.val - B.val * A.val)).toLin' = _
    rw [map_sub, map_mul, map_mul, map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]
    rfl

/-- The standard complex defining representation of the reduced structure Lie algebra
(the Lie algebra of the group `G` of the cone). -/
def standardAmplitudeAction (hJ : J.IsSimple) (hn : 0 < n) :
    J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V :=
  C.amplitudeActionOf hJ hn (AlgHom.id ℝ M)

/-- The conjugate complex defining representation of the reduced structure Lie algebra. -/
def conjugateAmplitudeAction (hJ : J.IsSimple) (hn : 0 < n) :
    J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V :=
  C.amplitudeActionOf hJ hn (conjugateAmplitudeMatrix n).toAlgHom

theorem standardAmplitude_on_traceless (hJ : J.IsSimple) (hn : 0 < n)
    (B : complexTraceless n) :
    C.standardAmplitudeAction hJ hn (C.complexTracelessToReduced hJ hn B) = B.val.toLin' := by
  change ((C.complexReducedLieEquiv hJ hn).symm ((C.complexReducedLieEquiv hJ hn) B)).val.toLin' = _
  rw [LieEquiv.symm_apply_apply]

theorem conjugateAmplitude_on_traceless (hJ : J.IsSimple) (hn : 0 < n)
    (B : complexTraceless n) :
    C.conjugateAmplitudeAction hJ hn (C.complexTracelessToReduced hJ hn B) =
      (conjugateAmplitudeMatrix n B.val).toLin' := by
  change (conjugateAmplitudeMatrix n ((C.complexReducedLieEquiv hJ hn).symm
    ((C.complexReducedLieEquiv hJ hn) B)).val).toLin' = _
  rw [LieEquiv.symm_apply_apply]

theorem matrixCoordinates_frameDiagonal (a : Fin n → ℝ) :
    C.matrixCoordinates (C.diagonalFrame.diagonal a) = Matrix.diagonal (fun i => (a i : ℂ)) := by
  unfold EuclideanJordanData.Frame.diagonal
  rw [map_sum]
  simp only [map_smul, HermitianMatrixCoordinates.diagonalFrame, diagonalAtom_coordinates]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.sum_apply, Matrix.single]
  · have hz (k : Fin n) : (Matrix.single k k (a k : ℂ)) i j = 0 := by
      by_cases h : k = i
      · subst k
        simp [Matrix.single, hij]
      · simp [Matrix.single, h]
    simp [Matrix.sum_apply, hij, hz]

theorem diagonalTrace_zero (a : Fin n → ℝ) (ha : ∑ i, a i = 0) :
    (Matrix.diagonal (fun i => (a i : ℂ))).trace = 0 := by
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, ha, Complex.ofReal_zero]

theorem complexTracelessToReduced_frameDiagonal (hJ : J.IsSimple) (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) :
    C.complexTracelessToReduced hJ hn ⟨_, diagonalTrace_zero a ha⟩ =
      C.diagonalFrame.diagonalElement a ha := by
  let B : complexTraceless n := ⟨_, diagonalTrace_zero a ha⟩
  change C.complexTracelessToReduced hJ hn B = C.diagonalFrame.diagonalElement a ha
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply C.matrixCoordinates_injective
  have hB : B.val = Matrix.diagonal (fun i => (a i : ℂ)) := rfl
  have hstar : star B.val = B.val := by
    rw [← C.matrixCoordinates_frameDiagonal a] at hB
    rw [hB]
    exact (C.coordinates (C.diagonalFrame.diagonal a)).property
  change C.matrixCoordinates (C.complexConeTangent B.val x) =
    C.matrixCoordinates ((2 : ℝ) • J.product.product (C.diagonalFrame.diagonal a) x)
  have hp : C.matrixCoordinates (J.product.product (C.diagonalFrame.diagonal a) x) =
      (1/2 : ℝ) • (B.val * C.matrixCoordinates x + C.matrixCoordinates x * B.val) := by
    have hh := C.product (C.diagonalFrame.diagonal a) x
    change C.matrixCoordinates (J.product.product (C.diagonalFrame.diagonal a) x) =
      (1/2 : ℝ) • (C.matrixCoordinates (C.diagonalFrame.diagonal a) * C.matrixCoordinates x +
        C.matrixCoordinates x * C.matrixCoordinates (C.diagonalFrame.diagonal a)) at hh
    rwa [C.matrixCoordinates_frameDiagonal, ← hB] at hh
  rw [C.complexConeTangent_apply, hstar, map_smul, hp, smul_smul]
  norm_num

theorem amplitude_on_frameDiagonal (hJ : J.IsSimple) (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) :
    C.standardAmplitudeAction hJ hn (C.diagonalFrame.diagonalElement a ha) =
      (Matrix.diagonal fun i => (a i : ℂ)).toLin' ∧
    C.conjugateAmplitudeAction hJ hn (C.diagonalFrame.diagonalElement a ha) =
      (Matrix.diagonal fun i => (a i : ℂ)).toLin' := by
  let B : complexTraceless n := ⟨_, diagonalTrace_zero a ha⟩
  have he : C.complexTracelessToReduced hJ hn B = C.diagonalFrame.diagonalElement a ha :=
    C.complexTracelessToReduced_frameDiagonal hJ hn a ha
  rw [← he, C.standardAmplitude_on_traceless, C.conjugateAmplitude_on_traceless]
  refine ⟨rfl, congrArg Matrix.toLin' ?_⟩
  ext i j
  by_cases h : i = j <;> simp [B, h]

theorem stable_under_elementary_eq_bot_or_top {K : Type*} [Field K]
    (hn : 2 ≤ n) (W : Submodule K (Fin n → K))
    (hW : ∀ (i j : Fin n), i ≠ j → ∀ v ∈ W, (Matrix.single i j (1 : K)).mulVec v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨v, hv, hnz⟩ := W.ne_bot_iff.mp h
  have hj : ∃ j, v j ≠ 0 := by
    by_contra! he
    exact hnz (funext he)
  obtain ⟨j, hj⟩ := hj
  have he (i : Fin n) (hi : i ≠ j) : Pi.single i (1 : K) ∈ W := by
    have hs := hW i j hi v hv
    rw [Matrix.single_mulVec_eq, one_mul] at hs
    have hx := W.smul_mem (v j)⁻¹ hs
    rw [smul_smul, inv_mul_cancel₀ hj, one_smul] at hx
    exact hx
  have hall (i : Fin n) : Pi.single i (1 : K) ∈ W := by
    by_cases hi : i = j
    · subst i
      obtain ⟨k, hk⟩ := exists_ne j
      have hs := hW j k hk.symm _ (he k hk)
      rwa [Matrix.single_mulVec_eq, Pi.single_eq_same, one_mul, one_smul] at hs
    · exact he i hi
  apply top_unique
  rw [← (Pi.basisFun K (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [Pi.basisFun_apply]
  exact hall i

theorem standardAmplitude_irreducible (hJ : J.IsSimple) (hn : 2 ≤ n) (W : Submodule ℂ V)
    (hW : ∀ Z, Set.MapsTo (C.standardAmplitudeAction hJ (by omega) Z) W W) :
    W = ⊥ ∨ W = ⊤ := by
  apply stable_under_elementary_eq_bot_or_top hn W
  intro i j hij v hv
  let B : complexTraceless n := ⟨Matrix.single i j 1, Matrix.trace_single_eq_of_ne i j 1 hij⟩
  have h := hW (C.complexTracelessToReduced hJ (by omega) B) hv
  rwa [C.standardAmplitude_on_traceless] at h

theorem conjugateAmplitude_irreducible (hJ : J.IsSimple) (hn : 2 ≤ n) (W : Submodule ℂ V)
    (hW : ∀ Z, Set.MapsTo (C.conjugateAmplitudeAction hJ (by omega) Z) W W) :
    W = ⊥ ∨ W = ⊤ := by
  apply stable_under_elementary_eq_bot_or_top hn W
  intro i j hij v hv
  let B : complexTraceless n := ⟨Matrix.single i j 1, Matrix.trace_single_eq_of_ne i j 1 hij⟩
  have he : conjugateAmplitudeMatrix n B.val = Matrix.single i j 1 := by
    ext k l
    by_cases hk : k = i <;> by_cases hl : l = j <;>
      simp [B, Matrix.single, hk, hl]
  have h := hW (C.complexTracelessToReduced hJ (by omega) B) hv
  rwa [C.conjugateAmplitude_on_traceless, he] at h

end FiniteMemory.HermitianMatrixCoordinates
