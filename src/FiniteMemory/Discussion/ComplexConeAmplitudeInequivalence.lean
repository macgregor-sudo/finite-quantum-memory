module

public import FiniteMemory.Discussion.ComplexConeNativeHighest

@[expose] public section

noncomputable section

open Module FiniteMemory.Jordan
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℂ n)

/-- The standard and conjugate defining representations are inequivalent as complex
representations of the reduced structure Lie algebra (the Lie algebra of the group `G`) of the
cone. -/
theorem complexAmplitudeActions_inequivalent (hJ : J.IsSimple) (hn : 2 ≤ n) :
    ¬ ∃ e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), ∀ Z : J.reducedStructureLie, ∀ x : Fin n → ℂ,
      e (C.standardAmplitudeAction hJ (by omega) Z x) =
        C.conjugateAmplitudeAction hJ (by omega) Z (e x) := by
  rintro ⟨e, he⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => zero_ne_one (congrArg Fin.val h)
  let A : ComplexMatrix n := Matrix.single i j 1
  let B : complexTraceless n := ⟨A, Matrix.trace_single_eq_of_ne i j 1 hij⟩
  let BI : complexTraceless n := ⟨Complex.I • A, by
    change (Complex.I • A).trace = 0
    rw [Matrix.trace_smul, show A.trace = 0 from B.property, smul_zero]⟩
  let x : Fin n → ℂ := Pi.single j 1
  have hfix : conjugateAmplitudeMatrix n A = A := by
    ext a b
    by_cases ha : a = i <;> by_cases hb : b = j <;> simp [A, Matrix.single, ha, hb]
  have h₀ := he (C.complexTracelessToReduced hJ (by omega) B) x
  rw [C.standardAmplitude_on_traceless, C.conjugateAmplitude_on_traceless] at h₀
  change e (A.toLin' x) = (conjugateAmplitudeMatrix n A).toLin' (e x) at h₀
  rw [hfix] at h₀
  have h₁ := he (C.complexTracelessToReduced hJ (by omega) BI) x
  rw [C.standardAmplitude_on_traceless, C.conjugateAmplitude_on_traceless] at h₁
  change e ((Complex.I • A).toLin' x) =
    (conjugateAmplitudeMatrix n (Complex.I • A)).toLin' (e x) at h₁
  rw [conjugateAmplitude_smul_complex, hfix, show star Complex.I = -Complex.I by simp] at h₁
  simp only [map_smul, LinearMap.smul_apply] at h₁
  rw [← h₀, neg_smul] at h₁
  have hz : ((2 : ℂ) * Complex.I) • e (A.toLin' x) = 0 := by
    linear_combination (norm := module) h₁
  have hez := (smul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hA : A.toLin' x = 0 := e.injective (hez.trans (map_zero e).symm)
  change (Matrix.single i j (1 : ℂ)).mulVec x = 0 at hA
  rw [Matrix.single_mulVec_eq, one_mul, show x j = 1 from Pi.single_eq_same j 1, one_smul] at hA
  have hx := congrFun hA i
  simp at hx

end FiniteMemory.HermitianMatrixCoordinates
