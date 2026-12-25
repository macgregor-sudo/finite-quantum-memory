module

public import FiniteMemory.Discussion.ComplexConeAmplitudeInequivalence

@[expose] public section

noncomputable section

open LieAlgebra Module TauCeti FiniteMemory.Jordan
open scoped Matrix.Norms.L2Operator TensorProduct BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

variable {r : ℕ}

local notation "I" => Fin (r + 2)
local notation "SL" => SpecialLinear.sl I ℂ
local notation "T" => specialLinearDiagonalCartan (r+1) ℂ
local notation "N" => I → ℂ

private theorem firstVector_diagonal (D : T) :
    D.val.val.mulVec (Pi.single (0 : I) (1 : ℂ)) =
      specialLinearFundamentalWeight (r+1) ℂ 0 D • Pi.single (0 : I) (1 : ℂ) := by
  rw [← typeA_firstCoordinate_eq_fundamental, specialLinearEpsilon_apply, Matrix.mulVec_single]
  have hD := (mem_specialLinearDiagonalCartan_iff (r+1) ℂ D.val).mp D.property
  ext i
  by_cases hi : i = 0
  · subst i
    simp [Matrix.col]
  · simp [Matrix.col, Pi.single_eq_of_ne hi, hD hi]

private theorem firstVector_upper (i j : I) (hij : i < j) :
    (Matrix.single i j (1 : ℂ)).mulVec (Pi.single (0 : I) (1 : ℂ)) = 0 := by
  rw [Matrix.single_mulVec_eq, one_mul]
  have hj : j ≠ 0 := fun h => by subst j; exact (Nat.not_lt_zero _) hij
  simp [hj]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} (C : HermitianMatrixCoordinates J.product ℂ (r+2))

/-- The complex extension of the standard representation, acting through the first factor. -/
def standardComplexifiedAmplitude (hJ : J.IsSimple) :
    (ℂ ⊗[ℝ] J.reducedStructureLie) →ₗ⁅ℂ⁆ End ℂ N :=
  (standardGeneralLinearAction.comp (SpecialLinear.sl I ℂ).incl).comp
    ((LieHom.fst ℂ SL SL).comp (C.complexConeLieComplexification hJ (by omega)).toLieHom)

/-- The complex extension of the conjugate representation, acting through the second factor. -/
def conjugateComplexifiedAmplitude (hJ : J.IsSimple) :
    (ℂ ⊗[ℝ] J.reducedStructureLie) →ₗ⁅ℂ⁆ End ℂ N :=
  (standardGeneralLinearAction.comp (SpecialLinear.sl I ℂ).incl).comp
    ((LieHom.snd ℂ SL SL).comp (C.complexConeLieComplexification hJ (by omega)).toLieHom)

theorem complexifiedAmplitudes_tmul (hJ : J.IsSimple) (z : ℂ) (Z : J.reducedStructureLie) :
    C.standardComplexifiedAmplitude hJ (z ⊗ₜ[ℝ] Z) =
      z • C.standardAmplitudeAction hJ (by omega) Z ∧
    C.conjugateComplexifiedAmplitude hJ (z ⊗ₜ[ℝ] Z) =
      z • C.conjugateAmplitudeAction hJ (by omega) Z := by
  let B := (C.complexReducedLieEquiv hJ (by omega)).symm Z
  obtain ⟨h₁,h₂⟩ := C.complexConeLieComplexification_tmul hJ (by omega) z Z
  have hStd := C.standardAmplitude_on_traceless hJ (by omega) B
  have hConj := C.conjugateAmplitude_on_traceless hJ (by omega) B
  change C.standardAmplitudeAction hJ (by omega) ((C.complexReducedLieEquiv hJ (by omega)) B) =
    B.val.toLin' at hStd
  change C.conjugateAmplitudeAction hJ (by omega) ((C.complexReducedLieEquiv hJ (by omega)) B) =
    (conjugateAmplitudeMatrix (r+2) B.val).toLin' at hConj
  rw [LieEquiv.apply_symm_apply] at hStd hConj
  constructor
  · change (C.complexConeLieComplexification hJ (by omega) (z ⊗ₜ[ℝ] Z)).1.val.toLin' = _
    rw [h₁, hStd, map_smul]
  · change (C.complexConeLieComplexification hJ (by omega) (z ⊗ₜ[ℝ] Z)).2.val.toLin' = _
    rw [h₂, hConj, map_smul]

theorem complexifiedAmplitudes_irreducible (hJ : J.IsSimple) (W : Submodule ℂ N) :
    ((∀ X, Set.MapsTo (C.standardComplexifiedAmplitude hJ X) W W) → W = ⊥ ∨ W = ⊤) ∧
      ((∀ X, Set.MapsTo (C.conjugateComplexifiedAmplitude hJ X) W W) → W = ⊥ ∨ W = ⊤) := by
  constructor
  · intro hW
    apply C.standardAmplitude_irreducible hJ (by omega) W
    intro Z
    have h := hW (1 ⊗ₜ[ℝ] Z)
    rwa [(C.complexifiedAmplitudes_tmul hJ 1 Z).1, one_smul] at h
  · intro hW
    apply C.conjugateAmplitude_irreducible hJ (by omega) W
    intro Z
    have h := hW (1 ⊗ₜ[ℝ] Z)
    rwa [(C.complexifiedAmplitudes_tmul hJ 1 Z).2, one_smul] at h

/-- The first coordinate vector realizes both absolute highest weights in the
same positive system and with the same restricted half-weight. Absolute weights are those of the
complexified Lie algebra, not the restricted ones. -/
theorem complexCone_highestVector_witnesses (hJ : J.IsSimple) :
    let G := C.complexConeLieComplexification hJ (by omega)
    let s := C.standardComplexifiedAmplitude hJ
    let t := C.conjugateComplexifiedAmplitude hJ
    let v : N := Pi.single 0 1
    let ω := specialLinearFundamentalWeight (r+1) ℂ 0
    v ≠ 0 ∧
      (∀ D : T, s (G.symm (D.val, 0)) v = ω D • v ∧
        t (G.symm (0, D.val)) v = ω D • v ∧
        s (G.symm (0, D.val)) v = 0 ∧ t (G.symm (D.val, 0)) v = 0) ∧
      (∀ (i j : I) (hij : i < j),
        let U := SpecialLinear.single i j hij.ne (1 : ℂ)
        s (G.symm (U, 0)) v = 0 ∧ s (G.symm (0, U)) v = 0 ∧
        t (G.symm (U, 0)) v = 0 ∧ t (G.symm (0, U)) v = 0) ∧
      ∀ (a : I → ℝ) (ha : ∑ i, a i = 0),
        s (1 ⊗ₜ[ℝ] C.diagonalFrame.diagonalElement a ha) v = (a 0 : ℂ) • v ∧
        t (1 ⊗ₜ[ℝ] C.diagonalFrame.diagonalElement a ha) v = (a 0 : ℂ) • v := by
  let G := C.complexConeLieComplexification hJ (by omega)
  let v : N := Pi.single 0 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hv
    have hz := congrFun hv 0
    simp at hz
  · intro D
    change (G (G.symm (D.val, 0))).1.val.mulVec v = _ ∧
      (G (G.symm (0, D.val))).2.val.mulVec v = _ ∧
      (G (G.symm (0, D.val))).1.val.mulVec v = _ ∧
      (G (G.symm (D.val, 0))).2.val.mulVec v = _
    simp only [G.apply_symm_apply]
    exact ⟨firstVector_diagonal D, firstVector_diagonal D, Matrix.zero_mulVec _, Matrix.zero_mulVec _⟩
  · intro i j hij
    let U := SpecialLinear.single i j hij.ne (1 : ℂ)
    change (G (G.symm (U, 0))).1.val.mulVec v = 0 ∧
      (G (G.symm (0, U))).1.val.mulVec v = 0 ∧
      (G (G.symm (U, 0))).2.val.mulVec v = 0 ∧
      (G (G.symm (0, U))).2.val.mulVec v = 0
    simp only [G.apply_symm_apply]
    exact ⟨firstVector_upper i j hij, Matrix.zero_mulVec _, Matrix.zero_mulVec _, firstVector_upper i j hij⟩
  · intro a ha
    obtain ⟨h₁,h₂⟩ := C.complexifiedAmplitudes_tmul hJ 1 (C.diagonalFrame.diagonalElement a ha)
    obtain ⟨hsD,htD⟩ := C.amplitude_on_frameDiagonal hJ (by omega) a ha
    rw [h₁,h₂,one_smul,one_smul,hsD,htD]
    have hex : Pi.single (0 : I) (a 0 : ℂ) = (a 0 : ℂ) • v := by
      ext i
      by_cases hi : i = 0
      · subst i
        simp [v]
      · simp [v, Pi.single_eq_of_ne hi]
    constructor <;> rw [Matrix.toLin'_apply, Matrix.diagonal_mulVec_single, mul_one, hex]

end FiniteMemory.HermitianMatrixCoordinates
