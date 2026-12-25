/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Tools.ComplexLieAction
public import FiniteMemory.Tools.RealSymmetricConeAmplitude
public import TauCeti.Algebra.Lie.GeneralLinear.Finrank

@[expose] public section

noncomputable section

open FiniteMemory.Tools FiniteMemory.Jordan LieAlgebra.SpecialLinear Module TauCeti
open scoped Matrix.Norms.L2Operator TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℝ n)

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "L" => J.reducedStructureLie

/-- Complexification of the action of the reduced structure Lie algebra (the Lie algebra 𝔤 of `G`),
in the defining matrix coordinates. -/
def realReducedComplexificationHom (hJ : J.IsSimple) (hn : 0 < n) :
    (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ sl (Fin n) ℂ := by
  let g : L →ₗ⁅ℝ⁆ M := (Algebra.ofId ℝ ℂ).mapMatrix.toLieHom.comp
    ((sl (Fin n) ℝ).incl.comp (C.realReducedLieEquiv hJ hn).symm.toLieHom)
  let f := complexifyLieHom g
  have hf (Z : L) (z : ℂ) :
      f (z ⊗ₜ[ℝ] Z) = z • ((C.realReducedLieEquiv hJ hn).symm Z).val.map Complex.ofReal :=
    complexifyLieHom_tmul g z Z
  refine { toLinearMap := f.toLinearMap.codRestrict _ (fun t => ?_)
           map_lie' := fun {x y} => Subtype.ext (f.map_lie x y) }
  change (f t).trace = 0
  induction t using TensorProduct.inductionOn with
  | tmul z Z =>
    rw [hf, Matrix.trace_smul]
    have h : (((C.realReducedLieEquiv hJ hn).symm Z).val.trace : ℝ) = 0 :=
      ((C.realReducedLieEquiv hJ hn).symm Z).property
    simp [Matrix.trace, ← Complex.ofReal_sum, show ∑ i,
      ((C.realReducedLieEquiv hJ hn).symm Z).val i i = 0 from h]
  | add U V hu hv => rw [map_add, Matrix.trace_add, hu, hv, add_zero]

@[simp] theorem realReducedComplexificationHom_tmul (hJ : J.IsSimple) (hn : 0 < n)
    (z : ℂ) (Z : L) :
    (C.realReducedComplexificationHom hJ hn (z ⊗ₜ[ℝ] Z)).val =
      z • ((C.realReducedLieEquiv hJ hn).symm Z).val.map Complex.ofReal := by
  exact complexifyLieHom_tmul _ z Z

/-- The complexified reduced structure Lie algebra is the special linear matrix algebra. -/
def realReducedComplexifiedEquiv (hJ : J.IsSimple) (hn : 0 < n) :
    (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ sl (Fin n) ℂ := by
  let f := C.realReducedComplexificationHom hJ hn
  let e := C.realReducedLieEquiv hJ hn
  have hs : Function.Surjective f := by
    intro X
    have hX : X.val.trace = 0 := X.property
    let A : sl (Fin n) ℝ := ⟨X.val.map Complex.re, by
      change (X.val.map Complex.re).trace = 0
      simpa [Matrix.trace, Complex.re_sum] using congrArg Complex.re hX⟩
    let B : sl (Fin n) ℝ := ⟨X.val.map Complex.im, by
      change (X.val.map Complex.im).trace = 0
      simpa [Matrix.trace, Complex.im_sum] using congrArg Complex.im hX⟩
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] e A + Complex.I ⊗ₜ[ℝ] e B, ?_⟩
    apply Subtype.ext
    change (C.realReducedComplexificationHom hJ hn _).val = X.val
    rw [map_add, AddMemClass.coe_add, realReducedComplexificationHom_tmul,
      realReducedComplexificationHom_tmul, one_smul]
    change ((e.symm (e A)).val.map Complex.ofReal +
      Complex.I • (e.symm (e B)).val.map Complex.ofReal) = X.val
    rw [LieEquiv.symm_apply_apply, LieEquiv.symm_apply_apply]
    ext i j
    simpa [A, B, Matrix.add_apply, Matrix.smul_apply, mul_comm] using Complex.re_add_im (X.val i j)
  have hdim : finrank ℂ (ℂ ⊗[ℝ] L) = finrank ℂ (sl (Fin n) ℂ) := by
    rw [Module.finrank_baseChange, ← e.toLinearEquiv.finrank_eq, TauCeti.finrank_sl, TauCeti.finrank_sl]
  exact LieEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs, hs⟩

theorem realReducedComplexifiedEquiv_defining (hJ : J.IsSimple) (hn : 0 < n) :
    ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toLinearMap.comp
      ((sl (Fin n) ℂ).incl.toLinearMap.comp (C.realReducedComplexifiedEquiv hJ hn).toLinearEquiv.toLinearMap)) =
      (complexifyLieHom (C.realStandardAmplitudeAction hJ hn)).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro z Z
  change (C.realReducedComplexificationHom hJ hn (z ⊗ₜ[ℝ] Z)).val.toLin' =
    (complexifyLieHom (C.realStandardAmplitudeAction hJ hn)) (z ⊗ₜ[ℝ] Z)
  rw [realReducedComplexificationHom_tmul, complexifyLieHom_tmul]
  change Matrix.toLinAlgEquiv' (z • _) = z • _
  rw [map_smul]
  rfl

variable {r : ℕ}

/-- A traceless real diagonal in the standard complex Cartan. -/
def realFrameDiagonalCartan (a : Fin (r + 1) → ℝ) (ha : ∑ i, a i = 0) :
    specialLinearDiagonalCartan r ℂ := by
  let X : sl (Fin (r + 1)) ℂ := ⟨Matrix.diagonal (fun i => (a i : ℂ)), by
    change (Matrix.diagonal (fun i : Fin (r + 1) => (a i : ℂ))).trace = 0
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, ha, Complex.ofReal_zero]⟩
  exact ⟨X, (mem_specialLinearDiagonalCartan_iff r ℂ X).mpr (Matrix.isDiag_diagonal _)⟩

/-- In the standard type A Cartan the first fundamental weight restricts to the
first real frame coordinate. -/
theorem realFrame_firstFundamentalWeight (hr : 0 < r)
    (a : Fin (r + 1) → ℝ) (ha : ∑ i, a i = 0) :
    specialLinearFundamentalWeight r ℂ ⟨0, hr⟩ (realFrameDiagonalCartan a ha) =
      (a (0 : Fin (r + 1)) : ℂ) := by
  rw [specialLinearFundamentalWeight_eq_sum, LinearMap.sum_apply]
  have hIic : Finset.Iic ((⟨0, hr⟩ : Fin r).castSucc) = {(0 : Fin (r + 1))} := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def]
    exact ⟨fun h => Fin.ext (Nat.eq_zero_of_le_zero h), fun h => h ▸ le_rfl⟩
  rw [hIic, Finset.sum_singleton]
  rw [specialLinearEpsilon_apply]
  change (Matrix.diagonal (fun i => (a i : ℂ))) 0 0 = _
  simp

variable (D : HermitianMatrixCoordinates J.product ℝ (r + 1))

theorem realReducedComplexifiedEquiv_frameDiagonal (hJ : J.IsSimple)
    (a : Fin (r + 1) → ℝ) (ha : ∑ i, a i = 0) :
    D.realReducedComplexifiedEquiv hJ (by omega) (1 ⊗ₜ[ℝ] D.diagonalFrame.diagonalElement a ha) =
      (realFrameDiagonalCartan a ha).val := by
  have h := LinearMap.congr_fun (D.realReducedComplexifiedEquiv_defining hJ (by omega))
    (1 ⊗ₜ[ℝ] D.diagonalFrame.diagonalElement a ha)
  change Matrix.toLinAlgEquiv'
    (D.realReducedComplexifiedEquiv hJ (by omega)
      (1 ⊗ₜ[ℝ] D.diagonalFrame.diagonalElement a ha)).val =
    complexifyLieHom (D.realStandardAmplitudeAction hJ (by omega))
      (1 ⊗ₜ[ℝ] D.diagonalFrame.diagonalElement a ha) at h
  rw [complexifyLieHom_tmul, one_smul, D.realStandardAmplitude_on_frameDiagonal] at h
  exact Subtype.ext (Matrix.toLinAlgEquiv'.injective h)

/-- The first standard coordinate realizes the first fundamental weight on every
split element `H_a` of a Jordan frame. -/
theorem realStandardAmplitude_firstFundamentalEigenvector (hJ : J.IsSimple) (hr : 0 < r)
    (a : Fin (r + 1) → ℝ) (ha : ∑ i, a i = 0) :
    (D.realStandardAmplitudeAction hJ (by omega) (D.diagonalFrame.diagonalElement a ha)).HasEigenvector
      (specialLinearFundamentalWeight r ℂ ⟨0, hr⟩ (realFrameDiagonalCartan a ha))
      ((Pi.basisFun ℂ (Fin (r + 1))) 0) := by
  rw [D.realStandardAmplitude_on_frameDiagonal, realFrame_firstFundamentalWeight]
  simpa only [Pi.basisFun_apply] using
    (hasEigenvector_toLin'_diagonal (fun i => (a i : ℂ)) (0 : Fin (r + 1)))

/-- The first defining vector is killed by the strictly upper triangular matrices
in the standard positive system. -/
theorem firstDefiningVector_annihilated_by_positiveMatrices
    (B : sl (Fin (r + 1)) ℂ) (hB : ∀ i j, j ≤ i → B.val i j = 0) :
    B.val.toLin' ((Pi.basisFun ℂ (Fin (r + 1))) 0) = 0 := by
  rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  funext i
  exact hB i 0 (Nat.zero_le _)

/-- The first fundamental weight gives the top eigenvalue on the ordered
chamber of the split plane, the span of the `H_a`, for the real symmetric cone. -/
theorem realStandardAmplitude_orderedHighest (hJ : J.IsSimple) (hr : 0 < r)
    (a : Fin (r + 1) → ℝ) (ha : ∑ i, a i = 0) (horder : Antitone a) (z : ℂ)
    (hz : (D.realStandardAmplitudeAction hJ (by omega) (D.diagonalFrame.diagonalElement a ha)).HasEigenvalue z) :
    z.re ≤ (specialLinearFundamentalWeight r ℂ ⟨0, hr⟩ (realFrameDiagonalCartan a ha)).re := by
  obtain ⟨i, rfl⟩ := (D.realStandardAmplitude_split_weights hJ (by omega) a ha z).mp hz
  rw [realFrame_firstFundamentalWeight, Complex.ofReal_re, Complex.ofReal_re]
  exact horder (Nat.zero_le _)

end FiniteMemory.HermitianMatrixCoordinates
