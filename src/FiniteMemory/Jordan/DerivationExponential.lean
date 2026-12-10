module

public import FiniteMemory.Jordan.ConeGroup
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! The exponential flow of a Jordan derivation preserves products and the
unit. The inverse flow cancels the derivative of the transported product. -/

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Tools Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

theorem exp_derivation_preserves_product {D : End ℝ E} (hD : J.IsDerivation D) (x y : E) :
    expEnd D (J.product.product x y) = J.product.product (expEnd D x) (expEnd D y) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let A : E →L[ℝ] E := End.toContinuousLinearMap (𝕜 := ℝ) E D
  let F : ℝ → E →L[ℝ] E := fun t => NormedSpace.exp (t • A)
  let B : E →L[ℝ] E →L[ℝ] E := J.product.product.toContinuousBilinearMap
  let Q : ℝ → E := fun t => B (F t x) (F t y)
  have hF (t : ℝ) : HasDerivAt F (F t * A) t := hasDerivAt_exp_smul_const A t
  have hvec (t : ℝ) (z : E) : HasDerivAt (fun t => F t z) (A (F t z)) t := by
    have h := (hF t).clm_apply (hasDerivAt_const t z)
    rw [map_zero, add_zero, ← (((Commute.refl A).smul_right t).exp_right).eq,
      mul_apply_eq_comp] at h
    exact h
  have hQ (t : ℝ) : HasDerivAt Q (A (Q t)) t := by
    have hB : HasDerivAt (fun t => B (F t x)) (B (A (F t x))) t :=
      B.hasFDerivAt.comp_hasDerivAt t (hvec t x)
    have hh := hB.clm_apply (hvec t y)
    change HasDerivAt Q
      (J.product.product (D (F t x)) (F t y) + J.product.product (F t x) (D (F t y))) t at hh
    rw [← hD (F t x) (F t y)] at hh
    exact hh
  have hinv (t : ℝ) : HasDerivAt (fun s => F (-s)) (-(F (-t) * A)) t := by
    simpa [Function.comp_def] using (hF (-t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_neg t)
  let R : ℝ → E := fun t => F (-t) (Q t)
  have hR (t : ℝ) : HasDerivAt R 0 t := by
    have h := (hinv t).clm_apply (hQ t)
    simpa only [R, neg_apply, mul_apply_eq_comp, neg_add_cancel] using h
  have hr := is_const_of_deriv_eq_zero (fun t => (hR t).differentiableAt) (fun t => (hR t).deriv) 1 0
  have hFo : F 0 = 1 := by simp [F]
  have hQ0 : Q 0 = J.product.product x y := by simp [Q, hFo, B]
  have hmul : F 1 * F (-1) = 1 := by
    have hcomm : Commute ((1 : ℝ) • A) ((-1 : ℝ) • A) :=
      ((Commute.refl A).smul_left 1).smul_right (-1)
    change NormedSpace.exp ((1 : ℝ) • A) * NormedSpace.exp ((-1 : ℝ) • A) = 1
    rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
    norm_num
  have hr' : F (-1) (Q 1) = J.product.product x y := by
    simpa only [R, neg_zero, hQ0, hFo, one_apply_eq_self] using hr
  have hh := congrArg (fun z => F 1 z) hr'
  rw [← mul_apply_eq_comp, hmul, one_apply_eq_self] at hh
  have hF1 : F 1 = NormedSpace.exp A := by simp [F]
  change NormedSpace.exp A (J.product.product x y) =
    J.product.product (NormedSpace.exp A x) (NormedSpace.exp A y)
  simpa only [Q, hF1, B, LinearMap.toContinuousBilinearMap_apply] using hh.symm

theorem exp_derivation_fixes_unit {D : End ℝ E} (hD : J.IsDerivation D) :
    expEnd D J.unit = J.unit := by
  have h : D J.unit = (0 : ℝ) • J.unit := by rw [J.derivation_unit hD, zero_smul]
  rw [expEnd_apply_eigenvector _ _ _ h, Real.exp_zero, one_smul]

theorem exp_derivation_mem_cone {D : End ℝ E} (hD : J.IsDerivation D) {x : E}
    (hx : x ∈ J.cone) : expEnd D x ∈ J.cone := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨expEnd D y, J.exp_derivation_preserves_product hD y y⟩

theorem exp_derivation_openConeAutomorphism {D : End ℝ E} (hD : J.IsDerivation D) :
    expEndUnit D ∈ J.openConeAutomorphisms := by
  apply J.mem_openConeAutomorphisms_of_cone_iff
  intro x
  rw [coe_expEndUnit]
  refine ⟨fun h => ?_, J.exp_derivation_mem_cone hD⟩
  have h' := J.exp_derivation_mem_cone
    (D := -D) (J.derivations.neg_mem hD) h
  rw [← coe_expEndUnit, expEndUnit_neg, ← coe_expEndUnit,
    ← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one] at h'
  exact h'

end FiniteMemory.Jordan.EuclideanJordanData
