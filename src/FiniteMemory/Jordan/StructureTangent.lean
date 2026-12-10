module

public import FiniteMemory.Jordan.StructureGroup
public import FiniteMemory.Jordan.DerivationExponential

/-! The differential of the quadratic structure identity determines the
infinitesimal action on a Jordan cone. -/

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Tools Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

local notation "L" => J.product.product
local notation "U" => J.product.quadraticRepresentation

theorem product_hasDerivAt {x y : ℝ → E} {dx dy : E} {t : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s => L (x s) (y s)) (L dx (y t) + L (x t) dy) t := by
  let B : E →L[ℝ] E →L[ℝ] E := J.product.product.toContinuousBilinearMap
  have hB : HasDerivAt (fun s => B (x s)) (B dx) t := B.hasFDerivAt.comp_hasDerivAt t hx
  exact hB.clm_apply hy

theorem quadratic_hasDerivAt {x : ℝ → E} {dx : E} {t : ℝ} (hx : HasDerivAt x dx t) (y : E) :
    HasDerivAt (fun s => U (x s) y)
      ((2 : ℝ) • (L dx (L (x t) y) + L (x t) (L dx y)) -
        L (L dx (x t) + L (x t) dx) y) t := by
  have hconst : HasDerivAt (fun _ : ℝ => y) 0 t := hasDerivAt_const t y
  have hinner := J.product_hasDerivAt hx hconst
  simp only [map_zero, add_zero] at hinner
  have hleft := (J.product_hasDerivAt hx hinner).const_smul (2 : ℝ)
  have hright := J.product_hasDerivAt (J.product_hasDerivAt hx hx) hconst
  simp only [map_zero, add_zero] at hright
  have h := hleft.sub hright
  change HasDerivAt (fun s => (2 : ℝ) • L (x s) (L (x s) y) - L (L (x s) (x s)) y) _ t at h
  simpa only [J.product.quadraticRepresentation_apply] using h

theorem structure_differential (Z : End ℝ E)
    (hZ : ∀ t : ℝ, J.SatisfiesStructureIdentity (expEnd (t • Z))) (x y : E) :
    (2 : ℝ) • (L (Z x) (L x y) + L x (L (Z x) y)) -
        L (L (Z x) x + L x (Z x)) y = Z (U x y) + U x (J.traceAdjoint Z y) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let e := End.toContinuousLinearMap (𝕜 := ℝ) E
  let A := e Z
  let F : ℝ → E →L[ℝ] E := fun t => NormedSpace.exp (t • A)
  let adj : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (e.toLinearEquiv.toLinearMap.comp (J.traceAdjointLinear.comp e.symm.toLinearEquiv.toLinearMap)).toContinuousLinearMap
  have hF0 : F 0 = 1 := by simp [F]
  have hF : HasDerivAt F A 0 := by
    have h : HasDerivAt F (F 0 * A) 0 := hasDerivAt_exp_smul_const A 0
    simpa only [hF0, one_mul] using h
  have hAdj1 : adj 1 = 1 := by
    change e (J.traceAdjoint (e.symm 1)) = 1
    rw [map_one, J.traceAdjoint_one, map_one]
  have hAdjA : adj A = e (J.traceAdjoint Z) := by
    change e (J.traceAdjoint (e.symm (e Z))) = _
    rw [e.symm_apply_apply]
  have hvec (v : E) : HasDerivAt (fun t => F t v) (Z v) 0 := by
    have h := hF.clm_apply (hasDerivAt_const (0 : ℝ) v)
    simp only [map_zero, add_zero] at h
    exact h
  have hleft := J.quadratic_hasDerivAt (hvec x) y
  simp only [hF0, one_apply_eq_self] at hleft
  have hstar := (adj.hasFDerivAt.comp_hasDerivAt 0 hF).clm_apply (hasDerivAt_const (0 : ℝ) y)
  simp only [map_zero, add_zero, hAdjA] at hstar
  have hsub : HasDerivAt (fun t => U x (adj (F t) y)) (U x (J.traceAdjoint Z y)) 0 :=
    (e (U x)).hasFDerivAt.comp_hasDerivAt 0 hstar
  have hright := hF.clm_apply hsub
  have hA (v : E) : A v = Z v := rfl
  have hr : HasDerivAt (fun t => F t (U x (adj (F t) y)))
      (Z (U x y) + U x (J.traceAdjoint Z y)) 0 := by
    simpa only [hF0, hAdj1, one_apply_eq_self, hA] using hright
  have hpoint (t : ℝ) : U (F t x) y = F t (U x (adj (F t) y)) := by
    have h := LinearMap.congr_fun ((hZ t) x) y
    have he : expEnd (t • Z) = e.symm (F t) := by
      simp only [F, A, expEnd, e, map_smul]
    rw [he] at h
    exact h
  have heq : (fun t => U (F t x) y) = (fun t => F t (U x (adj (F t) y))) := funext hpoint
  rw [heq] at hleft
  exact hleft.unique hr

theorem traceAdjoint_add_self_of_structureLines (Z : End ℝ E)
    (hZ : ∀ t : ℝ, J.SatisfiesStructureIdentity (expEnd (t • Z))) :
    Z + J.traceAdjoint Z = (2 : ℝ) • L (Z J.unit) := by
  ext y
  have h := J.structure_differential Z hZ J.unit y
  have hU (w : E) : U J.unit w = w := by
    simp only [J.product.quadraticRepresentation_apply, J.product.unit_left]
    module
  simp only [hU, J.product.unit_left, J.product.commutative (Z J.unit) J.unit, map_add,
    LinearMap.add_apply] at h
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  linear_combination (norm := module) -h

theorem structure_square_differential (Z : End ℝ E)
    (hZ : ∀ t : ℝ, J.SatisfiesStructureIdentity (expEnd (t • Z))) (x : E) :
    (2 : ℝ) • L x (Z x) = Z (L x x) + U x (Z J.unit) := by
  have h := J.structure_differential Z hZ x J.unit
  have hd := LinearMap.congr_fun (J.traceAdjoint_add_self_of_structureLines Z hZ) J.unit
  simp only [LinearMap.add_apply, LinearMap.smul_apply,
    J.product.commutative (Z J.unit) J.unit, J.product.unit_left] at hd
  have hstar : J.traceAdjoint Z J.unit = Z J.unit := by
    linear_combination (norm := module) hd
  rw [hstar, J.product.quadraticRepresentation_unit] at h
  simp only [J.product.commutative x J.unit, J.product.commutative (Z x) J.unit,
    J.product.commutative (L (Z x) x + L x (Z x)) J.unit, J.product.unit_left] at h
  rw [J.product.commutative (Z x) x] at h
  linear_combination (norm := module) h

theorem sub_multiplication_isDerivation_of_structureLines (Z : End ℝ E)
    (hZ : ∀ t : ℝ, J.SatisfiesStructureIdentity (expEnd (t • Z))) :
    J.IsDerivation (Z - L (Z J.unit)) := by
  let a := Z J.unit
  let D := Z - L a
  have hL (t : ℝ) : J.SatisfiesStructureIdentity (expEnd (t • L a)) := by
    rw [← map_smul]
    exact J.structureIdentity_exp_multiplication (t • a)
  have hsq (x : E) : (2 : ℝ) • L x (D x) = D (L x x) := by
    have h := J.structure_square_differential Z hZ x
    have h' := J.structure_square_differential (L a) hL x
    have ha : L a J.unit = a := (J.product.commutative _ _).trans (J.product.unit_left a)
    rw [ha] at h'
    change (2 : ℝ) • L x (Z x - L a x) = Z (L x x) - L a (L x x)
    rw [map_sub, smul_sub]
    linear_combination (norm := module) h - h'
  intro x y
  have h := hsq (x + y)
  simp only [map_add, LinearMap.add_apply, J.product.commutative y x] at h
  rw [J.product.commutative y (D x)] at h
  linear_combination (norm := module) (-1 / 2 : ℝ) • (h - hsq x - hsq y)

end FiniteMemory.Jordan.EuclideanJordanData
