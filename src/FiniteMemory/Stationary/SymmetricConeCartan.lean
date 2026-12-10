/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Stationary.SymmetricConeGeometry
public import FiniteMemory.Jordan.QuadraticExponential
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

noncomputable section

namespace FiniteMemory

open Module Tools NormedSpace Jordan
open scoped Topology

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem expEnd_star (X : End ℝ E) : expEnd (star X) = star (expEnd X) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e := End.toContinuousLinearMap (𝕜 := ℝ) E
  have hstar (A : End ℝ E) : e (star A) = star (e A) := LinearMap.adjoint_toContinuousLinearMap A
  apply e.injective
  change e (e.symm (exp (e (star X)))) = e (star (e.symm (exp (e X))))
  rw [e.apply_symm_apply, hstar, hstar, e.apply_symm_apply, star_exp]

theorem expEndUnit_star (X : End ℝ E) : expEndUnit (star X) = star (expEndUnit X) := by
  apply Units.ext
  simp only [Units.coe_star, coe_expEndUnit, expEnd_star]

namespace GeometricSymmetricCone

variable {C : Set E} (S : GeometricSymmetricCone C)

abbrev lieAlgebra (C : Set E) := endLieAlgebra (linearSetAutomorphisms C)

include S

theorem lieAlgebra_star {X : End ℝ E} (hX : X ∈ lieAlgebra C) : star X ∈ lieAlgebra C := by
  apply (mem_endLieAlgebra _ S.automorphisms_closed _).mpr
  intro t
  rw [show t • star X = star (t • X) by simp only [star_smul, star_trivial], expEndUnit_star]
  exact S.automorphisms_star ((mem_endLieAlgebra _ S.automorphisms_closed _).mp hX t)

theorem lieAlgebra_one_mem : (1 : End ℝ E) ∈ lieAlgebra C := by
  apply (mem_endLieAlgebra _ S.automorphisms_closed _).mpr
  intro t x
  rw [coe_expEndUnit, expEnd_apply_eigenvector _ _ t (by rfl)]
  refine ⟨fun h => ?_, fun h => S.smul_mem h (Real.exp_pos t).le⟩
  have hh := S.smul_mem h (inv_pos.mpr (Real.exp_pos t)).le
  rwa [smul_smul, inv_mul_cancel₀ (Real.exp_pos t).ne', one_smul] at hh

theorem exp_mapsTo_interior {X : End ℝ E} (hX : X ∈ lieAlgebra C) :
    Set.MapsTo (expEnd X) (interior C) (interior C) := by
  have h := (mem_endLieAlgebra _ S.automorphisms_closed _).mp hX 1
  rw [one_smul, ← S.automorphisms_eq] at h
  intro x hx
  simpa only [coe_expEndUnit] using (h x).mpr hx

theorem skew_fixes_of_orthogonal_fixed (e : E)
    (he : ∀ g ∈ linearSetAutomorphisms C, star g.val = (g⁻¹).val → g.val e = e)
    {X : End ℝ E} (hX : X ∈ lieAlgebra C) (hsk : star X = -X) : X e = 0 := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  let A := End.toContinuousLinearMap (𝕜 := ℝ) E X
  have hfix (t : ℝ) : expEnd (t • X) e = e := by
    rw [← coe_expEndUnit]
    have h := (mem_endLieAlgebra _ S.automorphisms_closed _).mp hX t
    apply he _ h
    rw [← Units.coe_star, ← expEndUnit_star, star_smul, star_trivial, hsk, smul_neg, expEndUnit_neg]
  have hf : (fun t : ℝ => exp (t • A) e) = fun _ => e := by
    funext t
    exact hfix t
  have hD := (hasDerivAt_exp_smul_const A (0 : ℝ)).clm_apply (hasDerivAt_const (0 : ℝ) e)
  have hD' : HasDerivAt (fun t : ℝ => exp (t • A) e) (X e) 0 := by
    change HasDerivAt (fun t : ℝ => exp (t • A) e) (A e) 0
    simpa only [zero_smul, exp_zero, one_mul, map_zero, add_zero] using hD
  rw [hf] at hD'
  exact hD'.unique (hasDerivAt_const _ _)

theorem symmetric_generator_zero_of_fixed_interior {e : E} (he : e ∈ interior C)
    {X : End ℝ E} (hX : X ∈ lieAlgebra C) (hsa : star X = X) (hfix : X e = 0) : X = 0 := by
  by_contra h0
  have hSym : X.IsSymmetric := (LinearMap.isSymmetric_iff_isSelfAdjoint X).mpr hsa
  let B := hSym.eigenvectorBasis rfl
  obtain ⟨i, hi⟩ : ∃ i, hSym.eigenvalues rfl i ≠ 0 := by
    by_contra! h
    apply h0
    apply B.toBasis.ext
    intro i
    change X (B i) = 0
    calc
      X (B i) = hSym.eigenvalues rfl i • B i := hSym.apply_eigenvectorBasis rfl i
      _ = (0 : ℝ) • B i := congrArg (fun a : ℝ => a • B i) (h i)
      _ = 0 := zero_smul _ _
  let v := B i
  let a := hSym.eigenvalues rfl i
  have hv : X v = a • v := hSym.apply_eigenvectorBasis rfl i
  have hv0 : v ≠ 0 := B.orthonormal.ne_zero i
  have hvp : 0 < inner ℝ v v := real_inner_self_pos.mpr hv0
  have heorth : inner ℝ e v = 0 := by
    have h := hSym e v
    rw [hfix, inner_zero_left, hv, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hi
  have hvorth : inner ℝ v e = 0 := (real_inner_comm e v).trans heorth
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  let δ := r / (2 * (‖v‖ + 1))
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hd : δ * ‖v‖ < r := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
    nlinarith [norm_nonneg v]
  have hm : e - δ • v ∈ C := hball (by
    rwa [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ])
  have hp : e + δ • v ∈ C := hball (by
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ])
  let z := (inner ℝ e e + 1) / (δ ^ 2 * inner ℝ v v)
  have hz : 0 < z := div_pos (by linarith [real_inner_self_nonneg (x := e)])
    (mul_pos (sq_pos_of_pos hδ) hvp)
  let t := Real.log z / a
  have ht : t * a = Real.log z := div_mul_cancel₀ _ hi
  have hge : expEnd (t • X) e = e := by
    rw [expEnd_apply_eigenvector _ _ 0 (by rw [LinearMap.smul_apply, hfix, smul_zero, zero_smul]),
      Real.exp_zero, one_smul]
  have hgv : expEnd (t • X) v = z • v := by
    rw [expEnd_apply_eigenvector _ _ (t * a) (by rw [LinearMap.smul_apply, hv, smul_smul]), ht, Real.exp_log hz]
  have hC := ((mem_endLieAlgebra _ S.automorphisms_closed _).mp hX t (e - δ • v)).mpr hm
  rw [coe_expEndUnit, map_sub, map_smul, hge, hgv, smul_smul] at hC
  have h := (S.selfDual _).mp hC _ hp
  simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    heorth, hvorth, mul_zero] at h
  have hzz : δ * (δ * z * inner ℝ v v) = inner ℝ e e + 1 := by
    dsimp only [z]
    field_simp
  rw [hzz] at h
  linarith

theorem generatorEvaluation_injective {e : E} (he : e ∈ interior C) :
    Function.Injective (generatorEvaluation (lieAlgebra C) e) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro X h
  apply Subtype.ext
  exact S.symmetric_generator_zero_of_fixed_interior he X.property.1 X.property.2 h

end GeometricSymmetricCone
end FiniteMemory
