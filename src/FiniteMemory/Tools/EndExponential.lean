/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public section

namespace FiniteMemory.Tools

open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Identification of the invertible linear and continuous linear endomorphisms. -/
noncomputable def endUnitToContinuous : (Module.End ℝ V)ˣ ≃* (V →L[ℝ] V)ˣ :=
  Units.mapEquiv (Module.End.toContinuousLinearMap (𝕜 := ℝ) V).toMulEquiv

/-- The finite-dimensional operator topology on linear endomorphisms. -/
noncomputable abbrev endTopology : TopologicalSpace (Module.End ℝ V) :=
  TopologicalSpace.induced (Module.End.toContinuousLinearMap (𝕜 := ℝ) V) inferInstance

/-- The relative general linear group topology on invertible endomorphisms. -/
noncomputable abbrev endUnitTopology : TopologicalSpace (Module.End ℝ V)ˣ :=
  TopologicalSpace.induced (endUnitToContinuous (V := V)) inferInstance

theorem continuous_apply_endUnit (x : V) :
    @Continuous (Module.End ℝ V)ˣ V (endUnitTopology (V := V)) _
      (fun g : (Module.End ℝ V)ˣ => (g : Module.End ℝ V) x) := by
  let : TopologicalSpace (Module.End ℝ V)ˣ := endUnitTopology
  have h : Continuous (endUnitToContinuous (V := V)) := continuous_induced_dom
  have hval : Continuous (fun g : (Module.End ℝ V)ˣ => (endUnitToContinuous g : V →L[ℝ] V)) :=
    Units.continuous_val.comp h
  exact (ContinuousLinearMap.apply ℝ V x).continuous.comp hval

/-- The endomorphism exponential, transported from continuous linear operators. -/
noncomputable def expEnd (X : Module.End ℝ V) : Module.End ℝ V :=
  let e := Module.End.toContinuousLinearMap (𝕜 := ℝ) V
  e.symm (exp (e X))

/-- The exponential viewed as an invertible endomorphism. -/
noncomputable def expEndUnit (X : Module.End ℝ V) : (Module.End ℝ V)ˣ := by
  letI : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  letI : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
  let e := Module.End.toContinuousLinearMap (𝕜 := ℝ) V
  exact endUnitToContinuous.symm ((NormedSpace.isUnit_exp (e X)).unit)

@[simp] theorem coe_expEndUnit (X : Module.End ℝ V) :
    (expEndUnit X : Module.End ℝ V) = expEnd X := by
  simp only [expEndUnit, endUnitToContinuous, Units.mapEquiv_symm, Units.coe_mapEquiv,
    IsUnit.unit_spec]
  rfl

@[simp] theorem expEnd_zero : expEnd (0 : Module.End ℝ V) = 1 := by
  simp [expEnd]

@[simp] theorem expEndUnit_zero : expEndUnit (0 : Module.End ℝ V) = 1 := by
  apply Units.ext
  simp

theorem expEnd_add_of_commute {X Y : Module.End ℝ V} (h : Commute X Y) :
    expEnd (X + Y) = expEnd X * expEnd Y := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
  let e := Module.End.toContinuousLinearMap (𝕜 := ℝ) V
  change e.symm (exp (e (X + Y))) = e.symm (exp (e X)) * e.symm (exp (e Y))
  rw [map_add, NormedSpace.exp_add_of_commute (h.map e), map_mul]

theorem expEndUnit_add_of_commute {X Y : Module.End ℝ V} (h : Commute X Y) :
    expEndUnit (X + Y) = expEndUnit X * expEndUnit Y := by
  apply Units.ext
  simpa only [Units.val_mul, coe_expEndUnit] using expEnd_add_of_commute h

theorem expEndUnit_neg (X : Module.End ℝ V) : expEndUnit (-X) = (expEndUnit X)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← expEndUnit_add_of_commute ((Commute.refl X).neg_left), neg_add_cancel, expEndUnit_zero]

theorem expEndUnit_smul_add (s t : ℝ) (X : Module.End ℝ V) :
    expEndUnit ((s + t) • X) = expEndUnit (s • X) * expEndUnit (t • X) := by
  rw [add_smul, expEndUnit_add_of_commute (((Commute.refl X).smul_left s).smul_right t)]

theorem continuous_expEndUnit_smul (X : Module.End ℝ V) :
    @Continuous ℝ (Module.End ℝ V)ˣ _ (endUnitTopology (V := V))
      (fun t : ℝ => expEndUnit (t • X)) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
  let e := Module.End.toContinuousLinearMap (𝕜 := ℝ) V
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  have hval : ∀ t : ℝ, (endUnitToContinuous (expEndUnit (t • X)) : V →L[ℝ] V) =
      exp (t • e X) := by
    intro t
    simp [expEndUnit, e]
  constructor
  · simpa only [Function.comp_def, hval] using!
      exp_continuous.comp (continuous_id.smul continuous_const : Continuous fun t : ℝ => t • e X)
  · have hInv (t : ℝ) :
        (↑((endUnitToContinuous (expEndUnit (t • X)))⁻¹) : V →L[ℝ] V) = exp ((-t) • e X) := by
      rw [← map_inv, ← expEndUnit_neg, ← neg_smul, hval]
    simpa only [Function.comp_def, hInv] using!
      exp_continuous.comp
        (continuous_id.neg.smul continuous_const : Continuous fun t : ℝ => (-t) • e X)

end FiniteMemory.Tools
