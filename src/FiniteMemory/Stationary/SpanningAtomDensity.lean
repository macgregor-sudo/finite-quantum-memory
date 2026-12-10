/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Jordan.ConeGroupEquality
public import FiniteMemory.Jordan.NativeInnerDerivations
public import FiniteMemory.Jordan.RepresentationCandidate
public import FiniteMemory.Tools.Vandermonde
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section
noncomputable section

open FiniteMemory.Tools Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)
variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- The group containing the centered exponentials of a spanning trace-one family has
the reduced group `G` in its relative Zariski closure. -/
theorem coneGroup_le_relativeZariskiSubgroup_of_spanning_trace_one
    (hJ : J.IsSimple) (b : Basis ι ℝ E) (c : α → E)
    (hspan : Submodule.span ℝ (Set.range c) = ⊤) (htrace : ∀ s, J.trace (c s) = 1)
    (t : ℝ) (ht : t ≠ 0) (R : Subgroup (End ℝ E)ˣ)
    (hR : ∀ s, expEndUnit (t • J.product.product (c s - (J.rank : ℝ)⁻¹ • J.unit)) ∈ R) :
    J.coneGroup ≤ relativeZariskiSubgroup b R := by
  let : Nontrivial E := nontrivial_of_ne J.unit 0 hJ.1
  let H := relativeZariskiLieAlgebra b R
  let L := J.product.product
  let centered := L.comp J.traceZeroPart
  have hgen (s : α) : centered (c s) ∈ H := by
    let X := centered (c s)
    have hX : X = L (c s - (J.rank : ℝ)⁻¹ • J.unit) := by
      simp only [X, centered, LinearMap.comp_apply, J.traceZeroPart_apply,
        J.unitCoefficient_apply, J.trace_unit, htrace s, mul_one]
    have hsym : X.IsSymmetric := fun y z => by
      change inner ℝ (L (J.traceZeroPart (c s)) y) z =
        inner ℝ y (L (J.traceZeroPart (c s)) z)
      rw [J.product.commutative (J.traceZeroPart (c s)) y, J.associative_inner]
    have hscaledSymm : (t • X).IsSymmetric := LinearMap.IsSymmetric.smul (by simp) hsym
    have hexp : expEndUnit (t • X) ∈ R := by
      simpa only [hX] using hR s
    have hscaled : t • X ∈ H := by
      apply (mem_relativeZariskiLieAlgebra b R _).mpr
      intro u
      refine relativeZariskiClosure_mono b ?_
        (exp_smul_mem_relativeZariskiClosure_zpowers b (hscaledSymm.eigenvectorBasis rfl).toBasis
          (t • X) (hscaledSymm.eigenvalues rfl) (hscaledSymm.apply_eigenvectorBasis rfl) u)
      rintro _ ⟨n, rfl⟩
      exact R.zpow_mem hexp n
    simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using H.smul_mem t⁻¹ hscaled
  have hcenter (x : E) : centered x ∈ H := by
    have hle : Submodule.span ℝ (Set.range c) ≤ H.toSubmodule.comap centered := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨s, rfl⟩
      exact hgen s
    exact hle (by rw [hspan]; exact Submodule.mem_top)
  have hcomm (x y : E) : ⁅L x, L y⁆ ∈ H := by
    have hu : L J.unit = (1 : End ℝ E) := LinearMap.ext J.product.unit_left
    have he (z : E) : L z = centered z + J.unitCoefficient z • (1 : End ℝ E) := by
      rw [LinearMap.comp_apply, J.traceZeroPart_apply, map_sub, map_smul, hu, sub_add_cancel]
    rw [he x, he y, add_lie, lie_add, lie_add, lie_smul, smul_lie, smul_lie, lie_smul]
    simp only [Ring.lie_def, mul_one, one_mul, sub_self, smul_zero, add_zero]
    exact H.lie_mem (hcenter x) (hcenter y)
  have hLie : J.reducedStructureLie ≤ H := by
    intro Z hZ
    obtain ⟨D, x, hD, hx, rfl⟩ := J.mem_reducedStructureLie.mp hZ
    have hmul : L x ∈ H := by
      simpa only [centered, LinearMap.comp_apply, J.traceZeroPart_of_trace_zero hx] using hcenter x
    exact H.add_mem (J.derivations_le_of_contains_inner hJ H hcomm hD) hmul
  rw [← J.expGeneratedGroup_eq_coneGroup hJ, EuclideanJordanData.expGeneratedGroup,
    Subgroup.closure_le]
  rintro _ ⟨Z, hZ, rfl⟩
  change expEndUnit Z ∈ relativeZariskiSubgroup b R
  have hexp := (mem_endLieAlgebra (relativeZariskiSubgroup b R)
    (isClosed_relativeZariskiClosure b R) Z).mp (hLie hZ) 1
  simpa only [one_smul] using hexp

end FiniteMemory.Jordan.EuclideanJordanData
