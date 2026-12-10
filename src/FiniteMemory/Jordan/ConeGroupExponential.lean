module

public import FiniteMemory.Jordan.DerivationExponential
public import FiniteMemory.Tools.ZariskiLie

/-! Every reduced structure exponential belongs to the determinant-one
identity component of the cone automorphism group. -/

@[expose] public section
noncomputable section

open FiniteMemory.Tools Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

theorem exp_reducedStructureLie_openConeAutomorphism {Z : End ℝ E}
    (hZ : Z ∈ J.reducedStructureLie) : expEndUnit Z ∈ J.openConeAutomorphisms := by
  obtain ⟨D, x, hD, _, rfl⟩ := J.mem_reducedStructureLie.mp hZ
  have hDt (t : ℝ) : expEndUnit (t • D) ∈ J.openConeAutomorphisms :=
    J.exp_derivation_openConeAutomorphism (J.derivations.smul_mem t hD)
  have hLt (t : ℝ) : expEndUnit (t • J.product.product x) ∈ J.openConeAutomorphisms := by
    simpa only [map_smul] using J.exp_multiplication_openConeAutomorphism (t • x)
  have h := expEndUnit_add_mem_of_lines (V := E) J.openConeAutomorphisms
    J.openConeAutomorphisms_closed hDt hLt 1
  simpa only [one_smul] using h

theorem exp_reducedStructureLie_mem_coneGroup (hJ : J.IsSimple) {Z : End ℝ E}
    (hZ : Z ∈ J.reducedStructureLie) : expEndUnit Z ∈ J.coneGroup := by
  apply J.mem_coneGroup.mpr
  refine ⟨?_, J.exp_in_cone_identityComponent Z fun t => ?_⟩
  · rw [coe_expEndUnit, det_expEnd_eq_one_iff]
    exact J.operatorTrace_reducedStructureLie hJ hZ
  · exact J.exp_reducedStructureLie_openConeAutomorphism (J.reducedStructureLie.smul_mem t hZ)

theorem expGeneratedGroup_le_coneGroup (hJ : J.IsSimple) : J.expGeneratedGroup ≤ J.coneGroup := by
  rw [expGeneratedGroup, Subgroup.closure_le]
  rintro _ ⟨Z, hZ, rfl⟩
  exact J.exp_reducedStructureLie_mem_coneGroup hJ hZ

end FiniteMemory.Jordan.EuclideanJordanData
