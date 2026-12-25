module

public import FiniteMemory.Jordan.OrderUnit

/-! Homogeneity of the interior of the cone of squares and uniqueness of the
Jordan product up to isomorphism from that cone. -/

@[expose] public section
noncomputable section

open FiniteMemory.Tools Module

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : EuclideanJordanData E)

theorem interiorCone_homogeneous {x y : E} (hx : x ∈ J.interiorCone) (hy : y ∈ J.interiorCone) :
    ∃ g ∈ J.openConeAutomorphisms, (g : End ℝ E) x = y := by
  obtain ⟨a, ha⟩ := J.exists_multiplication_exp_unit x hx
  obtain ⟨b, hb⟩ := J.exists_multiplication_exp_unit y hy
  let A := expEndUnit (J.product.product a)
  let B := expEndUnit (J.product.product b)
  have hA : A ∈ J.openConeAutomorphisms := J.exp_multiplication_openConeAutomorphism a
  have hB : B ∈ J.openConeAutomorphisms := J.exp_multiplication_openConeAutomorphism b
  have hAx : A.val J.unit = x := by simpa only [A, coe_expEndUnit] using ha
  have hBy : B.val J.unit = y := by simpa only [B, coe_expEndUnit] using hb
  refine ⟨B * A⁻¹, J.openConeAutomorphisms.mul_mem hB (J.openConeAutomorphisms.inv_mem hA), ?_⟩
  rw [← hAx, ← hBy, ← mul_apply_eq_comp, ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- A linear isomorphism between the interiors of two cones of squares can be adjusted
by a cone automorphism to a unital Jordan isomorphism. -/
theorem exists_jordanEquiv_of_interiorConeLinearEquiv {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (J' : EuclideanJordanData E') (f : E ≃ₗ[ℝ] E')
    (hf : ∀ x, f x ∈ J'.interiorCone ↔ x ∈ J.interiorCone) :
    ∃ g : E ≃ₗ[ℝ] E', g J.unit = J'.unit ∧
      ∀ x y, g (J.product.product x y) = J'.product.product (g x) (g y) := by
  let fh := f.toContinuousLinearEquiv.toHomeomorph
  have hi : fh ⁻¹' J'.interiorCone = J.interiorCone := Set.ext hf
  have hc : fh ⁻¹' J'.cone = J.cone := by
    rw [← J'.closure_interiorCone, fh.preimage_closure, hi, J.closure_interiorCone]
  obtain ⟨k, hk, hku⟩ := J'.interiorCone_homogeneous ((hf _).mpr J.unit_mem_interiorCone) J'.unit_mem_interiorCone
  let g := f.trans (LinearMap.GeneralLinearGroup.toLinearEquiv k)
  have hgu : g J.unit = J'.unit := hku
  have hg (x : E) : g x ∈ J'.cone ↔ x ∈ J.cone := by
    change (k : End ℝ E') (f x) ∈ J'.cone ↔ x ∈ J.cone
    exact (J'.mem_openConeAutomorphisms_iff_cone.mp hk (f x)).trans (Set.ext_iff.mp hc x)
  exact ⟨g, hgu, J.preserves_product_of_coneOrderIso J' g hg hgu⟩

end FiniteMemory.Jordan.EuclideanJordanData
