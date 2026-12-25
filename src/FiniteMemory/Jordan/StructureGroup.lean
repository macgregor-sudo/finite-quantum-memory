module

public import FiniteMemory.Jordan.OrderUnit

/-! Cone automorphisms obey the Jordan structure identity with the
adjoint for the trace form. -/

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Tools Module

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

local notation "L" => J.product.product

theorem preserves_atom_of_jordanEquiv (f : E ≃ₗ[ℝ] E)
    (hprod : ∀ x y, f (L x y) = L (f x) (f y)) {c : E} (hc : J.IsAtom c) :
    J.IsAtom (f c) := by
  have hprod' (x y : E) : f.symm (L x y) = L (f.symm x) (f.symm y) := by
    apply f.injective
    simp only [hprod, f.apply_symm_apply]
  refine ⟨by rw [← hprod, hc.1], fun h => hc.2.1 (f.injective (h.trans (map_zero f).symm)), ?_⟩
  intro x y hx hy ho he
  have hx' := congrArg f.symm hx
  have hy' := congrArg f.symm hy
  have ho' := congrArg f.symm ho
  have he' := congrArg f.symm he
  simp only [hprod', map_zero, map_add, f.symm_apply_apply] at hx' hy' ho' he'
  rcases hc.2.2 _ _ hx' hy' ho' he' with h | h
  · exact Or.inl (by simpa only [f.apply_symm_apply, map_zero] using congrArg f h)
  · exact Or.inr (by simpa only [f.apply_symm_apply, map_zero] using congrArg f h)

theorem trace_preserved_of_jordanEquiv (f : E ≃ₗ[ℝ] E)
    (hprod : ∀ x y, f (L x y) = L (f x) (f y)) (x : E) : J.trace (f x) = J.trace x := by
  have h : J.trace.comp f.toLinearMap = J.trace := by
    apply J.product.normalized_trace_unique J.associative_inner
    · intro q hq
      exact J.trace_atom (J.preserves_atom_of_jordanEquiv f hprod hq)
    · exact fun _ hq => J.trace_atom hq
  exact LinearMap.congr_fun h x

theorem traceAdjoint_of_jordanEquiv {g : (End ℝ E)ˣ}
    (hprod : ∀ x y, g.val (L x y) = L (g.val x) (g.val y)) :
    J.traceAdjoint g.val = g⁻¹.val := by
  let f := LinearMap.GeneralLinearGroup.toLinearEquiv g
  have hf (x y : E) : f (L x y) = L (f x) (f y) := hprod x y
  apply J.traceAdjoint_eq_of_pairing
  intro x y
  change J.trace (L (f.symm x) y) = J.trace (L x (f y))
  rw [← J.trace_preserved_of_jordanEquiv f hf (L (f.symm x) y), hf, f.apply_symm_apply]

theorem traceAdjoint_quadratic (a : E) :
    J.traceAdjoint (J.product.quadraticRepresentation a) = J.product.quadraticRepresentation a := by
  apply J.traceAdjoint_eq_of_pairing
  intro x y
  have hp (b u v : E) : J.traceForm (L b u) v = J.traceForm u (L b v) := by
    simpa only [J.traceAdjoint_multiplication] using J.traceAdjoint_pair (L b) u v
  change J.traceBilinForm (J.product.quadraticRepresentation a x) y =
    J.traceBilinForm x (J.product.quadraticRepresentation a y)
  rw [J.product.quadraticRepresentation_apply, J.product.quadraticRepresentation_apply]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, traceBilinForm_apply, hp]

def SatisfiesStructureIdentity (g : End ℝ E) : Prop :=
  ∀ x, J.product.quadraticRepresentation (g x) =
    g * J.product.quadraticRepresentation x * J.traceAdjoint g

theorem structureIdentity_mul {g k : End ℝ E} (hg : J.SatisfiesStructureIdentity g)
    (hk : J.SatisfiesStructureIdentity k) : J.SatisfiesStructureIdentity (g * k) := by
  intro x
  rw [mul_apply_eq_comp, hg, hk, J.traceAdjoint_mul]
  simp only [mul_assoc]

theorem structureIdentity_quadratic (a : E) :
    J.SatisfiesStructureIdentity (J.product.quadraticRepresentation a) := by
  intro x
  rw [J.traceAdjoint_quadratic]
  ext y
  exact J.product.quadraticRepresentation_fundamental a x y

theorem structureIdentity_exp_multiplication (x : E) :
    J.SatisfiesStructureIdentity (expEnd (L x)) := by
  obtain ⟨a, ha⟩ := J.exp_multiplication_eq_quadratic x
  rw [ha]
  exact J.structureIdentity_quadratic a

theorem structureIdentity_of_jordanEquiv {g : (End ℝ E)ˣ}
    (hprod : ∀ x y, g.val (L x y) = L (g.val x) (g.val y)) : J.SatisfiesStructureIdentity g.val := by
  intro x
  have hmap (z : E) : g.val (J.product.quadraticRepresentation x z) =
      J.product.quadraticRepresentation (g.val x) (g.val z) := by
    simp only [J.product.quadraticRepresentation_apply, map_sub, map_smul, hprod]
  rw [J.traceAdjoint_of_jordanEquiv hprod]
  ext y
  let f := LinearMap.GeneralLinearGroup.toLinearEquiv g
  change J.product.quadraticRepresentation (f x) y = f (J.product.quadraticRepresentation x (f.symm y))
  have he := (hmap (f.symm y)).symm
  change J.product.quadraticRepresentation (f x) (f (f.symm y)) =
    f (J.product.quadraticRepresentation x (f.symm y)) at he
  rwa [f.apply_symm_apply] at he

theorem structureIdentity_of_coneAutomorphism {g : (End ℝ E)ˣ} (hg : g ∈ J.openConeAutomorphisms) :
    J.SatisfiesStructureIdentity g.val := by
  obtain ⟨h, k, hk, he, rfl⟩ := J.orderUnit_normalization hg
  rw [Units.val_mul, coe_expEndUnit]
  exact J.structureIdentity_mul (J.structureIdentity_exp_multiplication h)
    (J.structureIdentity_of_jordanEquiv (J.preserves_product_of_coneAutomorphism hk he))

end FiniteMemory.Jordan.EuclideanJordanData
