module

public import FiniteMemory.Jordan.Representation

/-! Extending twice the Lie action on traceless multiplication operators by
the scalar action of the Jordan unit. -/

@[expose] public section
noncomputable section

open AlbertSequential Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)
variable {A : Type*} [Ring A] [Algebra ℝ A]

def unitCoefficient : E →ₗ[ℝ] ℝ := (J.trace J.unit)⁻¹ • J.trace

def traceZeroPart : E →ₗ[ℝ] E := LinearMap.id - J.unitCoefficient.smulRight J.unit

theorem unitCoefficient_apply (x : E) : J.unitCoefficient x = (J.trace J.unit)⁻¹ * J.trace x := rfl

theorem traceZeroPart_apply (x : E) : J.traceZeroPart x = x - J.unitCoefficient x • J.unit := rfl

theorem trace_unit_ne_zero (hJ : J.IsSimple) : J.trace J.unit ≠ 0 := by
  have h := J.traceForm_self_pos hJ.1
  rw [J.traceForm_unit] at h
  exact h.ne'

theorem trace_traceZeroPart (hJ : J.IsSimple) (x : E) :
    J.trace (J.traceZeroPart x) = 0 := by
  have h := J.trace_unit_ne_zero hJ
  rw [J.traceZeroPart_apply, map_sub, map_smul, J.unitCoefficient_apply, smul_eq_mul]
  field_simp
  ring

theorem traceZeroPart_of_trace_zero {x : E} (hx : J.trace x = 0) : J.traceZeroPart x = x := by
  simp only [traceZeroPart_apply, unitCoefficient_apply, hx, mul_zero, zero_smul, sub_zero]

def centeredMultiplication (hJ : J.IsSimple) : E →ₗ[ℝ] J.reducedStructureLie :=
  (J.product.product.comp J.traceZeroPart).codRestrict J.reducedStructureLie.toSubmodule
    fun x => J.multiplication_mem_reducedStructureLie (J.trace_traceZeroPart hJ x)

def representationCandidate (hJ : J.IsSimple) (s : J.reducedStructureLie →ₗ⁅ℝ⁆ A) : E →ₗ[ℝ] A :=
  (2 : ℝ) • s.toLinearMap.comp (J.centeredMultiplication hJ) + J.unitCoefficient.smulRight 1

theorem representationCandidate_apply (hJ : J.IsSimple) (s : J.reducedStructureLie →ₗ⁅ℝ⁆ A) (x : E) :
    J.representationCandidate hJ s x =
      (2 : ℝ) • s (J.centeredMultiplication hJ x) + J.unitCoefficient x • 1 := rfl

theorem representationCandidate_unit (hJ : J.IsSimple) (s : J.reducedStructureLie →ₗ⁅ℝ⁆ A) :
    J.representationCandidate hJ s J.unit = 1 := by
  have ht : J.unitCoefficient J.unit = 1 := by
    rw [unitCoefficient_apply, inv_mul_cancel₀ (J.trace_unit_ne_zero hJ)]
  have h0 : J.traceZeroPart J.unit = 0 := by
    rw [traceZeroPart_apply, ht, one_smul, sub_self]
  have hm : J.centeredMultiplication hJ J.unit = 0 := by
    apply Subtype.ext
    change J.product.product (J.traceZeroPart J.unit) = 0
    rw [h0, map_zero]
  rw [J.representationCandidate_apply, hm, map_zero, smul_zero, zero_add, ht, one_smul]

theorem representationCandidate_traceless (hJ : J.IsSimple) (s : J.reducedStructureLie →ₗ⁅ℝ⁆ A)
    {x : E} (hx : J.trace x = 0) : J.representationCandidate hJ s x =
      (2 : ℝ) • s ⟨J.product.product x, J.multiplication_mem_reducedStructureLie hx⟩ := by
  have hm : J.centeredMultiplication hJ x =
      ⟨J.product.product x, J.multiplication_mem_reducedStructureLie hx⟩ := by
    apply Subtype.ext
    change J.product.product (J.traceZeroPart x) = J.product.product x
    rw [J.traceZeroPart_of_trace_zero hx]
  rw [J.representationCandidate_apply, hm, unitCoefficient_apply, hx, mul_zero, zero_smul, add_zero]

theorem representationCandidate_derivation_covariant (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ A) {D : End ℝ E} (hD : J.IsDerivation D) (x : E) :
    ⁅s ⟨D, J.derivation_mem_reducedStructureLie hD⟩, J.representationCandidate hJ s x⁆ =
      J.representationCandidate hJ s (D x) := by
  let D0 : J.reducedStructureLie := ⟨D, J.derivation_mem_reducedStructureLie hD⟩
  have hDx : D (J.traceZeroPart x) = D x := by
    rw [traceZeroPart_apply, map_sub, map_smul, J.derivation_unit hD, smul_zero, sub_zero]
  have hcomm : ⁅D0, J.centeredMultiplication hJ x⁆ = J.centeredMultiplication hJ (D x) := by
    apply Subtype.ext
    change ⁅D, J.product.product (J.traceZeroPart x)⁆ = J.product.product (J.traceZeroPart (D x))
    rw [J.derivation_commutator hD, hDx, J.traceZeroPart_of_trace_zero (J.derivation_trace hD x)]
  have hcentral : ⁅s D0, (1 : A)⁆ = 0 := by simp [Ring.lie_def]
  change ⁅s D0, J.representationCandidate hJ s x⁆ = _
  simp only [J.representationCandidate_apply, lie_add, lie_smul, hcentral, smul_zero, add_zero,
    ← s.map_lie, hcomm, unitCoefficient_apply, J.derivation_trace hD x, mul_zero, zero_smul]

/-- The frame identities are the remaining algebraic input after constructing
the normalized multiplication map from the Lie action. -/
theorem Frame.representationCandidate_preserves {n : ℕ} (F : J.Frame n) (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ A)
    (hdiag : ∀ i j, J.representationCandidate hJ s (F.atom i) *
      J.representationCandidate hJ s (F.atom j) =
      if i = j then J.representationCandidate hJ s (F.atom i) else 0) :
    J.PreservesJordanProduct (J.representationCandidate hJ s) := by
  classical
  let S (i j : Fin n) (z : E) : A :=
    s ⟨F.slotDerivation i j z, J.derivation_mem_reducedStructureLie
      (J.product.innerDerivation_product _ _)⟩
  apply Frame.preservesJordanProduct_of_covariance J F (J.representationCandidate hJ s) S
  · intro i j
    by_cases hij : i = j
    · subst j
      rw [(F.isAtom i).1, hdiag i i, ite_eq_left rfl]
      module
    simp only [F.orthogonal i j hij, map_zero, hdiag i j, hdiag j i, hij, Ne.symm hij,
      ite_false, add_zero, smul_zero]
  · intro i j z _ x
    exact J.representationCandidate_derivation_covariant hJ s
      (J.product.innerDerivation_product _ _) x

end FiniteMemory.Jordan.EuclideanJordanData
