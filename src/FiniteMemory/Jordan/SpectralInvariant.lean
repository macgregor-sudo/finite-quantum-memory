module

public import FiniteMemory.Jordan.SpectralFrame

/-! The sum of the ranges of the operators `s(H_a)` with `a = e_i - e_j` is invariant under
the full reduced structure Lie algebra. The zero-weight space need not be chosen. -/

@[expose] public section
noncomputable section

open AlbertSequential Module
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

local notation "L" => J.product.product

theorem diagonalElement_eq_sum_difference (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (p : Fin n) :
    F.diagonalElement a ha = ∑ i, a i • F.differenceElement i p := by
  apply Subtype.ext
  change (2 : ℝ) • L (F.diagonal a) =
    J.reducedStructureLie.toSubmodule.subtype (∑ i, a i • F.differenceElement i p)
  rw [map_sum]
  simp only [map_smul]
  change (2 : ℝ) • L (F.diagonal a) = ∑ i, a i • ((2 : ℝ) • L (F.difference i p))
  simp_rw [smul_comm (a _) (2 : ℝ)]
  rw [← Finset.smul_sum]
  simp only [← map_smul, ← map_sum]
  have hdiag : (∑ i, a i • F.difference i p) = F.diagonal a := by
    simp only [difference, smul_sub, Finset.sum_sub_distrib, diagonal]
    rw [← Finset.sum_smul, ha, zero_smul, sub_zero]
  rw [hdiag]

def nonzeroWeightSubmodule (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) : Submodule ℂ V :=
  ⨆ ij : Fin n × Fin n, (s (F.differenceElement ij.1 ij.2)).range

omit [FiniteDimensional ℂ V] in
theorem differenceAction_mem_nonzeroWeightSubmodule (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (i j : Fin n) (v : V) : s (F.differenceElement i j) v ∈ F.nonzeroWeightSubmodule s :=
  (le_iSup (fun ij : Fin n × Fin n => (s (F.differenceElement ij.1 ij.2)).range) (i, j))
    ⟨v, rfl⟩

omit [FiniteDimensional ℂ V] in
theorem diagonalAction_mem_nonzeroWeightSubmodule (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (p : Fin n) (v : V) :
    s (F.diagonalElement a ha) v ∈ F.nonzeroWeightSubmodule s := by
  rw [F.diagonalElement_eq_sum_difference a ha p, map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact (F.nonzeroWeightSubmodule s).sum_mem fun i _ =>
    (F.nonzeroWeightSubmodule s).smul_mem (a i : ℂ)
      (F.differenceAction_mem_nonzeroWeightSubmodule s i p v)

theorem raiseAction_mem_nonzeroWeightSubmodule (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hs : F.SpectralUpperBound s)
    {i j : Fin n} (hij : i ≠ j) {z : E} (hz : z ∈ F.slot i j) (v : V) :
    s (F.raiseElement hz) v ∈ F.nonzeroWeightSubmodule s := by
  let H := s (F.differenceElement i j)
  let T := s (F.raiseElement hz)
  have hshift : H * T - T * H = (2 : ℂ) • T := by
    change ⁅s (F.differenceElement i j), s (F.raiseElement hz)⁆ = (2 : ℝ) • s (F.raiseElement hz)
    rw [← s.map_lie, F.differenceElement_lie_raise hij hz, map_smul]
  have h := slotShift_range_le (F.differenceElement_cube hJ s hs i j)
    (a := 2) (Or.inl rfl) (show H * T = T * H + (2 : ℂ) • T by rw [← hshift]; abel)
  obtain ⟨w, hw⟩ := h (show T v ∈ T.range from ⟨v, rfl⟩)
  rw [← hw]
  exact F.differenceAction_mem_nonzeroWeightSubmodule s i j w

theorem centeredAction_mem_nonzeroWeightSubmodule (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hs : F.SpectralUpperBound s) (x : E) (v : V) :
    s (J.centeredMultiplication hJ x) v ∈ F.nonzeroWeightSubmodule s := by
  let A := ((LinearMap.applyₗ (R := ℂ) v).restrictScalars ℝ).comp
    (s.toLinearMap.comp (J.centeredMultiplication hJ))
  let N := F.nonzeroWeightSubmodule s
  let K := (N.restrictScalars ℝ).comap A
  have hspan : (⊤ : Submodule ℝ E) ≤ K := by
    rw [← J.product.framePeirce_spanning F.atom F.isAtom F.orthogonal F.sum_eq_unit J.associative_inner]
    refine sup_le (iSup_le ?_) (iSup_le ?_)
    · intro i
      apply Submodule.span_le.mpr
      rintro _ rfl
      change s (J.centeredMultiplication hJ (F.atom i)) v ∈ N
      let a (j : Fin n) : ℝ := (if j = i then 1 else 0) - J.unitCoefficient (F.atom i)
      have hd : F.diagonal a = J.traceZeroPart (F.atom i) := by
        simp only [a, diagonal, J.traceZeroPart_apply, sub_smul, Finset.sum_sub_distrib,
          ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          ← Finset.smul_sum, F.sum_eq_unit]
      have ha : ∑ j, a j = 0 := by
        rw [← F.trace_diagonal, hd, J.trace_traceZeroPart hJ]
      have hcenter : J.centeredMultiplication hJ (F.atom i) =
          (1 / 2 : ℝ) • F.diagonalElement a ha := by
        apply Subtype.ext
        change L (J.traceZeroPart (F.atom i)) = (1 / 2 : ℝ) • ((2 : ℝ) • L (F.diagonal a))
        rw [hd]
        module
      rw [hcenter, map_smul, LinearMap.smul_apply]
      exact (N.restrictScalars ℝ).smul_mem (1 / 2 : ℝ)
        (F.diagonalAction_mem_nonzeroWeightSubmodule s a ha i v)
    · intro ij z hz
      change s (J.centeredMultiplication hJ z) v ∈ N
      have hz' : z ∈ F.slot ij.val.2 ij.val.1 := F.slot_comm _ _ ▸ hz
      have he : J.centeredMultiplication hJ z =
          (1 / 2 : ℝ) • (F.raiseElement hz + F.raiseElement hz') := by
        apply Subtype.ext
        change L (J.traceZeroPart z) = (1 / 2 : ℝ) •
          (F.raise ij.val.1 ij.val.2 z + F.raise ij.val.2 ij.val.1 z)
        rw [J.traceZeroPart_of_trace_zero (F.trace_slot hz), F.raise_reverse ij.val.1 ij.val.2 z]
        unfold raise
        module
      rw [he, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply]
      exact (N.restrictScalars ℝ).smul_mem (1 / 2 : ℝ) (N.add_mem
        (F.raiseAction_mem_nonzeroWeightSubmodule hJ s hs ij.property.ne hz v)
        (F.raiseAction_mem_nonzeroWeightSubmodule hJ s hs ij.property.ne.symm hz' v))
  exact hspan Submodule.mem_top

theorem mapsTo_nonzeroWeightSubmodule (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hs : F.SpectralUpperBound s)
    (Z : J.reducedStructureLie) :
    Set.MapsTo (s Z) (F.nonzeroWeightSubmodule s) (F.nonzeroWeightSubmodule s) := by
  let N := F.nonzeroWeightSubmodule s
  obtain ⟨D, x, hD, hx, hZ⟩ := J.mem_reducedStructureLie.mp Z.property
  let D0 : J.reducedStructureLie := ⟨D, J.derivation_mem_reducedStructureLie hD⟩
  have hEq : Z = D0 + J.centeredMultiplication hJ x := by
    apply Subtype.ext
    change Z.val = D + L (J.traceZeroPart x)
    rw [J.traceZeroPart_of_trace_zero hx, hZ]
  have hDinv : N ≤ N.comap (s D0) := by
    apply iSup_le
    rintro ij _ ⟨v, rfl⟩
    let H := F.differenceElement ij.1 ij.2
    have hcomm : ⁅D0, H⁆ = J.centeredMultiplication hJ ((2 : ℝ) • D (F.difference ij.1 ij.2)) := by
      apply Subtype.ext
      change ⁅D, (2 : ℝ) • L (F.difference ij.1 ij.2)⁆ =
        L (J.traceZeroPart ((2 : ℝ) • D (F.difference ij.1 ij.2)))
      have htr : J.trace ((2 : ℝ) • D (F.difference ij.1 ij.2)) = 0 := by
        rw [map_smul, J.derivation_trace hD, smul_zero]
      rw [lie_smul, J.derivation_commutator hD, J.traceZeroPart_of_trace_zero htr, map_smul]
    have hprod : s D0 * s H = s H * s D0 + s ⁅D0, H⁆ := by
      rw [s.map_lie, Ring.lie_def]
      abel
    change s D0 (s H v) ∈ N
    rw [← mul_apply_eq_comp, hprod, LinearMap.add_apply, mul_apply_eq_comp, hcomm]
    exact N.add_mem (F.differenceAction_mem_nonzeroWeightSubmodule s ij.1 ij.2 _)
      (F.centeredAction_mem_nonzeroWeightSubmodule hJ s hs _ v)
  intro v hv
  rw [hEq, map_add, LinearMap.add_apply]
  exact N.add_mem (hDinv hv) (F.centeredAction_mem_nonzeroWeightSubmodule hJ s hs x v)

omit [FiniteDimensional ℂ V] in
theorem nonzeroWeightSubmodule_ne_bot_of_attained (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (p : Fin n) {μ : ℂ} (hμ : μ ≠ 0)
    (he : (s (F.diagonalElement a ha)).HasEigenvalue μ) : F.nonzeroWeightSubmodule s ≠ ⊥ := by
  obtain ⟨v, h, hv0⟩ := ((s (F.diagonalElement a ha)).eigenspace μ).ne_bot_iff.mp he
  have hm := F.diagonalAction_mem_nonzeroWeightSubmodule s a ha p v
  rw [End.mem_eigenspace_iff.mp h] at hm
  have hv : v ∈ F.nonzeroWeightSubmodule s := by
    simpa only [smul_smul, inv_mul_cancel₀ hμ, one_smul] using
      (F.nonzeroWeightSubmodule s).smul_mem μ⁻¹ hm
  intro hbot
  rw [hbot, Submodule.mem_bot] at hv
  exact hv0 hv

end FiniteMemory.Jordan.EuclideanJordanData.Frame
