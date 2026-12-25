/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Amplitudes.SplitReality
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.Lie.Submodule.Atom
public import TauCeti.LinearAlgebra.Eigenspace.BaseChange

@[expose] public section

namespace FiniteMemory.Tools

open Amplitudes LieAlgebra LieModule Matrix Module TauCeti
open scoped TensorProduct

private theorem hasEigenvalue_baseChange_complex_iff
    {V : Type*} [AddCommGroup V] [Module ℝ V] (T : End ℝ V) (t : ℝ) :
    End.HasEigenvalue (T.baseChange ℂ) (t : ℂ) ↔ T.HasEigenvalue t := by
  change End.eigenspace (T.baseChange ℂ) (algebraMap ℝ ℂ t) ≠ ⊥ ↔ End.eigenspace T t ≠ ⊥
  rw [End.eigenspace_baseChange_of_flat, ← Submodule.baseChange_bot ℂ,
    ne_eq, Submodule.baseChange_inj]

variable {L V : Type*} [LieRing L] [LieAlgebra ℝ L] [AddCommGroup V] [Module ℝ V]
  [LieRingModule L V] [LieModule ℝ L V] [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
  [IsKilling ℂ (ℂ ⊗[ℝ] L)] [LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] L) (ℂ ⊗[ℝ] V)]
  {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)} [H.IsCartanSubalgebra]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 650000 in
/-- On the compatible positive chamber, the restricted highest weight of the irreducible
complexified module is attained and bounds every real eigenvalue of the operator on `V`. -/
theorem highestRestriction_bounds_and_attains
    (base : (IsKilling.rootSystem H).Base) (ι : E →ₗ[ℝ] H) (a : E →ₗ[ℝ] L)
    (hι : ∀ e, (ι e : ℂ ⊗[ℝ] L) = 1 ⊗ₜ[ℝ] a e)
    {mu : Dual ℂ H} {v : ℂ ⊗[ℝ] V} (hv : IsHighestWeightVector base mu v)
    {e : E} (positive : ∀ j ∈ base.support, 0 ≤ (((IsKilling.rootSystem H).root j) (ι e)).re)
    (split : ∀ j ∈ base.support, (((IsKilling.rootSystem H).root j) (ι e)).im = 0) :
    let T := LieModule.toEnd ℝ L V (a e)
    T.HasEigenvalue (restrictedReal ι mu e) ∧
      ∀ t, T.HasEigenvalue t → t ≤ restrictedReal ι mu e := by
  let LC := ℂ ⊗[ℝ] L
  let VC := ℂ ⊗[ℝ] V
  let T := LieModule.toEnd ℝ L V (a e)
  let TC := LieModule.toEnd ℂ LC VC (ι e)
  have hTC : TC = T.baseChange ℂ := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z w
    change ⁅(ι e : LC), z ⊗ₜ[ℝ] w⁆ = T.baseChange ℂ (z ⊗ₜ[ℝ] w)
    rw [hι, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, LinearMap.baseChange_tmul]
    rfl
  have hmu : (mu (ι e)).im = 0 := by
    have h := weight_real_of_simpleRoots base (ι e) split hv.weight
    simpa only [IsHighestWeightVector.coe_weight] using h
  have hmuCast : ((restrictedReal ι mu e : ℝ) : ℂ) = mu (ι e) := by
    apply Complex.ext
    · rfl
    · exact hmu.symm
  refine ⟨?_, ?_⟩
  · apply (hasEigenvalue_baseChange_complex_iff T _).mp
    rw [← hTC, hmuCast]
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr (hv.lie_eq_smul (ι e)), hv.ne_zero⟩
  · intro t ht
    have htC := (hasEigenvalue_baseChange_complex_iff T t).mpr ht
    rw [← hTC] at htC
    obtain ⟨b, χ, _, hb⟩ := exists_cartanBasis (L := LC) (H := H) (M := VC) rfl
    have hdiag : Matrix.toLin b b (diagonal fun i => χ i (ι e)) = TC := by
      apply b.ext
      intro i
      simp [diagonal, TC, hb i]
    rw [← hdiag] at htC
    obtain ⟨i, hi⟩ := (hasEigenvalue_toLin_diagonal_iff _ b).mp htC
    have hspan := lieSpan_singleton_eq_top_of_ne_zero (R := ℂ) (L := LC) hv.ne_zero
    have hχ : genWeightSpace (ℂ ⊗[ℝ] V) ((χ i : Dual ℂ H) : H → ℂ) ≠ ⊥ := by
      intro h
      have hm : b i ∈ genWeightSpace (ℂ ⊗[ℝ] V) ((χ i : Dual ℂ H) : H → ℂ) :=
        mem_genWeightSpace_iff_forall_lie_eq_smul.mpr (hb i)
      rw [h] at hm
      exact b.ne_zero i ((LieSubmodule.mem_bot _).mp hm)
    have hc := sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
      hv hspan hχ
    obtain ⟨f, hf⟩ := (mem_posRootCone _ _).mp hc
    have hd := congrArg (fun m : Dual ℂ H => (m (ι e)).re) hf
    simp only [LinearMap.sub_apply, Complex.sub_re, LinearMap.sum_apply, LinearMap.smul_apply,
      Complex.re_sum, Complex.re_nsmul] at hd
    have hnon : 0 ≤ ∑ j ∈ base.support, f j • (((IsKilling.rootSystem H).root j) (ι e)).re :=
      Finset.sum_nonneg fun j hj => nsmul_nonneg (positive j hj) _
    change (mu (ι e)).re - (χ i (ι e)).re = _ at hd
    rw [hi, Complex.ofReal_re] at hd
    exact sub_nonneg.mp (hd.symm ▸ hnon)

end FiniteMemory.Tools
