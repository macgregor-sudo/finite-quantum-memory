module

public import FiniteMemory.Amplitudes.CartanBasis
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

@[expose] public section
noncomputable section
namespace FiniteMemory.Amplitudes
open LieAlgebra LieModule Module TauCeti Matrix
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
variable {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [FiniteDimensional ℂ V]

private theorem eval_eigenvalue_is_weight (x : H) (v : ℂ)
    (hv : (LieModule.toEnd ℂ L V x.val).HasEigenvalue v) :
    ∃ (χ : Weight ℂ H V), χ x = v := by
  obtain ⟨b,w,_,hb⟩ := exists_cartanBasis (M := V) (H := H) rfl
  let t (i) := w i x
  have ht : LieModule.toEnd ℂ L V x.val = Matrix.toLin b b (diagonal t) := by
    apply b.ext
    intro i
    exact (hb i x).trans (hasEigenvector_toLin_diagonal t i b).apply_eq_smul.symm
  rw [ht,hasEigenvalue_toLin_diagonal_iff] at hv
  obtain ⟨i,rfl⟩ := hv
  exact ⟨w i,rfl⟩

omit [FiniteDimensional ℂ V] in
theorem weight_le_highest_at_chamber (base : (IsKilling.rootSystem H).Base) (x : H)
    (positive : ∀ j ∈ base.support, 0 ≤ (((IsKilling.rootSystem H).root j) x).re)
    {μ χ : Dual ℂ H} {y : V} (hy : IsHighestWeightVector base μ y)
    (hgen : LieSubmodule.lieSpan ℂ L {y} = ⊤) (hW : genWeightSpace V (χ : H → ℂ) ≠ ⊥) :
    (χ x).re ≤ (μ x).re := by
  have hc := sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
    hy hgen (chi := χ) hW
  obtain ⟨f,hf⟩ := (mem_posRootCone _ _).mp hc
  have heq := congrArg (fun z : Dual ℂ H => (z x).re) hf
  simp only [LinearMap.sub_apply,Complex.sub_re,LinearMap.sum_apply,LinearMap.smul_apply,
    Complex.re_sum,Complex.re_nsmul] at heq
  have hsum : 0 ≤ ∑ j ∈ base.support, f j • (((IsKilling.rootSystem H).root j) x).re :=
    Finset.sum_nonneg fun j hj => nsmul_nonneg (positive j hj) _
  linarith

theorem eigenvalue_le_highest_at_chamber (base : (IsKilling.rootSystem H).Base) (x : H)
    (positive : ∀ j ∈ base.support, 0 ≤ (((IsKilling.rootSystem H).root j) x).re)
    {μ : Dual ℂ H} {y : V} (hy : IsHighestWeightVector base μ y)
    (hgen : LieSubmodule.lieSpan ℂ L {y} = ⊤) (v : ℂ)
    (hv : (LieModule.toEnd ℂ L V x.val).HasEigenvalue v) : v.re ≤ (μ x).re := by
  obtain ⟨χ,rfl⟩ := eval_eigenvalue_is_weight x v hv
  apply weight_le_highest_at_chamber base x positive (χ := (χ : Dual ℂ H)) hy hgen
  simpa using χ.genWeightSpace_ne_bot

theorem highest_bound_eigenvalue (base : (IsKilling.rootSystem H).Base) (x : H)
    (positive : ∀ j ∈ base.support, 0 ≤ (((IsKilling.rootSystem H).root j) x).re)
    (m : ℝ) (h : ∀ (N : LieSubmodule ℂ L V) [LieModule.IsIrreducible ℂ L N],
      ∀ (μ : Dual ℂ H) (z : N), IsHighestWeightVector base μ z → (μ x).re ≤ m)
    (v : ℂ) (hv : (LieModule.toEnd ℂ L V x.val).HasEigenvalue v) : v.re ≤ m := by
  obtain ⟨χ,rfl⟩ := eval_eigenvalue_is_weight x v hv
  obtain ⟨v,hvw,hv0⟩ := χ.exists_ne_zero
  obtain ⟨N,hN,z,hz,he⟩ := exists_irreducible_with_weight (χ : Dual ℂ H) v hv0
    (mem_genWeightSpace_iff_forall_lie_eq_smul.mp hvw)
  let := hN
  have hzW : z ∈ genWeightSpace N ((χ : Dual ℂ H) : H → ℂ) :=
    mem_genWeightSpace_iff_forall_lie_eq_smul.mpr he
  have hW : genWeightSpace N ((χ : Dual ℂ H) : H → ℂ) ≠ ⊥ :=
    fun he => hz (show z ∈ (⊥ : LieSubmodule ℂ H N) from he ▸ hzW)
  obtain ⟨μ,y,hy,hgen⟩ := exists_isHighestWeightVector_and_lieSpan_eq_top (M := N) base
  exact (weight_le_highest_at_chamber base x positive hy hgen hW).trans (h N μ y hy)

end FiniteMemory.Amplitudes
