module

public import FiniteMemory.Jordan.SpectralRepresentation
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! For the Albert algebra with its diagonal frame, every representation satisfying the
half-weight bound sends each `H_a` to a nilpotent map. -/

@[expose] public section
noncomputable section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.Native

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Every `s(H_a)` is nilpotent for an action satisfying the
half-weight bound (`SpectralUpperBound`) of the
reduced structure Lie algebra of the Albert algebra on a finite-dimensional complex space. -/
theorem halfBounded_diagonal_isNilpotent (s : data.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (hs : standardFrame.SpectralUpperBound s) (a : Fin 3 → ℝ) (ha : ∑ i, a i = 0) :
    IsNilpotent (s (standardFrame.diagonalElement a ha)) := by
  set f := s (standardFrame.diagonalElement a ha)
  have hbot (μ : ℂ) (hμ : μ ≠ 0) : f.maxGenEigenspace μ = ⊥ := by
    by_contra h
    have h1 : f.HasUnifEigenvalue μ ⊤ := h
    have h2 : f.HasEigenvalue μ :=
      (End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (by simp)).mp h1
    exact no_boundedSpectralAction_of_attainment s hs a ha hμ h2
  have htop : f.maxGenEigenspace 0 = ⊤ := by
    rw [eq_top_iff, ← End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun μ => ?_
    by_cases hμ : μ = 0
    · rw [hμ]
    · rw [hbot μ hμ]
      exact bot_le
  apply ((LinearMap.charpoly_nilpotent_tfae f).out 3 1).mp
  intro m
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace f 0 m).mp (htop ▸ Submodule.mem_top)
  exact ⟨k, by simpa using hk⟩

end FiniteMemory.Jordan.Native
