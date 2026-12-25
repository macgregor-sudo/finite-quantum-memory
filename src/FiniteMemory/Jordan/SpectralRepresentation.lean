module

public import FiniteMemory.Jordan.SpectralProjectors
public import FiniteMemory.Jordan.NativeRepresentation

/-! Restricting an action that satisfies the half-weight bound to its invariant nonzero-weight
submodule produces a unital Jordan representation. -/

@[expose] public section
noncomputable section

open Module
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def nonzeroWeightAction (hJ : J.IsSimple) (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (hs : F.SpectralUpperBound s) : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ (F.nonzeroWeightSubmodule s) where
  toFun Z := (s Z).restrict (F.mapsTo_nonzeroWeightSubmodule hJ s hs Z)
  map_add' X Y := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change s (X + Y) v.val = s X v.val + s Y v.val
    rw [map_add, LinearMap.add_apply]
  map_smul' r X := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change s (r • X) v.val = r • s X v.val
    rw [map_smul, LinearMap.smul_apply]
  map_lie' {X Y} := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change s ⁅X, Y⁆ v.val = (s X * s Y - s Y * s X) v.val
    rw [s.map_lie, Ring.lie_def]

theorem representationCandidate_nonzeroWeight_apply (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hs : F.SpectralUpperBound s)
    (x : E) (v : F.nonzeroWeightSubmodule s) :
    (J.representationCandidate hJ (F.nonzeroWeightAction hJ s hs) x v).val =
      J.representationCandidate hJ s x v.val := rfl

theorem boundedSpectralAction_preservesJordanProduct (hn : 0 < n) (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hs : F.SpectralUpperBound s) :
    J.PreservesJordanProduct (J.representationCandidate hJ (F.nonzeroWeightAction hJ s hs)) := by
  apply EuclideanJordanData.Frame.representationCandidate_preserves J F hJ
  intro i j
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have hv := F.projectors_mul_on_nonzeroWeightSubmodule hn hJ s hs i j v.val v.property
  by_cases hij : i = j
  · simpa only [mul_apply_eq_comp, F.representationCandidate_nonzeroWeight_apply, hij, ite_true]
      using hv
  · simpa only [mul_apply_eq_comp, F.representationCandidate_nonzeroWeight_apply, hij, ite_false,
      LinearMap.zero_apply, Submodule.coe_zero] using hv

theorem boundedSpectralAction_injective_of_attainment (hn : 0 < n) (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hs : F.SpectralUpperBound s)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) {μ : ℂ} (hμ : μ ≠ 0)
    (he : (s (F.diagonalElement a ha)).HasEigenvalue μ) :
    Function.Injective (J.representationCandidate hJ (F.nonzeroWeightAction hJ s hs)) := by
  have hN := F.nonzeroWeightSubmodule_ne_bot_of_attained s a ha ⟨0, hn⟩ hμ he
  let : Nontrivial (F.nonzeroWeightSubmodule s) := Submodule.nontrivial_iff_ne_bot.mpr hN
  exact J.injective_of_preservesJordanProduct hJ
    (F.boundedSpectralAction_preservesJordanProduct hn hJ s hs)
    (J.representationCandidate_unit hJ (F.nonzeroWeightAction hJ s hs))

end FiniteMemory.Jordan.EuclideanJordanData.Frame

namespace FiniteMemory.Jordan.Native

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A bound on every real traceless element `H_a` and one attained nonzero
diagonal eigenvalue exclude an action of the reduced structure Lie algebra of the Albert algebra. -/
theorem no_boundedSpectralAction_of_attainment (s : data.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (hs : standardFrame.SpectralUpperBound s) (a : Fin 3 → ℝ) (ha : ∑ i, a i = 0)
    {μ : ℂ} (hμ : μ ≠ 0) (he : (s (standardFrame.diagonalElement a ha)).HasEigenvalue μ) : False := by
  have hN := standardFrame.nonzeroWeightSubmodule_ne_bot_of_attained s a ha 0 hμ he
  let : Nontrivial (standardFrame.nonzeroWeightSubmodule s) := Submodule.nontrivial_iff_ne_bot.mpr hN
  exact no_unital_jordanHom _
    (standardFrame.boundedSpectralAction_preservesJordanProduct (by decide) isSimple s hs)
    (data.representationCandidate_unit isSimple (standardFrame.nonzeroWeightAction isSimple s hs))

end FiniteMemory.Jordan.Native
