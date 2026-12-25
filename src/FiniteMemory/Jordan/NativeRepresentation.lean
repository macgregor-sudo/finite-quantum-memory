module

public import FiniteMemory.Jordan.NativeSlots
public import FiniteMemory.Jordan.RepresentationCandidate
public import AlbertExceptionality

/-! The associated map of a Lie algebra homomorphism, on the Albert algebra with its trace inner
product, can be tested against Albert's theorem as proved in the `albert-sequential-measurements`
dependency on that dependency's own Albert coordinates. -/

@[expose] public section
noncomputable section

open AlbertSequential

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.Native

variable {A : Type*} [Ring A] [Algebra ℝ A]

theorem jordanHom_eq_zero (φ : Glennie.Albert →ₗ[ℝ] A)
    (hφ : data.PreservesJordanProduct φ) : φ = 0 := by
  let raw := φ.comp coordinateEquiv.toLinearMap
  have hraw : AlbertSequential.IsJordanHom raw := by
    intro x y
    change φ (coordinateEquiv (jordanMul x y)) =
      (1 / 2 : ℝ) • (φ (coordinateEquiv x) * φ (coordinateEquiv y) +
        φ (coordinateEquiv y) * φ (coordinateEquiv x))
    rw [map_product, hφ]
  have hz := AlbertSequential.albertJordanHom_eq_zero A raw hraw
  ext x
  have h := LinearMap.congr_fun hz (coordinateEquiv.symm x)
  simpa only [raw, LinearMap.comp_apply, LinearEquiv.coe_coe,
    coordinateEquiv.apply_symm_apply, LinearMap.zero_apply] using h

theorem no_unital_jordanHom [Nontrivial A] (φ : Glennie.Albert →ₗ[ℝ] A)
    (hφ : data.PreservesJordanProduct φ) (hu : φ data.unit = 1) : False := by
  rw [jordanHom_eq_zero φ hφ, LinearMap.zero_apply] at hu
  exact zero_ne_one hu

theorem no_lieAction_with_frame_projections [Nontrivial A]
    (s : data.reducedStructureLie →ₗ⁅ℝ⁆ A)
    (hdiag : ∀ i j, data.representationCandidate isSimple s (standardFrame.atom i) *
      data.representationCandidate isSimple s (standardFrame.atom j) =
      if i = j then data.representationCandidate isSimple s (standardFrame.atom i) else 0) : False :=
  no_unital_jordanHom _
    (EuclideanJordanData.Frame.representationCandidate_preserves data standardFrame isSimple s hdiag)
    (data.representationCandidate_unit isSimple s)

end FiniteMemory.Jordan.Native
