module

public import FiniteMemory.Core.Pairing
public import FiniteCPHankelRank
public import NativeAtomSpanning
public import NativeSquareCone
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

noncomputable section

namespace FiniteMemory

open AlbertSequential
open scoped ComplexOrder

/-- A real linear slice of Hermitian matrices and a real projection whose psd image is C. -/
structure ProjectedHermitianLift {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Set E) (d : ℕ) where
  slice : Submodule ℝ (ComplexMatrix d)
  hermitian : ∀ X ∈ slice, X.IsHermitian
  projection : slice →ₗ[ℝ] E
  image_psd : projection '' {X : slice | (X : ComplexMatrix d).PosSemidef} = C

private theorem finrank_hermitian_slice_le {d : ℕ} (S : Submodule ℝ (ComplexMatrix d))
    (hS : ∀ X ∈ S, X.IsHermitian) : Module.finrank ℝ S ≤ d ^ 2 := by
  let co := (hermitianCoordinatesLinear d).comp S.subtype
  have hinj : Function.Injective co := by
    intro X Y h
    apply Subtype.ext
    change hermitianCoordinates (X : ComplexMatrix d) = hermitianCoordinates (Y : ComplexMatrix d) at h
    simpa only [matrixFromHermitianCoordinates_inverse _ (hS _ X.property),
      matrixFromHermitianCoordinates_inverse _ (hS _ Y.property)] using
      congrArg matrixFromHermitianCoordinates h
  calc
    Module.finrank ℝ S ≤ Module.finrank ℝ (HermitianCoordinates d) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    _ = d ^ 2 := by simp [HermitianCoordinates, Module.finrank_matrix, pow_two]

theorem ProjectedHermitianLift.finrank_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {d : ℕ} (P : ProjectedHermitianLift C d)
    (spanning : Submodule.span ℝ C = ⊤) : Module.finrank ℝ E ≤ d ^ 2 := by
  have hC : C ⊆ LinearMap.range P.projection := by
    intro x hx
    have hx' : x ∈ P.projection '' {X : P.slice | (X : ComplexMatrix d).PosSemidef} := by
      rw [P.image_psd]
      exact hx
    obtain ⟨X, _, hX⟩ := hx'
    exact ⟨X, hX⟩
  have hsurj : Function.Surjective P.projection := by
    apply LinearMap.range_eq_top.mp
    exact top_unique (spanning ▸ Submodule.span_le.mpr hC)
  exact (LinearMap.finrank_le_finrank_of_surjective hsurj).trans
    (finrank_hermitian_slice_le P.slice P.hermitian)

private theorem six_le_of_twentyseven_le_square {d : ℕ} (h : 27 ≤ d ^ 2) : 6 ≤ d := by
  by_contra! hlt
  have h5 : d ≤ 5 := by omega
  have hh := Nat.pow_le_pow_left h5 2
  omega

/-- Psd lifts of the Albert cone, and linear maps to Hermitian matrices whose value is psd exactly
on the cone, have size at least six. -/
theorem albert_lift_size_lower :
    (∀ {d : ℕ}, ProjectedHermitianLift {x : Albert | IsPositive x} d → 6 ≤ d) ∧
    (∀ {d : ℕ} (M : Albert →ₗ[ℝ] ComplexMatrix d), (∀ x, (M x).IsHermitian) →
      (∀ x, (M x).PosSemidef ↔ IsPositive x) → 6 ≤ d) := by
  constructor
  · intro d P
    have hspan : Submodule.span ℝ {x : Albert | IsPositive x} = ⊤ := by
      apply top_unique
      rw [← NativeAnalysis.native_span_atoms_eq_top]
      exact Submodule.span_mono fun x hx => NativeAnalysis.isPositive_idempotent x hx.1
    apply six_le_of_twentyseven_le_square
    simpa only [NativeAnalysis.native_finrank] using P.finrank_le hspan
  · intro d M hM hcone
    have hinj : Function.Injective M := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      apply NativeAnalysis.isPositive_and_negative_eq_zero
      · apply (hcone x).mp
        rw [hx]
        exact Matrix.PosSemidef.zero
      · apply (hcone (-x)).mp
        rw [map_neg, hx, neg_zero]
        exact Matrix.PosSemidef.zero
    have hr : ∀ X ∈ LinearMap.range M, X.IsHermitian := by
      rintro _ ⟨x, rfl⟩
      exact hM x
    have he := (LinearEquiv.ofInjective M hinj).finrank_eq
    apply six_le_of_twentyseven_le_square
    rw [← NativeAnalysis.native_finrank, he]
    exact finrank_hermitian_slice_le _ hr

end FiniteMemory
