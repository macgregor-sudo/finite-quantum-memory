/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import FiniteMemory.Tools.EndExponential

@[expose] public section

namespace FiniteMemory.Tools

open MeasureTheory Set TopologicalSpace

/-- The average of any nonzero vector in a closed convex invariant set is fixed by the
compact group and is nonzero when a linear functional is strictly positive on the
nonzero elements of the set. -/
theorem exists_fixed_mem_of_compact_group
    {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (ρ : K →* (Module.End ℝ V)ˣ)
    (hρ : @Continuous K _ _ (endUnitTopology (V := V)) ρ)
    {C : Set V} (hCconv : Convex ℝ C) (hCclosed : IsClosed C)
    (hC : ∀ k : K, MapsTo (ρ k : Module.End ℝ V) C C)
    (u : V →ₗ[ℝ] ℝ) (hu : ∀ x ∈ C, x ≠ 0 → 0 < u x)
    {x : V} (hx : x ∈ C) (hx₀ : x ≠ 0) :
    ∃ y ∈ C, y ≠ 0 ∧ ∀ k : K, (ρ k : Module.End ℝ V) y = y := by
  borelize K
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let L : PositiveCompacts K := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure L
  have hμ : μ univ = 1 := Measure.haarMeasure_self (K₀ := L)
  let : IsProbabilityMeasure μ := ⟨hμ⟩
  let : TopologicalSpace (Module.End ℝ V)ˣ := endUnitTopology
  let f (k : K) := (ρ k : Module.End ℝ V) x
  have hf : Continuous f := (continuous_apply_endUnit x).comp hρ
  have hfi : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let y := ∫ k, f k ∂μ
  refine ⟨y, hCconv.integral_mem hCclosed (Filter.Eventually.of_forall fun k => hC k hx) hfi,
    ?_, ?_⟩
  · let ℓ := u.toContinuousLinearMap
    have hpos (k : K) : 0 < ℓ (f k) := by
      apply hu _ (hC k hx)
      intro h
      apply hx₀
      have hinv := congrArg (fun z => (↑((ρ k)⁻¹) : Module.End ℝ V) z) h
      rw [map_zero] at hinv
      change ((↑((ρ k)⁻¹) * ↑(ρ k)) : Module.End ℝ V) x = 0 at hinv
      simpa only [Units.inv_mul, one_apply_eq_self] using hinv
    have hint : 0 < ℓ y := by
      change 0 < ℓ (∫ k, f k ∂μ)
      rw [← ℓ.integral_comp_comm hfi,
        integral_pos_iff_support_of_nonneg (fun k => (hpos k).le) (ℓ.integrable_comp hfi)]
      have hs : Function.support (fun k => ℓ (f k)) = univ := by
        ext k
        simp [(hpos k).ne']
      simp [hs, hμ]
    intro hy
    rw [hy, map_zero] at hint
    exact (lt_irrefl 0) hint
  · intro k
    let A := Module.End.toContinuousLinearMap (𝕜 := ℝ) V (ρ k : Module.End ℝ V)
    change A (∫ j, f j ∂μ) = ∫ j, f j ∂μ
    rw [← A.integral_comp_comm hfi]
    calc
      (∫ j, A (f j) ∂μ) = ∫ j, f (k * j) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun j => by
          change (ρ k : Module.End ℝ V) ((ρ j : Module.End ℝ V) x) =
            (ρ (k * j) : Module.End ℝ V) x
          rw [map_mul, Units.val_mul, mul_apply_eq_comp]
      _ = _ := integral_mul_left_eq_self f k

end FiniteMemory.Tools
