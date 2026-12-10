/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section

namespace FiniteMemory

open Filter Module
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A bounded orbit in a closed cone has a fixed point with the same invariant readout.
The fixed point is a subsequence limit of the finite averages of the orbit. -/
theorem exists_cone_fixed_of_bounded_orbit (T : End ℝ E) (C : Submodule ℝ≥0 E)
    (hC : IsClosed (C : Set E)) (hT : Set.MapsTo T (C : Set E) C)
    (u : Module.Dual ℝ E) (hu : ∀ x, u (T x) = u x)
    {x : E} (hx : x ∈ C) {K : ℝ} (hK : ∀ n : ℕ, ‖(T ^ n) x‖ ≤ K) :
    ∃ y ∈ C, T y = y ∧ u y = u x := by
  let a (n : ℕ) := (((n + 1 : ℕ) : ℝ)⁻¹) • ∑ i ∈ Finset.range (n + 1), (T ^ i) x
  have hcoef (n : ℕ) : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hnorm (n : ℕ) : ‖a n‖ ≤ K := by
    dsimp only [a]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hcoef n))]
    calc
      _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), ‖(T ^ i) x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_pos.mpr (hcoef n)).le
      _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _i ∈ Finset.range (n + 1), K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hK _) (inv_pos.mpr (hcoef n)).le
      _ = K := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (hcoef n).ne', one_mul]
  have hpos (n : ℕ) : (T ^ n) x ∈ C := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hT ih
  have hac (n : ℕ) : a n ∈ C := C.smul_mem ⟨_, (inv_pos.mpr (hcoef n)).le⟩ (C.sum_mem fun i _ => hpos i)
  have hreadPow (n : ℕ) : u ((T ^ n) x) = u x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, hu, ih]
  have har (n : ℕ) : u (a n) = u x := by
    dsimp only [a]
    rw [map_smul, smul_eq_mul, map_sum]
    simp only [hreadPow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (hcoef n).ne', one_mul]
  have hres (n : ℕ) : T (a n) - a n = (((n + 1 : ℕ) : ℝ)⁻¹) • ((T ^ (n + 1)) x - x) := by
    dsimp only [a]
    rw [map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    simp only [← mul_apply_eq_comp, ← pow_succ']
    rw [Finset.sum_range_sub (fun i => (T ^ i) x), pow_zero, one_apply_eq_self]
  have hlim : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hresLim : Tendsto (fun n => T (a n) - a n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => (((n + 1 : ℕ) : ℝ)⁻¹) * (K + ‖x‖))
    · intro n
      rw [hres, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hcoef n))]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hK _) le_rfl))
        (inv_pos.mpr (hcoef n)).le
    · simpa only [zero_mul] using hlim.mul_const (K + ‖x‖)
  have hb (n : ℕ) : a n ∈ Metric.closedBall (0 : E) K := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm n
  obtain ⟨y, _, φ, hφ, hy⟩ := (isCompact_closedBall (0 : E) K).tendsto_subseq hb
  have hyc : y ∈ C := hC.mem_of_tendsto hy (.of_forall fun n => hac (φ n))
  have hr : Tendsto (fun n => T (a (φ n)) - a (φ n)) atTop (𝓝 (T y - y)) :=
    ((T.continuous_of_finiteDimensional.tendsto y).comp hy).sub hy
  have hf : T y = y := sub_eq_zero.mp (tendsto_nhds_unique hr (hresLim.comp hφ.tendsto_atTop))
  have huLim := (u.continuous_of_finiteDimensional.tendsto y).comp hy
  have he : Tendsto (fun _ : ℕ => u x) atTop (𝓝 (u y)) := by simpa only [Function.comp_def, har] using huLim
  exact ⟨y, hyc, hf, tendsto_nhds_unique he tendsto_const_nhds⟩

end FiniteMemory
