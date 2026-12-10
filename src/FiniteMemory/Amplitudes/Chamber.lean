module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic

@[expose] public section

namespace FiniteMemory.Amplitudes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A supporting linear inequality tight at an interior Cartan element is an identity. -/
theorem eq_of_le_at_interior {C : Set E} {H : E} (hH : H ∈ interior C)
    {f g : E →ₗ[ℝ] ℝ} (h : ∀ x ∈ C, f x ≤ g x) (he : f H = g H) : f = g := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hH)
  have aux (x : E) : f x ≤ g x := by
    let t := r / (‖x‖ + 1)
    have hx : 0 < ‖x‖ + 1 := by positivity
    have ht : 0 < t := div_pos hr hx
    have hsmall : t * ‖x‖ < r := by
      have ha : t * (‖x‖ + 1) = r := div_mul_cancel₀ r hx.ne'
      nlinarith
    have hh := h (H + t • x) (hb (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht]; exact hsmall))
    simp only [map_add, map_smul, smul_eq_mul, he] at hh
    exact le_of_mul_le_mul_left (le_of_add_le_add_left hh) ht
  ext x
  exact le_antisymm (aux x) (by simpa using aux (-x))

/-- A single top quotient eigenvalue in the pair-sum spectrum selects a
weight label of the lifted action. Every label obeys the chamber upper bound. -/
theorem halfWeight_of_pairSum {ι : Type*} {C : Set E} {H : E}
    (hH : H ∈ interior C) (w : ι → E →ₗ[ℝ] ℝ) (topWeight : E →ₗ[ℝ] ℝ)
    (upper : ∀ i x, x ∈ C → 2 * w i x ≤ topWeight x)
    (pair : ∃ i j, w i H + w j H = topWeight H) :
    ∃ i, (2 : ℝ) • w i = topWeight := by
  obtain ⟨i, j, hij⟩ := pair
  refine ⟨i, eq_of_le_at_interior hH (f := (2 : ℝ) • w i) (upper i) ?_⟩
  change 2 * w i H = topWeight H
  have hi := upper i H (interior_subset hH)
  have hj := upper j H (interior_subset hH)
  linarith

end FiniteMemory.Amplitudes
