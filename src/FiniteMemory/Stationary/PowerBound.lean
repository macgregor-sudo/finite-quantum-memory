/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Core.Word
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

namespace FiniteMemory.LinearModel

open Module
open scoped NNReal

variable {A : Type*} {p : WordLaw A} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : LinearModel p E)

/-- States on which every continuation has nonnegative readout. -/
def observationCone : Submodule ℝ≥0 E where
  carrier := {x | ∀ w, 0 ≤ L.readout (L.wordMap w x)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    intro w
    simpa only [map_add] using add_nonneg (hx w) (hy w)
  smul_mem' a x hx := by
    intro w
    change 0 ≤ L.readout (L.wordMap w ((a : ℝ) • x))
    rw [map_smul, map_smul, smul_eq_mul]
    exact mul_nonneg (show (0 : ℝ) ≤ (a : ℝ) from a.property) (hx w)

theorem readout_nonneg_of_mem_observationCone {x : E} (hx : x ∈ L.observationCone) :
    0 ≤ L.readout x := hx []

theorem reached_mem_observationCone (v : List A) : L.wordMap v L.start ∈ L.observationCone := by
  intro w
  rw [← L.wordMap_apply_append, L.eval]
  exact p.nonneg _

theorem letter_mem_observationCone (a : A) {x : E} (hx : x ∈ L.observationCone) :
    L.letter a x ∈ L.observationCone := fun w => hx (a :: w)

variable [FiniteDimensional ℝ E] in
theorem observationCone_isClosed : IsClosed (L.observationCone : Set E) := by
  have hset : (L.observationCone : Set E) = ⋂ w : List A,
      {x | 0 ≤ (L.readout.comp (L.wordMap w)) x} := by
    ext x
    change (∀ w, 0 ≤ L.readout (L.wordMap w x)) ↔ _
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, LinearMap.comp_apply]
  rw [hset]
  exact isClosed_iInter fun w => isClosed_le continuous_const (L.readout.comp (L.wordMap w)).continuous_of_finiteDimensional

variable [Fintype A]

def letterSum : End ℝ E := ∑ a, L.letter a

theorem letterSum_apply (x : E) : L.letterSum x = ∑ a, L.letter a x := by
  rw [letterSum, LinearMap.sum_apply]

theorem readout_letterSum (hn : L.Normalized) (x : E) : L.readout (L.letterSum x) = L.readout x := by
  rw [L.letterSum_apply, map_sum]
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply] using LinearMap.congr_fun hn x

theorem letterSum_mem_observationCone {x : E} (hx : x ∈ L.observationCone) :
    L.letterSum x ∈ L.observationCone := by
  rw [L.letterSum_apply]
  exact L.observationCone.sum_mem (fun a _ => L.letter_mem_observationCone a hx)

theorem readout_pos_of_mem_observationCone (hn : L.Normalized) (ho : L.observable = ⊤)
    {x : E} (hx : x ∈ L.observationCone) (h0 : x ≠ 0) : 0 < L.readout x := by
  refine (L.readout_nonneg_of_mem_observationCone hx).lt_of_ne ?_
  intro hz
  apply h0
  apply L.eq_of_observable ho
  intro v
  rw [map_zero, map_zero]
  clear h0
  induction v generalizing x with
  | nil => exact hz.symm
  | cons a w ih =>
    apply ih (L.letter_mem_observationCone a hx)
    symm
    have heq := L.readout_letterSum hn x
    rw [L.letterSum_apply, map_sum, ← hz] at heq
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      L.readout_nonneg_of_mem_observationCone (L.letter_mem_observationCone b hx))).mp heq a (Finset.mem_univ a)

variable [FiniteDimensional ℝ E]

theorem norm_le_readout_on_observationCone (hn : L.Normalized) (ho : L.observable = ⊤) :
    ∃ k > (0 : ℝ), ∀ x ∈ L.observationCone, ‖x‖ ≤ k * L.readout x := by
  let C : Set E := (L.observationCone : Set E) ∩ Metric.sphere 0 1
  have hunit (x : E) (hx : x ∈ L.observationCone) (hx0 : x ≠ 0) : ‖x‖⁻¹ • x ∈ C := by
    refine ⟨L.observationCone.smul_mem ⟨_, inv_nonneg.mpr (norm_nonneg x)⟩ hx, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  have hstart : L.start ≠ 0 := by
    intro h
    have hr := L.readout_start
    rw [h, map_zero] at hr
    norm_num at hr
  have hcompact : IsCompact C := (isCompact_sphere (0 : E) 1).inter_left L.observationCone_isClosed
  obtain ⟨y, hy, hmin⟩ := hcompact.exists_isMinOn ⟨_, hunit L.start (L.reached_mem_observationCone []) hstart⟩
    L.readout.continuous_of_finiteDimensional.continuousOn
  have hy0 : y ≠ 0 := by
    intro h
    have hs := hy.2
    rw [h, Metric.mem_sphere, dist_self] at hs
    norm_num at hs
  have hp := L.readout_pos_of_mem_observationCone hn ho hy.1 hy0
  refine ⟨(L.readout y)⁻¹, inv_pos.mpr hp, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  have h : L.readout y ≤ L.readout (‖x‖⁻¹ • x) := hmin (hunit x hx hx0)
  rw [map_smul, smul_eq_mul] at h
  have hh : L.readout y ≤ L.readout x / ‖x‖ := by simpa only [div_eq_mul_inv, mul_comm] using h
  rw [le_div_iff₀ (norm_pos_iff.mpr hx0)] at hh
  have h' := (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hh : ‖x‖ * L.readout y ≤ L.readout x)
  simpa only [div_eq_mul_inv, mul_comm] using h'

/-- Positivity, normalization and minimality bound all powers of the average letter sum. -/
theorem letterSum_powerBound (hn : L.Normalized) (hm : L.Minimal) :
    ∃ k : ℝ, ∀ n : ℕ, ‖End.toContinuousLinearMap (𝕜 := ℝ) E (L.letterSum ^ n)‖ ≤ k := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  apply banach_steinhaus
  intro x
  obtain ⟨k, _, hk⟩ := L.norm_le_readout_on_observationCone hn hm.2
  have haux (v : E) (hv : v ∈ L.observationCone) :
      ∀ n : ℕ, (L.letterSum ^ n) v ∈ L.observationCone ∧ L.readout ((L.letterSum ^ n) v) = L.readout v := by
    intro n
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact ⟨L.letterSum_mem_observationCone ih.1, (L.readout_letterSum hn _).trans ih.2⟩
  have hx : x ∈ L.reachable := by rw [hm.1]; exact Submodule.mem_top
  apply Submodule.span_induction (p := fun x _ =>
    ∃ k : ℝ, ∀ n : ℕ, ‖(L.letterSum ^ n) x‖ ≤ k) _ _ _ _ hx
  · rintro _ ⟨v, rfl⟩
    refine ⟨k * L.readout (L.wordMap v L.start), fun n => ?_⟩
    obtain ⟨hc, hread⟩ := haux _ (L.reached_mem_observationCone v) n
    simpa only [hread] using hk _ hc
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨kx, hx⟩ ⟨ky, hy⟩
    refine ⟨kx + ky, fun n => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hx n) (hy n))
  · rintro c x _ ⟨kx, hx⟩
    refine ⟨‖c‖ * kx, fun n => ?_⟩
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hx n) (norm_nonneg c)

end FiniteMemory.LinearModel
