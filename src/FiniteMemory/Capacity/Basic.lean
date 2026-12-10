/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Jordan.TraceCone

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

/-- A common measurement identifies each normalized positive state with probability one. -/
structure PerfectlyDistinguishable (k : ℕ) where
  state : Fin k → E
  effect : Fin k → E
  state_mem : ∀ i, state i ∈ J.states
  effect_mem : ∀ i, effect i ∈ J.cone
  sum_effect : ∑ i, effect i = J.unit
  pairing : ∀ i j, J.traceForm (effect i) (state j) = if i = j then 1 else 0

theorem unit_sub_state_mem_cone {x : E} (hx : x ∈ J.states) : J.unit - x ∈ J.cone := by
  obtain ⟨F, a, he⟩ := J.spectral_resolution_at_rank x
  have hdiag : x = F.diagonal a := he
  have hpos : ∀ i, 0 ≤ a i := (Frame.diagonal_mem_cone_iff J F a).mp (hdiag ▸ hx.1)
  have hSum : ∑ i, a i = 1 := by
    have h := hx.2
    rw [he, map_sum] at h
    simpa only [map_smul, J.trace_atom (F.isAtom _), smul_eq_mul, mul_one] using h
  have heq : J.unit - x = F.diagonal (fun i => 1 - a i) := by
    rw [← F.sum_eq_unit, he, Frame.diagonal, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [sub_smul, one_smul]
  rw [heq, Frame.diagonal_mem_cone_iff]
  intro i
  apply sub_nonneg.mpr
  rw [← hSum]
  exact Finset.single_le_sum (fun i _ => hpos i) (Finset.mem_univ i)

theorem PerfectlyDistinguishable.card_le_rank {k : ℕ} (C : J.PerfectlyDistinguishable k) : k ≤ J.rank := by
  have hle (i : Fin k) : (1 : ℝ) ≤ J.trace (C.effect i) := by
    have h := J.traceForm_cone_nonnegative (C.effect_mem i) (J.unit_sub_state_mem_cone (C.state_mem i))
    change 0 ≤ J.traceBilinForm (C.effect i) (J.unit - C.state i) at h
    rw [map_sub, traceBilinForm_apply, traceBilinForm_apply, J.traceForm_unit, C.pairing] at h
    simpa using h
  have hsum : ∑ i, J.trace (C.effect i) = J.rank := by
    rw [← map_sum, C.sum_effect, J.trace_unit]
  have h : (∑ _ : Fin k, (1 : ℝ)) ≤ ∑ i, J.trace (C.effect i) := Finset.sum_le_sum (fun i _ => hle i)
  rw [hsum] at h
  exact_mod_cast (by simpa using h : (k : ℝ) ≤ (J.rank : ℝ))

theorem rank_is_attained : Nonempty (J.PerfectlyDistinguishable J.rank) := by
  obtain ⟨F⟩ := Classical.choose_spec J.exists_frame
  refine ⟨⟨F.atom, F.atom, fun i => ⟨?_, J.trace_atom (F.isAtom i)⟩, ?_, F.sum_eq_unit, ?_⟩⟩
  · exact ⟨F.atom i, (F.isAtom i).1.symm⟩
  · intro i
    exact ⟨F.atom i, (F.isAtom i).1.symm⟩
  · intro i j
    by_cases h : i = j
    · subst j
      simp [traceForm, (F.isAtom i).1, J.trace_atom (F.isAtom i)]
    · simp [h, traceForm, F.orthogonal i j h]

theorem rank_isGreatest_distinguishable : IsGreatest {k : ℕ | Nonempty (J.PerfectlyDistinguishable k)} J.rank :=
  ⟨J.rank_is_attained, fun _ ⟨C⟩ => C.card_le_rank⟩

def capacity : ℕ := sSup {k : ℕ | Nonempty (J.PerfectlyDistinguishable k)}

@[simp] theorem capacity_eq_rank : J.capacity = J.rank := J.rank_isGreatest_distinguishable.csSup_eq

end FiniteMemory.Jordan.EuclideanJordanData
