module

public import FiniteMemory.Jordan.FrameLie

/-! In a simple Euclidean Jordan algebra, the operator trace of left
multiplication is the dimension-to-rank multiple of the trace of the algebra. -/

@[expose] public section
noncomputable section

open AlbertSequential
open scoped BigOperators

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

theorem Frame.regularTrace_atom_eq {n : ℕ} (F : J.Frame n) (hJ : J.IsSimple) (i j : Fin n) :
    J.product.regularTrace (F.atom i) = J.product.regularTrace (F.atom j) := by
  by_cases h : i = j
  · subst j
    rfl
  obtain ⟨z, hz, hsq⟩ := F.exists_normalized_slot hJ h
  have htr := J.product.regularTrace_innerDerivation_zero (F.difference i j) z z
  change J.product.regularTrace (F.slotDerivation i j z z) = 0 at htr
  rw [F.slotDerivation_on_normalized_slot h hz hsq, Frame.difference, map_sub] at htr
  exact sub_eq_zero.mp htr

theorem Frame.size_pos_of_nonzero_unit {n : ℕ} (F : J.Frame n) (hJ : J.unit ≠ 0) : 0 < n := by
  by_contra! hn
  have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
  subst n
  exact hJ (by simpa using F.sum_eq_unit.symm)

theorem regularTrace_eq_rank_scaled_trace (hJ : J.IsSimple) (x : E) :
    J.product.regularTrace x = (Module.finrank ℝ E / (J.rank : ℝ)) * J.trace x := by
  obtain ⟨n, F, a, hx⟩ := J.spectral_resolution x
  let i : Fin n := ⟨0, Frame.size_pos_of_nonzero_unit J F hJ.1⟩
  have hn := J.frame_size_eq_rank F
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast (Frame.size_pos_of_nonzero_unit J F hJ.1).ne'
  let b := J.product.regularTrace (F.atom i)
  have ht (k) : J.product.regularTrace (F.atom k) = b := Frame.regularTrace_atom_eq J F hJ k i
  have hun := J.product.regularTrace_unit
  change J.product.regularTrace J.unit = _ at hun
  rw [← F.sum_eq_unit, map_sum] at hun
  simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hun
  have hb : b = Module.finrank ℝ E / (J.rank : ℝ) := by
    rw [← hn]
    apply (eq_div_iff hnz).mpr
    rw [mul_comm, hun]
  calc
    J.product.regularTrace x = ∑ k, a k * b := by
      rw [hx, map_sum]
      simp only [map_smul, smul_eq_mul, ht]
    _ = b * J.trace x := by
      rw [hx, map_sum, Finset.mul_sum]
      simp only [map_smul, J.trace_atom (F.isAtom _), smul_eq_mul, mul_one]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by rw [hb]

end FiniteMemory.Jordan.EuclideanJordanData
