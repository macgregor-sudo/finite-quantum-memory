/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Capacity.Basic
public import FiniteMemory.Stationary.JordanGauge
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

noncomputable section

namespace FiniteMemory

theorem matrixTrace_eq_rank_of_idempotent {d : ℕ} {X : ComplexMatrix d}
    (hX : IsIdempotentElem X) : matrixTrace X = X.rank := by
  have hY : IsIdempotentElem X.toLin' := hX.map Matrix.toLinAlgEquiv'
  have h := ((LinearMap.isProj_range_iff_isIdempotentElem X.toLin').mpr hY).trace
  change LinearMap.trace ℂ (Fin d → ℂ) X.toLin' = _ at h
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d)), ← Matrix.toLin_eq_toLin',
    LinearMap.toMatrix_toLin] at h
  rw [X.rank_eq_finrank_range_toLin (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d)),
    matrixTrace, h, Matrix.toLin_eq_toLin', Complex.natCast_re]

namespace Jordan.EuclideanJordanData

open AlbertSequential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {J : EuclideanJordanData E} {d : ℕ}
  (ι : FaithfulHermitianJordanEmbedding J.product d)

/-- Every primitive projection has the same positive integral matrix rank. -/
theorem embedding_atom_rank (hJ : J.IsSimple) {c : E} (hc : J.IsAtom c) :
    ((ι.map c).rank : ℝ) = (d : ℝ) / J.rank := by
  have hi : IsIdempotentElem (ι.map c) := by rw [IsIdempotentElem, ← ι.map_square, hc.1]
  rw [← matrixTrace_eq_rank_of_idempotent hi, embedding_trace ι hJ, J.trace_atom hc, mul_one]

theorem embedding_atom_rank_pos (hJ : J.IsSimple) {c : E} (hc : J.IsAtom c) : 0 < (ι.map c).rank := by
  have h : 0 < ((ι.map c).rank : ℝ) := by
    rw [embedding_atom_rank ι hJ hc]
    exact div_pos (Nat.cast_pos.mpr (embedding_dim_pos ι hJ)) (Nat.cast_pos.mpr (rank_pos_of_simple hJ))
  exact_mod_cast h

theorem embedding_dim_eq_atom_rank_mul (hJ : J.IsSimple) {c : E} (hc : J.IsAtom c) :
    d = (ι.map c).rank * J.rank := by
  have hr : (J.rank : ℝ) ≠ 0 := (Nat.cast_pos.mpr (rank_pos_of_simple hJ)).ne'
  exact_mod_cast ((eq_div_iff hr).mp (embedding_atom_rank ι hJ hc)).symm

include ι in
theorem rank_dvd_embedding_dim (hJ : J.IsSimple) : J.rank ∣ d := by
  obtain ⟨F⟩ := Classical.choose_spec J.exists_frame
  let i : Fin J.rank := ⟨0, rank_pos_of_simple hJ⟩
  refine ⟨(ι.map (F.atom i)).rank, ?_⟩
  have h := embedding_atom_rank ι hJ (F.isAtom i)
  have hr : (J.rank : ℝ) ≠ 0 := (Nat.cast_pos.mpr (rank_pos_of_simple hJ)).ne'
  have hm := (eq_div_iff hr).mp h
  rw [mul_comm] at hm
  exact_mod_cast hm.symm

include ι in
theorem capacity_le_embedding_dim (hJ : J.IsSimple) : J.capacity ≤ d := by
  rw [J.capacity_eq_rank]
  exact Nat.le_of_dvd (embedding_dim_pos ι hJ) (rank_dvd_embedding_dim ι hJ)

end Jordan.EuclideanJordanData
end FiniteMemory
