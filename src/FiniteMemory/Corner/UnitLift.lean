/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.NormBound

@[expose] public section

noncomputable section

namespace FiniteMemory.IntertwiningSemigroup

open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : QuotientDatum d V}

/-- The inverse of a lift of an invertible element on the idempotent range is the restriction of
another completely positive map. The two maps compose to the chosen idempotent on the ambient
matrix space. -/
theorem exists_sandwiched_unit_lift (P : IntertwiningSemigroup D) {U : MatrixMap d}
    (hU : U ∈ P.fiber) (hUU : U * U = U)
    (hRank : ∀ T ∈ P.fiber, endomorphismRank U ≤ endomorphismRank T)
    {g g' : V →L[ℝ] V} (hg : g * g' = 1) (hg' : g' * g = 1)
    {T T' : MatrixMap d} (hT : (T, g) ∈ P.members) (hT' : (T', g') ∈ P.members) :
    ∃ B : MatrixMap d, (U * T * U, g) ∈ P.members ∧ (B, g') ∈ P.members ∧
      U * B = B ∧ B * U = B ∧ (U * T * U) * B = U ∧ B * (U * T * U) = U := by
  let S := sandwich (P.fiber : Set (MatrixMap d)) U
  obtain ⟨_, _, hId, _, hInv⟩ := leastRank_sandwich_group P.fiber P.isCompact_fiber hU hUU hRank
  let X := U * T * U
  let Y := U * T' * U
  have hUM : (U, 1) ∈ P.members := hU
  have hX : (X, g) ∈ P.members := by
    simpa [X] using P.members.mul_mem (P.members.mul_mem hUM hT) hUM
  have hY : (Y, g') ∈ P.members := by
    simpa [Y] using P.members.mul_mem (P.members.mul_mem hUM hT') hUM
  have hGL : U * X = X := by simp [X, ← mul_assoc, hUU]
  have hGR : X * U = X := by simp [X, mul_assoc, hUU]
  have hHL : U * Y = Y := by simp [Y, ← mul_assoc, hUU]
  have hHR : Y * U = Y := by simp [Y, mul_assoc, hUU]
  have hXY : X * Y ∈ P.fiber := by
    change (X * Y, 1) ∈ P.members
    have h := P.members.mul_mem hX hY
    rwa [Prod.mk_mul_mk, hg] at h
  have hXYS : X * Y ∈ S := ⟨X * Y, hXY, by
    change U * (X * Y) * U = X * Y
    calc
      _ = (U * X) * (Y * U) := by simp [mul_assoc]
      _ = _ := by rw [hGL, hHR]⟩
  obtain ⟨Z, hZS, hXYZ, _⟩ := hInv (X * Y) hXYS
  have hZ : Z ∈ P.fiber := by
    obtain ⟨W, hW, rfl⟩ := hZS
    exact P.fiber.mul_mem (P.fiber.mul_mem hU hW) hU
  let B := Y * Z
  have hBM : (B, g') ∈ P.members := by
    have hZM : (Z, 1) ∈ P.members := hZ
    simpa [B] using P.members.mul_mem hY hZM
  have hBL : U * B = B := by rw [← mul_assoc, hHL]
  have hBR : B * U = B := by rw [mul_assoc, (hId Z hZS).2]
  have hXB : X * B = U := by rw [← mul_assoc, hXYZ]
  have hBX : B * X ∈ P.fiber := by
    change (B * X, 1) ∈ P.members
    have h := P.members.mul_mem hBM hX
    rwa [Prod.mk_mul_mk, hg'] at h
  have hBXS : B * X ∈ S := ⟨B * X, hBX, by
    change U * (B * X) * U = B * X
    calc
      _ = (U * B) * (X * U) := by simp [mul_assoc]
      _ = _ := by rw [hBL, hGR]⟩
  have hBXid : (B * X) * (B * X) = B * X := by
    calc
      (B * X) * (B * X) = B * (X * B) * X := by simp [mul_assoc]
      _ = B * X := by rw [hXB, hBR]
  obtain ⟨W, hWS, hBXW, _⟩ := hInv (B * X) hBXS
  have hBXU : B * X = U := by
    calc
      B * X = (B * X) * U := ((hId (B * X) hBXS).2).symm
      _ = (B * X) * ((B * X) * W) := by rw [hBXW]
      _ = U := by rw [← mul_assoc, hBXid, hBXW]
  exact ⟨B, hX, hBM, hBL, hBR, hXB, hBXU⟩

end FiniteMemory.IntertwiningSemigroup
