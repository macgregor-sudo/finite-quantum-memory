module

public import FiniteMemory.Twelve.Defs

/-!
Octonion facts about the atom chart `atomChart` at `E₁₁` and the atoms `orthAtom u b`
orthogonal to it (steps 2 and 3 of the proof of Theorem 6.9):
`orthAtom u b` is an atom when `(u, b) ≠ 0`, and the trace product
`⟨orthAtom u b, atomChart z⟩ = |T_q z|² / ((|u|² + b²)(1 + |x|² + |y|²))`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve

open AlbertSequential

theorem octNormSq_scalar (r : ℝ) : octNormSq (octonionScalar r) = r ^ 2 := by
  rw [octonionScalar_eq_smul, ← octOne_eq_scalar, octNormSq_smul, octNormSq_one, mul_one]

theorem octDyad_smul (r : ℝ) (v : Fin 3 → Octonion) :
    octDyad (fun i => r • v i) = r ^ 2 • octDyad v := by
  have hsnd (A : Albert) : (r ^ 2 • A).2 = r ^ 2 • A.2 := rfl
  apply Prod.ext <;> funext i
  · change octNormSq (r • v i) = r ^ 2 * octNormSq (v i)
    exact octNormSq_smul r (v i)
  · rw [hsnd]
    fin_cases i <;>
      simp [octDyad, Pi.smul_apply, octonionConj_smul, octonionMul_smul_left,
        octonionMul_smul_right, smul_smul, pow_two]

theorem orthNorm_pos {u : Octonion} {b : ℝ} (h : u ≠ 0 ∨ b ≠ 0) :
    0 < octNormSq u + b ^ 2 := by
  rcases h with h | h
  · have : octNormSq u ≠ 0 := fun h0 => h ((octNormSq_eq_zero u).mp h0)
    have := lt_of_le_of_ne (octNormSq_nonneg u) (Ne.symm this)
    positivity
  · have := octNormSq_nonneg u
    positivity

theorem orthAtom_isAtom {u : Octonion} {b : ℝ} (h : u ≠ 0 ∨ b ≠ 0) :
    AlbertSequential.IsAtom (orthAtom u b) := by
  set N := octNormSq u + b ^ 2
  have hN : 0 < N := orthNorm_pos h
  set r := (Real.sqrt N)⁻¹
  have hr : r ^ 2 = N⁻¹ := by rw [inv_pow, Real.sq_sqrt hN.le]
  have hnorm : (0 : ℝ) ^ 2 + octNormSq (r • u) + octNormSq (octonionScalar (r * b)) = 1 := by
    rw [octNormSq_smul, octNormSq_scalar, mul_pow, hr]
    have h1 : N⁻¹ * N = 1 := inv_mul_cancel₀ hN.ne'
    calc _ = N⁻¹ * N := by simp only [N]; ring
      _ = 1 := h1
  have ha := octDyad_real0_isAtom 0 (r • u) (octonionScalar (r * b)) hnorm
  have hcol : (![octonionScalar 0, r • u, octonionScalar (r * b)] : Fin 3 → Octonion) =
      fun i => r • (![0, u, octonionScalar b] : Fin 3 → Octonion) i := by
    funext i
    fin_cases i
    · simp [octonionScalar_zero]
    · rfl
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      rw [octonionScalar_eq_smul (r * b), octonionScalar_eq_smul b, smul_smul]
  rw [hcol, octDyad_smul, hr] at ha
  exact ha

theorem tq_zero (u : Octonion) (b : ℝ) : Tq u b (0, 0) = 0 := by
  simp [Tq, octonionConj_zero, octonionMul_zero_left]

theorem tq_smul (u : Octonion) (b t : ℝ) (z : ChartSpace) :
    Tq u b (toOctPair (t • z)) = t • Tq u b (toOctPair z) := by
  change octonionMul (octonionConj (t • toOct z.1)) u + b • octonionConj (t • toOct z.2) = _
  rw [octonionConj_smul, octonionMul_smul_left, octonionConj_smul, smul_comm b t, ← smul_add]
  rfl

/-- The trace product of the chart atom with an orthogonal atom (paper, equation (6.4)). -/
theorem pairing_orthAtom_atomChart (u : Octonion) (b : ℝ) (z : ChartSpace) :
    tracePairing (orthAtom u b) (atomChart z) =
      octNormSq (Tq u b (toOctPair z)) /
        ((octNormSq u + b ^ 2) * (1 + octNormSq (toOct z.1) + octNormSq (toOct z.2))) := by
  unfold orthAtom atomChart
  rw [tracePairing_smul_left, tracePairing_smul_right, tracePairing_comm,
    FiniteMemory.Lift.dyad_pairing_eq_norm 1 b (toOct z.1) (toOct z.2) 0 u]
  rw [smul_zero, zero_add]
  unfold Tq toOctPair
  field_simp

end FiniteMemory.Twelve
