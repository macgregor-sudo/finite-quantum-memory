/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.Support
public import FiniteMemory.Stationary.Gauge

@[expose] public section

noncomputable section

namespace FiniteMemory.CPRealization

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A : Type*} [Fintype A] {p : WordLaw A} {d D : ℕ}

/-- A normalized stationary CP realization extends to every larger finite dimension by
uniformly assigning the complementary projection to the letters. -/
theorem exists_normalized_stationary_padding (Q : CPRealization p d) (hQ : Q.Normalized)
    (hS : Q.Stationary) (hd : d ≤ D) :
    ∃ R : CPRealization p D, R.Normalized ∧ R.Stationary := by
  classical
  have hA : Nonempty A := by
    by_contra hn
    let : IsEmpty A := not_nonempty_iff.mp hn
    have h := hQ Q.start Q.start_psd.isHermitian
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_apply, Q.start_trace] at h
    norm_num [matrixTrace] at h
  let : Nonempty A := hA
  let c : ℝ := (Fintype.card A : ℝ)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hc_sum : (Fintype.card A : ℝ) * c = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let V := coordinateIsometry (Fin.castLEEmb hd)
  have hV : V.conjTranspose * V = 1 := coordinateIsometry_mul _
  let H : ComplexMatrix D := V * V.conjTranspose
  let P : ComplexMatrix D := 1 - H
  have hPstar : P.conjTranspose = P := by simp [P, H, Matrix.conjTranspose_mul]
  have hHidem : H * H = H := by
    change (V * V.conjTranspose) * (V * V.conjTranspose) = _
    calc
      _ = V * (V.conjTranspose * V) * V.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = H := by rw [hV, Matrix.mul_one]
  have hPidem : P * P = P := by
    calc
      _ = 1 - H - H + H * H := by dsimp only [P]; noncomm_ring
      _ = _ := by rw [hHidem, sub_add_cancel]
  have hPV : P * V = 0 := by
    change (1 - V * V.conjTranspose) * V = 0
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
  let lift := matrixCongruence V
  let cut := matrixCongruence V.conjTranspose
  let extra := matrixCongruence P
  let T (a : A) : MatrixMap D := lift.comp ((Q.letter a).comp cut) + c • extra
  have hT (a : A) : IsCP (T a) := by
    have hQa : RectAmplifiesPositive (Q.letter a) := Q.letter_cp a
    have h₁ : IsCP (lift.comp ((Q.letter a).comp cut)) :=
      (matrixCongruence_amplifiesPositive V).comp (hQa.comp (matrixCongruence_amplifiesPositive _))
    have h₂ : IsCP (c • extra) := (show IsCP extra from matrixCongruence_amplifiesPositive _).smul hc
    exact h₁.add h₂
  have hCov (a : A) (x : ComplexMatrix d) : T a (lift x) = lift (Q.letter a x) := by
    have hzero : extra (lift x) = 0 := by
      change matrixCongruence P (matrixCongruence V x) = 0
      rw [← matrixCongruence_mul, hPV, matrixCongruence_apply, Matrix.zero_mul, Matrix.zero_mul]
    change lift (Q.letter a (cut (lift x))) + c • extra (lift x) = lift (Q.letter a x)
    rw [matrixCongruence_left_inverse V hV x, hzero, smul_zero, add_zero]
  have hWord (w : List A) (x : ComplexMatrix d) :
      FiniteMemory.wordMap T w (lift x) = lift (FiniteMemory.wordMap Q.letter w x) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
      change FiniteMemory.wordMap T w (T a (lift x)) = lift (FiniteMemory.wordMap Q.letter w (Q.letter a x))
      rw [hCov, ih]
  let R : CPRealization p D := {
    start := lift Q.start
    start_psd := Q.start_psd.mul_mul_conjTranspose_same V
    start_trace := (matrixCongruence_trace V hV Q.start).trans Q.start_trace
    letter := T
    letter_cp := hT
    realizes := fun w => by rw [hWord, matrixCongruence_trace V hV, Q.realizes] }
  have htrace (X : ComplexMatrix D) : matrixTrace (cut X) + matrixTrace (extra X) = matrixTrace X := by
    have h₁ : matrixTrace (cut X) = matrixTrace (H * X) := by
      change ((V.conjTranspose * X * V.conjTranspose.conjTranspose).trace).re = _
      rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      rfl
    have h₂ : matrixTrace (extra X) = matrixTrace (P * X) := by
      change ((P * X * P.conjTranspose).trace).re = _
      rw [hPstar, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPidem]
      rfl
    rw [h₁, h₂]
    change matrixTraceLinear D (H * X) + matrixTraceLinear D (P * X) = matrixTraceLinear D X
    have hHP : H + P = 1 := by dsimp only [P]; abel
    rw [← map_add, ← add_mul, hHP, Matrix.one_mul]
  have hn : R.Normalized := by
    intro X hX
    have hcut : (cut X).IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose V.conjTranspose hX
    have hnorm := hQ (cut X) hcut
    change matrixTraceLinear d ((∑ a, Q.letter a) (cut X)) = matrixTraceLinear d (cut X) at hnorm
    rw [sum_apply, map_sum] at hnorm
    have htraceA (a : A) : matrixTraceLinear D (T a X) =
        matrixTraceLinear d (Q.letter a (cut X)) + c * matrixTraceLinear D (extra X) := by
      change matrixTraceLinear D (lift (Q.letter a (cut X)) + c • extra X) = _
      rw [map_add, map_smul, smul_eq_mul, matrixTraceLinear_apply, matrixTraceLinear_apply,
        matrixCongruence_trace V hV]
      rw [matrixTraceLinear_apply]
    change matrixTraceLinear D ((∑ a, T a) X) = matrixTraceLinear D X
    rw [sum_apply, map_sum, Finset.sum_congr rfl (fun a _ => htraceA a), Finset.sum_add_distrib, hnorm,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hc_sum, one_mul]
    exact htrace X
  have hs : R.Stationary := by
    change (∑ a, T a (lift Q.start)) = lift Q.start
    change (∑ a, Q.letter a Q.start) = Q.start at hS
    simp only [hCov, ← map_sum, hS]
  exact ⟨R, hn, hs⟩

end FiniteMemory.CPRealization
