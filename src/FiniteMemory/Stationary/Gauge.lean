/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.Compression
public import ComplexPositiveFactor

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A : Type*} [Fintype A] {p : WordLaw A} {d : ℕ}

def CPRealization.Stationary (C : CPRealization p d) : Prop := (∑ a, C.letter a C.start) = C.start

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Matrix representatives of the primal start, letter actions and positive dual fixed point. -/
structure CongruenceDatum (L : LinearModel p V) (d : ℕ) where
  embed : V →ₗ[ℝ] ComplexMatrix d
  start_pos : (embed L.start).PosSemidef
  dual : ComplexMatrix d
  dual_pos : dual.PosDef
  dual_eval : ∀ x, matrixTrace (dual * embed x) = L.readout x
  scale : A → ℝ
  scale_nonneg : ∀ a, 0 ≤ scale a
  amplitude : A → ComplexMatrix d
  primal_act : ∀ a x, scale a • matrixCongruence (amplitude a) (embed x) = embed (L.letter a x)
  dual_fixed : (∑ a, scale a • ((amplitude a).conjTranspose * dual * amplitude a)) = dual

namespace CongruenceDatum

variable {L : LinearModel p V} (D : CongruenceDatum L d)

/-- A positive definite dual fixed point conjugates the concrete congruences into trace-preserving
form, while retaining the given start as a stationary state. -/
theorem exists_normalized_stationary (hS : L.Stationary) :
    ∃ (G Ginv : ComplexMatrix d) (C : CPRealization p d),
      G.conjTranspose * G = D.dual ∧ Ginv * G = 1 ∧ G * Ginv = 1 ∧
      C.start = matrixCongruence G (D.embed L.start) ∧
      (∀ a, C.letter a = D.scale a • matrixCongruence (G * D.amplitude a * Ginv)) ∧
      C.Normalized ∧ C.Stationary := by
  obtain ⟨B, hB⟩ := AlbertSequential.exists_complexPositiveFactor D.dual_pos.posSemidef
  let G := B.conjTranspose
  let Ginv := G⁻¹
  have hG : G.conjTranspose * G = D.dual := by
    simpa only [G, Matrix.conjTranspose_conjTranspose] using hB.symm
  have hdet : IsUnit G.det := by
    have h := (Matrix.isUnit_iff_isUnit_det D.dual).mp
      ((D.dual_pos.posSemidef.posDef_iff_isUnit).mp D.dual_pos)
    rw [← hG, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have hInvG : Ginv * G = 1 := Matrix.nonsing_inv_mul _ hdet
  have hGInv : G * Ginv = 1 := Matrix.mul_nonsing_inv _ hdet
  let K (a : A) := G * D.amplitude a * Ginv
  let T (a : A) : MatrixMap d := D.scale a • matrixCongruence (K a)
  let lift : V →ₗ[ℝ] ComplexMatrix d := ((matrixCongruence G).toLinearMap.restrictScalars ℝ).comp D.embed
  have hTrace (x : V) : matrixTrace (lift x) = L.readout x := by
    change matrixTrace (G * D.embed x * G.conjTranspose) = L.readout x
    unfold matrixTrace
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hG]
    exact D.dual_eval x
  have hCov (a : A) (x : V) : T a (lift x) = lift (L.letter a x) := by
    have hAct : K a * G = G * D.amplitude a := by
      change (G * D.amplitude a * Ginv) * G = _
      rw [Matrix.mul_assoc (G * D.amplitude a), hInvG, Matrix.mul_one]
    change D.scale a • matrixCongruence (K a) (matrixCongruence G (D.embed x)) =
      matrixCongruence G (D.embed (L.letter a x))
    rw [← matrixCongruence_mul, hAct, matrixCongruence_mul]
    have hRewrite : D.scale a • matrixCongruence G (matrixCongruence (D.amplitude a) (D.embed x)) =
        matrixCongruence G (D.scale a • matrixCongruence (D.amplitude a) (D.embed x)) :=
      (((matrixCongruence G).toLinearMap.restrictScalars ℝ).map_smul (D.scale a) _).symm
    rw [hRewrite, D.primal_act]
  have hWord (w : List A) (x : V) : wordMap T w (lift x) = lift (L.wordMap w x) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
      change wordMap T w (T a (lift x)) = lift (L.wordMap w (L.letter a x))
      rw [hCov, ih]
  let C : CPRealization p d := {
    start := lift L.start
    start_psd := D.start_pos.mul_mul_conjTranspose_same G
    start_trace := (hTrace L.start).trans L.readout_start
    letter := T
    letter_cp := fun a => (show IsCP (matrixCongruence (K a)) from matrixCongruence_amplifiesPositive _).smul
      (D.scale_nonneg a)
    realizes := fun w => by rw [hWord, hTrace, L.eval] }
  have hEff (a : A) : (K a).conjTranspose * K a =
      Ginv.conjTranspose * ((D.amplitude a).conjTranspose * D.dual * D.amplitude a) * Ginv := by
    calc
      _ = Ginv.conjTranspose * ((D.amplitude a).conjTranspose * (G.conjTranspose * G) * D.amplitude a) * Ginv := by
        simp only [K, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hG]
  have hSum : (∑ a, D.scale a • ((K a).conjTranspose * K a)) = 1 := by
    calc
      _ = Ginv.conjTranspose * (∑ a, D.scale a • ((D.amplitude a).conjTranspose * D.dual * D.amplitude a)) * Ginv := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        simp only [hEff, Matrix.mul_smul, Matrix.smul_mul]
      _ = (G * Ginv).conjTranspose * (G * Ginv) := by
        rw [D.dual_fixed, ← hG, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = 1 := by simp [hGInv]
  have hNormal : C.Normalized := by
    intro X _
    have hOne (a : A) : matrixTrace (T a X) = matrixTrace ((D.scale a • ((K a).conjTranspose * K a)) * X) := by
      change matrixTrace (D.scale a • (K a * X * (K a).conjTranspose)) = _
      rw [Matrix.smul_mul]
      unfold matrixTrace
      rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm (K a * X), ← Matrix.mul_assoc]
    change matrixTraceLinear d ((∑ a, T a) X) = matrixTraceLinear d X
    rw [sum_apply, map_sum]
    simp only [matrixTraceLinear_apply, hOne]
    change (∑ a, matrixTraceLinear d ((D.scale a • ((K a).conjTranspose * K a)) * X)) = _
    rw [← map_sum, ← Finset.sum_mul, hSum, Matrix.one_mul, matrixTraceLinear_apply]
  have hStationary : C.Stationary := by
    change (∑ a, T a (lift L.start)) = lift L.start
    change (∑ a, L.letter a L.start) = L.start at hS
    simp only [hCov, ← map_sum, hS]
  exact ⟨G, Ginv, C, hG, hInvG, hGInv, rfl, fun _ => rfl, hNormal, hStationary⟩

end CongruenceDatum

end FiniteMemory
