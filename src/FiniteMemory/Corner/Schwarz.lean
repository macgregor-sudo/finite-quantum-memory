/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.MatrixCP
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

variable {d : ℕ}

theorem IsCP.map_conjTranspose {T : MatrixMap d} (hT : IsCP T) (X : ComplexMatrix d) :
    T X.conjTranspose = (T X).conjTranspose := by
  obtain ⟨K, hK⟩ := hT.exists_kraus
  rw [hK, hK]
  clear hK
  induction K with
  | nil => simp [AlbertSequential.krausAction]
  | cons V K ih =>
    change V * X.conjTranspose * V.conjTranspose + AlbertSequential.krausAction K X.conjTranspose =
      (V * X * V.conjTranspose + AlbertSequential.krausAction K X).conjTranspose
    rw [ih]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Kadison–Schwarz for unital completely positive maps on finite complex matrices. -/
theorem IsCP.kadison_schwarz {T : MatrixMap d} (hT : IsCP T) (h1 : T 1 = 1) (X : ComplexMatrix d) :
    (T (X.conjTranspose * X) - (T X).conjTranspose * T X).PosSemidef := by
  let _ : Invertible (1 : ComplexMatrix d) := ⟨1, one_mul _, mul_one _⟩
  let b : Fin 2 × Fin d → Fin d ⊕ Fin d := fun i =>
    if i.1 = 0 then Sum.inl i.2 else Sum.inr i.2
  let f : Fin d ⊕ Fin d → Fin 2 × Fin d := Sum.elim (fun i => (0, i)) (fun i => (1, i))
  let Y := Matrix.fromBlocks (X.conjTranspose * X) X.conjTranspose X (1 : ComplexMatrix d)
  have hY : Y.PosSemidef := by
    have hz : (X.conjTranspose * X - X.conjTranspose * (1 : ComplexMatrix d)⁻¹ *
        X.conjTranspose.conjTranspose).PosSemidef := by
      simpa only [Matrix.conjTranspose_conjTranspose, inv_one, Matrix.mul_one, sub_self]
        using (Matrix.PosSemidef.zero : (0 : ComplexMatrix d).PosSemidef)
    simpa only [Y, Matrix.conjTranspose_conjTranspose] using
      (Matrix.PosDef.fromBlocks₂₂ (X.conjTranspose * X) X.conjTranspose
        (Matrix.PosDef.one : (1 : ComplexMatrix d).PosDef)).2 hz
  have h := (hT 2 (Y.submatrix b b) (hY.submatrix b)).submatrix f
  have he : (AlbertSequential.matrixAmplification T 2 (Y.submatrix b b)).submatrix f f =
      Matrix.fromBlocks (T (X.conjTranspose * X)) (T X).conjTranspose (T X) (1 : ComplexMatrix d) := by
    ext (i | i) (j | j) <;>
      simp [AlbertSequential.matrixAmplification, Y, b, f, ← hT.map_conjTranspose X, h1]
    rfl
  rw [he] at h
  have h' : (Matrix.fromBlocks (T (X.conjTranspose * X)) (T X).conjTranspose
      (T X).conjTranspose.conjTranspose (1 : ComplexMatrix d)).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using h
  simpa only [Matrix.conjTranspose_conjTranspose, inv_one, Matrix.mul_one] using
    (Matrix.PosDef.fromBlocks₂₂ (T (X.conjTranspose * X)) (T X).conjTranspose
      (Matrix.PosDef.one : (1 : ComplexMatrix d).PosDef)).1 h'

/-- A positive element in the kernel of a CP map annihilates that map on both sides. -/
theorem IsCP.map_mul_eq_zero_of_pos_kernel {T : MatrixMap d} (hT : IsCP T) {Z : ComplexMatrix d}
    (hZ : Z.PosSemidef) (hz : T Z = 0) (X : ComplexMatrix d) :
    T (Z * X) = 0 ∧ T (X * Z) = 0 := by
  obtain ⟨k, K, hK⟩ := hT.exists_kraus_fin
  have hZero (i : Fin k) : K i * Z * (K i).conjTranspose = 0 := by
    have hs : ∑ j, K j * Z * (K j).conjTranspose = 0 := (hK Z).symm.trans hz
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Matrix.nonneg_iff_posSemidef.mpr (hZ.mul_mul_conjTranspose_same (K j)))).mp
      hs i (Finset.mem_univ i)
  obtain ⟨S, hS⟩ := AlbertSequential.exists_complexPositiveFactor hZ
  have hzL (i : Fin k) : K i * Z = 0 := by
    have hz0 : K i * S * (K i * S).conjTranspose = 0 := by
      calc
        _ = K i * (S * S.conjTranspose) * (K i).conjTranspose := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [← hS]; exact hZero i
    rw [hS, ← Matrix.mul_assoc, Matrix.self_mul_conjTranspose_eq_zero.mp hz0, Matrix.zero_mul]
  have hzR (i : Fin k) : Z * (K i).conjTranspose = 0 := by
    have h := congrArg Matrix.conjTranspose (hzL i)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hZ.isHermitian.eq] using h
  constructor
  · rw [hK]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Matrix.mul_assoc (K i), hzL i, Matrix.zero_mul, Matrix.zero_mul]
  · rw [hK]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Matrix.mul_assoc (K i), Matrix.mul_assoc ((K i) * X), hzR i, Matrix.mul_zero]

end FiniteMemory
