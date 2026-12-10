/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.Basic
public import Mathlib.Analysis.CStarAlgebra.Unitary.Maps
public import Mathlib.Data.List.OfFn

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

variable {d : ℕ}

/-- Real trace on complex matrices, restricted to real scalars. -/
def matrixTraceLinear (d : ℕ) : ComplexMatrix d →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((Matrix.traceLinearMap (Fin d) ℂ ℂ).restrictScalars ℝ)

@[simp] theorem matrixTraceLinear_apply (X : ComplexMatrix d) :
    matrixTraceLinear d X = matrixTrace X := rfl

theorem matrixTrace_nonneg {X : ComplexMatrix d} (hX : X.PosSemidef) : 0 ≤ matrixTrace X :=
  (RCLike.nonneg_iff.mp hX.trace_nonneg).1

theorem matrixTrace_pos_iff {X : ComplexMatrix d} (hX : X.PosSemidef) :
    0 < matrixTrace X ↔ X ≠ 0 := by
  have htrace : 0 ≤ X.trace := hX.trace_nonneg
  have hreal := RCLike.nonneg_iff.mp htrace
  rw [lt_iff_le_and_ne, and_iff_right (matrixTrace_nonneg hX), ne_comm]
  constructor
  · intro hn hz
    apply hn
    simp [matrixTrace, hz]
  · intro hn hz
    exact hn (hX.trace_eq_zero_iff.mp (Complex.ext hz hreal.2))

theorem matrixTrace_mono {X Y : ComplexMatrix d} (h : (Y - X).PosSemidef) :
    matrixTrace X ≤ matrixTrace Y := by
  have ht := matrixTrace_nonneg h
  rwa [← matrixTraceLinear_apply, map_sub, matrixTraceLinear_apply,
    matrixTraceLinear_apply, sub_nonneg] at ht

theorem norm_eq_norm_eigenvalues {X : ComplexMatrix d} (hX : X.IsHermitian) :
    ‖X‖ = ‖fun i => (hX.eigenvalues i : ℂ)‖ := by
  let D : ComplexMatrix d := Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)
  let U := hX.eigenvectorUnitary
  have hspec : X = (U : ComplexMatrix d) * D * star (U : ComplexMatrix d) := by
    simpa only [Unitary.conjStarAlgAut_apply] using hX.spectral_theorem
  have hnorm : ‖X‖ = ‖D‖ := by
    rw [hspec]
    change ‖(U : ComplexMatrix d) * D * (↑(star U) : ComplexMatrix d)‖ = ‖D‖
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [hnorm, Matrix.l2_opNorm_diagonal]
  rfl

theorem norm_le_matrixTrace {X : ComplexMatrix d} (hX : X.PosSemidef) :
    ‖X‖ ≤ matrixTrace X := by
  rw [norm_eq_norm_eigenvalues hX.isHermitian]
  apply (pi_norm_le_iff_of_nonneg (matrixTrace_nonneg hX)).2
  intro i
  change ‖(hX.isHermitian.eigenvalues i : ℂ)‖ ≤ matrixTrace X
  rw [matrixTrace, hX.isHermitian.trace_eq_sum_eigenvalues]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hX.eigenvalues_nonneg i),
    Complex.re_sum]
  exact Finset.single_le_sum (fun j _ => hX.eigenvalues_nonneg j) (Finset.mem_univ i)

namespace IsCP

theorem pos {T : MatrixMap d} (hT : IsCP T) {X : ComplexMatrix d} (hX : X.PosSemidef) :
    (T X).PosSemidef := by
  let Y : AlbertSequential.AncillaMatrix 1 d := X.submatrix Prod.snd Prod.snd
  exact (hT 1 Y (hX.submatrix Prod.snd)).submatrix (fun i => (0, i))

theorem one : IsCP (1 : MatrixMap d) := fun _ _ hY => hY

theorem mul {T U : MatrixMap d} (hT : IsCP T) (hU : IsCP U) : IsCP (T * U) :=
  fun n Y hY => hT n _ (hU n Y hY)

theorem add {T U : MatrixMap d} (hT : IsCP T) (hU : IsCP U) : IsCP (T + U) :=
  fun n Y hY => (hT n Y hY).add (hU n Y hY)

theorem smul {T : MatrixMap d} (hT : IsCP T) {c : ℝ} (hc : 0 ≤ c) :
    IsCP (c • T) := fun n Y hY => (hT n Y hY).smul hc

theorem isClosed_set : IsClosed {T : MatrixMap d | IsCP T} := by
  simp only [IsCP, AlbertSequential.IsCompletelyPositiveMatrixMap, Set.ofPred_forall]
  apply isClosed_iInter fun n => isClosed_iInter fun Y => isClosed_iInter fun hY => ?_
  exact isClosed_setOfPred_posSemidef.preimage (by
    apply continuous_pi fun i => continuous_pi fun j => ?_
    have heval : Continuous (fun T : MatrixMap d => T (fun a b => Y (i.1, a) (j.1, b))) := by
      fun_prop
    exact (continuous_apply j.2).comp <| (continuous_apply i.2).comp heval)

/-- Choi reconstruction for a complex-linear map, with the same index convention
as `AlbertSequential.choiAction`. -/
theorem exists_kraus {T : MatrixMap d} (hT : IsCP T) :
    ∃ K : List (ComplexMatrix d), ∀ X, T X = AlbertSequential.krausAction K X := by
  classical
  let C : AlbertSequential.ChoiMatrix d :=
    fun i j => T (Matrix.single i.1 j.1 1) i.2 j.2
  have hC : C.PosSemidef := by
    convert hT d (AlbertSequential.identityChoi d) (AlbertSequential.identityChoi_positive d) using 1
    ext ⟨i, k⟩ ⟨j, l⟩
    have hblock : (fun a b => AlbertSequential.identityChoi d (i, a) (j, b)) =
        (Matrix.single i j 1 : ComplexMatrix d) := by
      ext a b
      by_cases ha : i = a <;> by_cases hb : j = b <;>
        simp [AlbertSequential.identityChoi, Matrix.vecMulVec, ha, hb]
    change T (Matrix.single i j 1) k l = T _ k l
    rw [hblock]
  obtain ⟨K, hK⟩ := (AlbertSequential.choi_positive_iff_kraus C).mp hC
  refine ⟨K, fun X => ?_⟩
  rw [← hK X]
  apply Matrix.ext
  intro k l
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Matrix.sum_apply, AlbertSequential.choiAction, C]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hsingle : Matrix.single i j (X i j) = (X i j) • (Matrix.single i j 1 : ComplexMatrix d) := by
    simp [Matrix.smul_single, smul_eq_mul]
  rw [hsingle, map_smul]
  rfl

theorem exists_kraus_fin {T : MatrixMap d} (hT : IsCP T) :
    ∃ (k : ℕ) (K : Fin k → ComplexMatrix d), ∀ X, T X = ∑ i, K i * X * (K i).conjTranspose := by
  obtain ⟨Ks, hKs⟩ := hT.exists_kraus
  refine ⟨Ks.length, Ks.get, fun X => (hKs X).trans ?_⟩
  conv_lhs => rw [← List.ofFn_get Ks]
  rw [AlbertSequential.krausAction, List.map_ofFn, List.sum_ofFn]
  rfl

end IsCP

end FiniteMemory
