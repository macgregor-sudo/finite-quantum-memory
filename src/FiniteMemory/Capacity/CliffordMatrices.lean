/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

noncomputable section

namespace FiniteMemory

open Matrix
open scoped Matrix Kronecker

/-- The matrices are Hermitian involutions and distinct generators anticommute. -/
structure CliffordMatrixSystem (I K : Type*) [Fintype K] [DecidableEq K] where
  matrix : I → Matrix K K ℂ
  hermitian : ∀ i, (matrix i).conjTranspose = matrix i
  square : ∀ i, matrix i * matrix i = 1
  anticommute : ∀ i j, i ≠ j → matrix i * matrix j + matrix j * matrix i = 0

namespace CliffordMatrixSystem

variable {I K J L : Type*} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

def reindex (C : CliffordMatrixSystem I K) (ei : I ≃ J) (ek : K ≃ L) : CliffordMatrixSystem J L where
  matrix j := Matrix.reindexAlgEquiv ℂ ℂ ek (C.matrix (ei.symm j))
  hermitian j := by
    let F := Matrix.reindexAlgEquiv ℂ ℂ ek
    have h (X : Matrix K K ℂ) : (F X).conjTranspose = F X.conjTranspose := by ext i j; rfl
    change (F (C.matrix (ei.symm j))).conjTranspose = F (C.matrix (ei.symm j))
    rw [h, C.hermitian]
  square j := by rw [← map_mul, C.square, map_one]
  anticommute i j hij := by
    rw [← map_mul, ← map_mul, ← map_add, C.anticommute _ _ (ei.symm.injective.ne hij), map_zero]

private def pauli (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]] k

private theorem pauli_hermitian (k : Fin 3) : (pauli k).conjTranspose = pauli k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [pauli, Matrix.conjTranspose_apply]

private theorem pauli_square (k : Fin 3) : pauli k * pauli k = 1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.I_mul_I]

private theorem pauli_anticommute (i j : Fin 3) (h : i ≠ j) : pauli i * pauli j + pauli j * pauli i = 0 := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (h rfl).elim
    | ext a b; fin_cases a <;> fin_cases b <;>
      norm_num [pauli, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

private def addTwo (C : CliffordMatrixSystem I K) : CliffordMatrixSystem (Fin 2 ⊕ I) (K × Fin 2) where
  matrix := Sum.elim (fun i => (1 : Matrix K K ℂ) ⊗ₖ pauli i.castSucc)
    (fun i => C.matrix i ⊗ₖ pauli 2)
  hermitian i := by
    rcases i with i | i
    · simp [Matrix.conjTranspose_kronecker, pauli_hermitian]
    · simp [Matrix.conjTranspose_kronecker, pauli_hermitian, C.hermitian]
  square i := by
    rcases i with i | i
    · simp [← Matrix.mul_kronecker_mul, pauli_square]
    · simp [← Matrix.mul_kronecker_mul, pauli_square, C.square]
  anticommute i j hij := by
    rcases i with i | i <;> rcases j with j | j
    · have h : i.castSucc ≠ j.castSucc := fun he => hij (congrArg Sum.inl (Fin.castSucc_injective _ he))
      simp [← Matrix.mul_kronecker_mul, ← Matrix.kronecker_add, pauli_anticommute _ _ h]
    · have h : i.castSucc ≠ (2 : Fin 3) := by
        intro he
        have hn := congrArg Fin.val he
        have ht := i.isLt
        simp at hn
        omega
      simp [← Matrix.mul_kronecker_mul, ← Matrix.kronecker_add, pauli_anticommute _ _ h]
    · have h : (2 : Fin 3) ≠ j.castSucc := by
        intro he
        have hn := congrArg Fin.val he
        have ht := j.isLt
        simp at hn
        omega
      simp [← Matrix.mul_kronecker_mul, ← Matrix.kronecker_add, pauli_anticommute _ _ h]
    · have h : i ≠ j := fun he => hij (congrArg Sum.inr he)
      simp [← Matrix.mul_kronecker_mul, ← Matrix.add_kronecker, C.anticommute _ _ h]

/-- Two Pauli generators double the size. Even and odd initial systems give the sharp
size `2^(n/2)` for `n` Clifford generators. -/
theorem exists_sharp (n : ℕ) : Nonempty (CliffordMatrixSystem (Fin n) (Fin (2 ^ (n / 2)))) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    exact ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  | one =>
    refine ⟨⟨fun _ => 1, fun _ => Matrix.conjTranspose_one, fun _ => one_mul _, ?_⟩⟩
    intro i j h
    exact (h (Subsingleton.elim _ _)).elim
  | more n h _ =>
    obtain ⟨C⟩ := h
    let ei : (Fin 2 ⊕ Fin n) ≃ Fin (n + 2) := Fintype.equivOfCardEq (by simp [Nat.add_comm])
    let ek : (Fin (2 ^ (n / 2)) × Fin 2) ≃ Fin (2 ^ ((n + 2) / 2)) := Fintype.equivOfCardEq (by
      rw [show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ]
      simp)
    exact ⟨(addTwo C).reindex ei ek⟩

variable (C : CliffordMatrixSystem I K)

theorem trace_eq_zero_of_ne {i j : I} (hij : i ≠ j) : Matrix.trace (C.matrix i) = 0 := by
  have hanti := eq_neg_of_add_eq_zero_left (C.anticommute j i hij.symm)
  have h := calc
    Matrix.trace (C.matrix i) = Matrix.trace (C.matrix j * (C.matrix j * C.matrix i)) := by
      rw [← Matrix.mul_assoc, C.square, Matrix.one_mul]
    _ = Matrix.trace (C.matrix j * (-(C.matrix i * C.matrix j))) := by rw [hanti]
    _ = -Matrix.trace (C.matrix i) := by
      rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm, Matrix.mul_assoc, C.square, Matrix.mul_one]
  linear_combination h / 2

end CliffordMatrixSystem
end FiniteMemory
