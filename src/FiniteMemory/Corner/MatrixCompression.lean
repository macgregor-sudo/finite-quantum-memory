/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.MatrixCP
public import Mathlib.LinearAlgebra.Matrix.Bilinear

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {m d : ℕ}

/-- Rectangular congruence, including the embedding in and the compression to a support. -/
def matrixCongruence (A : Matrix (Fin m) (Fin d) ℂ) : ComplexMatrix d →L[ℂ] ComplexMatrix m :=
  LinearMap.toContinuousLinearMap <|
    (mulRightLinearMap (Fin m) ℂ A.conjTranspose).comp (mulLeftLinearMap (Fin d) ℂ A)

@[simp] theorem matrixCongruence_apply (A : Matrix (Fin m) (Fin d) ℂ) (X : ComplexMatrix d) :
    matrixCongruence A X = A * X * A.conjTranspose := rfl

theorem matrixCongruence_mul {k : ℕ} (A : Matrix (Fin k) (Fin m) ℂ)
    (B : Matrix (Fin m) (Fin d) ℂ) (X : ComplexMatrix d) :
    matrixCongruence (A * B) X = matrixCongruence A (matrixCongruence B X) := by
  simp only [matrixCongruence_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

abbrev RectAmplifiesPositive (F : ComplexMatrix d → ComplexMatrix m) : Prop :=
  ∀ n (Y : AlbertSequential.AncillaMatrix n d), Y.PosSemidef →
    (show AlbertSequential.AncillaMatrix n m from
      fun i j => F (fun a b => Y (i.1, a) (j.1, b)) i.2 j.2).PosSemidef

set_option backward.isDefEq.respectTransparency false in
theorem matrixCongruence_amplifiesPositive (A : Matrix (Fin m) (Fin d) ℂ) :
    RectAmplifiesPositive (matrixCongruence A) := by
  classical
  intro n Y hY
  let A' : Matrix (Fin n × Fin m) (Fin n × Fin d) ℂ :=
    fun i j => if i.1 = j.1 then A i.2 j.2 else 0
  convert hY.mul_mul_conjTranspose_same A' using 1
  ext ⟨a, i⟩ ⟨b, j⟩
  change (A * (Matrix.of fun x y => Y (a, x) (b, y)) * A.conjTranspose) i j =
    (A' * Y * A'.conjTranspose) (a, i) (b, j)
  simp [A', Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, RCLike.star_def, apply_ite]

theorem RectAmplifiesPositive.comp {k : ℕ} {F : ComplexMatrix m → ComplexMatrix k}
    {G : ComplexMatrix d → ComplexMatrix m} (hF : RectAmplifiesPositive F)
    (hG : RectAmplifiesPositive G) : RectAmplifiesPositive (F ∘ G) :=
  fun n Y hY => hF n _ (hG n Y hY)

def compressMap (J : Matrix (Fin d) (Fin m) ℂ) (T : MatrixMap d) : MatrixMap m :=
  (matrixCongruence J.conjTranspose).comp (T.comp (matrixCongruence J))

theorem IsCP.compress {T : MatrixMap d} (hT : IsCP T) (J : Matrix (Fin d) (Fin m) ℂ) :
    IsCP (compressMap J T) := by
  have h : RectAmplifiesPositive (T : ComplexMatrix d → ComplexMatrix d) := hT
  exact (matrixCongruence_amplifiesPositive J.conjTranspose).comp
    (h.comp (matrixCongruence_amplifiesPositive J))

theorem matrixCongruence_left_inverse (J : Matrix (Fin d) (Fin m) ℂ)
    (hJ : J.conjTranspose * J = 1) :
    Function.LeftInverse (matrixCongruence J.conjTranspose) (matrixCongruence J) := by
  intro X
  simp only [matrixCongruence_apply, Matrix.conjTranspose_conjTranspose]
  calc
    J.conjTranspose * (J * X * J.conjTranspose) * J =
        (J.conjTranspose * J) * X * (J.conjTranspose * J) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hJ, Matrix.one_mul, Matrix.mul_one]

theorem matrixCongruence_trace (J : Matrix (Fin d) (Fin m) ℂ)
    (hJ : J.conjTranspose * J = 1) (X : ComplexMatrix m) :
    matrixTrace (matrixCongruence J X) = matrixTrace X := by
  rw [matrixTrace, matrixCongruence_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    hJ, Matrix.one_mul]
  rfl

end FiniteMemory
