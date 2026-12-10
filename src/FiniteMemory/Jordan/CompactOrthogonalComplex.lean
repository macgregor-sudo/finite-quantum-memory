module

public import FiniteMemory.Jordan.ComplexCartan
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Basic.Complex.BigOperators

/-! Scalar extension of the real skew-matrix Lie algebra. -/

public section
noncomputable section

open LieAlgebra.Orthogonal Matrix TauCeti
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def skewRealPart (A : so ι ℂ) : so ι ℝ :=
  ⟨A.val.map Complex.re, by
    rw [mem_so]
    ext i j
    have h := congrArg (fun B : Matrix ι ι ℂ => (B i j).re) ((mem_so _ _ A.val).mp A.property)
    simpa only [Matrix.transpose_apply, Matrix.neg_apply, Complex.neg_re, Matrix.map_apply] using h⟩

private def skewImaginaryPart (A : so ι ℂ) : so ι ℝ :=
  ⟨A.val.map Complex.im, by
    rw [mem_so]
    ext i j
    have h := congrArg (fun B : Matrix ι ι ℂ => (B i j).im) ((mem_so _ _ A.val).mp A.property)
    simpa only [Matrix.transpose_apply, Matrix.neg_apply, Complex.neg_im, Matrix.map_apply] using h⟩

private def skewFromParts (X Y : so ι ℝ) : so ι ℂ :=
  ⟨Matrix.of (fun i j => ⟨X.val i j, Y.val i j⟩), by
    rw [mem_so]
    ext i j
    apply Complex.ext
    · exact congrArg (fun A : Matrix ι ι ℝ => A i j) ((mem_so _ _ X.val).mp X.property)
    · exact congrArg (fun A : Matrix ι ι ℝ => A i j) ((mem_so _ _ Y.val).mp Y.property)⟩

/-- The complexification of the real compact skew matrices is the complex skew-matrix Lie algebra. -/
def complexifySoEquiv : (ℂ ⊗[ℝ] so ι ℝ) ≃ₗ⁅ℂ⁆ so ι ℂ where
  toFun Z := skewFromParts (realPart (so ι ℝ) Z) (imaginaryPart (so ι ℝ) Z)
  invFun A := 1 ⊗ₜ[ℝ] skewRealPart A + Complex.I ⊗ₜ[ℝ] skewImaginaryPart A
  left_inv Z := by
    exact one_tmul_realPart_add_I_tmul_imaginaryPart (so ι ℝ) Z
  right_inv A := by
    apply Subtype.ext
    ext i j
    apply Complex.ext <;> simp [skewFromParts, skewRealPart, skewImaginaryPart]
  map_add' X Y := by
    apply Subtype.ext
    ext i j
    apply Complex.ext <;> simp [skewFromParts]
  map_smul' c X := by
    apply Subtype.ext
    ext i j
    apply Complex.ext <;> simp [skewFromParts, realPart_smul, imaginaryPart_smul, Complex.mul_re, Complex.mul_im]
  map_lie' := by
    intro X Y
    apply Subtype.ext
    ext i j
    apply Complex.ext <;>
      simp [skewFromParts, complex_realPart_lie, complex_imaginaryPart_lie, LieSubalgebra.coe_bracket,
        Ring.lie_def, Matrix.mul_apply, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
        Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> ring

end FiniteMemory.Jordan
