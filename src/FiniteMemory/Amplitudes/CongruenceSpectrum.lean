module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace FiniteMemory.Amplitudes

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n]
local notation "M" => Matrix n n ℂ

/-- Strict positivity makes a nonzero oblique spectral projection visible. -/
theorem congruence_pos_ne_zero {Y P : M} (hY : Y.PosDef) (hP : P ≠ 0) :
    (P * Y * Pᴴ).PosSemidef ∧ P * Y * Pᴴ ≠ 0 := by
  refine ⟨hY.posSemidef.mul_mul_conjTranspose_same P, ?_⟩
  intro h
  apply hP
  ext i j
  by_contra hn
  let v : n → ℂ := fun k => star (P i k)
  have hv : v ≠ 0 := by
    intro he
    apply hn
    simpa [v] using congrArg star (congrFun he j)
  have hz := hY.dotProduct_mulVec_pos hv
  have hd := congrArg (fun A : M => A i i) h
  rw [Matrix.mul_assoc] at hd
  apply hz.ne'
  simpa [v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using
    hd

/-- Pair-sum eigenvalues of the congruence generator in a real-spectrum resolution
of the lifted generator; the spectral projectors may be oblique. -/
theorem congruence_spectral_term (A P Q Y : M) (a b : ℝ)
    (hp : A * P = a • P) (hq : A * Q = b • Q) :
    A * (P * Y * Qᴴ) + (P * Y * Qᴴ) * Aᴴ = (a + b) • (P * Y * Qᴴ) := by
  have hq' := congrArg Matrix.conjTranspose hq
  simp only [conjTranspose_mul, conjTranspose_smul, star_trivial] at hq'
  rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, hp, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc (P * Y), hq', Matrix.mul_smul, add_smul]

end FiniteMemory.Amplitudes
