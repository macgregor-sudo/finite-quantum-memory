/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.Schwarz
public import FiniteMemory.Corner.NormBound
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {d : ℕ}

private theorem polarized_defect (P : MatrixMap d) (f : ComplexMatrix d →ₗ[ℂ] ComplexMatrix d)
    (hdiag : ∀ W : ComplexMatrix d, P W = W → f (P (W.conjTranspose * W) - W.conjTranspose * W) = 0)
    {X Y : ComplexMatrix d} (hX : P X = X) (hY : P Y = Y) :
    f (P (X.conjTranspose * Y) - X.conjTranspose * Y) = 0 := by
  let F (X Y : ComplexMatrix d) := f (P (X.conjTranspose * Y) - X.conjTranspose * Y)
  have hadd₁ (X Y Z : ComplexMatrix d) : F (X + Y) Z = F X Z + F Y Z := by
    simp only [F, Matrix.conjTranspose_add, Matrix.add_mul, map_add, add_sub_add_comm]
  have hadd₂ (X Y Z : ComplexMatrix d) : F X (Y + Z) = F X Y + F X Z := by
    simp only [F, Matrix.mul_add, map_add, add_sub_add_comm]
  have hsmul₁ (c : ℂ) (X Y : ComplexMatrix d) : F (c • X) Y = star c • F X Y := by
    simp only [F, Matrix.conjTranspose_smul, Matrix.smul_mul, map_smul]
    rw [← smul_sub, map_smul]
  have hsmul₂ (c : ℂ) (X Y : ComplexMatrix d) : F X (c • Y) = c • F X Y := by
    simp only [F, Matrix.mul_smul, map_smul]
    rw [← smul_sub, map_smul]
  have hxx : F X X = 0 := hdiag X hX
  have hyy : F Y Y = 0 := hdiag Y hY
  have hsum : F X Y + F Y X = 0 := by
    have h : F (X + Y) (X + Y) = 0 := hdiag _ (by rw [map_add, hX, hY])
    rwa [hadd₁, hadd₂, hadd₂, hxx, hyy, zero_add, add_zero] at h
  have hsub : F X Y = F Y X := by
    have h : F (X + Complex.I • Y) (X + Complex.I • Y) = 0 :=
      hdiag _ (by rw [map_add, map_smul, hX, hY])
    rw [hadd₁, hadd₂, hadd₂, hsmul₂, hsmul₁, hsmul₁, hsmul₂, hxx, hyy,
      smul_zero, smul_zero, zero_add, add_zero] at h
    have hi : star Complex.I = -Complex.I := by simp
    rw [hi, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left Complex.I_ne_zero)
  have htwo : (2 : ℂ) • F X Y = 0 := by
    rw [two_smul]
    exact (congrArg (F X Y + ·) hsub).trans hsum
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- The two relations of Choi and Effros used to make the Choi–Effros product associative. -/
theorem IsCP.effros_defect {P : MatrixMap d} (hP : IsCP P) (hPP : P * P = P) (h1 : P 1 = 1)
    {X Y : ComplexMatrix d} (hX : P X = X) (hY : P Y = Y) (Z : ComplexMatrix d) :
    P (P (X * Y) * Z) = P (X * Y * Z) ∧ P (Z * P (X * Y)) = P (Z * (X * Y)) := by
  have hidem (A : ComplexMatrix d) : P (P A) = P A := congrArg (fun T : MatrixMap d => T A) hPP
  have hdiag (W : ComplexMatrix d) (hW : P W = W) :
      (P (W.conjTranspose * W) - W.conjTranspose * W).PosSemidef := by
    simpa only [hW] using hP.kadison_schwarz h1 W
  have hdiag0 (W : ComplexMatrix d) : P (P (W.conjTranspose * W) - W.conjTranspose * W) = 0 := by
    rw [map_sub, hidem, sub_self]
  have hXs : P X.conjTranspose = X.conjTranspose := by rw [hP.map_conjTranspose, hX]
  have hleft := polarized_defect P (P.toLinearMap.comp (LinearMap.mulRight ℂ Z))
    (fun W hW => (hP.map_mul_eq_zero_of_pos_kernel (hdiag W hW) (hdiag0 W) Z).1) hXs hY
  have hright := polarized_defect P (P.toLinearMap.comp (LinearMap.mulLeft ℂ Z))
    (fun W hW => (hP.map_mul_eq_zero_of_pos_kernel (hdiag W hW) (hdiag0 W) Z).2) hXs hY
  constructor
  · exact sub_eq_zero.mp (by
      simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe,
        Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, map_sub] using hleft)
  · exact sub_eq_zero.mp (by
      simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContinuousLinearMap.coe_coe,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, map_sub] using hright)

/-- Choi–Effros multiplication for a unital idempotent, represented as an element of its range. -/
def effrosMul (P : MatrixMap d) (X Y : P.toLinearMap.range) : P.toLinearMap.range :=
  ⟨P ((X : ComplexMatrix d) * (Y : ComplexMatrix d)), ⟨_, rfl⟩⟩

theorem IsCP.effrosMul_assoc {P : MatrixMap d} (hP : IsCP P) (hPP : P * P = P) (h1 : P 1 = 1)
    (X Y Z : P.toLinearMap.range) :
    effrosMul P (effrosMul P X Y) Z = effrosMul P X (effrosMul P Y Z) := by
  have hfix (A : P.toLinearMap.range) : P A = (A : ComplexMatrix d) := by
    obtain ⟨B, hB⟩ := A.property
    change P B = (A : ComplexMatrix d) at hB
    rw [← hB]
    exact congrArg (fun T : MatrixMap d => T B) hPP
  apply Subtype.ext
  change P (P ((X : ComplexMatrix d) * Y) * Z) = P ((X : ComplexMatrix d) * P ((Y : ComplexMatrix d) * Z))
  rw [(hP.effros_defect hPP h1 (hfix X) (hfix Y) Z).1,
    (hP.effros_defect hPP h1 (hfix Y) (hfix Z) X).2, Matrix.mul_assoc]

private theorem matrix_norm_one_le (d : ℕ) : ‖(1 : ComplexMatrix d)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by simp)

theorem IsCP.effrosMul_norm_le {P : MatrixMap d} (hP : IsCP P) (h1 : P 1 = 1)
    (X Y : P.toLinearMap.range) : ‖effrosMul P X Y‖ ≤ ‖X‖ * ‖Y‖ := by
  have hnorm : ‖P‖ ≤ 1 := hP.norm_le_apply_one.trans (by rw [h1]; exact matrix_norm_one_le d)
  change ‖P ((X : ComplexMatrix d) * (Y : ComplexMatrix d))‖ ≤
    ‖(X : ComplexMatrix d)‖ * ‖(Y : ComplexMatrix d)‖
  exact (P.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hnorm).trans (norm_mul_le _ _))

/-- The Choi–Effros product obeys the C-star norm identity with the inherited norm. -/
theorem IsCP.effrosMul_star_norm {P : MatrixMap d} (hP : IsCP P) (hPP : P * P = P) (h1 : P 1 = 1)
    (X : P.toLinearMap.range) :
    ‖P ((X : ComplexMatrix d).conjTranspose * X)‖ = ‖X‖ * ‖X‖ := by
  let A : ComplexMatrix d := X
  have hfix : P A = A := by
    obtain ⟨Y, hY⟩ := X.property
    change P Y = A at hY
    rw [← hY]
    exact congrArg (fun T : MatrixMap d => T Y) hPP
  have hn : ‖P‖ ≤ 1 := hP.norm_le_apply_one.trans (by rw [h1]; exact matrix_norm_one_le d)
  change ‖P (A.conjTranspose * A)‖ = ‖A‖ * ‖A‖
  rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
  apply le_antisymm ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hn))
  have hSchwarz := hP.kadison_schwarz h1 A
  rw [hfix] at hSchwarz
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg (Matrix.le_iff.mpr hSchwarz)
    (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A))

end FiniteMemory
