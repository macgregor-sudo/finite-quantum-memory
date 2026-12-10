/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Tools.CongruenceGraph
public import FiniteMemory.Tools.EndExponential
public import Mathlib.Algebra.Algebra.Bilinear

@[expose] public section

noncomputable section

namespace FiniteMemory.Tools

open Module NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem expEnd_intertwines (f : E →ₗ[ℝ] F) (S : End ℝ E) (T : End ℝ F)
    (h : ∀ x, T (f x) = f (S x)) (x : E) : expEnd T (f x) = f (expEnd S x) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let s := End.toContinuousLinearMap (𝕜 := ℝ) E S
  let t := End.toContinuousLinearMap (𝕜 := ℝ) F T
  let evF := ContinuousLinearMap.apply ℝ F (f x)
  let evE := f.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ E x)
  have hp (n : ℕ) (y : E) : (t ^ n) (f y) = f ((s ^ n) y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      exact h _
  have hF := ((expSeries_summable' (𝕂 := ℝ) t).hasSum.map evF evF.continuous).tsum_eq
  have hE := ((expSeries_summable' (𝕂 := ℝ) s).hasSum.map evE evE.continuous).tsum_eq
  change evF (exp t) = evE (exp s)
  rw [exp_eq_tsum ℝ (𝔸 := F →L[ℝ] F), exp_eq_tsum ℝ (𝔸 := E →L[ℝ] E), ← hF, ← hE]
  apply tsum_congr
  intro n
  simp only [Function.comp_apply]
  rw [map_smul, map_smul]
  congr 1
  exact hp n x

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  [StarRing B] [StarModule ℝ B]

private def rightStarAlgHom : B →ₐ[ℝ] End ℝ B where
  toFun b := LinearMap.mulRight ℝ (star b)
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [star_mul, mul_assoc]
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp [star_add, mul_add]
  commutes' r := by
    ext x
    change x * star (algebraMap ℝ B r) = r • x
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, mul_smul_comm, mul_one]
    rfl

/-- Exponentiating the infinitesimal congruence produces congruence by the exponential. -/
theorem expEnd_congruenceTangent (a x : B) :
    expEnd (congruenceTangent a) x = congruenceLinear (exp a) x := by
  let : CompleteSpace B := FiniteDimensional.completeSpace ℝ B
  let : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  let : NormedAlgebra ℚ (B →L[ℝ] B) := NormedAlgebra.restrictScalars ℚ ℝ _
  let e := End.toContinuousLinearMap (𝕜 := ℝ) B
  let l := e.toAlgHom.comp (Algebra.lmul ℝ B)
  let r := e.toAlgHom.comp (rightStarAlgHom (B := B))
  have hl : expEnd (Algebra.lmul ℝ B a) = Algebra.lmul ℝ B (exp a) := by
    apply e.injective
    change e (e.symm (exp (l a))) = l (exp a)
    rw [e.apply_symm_apply]
    exact (map_exp l l.toLinearMap.continuous_of_finiteDimensional a).symm
  have hr : expEnd (rightStarAlgHom a) = rightStarAlgHom (exp a) := by
    apply e.injective
    change e (e.symm (exp (r a))) = r (exp a)
    rw [e.apply_symm_apply]
    exact (map_exp r r.toLinearMap.continuous_of_finiteDimensional a).symm
  have h : congruenceTangent a = Algebra.lmul ℝ B a + rightStarAlgHom a := rfl
  have hc : Commute (Algebra.lmul ℝ B a) (rightStarAlgHom a) := by
    apply LinearMap.ext
    intro y
    exact (mul_assoc a y (star a)).symm
  rw [h, expEnd_add_of_commute hc, hl, hr, mul_apply_eq_comp]
  exact (mul_assoc (exp a) x (star (exp a))).symm

end FiniteMemory.Tools
