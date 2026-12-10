/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.EffrosAlgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

namespace FiniteMemory.UnitalCPProjection

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} (P : UnitalCPProjection d)

/-- The ambient trace applied to the projected product `xᴴ ⋆ y`. -/
def traceForm (x y : P.Range) : ℂ := Matrix.trace ((star x * y : P.Range) : ComplexMatrix d)

theorem traceForm_conj (x y : P.Range) : star (P.traceForm y x) = P.traceForm x y := by
  rw [traceForm, traceForm, ← Matrix.trace_conjTranspose, ← P.coe_star, star_mul, star_star]

theorem traceForm_add_left (x y z : P.Range) : P.traceForm (x + y) z = P.traceForm x z + P.traceForm y z := by
  unfold traceForm
  rw [star_add, add_mul, P.coe_add, Matrix.trace_add]

theorem traceForm_smul_left (c : ℂ) (x y : P.Range) :
    P.traceForm (c • x) y = star c * P.traceForm x y := by
  unfold traceForm
  rw [star_smul, smul_mul_assoc, P.coe_smul, Matrix.trace_smul, smul_eq_mul]

theorem traceForm_self_nonneg (x : P.Range) : 0 ≤ (P.traceForm x x).re := by
  exact matrixTrace_nonneg (P.cp.pos (Matrix.posSemidef_conjTranspose_mul_self (x : ComplexMatrix d)))

theorem traceForm_self_pos {x : P.Range} (hx : x ≠ 0) : 0 < (P.traceForm x x).re := by
  apply (matrixTrace_pos_iff (P.cp.pos (Matrix.posSemidef_conjTranspose_mul_self (x : ComplexMatrix d)))).mpr
  intro hzero
  have hn := P.cp.effrosMul_star_norm P.idempotent P.unital (P.asRange x)
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  change ‖P.op ((x : ComplexMatrix d).conjTranspose * x)‖ = ‖x‖ * ‖x‖ at hn
  rw [hzero, norm_zero] at hn
  exact (ne_of_gt (mul_pos hp hp)) hn.symm

theorem traceForm_mul_left (a x y : P.Range) :
    P.traceForm (a * x) y = P.traceForm x (star a * y) := by
  unfold traceForm
  rw [star_mul, mul_assoc]

/-- The projected trace form pulled back along an injective linear map. -/
@[instance_reducible] def traceInnerCore {W : Type*} [AddCommGroup W] [Module ℂ W]
    (j : W →ₗ[ℂ] P.Range) (hj : Function.Injective j) : InnerProductSpace.Core ℂ W where
  inner v w := P.traceForm (j v) (j w)
  conj_inner_symm v w := P.traceForm_conj (j v) (j w)
  re_inner_nonneg v := P.traceForm_self_nonneg (j v)
  add_left v w z := by rw [map_add, P.traceForm_add_left]
  smul_left v w c := by rw [map_smul, P.traceForm_smul_left, starRingEnd_apply]
  definite v hv := by
    by_contra! hn
    have hjv : j v ≠ 0 := fun h => hn (hj (h.trans (map_zero j).symm))
    have h := P.traceForm_self_pos hjv
    change P.traceForm (j v) (j v) = 0 at hv
    simp [hv] at h

end FiniteMemory.UnitalCPProjection
