/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

namespace FiniteMemory.Tools

/-- A finite sum of real exponentials, with one coefficient for each exponent. -/
abbrev ExponentialSum := AddMonoidAlgebra ℝ ℝ

/-- Evaluate a finite sum of exponentials at real time `t`. -/
noncomputable def ExponentialSum.eval (t : ℝ) : ExponentialSum →ₐ[ℝ] ℝ :=
  AddMonoidAlgebra.lift ℝ ℝ ℝ
    { toFun := fun u => Real.exp (t * u.toAdd)
      map_one' := by simp
      map_mul' := by
        intro a b
        change Real.exp (t * (a.toAdd + b.toAdd)) = _
        rw [mul_add, Real.exp_add] }

@[simp] theorem ExponentialSum.eval_single (t u c : ℝ) :
    eval t (AddMonoidAlgebra.single u c) = c * Real.exp (t * u) := by
  rw [eval, AddMonoidAlgebra.lift_single]
  rfl

/-- The supported exponentials are independent on their first `card support` samples. -/
theorem ExponentialSum.eq_zero_of_eval_nat (p : ExponentialSum)
    (h : ∀ n : Fin p.coeff.support.card, eval (n.val : ℝ) p = 0) : p = 0 := by
  classical
  let e := (p.coeff.support.orderIsoOfFin rfl).toEquiv
  let exponent : Fin p.coeff.support.card → ℝ := fun j => (e j).val
  have hexponent : Function.Injective exponent := Subtype.val_injective.comp e.injective
  have hcoe (t : ℝ) : eval t p = ∑ j, p.coeff (exponent j) * Real.exp (t * exponent j) := by
    rw [eval, AddMonoidAlgebra.lift_apply']
    change (∑ u ∈ p.coeff.support, p.coeff u * Real.exp (t * u)) = _
    rw [← Finset.sum_attach]
    exact Fintype.sum_equiv e.symm _ _ (fun u => by simp [exponent])
  have hzero : (fun j => p.coeff (exponent j)) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (Real.exp_injective.comp hexponent) (by
      intro n
      simpa only [hcoe, Real.exp_nat_mul, Function.comp_apply] using h n)
  apply AddMonoidAlgebra.coeff_injective
  ext u
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hu : u ∈ p.coeff.support
  · have hj := congrFun hzero (e.symm ⟨u, hu⟩)
    simpa [exponent] using hj
  · exact Finsupp.notMem_support_iff.mp hu

end FiniteMemory.Tools
