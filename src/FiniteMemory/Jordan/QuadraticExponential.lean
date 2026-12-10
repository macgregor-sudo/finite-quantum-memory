module

public import FiniteMemory.Jordan.Peirce
public import FiniteMemory.Tools.EndExponential
public import EuclideanJordanQuadraticPositive
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! The Jordan quadratic representation of a spectral exponential is the
operator exponential of twice left multiplication. -/

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Tools Module
open scoped BigOperators

namespace FiniteMemory.Jordan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem expEnd_apply_eigenvector (T : End ℝ E) (x : E) (a : ℝ)
    (hx : T x = a • x) : expEnd T x = Real.exp a • x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let A : E →L[ℝ] E := End.toContinuousLinearMap (𝕜 := ℝ) E T
  have hA : A x = a • x := hx
  have hp (n : ℕ) : (A ^ n) x = (a ^ n) • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hA, smul_smul, pow_succ']
      rw [mul_comm]
  have hsum := (ContinuousLinearMap.apply ℝ E x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have hrs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).smul_const x
  change (NormedSpace.exp A) x = Real.exp a • x
  rw [Real.exp_eq_exp_ℝ]
  simp only [ContinuousLinearMap.apply_apply, smul_apply, hp, smul_smul] at hsum
  exact hsum.unique hrs

namespace EuclideanJordanData

variable (J : EuclideanJordanData E)

theorem quadratic_mem_cone (a : E) {b : E} (hb : b ∈ J.cone) :
    J.product.quadraticRepresentation a b ∈ J.cone :=
  J.product.quadraticRepresentation_preserves_squareCone J.associative_inner a b hb

namespace Frame

variable {J} {n : ℕ} (F : J.Frame n)

theorem exp_twice_multiplication_diagonal (a : Fin n → ℝ) :
    expEnd ((2 : ℝ) • J.product.product (F.diagonal a)) =
      J.product.quadraticRepresentation (F.diagonal fun i => Real.exp (a i)) := by
  apply F.linear_ext
  · intro i
    have h : ((2 : ℝ) • J.product.product (F.diagonal a)) (F.atom i) =
        (2 * a i) • F.atom i := by
      rw [LinearMap.smul_apply, F.mul_diagonal_atom, smul_smul]
    rw [expEnd_apply_eigenvector _ _ _ h, F.quadratic_diagonal_atom, ← Real.exp_nat_mul]
    norm_num
  · intro i j hij x hx
    have h : ((2 : ℝ) • J.product.product (F.diagonal a)) x = (a i + a j) • x := by
      rw [LinearMap.smul_apply, F.mul_diagonal_slot a hij.ne hx, smul_smul]
      congr 1
      ring
    rw [expEnd_apply_eigenvector _ _ _ h, F.quadratic_diagonal_slot _ hij.ne hx, Real.exp_add]

end Frame

theorem exp_multiplication_eq_quadratic (x : E) :
    ∃ a, expEnd (J.product.product x) = J.product.quadraticRepresentation a := by
  obtain ⟨n, F, h, hx⟩ := J.spectral_resolution x
  have hx' : (2 : ℝ) • F.diagonal (fun i => h i / 2) = x := by
    rw [hx, Frame.diagonal, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul]
    congr 1
    ring
  refine ⟨F.diagonal (fun i => Real.exp (h i / 2)), ?_⟩
  rw [← hx', map_smul]
  exact F.exp_twice_multiplication_diagonal (fun i => h i / 2)

theorem exp_multiplication_mem_cone (x : E) {y : E} (hy : y ∈ J.cone) :
    expEnd (J.product.product x) y ∈ J.cone := by
  obtain ⟨a, ha⟩ := J.exp_multiplication_eq_quadratic x
  rw [ha]
  exact J.quadratic_mem_cone a hy

theorem exp_multiplication_mem_cone_iff (x y : E) :
    expEnd (J.product.product x) y ∈ J.cone ↔ y ∈ J.cone := by
  refine ⟨fun h => ?_, J.exp_multiplication_mem_cone x⟩
  have h' := J.exp_multiplication_mem_cone (-x) h
  rw [map_neg, ← coe_expEndUnit, expEndUnit_neg, ← coe_expEndUnit,
    ← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one] at h'
  exact h'

end EuclideanJordanData
end FiniteMemory.Jordan
