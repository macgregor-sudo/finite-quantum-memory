/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Jordan.StructureLie
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan.EuclideanJordanData

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

private theorem trace_star_mul_self_eq_zero (T : End ℝ E) :
    LinearMap.trace ℝ E (star T * T) = 0 ↔ T = 0 := by
  let b := stdOrthonormalBasis ℝ E
  let M := LinearMap.toMatrixOrthonormal b
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  change (M (star T * T)).trace = 0 ↔ T = 0
  rw [map_mul, map_star]
  change ((M T).conjTranspose * M T).trace = 0 ↔ T = 0
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.trans (map_eq_zero_iff M M.injective)

private theorem star_multiplication (x : E) : star (J.product.product x) = J.product.product x := by
  apply (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp
  intro y z
  rw [J.product.commutative x y, J.associative_inner]

/-- The linear span of commutators of Jordan multiplication operators. -/
def innerDerivationSpan : Submodule ℝ (End ℝ E) :=
  Submodule.span ℝ {D | ∃ x y, J.product.innerDerivation x y = D}

theorem innerDerivation_mem_span (x y : E) : J.product.innerDerivation x y ∈ J.innerDerivationSpan :=
  Submodule.subset_span ⟨x, y, rfl⟩

theorem innerDerivationSpan_le_derivations : J.innerDerivationSpan ≤ J.derivations.toSubmodule :=
  Submodule.span_le.mpr (by rintro _ ⟨x, y, rfl⟩; exact J.innerDerivation_mem x y)

private theorem skew_of_mem_innerDerivationSpan {D : End ℝ E} (hD : D ∈ J.innerDerivationSpan) :
    star D = -D := by
  apply Submodule.span_induction (p := fun T _ => star T = -T) _ _ _ _ hD
  · rintro _ ⟨x, y, rfl⟩
    change star (J.product.product x * J.product.product y - J.product.product y * J.product.product x) = _
    simp only [star_sub, star_mul, J.star_multiplication]
    exact (neg_sub _ _).symm
  · simp
  · intro x y _ _ hx hy
    simp only [star_add, hx, hy, neg_add_rev, add_comm]
  · intro c x _ hx
    simp only [star_smul, star_trivial, hx, smul_neg]

/-- Every real derivation of the finite-dimensional Euclidean Jordan product is a linear
combination of commutators of multiplication operators. -/
theorem innerDerivationSpan_eq_derivations : J.innerDerivationSpan = J.derivations.toSubmodule := by
  apply le_antisymm J.innerDerivationSpan_le_derivations
  intro D hD
  let W := J.innerDerivationSpan
  let B : LinearMap.BilinForm ℝ (End ℝ E) := (LinearMap.mul ℝ _).compr₂ (LinearMap.trace ℝ E)
  have B_apply (T S : End ℝ E) : B T S = LinearMap.trace ℝ E (T * S) := rfl
  have hdiag (T : W) (hT : B T.val T.val = 0) : T = 0 := by
    apply Subtype.ext
    apply (trace_star_mul_self_eq_zero T.val).mp
    rw [J.skew_of_mem_innerDerivationSpan T.property, neg_mul, map_neg, ← B_apply, hT, neg_zero]
  have hn : (B.restrict W).Nondegenerate := by
    exact ⟨fun T hT => hdiag T (hT T), fun T hT => hdiag T (hT T)⟩
  let Wdual := (B.restrict W).toDual hn
  let z := Wdual.symm ((B D).comp W.subtype)
  have hz (T : W) : B z.val T.val = B D T.val :=
    DFunLike.congr_fun (Wdual.apply_symm_apply ((B D).comp W.subtype)) T
  let Q := D - z.val
  have hQ : J.IsDerivation Q := J.derivations.sub_mem hD (J.innerDerivationSpan_le_derivations z.property)
  have hc (x y : E) : B Q (J.product.innerDerivation x y) = 0 := by
    change B (D - z.val) (J.product.innerDerivation x y) = 0
    rw [map_sub, LinearMap.sub_apply, ← hz ⟨_, J.innerDerivation_mem_span x y⟩, sub_self]
  have hzQ (x : E) : Q x = 0 := by
    let L := J.product.product
    have h := LinearMap.trace_lie_mul_eq Q (L x) (L (Q x))
    rw [J.derivation_commutator hQ, ← B_apply] at h
    have ht : B (L (Q x)) (L (Q x)) = 0 := h.trans (hc x (Q x))
    have h0 : L (Q x) = 0 := by
      apply (trace_star_mul_self_eq_zero _).mp
      rw [J.star_multiplication, ← B_apply, ht]
    have h1 := LinearMap.congr_fun h0 J.unit
    rwa [J.product.commutative, J.product.unit_left, LinearMap.zero_apply] at h1
  have hEq : D = z.val := sub_eq_zero.mp (LinearMap.ext hzQ)
  exact hEq ▸ z.property

end FiniteMemory.Jordan.EuclideanJordanData
