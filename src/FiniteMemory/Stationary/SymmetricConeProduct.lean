/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Jordan.ConeNormalization
public import FiniteMemory.Jordan.ConeGroupEquality
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Star.Module

@[expose] public section

noncomputable section

namespace FiniteMemory

open Module Jordan Tools AlbertSequential

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def symmetricGenerators (g : LieSubalgebra ℝ (End ℝ E)) : Submodule ℝ (End ℝ E) :=
  g.toSubmodule ⊓ selfAdjoint.submodule ℝ (End ℝ E)

def generatorEvaluation (g : LieSubalgebra ℝ (End ℝ E)) (e : E) : symmetricGenerators g →ₗ[ℝ] E :=
  (LinearMap.applyₗ (R := ℝ) e).comp (symmetricGenerators g).subtype

/-- The algebraic input to the Koecher–Vinberg product is the Cartan evaluation at an
interior point fixed by skew generators. -/
structure CartanEvaluation (g : LieSubalgebra ℝ (End ℝ E)) (e : E) : Prop where
  one_mem : (1 : End ℝ E) ∈ g
  eval_bijective : Function.Bijective (generatorEvaluation g e)
  skew_fixes : ∀ X ∈ g, star X = -X → X e = 0

namespace CartanEvaluation

variable {g : LieSubalgebra ℝ (End ℝ E)} {e : E} (D : CartanEvaluation g e)

def multiplication : E →ₗ[ℝ] End ℝ E :=
  (symmetricGenerators g).subtype.comp (LinearEquiv.ofBijective _ D.eval_bijective).symm.toLinearMap

theorem multiplication_mem (x : E) : D.multiplication x ∈ g :=
  ((LinearEquiv.ofBijective _ D.eval_bijective).symm x).property.1

theorem multiplication_star (x : E) : star (D.multiplication x) = D.multiplication x :=
  ((LinearEquiv.ofBijective _ D.eval_bijective).symm x).property.2

theorem multiplication_eval (x : E) : D.multiplication x e = x :=
  (LinearEquiv.ofBijective _ D.eval_bijective).apply_symm_apply x

theorem multiplication_unique (X : End ℝ E) (hX : X ∈ g) (hs : star X = X) :
    D.multiplication (X e) = X := by
  let X' : symmetricGenerators g := ⟨X, hX, hs⟩
  have h : (LinearEquiv.ofBijective _ D.eval_bijective).symm (X e) = X' :=
    (LinearEquiv.ofBijective _ D.eval_bijective).symm_apply_apply X'
  exact congrArg Subtype.val h

theorem multiplication_unit : D.multiplication e = 1 := by
  simpa only [one_apply_eq_self] using D.multiplication_unique 1 D.one_mem (star_one _)

theorem bracket_skew (x y : E) : star ⁅D.multiplication x, D.multiplication y⁆ =
    -⁅D.multiplication x, D.multiplication y⁆ := by
  simp only [Ring.lie_def, star_sub, star_mul, D.multiplication_star, neg_sub]

theorem multiplication_comm (x y : E) : D.multiplication x y = D.multiplication y x := by
  have h := D.skew_fixes _ (g.lie_mem (D.multiplication_mem x) (D.multiplication_mem y))
    (D.bracket_skew x y)
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, D.multiplication_eval] at h
  exact sub_eq_zero.mp h

theorem skew_derivation {X : End ℝ E} (hX : X ∈ g) (hs : star X = -X) (x y : E) :
    X (D.multiplication x y) = D.multiplication (X x) y + D.multiplication x (X y) := by
  have hstar : star ⁅X, D.multiplication x⁆ = ⁅X, D.multiplication x⁆ := by
    simp only [Ring.lie_def, star_sub, star_mul, hs, D.multiplication_star, mul_neg, neg_mul, neg_sub_neg]
  have he : ⁅X, D.multiplication x⁆ e = X x := by
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, D.multiplication_eval,
      D.skew_fixes X hX hs, map_zero, sub_zero]
  have hm := D.multiplication_unique _ (g.lie_mem hX (D.multiplication_mem x)) hstar
  rw [he] at hm
  have h := LinearMap.congr_fun hm y
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp] at h
  linear_combination (norm := module) -h

theorem jordan_identity (x y : E) :
    D.multiplication (D.multiplication x y) (D.multiplication x x) =
      D.multiplication x (D.multiplication y (D.multiplication x x)) := by
  let L := D.multiplication
  let xx := L x x
  have hpoly : (3 : ℝ) • (L x * L xx) = L (L x xx) + (2 : ℝ) • (L x * (L x * L x)) := by
    apply LinearMap.ext
    intro z
    let B := ⁅L x, L z⁆
    have h := D.skew_derivation (X := B) (g.lie_mem (D.multiplication_mem x) (D.multiplication_mem z))
      (D.bracket_skew x z) x x
    change B xx = L (B x) x + L x (B x) at h
    rw [D.multiplication_comm (B x) x] at h
    simp only [B, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub] at h
    change L x (L z xx) - L z (L x xx) =
      (L x (L x (L z x)) - L x (L z xx)) + (L x (L x (L z x)) - L x (L z xx)) at h
    rw [D.multiplication_comm z xx, D.multiplication_comm z (L x xx), D.multiplication_comm z x] at h
    simp only [LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp]
    linear_combination (norm := module) h
  have hstar := congrArg star hpoly
  have hLstar (w : E) : star (L w) = L w := D.multiplication_star w
  simp only [star_smul, star_trivial, star_mul, star_add, hLstar, ← mul_assoc] at hstar hpoly
  have he : L x * L xx = L xx * L x := by
    apply smul_right_injective (End ℝ E) (by norm_num : (3 : ℝ) ≠ 0)
    exact hpoly.trans hstar.symm
  change L (L x y) xx = L x (L y xx)
  rw [D.multiplication_comm (L x y) xx, D.multiplication_comm y xx, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, he]

/-- The Jordan product produced by Cartan evaluation, on the original Hilbert space. -/
def jordanData : EuclideanJordanData E where
  product := {
    product := D.multiplication
    unit := e
    commutative := D.multiplication_comm
    unit_left := by intro x; rw [D.multiplication_unit, one_apply_eq_self]
    jordan_identity := D.jordan_identity }
  associative_inner x y z := by
    change inner ℝ (D.multiplication x y) z = inner ℝ x (D.multiplication y z)
    rw [D.multiplication_comm x y]
    have h := LinearMap.adjoint_inner_left (D.multiplication y) z x
    change inner ℝ ((star (D.multiplication y)) x) z = _ at h
    rwa [D.multiplication_star] at h

/-- If the supplied Cartan generators preserve the open cone, the resulting cone of squares
is exactly the supplied cone by self-duality in the original Hilbert space. -/
theorem jordanData_cone_eq {C : Set E} (hC : IsClosed C) (he : e ∈ interior C)
    (hDual : ∀ x, x ∈ C ↔ ∀ y ∈ C, 0 ≤ inner ℝ x y)
    (hExp : ∀ X ∈ g, Set.MapsTo (expEnd X) (interior C) (interior C)) : D.jordanData.cone = C := by
  let J := D.jordanData
  have hInt : J.interiorCone ⊆ interior C := by
    intro x hx
    obtain ⟨z, hz⟩ := J.exists_multiplication_exp_unit x hx
    rw [← hz]
    exact hExp (D.multiplication z) (D.multiplication_mem z) he
  have hsub : J.cone ⊆ C := by
    rw [← J.closure_interiorCone]
    exact closure_minimal (hInt.trans interior_subset) hC
  apply le_antisymm hsub
  intro x hx
  apply (J.product.squareCone_self_dual J.associative_inner x).mpr
  exact fun y hy => (hDual x).mp hx y (hsub hy)

end CartanEvaluation
end FiniteMemory
