/- SPDX-License-Identifier: Apache-2.0 -/

module

public import FiniteMemory.Tools.ComplexLieAction
public import FiniteMemory.Tools.LieSection
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Data.Matrix.Block
public import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
public import TauCeti.Algebra.Lie.Killing.BaseChange
public import TauCeti.Algebra.Lie.Weights.Central

@[expose] public section

namespace FiniteMemory.Tools

open scoped TensorProduct
open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [HasTrivialRadical ℝ L] [Fintype ι] [DecidableEq ι]

private theorem trace_eq_zero_of_semisimple (r : L →ₗ⁅ℝ⁆ Matrix ι ι ℂ) (X : L) :
    Matrix.trace (r X) = 0 := by
  let tr : Matrix ι ι ℂ →ₗ⁅ℝ⁆ ℂ :=
    { toLinearMap := Matrix.traceLinearMap ι ℝ ℂ
      map_lie' := fun {x y} => by
        change Matrix.trace ⁅x, y⁆ = x.trace * y.trace - y.trace * x.trace
        rw [matrix_trace_commutator_zero, mul_comm, sub_self] }
  let f := tr.comp r
  have hf : f = 0 := lieHom_eq_zero_of_isAbelian_image f (by
    intro x y
    change f x * f y - f y * f x = 0
    rw [mul_comm, sub_self])
  exact congrArg (fun q : L →ₗ⁅ℝ⁆ ℂ => q X) hf

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Weyl's decomposition of a real semisimple action on complex matrices, in a basis formed
from the irreducible complex summands. Each constituent has scalar commutant and zero trace. -/
theorem exists_matrixLieBlockDecomposition (r : L →ₗ⁅ℝ⁆ Matrix ι ι ℂ) :
    ∃ (k : ℕ) (n : Fin k → ℕ) (b : Module.Basis (Σ i, Fin (n i)) ℂ (ι → ℂ))
      (s : ∀ i : Fin k, L →ₗ⁅ℝ⁆ Matrix (Fin (n i)) (Fin (n i)) ℂ),
      (∀ i, 0 < n i) ∧ (∀ i X, Matrix.trace (s i X) = 0) ∧
      (∀ i (Y : Matrix (Fin (n i)) (Fin (n i)) ℂ),
        (∀ X, Y * s i X = s i X * Y) → ∃ c : ℂ, Y = c • 1) ∧
      ∀ X, LinearMap.toMatrixAlgEquiv b (Matrix.toLinAlgEquiv' (r X)) =
        Matrix.blockDiagonal' (fun i => s i X) := by
  classical
  let W := ι → ℂ
  let K := ℂ ⊗[ℝ] L
  let f : K →ₗ⁅ℂ⁆ Module.End ℂ W :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := ι)).toAlgHom.toLieHom.comp (complexifyLieHom r)
  let : LieRingModule K W := LieRingModule.compLieHom W f
  let : LieModule ℂ K W := LieModule.compLieHom W f
  let : IsKilling ℂ K := (TauCeti.isKilling_baseChange_iff ℝ ℂ L).2 inferInstance
  have hF (X : L) (w : W) : ⁅(1 ⊗ₜ[ℝ] X : K), w⁆ = Matrix.toLinAlgEquiv' (r X) w := by
    change Matrix.toLinAlgEquiv' (complexifyLieHom r (1 ⊗ₜ[ℝ] X)) w = _
    rw [complexifyLieHom_tmul, one_smul]
  obtain ⟨k, N, hN, hI⟩ := TauCeti.exists_isInternal_isIrreducible_of_isKilling ℂ K W
  let n (i : Fin k) := Module.finrank ℂ (N i)
  let v (i : Fin k) := Module.finBasis ℂ (N i)
  let b := hN.collectedBasis v
  let coord (i : Fin k) := LinearMap.toMatrixAlgEquiv (v i)
  let sC (i : Fin k) : K →ₗ⁅ℂ⁆ Matrix (Fin (n i)) (Fin (n i)) ℂ :=
    (coord i).toAlgHom.toLieHom.comp (LieModule.toEnd ℂ K (N i))
  let s (i : Fin k) : L →ₗ⁅ℝ⁆ Matrix (Fin (n i)) (Fin (n i)) ℂ :=
    { toLinearMap := ((sC i).toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ L 1)
      map_lie' := fun {X Y} => by
        change sC i (1 ⊗ₜ[ℝ] ⁅X, Y⁆) = ⁅sC i (1 ⊗ₜ[ℝ] X), sC i (1 ⊗ₜ[ℝ] Y)⁆
        rw [← (sC i).map_lie, LieAlgebra.ExtendScalars.bracket_tmul, mul_one] }
  refine ⟨k, n, b, s, ?_, fun i => trace_eq_zero_of_semisimple (s i), ?_, ?_⟩
  · intro i
    let : LieModule.IsIrreducible ℂ K (N i) := hI i
    let : Nontrivial (N i) := LieModule.nontrivial_of_isIrreducible ℂ K (N i)
    exact Module.finrank_pos
  · intro i Y hY
    let : LieModule.IsIrreducible ℂ K (N i) := hI i
    have hYC (Z : K) : Y * sC i Z = sC i Z * Y := by
      induction Z using TensorProduct.inductionOn with
      | tmul c X =>
        have he : (c ⊗ₜ[ℝ] X : K) = c • (1 ⊗ₜ[ℝ] X : K) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [he, map_smul, Matrix.mul_smul, Matrix.smul_mul]
        exact congrArg (c • ·) (hY X)
      | add a b ha hb => rw [map_add, Matrix.mul_add, Matrix.add_mul, ha, hb]
    let F : Module.End ℂ (N i) := (coord i).symm Y
    have hcoord (Z : K) : (coord i).symm (sC i Z) = LieModule.toEnd ℂ K (N i) Z := by
      change (coord i).symm (coord i _) = _
      exact (coord i).symm_apply_apply _
    let fN : N i →ₗ⁅ℂ,K⁆ N i :=
      { toLinearMap := F
        map_lie' := fun {x y} => by
          have h := congrArg (fun M => ((coord i).symm M) y) (hYC x)
          simp only [map_mul, mul_apply_eq_comp, hcoord, LieModule.toEnd_apply_apply] at h
          exact h }
    obtain ⟨c, hc⟩ := TauCeti.exists_forall_apply_eq_smul ℂ K (N i) fN
    refine ⟨c, (coord i).symm.injective ?_⟩
    rw [map_smul, map_one]
    exact LinearMap.ext hc
  · intro X
    apply Matrix.ext
    rintro ⟨i, l⟩ ⟨j, m⟩
    let w := (v j) m
    have hw : ⁅(1 ⊗ₜ[ℝ] X : K), (w : W)⁆ ∈ N j := (N j).lie_mem w.property
    rw [LinearMap.toMatrixAlgEquiv_apply, DirectSum.IsInternal.collectedBasis_coe, ← hF]
    change (hN.collectedBasis v).repr ⁅(1 ⊗ₜ[ℝ] X : K), (w : W)⁆ ⟨i, l⟩ = _
    by_cases h : i = j
    · subst j
      rw [Matrix.blockDiagonal'_apply_eq, hN.collectedBasis_repr_of_mem v hw]
      change (v i).repr (⁅(1 ⊗ₜ[ℝ] X : K), w⁆ : N i) l =
        LinearMap.toMatrixAlgEquiv (v i) (LieModule.toEnd ℂ K (N i) (1 ⊗ₜ[ℝ] X)) l m
      rw [LinearMap.toMatrixAlgEquiv_apply, LieModule.toEnd_apply_apply]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
      exact hN.collectedBasis_repr_of_mem_ne v (Ne.symm h) hw

end FiniteMemory.Tools
