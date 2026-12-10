/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.EffrosInner
public import FiniteMemory.CStar.Semisimple
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section

namespace FiniteMemory.UnitalCPProjection

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

variable {d : ℕ} (P : UnitalCPProjection d)

/-- Complex matrix blocks with column models orthonormal for the projected trace form. -/
structure BlockCoordinates (r : ℕ) (n : Fin r → ℕ) where
  size_ne_zero : ∀ i, NeZero (n i)
  equiv : P.Range ≃⋆ₐ[ℂ] ∀ i, ComplexMatrix (n i)
  column : ∀ i, (Fin (n i) → ℂ) →ₗ[ℂ] P.Range
  column_form : ∀ i v w, P.traceForm (column i v) (column i w) = star v ⬝ᵥ w
  column_mul : ∀ a i v, column i (equiv a i *ᵥ v) = a * column i v

private theorem exists_block_coordinates {r : ℕ} {n : Fin r → ℕ}
    (e : P.Range ≃ₐ[ℂ] ∀ i, ComplexMatrix (n i)) (i : Fin r) [NeZero (n i)] :
    ∃ (ψ : ComplexMatrix (n i) ≃ₐ[ℂ] ComplexMatrix (n i))
      (j : (Fin (n i) → ℂ) →ₗ[ℂ] P.Range),
      (∀ v w, P.traceForm (j v) (j w) = star v ⬝ᵥ w) ∧
      (∀ a v, j (ψ (e a i) *ᵥ v) = a * j v) ∧
      (∀ a, ψ (e (star a) i) = (ψ (e a i)).conjTranspose) := by
  classical
  let W := Fin (n i) → ℂ
  let q : W := Pi.single (0 : Fin (n i)) 1
  let E : W →ₗ[ℂ] (∀ k, ComplexMatrix (n k)) :=
    { toFun := fun v => Pi.single i (vecMulVec v q)
      map_add' := fun v w => by rw [Matrix.add_vecMulVec, Pi.single_add]
      map_smul' := fun c v => by
        change (Pi.single i (vecMulVec (c • v) q) : ∀ k, ComplexMatrix (n k)) =
          c • (Pi.single i (vecMulVec v q) : ∀ k, ComplexMatrix (n k))
        rw [Matrix.smul_vecMulVec, Pi.single_smul] }
  let em := e.symm.toLinearMap.comp E
  have he (v : W) : (e (em v)) i = vecMulVec v q := by
    change (e (e.symm (Pi.single i (vecMulVec v q)))) i = _
    rw [e.apply_symm_apply, Pi.single_eq_same]
  have hem : Function.Injective em := by
    intro v w h
    have hh : vecMulVec v q = vecMulVec w q := (he v).symm.trans ((congrArg (fun a => e a i) h).trans (he w))
    funext k
    simpa [Matrix.vecMulVec, q] using congrArg (fun M : ComplexMatrix (n i) => M k 0) hh
  have hMul (a : P.Range) (v : W) : em (e a i *ᵥ v) = a * em v := by
    apply e.injective
    funext k
    rw [map_mul]
    by_cases h : k = i
    · subst k
      rw [he, Pi.mul_apply, he, Matrix.mul_vecMulVec]
    · change (e (e.symm (Pi.single i (vecMulVec (e a i *ᵥ v) q)))) k =
        e a k * (e (e.symm (Pi.single i (vecMulVec v q)))) k
      rw [e.apply_symm_apply, e.apply_symm_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Matrix.mul_zero]
  let C := P.traceInnerCore em hem
  let Cpre : PreInnerProductSpace.Core ℂ W := { C with }
  let normedW : NormedAddCommGroup W := C.toNormedAddCommGroup
  let semiW : SeminormedAddCommGroup W := normedW.toSeminormedAddCommGroup
  let innerW : @InnerProductSpace ℂ W _ semiW := InnerProductSpace.ofCore Cpre
  let b : OrthonormalBasis (Fin (n i)) ℂ W := (stdOrthonormalBasis ℂ W).reindex
    (finCongr (by simp [W]))
  let ψ : ComplexMatrix (n i) ≃ₐ[ℂ] ComplexMatrix (n i) :=
    Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixOrthonormal b).toAlgEquiv
  let c : (Fin (n i) → ℂ) ≃ₗ[ℂ] W := b.toBasis.equivFun.symm
  let j := em.comp c.toLinearMap
  have hC : ∀ v, b.repr (c v) = WithLp.toLp 2 v := by
    intro v
    apply WithLp.ofLp_injective 2
    exact b.toBasis.equivFun.apply_symm_apply v
  refine ⟨ψ, j, ?_, ?_, ?_⟩
  · intro v w
    have h := b.repr.inner_map_map (c v) (c w)
    rw [hC, hC] at h
    change ⟪WithLp.toLp 2 v, WithLp.toLp 2 w⟫_ℂ = P.traceForm (j v) (j w) at h
    rw [← h, EuclideanSpace.inner_eq_star_dotProduct]
    exact dotProduct_comm w (star v)
  · intro a v
    let A : W →ₗ[ℂ] W := Matrix.toLinAlgEquiv' (e a i)
    have h : ψ (e a i) *ᵥ v = b.toBasis.equivFun (A (c v)) := by
      have heq := A.toMatrix_mulVec_repr b.toBasis b.toBasis (c v)
      change LinearMap.toMatrix b.toBasis b.toBasis A *ᵥ b.toBasis.equivFun (c v) =
        b.toBasis.equivFun (A (c v)) at heq
      rw [b.toBasis.equivFun.apply_symm_apply] at heq
      exact heq
    change em (c (ψ (e a i) *ᵥ v)) = a * em (c v)
    rw [h, b.toBasis.equivFun.symm_apply_apply]
    exact hMul a (c v)
  · intro a
    ext k l
    change LinearMap.toMatrixOrthonormal b (Matrix.toLinAlgEquiv' (e (star a) i)) k l =
      star (LinearMap.toMatrixOrthonormal b (Matrix.toLinAlgEquiv' (e a i)) l k)
    rw [LinearMap.toMatrixOrthonormal_apply_apply, LinearMap.toMatrixOrthonormal_apply_apply]
    change P.traceForm (em (b k)) (em (e (star a) i *ᵥ b l)) =
      star (P.traceForm (em (b l)) (em (e a i *ᵥ b k)))
    rw [hMul, hMul, P.traceForm_conj, P.traceForm_mul_left]

theorem exists_starBlocks : ∃ (r : ℕ) (n : Fin r → ℕ), Nonempty (P.BlockCoordinates r n) := by
  classical
  obtain ⟨r, n, hn, ⟨e⟩⟩ := exists_matrix_blocks_of_proper_star P.Range
  choose ψ j hform hmul hstar using fun i =>
    letI := hn i
    P.exists_block_coordinates e i
  let e' := e.trans (AlgEquiv.piCongrRight ψ)
  let Θ : P.Range ≃⋆ₐ[ℂ] ∀ i, ComplexMatrix (n i) :=
    { e' with
      map_star' := fun a => funext fun i => hstar i a
      map_smul' := fun c a => map_smul e' c a }
  exact ⟨r, n, ⟨⟨hn, Θ, j, hform, fun a i v => hmul i a v⟩⟩⟩

end FiniteMemory.UnitalCPProjection
