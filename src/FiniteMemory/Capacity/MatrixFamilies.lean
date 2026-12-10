/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Stationary.EmbeddingTrace
public import Mathlib.Algebra.Star.Module
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import TauCeti.Algebra.Quaternion.ComplexMatrix

@[expose] public section

noncomputable section

namespace FiniteMemory

open AlbertSequential
open scoped Quaternion

scoped instance quaternionStarModule : StarModule ℝ ℍ[ℝ] where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

open scoped FiniteMemory

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : UnitalJordanProduct E}

/-- Exact coordinates in the full self-adjoint matrix Jordan algebra over the coefficient ring. -/
structure HermitianMatrixCoordinates (P : UnitalJordanProduct E) (K : Type*) [Ring K]
    [StarRing K] [Algebra ℝ K] [StarModule ℝ K] (n : ℕ) where
  coordinates : E ≃ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) K)
  unit : (coordinates P.unit : Matrix (Fin n) (Fin n) K) = 1
  product : ∀ x y, (coordinates (P.product x y) : Matrix (Fin n) (Fin n) K) =
    (1 / 2 : ℝ) • ((coordinates x : Matrix (Fin n) (Fin n) K) * coordinates y +
      (coordinates y : Matrix (Fin n) (Fin n) K) * coordinates x)

namespace HermitianMatrixCoordinates

variable {K : Type*} [Ring K] [StarRing K] [Algebra ℝ K] [StarModule ℝ K] {n d : ℕ}

/-- Entrywise extension of a real star-algebra morphism to square matrices. -/
def starMapMatrix {B : Type*} [Ring B] [StarRing B] [Algebra ℝ B] [StarModule ℝ B]
    (f : K →⋆ₐ[ℝ] B) (n : ℕ) : Matrix (Fin n) (Fin n) K →⋆ₐ[ℝ] Matrix (Fin n) (Fin n) B where
  __ := f.toAlgHom.mapMatrix
  map_star' X := by
    ext i j
    exact map_star f (X j i)

omit [StarModule ℝ K] in
theorem starMapMatrix_injective {B : Type*} [Ring B] [StarRing B] [Algebra ℝ B] [StarModule ℝ B]
    {f : K →⋆ₐ[ℝ] B} (hf : Function.Injective f) (n : ℕ) : Function.Injective (starMapMatrix f n) := by
  intro X Y h
  ext i j
  exact hf (congrArg (fun Z : Matrix (Fin n) (Fin n) B => Z i j) h)

def embeddingOfStarMap (C : HermitianMatrixCoordinates P K n)
    (F : Matrix (Fin n) (Fin n) K →⋆ₐ[ℝ] ComplexMatrix d) (hF : Function.Injective F) :
    FaithfulHermitianJordanEmbedding P d where
  map := F.toLinearMap.comp ((selfAdjoint.submodule ℝ _).subtype.comp C.coordinates.toLinearMap)
  injective := hF.comp (Subtype.coe_injective.comp C.coordinates.injective)
  hermitian x := by
    change star (F (C.coordinates x)) = F (C.coordinates x)
    rw [← map_star, (C.coordinates x).property]
  unit := by
    change F (C.coordinates P.unit) = 1
    rw [C.unit, map_one]
  jordan x y := by
    change F (C.coordinates (P.product x y)) = (1 / 2 : ℝ) •
      (F (C.coordinates x) * F (C.coordinates y) + F (C.coordinates y) * F (C.coordinates x))
    rw [C.product, map_smul, map_add, map_mul, map_mul]

def realEmbedding (C : HermitianMatrixCoordinates P ℝ n) : FaithfulHermitianJordanEmbedding P n :=
  C.embeddingOfStarMap (starMapMatrix (RCLike.ofRealStarAlgHom (K := ℂ)) n)
    (starMapMatrix_injective (Complex.ofReal_injective) n)

def complexEmbedding (C : HermitianMatrixCoordinates P ℂ n) : FaithfulHermitianJordanEmbedding P n :=
  C.embeddingOfStarMap (StarAlgHom.id ℝ _) Function.injective_id

def flattenQuaternionBlocks (n : ℕ) : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) ℂ) ≃⋆ₐ[ℝ]
    ComplexMatrix (2 * n) := by
  let e : (Fin n × Fin 2) ≃ Fin (2 * n) := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let f := (Matrix.compAlgEquiv (Fin n) (Fin 2) ℂ ℝ).trans (Matrix.reindexAlgEquiv ℝ ℂ e)
  exact { f with
    map_smul' := map_smul f
    map_star' := by intro X; ext i j; rfl }

/-- The quaternionic coordinates use the two-dimensional complex representation of
each scalar quaternion, so the full block realization has dimension twice the rank. -/
def quaternionicEmbedding (C : HermitianMatrixCoordinates P ℍ[ℝ] n) :
    FaithfulHermitianJordanEmbedding P (2 * n) :=
  C.embeddingOfStarMap
    ((flattenQuaternionBlocks n).toStarAlgHom.comp (starMapMatrix Quaternion.toComplexMatrix n))
    ((flattenQuaternionBlocks n).injective.comp (starMapMatrix_injective Quaternion.toComplexMatrix_injective n))

end HermitianMatrixCoordinates
end FiniteMemory
