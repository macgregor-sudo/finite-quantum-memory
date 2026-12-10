/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Capacity.EmbeddingBound

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan.EuclideanJordanData

open AlbertSequential Module
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {d : ℕ} (ι : FaithfulHermitianJordanEmbedding J.product d)

theorem embedding_lower_bound {x : E} {ε : ℝ} (h : x - ε • J.unit ∈ J.cone) :
    (ι.map x - ε • (1 : ComplexMatrix d)).PosSemidef := by
  have hp := embedding_posSemidef ι h
  rwa [map_sub, map_smul, ι.unit] at hp

def embeddingTracePairing : ComplexMatrix d →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  (((LinearMap.mul ℝ (ComplexMatrix d)).compr₂ (matrixTraceLinear d)).compl₂ ι.map)

/-- The scaled trace adjoint extends to all matrices. Its restriction to the Hermitian
matrices is the equivariant positive retraction onto the Jordan algebra. -/
def embeddingAdjoint : ComplexMatrix d →ₗ[ℝ] E :=
  (J.traceBilinForm.toDual J.traceBilinForm_nondegenerate).symm.toLinearMap.comp
    (((d : ℝ) / J.rank)⁻¹ • embeddingTracePairing ι)

theorem embeddingAdjoint_pairing (X : ComplexMatrix d) (y : E) :
    J.traceForm (embeddingAdjoint ι X) y = ((d : ℝ) / J.rank)⁻¹ * matrixTrace (X * ι.map y) := by
  let f := (((d : ℝ) / J.rank)⁻¹ • embeddingTracePairing ι) X
  change J.traceBilinForm ((J.traceBilinForm.toDual J.traceBilinForm_nondegenerate).symm f) y = _
  rw [LinearMap.BilinForm.apply_toDual_symm_apply]
  rfl

theorem embeddingAdjoint_embed (hJ : J.IsSimple) (x : E) : embeddingAdjoint ι (ι.map x) = x := by
  apply sub_eq_zero.mp
  apply J.traceBilinForm_nondegenerate.1
  intro y
  have hcoe : ((d : ℝ) / (J.rank : ℝ)) ≠ 0 :=
    (div_pos (Nat.cast_pos.mpr (embedding_dim_pos ι hJ)) (Nat.cast_pos.mpr (rank_pos_of_simple hJ))).ne'
  rw [map_sub, LinearMap.sub_apply, traceBilinForm_apply, traceBilinForm_apply,
    embeddingAdjoint_pairing, embedding_gram ι hJ, ← mul_assoc, inv_mul_cancel₀ hcoe, one_mul, sub_self]

private theorem trace_product_nonnegative {X Y : ComplexMatrix d}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) : 0 ≤ matrixTrace (X * Y) := by
  obtain ⟨B, hY⟩ := AlbertSequential.exists_complexPositiveFactor hy
  have ht := matrixTrace_nonneg (hx.mul_mul_conjTranspose_same B.conjTranspose)
  rw [Matrix.conjTranspose_conjTranspose] at ht
  rw [hY, matrixTrace, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact ht

theorem embeddingAdjoint_preserves_cone {X : ComplexMatrix d} (hX : X.PosSemidef) :
    embeddingAdjoint ι X ∈ J.cone := by
  apply (J.cone_selfDual _).mpr
  intro y hy
  rw [embeddingAdjoint_pairing]
  exact mul_nonneg (inv_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (trace_product_nonnegative hX (embedding_posSemidef ι hy))

theorem embeddingAdjoint_image_cone (hJ : J.IsSimple) :
    (embeddingAdjoint ι) '' {X : ComplexMatrix d | X.PosSemidef} = J.cone := by
  ext x
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact embeddingAdjoint_preserves_cone ι hX
  · intro hx
    exact ⟨ι.map x, embedding_posSemidef ι hx, embeddingAdjoint_embed ι hJ x⟩

theorem embeddingAdjoint_equivariant (g : End ℝ E) (V : ComplexMatrix d)
    (hV : ∀ y, ι.map (J.traceAdjoint g y) = V.conjTranspose * ι.map y * V) (X : ComplexMatrix d) :
    embeddingAdjoint ι (matrixCongruence V X) = g (embeddingAdjoint ι X) := by
  apply sub_eq_zero.mp
  apply J.traceBilinForm_nondegenerate.1
  intro y
  have ha := J.traceAdjoint_pair (J.traceAdjoint g) (embeddingAdjoint ι X) y
  rw [J.traceAdjoint_involutive] at ha
  rw [map_sub, LinearMap.sub_apply, traceBilinForm_apply, traceBilinForm_apply, ha,
    embeddingAdjoint_pairing, embeddingAdjoint_pairing, hV, matrixCongruence_apply]
  simp only [matrixTrace, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm V]
  simp only [Matrix.mul_assoc, sub_self]

end FiniteMemory.Jordan.EuclideanJordanData
