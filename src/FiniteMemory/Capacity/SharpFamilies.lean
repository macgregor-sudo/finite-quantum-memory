/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Capacity.MatrixFamilies
public import FiniteMemory.Capacity.SpinEmbedding
public import FiniteMemory.Jordan.MatrixFamilyGeometry
public import FiniteMemory.Jordan.SpinFamilyGeometry

@[expose] public section

noncomputable section

namespace FiniteMemory.HermitianMatrixCoordinates

open AlbertSequential
open scoped Quaternion FiniteMemory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : Jordan.EuclideanJordanData E} {n : ℕ}

theorem isLeast_real_embedding_dim (C : HermitianMatrixCoordinates J.product ℝ n) (hJ : J.IsSimple) :
    IsLeast {d : ℕ | Nonempty (FaithfulHermitianJordanEmbedding J.product d)} n :=
  ⟨⟨C.realEmbedding⟩, fun _ ⟨e⟩ => C.matrixSize_le_embedding_dim hJ e⟩

theorem isLeast_complex_embedding_dim (C : HermitianMatrixCoordinates J.product ℂ n) (hJ : J.IsSimple) :
    IsLeast {d : ℕ | Nonempty (FaithfulHermitianJordanEmbedding J.product d)} n :=
  ⟨⟨C.complexEmbedding⟩, fun _ ⟨e⟩ => C.matrixSize_le_embedding_dim hJ e⟩

theorem isLeast_quaternionic_embedding_dim (C : HermitianMatrixCoordinates J.product ℍ[ℝ] n)
    (hn : 2 ≤ n) (hJ : J.IsSimple) :
    IsLeast {d : ℕ | Nonempty (FaithfulHermitianJordanEmbedding J.product d)} (2 * n) :=
  ⟨⟨C.quaternionicEmbedding⟩, fun _ ⟨e⟩ => C.quaternionic_embedding_dim_lower hn hJ e⟩

theorem capacity_eq_matrixSize {K : Type*} [DivisionRing K] [StarRing K] [Algebra ℝ K] [StarModule ℝ K]
    (C : HermitianMatrixCoordinates J.product K n) : J.capacity = n :=
  J.capacity_eq_rank.trans C.rank_eq_matrixSize

end FiniteMemory.HermitianMatrixCoordinates

namespace AlbertSequential.SpinFactorCoordinates

open FiniteMemory.Jordan Module

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {J : EuclideanJordanData E}

theorem isLeast_embedding_dim [FiniteDimensional ℝ W] (S : SpinFactorCoordinates J.product W)
    (hW : 2 ≤ finrank ℝ W) (hJ : J.IsSimple) :
    IsLeast {d : ℕ | Nonempty (FaithfulHermitianJordanEmbedding J.product d)} (2 ^ (finrank ℝ W / 2)) :=
  ⟨S.exists_sharpEmbedding hW, fun _ ⟨e⟩ => S.embedding_dim_lower (by omega) hJ e⟩

theorem capacity_eq_two [Nontrivial W] (S : SpinFactorCoordinates J.product W) : J.capacity = 2 :=
  J.capacity_eq_rank.trans S.rank_eq_two

end AlbertSequential.SpinFactorCoordinates
