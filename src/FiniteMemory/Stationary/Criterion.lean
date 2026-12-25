/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Amplitudes.HermitianJordanCorner
public import FiniteMemory.Capacity.OperatorEmbedding
public import FiniteMemory.Stationary.Dimension

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan.EuclideanJordanData

open AlbertSequential Amplitudes Module Tools
open scoped Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : EuclideanJordanData E)
variable {A ι : Type*} [Fintype ι] [DecidableEq ι] {p : WordLaw A} (L : LinearModel p E)

/-- Necessity uses every given finite CP realization, including ones with no normalization
or stationarity assumed. The matrix size of the Hermitian constituent fits in the input size. -/
theorem embedding_of_finiteRealization {d : ℕ} (hJ : J.IsSimple) (hr : 2 ≤ J.rank)
    (b : Basis ι ℝ E) (hdense : L.DenseWordUnitsIn b J.coneGroup) (hm : L.Minimal)
    (Q : CPRealization p d) : ∃ m ≤ d, Nonempty (FaithfulHermitianJordanEmbedding J.product m) := by
  obtain ⟨F⟩ := Classical.choose_spec J.exists_frame
  obtain ⟨T, hTd, ht⟩ := J.realization_contains_hermitianJordanConstituent F hr hJ L hm b hdense Q
  obtain ⟨U, hF, hUU, hLeast, ⟨C⟩⟩ := T.semigroup.exists_least_rank_blockCorner
  obtain ⟨H⟩ := ht U hF hUU hLeast C
  let m := finrank ℂ H.W
  let s := transportAction H.basis (restrictAction (C.blockRepresentation H.r H.k) H.W H.invariant)
  let φ := J.representationCandidate hJ s
  obtain ⟨hInj, hUnit, hJordan⟩ := H.jordan
  let bH := EuclideanSpace.basisFun (Fin m) ℂ
  have hSelfAdjoint (x : E) : (φ x).IsSymmetric := J.representationCandidate_symmetric hJ s H.compatible x
  let j := FaithfulHermitianJordanEmbedding.ofSymmetricLinearMap bH φ hInj hUnit hJordan hSelfAdjoint
  exact ⟨m, H.dimension.1.trans (H.dimension.2.trans hTd), ⟨j⟩⟩

variable [Fintype A]

/-- In any given finite dimension, the existence criterion is a Jordan representation of size at
most that dimension. The reverse implication can use a normalized stationary CP realization. -/
theorem finiteRealization_iff_embedding_le {d : ℕ} (hJ : J.IsSimple) (hr : 2 ≤ J.rank)
    (b : Basis ι ℝ E) (hdense : L.DenseWordUnitsIn b J.coneGroup) (hm : L.Minimal)
    (hLetters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ), 0 < c ∧ g ∈ J.coneGroup ∧ L.letter a = c • g.val)
    (hN : p.Normalized) (hS : p.Stationary) :
    Nonempty (CPRealization p d) ↔ ∃ m ≤ d, Nonempty (FaithfulHermitianJordanEmbedding J.product m) := by
  constructor
  · rintro ⟨Q⟩
    exact J.embedding_of_finiteRealization L hJ hr b hdense hm Q
  · rintro ⟨m, hmd, ⟨j⟩⟩
    obtain ⟨Q, _, _⟩ := J.exists_normalized_stationary_of_dense_embedding_le L j hJ b hdense hLetters hm hN hS hmd
    exact ⟨Q⟩

theorem least_finiteRealization_of_least_embedding {d : ℕ} (hJ : J.IsSimple) (hr : 2 ≤ J.rank)
    (b : Basis ι ℝ E) (hdense : L.DenseWordUnitsIn b J.coneGroup) (hm : L.Minimal)
    (hLetters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ), 0 < c ∧ g ∈ J.coneGroup ∧ L.letter a = c • g.val)
    (hN : p.Normalized) (hS : p.Stationary)
    (hLeast : IsLeast {m : ℕ | Nonempty (FaithfulHermitianJordanEmbedding J.product m)} d) :
    IsLeast {k : ℕ | Nonempty (CPRealization p k)} d ∧ ∃ Q : CPRealization p d, Q.Normalized ∧ Q.Stationary := by
  obtain ⟨j⟩ := hLeast.1
  obtain ⟨Q, hQN, hQS⟩ := J.exists_normalized_stationary_of_dense_embedding L j hJ b hdense hLetters hm hN hS
  refine ⟨⟨⟨Q⟩, ?_⟩, Q, hQN, hQS⟩
  rintro k ⟨R⟩
  obtain ⟨m, hmk, hj⟩ := J.embedding_of_finiteRealization L hJ hr b hdense hm R
  exact (hLeast.2 hj).trans hmk

end FiniteMemory.Jordan.EuclideanJordanData
