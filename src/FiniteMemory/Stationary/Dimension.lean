/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Stationary.CommonSign
public import FiniteMemory.Stationary.Padding

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan.EuclideanJordanData

open AlbertSequential Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : EuclideanJordanData E)
variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι] {p : WordLaw A} (L : LinearModel p E)

theorem exists_normalized_stationary_of_dense_embedding_le {d D : ℕ}
    (j : FaithfulHermitianJordanEmbedding J.product d) (hJ : J.IsSimple) (b : Basis ι ℝ E)
    (hdense : L.DenseWordUnitsIn b J.coneGroup)
    (hLetters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ), 0 < c ∧ g ∈ J.coneGroup ∧ L.letter a = c • g.val)
    (hm : L.Minimal) (hN : p.Normalized) (hS : p.Stationary) (hd : d ≤ D) :
    ∃ Q : CPRealization p D, Q.Normalized ∧ Q.Stationary := by
  obtain ⟨Q, hn, hs⟩ := J.exists_normalized_stationary_of_dense_embedding L j hJ b hdense hLetters hm hN hS
  exact Q.exists_normalized_stationary_padding hn hs hd

end FiniteMemory.Jordan.EuclideanJordanData
