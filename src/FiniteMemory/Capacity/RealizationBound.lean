/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Capacity.EmbeddingBound
public import FiniteMemory.Stationary.Criterion

@[expose] public section

namespace FiniteMemory.Jordan.EuclideanJordanData

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : EuclideanJordanData E)
variable {A ι : Type*} [Fintype ι] [DecidableEq ι] {p : WordLaw A} (L : LinearModel p E)

/-- Every CP realization of a function with a minimal Zariski-dense quasi-realization on a simple
algebra of rank at least two has size at least that rank (the largest
number of perfectly distinguishable states). The CP realization and the function need no
stationarity or normalization hypothesis. -/
theorem capacity_le_finiteRealization {d : ℕ} (hJ : J.IsSimple) (hr : 2 ≤ J.rank)
    (b : Basis ι ℝ E) (hdense : L.DenseWordUnitsIn b J.coneGroup) (hm : L.Minimal)
    (C : CPRealization p d) : J.capacity ≤ d := by
  obtain ⟨m, hmd, ⟨j⟩⟩ := J.embedding_of_finiteRealization L hJ hr b hdense hm C
  exact (capacity_le_embedding_dim j hJ).trans hmd

theorem rank_le_finiteRealization {d : ℕ} (hJ : J.IsSimple) (hr : 2 ≤ J.rank)
    (b : Basis ι ℝ E) (hdense : L.DenseWordUnitsIn b J.coneGroup) (hm : L.Minimal)
    (C : CPRealization p d) : J.rank ≤ d := by
  simpa only [J.capacity_eq_rank] using J.capacity_le_finiteRealization L hJ hr b hdense hm C

end FiniteMemory.Jordan.EuclideanJordanData
