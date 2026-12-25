module

public import FiniteMemory.Amplitudes.SpinLowTriples
public import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility

@[expose] public section
namespace FiniteMemory.Amplitudes
open TauCeti Module LieAlgebra.Orthogonal
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-- A genuine finite-dimensional highest vector has nonnegative integral
weights on the fork coroots, also in D₂ and D₃. -/
theorem low_highest_coroot_integral {n : ℕ} (hn : n = 2 ∨ n = 3)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (typeD (Fin n) ℂ) V] [LieModule ℂ (typeD (Fin n) ℂ) V]
    (μ : Dual ℂ (typeDDiagonalCartan ℂ (Fin n))) {v : V} (hv : v ≠ 0)
    (hcartan : ∀ H : typeDDiagonalCartan ℂ (Fin n), ⁅H.val,v⁆ = μ H • v)
    (hpos : ∀ X : typeD (Fin n) ℂ, ⁅(spinHeightCartan n).val,X⁆ = X → ⁅X,v⁆ = 0)
    (i : Fin n) : ∃ k : ℕ, μ (forkCoroot n (by omega) i) = k := by
  obtain ⟨t,ht⟩ := fork_triple_positive n (by omega) hn i
  exact (show t.HasPrimitiveVectorWith v (μ (forkCoroot n (by omega) i)) from
    ⟨hv,hcartan _,hpos _ ht⟩).exists_nat

theorem low_coroot_ext {n : ℕ} (hn : n = 2 ∨ n = 3)
    {μ ν : Dual ℂ (typeDDiagonalCartan ℂ (Fin n))}
    (h : ∀ i, μ (forkCoroot n (by omega) i) = ν (forkCoroot n (by omega) i)) : μ = ν := by
  apply (typeDDiagonalCartanBasis (K := ℂ) (ι := Fin n)).ext
  intro j
  have hb (i : Fin n) : typeDDiagonalCartanBasis (K := ℂ) i =
      typeDDiagonalEquiv (Pi.single i 1) := by apply Subtype.ext; simp
  rw [hb]
  rcases hn with rfl|rfl
  · have h0 := h 0
    have h1 := h 1
    norm_num [forkCoroot] at h0 h1
    fin_cases j
    · change μ (typeDDiagonalEquiv (Pi.single (0 : Fin 2) 1)) = ν (typeDDiagonalEquiv (Pi.single (0 : Fin 2) 1))
      linear_combination (1/2:ℂ) * h0 + (1/2:ℂ) * h1
    · change μ (typeDDiagonalEquiv (Pi.single (1 : Fin 2) 1)) = ν (typeDDiagonalEquiv (Pi.single (1 : Fin 2) 1))
      linear_combination -(1/2:ℂ) * h0 + (1/2:ℂ) * h1
  · have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    norm_num [forkCoroot] at h0 h1 h2
    fin_cases j
    · change μ (typeDDiagonalEquiv (Pi.single (0 : Fin 3) 1)) = ν (typeDDiagonalEquiv (Pi.single (0 : Fin 3) 1))
      linear_combination h0 + (1/2:ℂ) * h1 + (1/2:ℂ) * h2
    · change μ (typeDDiagonalEquiv (Pi.single (1 : Fin 3) 1)) = ν (typeDDiagonalEquiv (Pi.single (1 : Fin 3) 1))
      linear_combination (1/2:ℂ) * h1 + (1/2:ℂ) * h2
    · change μ (typeDDiagonalEquiv (Pi.single (2 : Fin 3) 1)) = ν (typeDDiagonalEquiv (Pi.single (2 : Fin 3) 1))
      linear_combination -(1/2:ℂ) * h1 + (1/2:ℂ) * h2

/-- Low-rank half-boost highest vectors in arbitrary finite modules have the
full absolute highest weight of one of the two explicit half-spin vectors.
Here "absolute" means of the complexified Lie algebra, not restricted. -/
theorem low_half_highest_eq_extremal {n : ℕ} (hn : n = 2 ∨ n = 3)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (typeD (Fin n) ℂ) V] [LieModule ℂ (typeD (Fin n) ℂ) V]
    (μ : Dual ℂ (typeDDiagonalCartan ℂ (Fin n))) {v : V} (hv : v ≠ 0)
    (hcartan : ∀ H : typeDDiagonalCartan ℂ (Fin n), ⁅H.val,v⁆ = μ H • v)
    (hpos : ∀ X : typeD (Fin n) ℂ, ⁅(spinHeightCartan n).val,X⁆ = X → ⁅X,v⁆ = 0)
    (hhalf : μ (typeDDiagonalCartanBasis (K := ℂ) (⟨0,by omega⟩ : Fin n)) = 1/2) :
    μ = typeDWeightEquiv (spinWeight ℂ (Finset.univ : Finset (Fin n))) ∨
      μ = typeDWeightEquiv (spinWeight ℂ (Finset.univ.erase (⟨n-1,by omega⟩ : Fin n))) := by
  obtain ⟨k,hk,hμ⟩ := low_fork_dominant_half n hn μ (low_highest_coroot_integral hn μ hv hcartan hpos) hhalf
  rcases hk with h | h
  · right
    apply low_coroot_ext hn
    intro i
    rw [hμ,show k = ⟨n-2,by omega⟩ from Fin.ext h]
    exact (low_fork_extremal_labels n hn i).2.symm
  · left
    apply low_coroot_ext hn
    intro i
    rw [hμ,show k = ⟨n-1,by omega⟩ from Fin.ext h]
    exact (low_fork_extremal_labels n hn i).1.symm

end
end FiniteMemory.Amplitudes
