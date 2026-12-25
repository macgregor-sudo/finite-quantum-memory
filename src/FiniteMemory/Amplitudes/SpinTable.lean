module

public import FiniteMemory.Amplitudes.SpinLowBase
public import FiniteMemory.Amplitudes.PhysicalBoost
public import FiniteMemory.Amplitudes.RealOrthogonal

@[expose] public section
namespace FiniteMemory.Amplitudes
open TauCeti Module
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-- The canonical irreducible module of the complexified Lie algebra with the required restriction
is the terminal spin module in odd space-time dimension. -/
theorem oddSpaceTime_halfWeight_row (n : ℕ) (μ : Dual ℂ (typeBDiagonalCartan ℂ (Fin (n+1)))) :
    let b := typeBLieBasis (K := ℂ) n
    letI := b.isCartanSubalgebra
    letI := b.isTriangularizable
    IsDominantIntegral b.base μ →
      (μ (typeBDiagonalCartanBasis (K := ℂ) (0 : Fin (n+1))) = 1/2 ↔
        μ = b.cartanBasis.dualBasis (Fin.last n) ∧ finrank ℂ (irreducibleQuotient b.base μ) = 2^(n+1)) := by
  intro b
  let _ := b.isCartanSubalgebra
  let _ := b.isTriangularizable
  intro hμ
  constructor
  · intro h
    have he := typeB_unique_dominant_half n μ hμ h
    exact ⟨he,he ▸ typeB_irreducible_degree n⟩
  · rintro ⟨rfl,_⟩
    exact terminalSpin_on_firstBoost n

/-- In even space-time dimension the two irreducible modules of the complexified Lie
algebra with the required restriction are the two half-spin modules. Low root ranks use the
coordinates at the two end nodes of the type D
diagram in `low_fork_dominant_half` and `low_fork_extremal_labels`. -/
theorem evenSpaceTime_halfWeight_row (n : ℕ) (hn : 4 ≤ n) (μ : Dual ℂ (typeDDiagonalCartan ℂ (Fin n))) :
    letI := TypeDStd.isKilling_typeD (K := ℂ) n hn
    let b := TypeDStd.lieBasis (K := ℂ) n hn
    letI := b.isCartanSubalgebra
    letI := b.isTriangularizable
    IsDominantIntegral b.base μ →
      (μ (typeDDiagonalCartanBasis (K := ℂ) (⟨0,by omega⟩ : Fin n)) = 1/2 ↔
        (∃ i : Fin n, (i.val = n-2 ∨ i.val = n-1) ∧ μ = b.cartanBasis.dualBasis i) ∧
        finrank ℂ (irreducibleQuotient b.base μ) = 2^(n-1)) := by
  let _ := TypeDStd.isKilling_typeD (K := ℂ) n hn
  intro b
  let _ := b.isCartanSubalgebra
  let _ := b.isTriangularizable
  intro hμ
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := typeD_unique_dominant_half n hn μ hμ h
    exact ⟨⟨j,hj,he⟩,he ▸ typeD_irreducible_degrees n hn j hj⟩
  · rintro ⟨⟨i,hi,rfl⟩,_⟩
    obtain h|h := hi
    · rw [show i = ⟨n-2,by omega⟩ from Fin.ext h]; exact (forkSpin_on_firstBoost n hn).2
    · rw [show i = ⟨n-1,by omega⟩ from Fin.ext h]; exact (forkSpin_on_firstBoost n hn).1

end
end FiniteMemory.Amplitudes
