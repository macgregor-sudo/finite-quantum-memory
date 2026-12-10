module

public import FiniteMemory.Amplitudes.SpinFork
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Odd
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Even
public import TauCeti.RepresentationTheory.Spin.Dimension

@[expose] public section

namespace FiniteMemory.Amplitudes
open TauCeti Module
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

theorem typeB_irreducible_degree (n : ℕ) :
    let b := typeBLieBasis (K := ℂ) n
    letI := b.isCartanSubalgebra
    letI := b.isTriangularizable
    finrank ℂ (irreducibleQuotient b.base (b.cartanBasis.dualBasis (Fin.last n))) = 2^(n+1) := by
  intro b
  let _ := b.isCartanSubalgebra
  let _ := b.isTriangularizable
  let P := splitOddPolarization ℂ (n+1)
  let f := splitOddBasis ℂ (n+1)
  let ρ := P.typeBSpinLieRep f (splitOddRemainderOne ℂ (n+1)) (splitOddForm_remainderOne ℂ (n+1))
  let _ := LieRingModule.compLieHom (ExteriorAlgebra ℂ P.W) ρ
  let _ := LieModule.compLieHom (ExteriorAlgebra ℂ P.W) ρ
  obtain ⟨e⟩ := P.nonempty_lieModuleEquiv_typeBSpin_irreducibleQuotient f
    (splitOddRemainderOne ℂ (n+1)) (splitOddForm_remainderOne ℂ (n+1))
  rw [← e.toLinearEquiv.finrank_eq]
  change finrank ℂ (CliffordAlgebra (0 : QuadraticForm ℂ P.W)) = _
  rw [CliffordAlgebra.finrank_eq_two_pow, Module.finrank_eq_card_basis f,Fintype.card_fin]

theorem typeD_irreducible_degrees (n : ℕ) (hn : 4 ≤ n) :
    letI := TypeDStd.isKilling_typeD (K := ℂ) n hn
    let b := TypeDStd.lieBasis (K := ℂ) n hn
    letI := b.isCartanSubalgebra
    letI := b.isTriangularizable
    ∀ i : Fin n, (i.val = n-2 ∨ i.val = n-1) →
      finrank ℂ (irreducibleQuotient b.base (b.cartanBasis.dualBasis i)) = 2^(n-1) := by
  let _ := TypeDStd.isKilling_typeD (K := ℂ) n hn
  intro b
  let _ := b.isCartanSubalgebra
  let _ := b.isTriangularizable
  let P := splitEvenPolarization ℂ n
  let f := splitEvenBasis ℂ n
  have hp := finrank_spinPlus P
  have hm := finrank_spinMinus P (splitEvenPolarization_W_ne_bot (K := ℂ) (by omega : n ≠ 0))
  rw [Module.finrank_eq_card_basis f,Fintype.card_fin] at hp hm
  let ρp := P.typeDSpinPlusLieRep f (splitEvenPolarization_line ℂ n)
  let ρm := P.typeDSpinMinusLieRep f (splitEvenPolarization_line ℂ n)
  let _ := LieRingModule.compLieHom (spinPlus _ P) ρp
  let _ := LieModule.compLieHom (spinPlus _ P) ρp
  let _ := LieRingModule.compLieHom (spinMinus _ P) ρm
  let _ := LieModule.compLieHom (spinMinus _ P) ρm
  intro i hi
  rcases hi with h|h
  · rw [show i = ⟨n-2,by omega⟩ from Fin.ext h]
    rcases Nat.even_or_odd n with h|h
    · obtain ⟨e⟩ := P.nonempty_lieModuleEquiv_typeDSpinMinus_irreducibleQuotient_penultimate_of_even
        f hn (splitEvenPolarization_line ℂ n) h
      exact e.toLinearEquiv.finrank_eq.symm.trans hm
    · obtain ⟨e⟩ := P.nonempty_lieModuleEquiv_typeDSpinPlus_irreducibleQuotient_penultimate_of_odd
        f hn (splitEvenPolarization_line ℂ n) h
      exact e.toLinearEquiv.finrank_eq.symm.trans hp
  · rw [show i = ⟨n-1,by omega⟩ from Fin.ext h]
    rcases Nat.even_or_odd n with h|h
    · obtain ⟨e⟩ := P.nonempty_lieModuleEquiv_typeDSpinPlus_irreducibleQuotient_terminal_of_even
        f hn (splitEvenPolarization_line ℂ n) h
      exact e.toLinearEquiv.finrank_eq.symm.trans hp
    · obtain ⟨e⟩ := P.nonempty_lieModuleEquiv_typeDSpinMinus_irreducibleQuotient_terminal_of_odd
        f hn (splitEvenPolarization_line ℂ n) h
      exact e.toLinearEquiv.finrank_eq.symm.trans hm

end
end FiniteMemory.Amplitudes
