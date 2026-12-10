module

public import TauCeti.RepresentationTheory.Spin.Polarization.TypeB.Fundamental
public import TauCeti.RepresentationTheory.Spin.Polarization.TypeD.Fundamental
public import Mathlib.Tactic

@[expose] public section

namespace FiniteMemory.Amplitudes
open TauCeti

theorem terminalSpin_on_firstBoost (n : ℕ) :
    (typeBLieBasis (K := ℂ) n).cartanBasis.dualBasis (Fin.last n)
      (typeBDiagonalCartanBasis (K := ℂ) (0 : Fin (n+1))) = 1 / 2 := by
  rw [← SpinPolarizationData.typeBWeightEquiv_spinWeight_univ]
  rw [← typeBWeightEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  simp

theorem forkSpin_on_firstBoost (n : ℕ) (hn : 4 ≤ n) :
    let H := typeDDiagonalCartanBasis (K := ℂ) (⟨0, by omega⟩ : Fin n)
    let ω := (TypeDStd.lieBasis (K := ℂ) n hn).cartanBasis.dualBasis
    ω ⟨n-1,by omega⟩ H = 1/2 ∧ ω ⟨n-2,by omega⟩ H = 1/2 := by
  dsimp only
  rw [← typeDWeightEquiv_spinWeight_univ hn, ← typeDWeightEquiv_spinWeight_univ_erase_last hn]
  rw [← typeDWeightEquiv_symm_apply,LinearEquiv.symm_apply_apply,
    ← typeDWeightEquiv_symm_apply,LinearEquiv.symm_apply_apply]
  have h : (⟨0,by omega⟩ : Fin n) ≠ ⟨n-1,by omega⟩ := by
    intro e
    have := congrArg Fin.val e
    dsimp at this
    omega
  simp [h]

end FiniteMemory.Amplitudes
