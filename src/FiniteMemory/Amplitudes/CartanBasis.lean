module

public import FiniteMemory.Amplitudes.HighestConstituent
public import Mathlib.LinearAlgebra.Matrix.Basis

@[expose] public section
noncomputable section

open LieAlgebra LieModule Module TauCeti Matrix

namespace FiniteMemory.Amplitudes

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
variable {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

/-- Diagonalize the full Cartan in an arbitrary complex representation, keeping
the genuine weights as the basis labels. Every occurring weight labels at least one column. -/
theorem exists_cartanBasis {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M]
    [LieModule ℂ L M] [FiniteDimensional ℂ M] {d : ℕ} (hd : finrank ℂ M = d) :
    ∃ (b : Basis (Fin d) ℂ M) (w : Fin d → Weight ℂ H M), Function.Surjective w ∧
      ∀ i (t : H), ⁅(t : L), b i⁆ = w i t • b i := by
  classical
  let S (χ : Weight ℂ H M) := (weightSpace M (χ : H → ℂ)).toSubmodule
  let B (χ : Weight ℂ H M) := Module.finBasis ℂ (S χ)
  let I := (χ : Weight ℂ H M) × Fin (finrank ℂ (S χ))
  let hint := isInternal_weightSpace ℂ H M
  let bs : Basis I ℂ M := hint.collectedBasis B
  let e : I ≃ Fin d := Fintype.equivFinOfCardEq (by rw [← hd, finrank_eq_card_basis bs])
  refine ⟨bs.reindex e, fun i => (e.symm i).1, ?_, ?_⟩
  · intro χ
    have hn : Nontrivial (S χ) := Submodule.nontrivial_iff_ne_bot.mpr (by
      change (weightSpace M (χ : H → ℂ)).toSubmodule ≠ ⊥
      rw [← genWeightSpace_eq_weightSpace]
      intro he
      apply χ.genWeightSpace_ne_bot
      exact LieSubmodule.toSubmodule_injective he)
    let j : Fin (finrank ℂ (S χ)) := ⟨0, Module.finrank_pos⟩
    exact ⟨e ⟨χ,j⟩, by simp⟩
  · intro i t
    rw [Basis.reindex_apply]
    have hm := hint.collectedBasis_mem B (e.symm i)
    exact (mem_genWeightSpace_iff_forall_lie_eq_smul.mp (by
      rw [genWeightSpace_eq_weightSpace]
      exact hm)) t

/-- A Cartan basis on the representation space `ℂ^d` gives invertible matrix columns in
the fixed coordinates used on the range of the minimal-rank idempotent. -/
theorem basis_eigenMatrix {d : ℕ} (b : Basis (Fin d) ℂ (Fin d → ℂ)) :
    ∃ U : (Matrix (Fin d) (Fin d) ℂ)ˣ, ∀ (A : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ),
      (∀ i, A *ᵥ b i = w i • b i) → A * U.val = U.val * diagonal w := by
  let std := Pi.basisFun ℂ (Fin d)
  let := std.invertibleToMatrix b
  let U := unitOfInvertible (std.toMatrix b)
  refine ⟨U, ?_⟩
  intro A w eig
  ext i j
  change (A * std.toMatrix b) i j = (std.toMatrix b * diagonal w) i j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  have h := congrFun (eig j) i
  simpa [std, Basis.toMatrix_apply, Matrix.mulVec, dotProduct, mul_comm] using h

end FiniteMemory.Amplitudes
