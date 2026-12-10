module

public import FiniteMemory.Amplitudes.SpinCartan

@[expose] public section

namespace FiniteMemory.Amplitudes
open LieAlgebra.Orthogonal
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

def reindexSO {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) : so ι ℂ ≃ₗ⁅ℂ⁆ so κ ℂ := by
  let a := Matrix.reindexAlgEquiv ℂ ℂ e
  apply (skewAdjointMatricesLieSubalgebraEquivTranspose (1 : Matrix ι ι ℂ) a
    (Matrix.transpose_reindex _ _)).trans
  apply LieEquiv.ofEq
  rw [map_one]
  rfl

/-- The complex solutions of the Lorentz skew-adjoint equation are the
split odd orthogonal matrix Lie algebra, in every odd space-time dimension. -/
def lorentzComplexB (k : ℕ) :
    so' Unit (Fin (2*k)) ℂ ≃ₗ⁅ℂ⁆ typeB (Fin k) ℂ := by
  let e : (Unit ⊕ Fin (2*k)) ≃ ((Unit ⊕ Fin k) ⊕ Fin k) :=
    Fintype.equivOfCardEq (by simp; omega)
  exact (((soIndefiniteEquiv _ _ ℂ Complex.I_mul_I).trans (reindexSO e)).trans
    (soIndefiniteEquiv _ _ ℂ Complex.I_mul_I).symm).trans (typeBEquivSo' _ ℂ).symm

/-- The even space-time case includes the low-rank split algebras D₂ and D₃. -/
def lorentzComplexD (k : ℕ) (hk : 0 < k) :
    so' Unit (Fin (2*k-1)) ℂ ≃ₗ⁅ℂ⁆ typeD (Fin k) ℂ := by
  let e : (Unit ⊕ Fin (2*k-1)) ≃ (Fin k ⊕ Fin k) :=
    Fintype.equivOfCardEq (by simp; omega)
  exact (((soIndefiniteEquiv _ _ ℂ Complex.I_mul_I).trans (reindexSO e)).trans
    (soIndefiniteEquiv _ _ ℂ Complex.I_mul_I).symm).trans (typeDEquivSo' _ ℂ).symm

end
end FiniteMemory.Amplitudes
