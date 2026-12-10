module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace FiniteMemory

open scoped ComplexOrder

/-- Independent effect and state factors of a nonnegative function on words over complex
matrices. -/
def HasPSDFactorization {I K : Type*} (table : I → K → ℝ) (d : ℕ) : Prop :=
  ∃ Q : I → Matrix (Fin d) (Fin d) ℂ, ∃ R : K → Matrix (Fin d) (Fin d) ℂ,
    (∀ i, (Q i).PosSemidef) ∧ (∀ k, (R k).PosSemidef) ∧
    ∀ i k, ((Q i * R k).trace).re = table i k

end FiniteMemory
