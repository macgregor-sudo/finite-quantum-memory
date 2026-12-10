module

public import FiniteMemory.Core.Pairing
public import FiniteCPHankelRank

@[expose] public section

noncomputable section

namespace FiniteMemory

open AlbertSequential
open scoped ComplexOrder

/-- The real trace pairing of Hermitian factors agrees with their ordinary complex trace. -/
theorem hermitian_pairing_trace_real {d : ℕ} {Q R : ComplexMatrix d}
    (hQ : Q.IsHermitian) (hR : R.IsHermitian) :
    (((Q * R).trace.re : ℝ) : ℂ) = (Q * R).trace := by
  have hs : star ((Q * R).trace) = (Q * R).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hQ.eq, hR.eq,
      Matrix.trace_mul_comm]
  have hi : -(Q * R).trace.im = (Q * R).trace.im := by
    simpa using congrArg Complex.im hs
  apply Complex.ext
  · rfl
  · change 0 = (Q * R).trace.im
    linarith

theorem HasPSDFactorization.precompose {I K I' K' : Type*} {table : I → K → ℝ}
    {d : ℕ} (h : HasPSDFactorization table d) (rows : I' → I) (cols : K' → K) :
    HasPSDFactorization (fun i k => table (rows i) (cols k)) d := by
  obtain ⟨Q, R, hQ, hR, he⟩ := h
  exact ⟨Q ∘ rows, R ∘ cols, fun i => hQ _, fun k => hR _, fun i k => he _ _⟩

/-- A uniform complex PSD factorization bounds the ordinary real rank by d². -/
theorem HasPSDFactorization.rank_le {I K : Type*} [Fintype I] [Fintype K]
    {T : Matrix I K ℝ} {d : ℕ} (h : HasPSDFactorization T d) : T.rank ≤ d ^ 2 := by
  classical
  obtain ⟨Q, R, hQ, _, he⟩ := h
  let rows := (Fintype.equivFin I).symm
  let cols := (Fintype.equivFin K).symm
  let L (k : K) : ComplexMatrix d →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp
    ((Matrix.traceLinearMap (Fin d) ℝ ℂ).comp (LinearMap.mulRight ℝ (R k)))
  have e : T.submatrix rows cols = (fun i j => L (cols j) (Q (rows i))) := by
    ext i j
    exact (he (rows i) (cols j)).symm
  rw [← Matrix.rank_submatrix T rows cols, e]
  exact hermitian_readout_rank_le (fun i => Q (rows i))
    (fun i => (hQ (rows i)).isHermitian) (fun j => L (cols j))

end FiniteMemory
