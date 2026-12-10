module

public import FiniteMemory.Lift.Trace
public import Interfaces.InstrumentsAndCompactness

/-! A single matrix normalization gives density matrices for all states. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential
open scoped Matrix ComplexOrder MatrixOrder

private theorem gauge_preserves_pairing {S T X Q : ComplexMatrix 12} (hTS : T * S = 1) :
    ((Tᴴ * Q * T) * (S * X * Sᴴ)).trace = (Q * X).trace := by
  have hconj : Sᴴ * Tᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hTS, Matrix.conjTranspose_one]
  calc
    ((Tᴴ * Q * T) * (S * X * Sᴴ)).trace =
        ((Tᴴ * Q) * ((T * S) * (X * Sᴴ))).trace := by simp only [Matrix.mul_assoc]
    _ = ((Tᴴ * Q) * (X * Sᴴ)).trace := by rw [hTS, one_mul]
    _ = (((Sᴴ * Tᴴ) * Q) * X).trace := by
      rw [← Matrix.mul_assoc (Tᴴ * Q) X Sᴴ, Matrix.trace_mul_comm _ Sᴴ]
      simp only [Matrix.mul_assoc]
    _ = (Q * X).trace := by rw [hconj, one_mul]

theorem gauge_trace {S X : ComplexMatrix 12} (hS : S.IsHermitian)
    (hE : S * S = twelveTraceCertificate) :
    (S * X * Sᴴ).trace = (twelveTraceCertificate * X).trace := by
  rw [hS.eq, Matrix.trace_mul_comm (S * X) S, ← Matrix.mul_assoc, hE]

/-- An invertible Hermitian square root of the common trace form and its inverse. -/
theorem exists_twelve_trace_gauge :
    ∃ S T : ComplexMatrix 12, S.IsHermitian ∧ S * S = twelveTraceCertificate ∧ T * S = 1 := by
  let S := CFC.sqrt twelveTraceCertificate
  have hSpos : S.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg twelveTraceCertificate)
  have hSS : S * S = twelveTraceCertificate :=
    CFC.sqrt_mul_sqrt_self twelveTraceCertificate twelveTraceCertificate_posDef.posSemidef.nonneg
  have hSun : IsUnit S := by
    apply isUnit_of_mul_isUnit_left (y := S)
    rw [hSS]
    exact twelveTraceCertificate_posDef.isUnit
  obtain ⟨U,hU⟩ := hSun
  let T : ComplexMatrix 12 := (↑U⁻¹ : ComplexMatrix 12)
  have hTS : T * S = 1 := by
    rw [← hU]
    exact U.inv_mul
  exact ⟨S, T, hSpos.isHermitian, hSS, hTS⟩

/-- One pair of independently chosen matrices for every normalized state and
every positive element, with the state matrix of trace one. -/
theorem twelve_density_gauge :
    ∃ (σ : {x : Albert // IsDensity x} → ComplexMatrix 12)
      (M : {q : Albert // IsPositive q} → ComplexMatrix 12),
      (∀ x, IsMatrixDensity (σ x)) ∧ (∀ q, (M q).PosSemidef) ∧
      ∀ q x, ((M q * σ x).trace).re = tracePairing q.val x.val := by
  classical
  obtain ⟨S,T,hS,hSS,hTS⟩ := exists_twelve_trace_gauge
  have hQ (q : {x : Albert // IsPositive x}) := twelve_dual_factor q.val q.property
  choose Q hQ hpair using hQ
  have hR (x : {p : Albert // IsDensity p}) :
      ∃ X : twelveSlice, X.val.PosSemidef ∧ twelveProjection X = x.val := by
    have hx : x.val ∈ twelveProjection '' {X : twelveSlice | X.val.PosSemidef} := by
      rw [twelveProjection_image_psd]
      exact x.property.1
    exact hx
  choose R hR hproj using hR
  refine ⟨fun x => S * (R x).val * Sᴴ, fun q => Tᴴ * Q q * T, ?_, ?_, ?_⟩
  · intro x
    have hPSD : (S * (R x).val * Sᴴ).PosSemidef :=
      (hR x).mul_mul_conjTranspose_same S
    refine ⟨hPSD, ?_⟩
    apply Complex.ext
    · rw [gauge_trace hS hSS, twelveTraceCertificate_represents_trace, hproj]
      exact x.property.2
    · exact (Complex.nonneg_iff.mp hPSD.trace_nonneg).2.symm
  · intro q
    exact (hQ q).conjTranspose_mul_mul_same T
  · intro q x
    rw [gauge_preserves_pairing hTS, hpair q (R x), hproj x]

end FiniteMemory.Lift
