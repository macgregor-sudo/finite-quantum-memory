module

public import FiniteMemory.Lift.SlicePivots
public import FiniteMemory.Lift.Identity

/-! The dimensions, identity, literal trace and dual effects of the projected lift. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential
open scoped Matrix ComplexOrder

private theorem hermitian_product_trace_real {d : ℕ} {A B : ComplexMatrix d}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = (((A * B).trace).re : ℂ) := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have hi := congrArg Complex.im h
  change -(A * B).trace.im = (A * B).trace.im at hi
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    linarith

theorem twelveTraceCertificate_literal_trace (X : twelveSlice) :
    (twelveTraceCertificate * X.val).trace = (albertTrace (twelveProjection X) : ℂ) := by
  rw [hermitian_product_trace_real twelveTraceCertificate_posDef.isHermitian
    (twelveSlice_hermitian X.val X.prop), twelveTraceCertificate_represents_trace]

theorem twelve_dual_factor_literal_trace (q : Albert) (hq : IsPositive q) :
    ∃ Q : ComplexMatrix 12, Q.PosSemidef ∧
      ∀ X : twelveSlice, (Q * X.val).trace = (tracePairing q (twelveProjection X) : ℂ) := by
  obtain ⟨Q,hQ,hpair⟩ := twelve_dual_factor q hq
  refine ⟨Q,hQ,fun X => ?_⟩
  rw [hermitian_product_trace_real hQ.isHermitian (twelveSlice_hermitian X.val X.prop), hpair X]

/-- The exact dimensional and trace assertions of the size-twelve projected lift. -/
theorem twelveProjectedCone_certificate :
    Module.finrank ℝ twelveSlice = 48 ∧
      Module.finrank ℝ (LinearMap.ker twelveProjection) = 21 ∧
      Function.Surjective twelveProjection ∧
      twelveProjection ⟨1,twelveIdentity_mem⟩ = albertUnit ∧
      twelveProjection '' {X : twelveSlice | X.val.PosSemidef} = {x | IsPositive x} ∧
      twelveTraceCertificate.PosDef ∧
      ∀ X : twelveSlice,
        (twelveTraceCertificate * X.val).trace = (albertTrace (twelveProjection X) : ℂ) :=
  ⟨twelveSlice_finrank,twelveProjection_ker_finrank,twelveProjection_surjective,
    twelveProjection_identity,twelveProjection_image_psd,twelveTraceCertificate_posDef,
    twelveTraceCertificate_literal_trace⟩

end FiniteMemory.Lift
