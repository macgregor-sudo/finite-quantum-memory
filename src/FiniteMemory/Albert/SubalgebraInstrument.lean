module

public import FiniteMemory.Albert.WindowInstrument
public import SuppliedEmbeddingStateTransport
public import SubalgebraCoordsAndLine

/-! A supplied unital Jordan representation by Hermitian matrices gives one CP realization for all
starts. -/

@[expose] public section
noncomputable section

open AlbertSequential AlbertSequential.NativeAnalysis
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace FiniteMemory.Albert

variable {B : NativeJordanSubalgebra} {d : ℕ}

def representative (ι : SuppliedHermitianEmbedding B d) (ρ : Albert) : B.carrier :=
  ι.faithfulEmbedding.traceRepresentative (B.densityFunctional ρ)

private theorem representative_pairing (ι : SuppliedHermitianEmbedding B d) (ρ : Albert)
    (x : B.carrier) : (ι.map (representative ι ρ) * ι.map x).trace.re = tracePairing ρ x :=
  ι.faithfulEmbedding.traceRepresentative_pairing (B.densityFunctional ρ) x

/-- The representing matrix in the Jordan image, using ordinary matrix trace. -/
def subalgebraDensity (ι : SuppliedHermitianEmbedding B d) : Albert →ₗ[ℝ] ComplexMatrix d where
  toFun ρ := ι.map (representative ι ρ)
  map_add' ρ τ := by
    rw [← map_add]
    congr 1
    symm
    apply ι.faithfulEmbedding.traceRepresentative_unique
    intro x
    change (ι.map (representative ι ρ + representative ι τ) * ι.map x).trace.re =
      tracePairing (ρ + τ) x
    rw [map_add, add_mul, Matrix.trace_add, Complex.add_re, representative_pairing,
      representative_pairing, tracePairing_add_left]
  map_smul' r ρ := by
    rw [← map_smul]
    congr 1
    symm
    apply ι.faithfulEmbedding.traceRepresentative_unique
    intro x
    change (ι.map (r • representative ι ρ) * ι.map x).trace.re = tracePairing (r • ρ) x
    rw [map_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re,
      representative_pairing, tracePairing_smul_left, smul_eq_mul]

theorem subalgebraDensity_trace (ι : SuppliedHermitianEmbedding B d) (ρ : Albert) :
    matrixTrace (subalgebraDensity ι ρ) = albertTrace ρ := by
  have h := representative_pairing ι ρ B.restrictedProduct.unit
  have hu : ι.map B.restrictedProduct.unit = 1 := ι.unit
  rw [hu, mul_one] at h
  exact h.trans (tracePairing_unit_right ρ)

theorem subalgebraDensity_isDensity (ι : SuppliedHermitianEmbedding B d) (ρ : Albert)
    (hρ : IsDensity ρ) : IsEmbeddingDensity d (subalgebraDensity ι ρ) :=
  ι.pairing_density ρ hρ _ (representative_pairing ι ρ)

theorem subalgebraDensity_quadratic (ι : SuppliedHermitianEmbedding B d)
    (a : B.carrier) (ρ : Albert) :
    subalgebraDensity ι (quadraticMap a ρ) =
      matrixCongruence (ι.map a) (subalgebraDensity ι ρ) := by
  change ι.map (representative ι (quadraticMap a ρ)) =
    matrixCongruence (ι.map a) (ι.map (representative ι ρ))
  rw [matrixCongruence_apply, ι.hermitian, ← ι.map_quadratic]
  congr 1
  symm
  apply ι.faithfulEmbedding.traceRepresentative_unique
  intro x
  change (ι.map (B.restrictedQuadratic a (representative ι ρ)) * ι.map x).trace.re =
    tracePairing (quadraticMap a ρ) x
  rw [ι.map_quadratic]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (ι.map a), Matrix.mul_assoc (ι.map (representative ι ρ)),
    ← ι.map_quadratic, representative_pairing, quadraticMap_self_adjoint]
  rfl

variable {m : ℕ} (F : Fin m → UnsharpSetting)

private def subalgebraOutcome (hB : ∀ j (o : (F j).Outcome),
    (F j).atom o ∈ B.carrier) (a : MenuLetter F) : B.carrier :=
  ⟨(F a.1).element a.2, outcome_in_subalgebra B _ _ (hB a.1 a.2)⟩

/-- With a supplied representation, the prescribed dimension and the affine start come
from that representation. The two weighted conventions use the same update operators. -/
theorem subalgebra_unsharp_cp_model (ι : SuppliedHermitianEmbedding B d)
    (hB : ∀ j (o : (F j).Outcome), (F j).atom o ∈ B.carrier)
    (π : Fin m → ℝ) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1) :
    ∃ T U : MenuLetter F → MatrixMap d,
      (∀ a, IsCP (T a) ∧ IsCP (U a)) ∧
      (∀ a, U a = π a.1 • T a) ∧
      (∀ j X, (∑ o : (F j).Outcome, matrixTrace (T ⟨j,o⟩ X)) = matrixTrace X) ∧
      (∀ j, (∑ o : (F j).Outcome, T ⟨j,o⟩ (subalgebraDensity ι tracialStart)) =
        subalgebraDensity ι tracialStart) ∧
      ((∑ a, U a (subalgebraDensity ι tracialStart)) = subalgebraDensity ι tracialStart) ∧
      ∀ ρ (hρ : IsDensity ρ),
        (∃ C : CPRealization (conditionalMenuLaw F ρ hρ) d,
          C.letter = T ∧ C.start = subalgebraDensity ι ρ) ∧
        (∃ C : CPRealization (recordedMenuLaw F π hπ ρ hρ) d,
          C.letter = U ∧ C.start = subalgebraDensity ι ρ ∧ C.Normalized) := by
  classical
  let c (a : MenuLetter F) := subalgebraOutcome F hB a
  let T (a : MenuLetter F) := matrixCongruence (ι.map (c a))
  let U (a : MenuLetter F) := π a.1 • T a
  have hT (a : MenuLetter F) : IsCP (T a) := matrixCongruence_amplifiesPositive _
  have hstep (a : MenuLetter F) (ρ : Albert) :
      subalgebraDensity ι (conditionalMenuLetter F a ρ) = T a (subalgebraDensity ι ρ) :=
    subalgebraDensity_quadratic ι (c a) ρ
  have htrace (j : Fin m) (X : ComplexMatrix d) :
      (∑ o : (F j).Outcome, matrixTrace (T ⟨j,o⟩ X)) = matrixTrace X := by
    have hsquare :
        (∑ o : (F j).Outcome, ι.map (c ⟨j,o⟩) * ι.map (c ⟨j,o⟩)) = 1 := by
      have hmap (o : (F j).Outcome) :
          ι.map (B.restrictedProduct.product (c ⟨j,o⟩) (c ⟨j,o⟩)) =
            ι.map (c ⟨j,o⟩) * ι.map (c ⟨j,o⟩) :=
        ι.faithfulEmbedding.map_square _
      simp only [← hmap, ← map_sum]
      rw [← ι.unit]
      congr 1
      apply Subtype.ext
      change B.carrier.subtype (∑ o : (F j).Outcome,
        B.restrictedProduct.product (c ⟨j,o⟩) (c ⟨j,o⟩)) = albertUnit
      rw [map_sum]
      change (∑ o : (F j).Outcome,
        B.carrier.subtype (B.restrictedProduct.product (c ⟨j,o⟩) (c ⟨j,o⟩))) = albertUnit
      simp only [show ∀ o : (F j).Outcome,
        B.carrier.subtype (B.restrictedProduct.product (c ⟨j,o⟩) (c ⟨j,o⟩)) =
          jordanMul ((F j).element o) ((F j).element o) from fun _ => rfl]
      have h := (F j).unit_update_sum
      simpa only [UnsharpSetting.update, quadraticMapLinear_apply,
        quadraticMap_unit_argument] using h
    have h (o : (F j).Outcome) :
        (T ⟨j,o⟩ X).trace = ((ι.map (c ⟨j,o⟩) * ι.map (c ⟨j,o⟩)) * X).trace := by
      dsimp only [T]
      rw [matrixCongruence_apply, ι.hermitian,
        Matrix.trace_mul_comm (ι.map (c ⟨j,o⟩) * X), ← Matrix.mul_assoc]
    simp only [matrixTrace, h, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
      hsquare, one_mul]
  have hw (w : List (MenuLetter F)) (ρ : Albert) :
      subalgebraDensity ι (wordMap (conditionalMenuLetter F) w ρ) =
        wordMap T w (subalgebraDensity ι ρ) := by
    induction w generalizing ρ with
    | nil => simp
    | cons a w ih =>
      simp only [wordMap_cons, mul_apply_eq_comp]
      rw [← hstep, ih]
  have hreal (ρ : Albert) (hρ : IsDensity ρ) :
      ∃ C : CPRealization (conditionalMenuLaw F ρ hρ) d,
        C.letter = T ∧ C.start = subalgebraDensity ι ρ := by
    have hσ := subalgebraDensity_isDensity ι ρ hρ
    refine ⟨⟨subalgebraDensity ι ρ, hσ.1, ?_, T, hT, ?_⟩, rfl, rfl⟩
    · exact (subalgebraDensity_trace ι ρ).trans hρ.2
    · intro w
      change matrixTrace (wordMap T w (subalgebraDensity ι ρ)) =
        Jordan.Native.nativeTrace (wordMap (conditionalMenuLetter F) w ρ)
      rw [← hw, subalgebraDensity_trace, Jordan.Native.nativeTrace_apply]
  obtain ⟨hU,hUr⟩ :=
    weight_conditional_device F (subalgebraDensity ι) T hT htrace hreal π hπ hπsum
  have hstationary (j : Fin m) :
      (∑ o : (F j).Outcome, T ⟨j,o⟩ (subalgebraDensity ι tracialStart)) =
        subalgebraDensity ι tracialStart := by
    simp only [← hstep, ← map_sum, conditionalMenuLetter, UnsharpSetting.tracial_update_sum]
  refine ⟨T,U,fun a => ⟨hT a,hU a⟩,fun _ => rfl,htrace,hstationary,?_,
    fun ρ hρ => ⟨hreal ρ hρ,hUr ρ hρ⟩⟩
  rw [Fintype.sum_sigma]
  simp only [U, smul_apply, ← Finset.smul_sum, hstationary, ← Finset.sum_smul,
    hπsum, one_smul]

/-- The dimension depends only on the chosen proper subalgebra. -/
theorem proper_subalgebra_recorded_cp_model (hproper : B ≠ ⊤)
    (hB : ∀ j (o : (F j).Outcome), (F j).atom o ∈ B.carrier)
    (π : Fin m → ℝ) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1) :
    ∃ d : ℕ, 0 < d ∧ ∃ (σ : Albert →ₗ[ℝ] ComplexMatrix d) (U : MenuLetter F → MatrixMap d),
      (∀ a, IsCP (U a)) ∧
      ∀ ρ (hρ : IsDensity ρ), ∃ C : CPRealization (recordedMenuLaw F π hπ ρ hρ) d,
        C.letter = U ∧ C.start = σ ρ ∧ C.Normalized := by
  obtain ⟨d, hd, ⟨ι⟩⟩ := (proper_iff_special B).mp hproper
  obtain ⟨_,U,hCP,_,_,_,_,h⟩ := subalgebra_unsharp_cp_model F ι hB π hπ hπsum
  exact ⟨d,hd,subalgebraDensity ι,U,fun a => (hCP a).2,fun ρ hρ => (h ρ hρ).2⟩

end FiniteMemory.Albert
