module

public import FiniteMemory.Chains.FutureTrace
public import FiniteMemory.Chains.SupportFrame

@[expose] public section

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

namespace FiniteMemory.Chains

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Albert

/-- The genuine finite linear span of a future-effect family. -/
noncomputable def effectCoefficients {A : Type*} {r : ℕ} (E : List A → Square r) :
    (List A →₀ ℝ) →ₗ[ℝ] Square r :=
  Finsupp.linearCombination ℝ E

noncomputable def spanEffect {A : Type*} {r : ℕ} (E : List A → Square r) (v : List A) :
    LinearMap.range (effectCoefficients E) :=
  ⟨E v, ⟨Finsupp.single v 1, by simp [effectCoefficients]⟩⟩

noncomputable def nativeCoefficients {A : Type*} (F : List A → Albert) :
    (List A →₀ ℝ) →ₗ[ℝ] Albert := Finsupp.linearCombination ℝ F

noncomputable def quotientFromFutureCoefficients {A : Type*} {r : ℕ}
    {N : (List A →₀ ℝ) →ₗ[ℝ] Albert} (C : (List A →₀ ℝ) →ₗ[ℝ] Square r)
    (hC : LinearMap.ker C ≤ LinearMap.ker N) :
    LinearMap.range C →ₗ[ℝ] Albert :=
  ((LinearMap.ker C).liftQ N hC).comp C.quotKerEquivRange.symm.toLinearMap

theorem quotientFromFutureCoefficients_apply {A : Type*} {r : ℕ}
    {N : (List A →₀ ℝ) →ₗ[ℝ] Albert} (C : (List A →₀ ℝ) →ₗ[ℝ] Square r)
    (hC : LinearMap.ker C ≤ LinearMap.ker N) (c : List A →₀ ℝ) :
    quotientFromFutureCoefficients C hC ⟨C c, LinearMap.mem_range_self C c⟩ = N c := by
  have h := LinearMap.quotKerEquivRange_symm_apply_image C c (LinearMap.mem_range_self C c)
  change ((LinearMap.ker C).liftQ N hC)
    (C.quotKerEquivRange.symm ⟨C c, LinearMap.mem_range_self C c⟩) = _
  rw [h]
  rfl

theorem quotientFromFutureCoefficients_surjective {A : Type*} {r : ℕ}
    {N : (List A →₀ ℝ) →ₗ[ℝ] Albert} (C : (List A →₀ ℝ) →ₗ[ℝ] Square r)
    (hC : LinearMap.ker C ≤ LinearMap.ker N) (hN : Function.Surjective N) :
    Function.Surjective (quotientFromFutureCoefficients C hC) := by
  intro y
  obtain ⟨c, hc⟩ := hN y
  exact ⟨⟨C c, LinearMap.mem_range_self C c⟩, (quotientFromFutureCoefficients_apply C hC c).trans hc⟩

theorem quotientFromEffectCoefficients_generator {A : Type*} {r : ℕ}
    (E : List A → Square r) (F : List A → Albert)
    (hE : LinearMap.ker (effectCoefficients E) ≤ LinearMap.ker (nativeCoefficients F))
    (v : List A) : quotientFromFutureCoefficients (effectCoefficients E) hE (spanEffect E v) = F v := by
  have h := quotientFromFutureCoefficients_apply (effectCoefficients E) hE (Finsupp.single v 1)
  have he : (⟨effectCoefficients E (Finsupp.single v 1), LinearMap.mem_range_self _ _⟩ :
      LinearMap.range (effectCoefficients E)) = spanEffect E v := by
    apply Subtype.ext
    simp [effectCoefficients, spanEffect]
  rw [he] at h
  simpa [nativeCoefficients] using h

theorem futureCoeffKer_le_of_spanning_tests {A : Type*} {r : ℕ}
    (E X : List A → Square r) (P F : List A → Albert)
    (hspan : Submodule.span ℝ (Set.range P) = ⊤)
    (hpair : ∀ u v, (Matrix.trace (X u * E v)).re = tracePairing (P u) (F v)) :
    LinearMap.ker (effectCoefficients E) ≤ LinearMap.ker (nativeCoefficients F) := by
  intro c hc
  let y := nativeCoefficients F c
  let f := tracePairingFunctional y
  have h (u : List A) : (tracePairingFunctional (P u)).comp (nativeCoefficients F) =
      (matrixPairingFunctional (X u)).comp (effectCoefficients E) := by
    apply Finsupp.lhom_ext
    intro v r
    simp only [LinearMap.comp_apply, nativeCoefficients, effectCoefficients,
      Finsupp.linearCombination_single, map_smul]
    congr 1
    rw [tracePairingFunctional_apply, matrixPairingFunctional_apply, hpair]
  have hz (u : List A) : f (P u) = 0 := by
    have hu := DFunLike.congr_fun (h u) c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp hc, map_zero] at hu
    change tracePairing y (P u) = 0
    rw [tracePairing_comm]
    exact hu
  have hr : Submodule.span ℝ (Set.range P) ≤ LinearMap.ker f :=
    Submodule.span_le.mpr (by rintro _ ⟨w, rfl⟩; exact LinearMap.mem_ker.mpr (hz w))
  rw [hspan] at hr
  exact LinearMap.mem_ker.mpr ((tracePairing_self_eq_zero y).mp
    (LinearMap.mem_ker.mp (hr (Submodule.mem_top (x := y)))))

theorem futureCoeffKer_le_of_tests {r : ℕ} (E X : List NineLetter → Square r)
    (hpair : ∀ u v, (Matrix.trace (X u * E v)).re = nineLetterLaw (u++v)) :
    LinearMap.ker (effectCoefficients E) ≤ LinearMap.ker nativeFutureLinearCombination := by
  apply futureCoeffKer_le_of_spanning_tests E X (fun u => (nineLetterPrefix u).val)
    (fun v => (nineLetterFuture v).val) nineLetter_reachable_full
  intro u v
  exact (hpair u v).trans (nineLetterLaw_append_pairing u v)

theorem compressedFuture_pairing {A : Type*} [Fintype A] {d r : ℕ} {p : WordLaw A}
    (R : TwoSidedChoiData A d) (hR : R ∈ twoSidedSet p d) (K : Rect d r)
    (hK : Kᴴ * K = 1) (hRec : K * (Kᴴ * R.1 0 * K) * Kᴴ = R.1 0) (u v : List A) :
    (Matrix.trace ((Kᴴ * pastState R hR.1 0 u * K) * compressedFuture R hR K v)).re = p (u++v) := by
  have hX : (pastState R hR.1 0 u).PosSemidef :=
    (biWordCP R hR.1 _ u).positive (hR.1.1 _).1
  have hdom := biWordCP_dominated hR (0-(u.length:ℤ)) u
  rw [sub_add_cancel] at hdom
  have hXrec := compressed_reconstruct_of_dominated K hK hRec hX hdom
  unfold compressedFuture
  rw [trace_compress_of_reconstruct K hXrec]
  exact pastFuture_trace hR 0 u v

theorem compressedFuture_ker_le {d r : ℕ} (R : TwoSidedChoiData NineLetter d)
    (hR : R ∈ twoSidedSet nineLetterLaw d) (K : Rect d r)
    (hK : Kᴴ * K = 1) (hRec : K * (Kᴴ * R.1 0 * K) * Kᴴ = R.1 0) :
    LinearMap.ker (effectCoefficients (compressedFuture R hR K)) ≤ LinearMap.ker nativeFutureLinearCombination := by
  exact futureCoeffKer_le_of_tests _ (fun u => Kᴴ * pastState R hR.1 0 u * K)
    (compressedFuture_pairing R hR K hK hRec)

theorem compressedFuture_trace_factor {d r : ℕ} (R : TwoSidedChoiData NineLetter d)
    (hR : R ∈ twoSidedSet nineLetterLaw d) (K : Rect d r)
    (hRec : K * (Kᴴ * R.1 0 * K) * Kᴴ = R.1 0) (v : List NineLetter) :
    albertTrace ((nineLetterFuture v).val) =
      3 * (Matrix.trace ((Kᴴ * R.1 0 * K) * compressedFuture R hR K v)).re := by
  unfold compressedFuture
  rw [trace_compress_of_reconstruct K hRec]
  have h := pastFuture_trace hR 0 [] v
  change (Matrix.trace (R.1 0 * futureEffect R hR.1 0 v)).re = nineLetterLaw v at h
  have hp := nineLetterLaw_append_pairing [] v
  change nineLetterLaw v = tracePairing ((1/3 : ℝ) • albertUnit) (nineLetterFuture v).val at hp
  rw [tracePairing_smul_left, tracePairing_comm albertUnit, tracePairing_unit_right] at hp
  linarith only [h, hp]

end FiniteMemory.Chains
