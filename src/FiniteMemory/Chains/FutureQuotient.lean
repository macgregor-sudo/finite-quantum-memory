module

public import FiniteMemory.Chains.TwoSided
public import FiniteMemory.Chains.Example
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Albert

variable {A : Type*} {d : ℕ}

theorem streamBranch_isRectCP [Fintype A] (R : StreamChoiData A d)
    (hR : IsNormalizedFiniteCPModel R) (s : ℕ) (w : List A) :
    IsRectCP (streamBranch R s w) := by
  induction w generalizing s with
  | nil =>
    apply (isRectCP_iff_rectAmplifiesPositive _).mpr
    intro n Y hY
    exact hY
  | cons a w ih =>
    apply (isRectCP_iff_rectAmplifiesPositive _).mpr
    exact ((isRectCP_iff_rectAmplifiesPositive _).mp (ih (s+1))).comp
      ((choi_positive_iff_completelyPositive _).mp (hR.2.1 s a))

theorem windowStream_normalized [Fintype A] (R : TwoSidedChoiData A d)
    (hR : IsNormalizedFiniteCPModel R) (s : ℤ) :
    IsNormalizedFiniteCPModel (windowStream R s) :=
  ⟨fun _ => hR.1 s, fun _n a => hR.2.1 _ a, fun _n => hR.2.2 _⟩

noncomputable def biWordCP [Fintype A] (R : TwoSidedChoiData A d)
    (hR : IsNormalizedFiniteCPModel R) (s : ℤ) (w : List A) : RectCPMap d d :=
  ⟨streamBranch (windowStream R s) 0 w, streamBranch_isRectCP _ (windowStream_normalized R hR s) 0 w⟩

theorem streamBranch_window_shift (R : TwoSidedChoiData A d)
    (s : ℤ) (k j : ℕ) (w : List A) (X : Square d) :
    streamBranch (windowStream R s) (k+j) w X =
      streamBranch (windowStream R (s+(k:ℤ))) j w X := by
  induction w generalizing j X with
  | nil => rfl
  | cons a w ih =>
    have h : (windowStream R s).2 (k+j) a = (windowStream R (s+(k:ℤ))).2 j a := by
      change R.2 (s+((k+j:ℕ):ℤ)) a = R.2 (s+(k:ℤ)+(j:ℤ)) a
      rw [Nat.cast_add, add_assoc]
    change streamBranch (windowStream R s) (k+j+1) w
        (choiAction ((windowStream R s).2 (k+j) a) X) =
      streamBranch (windowStream R (s+(k:ℤ))) (j+1) w
        (choiAction ((windowStream R (s+(k:ℤ))).2 j a) X)
    rw [h]
    exact ih (j+1) _

theorem biWordCP_append [Fintype A] (R : TwoSidedChoiData A d)
    (hR : IsNormalizedFiniteCPModel R) (s : ℤ) (u v : List A) (X : Square d) :
    biWordCP R hR s (u++v) X = biWordCP R hR (s+(u.length:ℤ)) v (biWordCP R hR s u X) := by
  change streamBranch (windowStream R s) 0 (u++v) X =
    streamBranch (windowStream R (s+(u.length:ℤ))) 0 v (streamBranch (windowStream R s) 0 u X)
  rw [streamBranch_append, Nat.zero_add]
  exact streamBranch_window_shift R s u.length 0 v _

noncomputable def futureEffect [Fintype A] (R : TwoSidedChoiData A d)
    (hR : IsNormalizedFiniteCPModel R) (s : ℤ) (v : List A) : Square d :=
  (biWordCP R hR s v).algebraicAdjoint 1

theorem futureEffect_positive [Fintype A] (R : TwoSidedChoiData A d)
    (hR : IsNormalizedFiniteCPModel R) (s : ℤ) (v : List A) :
    (futureEffect R hR s v).PosSemidef :=
  (biWordCP R hR s v).algebraicAdjoint.positive Matrix.PosSemidef.one

noncomputable def pastState [Fintype A] (R : TwoSidedChoiData A d)
    (hR : IsNormalizedFiniteCPModel R) (s : ℤ) (u : List A) : Square d :=
  biWordCP R hR (s-(u.length:ℤ)) u (R.1 (s-(u.length:ℤ)))

theorem pastFuture_trace [Fintype A] {p : WordLaw A} {R : TwoSidedChoiData A d}
    (hR : R ∈ twoSidedSet p d) (s : ℤ) (u v : List A) :
    (Matrix.trace (pastState R hR.1 s u * futureEffect R hR.1 s v)).re = p (u++v) := by
  rw [Matrix.trace_mul_comm]
  unfold futureEffect
  rw [RectCPMap.trace_duality, Matrix.one_mul]
  have hs : s - (u.length : ℤ) + (u.length : ℤ) = s := sub_add_cancel _ _
  have h := biWordCP_append R hR.1 (s-(u.length:ℤ)) u v (R.1 (s-(u.length:ℤ)))
  rw [hs] at h
  unfold pastState
  rw [← h]
  exact (hR.2 _).2 _

noncomputable def matrixPairingFunctional (X : Square d) : Square d →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((Matrix.traceLinearMap (Fin d) ℝ ℂ).comp (LinearMap.mulLeft ℝ X))

theorem matrixPairingFunctional_apply (X Z : Square d) :
    matrixPairingFunctional X Z = (Matrix.trace (X*Z)).re := rfl

/-- The finite coefficient representations of the position-zero future-effect span. -/
noncomputable def futureLinearCombination (R : TwoSidedChoiData NineLetter d)
    (hR : R ∈ twoSidedSet nineLetterLaw d) :
    (List NineLetter →₀ ℝ) →ₗ[ℝ] Square d :=
  Finsupp.linearCombination ℝ (futureEffect R hR.1 0)

noncomputable def nativeFutureLinearCombination : (List NineLetter →₀ ℝ) →ₗ[ℝ] Albert :=
  Finsupp.linearCombination ℝ (fun v => (nineLetterFuture v).val)

theorem nativeFutureLinearCombination_surjective :
    Function.Surjective nativeFutureLinearCombination := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← nineLetter_reachable_full]
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  refine ⟨Finsupp.single w.reverse (1/3:ℝ), ?_⟩
  simp only [nativeFutureLinearCombination, Finsupp.linearCombination_single]
  change (1/3:ℝ) • wordMap nineLetterMap w.reverse.reverse albertUnit =
    wordMap nineLetterMap w ((1/3:ℝ) • albertUnit)
  rw [List.reverse_reverse, map_smul]

private theorem nativeFunctional_comp_futureLinearCombination
    (R : TwoSidedChoiData NineLetter d) (hR : R ∈ twoSidedSet nineLetterLaw d) (u : List NineLetter) :
    (tracePairingFunctional (nineLetterPrefix u).val).comp nativeFutureLinearCombination =
      (matrixPairingFunctional (pastState R hR.1 0 u)).comp (futureLinearCombination R hR) := by
  apply Finsupp.lhom_ext
  intro v r
  simp only [LinearMap.comp_apply, nativeFutureLinearCombination, futureLinearCombination,
    Finsupp.linearCombination_single, map_smul]
  congr 1
  rw [tracePairingFunctional_apply, matrixPairingFunctional_apply, pastFuture_trace hR]
  exact (nineLetterLaw_append_pairing u v).symm

theorem futureLinearCombination_ker_le
    (R : TwoSidedChoiData NineLetter d) (hR : R ∈ twoSidedSet nineLetterLaw d) :
    LinearMap.ker (futureLinearCombination R hR) ≤ LinearMap.ker nativeFutureLinearCombination := by
  intro c hc
  let y := nativeFutureLinearCombination c
  let f := tracePairingFunctional y
  have hn (u : List NineLetter) : f ((nineLetterPrefix u).val) = 0 := by
    have h := DFunLike.congr_fun (nativeFunctional_comp_futureLinearCombination R hR u) c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp hc, map_zero] at h
    change tracePairing y (nineLetterPrefix u).val = _
    rw [tracePairing_comm]
    exact h
  have hsub : nineLetterModel.reachable ≤ LinearMap.ker f :=
    Submodule.span_le.mpr (by rintro _ ⟨w, rfl⟩; exact LinearMap.mem_ker.mpr (hn w))
  rw [nineLetter_reachable_full] at hsub
  have hyy := LinearMap.mem_ker.mp (hsub (Submodule.mem_top (x := y)))
  exact LinearMap.mem_ker.mpr ((tracePairing_self_eq_zero y).mp hyy)

/-- A single surjective linear quotient sends each future effect of a two-sided
normalized LPS reproducing the nine-letter process to its Albert future effect. -/
noncomputable def futureQuotient (R : TwoSidedChoiData NineLetter d) (hR : R ∈ twoSidedSet nineLetterLaw d) :
    LinearMap.range (futureLinearCombination R hR) →ₗ[ℝ] Albert :=
  ((LinearMap.ker (futureLinearCombination R hR)).liftQ nativeFutureLinearCombination
    (futureLinearCombination_ker_le R hR)).comp (futureLinearCombination R hR).quotKerEquivRange.symm.toLinearMap

theorem futureQuotient_apply (R : TwoSidedChoiData NineLetter d) (hR : R ∈ twoSidedSet nineLetterLaw d)
    (c : List NineLetter →₀ ℝ) :
    futureQuotient R hR ⟨futureLinearCombination R hR c, ⟨c,rfl⟩⟩ = nativeFutureLinearCombination c := by
  unfold futureQuotient
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
  let f := futureLinearCombination R hR
  have h := LinearMap.quotKerEquivRange_symm_apply_image f c (LinearMap.mem_range_self f c)
  change ((LinearMap.ker f).liftQ nativeFutureLinearCombination _)
    (f.quotKerEquivRange.symm ⟨f c, LinearMap.mem_range_self f c⟩) = _
  rw [h]
  rfl

theorem futureQuotient_surjective (R : TwoSidedChoiData NineLetter d)
    (hR : R ∈ twoSidedSet nineLetterLaw d) : Function.Surjective (futureQuotient R hR) := by
  intro y
  obtain ⟨c, hc⟩ := nativeFutureLinearCombination_surjective y
  exact ⟨⟨futureLinearCombination R hR c, ⟨c,rfl⟩⟩, (futureQuotient_apply R hR c).trans hc⟩

theorem nativeTrace_futureQuotient (R : TwoSidedChoiData NineLetter d)
    (hR : R ∈ twoSidedSet nineLetterLaw d) (z : LinearMap.range (futureLinearCombination R hR)) :
    albertTrace (futureQuotient R hR z) = 3 * (Matrix.trace (R.1 0 * z.val)).re := by
  have hl : Jordan.Native.nativeTrace.comp nativeFutureLinearCombination =
      (3 : ℝ) • ((matrixPairingFunctional (R.1 0)).comp (futureLinearCombination R hR)) := by
    apply Finsupp.lhom_ext
    intro v r
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, nativeFutureLinearCombination,
      futureLinearCombination, Finsupp.linearCombination_single, map_smul, smul_eq_mul]
    have h := pastFuture_trace hR 0 [] v
    change (Matrix.trace (R.1 0 * futureEffect R hR.1 0 v)).re = nineLetterLaw v at h
    have hp := nineLetterLaw_append_pairing [] v
    change nineLetterLaw v = tracePairing ((1/3:ℝ) • albertUnit) (nineLetterFuture v).val at hp
    rw [tracePairing_smul_left, tracePairing_comm albertUnit, tracePairing_unit_right] at hp
    rw [Jordan.Native.nativeTrace_apply, matrixPairingFunctional_apply, h, hp]
    ring
  obtain ⟨z, c, rfl⟩ := z
  have hr := DFunLike.congr_fun hl c
  change albertTrace (futureQuotient R hR ⟨futureLinearCombination R hR c, ⟨c,rfl⟩⟩) = _
  rw [futureQuotient_apply]
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, Jordan.Native.nativeTrace_apply,
    matrixPairingFunctional_apply] using hr

end FiniteMemory.Chains
