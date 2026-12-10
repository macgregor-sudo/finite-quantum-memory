module

public import FiniteMemory.Chains.CompressedQuotient
public import FiniteMemory.Corner.JointSemigroup

@[expose] public section

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

namespace FiniteMemory.Chains

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Albert

theorem effectCoefficients_positiveSpan {A : Type*} {r : ℕ} (E : List A → Square r)
    (hE : ∀ v, (E v).PosSemidef) :
    Submodule.span ℝ {X : Square r | X ∈ (effectCoefficients E).range ∧ X.PosSemidef} =
      (effectCoefficients E).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro X h
    exact (show X ∈ (effectCoefficients E).range ∧ X.PosSemidef from h).1
  · unfold effectCoefficients
    rw [Finsupp.range_linearCombination]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact Submodule.subset_span ⟨Submodule.subset_span ⟨v,rfl⟩, hE v⟩

theorem effectCoefficients_hermitian {A : Type*} {r : ℕ} (E : List A → Square r)
    (hE : ∀ v, (E v).PosSemidef) (X : Square r) (hX : X ∈ (effectCoefficients E).range) :
    X.IsHermitian := by
  rw [← effectCoefficients_positiveSpan E hE] at hX
  refine Submodule.span_induction (fun y hy => hy.2.isHermitian) Matrix.isHermitian_zero
    (fun _ _ _ _ hy hz => hy.add hz) (fun c _ _ hy => ?_) hX
  exact hy.smul (by simp : star c = c)

theorem congruence_left_inverse_unit {r : ℕ} {S : Square r} (hS : IsUnit S) :
    Function.LeftInverse (matrixCongruence S⁻¹) (matrixCongruence S) := by
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  intro X
  simp only [matrixCongruence_apply]
  calc
    _ = (S⁻¹ * S) * X * (S⁻¹ * S)ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by simp [hinv, Matrix.conjTranspose_one]

/-- Normalizing by a positive definite matrix built from `B`, with a factor of three, gives a
concrete quotient datum on
the recurrent support. It sends the weighted identity at that position to the Albert unit. -/
theorem exists_traceGaugeDatum_of_future {A : Type*} {r : ℕ} {B : Square r}
    (hr : 0 < r) (hB : B.PosDef) (E : List A → Square r) (F : List A → Albert)
    (hF₀ : F [] = albertUnit) (hF : Function.Surjective (nativeCoefficients F))
    (hE : ∀ v, (E v).PosSemidef) (he₀ : E [] = 1)
    (hker : LinearMap.ker (effectCoefficients E) ≤ LinearMap.ker (nativeCoefficients F))
    (htrace : ∀ v, albertTrace (F v) = 3 * (Matrix.trace (B * E v)).re) :
    ∃ (S : Square r) (D : QuotientDatum r Albert),
      S.PosDef ∧ S*S = (3 : ℂ) • B ∧
      D.R = (effectCoefficients (fun v => S * E v * S)).range ∧
      D.X₀.val = (3 : ℂ) • B ∧ D.q D.X₀ = albertUnit ∧ D.u = Jordan.Native.nativeTrace ∧
      ∀ (v : List A) (hv : S*E v*S ∈ D.R), D.q ⟨S*E v*S, hv⟩ = F v := by
  have h3 : (0 : ℂ) < 3 := by
    apply lt_of_le_of_ne
    · exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
    · norm_num
  let X₀ : Square r := (3 : ℂ) • B
  have hX : X₀.PosDef := hB.smul h3
  let V := finiteSpectralSupport hX.posSemidef
  let S := V.root
  have hS : S.PosDef := by
    apply V.root_positive.posDef_iff_isUnit.mpr
    apply isUnit_of_mul_isUnit_left (y := S)
    change IsUnit (V.root * V.root)
    rw [V.root_sq]
    exact hX.isUnit
  have hSh : Sᴴ = S := V.root_hermitian
  let W (v : List A) := S * E v * S
  let C := effectCoefficients W
  let G : Square r →ₗ[ℝ] Square r := (matrixCongruence S).toLinearMap.restrictScalars ℝ
  have hR : C = G.comp (effectCoefficients E) := by
    apply Finsupp.lhom_ext
    intro v a
    simp only [LinearMap.comp_apply, C, effectCoefficients, Finsupp.linearCombination_single, map_smul]
    congr 1
    change S * E v * S = S * E v * Sᴴ
    rw [hSh]
  have hK : LinearMap.ker C ≤ LinearMap.ker (nativeCoefficients F) := by
    intro c hc
    apply hker
    have hy := LinearMap.mem_ker.mp hc
    rw [hR, LinearMap.comp_apply] at hy
    have hinj := (congruence_left_inverse_unit hS.isUnit).injective
    apply LinearMap.mem_ker.mpr
    apply hinj
    change G (effectCoefficients E c) = G 0
    rw [hy, map_zero]
  let q := quotientFromFutureCoefficients C hK
  have hWP v : (W v).PosSemidef := by
    simpa only [W, hSh] using (hE v).mul_mul_conjTranspose_same S
  have hTrace : Jordan.Native.nativeTrace.comp (nativeCoefficients F) =
      (matrixTraceLinear r).comp C := by
    apply Finsupp.lhom_ext
    intro v a
    simp only [LinearMap.comp_apply, nativeCoefficients, C, effectCoefficients,
      Finsupp.linearCombination_single, map_smul]
    congr 1
    rw [Jordan.Native.nativeTrace_apply, htrace]
    change _ = (Matrix.trace (S * E v * S)).re
    rw [Matrix.trace_mul_comm (S * E v), ← Matrix.mul_assoc,
      show S * S = X₀ from V.root_sq]
    change _ = (Matrix.trace (((3 : ℂ) • B) * E v)).re
    rw [Matrix.smul_mul, Matrix.trace_smul]
    change _ = ((3 : ℂ) * Matrix.trace (B * E v)).re
    norm_num [Complex.mul_re]
  have hTraceQ (Z : C.range) : matrixTrace Z.val = Jordan.Native.nativeTrace (q Z) := by
    obtain ⟨Z, c, rfl⟩ := Z
    have he := DFunLike.congr_fun hTrace c
    change Jordan.Native.nativeTrace (nativeCoefficients F c) =
      matrixTrace (C c) at he
    change _ = Jordan.Native.nativeTrace (quotientFromFutureCoefficients C hK ⟨C c, _⟩)
    rw [quotientFromFutureCoefficients_apply]
    exact he.symm
  have heX : (spanEffect W []).val = X₀ := by
    change S * E [] * S = X₀
    rw [he₀, Matrix.mul_one]
    exact V.root_sq
  obtain ⟨μ, hμ, hLower⟩ := posDef_exists_subtract_positive_scalar hr hX
  let D : QuotientDatum r Albert :=
    { dim_pos := hr
      R := C.range
      hermitian := fun Z => effectCoefficients_hermitian W hWP Z.val Z.property
      positive_span := effectCoefficients_positiveSpan W hWP
      q := q
      surjective := quotientFromFutureCoefficients_surjective C hK hF
      u := Jordan.Native.nativeTrace
      trace_eq := hTraceQ
      X₀ := spanEffect W []
      μ₀ := μ
      μ₀_pos := hμ
      lower_bound := heX.symm ▸ hLower }
  refine ⟨S, D, hS, V.root_sq, rfl, heX, ?_, rfl, fun v hv => ?_⟩
  · exact (quotientFromEffectCoefficients_generator W F hK []).trans hF₀
  · exact quotientFromEffectCoefficients_generator W F hK v


theorem exists_traceGaugeDatum {r : ℕ} {B : Square r}
    (hr : 0 < r) (hB : B.PosDef) (E : List NineLetter → Square r)
    (hE : ∀ v, (E v).PosSemidef) (he₀ : E [] = 1)
    (hker : LinearMap.ker (effectCoefficients E) ≤ LinearMap.ker nativeFutureLinearCombination)
    (htrace : ∀ v, albertTrace (nineLetterFuture v).val = 3 * (Matrix.trace (B * E v)).re) :
    ∃ (S : Square r) (D : QuotientDatum r Albert),
      S.PosDef ∧ S*S = (3 : ℂ) • B ∧
      D.R = (effectCoefficients (fun v => S * E v * S)).range ∧
      D.X₀.val = (3 : ℂ) • B ∧ D.q D.X₀ = albertUnit ∧ D.u = Jordan.Native.nativeTrace ∧
      ∀ (v : List NineLetter) (hv : S*E v*S ∈ D.R), D.q ⟨S*E v*S, hv⟩ = (nineLetterFuture v).val :=
  exists_traceGaugeDatum_of_future hr hB E (fun v => (nineLetterFuture v).val) rfl
    nativeFutureLinearCombination_surjective hE he₀ hker htrace

end FiniteMemory.Chains
