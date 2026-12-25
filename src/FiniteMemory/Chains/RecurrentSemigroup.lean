module

public import FiniteMemory.Chains.PaddedMaps
public import FiniteMemory.Chains.TraceGaugeDatum
public import FiniteMemory.Albert.NineLetterExponential

@[expose] public section
noncomputable section

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator
open Filter Topology

namespace FiniteMemory.Chains

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Albert

/-- Transport a Hermitian quotient to the Albert algebra with its trace inner product. -/
def quotientOnAlbertHilbert {r : ℕ} (D : QuotientDatum r Albert) :
    QuotientDatum r Glennie.Albert where
  dim_pos := D.dim_pos
  R := D.R
  hermitian := D.hermitian
  positive_span := D.positive_span
  q := Jordan.Native.coordinateEquiv.toLinearMap.comp D.q
  surjective := Jordan.Native.coordinateEquiv.surjective.comp D.surjective
  u := D.u.comp Jordan.Native.coordinateEquiv.symm.toLinearMap
  trace_eq X := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using D.trace_eq X
  X₀ := D.X₀
  μ₀ := D.μ₀
  μ₀_pos := D.μ₀_pos
  lower_bound := D.lower_bound

/-- The future action for a word, first letter first, uses the word operator of the reversed
word. -/
def hilbertFutureMapOf {A : Type*} (T : A → Module.End ℝ Albert)
    (w : List A) : Glennie.Albert →L[ℝ] Glennie.Albert :=
  continuousEnd (Jordan.Native.coordinateEquiv.toLinearMap.comp
    ((wordMap T w.reverse).comp Jordan.Native.coordinateEquiv.symm.toLinearMap))

def hilbertFutureMap (w : List NineLetter) : Glennie.Albert →L[ℝ] Glennie.Albert :=
  hilbertFutureMapOf nineLetterMap w

/-- All ambient CP intertwiners form a closed intertwining semigroup. -/
def allIntertwiners {r : ℕ} (D : QuotientDatum r Glennie.Albert) : IntertwiningSemigroup D where
  members := {
    carrier := {p | IsCP p.1 ∧ D.Intertwines p.1 p.2}
    one_mem' := ⟨IsCP.one, D.intertwines_one⟩
    mul_mem' := fun hp hq => ⟨hp.1.mul hq.1, D.intertwines_mul hp.2 hq.2⟩ }
  closed := (IsCP.isClosed_set.preimage continuous_fst).inter D.isClosed_intertwines
  cp h := h.1
  intertwines h := h.2

private theorem generator_intertwines {A : Type*} {r : ℕ} (D : QuotientDatum r Glennie.Albert)
    (W : List A → Square r) (hR : D.R = (effectCoefficients W).range)
    (T : MatrixMap r) (g : Glennie.Albert →L[ℝ] Glennie.Albert)
    (hTW : ∀ v, T (W v) ∈ D.R)
    (hq : ∀ v, D.q ⟨T (W v), hTW v⟩ =
      g (D.q ⟨W v, hR.symm ▸ (spanEffect W v).property⟩)) : D.Intertwines T g := by
  let M := T.toLinearMap.restrictScalars ℝ
  let C := effectCoefficients W
  have hspan : D.R = Submodule.span ℝ (Set.range W) := hR.trans (Finsupp.range_linearCombination ℝ)
  have hp : D.Preserves T := by
    have hle : D.R ≤ D.R.comap M := by
      rw [hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨v, rfl⟩
      change T (W v) ∈ Submodule.span ℝ (Set.range W)
      rw [← hspan]
      exact hTW v
    intro X
    exact hle X.property
  obtain ⟨Q, hQ⟩ := D.q.exists_extend
  have hQapply (X : D.R) : Q X = D.q X := LinearMap.congr_fun hQ X
  have he : Q.comp (M.comp C) = g.toLinearMap.comp (Q.comp C) := by
    apply Finsupp.lhom_ext
    intro v a
    simp only [LinearMap.comp_apply, C, effectCoefficients, Finsupp.linearCombination_single, map_smul]
    congr 1
    change Q (T (W v)) = g (Q (W v))
    rw [hQapply ⟨T (W v), hTW v⟩, hQapply ⟨W v, hR.symm ▸ (spanEffect W v).property⟩]
    exact hq v
  refine ⟨hp, fun X => ?_⟩
  obtain ⟨c, hc⟩ := show X.val ∈ C.range from hR ▸ X.property
  have h := LinearMap.congr_fun he c
  change Q (T (C c)) = g (Q (C c)) at h
  rw [hc, hQapply ⟨T X, hp X⟩, hQapply X] at h
  exact h

/-- The positive definite normalizing matrix converts each rescaled padded limit into an exact
CP intertwiner for the reverse word on the target. Padding inserts words that act as scalars. -/
theorem gauged_padded_intertwines_of_future {A : Type*} {r : ℕ}
    (L : A → Module.End ℝ Albert) (F₀ : List A → Albert)
    (pad : ℕ → List A) (scalar : ℝ) (hscalar : 0 < scalar)
    (hpadF : ∀ (u v : List A) n, F₀ ((u ++ pad n) ++ v) = scalar^n • wordMap L u.reverse (F₀ v))
    (E : List A → Square r)
    {S : Square r} (hS : S.PosDef) (D : QuotientDatum r Albert)
    (hR : D.R = (effectCoefficients (fun v => S*E v*S)).range)
    (hq : ∀ v (hv : S*E v*S ∈ D.R), D.q ⟨S*E v*S, hv⟩ = (F₀ v))
    (f : MatrixMap r) (hf : IsCP f) (w : List A) (k : ℕ → ℕ)
    (hlim : ∀ v, Tendsto (fun n => ((scalar ^ k n)⁻¹ : ℝ) •
      E ((w ++ pad (k n)) ++ v)) atTop (𝓝 (f (E v)))) :
    ∃ T : MatrixMap r, IsCP T ∧ (quotientOnAlbertHilbert D).Intertwines T (hilbertFutureMapOf L w) := by
  let F := quotientOnAlbertHilbert D
  let W (v : List A) := S * E v * S
  have hFW : F.R = (effectCoefficients W).range := hR
  have hq' (v : List A) (hv : W v ∈ F.R) :
      F.q ⟨W v, hv⟩ = Jordan.Native.coordinateEquiv (F₀ v) := by
    have hvD : S * E v * S ∈ D.R := hv
    exact congrArg Jordan.Native.coordinateEquiv (hq v hvD)
  let G := matrixCongruence S
  let T := G * f * matrixCongruence S⁻¹
  have hTc : IsCP T := ((show IsCP G from matrixCongruence_amplifiesPositive _).mul hf).mul
    (matrixCongruence_amplifiesPositive _)
  have hGW (v : List A) : G (E v) = W v := by
    change S * E v * Sᴴ = _
    rw [hS.isHermitian]
  have hT (v : List A) : T (W v) = G (f (E v)) := by
    change G (f (matrixCongruence S⁻¹ (W v))) = _
    rw [← hGW, congruence_left_inverse_unit hS.isUnit]
  let u (n : ℕ) (v : List A) := (w ++ pad (k n)) ++ v
  have hW (v : List A) : W v ∈ F.R := by
    rw [hFW]
    exact (spanEffect W v).property
  have hlim' (v : List A) : Tendsto
      (fun n => ((scalar ^ k n)⁻¹ : ℝ) • W (u n v)) atTop (𝓝 (T (W v))) := by
    rw [hT]
    have h := (G.continuous.tendsto (f (E v))).comp (hlim v)
    change Tendsto (fun n => G (((scalar ^ k n)⁻¹ : ℝ) • E ((w ++ pad (k n)) ++ v))) atTop
      (𝓝 (G (f (E v)))) at h
    simpa only [show ∀ (c : ℝ) X, G (c • X) = c • G X from
      (G.toLinearMap.restrictScalars ℝ).map_smul, hGW, u] using h
  have hTW v : T (W v) ∈ F.R := (Submodule.isClosed_of_finiteDimensional F.R).mem_of_tendsto
    (hlim' v) (Eventually.of_forall fun n => F.R.smul_mem _ (hW _))
  obtain ⟨Q, hQ⟩ := F.q.exists_extend
  have hQapply (X : F.R) : Q X = F.q X := LinearMap.congr_fun hQ X
  refine ⟨T, hTc, generator_intertwines F W hFW T (hilbertFutureMapOf L w) hTW (fun v => ?_)⟩
  let a := Jordan.Native.coordinateEquiv (wordMap L w.reverse (F₀ v))
  have hconst (n : ℕ) : Q (((scalar ^ k n)⁻¹ : ℝ) • W (u n v)) = a := by
    rw [map_smul, hQapply ⟨W (u n v), hW _⟩, hq']
    dsimp only [u]
    rw [hpadF, map_smul, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ hscalar.ne'), one_smul]
  have h := (Q.continuous_of_finiteDimensional.tendsto (T (W v))).comp (hlim' v)
  change Tendsto (fun n => Q (((scalar ^ k n)⁻¹ : ℝ) • W (u n v))) atTop
    (𝓝 (Q (T (W v)))) at h
  simp_rw [hconst] at h
  have hEq := tendsto_nhds_unique h (tendsto_const_nhds (x := a))
  rw [hQapply ⟨T (W v), hTW v⟩] at hEq
  refine hEq.trans ?_
  have hqv := hq' v (hW v)
  rw [hqv]
  change a = Jordan.Native.coordinateEquiv (wordMap L w.reverse
    (Jordan.Native.coordinateEquiv.symm (Jordan.Native.coordinateEquiv (F₀ v))))
  rw [LinearEquiv.symm_apply_apply]


theorem gauged_padded_intertwines {r : ℕ} (E : List NineLetter → Square r)
    {S : Square r} (hS : S.PosDef) (D : QuotientDatum r Albert)
    (hR : D.R = (effectCoefficients (fun v => S*E v*S)).range)
    (hq : ∀ v (hv : S*E v*S ∈ D.R), D.q ⟨S*E v*S, hv⟩ = (nineLetterFuture v).val)
    (f : MatrixMap r) (hf : IsCP f) (w : List NineLetter) (k : ℕ → ℕ)
    (hlim : ∀ v, Tendsto (fun n => ((scalarWordWeight ^ k n)⁻¹ : ℝ) •
      E ((w ++ scalarPadding (k n)) ++ v)) atTop (𝓝 (f (E v)))) :
    ∃ T : MatrixMap r, IsCP T ∧ (quotientOnAlbertHilbert D).Intertwines T (hilbertFutureMap w) :=
  gauged_padded_intertwines_of_future nineLetterMap (fun v => (nineLetterFuture v).val)
    scalarPadding scalarWordWeight scalarWordWeight_positive padFuture E hS D hR hq f hf w k hlim

/-- A one-sided normalized LPS of bond dimension `d` that reproduces the function at every length
yields one closed intertwining semigroup containing the positive rescalings of the action of every
word whose length is a
positive multiple of six. -/
theorem exists_albert_recurrentSemigroup_of_stream {A : Type*} [Fintype A] {d : ℕ}
    (L : A → Module.End ℝ Albert) {p : WordLaw A} (hp : p.Stationary)
    (P F₀ : List A → Albert) (hSpan : Submodule.span ℝ (Set.range P) = ⊤)
    (hF₀ : F₀ [] = albertUnit) (hF : Function.Surjective (nativeCoefficients F₀))
    (hpair : ∀ u v, p (u++v) = tracePairing (P u) (F₀ v))
    (htrace : ∀ v, albertTrace (F₀ v) = 3 * p v)
    (pad : ℕ → List A) (scalar : ℝ) (hscalar : 0 < scalar)
    (hpad_length : ∀ n, (pad n).length = 6*n)
    (hpad_law : ∀ u n, p (u ++ pad n) = scalar^n * p u)
    (hpadF : ∀ (u v : List A) n, F₀ ((u ++ pad n) ++ v) = scalar^n • wordMap L u.reverse (F₀ v))
    (hstream : (stationaryStreamSet p d).Nonempty) :
    ∃ (r : ℕ) (D : QuotientDatum r Glennie.Albert) (P : IntertwiningSemigroup D),
      r ≤ d ∧ D.q D.X₀ = Jordan.Native.data.unit ∧ D.u = Jordan.Native.data.trace ∧
      ∀ (w : List A) (ell : ℕ), w.length = 6*ell → ∀ c : ℝ, 0 < c →
        c • (hilbertFutureMapOf L w).toLinearMap ∈ P.projected := by
  obtain ⟨R, hR, m, J, K, hm, hret, hJK, hK, hKRec, hJ⟩ := exists_recurrentCutSupport_of_stream
    p hp hstream
  let r := (R.1 0).rank
  let E := compressedFuture R hR K
  let B := Kᴴ * R.1 0 * K
  have hσ := (hR.1.1 0).1
  have hne : R.1 0 ≠ 0 := by
    intro h
    have ht := (hR.1.1 0).2
    rw [h, Matrix.trace_zero] at ht
    exact zero_ne_one ht
  obtain ⟨Base⟩ := exists_faithfulSupport (R.1 0) hσ hne
  have hB : B.PosDef := compression_posDef_of_reconstruct hσ K hKRec
  have hE (v : List A) : (E v).PosSemidef := by
    unfold E compressedFuture
    have hp := (biWordCP R hR.1 0 v).algebraicAdjoint.positive (X := 1) Matrix.PosSemidef.one
    exact hp.conjTranspose_mul_mul_same K
  have he₀ : E [] = 1 := by
    unfold E compressedFuture
    rw [futureEffect_nil, Matrix.mul_one, hK]
  have hker : LinearMap.ker (effectCoefficients E) ≤ LinearMap.ker (nativeCoefficients F₀) := by
    apply futureCoeffKer_le_of_spanning_tests E (fun u => Kᴴ * pastState R hR.1 0 u * K) P F₀ hSpan
    intro u v
    exact (compressedFuture_pairing R hR K hK hKRec u v).trans (hpair u v)
  have hEt (v : List A) : albertTrace (F₀ v) = 3 * (Matrix.trace (B * E v)).re := by
    rw [htrace]
    have ht := compressedFuture_pairing R hR K hK hKRec [] v
    change (Matrix.trace (B * E v)).re = p v at ht
    rw [ht]
  obtain ⟨S, D, hS, _, hDR, _, hX, hU, hq⟩ := exists_traceGaugeDatum_of_future
    Base.rank_positive hB E F₀ hF₀ hF hE he₀ hker hEt
  let F := quotientOnAlbertHilbert D
  refine ⟨r, F, allIntertwiners F, Matrix.rank_le_height _, ?_, ?_, fun w ell hw c hc => ?_⟩
  · change Jordan.Native.coordinateEquiv (D.q D.X₀) = _
    rw [hX]
    rfl
  · change D.u.comp Jordan.Native.coordinateEquiv.symm.toLinearMap = _
    rw [hU]
    ext x
    rw [LinearMap.comp_apply, Jordan.Native.nativeTrace_apply]
    exact (Jordan.Native.map_trace (Jordan.Native.coordinateEquiv.symm x)).symm.trans
      (congrArg Jordan.Native.data.trace (Jordan.Native.coordinateEquiv.apply_symm_apply x))
  · obtain ⟨f, i, hf, _, hlim⟩ := exists_paddedCP_limit_of_padding pad scalar hscalar hpad_length hpad_law
      R hR m hm hret J K hJK hK hKRec hJ w ell hw
    obtain ⟨T, hTc, hTr⟩ := gauged_padded_intertwines_of_future L F₀ pad scalar hscalar hpadF E hS D hDR hq f hf w
      (fun n => m (i n) - ell) hlim
    exact ⟨(c • T, c • hilbertFutureMapOf L w), ⟨hTc.smul hc.le, F.intertwines_smul hTr c⟩, rfl⟩

theorem exists_nineLetter_recurrentSemigroup_of_stream {d : ℕ}
    (hstream : (stationaryStreamSet nineLetterLaw d).Nonempty) :
    ∃ (r : ℕ) (D : QuotientDatum r Glennie.Albert) (P : IntertwiningSemigroup D),
      r ≤ d ∧ D.q D.X₀ = Jordan.Native.data.unit ∧ D.u = Jordan.Native.data.trace ∧
      ∀ (w : List NineLetter) (ell : ℕ), w.length = 6*ell → ∀ c : ℝ, 0 < c →
        c • (hilbertFutureMap w).toLinearMap ∈ P.projected := by
  refine exists_albert_recurrentSemigroup_of_stream nineLetterMap nineLetterLaw_stationary
    (fun u => (nineLetterPrefix u).val) (fun v => (nineLetterFuture v).val) nineLetter_reachable_full
    rfl nativeFutureLinearCombination_surjective nineLetterLaw_append_pairing ?_
    (pad := scalarPadding) (scalar := scalarWordWeight) scalarWordWeight_positive
    scalarPadding_length padWordLaw padFuture hstream
  intro v
  have hv := nineLetterLaw_append_pairing [] v
  change nineLetterLaw v = tracePairing ((1/3 : ℝ) • albertUnit) (nineLetterFuture v).val at hv
  rw [tracePairing_smul_left, tracePairing_comm albertUnit, tracePairing_unit_right] at hv
  linarith only [hv]

theorem exists_nineLetter_recurrentSemigroup {d : ℕ} (hd : 0 < d)
    (hfit : ∀ L, 1 ≤ L → ChainFits (WordLaw.distributionAt nineLetterLaw nineLetterLaw_normalized L).mass d) :
    ∃ (r : ℕ) (D : QuotientDatum r Glennie.Albert) (P : IntertwiningSemigroup D),
      r ≤ d ∧ D.q D.X₀ = Jordan.Native.data.unit ∧ D.u = Jordan.Native.data.trace ∧
      ∀ (w : List NineLetter) (ell : ℕ), w.length = 6*ell → ∀ c : ℝ, 0 < c →
        c • (hilbertFutureMap w).toLinearMap ∈ P.projected := by
  exact exists_nineLetter_recurrentSemigroup_of_stream (stationaryStreamSet_nonempty nineLetterLaw nineLetterLaw_normalized hd hfit)

end FiniteMemory.Chains
