module

public import FiniteMemory.Chains.StationaryStream
public import FiniteMemory.Chains.UnreadChannel
public import FiniteMemory.Chains.AlbertWordDynamics
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section

open scoped BigOperators
open Filter Topology

namespace FiniteMemory.Chains

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Albert FiniteMemory.Jordan

local notation "E" => Glennie.Albert

private theorem iterate_trace_of_trace (U : Module.End ℝ E)
    (hU : ∀ x, Native.data.trace (U x) = Native.data.trace x) (n : ℕ) (x : E) :
    Native.data.trace (U^[n] x) = Native.data.trace x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', hU, ih]

private theorem unitSphere_normalize {x : E} (h : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem unread_tendsto_zero_of_strict (U : Module.End ℝ E)
    (hU : ∀ x, Native.data.trace (U x) = Native.data.trace x)
    (hStrict : ∀ x, Native.data.trace x = 0 → x ≠ 0 → ‖U x‖ < ‖x‖)
    {x : E} (ht : Native.data.trace x = 0) :
    Tendsto (fun n => U^[n] x) atTop (𝓝 (0 : E)) := by
  by_cases hx : x = 0
  · subst x
    have h n : U^[n] (0 : E) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
    simpa only [h] using (tendsto_const_nhds (x := (0 : E)))
  let S : Set E := Metric.sphere 0 1 ∩ Native.data.trace ⁻¹' {0}
  have hS : IsCompact S := (isCompact_sphere (0 : E) 1).inter_right
    (isClosed_singleton.preimage Native.data.trace.continuous_of_finiteDimensional)
  have hs (y : E) (hy : y ≠ 0) (hty : Native.data.trace y = 0) : (‖y‖⁻¹ • y) ∈ S := by
    exact ⟨by rw [Metric.mem_sphere, dist_zero_right, unitSphere_normalize hy], by simp [hty]⟩
  obtain ⟨y, hy, hymax⟩ := hS.exists_isMaxOn ⟨_, hs x hx ht⟩
    (U.continuous_of_finiteDimensional.norm.continuousOn)
  have hyn : ‖y‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hy.1
  have hyt : Native.data.trace y = 0 := hy.2
  let C := ‖U y‖
  have hC : 0 ≤ C := norm_nonneg _
  have hC1 : C < 1 := hyn ▸ hStrict y hyt (by
    intro h
    rw [h, norm_zero] at hyn
    exact zero_ne_one hyn)
  have hBound (z : E) (htz : Native.data.trace z = 0) : ‖U z‖ ≤ C * ‖z‖ := by
    by_cases hz : z = 0
    · simp [hz]
    have h := (isMaxOn_iff.mp hymax) (‖z‖⁻¹ • z) (hs z hz htz)
    change ‖U (‖z‖⁻¹ • z)‖ ≤ C at h
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))] at h
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [mul_comm, ← div_eq_mul_inv] at h
    exact (div_le_iff₀ hzn).mp h
  have hPow (n : ℕ) : ‖U^[n] x‖ ≤ C^n * ‖x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hBound _ ((iterate_trace_of_trace U hU n x).trans ht)).trans (mul_le_mul_of_nonneg_left ih hC)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hC hC1).mul_const ‖x‖)
    (fun _ => norm_nonneg _) hPow

namespace AlbertLetterSystem

variable {A : Type*} [Fintype A] (M : AlbertLetterSystem A)

/-- If the unread update, which discards setting and outcome, strictly shrinks every nonzero
traceless vector, then its iterates from any start state converge to `e/3`. These are the
unconditional states of the process at later and later positions. -/
theorem unread_tendsto_tracial_of_strict
    (hStrict : ∀ (x : E), Native.data.trace x = 0 → x ≠ 0 → ‖M.hilbertUnread x‖ < ‖x‖)
    (ρ : AlbertDensity) :
    Tendsto (fun n => Native.coordinateEquiv (M.unread^[n] ρ.val)) atTop
      (𝓝 (Native.coordinateEquiv tracialStart)) := by
  let z := Native.coordinateEquiv tracialStart
  let y := Native.coordinateEquiv ρ.val
  have ht : Native.data.trace (y-z) = 0 := by
    rw [map_sub, show Native.data.trace y = 1 from (Native.map_trace _).trans ρ.property.2,
      show Native.data.trace z = 1 from (Native.map_trace _).trans tracialStart_density.2, sub_self]
  have hz : M.hilbertUnread z = z := by
    rw [← M.hilbertUnread_transport]
    exact congrArg Native.coordinateEquiv M.unread_tracial
  have he (n : ℕ) : Native.coordinateEquiv (M.unread^[n] ρ.val) =
      M.hilbertUnread^[n] (y-z) + z := by
    induction n with
    | zero => change y = y-z+z; abel
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', M.hilbertUnread_transport,
        ih, map_add, hz]
  simp_rw [he]
  simpa only [zero_add] using (unread_tendsto_zero_of_strict _ M.hilbertUnread_trace hStrict ht).add_const z

private theorem streamShift_iterate {d : ℕ} (ρ : AlbertDensity)
    (R : StreamChoiData A d) (hR : R ∈ stationaryStreamSet (M.lawFrom ρ) d)
    (n : ℕ) (w : List A) :
    streamProbability (streamShift^[n] R) w = Native.nativeTrace
      (wordMap M.letter w (M.unread^[n] ρ.val)) := by
  induction n generalizing w with
  | zero => exact hR.2 w
  | succ n ih =>
    rw [Function.iterate_succ_apply', streamProbability_shift]
    simp_rw [ih]
    simp only [wordMap_cons, mul_apply_eq_comp, Function.iterate_succ_apply', AlbertLetterSystem.unread,
      LinearMap.sum_apply, map_sum]

/-- Exact LPS in CP form of bounded bond dimension from an arbitrary start give a one-sided
normalized LPS of the same bound for the process from `e/3`, under strict unread contraction. -/
theorem tracialStream_of_fits_of_strict {d : ℕ} (hd : 0 < d)
    (hStrict : ∀ (x : E), Native.data.trace x = 0 → x ≠ 0 → ‖M.hilbertUnread x‖ < ‖x‖)
    (ρ : AlbertDensity)
    (hfit : ∀ L, 1 ≤ L → ChainFits (WordLaw.distributionAt (M.lawFrom ρ) (M.lawFrom_normalized ρ) L).mass d) :
    (stationaryStreamSet M.law d).Nonempty := by
  obtain ⟨R, hR⟩ := stationaryStreamSet_nonempty (M.lawFrom ρ) (M.lawFrom_normalized ρ) hd hfit
  let _ : FirstCountableTopology (StreamChoiData A d) := by
    let _ : Countable A := Finite.to_countable
    change FirstCountableTopology
      ((Unit → Fin d → Fin d → ℂ) × (ℕ → A → (Fin d × Fin d) → (Fin d × Fin d) → ℂ))
    infer_instance
  let S : Set (StreamChoiData A d) := {X | IsNormalizedFiniteCPModel X}
  have hc : IsCompact S := isCompact_normalized_finiteCPModels d Unit ℕ (fun _ => A)
  have hSn (n : ℕ) : streamShift^[n] R ∈ S := by
    induction n with
    | zero => exact hR.1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact streamShift_normalized _ ih
  obtain ⟨Z, hZ, j, hj, hlim⟩ := hc.tendsto_subseq hSn
  refine ⟨Z, hZ, fun w => ?_⟩
  have hz := ((continuous_streamProbability (d := d) w).tendsto Z).comp hlim
  let f := Native.nativeTrace.comp ((wordMap M.letter w).comp Native.coordinateEquiv.symm.toLinearMap)
  have ht := (f.continuous_of_finiteDimensional.tendsto (Native.coordinateEquiv tracialStart)).comp
    ((M.unread_tendsto_tracial_of_strict hStrict ρ).comp hj.tendsto_atTop)
  have hconst (v : Albert) : f (Native.coordinateEquiv v) = Native.nativeTrace (wordMap M.letter w v) := by
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have ht' : Tendsto (fun n => streamProbability (streamShift^[j n] R) w) atTop (𝓝 (M.law w)) := by
    change Tendsto (fun n => f (Native.coordinateEquiv (M.unread^[j n] ρ.val)))
      atTop (𝓝 (f (Native.coordinateEquiv tracialStart))) at ht
    simp_rw [hconst] at ht
    simp_rw [M.streamShift_iterate ρ R hR]
    exact ht
  exact tendsto_nhds_unique hz ht'

end AlbertLetterSystem

def nineLetterLetterSystem : AlbertLetterSystem NineLetter where
  letter := nineLetterMap
  positive a _ hx := nineLetterMap_positive a hx
  adjoint := nineLetterMap_self_adjoint
  trace_sum := nineLetterMap_trace_sum
  unit_sum := by
    have hs := nineLetterMap_fixes_tracial_sum
    simp only [tracialStart, map_smul, ← Finset.smul_sum] at hs
    exact smul_right_injective Albert (by norm_num : (1/3 : ℝ) ≠ 0) hs

private theorem nineLetterLetterSystem_strict (x : E) (ht : Native.data.trace x = 0) (hx : x ≠ 0) :
    ‖nineLetterLetterSystem.hilbertUnread x‖ < ‖x‖ := by
  obtain ⟨y, rfl⟩ := Native.coordinateEquiv.surjective x
  rw [← nineLetterLetterSystem.hilbertUnread_transport y]
  change ‖Native.coordinateEquiv (unreadNineLetter y)‖ < ‖Native.coordinateEquiv y‖
  rw [unreadNineLetter_transport y]
  exact unreadNineLetterHilbert_norm_lt ht hx

/-- The unread iterate converges from every state to the maximally mixed state `e/3`. -/
theorem unread_tendsto_tracial (ρ : AlbertDensity) :
    Tendsto (fun n => Native.coordinateEquiv (unreadNineLetter^[n] ρ.val)) atTop
      (𝓝 (Native.coordinateEquiv tracialStart)) :=
  nineLetterLetterSystem.unread_tendsto_tracial_of_strict nineLetterLetterSystem_strict ρ

def nineLetterLawFrom (ρ : AlbertDensity) : WordLaw NineLetter := nineLetterLetterSystem.lawFrom ρ

theorem nineLetterLawFrom_normalized (ρ : AlbertDensity) : (nineLetterLawFrom ρ).Normalized :=
  nineLetterLetterSystem.lawFrom_normalized ρ

theorem nineLetterLawFrom_distribution (ρ : AlbertDensity) (n : ℕ) :
    WordLaw.distributionAt (nineLetterLawFrom ρ) (nineLetterLawFrom_normalized ρ) n =
      albertDistribution nineLetterMap (fun a _ hx => nineLetterMap_positive a hx) nineLetterMap_trace_sum n ρ := rfl

theorem continuous_nineLetterMap (a : NineLetter) : Continuous (nineLetterMap a) := by
  let y := Real.sqrt (1/18 : ℝ) • (albertUnit + nineLetterAtom a)
  have h := continuous_quadraticMap.comp
    ((continuous_const (y := y)).prodMk (continuous_id : Continuous (id : Albert → Albert)))
  apply h.congr
  intro x
  change quadraticMap y x = nineLetterMap a x
  dsimp only [y]
  rw [nineLetterMap_apply, quadraticMap_smul_left, Real.sq_sqrt (by norm_num)]

/-- If for every length an LPS of bond dimension at most `d` reproduces the marginal of the
nine-letter process from some fixed start state, then a one-sided normalized LPS of bond dimension
`d` reproduces the process from `e/3`. -/
theorem nineLetter_tracial_stream_of_fits {d : ℕ} (hd : 0 < d) (ρ : AlbertDensity)
    (hfit : ∀ L, 1 ≤ L → ChainFits
      (WordLaw.distributionAt (nineLetterLawFrom ρ) (nineLetterLawFrom_normalized ρ) L).mass d) :
    (stationaryStreamSet nineLetterLaw d).Nonempty :=
  nineLetterLetterSystem.tracialStream_of_fits_of_strict hd nineLetterLetterSystem_strict ρ hfit

end FiniteMemory.Chains
