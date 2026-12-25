module

public import FiniteMemory.Chains.AdjointSupport
public import FiniteMemory.Chains.FutureTrace
public import FiniteMemory.Chains.RecurrentSupport
public import FiniteMemory.Chains.ScalarPadding
public import FiniteMemory.Chains.SettingWeights

@[expose] public section

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator
open Filter Topology

namespace FiniteMemory.Chains

open AlbertSequential FiniteMemory.Albert

theorem windowStream_shift_iterate {A : Type*} {d : ℕ} (R : TwoSidedChoiData A d)
    (s : ℤ) (n : ℕ) :
    windowStream (twoSidedShift^[n] R) s = windowStream R (s+(n:ℤ)) := by
  apply Prod.ext
  · funext _
    exact twoSidedShift_iterate_state R n s
  · funext j
    change (twoSidedShift^[n] R).2 (s+(j:ℤ)) = R.2 ((s+(n:ℤ))+(j:ℤ))
    rw [twoSidedShift_iterate_site, add_right_comm]

theorem future_at_sixShift {A : Type*} [Fintype A] {d : ℕ} (R : TwoSidedChoiData A d)
    (hR : IsNormalizedFiniteCPModel R) (v : List A) (n : ℕ) :
    explicitFutureEffect ((twoSidedShift^[6])^[n] R) 0 v =
      futureEffect R hR (6*n:ℕ) v := by
  rw [futureEffect_eq_explicit, ← Function.iterate_mul]
  unfold explicitFutureEffect
  rw [windowStream_shift_iterate, zero_add]

private theorem mono_nat_self_le {m : ℕ → ℕ} (h : StrictMono m) (n : ℕ) : n ≤ m n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h (Nat.lt_succ_self n)))

/-- In fixed compressed coordinates a rescaled padding map has exactly the
uncompressed adjoint action on the supported return observables. Padding inserts
words that act as scalars, here of length `6*n`. -/
noncomputable def rescaledCutAdjoint {d r : ℕ} (K J : Rect d r) (T : RectCPMap d d)
    (c : ℝ) (hc : 0 ≤ c) : MatrixMap r :=
  LinearMap.toContinuousLinearMap
    (((cutAdjoint K T).comp (RectCPMap.congruence J)).rescale c hc).map

theorem rescaledCutAdjoint_isCP {d r : ℕ} (K J : Rect d r) (T : RectCPMap d d)
    (c : ℝ) (hc : 0 ≤ c) : IsCP (rescaledCutAdjoint K J T c hc) :=
  (isRectCP_iff_rectAmplifiesPositive _).mp
    (((cutAdjoint K T).comp (RectCPMap.congruence J)).rescale c hc).isCP

theorem rescaledCutAdjoint_apply {d r : ℕ} (K J : Rect d r) (T : RectCPMap d d)
    (c : ℝ) (hc : 0 ≤ c) (Y : Square r) :
    rescaledCutAdjoint K J T c hc Y = (c : ℂ) • cutAdjoint K T (J * Y * Jᴴ) := rfl

set_option maxHeartbeats 1200000 in
/-- Recurrent position padding with the precise six-letter scalar. The returned
limit is completely positive and has the stated action on all future generators
through one common convergent subsequence. -/
theorem exists_paddedCP_limit_of_padding {A : Type*} [Fintype A] {d : ℕ} {p : WordLaw A}
    (pad : ℕ → List A) (scalar : ℝ) (hscalar : 0 < scalar)
    (hpad_length : ∀ n, (pad n).length = 6*n)
    (hpad_law : ∀ u n, p (u ++ pad n) = scalar^n * p u)
    (R : TwoSidedChoiData A d) (hR : R ∈ twoSidedSet p d)
    (m : ℕ → ℕ) (hm : StrictMono m)
    (hret : Tendsto (fun n => (twoSidedShift^[6])^[m n] R) atTop (𝓝 R))
    (J : ℕ → Rect d (R.1 0).rank) (K : Rect d (R.1 0).rank) (hJK : Tendsto J atTop (𝓝 K))
    (hK : Kᴴ * K = 1) (hKRec : K * (Kᴴ * R.1 0 * K) * Kᴴ = R.1 0)
    (hJ : ∀ n, (J n)ᴴ * J n = 1 ∧
      J n * ((J n)ᴴ * R.1 (6*m n:ℕ) * J n) * (J n)ᴴ = R.1 (6*m n:ℕ))
    (w : List A) (ell : ℕ) (hw : w.length = 6*ell) :
    ∃ (f : MatrixMap (R.1 0).rank) (i : ℕ → ℕ), IsCP f ∧ StrictMono i ∧
      ∀ v : List A, Tendsto
        (fun n => ((scalar ^ (m (i n) - ell))⁻¹ : ℝ) •
          compressedFuture R hR K ((w ++ pad (m (i n) - ell)) ++ v))
        atTop (𝓝 (f (compressedFuture R hR K v))) := by
  let r := (R.1 0).rank
  let σ := R.1 0
  let B := Kᴴ * σ * K
  have hσ : σ.PosSemidef := (hR.1.1 0).1
  have hne : σ ≠ 0 := by
    intro h
    have he := (hR.1.1 0).2
    change σ.trace = 1 at he
    rw [h, Matrix.trace_zero] at he
    exact zero_ne_one he
  obtain ⟨Base⟩ := exists_faithfulSupport σ hσ hne
  have hr : 0 < r := Base.rank_positive
  obtain ⟨μ, hμ, hLow⟩ := posDef_exists_subtract_positive_scalar hr
    (compression_posDef_of_reconstruct hσ K hKRec)
  let N (n : ℕ) := n + ell
  let k (n : ℕ) := m (N n) - ell
  let t (n : ℕ) := 6 * m (N n)
  let u (n : ℕ) := w ++ pad (k n)
  let c (n : ℕ) := (scalar ^ k n)⁻¹
  have hc (n : ℕ) : 0 < c n := inv_pos.mpr (pow_pos hscalar _)
  have hu (n : ℕ) : (u n).length = t n := by
    have hℓ : ell ≤ m (N n) := (Nat.le_add_left ell n).trans (mono_nat_self_le hm _)
    dsimp only [N] at hℓ
    dsimp only [u, t, k, N]
    rw [List.length_append, hw, hpad_length, ← Nat.mul_add]
    congr 1
    omega
  let T (n : ℕ) := biWordCP R hR.1 0 (u n)
  let D (n : ℕ) := cutAdjoint K (T n)
  let F (n : ℕ) : MatrixMap r := rescaledCutAdjoint K (J (N n)) (T n) (c n) (hc n).le
  have hFc (n : ℕ) : IsCP (F n) := rescaledCutAdjoint_isCP _ _ _ _ _
  have hDdrop (n : ℕ) (Y : Square d) :
      D n (J (N n) * ((J (N n))ᴴ * Y * J (N n)) * (J (N n))ᴴ) = D n Y := by
    have hdom := biWordCP_dominated hR 0 (u n)
    rw [zero_add, hu n] at hdom
    exact cutAdjoint_drop_complement _ _ hK (hJ (N n)).1 _ (cutAdjoint_kernel_complement
      K (J (N n)) (hJ (N n)).1 hKRec (hJ (N n)).2 hμ hLow _ hσ hdom) Y
  have hTrace (n : ℕ) : (B * F n 1).trace.re = p w := by
    have h₁ : (J (N n))ᴴ * (1 : Square d) * J (N n) = 1 := by
      rw [Matrix.mul_one, (hJ (N n)).1]
    have h₂ : D n (J (N n) * (1 : Square r) * (J (N n))ᴴ) = D n 1 := by
      have h := hDdrop n 1
      rw [h₁] at h
      exact h
    change (B * rescaledCutAdjoint K (J (N n)) (T n) (c n) (hc n).le 1).trace.re = _
    rw [rescaledCutAdjoint_apply]
    change (B * ((c n : ℂ) • D n _)).trace.re = _
    rw [h₂, Matrix.mul_smul, Matrix.trace_smul]
    change (((c n : ℂ) * (B * cutAdjoint K (T n) 1).trace).re) = _
    rw [cutAdjoint_trace K hKRec, Matrix.one_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hp : (T n σ).trace.re = p (u n) := (hR.2 0).2 (u n)
    rw [hp]
    change (scalar ^ k n)⁻¹ * p (w ++ pad (k n)) = _
    rw [hpad_law, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hscalar.ne'), one_mul]
  have hBound (n : ℕ) : ‖F n‖ ≤ p w / μ := by
    have hP : (F n 1).PosSemidef := (hFc n).pos Matrix.PosSemidef.one
    apply ((hFc n).norm_le_apply_one.trans (norm_le_matrixTrace hP)).trans
    have ht := trace_pos_mul_lower hLow hP
    rw [hTrace] at ht
    exact (le_div_iff₀ hμ).2 (by simpa only [matrixTrace, mul_comm] using ht)
  let _ : FiniteDimensional ℂ (MatrixMap r) := FiniteDimensional.of_injective
    (ContinuousLinearMap.coeLM ℂ : MatrixMap r →ₗ[ℂ] (Square r →ₗ[ℂ] Square r))
    (fun f g h => by
      apply ContinuousLinearMap.ext
      intro x
      exact congrArg (fun L : Square r →ₗ[ℂ] Square r => L x) h)
  let _ : ProperSpace (MatrixMap r) := FiniteDimensional.proper ℂ (MatrixMap r)
  have hFcompact : IsCompact (Metric.closedBall (0 : MatrixMap r) (p w / μ)) :=
    isCompact_closedBall _ _
  obtain ⟨f, _, j, hj, hflim⟩ := hFcompact.tendsto_subseq (fun n => by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hBound n)
  have hCP : IsCP f := IsCP.isClosed_set.mem_of_tendsto hflim
    (Eventually.of_forall fun n => hFc (j n))
  let i := N ∘ j
  have hi : StrictMono i := fun a b hab => Nat.add_lt_add_right (hj hab) ell
  refine ⟨f, i, hCP, hi, fun v => ?_⟩
  let Z (n : ℕ) : Square r :=
    (J (N n))ᴴ * futureEffect R hR.1 (t n:ℕ) v * J (N n)
  have hZret : Tendsto (fun n => futureEffect R hR.1 (t n:ℕ) v) atTop
      (𝓝 (futureEffect R hR.1 0 v)) := by
    have h := ((continuous_explicitFutureEffect (d := d) 0 v).tendsto R).comp
      (hret.comp (tendsto_add_atTop_nat ell))
    change Tendsto (fun n => explicitFutureEffect ((twoSidedShift^[6])^[m (N n)] R) 0 v)
      atTop (𝓝 (explicitFutureEffect R 0 v)) at h
    simp_rw [future_at_sixShift R hR.1] at h
    rw [← futureEffect_eq_explicit R hR.1] at h
    exact h
  have hJN : Tendsto (J ∘ N) atTop (𝓝 K) := hJK.comp (tendsto_add_atTop_nat ell)
  have hZ : Tendsto Z atTop (𝓝 (compressedFuture R hR K v)) := by
    let g (p : Rect d r × Square d) := p.1ᴴ * p.2 * p.1
    have hg : Continuous g := by unfold g; fun_prop
    have hp : Tendsto (fun n => (J (N n), futureEffect R hR.1 (t n:ℕ) v)) atTop
        (𝓝 (K, futureEffect R hR.1 0 v)) := hJN.prodMk_nhds hZret
    have h := (hg.tendsto (K, futureEffect R hR.1 0 v)).comp hp
    exact h
  have hEval : Continuous (fun z : MatrixMap r × Square r => z.1 z.2) := by fun_prop
  have h := (hEval.tendsto (f, compressedFuture R hR K v)).comp
    (hflim.prodMk_nhds (hZ.comp hj.tendsto_atTop))
  have hAct (n : ℕ) : F n (Z n) =
      (c n : ℂ) • compressedFuture R hR K (u n ++ v) := by
    unfold F
    rw [rescaledCutAdjoint_apply]
    change (c n : ℂ) • D n (J (N n) * Z n * (J (N n))ᴴ) = _
    rw [show Z n = (J (N n))ᴴ * futureEffect R hR.1 (t n:ℕ) v * J (N n) from rfl, hDdrop]
    unfold compressedFuture
    rw [futureEffect_append]
    simp only [zero_add, hu n]
    change (c n : ℂ) • (Kᴴ * (T n).algebraicAdjoint (futureEffect R hR.1 (t n:ℕ) v) * (Kᴴ)ᴴ) = _
    rw [Matrix.conjTranspose_conjTranspose]
  change Tendsto (fun n => F (j n) (Z (j n))) atTop
    (𝓝 (f (compressedFuture R hR K v))) at h
  simp_rw [hAct] at h
  exact h

/-- The padded CP limit for the nine-letter process. -/
theorem exists_paddedCP_limit {d : ℕ} (R : TwoSidedChoiData NineLetter d)
    (hR : R ∈ twoSidedSet nineLetterLaw d)
    (m : ℕ → ℕ) (hm : StrictMono m)
    (hret : Tendsto (fun n => (twoSidedShift^[6])^[m n] R) atTop (𝓝 R))
    (J : ℕ → Rect d (R.1 0).rank) (K : Rect d (R.1 0).rank) (hJK : Tendsto J atTop (𝓝 K))
    (hK : Kᴴ * K = 1) (hKRec : K * (Kᴴ * R.1 0 * K) * Kᴴ = R.1 0)
    (hJ : ∀ n, (J n)ᴴ * J n = 1 ∧
      J n * ((J n)ᴴ * R.1 (6*m n:ℕ) * J n) * (J n)ᴴ = R.1 (6*m n:ℕ))
    (w : List NineLetter) (ell : ℕ) (hw : w.length = 6*ell) :
    ∃ (f : MatrixMap (R.1 0).rank) (i : ℕ → ℕ), IsCP f ∧ StrictMono i ∧
      ∀ v : List NineLetter, Tendsto
        (fun n => ((scalarWordWeight ^ (m (i n) - ell))⁻¹ : ℝ) •
          compressedFuture R hR K ((w ++ scalarPadding (m (i n) - ell)) ++ v))
        atTop (𝓝 (f (compressedFuture R hR K v))) :=
  exists_paddedCP_limit_of_padding scalarPadding scalarWordWeight scalarWordWeight_positive
    scalarPadding_length padWordLaw R hR m hm hret J K hJK hK hKRec hJ w ell hw

end FiniteMemory.Chains
