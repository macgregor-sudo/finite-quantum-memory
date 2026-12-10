module

public import FiniteMemory.Twelve.Cuts.Limit
public import FiniteMemory.Twelve.WordDensity

/-!
Step 9 of the proof of Theorem 6.9, part 4: limit factors for all words give a projected complex
psd lift of the Albert cone of the same size.

Given psd `A_u, B_v` of size `d` with `tr(A_u B_v) = rec(uv)` and `tr A_u ≤ rec(u)`
(`limit_factors`), take the slice `S = span_ℝ {A_u}`. The observation map
`ι x = (v ↦ tr(T_v x))` on the Albert algebra is injective (the nine-letter realization is
minimal) and `ι(T_u e/3) = (v ↦ tr(A_u B_v))`, so `χ = ι⁻¹ ∘ τ` with `τ X = (v ↦ tr(X B_v))` is
a linear projection `S → Alb`. Psd slice elements land in the cone: by word reversal their
observations are pairings with the normalized reachable states, which are dense in the state space
(Lemma 6.8), so nonnegative observations give positivity by self-duality. Conversely, the
normalized `A_u` lie in a compact trace-bounded set, so every state is the image of a psd element
of the slice.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.CutsAux

open Topology Filter Set Matrix AlbertSequential FiniteMemory.Albert FiniteMemory.Chains
  FiniteMemory.Jordan
open scoped ComplexOrder

local instance : IsTopologicalAddGroup AlbertSequential.Octonion :=
  inferInstanceAs (IsTopologicalAddGroup (Quaternion ℝ × Quaternion ℝ))
local instance : ContinuousSMul ℝ AlbertSequential.Octonion :=
  inferInstanceAs (ContinuousSMul ℝ (Quaternion ℝ × Quaternion ℝ))
local instance : T2Space AlbertSequential.Octonion := inferInstanceAs (T2Space (Quaternion ℝ × Quaternion ℝ))
local instance : IsTopologicalAddGroup Albert :=
  inferInstanceAs (IsTopologicalAddGroup ((Fin 3 → ℝ) × (Fin 3 → AlbertSequential.Octonion)))
local instance : ContinuousSMul ℝ Albert :=
  inferInstanceAs (ContinuousSMul ℝ ((Fin 3 → ℝ) × (Fin 3 → AlbertSequential.Octonion)))
local instance : T2Space Albert := inferInstanceAs (T2Space ((Fin 3 → ℝ) × (Fin 3 → AlbertSequential.Octonion)))

/-- The observation map `x ↦ (v ↦ tr(T_v x))`. -/
def obs : Albert →ₗ[ℝ] (List FiniteMemoryTargets.Letter → ℝ) :=
  LinearMap.pi fun v => Jordan.Native.nativeTrace.comp (FiniteMemory.wordMap nineLetterMap v)

theorem obs_apply (x : Albert) (v : List FiniteMemoryTargets.Letter) :
    obs x v = albertTrace (FiniteMemory.wordMap nineLetterMap v x) := by
  simp [obs]

theorem obs_injective : Function.Injective obs := by
  intro x y h
  apply LinearModel.eq_of_observable nineLetterModel nineLetter_minimal.2
  intro w
  have := congrFun h w
  simpa [obs_apply, nineLetterModel, nineLetterReadout] using this

theorem continuous_obs : Continuous obs := LinearMap.continuous_of_finiteDimensional _

/-- The pairing map `X ↦ (v ↦ tr(X B_v))`. -/
def tau {d : ℕ} (B : List FiniteMemoryTargets.Letter → FiniteMemoryTargets.Mat d) :
    FiniteMemoryTargets.Mat d →ₗ[ℝ] (List FiniteMemoryTargets.Letter → ℝ) where
  toFun X v := pair X (B v)
  map_add' X Y := by funext v; simp [pair, Matrix.add_mul, Matrix.trace_add]
  map_smul' c X := by funext v; simp [pair, Matrix.trace_smul]

theorem continuous_tau {d : ℕ} (B : List FiniteMemoryTargets.Letter → FiniteMemoryTargets.Mat d) :
    Continuous (tau B) := LinearMap.continuous_of_finiteDimensional _

theorem tr_eq_albertTrace (x : FiniteMemoryTargets.Albert) :
    FiniteMemoryTargets.tr x = albertTrace x := by
  unfold FiniteMemoryTargets.tr albertTrace
  rfl

theorem prefixState_eq (w : List FiniteMemoryTargets.Letter) :
    prefixState w = ((FiniteMemoryTargets.record w)⁻¹ •
      FiniteMemory.wordMap nineLetterMap w tracialStart : Albert) := by
  unfold prefixState
  rw [Psi.foldl_start_eq]
  rfl

theorem tracePairing_tracialStart (x : Albert) :
    tracePairing x tracialStart = (1 / 3 : ℝ) * albertTrace x := by
  have h : tracialStart = (1 / 3 : ℝ) • albertUnit := rfl
  rw [h, tracePairing_smul_right, NativeAnalysis.tracePairing_unit_right]

/-- `x ↦ ⟨z, x⟩` as a linear functional. -/
def pairWith (z : Albert) : Albert →ₗ[ℝ] ℝ where
  toFun x := tracePairing z x
  map_add' x y := tracePairing_add_right z x y
  map_smul' c x := tracePairing_smul_right c z x

theorem tracePairing_prefixState_nonneg {z : Albert} (hz : ∀ v, 0 ≤ obs z v)
    (u : List FiniteMemoryTargets.Letter) : 0 ≤ tracePairing z (prefixState u : Albert) := by
  rw [prefixState_eq, tracePairing_smul_right]
  refine mul_nonneg (inv_nonneg.mpr (record_nonneg u)) ?_
  have h1 := nineLetterWord_trace_adjoint u.reverse z tracialStart
  rw [List.reverse_reverse] at h1
  rw [← h1, tracePairing_tracialStart]
  have := hz u.reverse
  rw [obs_apply] at this
  positivity

theorem tracePairing_density_nonneg {z : Albert} (hz : ∀ v, 0 ≤ obs z v)
    {ρ : FiniteMemoryTargets.Albert} (hρ : ρ ∈ densities) : 0 ≤ tracePairing z (ρ : Albert) := by
  have hcont : Continuous (fun x : Albert => tracePairing z x) :=
    LinearMap.continuous_of_finiteDimensional (pairWith z)
  have hcl : IsClosed {x : Albert | 0 ≤ tracePairing z x} :=
    isClosed_le continuous_const hcont
  have h1 : (ρ : Albert) ∈ closure (Set.range fun u => (prefixState u : Albert)) := wordDensity.2 hρ
  have hsub : Set.range (fun u => (prefixState u : Albert)) ⊆ {x : Albert | 0 ≤ tracePairing z x} := by
    rintro _ ⟨u, rfl⟩
    exact tracePairing_prefixState_nonneg hz u
  exact hcl.closure_subset_iff.mpr hsub h1

/-- Nonnegative observations force positivity. -/
theorem isPositive_of_obs_nonneg {z : Albert} (hz : ∀ v, 0 ≤ obs z v) : IsPositive z := by
  apply (NativeAnalysis.isPositive_iff_dual_squares z).mpr
  intro y
  rcases (NativeAnalysis.tracePairing_self_nonneg y).lt_or_eq with htp | ht0
  · set t := tracePairing y y with ht
    obtain ⟨y', hy'⟩ := NativeAnalysis.isPositive_smul t⁻¹ (jordanMul y y)
      (inv_nonneg.mpr htp.le) ⟨y, rfl⟩
    have hmem : ((t⁻¹ • jordanMul y y : Albert) : FiniteMemoryTargets.Albert) ∈ densities := by
      refine ⟨⟨y', hy'.trans (FiniteMemoryTargets.jordan_eq y' y').symm⟩, ?_⟩
      rw [Psi.tr_smul]
      change t⁻¹ * tracePairing y y = 1
      rw [← ht, inv_mul_cancel₀ htp.ne']
    have h2 := tracePairing_density_nonneg hz hmem
    rw [tracePairing_smul_right] at h2
    have h3 : tracePairing z (jordanMul y y) = t * (t⁻¹ * tracePairing z (jordanMul y y)) :=
      (mul_inv_cancel_left₀ htp.ne' _).symm
    rw [h3]
    exact mul_nonneg htp.le h2
  · have hy0 : y = 0 := (NativeAnalysis.tracePairing_self_eq_zero y).mp ht0.symm
    rw [hy0, jordanMul_zero_left]
    exact (show tracePairing z 0 = 0 from (pairWith z).map_zero).ge

theorem obs_word {d : ℕ} {A B : List FiniteMemoryTargets.Letter → FiniteMemoryTargets.Mat d}
    (hAB : ∀ u v, pair (A u) (B v) = FiniteMemoryTargets.record (u ++ v))
    (u : List FiniteMemoryTargets.Letter) :
    obs (FiniteMemory.wordMap nineLetterMap u tracialStart) = tau B (A u) := by
  funext v
  rw [obs_apply]
  change _ = pair (A u) (B v)
  rw [hAB, Psi.record_eq_trace, FiniteMemory.wordMap_append, mul_apply_eq_comp]

/-- A projected complex psd lift from limit factors. -/
theorem lift_of_factors (d : ℕ) (A B : List FiniteMemoryTargets.Letter → FiniteMemoryTargets.Mat d)
    (hA : ∀ u, (A u).PosSemidef) (hB : ∀ v, (B v).PosSemidef)
    (hAB : ∀ u v, pair (A u) (B v) = FiniteMemoryTargets.record (u ++ v))
    (htr : ∀ u, (A u).trace.re ≤ FiniteMemoryTargets.record u) : Nonempty (ComplexPsdLift d) := by
  let S : Submodule ℝ (FiniteMemoryTargets.Mat d) := Submodule.span ℝ (Set.range A)
  have hherm : ∀ X ∈ S, X.IsHermitian := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨u, rfl⟩ := hx; exact (hA u).1
    | zero => exact Matrix.isHermitian_zero
    | add x y _ _ hx hy => exact hx.add hy
    | smul c x _ hx => exact hx.smul rfl
  have hτ : S ≤ (LinearMap.range obs).comap (tau B) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨_, obs_word hAB u⟩
  let e := LinearEquiv.ofInjective obs obs_injective
  let proj : S →ₗ[ℝ] Albert := e.symm.toLinearMap ∘ₗ
    ((tau B) ∘ₗ S.subtype).codRestrict (LinearMap.range obs) (fun X => hτ X.2)
  have hproj : ∀ X : S, obs (proj X) = tau B X := by
    intro X
    have h := LinearEquiv.ofInjective_apply obs (h := obs_injective) (proj X)
    have h1 : e (proj X) = ((tau B) ∘ₗ S.subtype).codRestrict (LinearMap.range obs)
        (fun X => hτ X.2) X := e.apply_symm_apply _
    rw [← h]
    change ((e (proj X) : LinearMap.range obs) : List FiniteMemoryTargets.Letter → ℝ) = _
    rw [h1]
    rfl
  refine ⟨⟨S, hherm, proj, ?_⟩⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨X, hX, rfl⟩
    apply isPositive_of_obs_nonneg
    intro v
    rw [hproj]
    exact pair_nonneg hX (hB v)
  · intro z hz
    have hz' : IsPositive z := hz
    rcases (NativeAnalysis.isPositive_trace_nonnegative z hz').lt_or_eq with htp | ht0
    · set t := albertTrace z with ht
      obtain ⟨y', hy'⟩ := NativeAnalysis.isPositive_smul t⁻¹ z (inv_nonneg.mpr htp.le) hz'
      have hρ : ((t⁻¹ • z : Albert) : FiniteMemoryTargets.Albert) ∈ densities := by
        refine ⟨⟨y', hy'.trans (FiniteMemoryTargets.jordan_eq y' y').symm⟩, ?_⟩
        rw [Psi.tr_smul, ← ht, inv_mul_cancel₀ htp.ne']
      let K : Set (FiniteMemoryTargets.Mat d) := boundedPsd d 1 ∩ (S : Set _)
      have hK : IsCompact K :=
        (isCompact_boundedPsd d 1).inter_right S.isClosed_of_finiteDimensional
      have hsub : obs '' Set.range (fun u => (prefixState u : Albert)) ⊆ tau B '' K := by
        rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        have hr := Psi.record_pos u
        refine ⟨(FiniteMemoryTargets.record u)⁻¹ • A u,
          ⟨⟨(hA u).smul (inv_nonneg.mpr hr.le), ?_⟩,
            S.smul_mem _ (Submodule.subset_span ⟨u, rfl⟩)⟩, ?_⟩
        · change ((FiniteMemoryTargets.record u)⁻¹ • A u).trace.re ≤ 1
          simp only [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
          rw [inv_mul_le_iff₀ hr, mul_one]
          exact htr u
        · rw [map_smul, ← obs_word hAB u, ← map_smul]
          exact congrArg obs (prefixState_eq u).symm
      have h1 : (t⁻¹ • z : Albert) ∈ closure (Set.range fun u => (prefixState u : Albert)) :=
        wordDensity.2 hρ
      have hcl := mem_closure_image continuous_obs.continuousAt h1
      have hmem : obs (t⁻¹ • z) ∈ tau B '' K :=
        (hK.image (continuous_tau B)).isClosed.closure_subset_iff.mpr hsub hcl
      obtain ⟨X, ⟨hXpsd, hXS⟩, hX⟩ := hmem
      refine ⟨⟨t • X, S.smul_mem t hXS⟩, hXpsd.1.smul htp.le, ?_⟩
      apply obs_injective
      rw [hproj]
      change tau B (t • X) = obs z
      rw [map_smul, hX, ← map_smul, smul_inv_smul₀ htp.ne']
    · obtain ⟨y, rfl⟩ := hz'
      have hy0 : y = 0 := (NativeAnalysis.tracePairing_self_eq_zero y).mp ht0.symm
      refine ⟨0, Matrix.PosSemidef.zero, ?_⟩
      rw [map_zero, hy0, jordanMul_zero_left]

/-- If every square Hankel block has a psd factorization of size `d`, the Albert cone has a projected
complex psd lift of size `d`. -/
theorem lift_of_cuts (d : ℕ) (h : ∀ n, HasPSDFactorization (cutTable n n) d) :
    Nonempty (ComplexPsdLift d) := by
  obtain ⟨A, B, hA, hB, hAB, htr⟩ := limit_factors d h
  exact lift_of_factors d A B hA hB hAB htr

end FiniteMemory.Twelve.CutsAux
