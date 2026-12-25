module

public import ThreeAtomAndFourPoint
public import CompleteMeasurementMarkov
public import NativeFiniteInstrumentSimulation

/-! Consequences of the atom and ideal-test results in `albert-sequential-measurements` v2.0.0,
using `ThreeAtomAndFourPoint`, `CompleteMeasurementMarkov` and `NativeFiniteInstrumentSimulation`. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential
open scoped BigOperators

/-- Three Albert atoms lie in a common unital Jordan copy of the complex Hermitian
3 × 3 matrices, by `AlbertSequential.complexTripleContract_holds`. -/
theorem three_atoms_common_complex_window (p : Fin 3 → Albert) (hp : ∀ i, IsAtom (p i)) :
    ∃ W : ComplexWindow, ∀ i, W.Contains (p i) :=
  complexTripleContract_holds.common_window p hp

/-- A common unital Jordan copy of the concrete quaternionic Hermitian matrices.
No compatibility with the trace is assumed in this predicate. -/
def HasCommonQuaternionicCopy (p : Fin 4 → Albert) : Prop :=
  ∃ f : QuatHermitian3 →ₗ[ℝ] Albert, Function.Injective f ∧ f 1 = albertUnit ∧
    (∀ x y z : QuatHermitian3,
      (z : QuatMatrix3) =
        (1 / 2 : ℝ) • ((x : QuatMatrix3) * (y : QuatMatrix3) +
          (y : QuatMatrix3) * (x : QuatMatrix3)) →
      f z = jordanMul (f x) (f y)) ∧
    ∀ i, p i ∈ LinearMap.range f

private theorem quaternionic_copy_does_not_generate (p : Fin 4 → Albert)
    (h : HasCommonQuaternionicCopy p) : ¬ GeneratesAlbert p := by
  obtain ⟨f, hf, hu, hprod, hp⟩ := h
  let B : NativeJordanSubalgebra := {
    carrier := LinearMap.range f
    unit_mem := ⟨1, hu⟩
    product_mem := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := quatHermitian_product_closed x y
      exact ⟨z, hprod x y z hz⟩ }
  intro hgen
  have htop : LinearMap.range f = ⊤ := by
    apply top_unique
    intro x _
    exact hgen x B hp
  have hd := (LinearEquiv.ofInjective f hf).finrank_eq
  rw [htop, finrank_top, AlbertSequential.native_finrank,
    quatHermitian3_finrank] at hd
  norm_num at hd

attribute [local irreducible] fourPointInvariant

/-- For four Albert atoms the invariant is nonnegative. It vanishes exactly when the atoms
lie in a common unital quaternionic Hermitian copy and is positive exactly when they
generate the Albert algebra. The converse permits any such unital copy. -/
theorem four_atom_invariant (p : Fin 4 → Albert) (hp : ∀ i, IsAtom (p i)) :
    0 ≤ fourPointInvariant p ∧
      (fourPointInvariant p = 0 ↔ HasCommonQuaternionicCopy p) ∧
      (0 < fourPointInvariant p ↔ GeneratesAlbert p) := by
  have hnonneg := fourPointInvariant_nonneg p hp
  have hpos := fourPointInvariant_pos_iff p hp
  refine ⟨hnonneg, ⟨?_, ?_⟩, hpos⟩
  · intro hz
    obtain ⟨W, hW⟩ := (fourPointInvariant_eq_zero_iff p hp).mp hz
    refine ⟨W.embedding, W.injective, W.unit, W.preserves_product, ?_⟩
    simpa only [W.range_eq] using hW
  · intro hw
    have hnot_generate : ¬ GeneratesAlbert p := quaternionic_copy_does_not_generate p hw
    have hnot_pos : ¬ 0 < fourPointInvariant p := mt hpos.mp hnot_generate
    exact le_antisymm (not_lt.mp hnot_pos) hnonneg

/-- The function on words of ideal frames from a given state has a nonnegative realization with
states indexed by the start or
the last setting and outcome. The update summed over the outcomes of any specified setting
is stochastic. The construction uses `AlbertSequential.frameClassicalWordProbability_eq`. -/
theorem ideal_frames_classical_model {m : ℕ} (F : Fin m → NativeJordanFrame)
    (ρ : Albert) (hρ : IsDensity ρ) :
    Fintype.card (FrameMemory m) = 3 * m + 1 ∧
      (∀ h, 0 ≤ frameClassicalInitial m h) ∧
      (∑ h, frameClassicalInitial m h) = 1 ∧
      (∀ a μ, (∀ h, 0 ≤ μ h) → ∀ h', 0 ≤ frameClassicalUpdate F ρ a μ h') ∧
      (∀ j (μ : FrameMemory m → ℝ),
        (∑ a : Fin 3, ∑ h', frameClassicalUpdate F ρ (j, a) μ h') = ∑ h, μ h) ∧
      (∀ w : List (FrameOutcome m),
        (∑ h, w.foldl (fun μ a => frameClassicalUpdate F ρ a μ)
          (frameClassicalInitial m) h) =
          albertTrace (w.foldl (fun x a => quadraticMap ((F a.1).atom a.2) x) ρ)) := by
  refine ⟨frameMemory_card m, frameClassicalInitial_nonneg m, frameClassicalInitial_sum m,
    frameClassicalUpdate_nonneg F ρ hρ, frameClassicalUpdate_sum F ρ hρ, ?_⟩
  intro w
  change (∑ h, frameClassicalWordState F ρ w h) = _
  rw [frameClassicalWordProbability_eq F ρ hρ w]
  simp only [completeMeasurementProbability, nativeWordProbability, nativeBranchState, List.foldl_map]
  rfl

/-- Multiply the ideal-frame classical update by the probability of its recorded setting. -/
def recordedFrameClassicalUpdate {m : ℕ} (F : Fin m → NativeJordanFrame) (ρ : Albert)
    (π : Fin m → ℝ) (a : FrameOutcome m) (μ : FrameMemory m → ℝ) : FrameMemory m → ℝ :=
  π a.1 • frameClassicalUpdate F ρ a μ

private theorem frameEncoding_smul {m : ℕ} (F : Fin m → NativeJordanFrame) (ρ : Albert)
    (r : ℝ) (μ : FrameMemory m → ℝ) :
    frameClassicalEncoding F ρ (r • μ) = r • frameClassicalEncoding F ρ μ := by
  simp only [frameClassicalEncoding, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- The same hidden states give the normalized function of recorded settings and outcomes when
the setting is sampled
with the supplied weights. All words, read first letter first, are matched from the original
state. -/
theorem ideal_frames_recorded_classical_model {m : ℕ} (F : Fin m → NativeJordanFrame)
    (ρ : Albert) (hρ : IsDensity ρ) (π : Fin m → ℝ)
    (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1) :
    (∀ a μ, (∀ h, 0 ≤ μ h) → ∀ h', 0 ≤ recordedFrameClassicalUpdate F ρ π a μ h') ∧
      (∀ μ : FrameMemory m → ℝ,
        (∑ a : FrameOutcome m, ∑ h', recordedFrameClassicalUpdate F ρ π a μ h') = ∑ h, μ h) ∧
      (∀ w : List (FrameOutcome m),
        (∑ h, w.foldl (fun μ a => recordedFrameClassicalUpdate F ρ π a μ)
          (frameClassicalInitial m) h) =
          albertTrace (w.foldl (fun x a => π a.1 • quadraticMap ((F a.1).atom a.2) x) ρ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a μ hμ h'
    change 0 ≤ π a.1 * frameClassicalUpdate F ρ a μ h'
    exact mul_nonneg (hπ a.1).le (frameClassicalUpdate_nonneg F ρ hρ a μ hμ h')
  · intro μ
    rw [Fintype.sum_prod_type]
    simp only [recordedFrameClassicalUpdate, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, frameClassicalUpdate_sum F ρ hρ, ← Finset.sum_mul, hπsum, one_mul]
  · intro w
    let branch (w : List (FrameOutcome m)) :=
      w.foldl (fun x a => π a.1 • quadraticMap ((F a.1).atom a.2) x) ρ
    let hidden (w : List (FrameOutcome m)) :=
      w.foldl (fun μ a => recordedFrameClassicalUpdate F ρ π a μ) (frameClassicalInitial m)
    have h (w : List (FrameOutcome m)) : frameClassicalEncoding F ρ (hidden w) = branch w := by
      induction w using List.reverseRecOn with
      | nil => exact frameClassicalEncoding_initial F ρ
      | append_singleton w a ih =>
        change frameClassicalEncoding F ρ
          ((w ++ [a]).foldl (fun μ b => recordedFrameClassicalUpdate F ρ π b μ)
            (frameClassicalInitial m)) =
          (w ++ [a]).foldl (fun x b => π b.1 • quadraticMap ((F b.1).atom b.2) x) ρ
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
          recordedFrameClassicalUpdate, frameEncoding_smul, frameClassicalEncoding_update]
        change π a.1 • quadraticMap (frameAtom F a) (frameClassicalEncoding F ρ (hidden w)) =
          π a.1 • quadraticMap ((F a.1).atom a.2) (branch w)
        simp only [ih, frameAtom]
    change (∑ h, hidden w h) = albertTrace (branch w)
    rw [← h, frameClassicalEncoding_trace F ρ hρ]

/-- A set of `n` ideal binary atom tests from a given state has a CP realization in Kraus form of
dimension
`17 * n + 1`, normalized for each setting and exact on every binary word, first letter first.
This uses `AlbertSequential.NativeAnalysis.nativeFiniteSimulationObligations`. -/
theorem ideal_binary_finite_kraus {n : ℕ} (p : Fin n → Albert) (hp : ∀ i, IsAtom (p i))
    (ρ : Albert) (hρ : IsDensity ρ) :
    ∃ r : BinaryKrausRealization (17 * n + 1) (Fin n),
      ∀ w : List (Fin n × Bool), binaryKrausProbability r w = nativeWordProbability p ρ w := by
  obtain ⟨r, _, h⟩ := NativeAnalysis.nativeFiniteSimulationObligations.general n p hp ρ hρ
  exact ⟨r, h⟩

end FiniteMemory.Albert
