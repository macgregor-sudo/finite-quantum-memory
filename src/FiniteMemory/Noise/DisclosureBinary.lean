module

public import FiniteMemory.Noise.HiddenDiagonal

@[expose] public section

open scoped BigOperators

namespace FiniteMemory.Noise

open Chains AlbertSequential AlbertSequential.NativeAnalysis

variable {A O : Type*} {L m : ℕ}

theorem disclose_zero_untagged [Fintype A] [Fintype O] (f : A → O)
    (P : Distribution (Word A L)) (w : Word O L) :
    (disclose f P (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)).mass (Sum.inr ∘ w) =
      (relabel f P).mass w := by
  classical
  change (∑ u, wordKernel (disclosureKernel f (fun _ => 0)) u (Sum.inr ∘ w) * P.mass u) =
    ∑ u, wordKernel (relabelKernel f) u w * P.mass u
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  change (if f (u t) = w t then (1 : ℝ) - 0 else 0) = (if f (u t) = w t then (1 : ℝ) else 0)
  rw [sub_zero]

theorem recordedMenuLetter_trace_sum (F : Fin m → Albert.UnsharpSetting)
    (π : Fin m → ℝ) (hπsum : ∑ j, π j = 1) (x : Albert) :
    ∑ a, albertTrace (Albert.recordedMenuLetter F π a x) = albertTrace x := by
  rw [Fintype.sum_sigma]
  simp only [Albert.recordedMenuLetter, Albert.conditionalMenuLetter,
    LinearMap.smul_apply, albertTrace_smul, ← Finset.mul_sum, Albert.UnsharpSetting.trace_update_sum,
    ← Finset.sum_mul, hπsum, one_mul]

theorem recordedMenuLetter_positive (F : Fin m → Albert.UnsharpSetting)
    (π : Fin m → ℝ) (hπ : ∀ j, 0 ≤ π j) :
    ∀ a x, IsPositive x → IsPositive (Albert.recordedMenuLetter F π a x) :=
  fun a x hx => isPositive_smul (π a.1) _ (hπ a.1) ((F a.1).update_positive a.2 x hx)

noncomputable def recordedMenuDistribution (F : Fin m → Albert.UnsharpSetting)
    (π : Fin m → ℝ) (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (L : ℕ) (ρ : AlbertDensity) : Distribution (Word (Albert.MenuLetter F) L) :=
  albertDistribution (Albert.recordedMenuLetter F π)
    (recordedMenuLetter_positive F π hπ) (recordedMenuLetter_trace_sum F π hπsum) L ρ

/-- The marginal over the setting labels of the partially recorded binary process is the
binary process with unrecorded settings. -/
theorem disclose_binary_erasure (p : Fin m → Albert) (hp : ∀ j, IsAtom (p j))
    (r π : Fin m → ℝ) (hr : ∀ j, 1 < r j) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1)
    (ρ : AlbertDensity) (q : Fin L → ℝ) (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1)
    (w : Word Bool L) :
    let f := binaryOutcome p hp r hr
    let P := recordedMenuDistribution (binaryMenu p hp r hr) π (fun j => (hπ j).le) hπsum L ρ
    (relabel (Sum.elim f id) (disclose f P q h₀ h₁)).mass w =
      hiddenBinaryLaw p r π (fun j => (hπ j).le) ρ.val ρ.property (List.ofFn w) := by
  dsimp only
  rw [disclose_relabel]
  unfold recordedMenuDistribution
  rw [relabel_albert_mass]
  have hh : albertOutcomeLetter (Albert.recordedMenuLetter (binaryMenu p hp r hr) π) (binaryOutcome p hp r hr) =
      averagedBinaryLetter p r π :=
    funext (albertOutcomeLetter_binaryMenu p hp r π hr)
  rw [hh]
  rfl

/-- With no settings recorded, each outcome word has its probability in the marginal. -/
theorem disclose_binary_zero_untagged (p : Fin m → Albert) (hp : ∀ j, IsAtom (p j))
    (r π : Fin m → ℝ) (hr : ∀ j, 1 < r j) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1)
    (ρ : AlbertDensity) (w : Word Bool L) :
    let f := binaryOutcome p hp r hr
    let P := recordedMenuDistribution (binaryMenu p hp r hr) π (fun j => (hπ j).le) hπsum L ρ
    (disclose f P (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)).mass (Sum.inr ∘ w) =
      hiddenBinaryLaw p r π (fun j => (hπ j).le) ρ.val ρ.property (List.ofFn w) := by
  dsimp only
  rw [disclose_zero_untagged]
  have h := disclose_binary_erasure p hp r π hr hπ hπsum ρ (fun _ => 0)
    (fun _ => le_rfl) (fun _ => zero_le_one) w
  dsimp only at h
  rw [disclose_relabel] at h
  exact h

/-- A nonnegative realization gives the outcome-word probabilities at every horizon with
no settings recorded. -/
theorem zeroDisclosure_binary_classical
    (p : Fin m → Albert) (hp : ∀ j, IsAtom (p j)) (hgen : GeneratesAlbert p)
    (r π : Fin m → ℝ) (hr : ∀ j, 1 < r j) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1) :
    ∃ C : ClassicalFamily Jordan.Native.nativeTrace (averagedBinaryLetter p r π) {ρ : Albert | IsDensity ρ},
      ∀ ρ : AlbertDensity, ∃ μ : Distribution (Fin C.size),
        ∀ (L : ℕ) (w : Word Bool L),
          let f := binaryOutcome p hp r hr
          let P := recordedMenuDistribution (binaryMenu p hp r hr) π (fun j => (hπ j).le) hπsum L ρ
          (∑ i, (wordMap (fun a => (C.letter a).mulVecLin) (List.ofFn w) μ.mass) i) =
            (disclose f P (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)).mass (Sum.inr ∘ w) := by
  obtain ⟨C⟩ := hidden_generating_classical p hp hgen r π hr hπ hπsum
  refine ⟨C, fun ρ => ?_⟩
  obtain ⟨μ, hμ⟩ := C.realizes ρ.val ρ.property
  refine ⟨μ, fun L w => ?_⟩
  have h := disclose_binary_zero_untagged p hp r π hr hπ hπsum ρ w
  dsimp only at h ⊢
  rw [h]
  exact hμ _

end FiniteMemory.Noise
