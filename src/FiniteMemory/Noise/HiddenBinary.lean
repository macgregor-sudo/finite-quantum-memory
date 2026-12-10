module

public import FiniteMemory.Noise.DisclosureFixed
public import FiniteMemory.Albert.Menus

@[expose] public section

open scoped BigOperators

namespace FiniteMemory.Noise

open Chains AlbertSequential AlbertSequential.NativeAnalysis

variable {m : ℕ}

/-- Averaging over the settings records the binary outcome alone. -/
noncomputable def averagedBinaryLetter (p : Fin m → Albert) (r π : Fin m → ℝ) (o : Bool) :
    Module.End ℝ Albert := ∑ j, π j • Albert.binaryFilter (r j) (p j) o

theorem averagedBinaryLetter_positive (p : Fin m → Albert) (r π : Fin m → ℝ)
    (hπ : ∀ j, 0 ≤ π j) (o : Bool) (x : Albert) (hx : IsPositive x) :
    IsPositive (averagedBinaryLetter p r π o x) := by
  unfold averagedBinaryLetter
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  exact nativePositive_sum _ _ fun j _ => isPositive_smul _ _ (hπ j)
    (isPositive_quadraticMap _ _ hx)

theorem averagedBinaryLetter_trace_sum (p : Fin m → Albert) (hp : ∀ j, IsAtom (p j))
    (r π : Fin m → ℝ) (hπsum : ∑ j, π j = 1) (x : Albert) :
    ∑ o, albertTrace (averagedBinaryLetter p r π o x) = albertTrace x := by
  have h (o : Bool) : albertTrace (averagedBinaryLetter p r π o x) =
      ∑ j, π j * albertTrace (Albert.binaryFilter (r j) (p j) o x) := by
    simp only [averagedBinaryLetter, LinearMap.sum_apply, LinearMap.smul_apply,
      ← Jordan.Native.nativeTrace_apply, map_sum, map_smul, smul_eq_mul]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hpair (j : Fin m) : ∑ o, albertTrace (Albert.binaryFilter (r j) (p j) o x) =
      albertTrace x := by
    simpa only [Fintype.sum_bool, add_comm] using
      Albert.binaryFilter_trace_sum (r j) (p j) (hp j) x
  simp_rw [hpair, ← Finset.sum_mul, hπsum, one_mul]

/-- The function on words obtained from the averaged binary letter operators. -/
noncomputable def hiddenBinaryLaw (p : Fin m → Albert) (r π : Fin m → ℝ) (hπ : ∀ j, 0 ≤ π j)
    (ρ : Albert) (hρ : IsDensity ρ) : WordLaw Bool :=
  Albert.lawFromPositiveLetters (averagedBinaryLetter p r π)
    (averagedBinaryLetter_positive p r π hπ) ρ hρ

theorem hiddenBinaryLaw_normalized (p : Fin m → Albert) (hp : ∀ j, IsAtom (p j))
    (r π : Fin m → ℝ) (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (ρ : Albert) (hρ : IsDensity ρ) :
    (hiddenBinaryLaw p r π hπ ρ hρ).Normalized := by
  intro w
  change (∑ o, Jordan.Native.nativeTrace
    (wordMap (averagedBinaryLetter p r π) (w ++ [o]) ρ)) =
    Jordan.Native.nativeTrace (wordMap (averagedBinaryLetter p r π) w ρ)
  simp only [wordMap_append, wordMap_singleton, mul_apply_eq_comp, Jordan.Native.nativeTrace_apply]
  exact averagedBinaryLetter_trace_sum p hp r π hπsum _

def binaryMenu (p : Fin m → Albert) (hp : ∀ j, IsAtom (p j)) (r : Fin m → ℝ)
    (hr : ∀ j, 1 < r j) : Fin m → Albert.UnsharpSetting :=
  fun j => .binary (p j) (hp j) (r j) (hr j)

def binaryOutcome (p : Fin m → Albert) (hp : ∀ j, IsAtom (p j)) (r : Fin m → ℝ)
    (hr : ∀ j, 1 < r j) : Albert.MenuLetter (binaryMenu p hp r hr) → Bool :=
  fun a => a.2

/-- Coarsening the recorded binary letters produces exactly the averaged binary letter operators. -/
theorem albertOutcomeLetter_binaryMenu (p : Fin m → Albert) (hp : ∀ j, IsAtom (p j))
    (r π : Fin m → ℝ) (hr : ∀ j, 1 < r j) (o : Bool) :
    albertOutcomeLetter (Albert.recordedMenuLetter (binaryMenu p hp r hr) π) (binaryOutcome p hp r hr) o =
      averagedBinaryLetter p r π o := by
  classical
  unfold albertOutcomeLetter averagedBinaryLetter
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  let oi : (binaryMenu p hp r hr j).Outcome := o
  rw [Finset.sum_eq_single oi]
  · have h : binaryOutcome p hp r hr ⟨j, oi⟩ = o := rfl
    simp [relabelKernel, h]
    rfl
  · intro a _ ha
    have h : binaryOutcome p hp r hr ⟨j, a⟩ ≠ o := ha
    simp [relabelKernel, h]
  · simp

end FiniteMemory.Noise
