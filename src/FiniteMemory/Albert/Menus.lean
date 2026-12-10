module

public import FiniteMemory.Albert.FrameFilter

/-! The conditional function and the function of recorded settings and outcomes for literal finite
sets of unsharp Albert settings. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential AlbertSequential.NativeAnalysis
open scoped BigOperators

inductive UnsharpSetting
  | binary (p : Albert) (atom : IsAtom p) (r : ℝ) (strength : 1 < r)
  | frame (F : NativeJordanFrame) (η : ℝ) (sharpness_pos : 0 < η) (sharpness_lt_one : η < 1)

namespace UnsharpSetting

def Outcome : UnsharpSetting → Type
  | .binary .. => Bool
  | .frame .. => Fin 3

instance (s : UnsharpSetting) : Fintype s.Outcome := by
  cases s <;> unfold Outcome <;> infer_instance

def atom : (s : UnsharpSetting) → s.Outcome → Albert
  | .binary p .. => fun _ => p
  | .frame F .. => F.atom

def element : (s : UnsharpSetting) → s.Outcome → Albert
  | .binary p _ r _ => binaryOutcomeElement r p
  | .frame F η _ _ => fun o => frameOutcomeElement η (F.atom o)

def update (s : UnsharpSetting) (o : s.Outcome) : Module.End ℝ Albert :=
  quadraticMapLinear (s.element o)

theorem update_positive (s : UnsharpSetting) (o : s.Outcome)
    (x : Albert) (hx : IsPositive x) : IsPositive (s.update o x) :=
  isPositive_quadraticMap _ _ hx

theorem trace_update_sum (s : UnsharpSetting) (x : Albert) :
    (∑ o, albertTrace (s.update o x)) = albertTrace x := by
  cases s with
  | binary p hp r hr =>
    change (∑ b : Bool, albertTrace (binaryFilter r p b x)) = _
    simp only [Fintype.sum_bool]
    simpa only [add_comm] using binaryFilter_trace_sum r p hp x
  | frame F η hη₀ hη₁ =>
    exact frameFilter_trace_sum F η hη₀.le hη₁.le x

theorem unit_update_sum (s : UnsharpSetting) : (∑ o, s.update o albertUnit) = albertUnit := by
  cases s with
  | binary p hp r hr =>
    change (∑ b : Bool, binaryFilter r p b albertUnit) = _
    simp only [Fintype.sum_bool]
    simpa only [add_comm] using binaryFilter_unit_sum r p hp
  | frame F η hη₀ hη₁ =>
    exact frameFilter_unit_sum F η hη₀.le hη₁.le

theorem tracial_update_sum (s : UnsharpSetting) :
    (∑ o, s.update o tracialStart) = tracialStart := by
  unfold tracialStart
  simp only [map_smul, ← Finset.smul_sum, s.unit_update_sum]

end UnsharpSetting

section Menu

variable {m : ℕ} (F : Fin m → UnsharpSetting)

abbrev MenuLetter := Sigma (fun i : Fin m => (F i).Outcome)

def conditionalMenuLetter (a : MenuLetter F) : Module.End ℝ Albert :=
  (F a.1).update a.2

def recordedMenuLetter (π : Fin m → ℝ) (a : MenuLetter F) : Module.End ℝ Albert :=
  π a.1 • conditionalMenuLetter F a

def lawFromPositiveLetters {A : Type*} (T : A → Module.End ℝ Albert)
    (hT : ∀ a x, IsPositive x → IsPositive (T a x))
    (ρ : Albert) (hρ : IsDensity ρ) : WordLaw A where
  weight w := Jordan.Native.nativeTrace (wordMap T w ρ)
  empty := (Jordan.Native.nativeTrace_apply ρ).trans hρ.2
  nonneg w := by
    rw [Jordan.Native.nativeTrace_apply]
    apply isPositive_trace_nonnegative
    have h (w : List A) (x : Albert) (hx : IsPositive x) : IsPositive (wordMap T w x) := by
      induction w generalizing x with
      | nil => exact hx
      | cons a w ih => exact ih _ (hT _ _ hx)
    exact h w ρ hρ.1

/-- The conditional function along a prescribed sequence of settings.
Outcomes within each setting are normalized. -/
def conditionalMenuLaw (ρ : Albert) (hρ : IsDensity ρ) : WordLaw (MenuLetter F) :=
  lawFromPositiveLetters (conditionalMenuLetter F)
    (fun a x hx => (F a.1).update_positive a.2 x hx) ρ hρ

/-- The function of recorded settings and outcomes under the given setting probabilities. -/
def recordedMenuLaw (π : Fin m → ℝ) (hπ : ∀ j, 0 < π j) (ρ : Albert) (hρ : IsDensity ρ) :
    WordLaw (MenuLetter F) :=
  lawFromPositiveLetters (recordedMenuLetter F π)
    (fun a x hx => isPositive_smul (π a.1) _ (hπ a.1).le ((F a.1).update_positive a.2 x hx)) ρ hρ

theorem conditionalMenuLaw_per_setting (ρ : Albert) (hρ : IsDensity ρ)
    (w : List (MenuLetter F)) (j : Fin m) :
    (∑ o : (F j).Outcome, conditionalMenuLaw F ρ hρ (w ++ [⟨j,o⟩])) =
      conditionalMenuLaw F ρ hρ w := by
  have h (v : List (MenuLetter F)) :
      conditionalMenuLaw F ρ hρ v =
        Jordan.Native.nativeTrace (wordMap (conditionalMenuLetter F) v ρ) := rfl
  simp only [h]
  simp only [wordMap_append, wordMap_singleton, mul_apply_eq_comp, conditionalMenuLetter,
    Jordan.Native.nativeTrace_apply]
  exact (F j).trace_update_sum _

theorem recordedMenuLaw_normalized (π : Fin m → ℝ) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1)
    (ρ : Albert) (hρ : IsDensity ρ) : (recordedMenuLaw F π hπ ρ hρ).Normalized := by
  intro w
  change (∑ a : MenuLetter F, Jordan.Native.nativeTrace
    (wordMap (recordedMenuLetter F π) (w ++ [a]) ρ)) = _
  rw [Fintype.sum_sigma]
  simp only [wordMap_append, wordMap_singleton, mul_apply_eq_comp,
    recordedMenuLetter, conditionalMenuLetter, LinearMap.smul_apply, Jordan.Native.nativeTrace_apply,
    albertTrace_smul, ← Finset.mul_sum, UnsharpSetting.trace_update_sum, ← Finset.sum_mul, hπsum, one_mul]
  exact (Jordan.Native.nativeTrace_apply _).symm

theorem recordedMenuLaw_stationary (π : Fin m → ℝ) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1) :
    (recordedMenuLaw F π hπ tracialStart tracialStart_density).Stationary := by
  intro w
  change (∑ a : MenuLetter F, Jordan.Native.nativeTrace
    (wordMap (recordedMenuLetter F π) (a :: w) tracialStart)) =
    Jordan.Native.nativeTrace (wordMap (recordedMenuLetter F π) w tracialStart)
  simp only [wordMap_cons, mul_apply_eq_comp]
  rw [← map_sum, ← map_sum]
  congr 2
  rw [Fintype.sum_sigma]
  simp only [recordedMenuLetter, conditionalMenuLetter, LinearMap.smul_apply,
    ← Finset.smul_sum, UnsharpSetting.tracial_update_sum, ← Finset.sum_smul, hπsum, one_smul]

end Menu

end FiniteMemory.Albert
