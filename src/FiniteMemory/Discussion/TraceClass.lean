module

public import FiniteMemory.Core.Word
public import HilbertTraceComplexInstrument
public import HilbertTraceCalibrationData

@[expose] public section

noncomputable section

open scoped BigOperators
open AlbertSequential.HilbertTrace

namespace FiniteMemory

variable {A H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The finite sum of bounded Kraus sandwiches on the genuine self-adjoint trace class. -/
def hilbertKrausMap (b : HilbertBasis ι ℂ H) (K : List (H →L[ℂ] H)) :
    Module.End ℝ (signedFiniteTrace b) :=
  (K.map (complexSandwich b)).sum

theorem hilbertKrausMap_apply (b : HilbertBasis ι ℂ H) (K : List (H →L[ℂ] H))
    (X : signedFiniteTrace b) :
    (hilbertKrausMap b K X).val = (K.map (fun V => V * X.val * star V)).sum := by
  induction K with
  | nil => rfl
  | cons V K ih =>
    change V * X.val * star V + (hilbertKrausMap b K X).val =
      V * X.val * star V + (K.map (fun V => V * X.val * star V)).sum
    rw [ih]

theorem hilbertKrausMap_positive (b : HilbertBasis ι ℂ H) (K : List (H →L[ℂ] H))
    (X : signedFiniteTrace b) (hX : X.val.IsPositive) :
    (hilbertKrausMap b K X).val.IsPositive := by
  induction K with
  | nil => exact ContinuousLinearMap.isPositive_zero
  | cons V K ih => exact (complexSandwich_positive b V X hX).add ih

theorem hilbertKrausMap_cyclicTrace (b : HilbertBasis ι ℂ H)
    (K : List (H →L[ℂ] H)) (X : signedFiniteTrace b) :
    signedTrace b (hilbertKrausMap b K X) =
      signedTracePairing b (K.map (fun V => star V * V)).sum X := by
  let F := signedTracePairingLeftLinear b X (fun A => (complex_summable_tracePairing b A X).of_norm)
  induction K with
  | nil =>
    change signedTrace b 0 = F 0
    rw [map_zero, map_zero]
  | cons V K ih =>
    change signedTrace b (complexSandwich b V X + hilbertKrausMap b K X) =
      F (star V * V + (K.map (fun V => star V * V)).sum)
    rw [map_add, map_add, signedTrace_complexSandwich b V X, ih]
    rfl

/-- A trace-class initial density operator and a finite list of bounded Kraus operators per
letter, on an arbitrary complete complex Hilbert space. The lists have no joint normalization premise. -/
structure HilbertKrausModel (A : Type*) (b : HilbertBasis ι ℂ H) where
  start : signedFiniteTrace b
  start_density : IsComplexDensity b start
  kraus : A → List (H →L[ℂ] H)

namespace HilbertKrausModel

variable {b : HilbertBasis ι ℂ H} (M : HilbertKrausModel A b)

def letter (a : A) : Module.End ℝ (signedFiniteTrace b) := hilbertKrausMap b (M.kraus a)

def branch (w : List A) : signedFiniteTrace b := wordMap M.letter w M.start

theorem branch_append (u v : List A) : M.branch (u ++ v) = wordMap M.letter v (M.branch u) := by
  unfold branch
  rw [wordMap_append, mul_apply_eq_comp]

theorem branch_positive (w : List A) : (M.branch w).val.IsPositive := by
  have h (v : List A) (x : signedFiniteTrace b) (hx : x.val.IsPositive) :
      (wordMap M.letter v x).val.IsPositive := by
    induction v generalizing x with
    | nil => exact hx
    | cons a v ih => exact ih _ (hilbertKrausMap_positive b (M.kraus a) x hx)
  exact h w M.start M.start_density.1

def law : WordLaw A where
  weight w := signedTrace b (M.branch w)
  empty := M.start_density.2
  nonneg w := by
    rw [signedTrace_eq_positiveTrace_toReal b _ (M.branch_positive w)]
    exact ENNReal.toReal_nonneg

theorem law_apply (w : List A) : M.law w = signedTrace b (M.branch w) := rfl

def Normalized [Fintype A] : Prop :=
  ∀ X, signedTrace b ((∑ a, M.letter a) X) = signedTrace b X

theorem normalized_of_kraus_completeness [Fintype A]
    (h : (∑ a, ((M.kraus a).map (fun V => star V * V)).sum) = 1) :
    M.Normalized := by
  intro X
  let F := signedTracePairingLeftLinear b X (fun A => (complex_summable_tracePairing b A X).of_norm)
  change signedTrace b ((∑ a, hilbertKrausMap b (M.kraus a)) X) = _
  rw [LinearMap.sum_apply, map_sum]
  simp_rw [hilbertKrausMap_cyclicTrace]
  change ∑ a, F (((M.kraus a).map (fun V => star V * V)).sum) = F 1
  rw [← map_sum, h]

theorem law_normalized [Fintype A] (h : M.Normalized) : M.law.Normalized := by
  intro w
  have he := h (M.branch w)
  rw [LinearMap.sum_apply, map_sum] at he
  simp_rw [law_apply, branch_append, wordMap_singleton]
  exact he

end HilbertKrausModel

/-- The definition of a CP realization on an arbitrary Hilbert space, applying the letters in the
order of the word and allowing unnormalized letter maps. -/
structure HilbertCPRealization (p : WordLaw A) (b : HilbertBasis ι ℂ H) where
  model : HilbertKrausModel A b
  realizes : ∀ w, model.law w = p w

end FiniteMemory
