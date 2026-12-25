module

public import FiniteMemory.Albert.SlotGeneration
public import FiniteMemory.Core.Word
public import FiniteMemory.Jordan.Native
public import NativeFiniteInstrumentSimulation

/-! The stationary rational nine-letter process of the three specified frames. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential
open AlbertSequential.NativeAnalysis
open AlbertSequential.FiveTest
open scoped BigOperators

abbrev NineLetter := Fin 3 × Fin 3

def nineLetterAtom (a : NineLetter) : Albert := (rationalFrames a.1).atom a.2

def tracialStart : Albert := (1 / 3 : ℝ) • albertUnit

theorem tracialStart_density : IsDensity tracialStart := nativeMixedDensity

/-- The outcome element for a frame effect, with its two Peirce square roots. -/
def frameOutcomeElement (η : ℝ) (p : Albert) : Albert :=
  Real.sqrt ((1 - η) / 3) • (albertUnit - p) +
    Real.sqrt ((1 + 2 * η) / 3) • p

/-- Conditional on the chosen setting at sharpness (1/2). -/
def halfFrameLetterMap (a : NineLetter) : Module.End ℝ Albert :=
  (1 / 6 : ℝ) • quadraticMapLinear (albertUnit + nineLetterAtom a)

/-- The letter operator of the nine-letter process: the outcome map of a setting times the uniform
setting probability. -/
def nineLetterMap (a : NineLetter) : Module.End ℝ Albert :=
  (1 / 3 : ℝ) • halfFrameLetterMap a

theorem nineLetterMap_apply (a : NineLetter) (x : Albert) :
    nineLetterMap a x = (1 / 18 : ℝ) • quadraticMap (albertUnit + nineLetterAtom a) x := by
  change (1 / 3 : ℝ) • ((1 / 6 : ℝ) • quadraticMap _ x) = _
  rw [smul_smul]
  norm_num

theorem halfFrameLetterMap_matches_outcome (a : NineLetter) (x : Albert) :
    halfFrameLetterMap a x = quadraticMap (frameOutcomeElement (1 / 2) (nineLetterAtom a)) x := by
  let p := nineLetterAtom a
  have ha : Real.sqrt (2 / 3 : ℝ) = 2 * Real.sqrt (1 / 6 : ℝ) := by
    rw [show (2 / 3 : ℝ) = 2^2 * (1 / 6) by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq_eq_abs, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hc : frameOutcomeElement (1 / 2) p =
      Real.sqrt (1 / 6 : ℝ) • (albertUnit + p) := by
    unfold frameOutcomeElement
    rw [show ((1 - (1 / 2 : ℝ)) / 3) = 1 / 6 by norm_num,
      show ((1 + 2 * (1 / 2 : ℝ)) / 3) = 2 / 3 by norm_num, ha]
    module
  change (1 / 6 : ℝ) • quadraticMap (albertUnit + p) x = _
  rw [hc, quadraticMap_smul_left, Real.sq_sqrt (by norm_num)]

theorem nineLetterMap_matches_outcome (a : NineLetter) (x : Albert) :
    nineLetterMap a x = (1 / 3 : ℝ) • quadraticMap
      (frameOutcomeElement (1 / 2) (nineLetterAtom a)) x := by
  change (1 / 3 : ℝ) • halfFrameLetterMap a x = _
  rw [halfFrameLetterMap_matches_outcome]

theorem nineLetterMap_positive (a : NineLetter) {x : Albert} (hx : IsPositive x) :
    IsPositive (nineLetterMap a x) := by
  rw [nineLetterMap_apply]
  exact isPositive_smul _ _ (by norm_num) (isPositive_quadraticMap _ _ hx)

theorem nineLetterMap_self_adjoint (a : NineLetter) (x y : Albert) :
    tracePairing (nineLetterMap a x) y = tracePairing x (nineLetterMap a y) := by
  rw [nineLetterMap_apply, nineLetterMap_apply, tracePairing_smul_left,
    tracePairing_smul_right, quadraticMap_self_adjoint]

private theorem effect_add_unit (p : Albert) (hp : IsAtom p) :
    jordanMul (albertUnit + p) (albertUnit + p) = albertUnit + (3 : ℝ) • p := by
  simp only [jordanMul_add_left, jordanMul_add_right, jordanMul_albertUnit_left,
    jordanMul_albertUnit_right, hp.1]
  module

private theorem setting_effect_sum (i : Fin 3) :
    ∑ j : Fin 3, jordanMul (albertUnit + nineLetterAtom (i,j))
      (albertUnit + nineLetterAtom (i,j)) = (6 : ℝ) • albertUnit := by
  have hFrame := (rationalFrames i).sum_unit
  have h (j : Fin 3) : jordanMul (albertUnit + nineLetterAtom (i,j))
      (albertUnit + nineLetterAtom (i,j)) = albertUnit + (3 : ℝ) • nineLetterAtom (i,j) :=
    effect_add_unit _ ((rationalFrames i).atoms j)
  simp only [h, Finset.sum_add_distrib, ← Finset.smul_sum]
  change (∑ _j : Fin 3, albertUnit) + (3 : ℝ) • (∑ j : Fin 3, (rationalFrames i).atom j) = _
  rw [hFrame, Fin.sum_univ_three]
  module

theorem halfFrameLetterMap_trace_sum (i : Fin 3) (x : Albert) :
    ∑ j : Fin 3, albertTrace (halfFrameLetterMap (i,j) x) = albertTrace x := by
  let l : Albert →ₗ[ℝ] ℝ := nativePairingFunctional x
  change ∑ j : Fin 3, albertTrace ((1 / 6 : ℝ) •
    quadraticMap (albertUnit + nineLetterAtom (i,j)) x) = _
  simp only [albertTrace_smul, albertTrace_quadraticMap, tracePairing_comm _ x]
  change (∑ j : Fin 3, (1 / 6 : ℝ) * l
    (jordanMul (albertUnit + nineLetterAtom (i,j)) (albertUnit + nineLetterAtom (i,j)))) = _
  rw [← Finset.mul_sum, ← map_sum, setting_effect_sum, map_smul]
  change (1 / 6 : ℝ) * (6 * tracePairing x albertUnit) = _
  rw [tracePairing_unit_right]
  ring

theorem nineLetterMap_trace_sum (x : Albert) :
    ∑ a : NineLetter, albertTrace (nineLetterMap a x) = albertTrace x := by
  rw [Fintype.sum_prod_type]
  change ∑ i : Fin 3, ∑ j : Fin 3, albertTrace ((1 / 3 : ℝ) • halfFrameLetterMap (i,j) x) = _
  simp only [albertTrace_smul, ← Finset.mul_sum, halfFrameLetterMap_trace_sum]
  rw [Fin.sum_univ_three]
  ring

theorem nineLetterMap_fixes_tracial_sum :
    ∑ a : NineLetter, nineLetterMap a tracialStart = tracialStart := by
  rw [Fintype.sum_prod_type]
  simp only [nineLetterMap_apply, tracialStart, quadraticMap_smul_right,
    quadraticMap_unit_argument, ← Finset.smul_sum, setting_effect_sum]
  rw [Fin.sum_univ_three]
  module

def nineLetterReadout : Module.Dual ℝ Albert := Jordan.Native.nativeTrace

theorem nineLetterWord_positive (w : List NineLetter) (x : Albert) (hx : IsPositive x) :
    IsPositive (wordMap nineLetterMap w x) := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih =>
    exact ih _ (nineLetterMap_positive a hx)

def nineLetterLaw : WordLaw NineLetter where
  weight w := nineLetterReadout (wordMap nineLetterMap w tracialStart)
  nonneg w := by
    change 0 ≤ Jordan.Native.nativeTrace _
    rw [Jordan.Native.nativeTrace_apply]
    exact isPositive_trace_nonnegative _ (nineLetterWord_positive w _ tracialStart_density.1)
  empty := by
    change Jordan.Native.nativeTrace tracialStart = 1
    rw [Jordan.Native.nativeTrace_apply]
    exact tracialStart_density.2

def nineLetterModel : LinearModel nineLetterLaw Albert where
  letter := nineLetterMap
  start := tracialStart
  readout := nineLetterReadout
  eval _ := rfl

theorem nineLetterLaw_normalized : nineLetterLaw.Normalized := by
  intro w
  simp only [show ∀ v, nineLetterLaw v = nineLetterReadout (wordMap nineLetterMap v tracialStart)
    from fun _ => rfl, wordMap_append, wordMap_singleton, mul_apply_eq_comp]
  simp only [nineLetterReadout, Jordan.Native.nativeTrace_apply]
  exact nineLetterMap_trace_sum _

theorem nineLetterLaw_stationary : nineLetterLaw.Stationary := by
  intro w
  simp only [show ∀ v, nineLetterLaw v = nineLetterReadout (wordMap nineLetterMap v tracialStart)
    from fun _ => rfl, wordMap_cons, mul_apply_eq_comp]
  rw [← map_sum, ← map_sum, nineLetterMap_fixes_tracial_sum]

def rationalStartCoordinates : QA := QA.unit.smul (1 / 3)

def rationalLetter (a : NineLetter) (x : QA) : QA :=
  ((QA.unit.add (rationalFrameCoordinates a.1 a.2)).U x).smul (1 / 18)

theorem cast_rationalLetter (a : NineLetter) (x : QA) :
    castA (rationalLetter a x) = nineLetterMap a (castA x) := by
  rw [nineLetterMap_apply, rationalLetter, castA_smul, castA_U, castA_add, castA_unit,
    rationalFrameCoordinates_cast]
  norm_num [nineLetterAtom]

def rationalWordValue (w : List NineLetter) : ℚ :=
  (w.foldl (fun x a => rationalLetter a x) rationalStartCoordinates).tr

private theorem cast_rational_fold (w : List NineLetter) (x : QA) :
    castA (w.foldl (fun y a => rationalLetter a y) x) = wordMap nineLetterMap w (castA x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change castA (w.foldl (fun y a => rationalLetter a y) (rationalLetter a x)) =
      wordMap nineLetterMap w (nineLetterMap a (castA x))
    rw [ih, cast_rationalLetter]

theorem nineLetterLaw_rational (w : List NineLetter) :
    (rationalWordValue w : ℝ) = nineLetterLaw w := by
  have hstart : castA rationalStartCoordinates = tracialStart := by
    rw [rationalStartCoordinates, castA_smul, castA_unit]
    norm_num [tracialStart]
  change (rationalWordValue w : ℝ) = Jordan.Native.nativeTrace (wordMap nineLetterMap w tracialStart)
  rw [rationalWordValue, castA_tr, cast_rational_fold, hstart, Jordan.Native.nativeTrace_apply]

end FiniteMemory.Albert
