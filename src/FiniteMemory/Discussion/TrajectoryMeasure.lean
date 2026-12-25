module

public import FiniteMemory.Discussion.PureTrajectories
public import WindowProbabilityAlbertGroup
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory AlbertSequential AlbertSequential.NativeAnalysis AlbertSequential.WindowProbability
open FiniteMemory.Albert

namespace FiniteMemory.Discussion

local instance : NormedAddCommGroup Octonion :=
  inferInstanceAs (NormedAddCommGroup (Quaternion ℝ × Quaternion ℝ))
local instance : NormedSpace ℝ Octonion :=
  inferInstanceAs (NormedSpace ℝ (Quaternion ℝ × Quaternion ℝ))
local instance : NormedAddCommGroup Albert :=
  inferInstanceAs (NormedAddCommGroup ((Fin 3 → ℝ) × (Fin 3 → Octonion)))
local instance : NormedSpace ℝ Albert :=
  inferInstanceAs (NormedSpace ℝ ((Fin 3 → ℝ) × (Fin 3 → Octonion)))
local instance : FiniteDimensional ℝ Albert := recoveredCoordinateEquiv.symm.finiteDimensional

def albertAutomorphismHaar : Measure AlbertAutomorphismGroup := Measure.haarMeasure AlbertAutomorphismGroup.allAutomorphisms

local instance : IsProbabilityMeasure albertAutomorphismHaar :=
  ⟨Measure.haarMeasure_self (K₀ := AlbertAutomorphismGroup.allAutomorphisms)⟩

local instance : albertAutomorphismHaar.IsMulLeftInvariant := by unfold albertAutomorphismHaar; infer_instance

def nativeDiagonalAtom (i : Fin 3) : AlbertAtomSpace := ⟨diagAtom i, diagAtom_isAtom i⟩

private theorem measurable_orbit (i : Fin 3) :
    Measurable (fun g : AlbertAutomorphismGroup => g • nativeDiagonalAtom i) :=
  measurable_albertAtomAction.comp measurable_prodMk_right

private theorem continuous_orbit_val (i : Fin 3) :
    Continuous (fun g : AlbertAutomorphismGroup => (g • nativeDiagonalAtom i).val) := by
  change Continuous (fun g : AlbertAutomorphismGroup => recoveredCoordinateEquiv.symm
    (g.equiv (recoveredCoordinateEquiv (diagAtom i))))
  exact recoveredCoordinateEquiv.symm.toLinearMap.continuous_of_finiteDimensional.comp
    (AlbertAutomorphismGroup.continuous_evaluation.comp (continuous_id.prodMk continuous_const))

def albertDiagonalAtomOrbit (i : Fin 3) : Measure AlbertAtomSpace :=
  albertAutomorphismHaar.map (fun g => g • nativeDiagonalAtom i)

private theorem orbit_probability (i : Fin 3) : IsProbabilityMeasure (albertDiagonalAtomOrbit i) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_orbit i).aemeasurable).mpr inferInstance

private theorem orbit_invariant (i : Fin 3) (g : AlbertAutomorphismGroup) :
    MeasurePreserving (fun p : AlbertAtomSpace => g • p) (albertDiagonalAtomOrbit i) (albertDiagonalAtomOrbit i) := by
  have ha : Measurable (fun p : AlbertAtomSpace => g • p) :=
    measurable_albertAtomAction.comp measurable_prodMk_left
  refine ⟨ha, ?_⟩
  have hg := measurePreserving_mul_left albertAutomorphismHaar g
  unfold albertDiagonalAtomOrbit
  rw [Measure.map_map ha (measurable_orbit i)]
  conv_rhs => rw [← hg.map_eq, Measure.map_map (measurable_orbit i) hg.measurable]
  congr 1

/-- An invariant probability measure on the Albert atoms. -/
def invariantAlbertPureMeasure : Measure AlbertAtomSpace := albertDiagonalAtomOrbit 0

instance invariantAlbertPureMeasure_probability : IsProbabilityMeasure invariantAlbertPureMeasure :=
  orbit_probability 0

theorem invariantAlbertPureMeasure_invariant (g : AlbertAutomorphismGroup) :
    MeasurePreserving (fun p : AlbertAtomSpace => g • p)
      invariantAlbertPureMeasure invariantAlbertPureMeasure :=
  orbit_invariant 0 g

private theorem orbit_eq_invariantAlbertPureMeasure (i : Fin 3) :
    albertDiagonalAtomOrbit i = invariantAlbertPureMeasure := by
  let _ := orbit_probability i
  let H' := AlbertAutomorphismGroup.orbitAveragingMeasure
  have eq₁ := invariantProbability_eq_orbitMap measurable_albertAtomAction (nativeDiagonalAtom 0)
    albertAtomAction_transitive H' (albertDiagonalAtomOrbit i) (orbit_invariant i)
  have eq₂ := invariantProbability_eq_orbitMap measurable_albertAtomAction (nativeDiagonalAtom 0)
    albertAtomAction_transitive H' invariantAlbertPureMeasure invariantAlbertPureMeasure_invariant
  exact eq₁.trans eq₂.symm

private theorem orbitIntegrable (i : Fin 3) :
    Integrable (fun g : AlbertAutomorphismGroup => (g • nativeDiagonalAtom i).val) albertAutomorphismHaar := by
  have h := (continuous_orbit_val i).continuousOn.integrableOn_compact (μ := albertAutomorphismHaar)
    (isCompact_univ : IsCompact (Set.univ : Set AlbertAutomorphismGroup))
  simpa only [IntegrableOn, Measure.restrict_univ] using h

private theorem integral_orbit_val (i : Fin 3) :
    (∫ p : AlbertAtomSpace, p.val ∂albertDiagonalAtomOrbit i) = ∫ g, (g • nativeDiagonalAtom i).val ∂albertAutomorphismHaar :=
  integral_map (measurable_orbit i).aemeasurable continuous_subtype_val.aestronglyMeasurable

/-- The invariant pure-state ensemble has the maximally mixed state `e/3` as its barycenter. -/
theorem invariantAlbertPureMeasure_barycenter :
    (∫ p : AlbertAtomSpace, p.val ∂invariantAlbertPureMeasure) = tracialStart := by
  let m := ∫ p : AlbertAtomSpace, p.val ∂invariantAlbertPureMeasure
  have hi (i : Fin 3) : (∫ g, (g • nativeDiagonalAtom i).val ∂albertAutomorphismHaar) = m :=
    (integral_orbit_val i).symm.trans (by rw [orbit_eq_invariantAlbertPureMeasure])
  have hs (g : AlbertAutomorphismGroup) :
      ∑ i : Fin 3, (g • nativeDiagonalAtom i).val = albertUnit := by
    change (∑ i : Fin 3, albertAutAction g (diagAtom i)) = albertUnit
    simp only [albertAutAction_eq_nativeAuto, ← map_sum]
    have h := diagonalElement_eq_sum_atoms (fun _ => 1)
    have hd : ∑ i : Fin 3, diagAtom i = albertUnit := by
      simpa [diagonalElement, albertUnit] using h.symm
    rw [hd, (compactAutoToNativeAuto g).preserves_unit]
  have he : (3 : ℝ) • m = albertUnit := by
    calc
      (3 : ℝ) • m = ∑ _ : Fin 3, m := by rw [Fin.sum_univ_three]; module
      _ = ∑ i : Fin 3, ∫ g, (g • nativeDiagonalAtom i).val ∂albertAutomorphismHaar :=
        Finset.sum_congr rfl (fun i _ => (hi i).symm)
      _ = ∫ g, ∑ i : Fin 3, (g • nativeDiagonalAtom i).val ∂albertAutomorphismHaar :=
        (integral_finsetSum _ (fun i _ => orbitIntegrable i)).symm
      _ = albertUnit := by simp [hs, integral_const]
  change m = (1/3 : ℝ) • albertUnit
  rw [← he, smul_smul]
  norm_num

/-- The contribution of a sequence, computed by multiplying its step emission probabilities. -/
def pureTrajectoryWord {A : Type*} (T : A → Module.End ℝ Albert) :
    List A → Albert → ℝ
  | [], _ => 1
  | a :: w, p => albertTrace (T a p) * pureTrajectoryWord T w (normalizedAlbertUpdate (T a) p)

theorem pureTrajectoryWord_eq {A : Type*} (T : A → Module.End ℝ Albert)
    (hT : ∀ a p, IsAtom p →
      0 < albertTrace (T a p) ∧ IsAtom (normalizedAlbertUpdate (T a) p))
    (w : List A) (p : Albert) (hp : IsAtom p) :
    pureTrajectoryWord T w p = albertTrace (wordMap T w p) := by
  induction w generalizing p with
  | nil => exact hp.2.symm
  | cons a w ih =>
    let t := albertTrace (T a p)
    have h := hT a p hp
    change t * pureTrajectoryWord T w (normalizedAlbertUpdate (T a) p) =
      albertTrace (wordMap T w (T a p))
    rw [ih _ h.2, normalizedAlbertUpdate, map_smul, albertTrace_smul]
    change t * (t⁻¹ * albertTrace (wordMap T w (T a p))) = _
    rw [← mul_assoc, mul_inv_cancel₀ h.1.ne', one_mul]

theorem nineLetter_pureTrajectories_emission_normalized (p : AlbertAtomSpace) :
    (∀ a, 0 < albertTrace (nineLetterMap a p.val)) ∧
      (∑ a, albertTrace (nineLetterMap a p.val)) = 1 :=
  ⟨fun a => (nineLetter_pureStep a p.val p.property).1,
    (nineLetterMap_trace_sum p.val).trans p.property.2⟩

/-- The nine-letter process from `e/3` is the average of the pure-state trajectory processes. -/
theorem nineLetterLaw_eq_invariantPureTrajectories (w : List NineLetter) :
    nineLetterLaw w = ∫ p : AlbertAtomSpace, pureTrajectoryWord nineLetterMap w p.val
      ∂invariantAlbertPureMeasure := by
  let f := (Jordan.Native.nativeTrace.comp (wordMap nineLetterMap w)).toContinuousLinearMap
  have hI : Integrable (Subtype.val : AlbertAtomSpace → Albert) invariantAlbertPureMeasure := by
    unfold invariantAlbertPureMeasure albertDiagonalAtomOrbit
    exact (integrable_map_measure continuous_subtype_val.aestronglyMeasurable
      (measurable_orbit 0).aemeasurable).mpr (orbitIntegrable 0)
  have hprob (p : AlbertAtomSpace) : pureTrajectoryWord nineLetterMap w p.val = f p.val := by
    rw [pureTrajectoryWord_eq nineLetterMap nineLetter_pureStep w p.val p.property]
    exact (Jordan.Native.nativeTrace_apply _).symm
  simp_rw [hprob]
  rw [f.integral_comp_comm hI, invariantAlbertPureMeasure_barycenter]
  rfl

end FiniteMemory.Discussion
