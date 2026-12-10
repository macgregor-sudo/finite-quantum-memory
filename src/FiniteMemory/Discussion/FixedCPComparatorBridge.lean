module

public import FiniteMemory.Discussion.FixedCPComparators
public import FiniteMemory.Stationary.TraceNormalization

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open AlbertSequential FiniteMemory.Chains

namespace FiniteMemory.Discussion

variable {A : Type*} [Fintype A] {d : ℕ} {p : WordLaw A}

/-- A normalized CP realization given by Choi matrices supplies a normalized CP realization
with the same initial state and word probabilities. -/
def fixedCPRealization (R : FixedCPData A d) (hR : IsNormalizedFiniteCPModel R) :
    CPRealization (fixedCPWordLaw R hR) d where
  start := R.1 ()
  start_psd := (hR.1 ()).1
  start_trace := congrArg Complex.re (hR.1 ()).2
  letter := fixedCPLetter R
  letter_cp := fixedCPLetter_cp R hR
  realizes _ := rfl

theorem fixedCPRealization_normalized (R : FixedCPData A d) (hR : IsNormalizedFiniteCPModel R) :
    (fixedCPRealization R hR).Normalized := by
  intro X _
  have h := congrArg Complex.re ((choiModelToLinearCP_normalized R hR).2.2 () X)
  simp only [LinearMap.sum_apply, Matrix.trace_sum, Complex.re_sum, choiModelToLinearCP] at h
  have happly (a : A) : fixedCPLetter R a X = choiLinearMap (R.2 () a) X := rfl
  simpa only [fixedCPRealization, _root_.sum_apply, matrixTrace, Matrix.trace_sum,
    Complex.re_sum, happly] using h

/-- Encode any CP realization in Choi coordinates without changing any letter or its
initial state. Normalization is inherited when it is assumed (`fixedCPDataOf_normalized`). -/
def fixedCPDataOf (C : CPRealization p d) : FixedCPData A d :=
  linearCPModelToChoi ((fun _ => C.start), fun _ a => (C.letter a).toLinearMap)

theorem fixedCPDataOf_normalized (C : CPRealization p d) (hC : C.Normalized) :
    IsNormalizedFiniteCPModel (fixedCPDataOf C) := by
  apply linearCPModelToChoi_normalized
  refine ⟨fun _ => ⟨C.start_psd, ?_⟩, fun _ a => C.letter_cp a, fun _ X => ?_⟩
  · apply Complex.ext
    · exact C.start_trace
    · exact (Complex.nonneg_iff.mp C.start_psd.trace_nonneg).2.symm
  · simp only [LinearMap.sum_apply]
    have h := C.complex_trace_normalized hC X
    rwa [_root_.sum_apply] at h

omit [Fintype A] in
theorem fixedCPDataOf_letter (C : CPRealization p d) (a : A) :
    fixedCPLetter (fixedCPDataOf C) a = C.letter a := by
  ext X i j
  change choiLinearMap (linearMapChoi (C.letter a).toLinearMap) X i j = C.letter a X i j
  rw [choiLinearMap_linearMapChoi]
  rfl

theorem fixedCPDataOf_wordLaw (C : CPRealization p d) (hC : C.Normalized) (w : List A) :
    fixedCPWordLaw (fixedCPDataOf C) (fixedCPDataOf_normalized C hC) w = p w := by
  change matrixTrace (wordMap (fixedCPLetter (fixedCPDataOf C)) w C.start) = _
  have he : fixedCPLetter (fixedCPDataOf C) = C.letter := funext (fixedCPDataOf_letter C)
  rw [he, C.realizes]

theorem fixedCPDataOf_distribution (C : CPRealization p d) (hC : C.Normalized)
    (hp : p.Normalized) (n : ℕ) :
    fixedCPDistribution (fixedCPDataOf C) (fixedCPDataOf_normalized C hC) n =
      WordLaw.distributionAt p hp n := by
  apply Distribution.ext_mass
  funext w
  exact fixedCPDataOf_wordLaw C hC _

end FiniteMemory.Discussion
