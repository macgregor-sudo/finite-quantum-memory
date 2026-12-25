module

public import FiniteMemoryTargets.Definitions
public import FiniteMemory.Chains.Example
public import FiniteMemory.Core.PairingRank

/-! Translate the coordinates in the statement interface to the nine-letter process. -/
@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open AlbertSequential AlbertSequential.FiveTest
open FiniteMemory.Albert
set_option backward.isDefEq.respectTransparency false

private theorem entries_eq (x : Albert) : entries x = AlbertSequential.albertMatrix x := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem jordan_eq (x y : Albert) : jordan x y = AlbertSequential.jordanMul x y := by
  simp only [jordan, entries_eq]
  rfl

private theorem frameX_eq : frameX = rationalX := by
  apply AlbertSequential.FiveTest.albert_ext'
  all_goals norm_num [frameX, scalar, rationalX, rationalXCoordinates, castA, castO, castQ,
    QO.one, QO.smul, QO.scalar, QO.zero, QQ.smul, QQ.zero]
  all_goals rfl

private theorem frameY_eq : frameY = rationalY := by
  apply AlbertSequential.FiveTest.albert_ext'
  all_goals norm_num [frameY, scalar, rationalY, rationalYCoordinates, castA, castO, castQ,
    QO.I, QO.J, QO.L, QO.smul, QQ.smul, QQ.zero]
  all_goals rfl

theorem atom_eq (a : Letter) : atom a = nineLetterAtom a := by
  rcases a with ⟨i,j⟩
  fin_cases i
  · rfl
  · change spectral frameX 5 j = rationalFrameX.atom j
    rw [rationalFrameX_explicit, frameX_eq]
    unfold spectral
    rw [jordan_eq rationalX rationalX]
    norm_num [unit, albertUnit]
  · change spectral frameY 3 j = rationalFrameY.atom j
    rw [rationalFrameY_explicit, frameY_eq]
    unfold spectral
    rw [jordan_eq rationalY rationalY]
    norm_num [unit, albertUnit]

theorem step_eq (x : Albert) (a : Letter) : step x a = nineLetterMap a x := by
  apply Eq.trans _ (nineLetterMap_apply a x).symm
  unfold step
  rw [atom_eq]
  simp only [jordan_eq]
  rfl

theorem record_eq (w : List Letter) : record w = nineLetterLaw w := by
  have hw (x : Albert) : w.foldl step x = FiniteMemory.wordMap nineLetterMap w x := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
      change w.foldl step (step x a) = FiniteMemory.wordMap nineLetterMap w (nineLetterMap a x)
      rw [step_eq]
      exact ih _
  change tr (w.foldl step _) = FiniteMemory.Jordan.Native.nativeTrace _
  rw [hw, FiniteMemory.Jordan.Native.nativeTrace_apply]
  rfl

open scoped ComplexOrder in
/-- The nine-letter process is normalized, stationary, nonnegative and rational on every word. -/
theorem record_probabilities : record [] = 1 ∧ ∀ w,
    0 ≤ record w ∧ (∃ q : ℚ, (q : ℝ) = record w) ∧
    (∑ a, record (w ++ [a])) = record w ∧ (∑ a, record (a :: w)) = record w := by
  simp only [record_eq]
  exact ⟨FiniteMemory.Albert.nineLetterLaw.empty, fun w =>
    ⟨FiniteMemory.Albert.nineLetterLaw.nonneg w,
      ⟨_, FiniteMemory.Albert.nineLetterLaw_rational w⟩,
      FiniteMemory.Albert.nineLetterLaw_normalized w, FiniteMemory.Albert.nineLetterLaw_stationary w⟩⟩

open scoped ComplexOrder in
/-- Size-twelve psd factors of every Hankel block, from the lift of the whole cone. -/
theorem record_cut (s t : ℕ) :
    ∃ Q : (Fin s → Letter) → Matrix (Fin 12) (Fin 12) ℂ,
    ∃ R : (Fin t → Letter) → Matrix (Fin 12) (Fin 12) ℂ,
    (∀ u, (Q u).PosSemidef) ∧ (∀ v, (R v).PosSemidef) ∧
    ∀ u v, (Q u * R v).trace = (record (List.ofFn u ++ List.ofFn v) : ℂ) := by
  obtain ⟨Q, R, hQ, hR, h⟩ := FiniteMemory.Chains.nineLetter_cut_psd_twelve s t
  refine ⟨Q, R, hQ, hR, fun u v => ?_⟩
  rw [← FiniteMemory.hermitian_pairing_trace_real (hQ u).isHermitian (hR v).isHermitian, h,
    record_eq]
  rfl

end FiniteMemoryTargets
