module

public import FiniteMemory.Albert.Coordinates
public import FiveTest.RatAlbert

/-! The three rational frames of the nine-letter process are expressed in the exact rational
coordinate types of `albert-sequential-measurements` (`FiveTest.RatAlbert`). -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential
open AlbertSequential.FiveTest

def rationalXCoordinates : QA :=
  ⟨0, 0, 0, QO.one.smul 3, QO.zero, QO.one.smul 4⟩

def rationalYCoordinates : QA :=
  ⟨0, 0, 0, QO.I.smul 2, QO.L, QO.J.smul 2⟩

def rationalX : Albert := castA rationalXCoordinates
def rationalY : Albert := castA rationalYCoordinates

private theorem add_diag (x y : Albert) (i : Fin 3) :
    (x + y).1 i = x.1 i + y.1 i := rfl
private theorem add_slot (x y : Albert) (i : Fin 3) :
    (x + y).2 i = x.2 i + y.2 i := rfl

theorem rationalX_slots :
    rationalX = (3 : ℝ) • slotElem01 octOne + (4 : ℝ) • slotElem12 octOne := by
  apply albert_ext'
  all_goals
    simp only [add_diag, add_slot, albert_smul_fst', albert_smul_snd', rationalX, castA_d0,
      castA_d1, castA_d2, castA_o0, castA_o1, castA_o2, rationalXCoordinates, castO_smul,
      castO_zero, castO_one]
    norm_num [slotElem01, slotElem12, upperSlot]

theorem rationalY_slots :
    rationalY = (2 : ℝ) • slotElem01 octI + (2 : ℝ) • slotElem12 octJ + slotElem02 octL := by
  apply albert_ext'
  all_goals
    simp only [add_diag, add_slot, albert_smul_fst', albert_smul_snd', rationalY, castA_d0,
      castA_d1, castA_d2, castA_o0, castA_o1, castA_o2, rationalYCoordinates, castO_smul,
      castO_I, castO_J, castO_L]
    norm_num [slotElem01, slotElem02, slotElem12, upperSlot]

def spectralCoordinates (z : QA) (s : ℚ) : Fin 3 → QA :=
  ![QA.unit.sub ((z.jmul z).smul ((s*s)⁻¹)),
    ((z.jmul z).add (z.smul s)).smul ((2*s*s)⁻¹),
    ((z.jmul z).sub (z.smul s)).smul ((2*s*s)⁻¹)]

theorem spectralCoordinates_cast (z : QA) (s : ℚ) :
    (fun i => castA (spectralCoordinates z s i)) =
      ![albertUnit - (((s : ℝ)*(s : ℝ))⁻¹ : ℝ) • jordanMul (castA z) (castA z),
        (((2 : ℝ)*(s : ℝ)*(s : ℝ))⁻¹ : ℝ) •
          (jordanMul (castA z) (castA z) + (s : ℝ) • castA z),
        (((2 : ℝ)*(s : ℝ)*(s : ℝ))⁻¹ : ℝ) •
          (jordanMul (castA z) (castA z) - (s : ℝ) • castA z)] := by
  funext i
  fin_cases i <;>
    simp [spectralCoordinates, castA_sub, castA_add, castA_smul, castA_unit, castA_jmul]

private theorem castA_zero : castA QA.zero = 0 := by
  apply albert_ext' <;> simp [QA.zero, castO_zero] <;> rfl

def frameOfRationalCoordinates (a : Fin 3 → QA)
    (hidem : ∀ i, (a i).jmul (a i) = a i)
    (htrace : ∀ i, (a i).tr = 1)
    (horth : ∀ i j, i ≠ j → (a i).jmul (a j) = QA.zero)
    (hsum : ((a 0).add (a 1)).add (a 2) = QA.unit) : NativeJordanFrame where
  atom i := castA (a i)
  atoms i := ⟨by rw [← castA_jmul, hidem], by rw [← castA_tr, htrace]; norm_num⟩
  orthogonal i j hij := by rw [← castA_jmul, horth i j hij, castA_zero]
  sum_unit := by
    rw [Fin.sum_univ_three, ← castA_add, ← castA_add, hsum, castA_unit]

def rationalFrameX : NativeJordanFrame :=
  frameOfRationalCoordinates (spectralCoordinates rationalXCoordinates 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def rationalFrameY : NativeJordanFrame :=
  frameOfRationalCoordinates (spectralCoordinates rationalYCoordinates 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem rationalFrameX_explicit :
    rationalFrameX.atom =
      ![albertUnit - (1 / 25 : ℝ) • jordanMul rationalX rationalX,
        (1 / 50 : ℝ) • (jordanMul rationalX rationalX + (5 : ℝ) • rationalX),
        (1 / 50 : ℝ) • (jordanMul rationalX rationalX - (5 : ℝ) • rationalX)] := by
  change (fun i => castA (spectralCoordinates rationalXCoordinates 5 i)) = _
  rw [spectralCoordinates_cast]
  norm_num [rationalX, one_div]

theorem rationalFrameY_explicit :
    rationalFrameY.atom =
      ![albertUnit - (1 / 9 : ℝ) • jordanMul rationalY rationalY,
        (1 / 18 : ℝ) • (jordanMul rationalY rationalY + (3 : ℝ) • rationalY),
        (1 / 18 : ℝ) • (jordanMul rationalY rationalY - (3 : ℝ) • rationalY)] := by
  change (fun i => castA (spectralCoordinates rationalYCoordinates 3 i)) = _
  rw [spectralCoordinates_cast]
  norm_num [rationalY, one_div]

def rationalFrames : Fin 3 → NativeJordanFrame :=
  ![diagonalFrame, rationalFrameX, rationalFrameY]

def rationalDiagonalCoordinates : Fin 3 → QA :=
  ![QA.diag0, ⟨0, 1, 0, QO.zero, QO.zero, QO.zero⟩,
    ⟨0, 0, 1, QO.zero, QO.zero, QO.zero⟩]

/-- The literal rational coordinates of the three ordered frames. -/
def rationalFrameCoordinates : Fin 3 → Fin 3 → QA :=
  ![rationalDiagonalCoordinates, spectralCoordinates rationalXCoordinates 5,
    spectralCoordinates rationalYCoordinates 3]

theorem rationalFrameCoordinates_cast (i j : Fin 3) :
    castA (rationalFrameCoordinates i j) = (rationalFrames i).atom j := by
  fin_cases i
  · change castA (rationalDiagonalCoordinates j) = diagAtom j
    fin_cases j <;> apply albert_ext' <;>
      norm_num [rationalDiagonalCoordinates, QA.diag0, diagAtom, castO_zero]
  · rfl
  · rfl

/-- All nine atoms have rational coordinates in the displayed octonion basis. -/
theorem rationalFrames_have_rational_coordinates (i j : Fin 3) :
    ∃ q : QA, (rationalFrames i).atom j = castA q :=
  ⟨rationalFrameCoordinates i j, (rationalFrameCoordinates_cast i j).symm⟩

end FiniteMemory.Albert
