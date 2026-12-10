module

public import FiniteMemory.Lift.RankOne
public import FiveTest.RatAlbert
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! The exact middle-block Gram sum, calculated in Gaussian integers. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential AlbertSequential.FiveTest
open scoped Matrix BigOperators

def standardOctonionBasis : Fin 8 → Octonion :=
  ![octOne, octI, octJ, octK, octL, octS, octR, octT]

def rationalBasis : Fin 8 → QO :=
  ![QO.one, QO.I, QO.J, QO.I.mul QO.J, QO.L, QO.I.mul QO.L,
    QO.J.mul QO.L, (QO.I.mul QO.J).mul QO.L]

def rationalLeftBasis : Fin 7 → QO :=
  ![⟨⟨0,-1,0,0⟩,QQ.zero⟩, QO.J, QO.I.mul QO.J, QO.L, QO.I.mul QO.L,
    QO.J.mul QO.L, (QO.I.mul QO.J).mul QO.L]

theorem rationalBasis_cast (i : Fin 8) :
    castO (rationalBasis i) = standardOctonionBasis i := by
  fin_cases i <;>
    simp [rationalBasis, standardOctonionBasis, castO_one, castO_I, castO_J, castO_L,
      castO_mul, octK_eq_mul, octS_eq_mul, octR_eq_mul, octT_eq_mul]

private theorem rationalLeftBasis_cast (i : Fin 7) :
    castO (rationalLeftBasis i) = leftBasis i := by
  fin_cases i
  · apply Prod.ext <;> apply Quaternion.ext <;>
      norm_num [rationalLeftBasis, leftBasis, castO, castQ, QQ.zero]
  all_goals
    simp [rationalLeftBasis, leftBasis, castO_I, castO_J, castO_L, castO_mul,
      octK_eq_mul, octS_eq_mul, octR_eq_mul, octT_eq_mul]

def gaussianC (x : QO) : Fin 4 → GaussianInt :=
  ![⟨x.fst.re.num, x.fst.i.num⟩, ⟨x.fst.j.num, x.fst.k.num⟩,
    ⟨x.snd.re.num, x.snd.i.num⟩, ⟨x.snd.j.num, -x.snd.k.num⟩]

def allIntegral (x : QO) : Prop :=
  x.fst.re.den = 1 ∧ x.fst.i.den = 1 ∧ x.fst.j.den = 1 ∧ x.fst.k.den = 1 ∧
    x.snd.re.den = 1 ∧ x.snd.i.den = 1 ∧ x.snd.j.den = 1 ∧ x.snd.k.den = 1

instance allIntegralDecidable (x : QO) : Decidable (allIntegral x) := by
  unfold allIntegral
  infer_instance

theorem gaussianC_cast (x : QO) (hx : allIntegral x) (k : Fin 4) :
    ((gaussianC x k : GaussianInt) : ℂ) = rowC (castO x) k := by
  rcases hx with ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
  fin_cases k <;> apply Complex.ext <;>
    simp [gaussianC, GaussianInt.toComplex_def₂, rowC, castO, castQ, Rat.cast_def,
      ha,hb,hc,hd,he,hf,hg,hh]

def gaussianA (i : Fin 8) (j : Fin 7) (k : Fin 4) : GaussianInt :=
  gaussianC ((rationalLeftBasis j).mul (rationalBasis i)) k

theorem gaussianA_cast (i : Fin 8) (j : Fin 7) (k : Fin 4) :
    ((gaussianA i j k : GaussianInt) : ℂ) = blockA (standardOctonionBasis i) j k := by
  rw [gaussianA, gaussianC_cast, castO_mul, rationalBasis_cast, rationalLeftBasis_cast]
  · rfl
  · exact (show ∀ i j, allIntegral ((rationalLeftBasis j).mul (rationalBasis i)) by
      decide +kernel) i j

private theorem gaussian_gram (j k : Fin 7) :
    (∑ i : Fin 8, ∑ l : Fin 4, gaussianA i j l * star (gaussianA i k l)) =
      (if j = k then 8 else 0) := by
  exact (show ∀ j k : Fin 7,
    (∑ i : Fin 8, ∑ l : Fin 4, gaussianA i j l * star (gaussianA i k l)) =
      (if j = k then 8 else 0) by decide +kernel) j k

theorem blockA_gram_sum (j k : Fin 7) :
    (∑ i : Fin 8, ∑ l : Fin 4,
      blockA (standardOctonionBasis i) j l * star (blockA (standardOctonionBasis i) k l)) =
      (if j = k then (8 : ℂ) else 0) := by
  have h := congrArg GaussianInt.toComplex (gaussian_gram j k)
  simp only [map_sum, map_mul, GaussianInt.toComplex_star, gaussianA_cast] at h
  have h8 : GaussianInt.toComplex (8 : GaussianInt) = (8 : ℂ) := map_ofNat _ _
  by_cases hEq : j = k
  · rw [ite_eq_left hEq, h8] at h
    rw [ite_eq_left hEq]
    exact h
  · rw [ite_eq_right hEq, map_zero] at h
    rw [ite_eq_right hEq]
    exact h

end FiniteMemory.Lift
