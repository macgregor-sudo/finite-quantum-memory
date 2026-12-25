module

public import FiniteMemory.Chains.Example
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

namespace FiniteMemory.Chains

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Albert

def scalarWordSix : List NineLetter :=
  [(0,0), (0,1), (0,2)] ++ [(0,0), (0,1), (0,2)]

noncomputable def scalarWordWeight : ℝ := 1/2125764

theorem scalarWordWeight_positive : 0 < scalarWordWeight := by norm_num [scalarWordWeight]

theorem scalarWordSix_wordMap :
    wordMap nineLetterMap scalarWordSix = scalarWordWeight • (1 : Module.End ℝ Albert) :=
  nineLetter_cycle_six 0

theorem nineLetter_reverse_scalar (u : List NineLetter) (c : ℝ)
    (h : wordMap nineLetterMap u = c • (1 : Module.End ℝ Albert)) :
    wordMap nineLetterMap u.reverse = c • (1 : Module.End ℝ Albert) := by
  ext y
  let Z := wordMap nineLetterMap u.reverse y - c • y
  have hz (x : Albert) : tracePairing x Z = 0 := by
    dsimp only [Z]
    rw [tracePairing_sub_right, ← nineLetterWord_trace_adjoint, h]
    change tracePairing (c • x) y - tracePairing x (c • y) = 0
    rw [tracePairing_smul_left, tracePairing_smul_right, sub_self]
  exact sub_eq_zero.mp ((tracePairing_self_eq_zero Z).mp (hz Z))

/-- Padding: a segment of exactly `6n` sites, made of `n` copies of a six-letter word that acts as a
scalar. -/
def scalarPadding (n : ℕ) : List NineLetter := (List.replicate n scalarWordSix).flatten

theorem scalarPadding_length (n : ℕ) : (scalarPadding n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (scalarWordSix ++ scalarPadding n).length = 6*(n+1)
    rw [List.length_append, ih, Nat.mul_succ]
    exact Nat.add_comm 6 _

theorem scalarPadding_wordMap (n : ℕ) :
    wordMap nineLetterMap (scalarPadding n) =
      scalarWordWeight ^ n • (1 : Module.End ℝ Albert) := by
  induction n with
  | zero => simp [scalarPadding]
  | succ n ih =>
    change wordMap nineLetterMap (scalarWordSix ++ scalarPadding n) = _
    rw [wordMap_append, ih, scalarWordSix_wordMap]
    rw [smul_mul_smul, one_mul, pow_succ]

theorem padWordMap (u : List NineLetter) (n : ℕ) :
    wordMap nineLetterMap (u ++ scalarPadding n) =
      scalarWordWeight ^ n • wordMap nineLetterMap u := by
  rw [wordMap_append, scalarPadding_wordMap, smul_mul_assoc, one_mul]

theorem padWordLaw (u : List NineLetter) (n : ℕ) :
    nineLetterLaw (u ++ scalarPadding n) = scalarWordWeight ^ n * nineLetterLaw u := by
  change nineLetterReadout (wordMap nineLetterMap (u ++ scalarPadding n) tracialStart) =
    scalarWordWeight ^ n * nineLetterReadout (wordMap nineLetterMap u tracialStart)
  rw [padWordMap, LinearMap.smul_apply, map_smul]
  rfl

/-- The reverse-order future effect removes a scalar padding segment at the exact scalar cost. -/
theorem padFuture (u v : List NineLetter) (n : ℕ) :
    (nineLetterFuture ((u ++ scalarPadding n) ++ v)).val =
      scalarWordWeight ^ n • wordMap nineLetterMap u.reverse (nineLetterFuture v).val := by
  change wordMap nineLetterMap ((u ++ scalarPadding n) ++ v).reverse albertUnit = _
  rw [List.reverse_append, wordMap_append, List.reverse_append, wordMap_append,
    nineLetter_reverse_scalar _ _ (scalarPadding_wordMap n)]
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, map_smul]
  rfl

end FiniteMemory.Chains
