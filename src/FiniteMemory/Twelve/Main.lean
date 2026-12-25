module

public import FiniteMemory.Twelve.Spread
public import FiniteMemory.Twelve.RankOne
public import FiniteMemory.Twelve.DualFactors
public import FiniteMemory.Twelve.Hessian
public import FiniteMemory.Twelve.RegularPoint
public import FiniteMemory.Twelve.Rows
public import FiniteMemory.Twelve.WordDensity
public import FiniteMemory.Twelve.Cuts
public import FiniteMemory.Twelve.FieldLifts.RealSeventeen
public import FiniteMemory.Twelve.FieldLifts.QuaternionicNine
public import FiniteMemory.Twelve.FieldLifts.QuaternionicSeven

/-!
The least size of a complex psd lift of the Albert cone (the cone of squares of the
compact Albert algebra), the complex psd rank of Hankel
blocks of the nine-letter process with long prefixes and suffixes (past and future words), the
real and quaternionic ranges, and Lemmas 6.7 and 6.8, stated in full.

* `spread`: Lemma 6.7.
* `word_density`: Lemma 6.8.
* `complexLift_isLeast_twelve`: Theorem 6.9(1).
* `cut_psdRank_twelve`: Theorem 6.9(2).
* `realLift_least_mem_Icc`, `quatLift_least_mem_Icc`: Proposition 7.1.

The proofs combine the step theorems of the sibling modules through the assembly lemmas of
`FiniteMemory.Twelve.Defs`.
-/

@[expose] public section

namespace FiniteMemory.Twelve

open AlbertSequential

/-- **Lemma 6.7.** A real subspace of `𝕆²` has real dimension at most ten if it
admits a complex structure preserving its intersections with the line at infinity and every
octonionic line `y = x m`. -/
theorem spread (W : Submodule ℝ (Octonion × Octonion)) (I : W →ₗ[ℝ] W)
    (hI : ∀ w, I (I w) = -w)
    (hinf : ∀ w : W, (w : Octonion × Octonion) ∈ lineInfinity →
      (I w : Octonion × Octonion) ∈ lineInfinity)
    (hslope : ∀ (m : Octonion) (w : W), (w : Octonion × Octonion) ∈ lineSlope m →
      (I w : Octonion × Octonion) ∈ lineSlope m) :
    Module.finrank ℝ W ≤ 10 :=
  spreadStatement W I hI hinf hslope

/-- **Lemma 6.8.** The normalized states reached from `e/3` by words of the
nine-letter process are states, and they are dense in the state space. -/
theorem word_density :
    Set.range prefixState ⊆ densities ∧ densities ⊆ closure (Set.range prefixState) :=
  wordDensity

/-- A complex psd lift of the Albert cone has size at least twelve. -/
theorem lowerBound : LowerBoundStatement :=
  lowerBound_of_steps factorsStatement regularPointStatement hessianStatement rankOneBound rowsBound

/-- **Theorem 6.9(1).** The least size of a complex psd lift of the Albert cone is
twelve. -/
theorem complexLift_isLeast_twelve : IsLeast {k | Nonempty (ComplexPsdLift k)} 12 :=
  twelveLift_of_lowerBound lowerBound

/-- **Theorem 6.9(2).** There is `n₀` such that every Hankel block of the nine-letter process with
prefix and suffix lengths at least `n₀` has complex psd rank exactly twelve. -/
theorem cut_psdRank_twelve : ∃ n₀ : ℕ, ∀ s t, n₀ ≤ s → n₀ ≤ t →
    IsLeast {d | FiniteMemory.HasPSDFactorization (cutTable s t) d} 12 :=
  cuts_of_lowerBound lowerBound

/-- A real psd lift of the Albert cone has size at least fourteen. -/
theorem realLowerBound : ∀ k, Nonempty (RealPsdLift k) → 14 ≤ k :=
  realLowerBound_of_steps realFactorsStatement realRegularPointStatement realHessianStatement
    realRankOneBound realRowsBound

/-- The two halves of Proposition 7.1 together. -/
theorem fieldLifts : FieldLiftsStatement :=
  fieldLifts_of_bounds FieldLift.realPsdLift17 realLowerBound FieldLift.quatPsdLift9
    (FieldLift.quatLower7_of_lowerBound lowerBound)

/-- **Proposition 7.1, real case.** The least size of a real psd lift of the Albert cone
exists and lies in `[14, 17]`. -/
theorem realLift_least_mem_Icc :
    ∃ m, IsLeast {k | Nonempty (RealPsdLift k)} m ∧ m ∈ Set.Icc 14 17 :=
  let ⟨m, h, h1, h2⟩ := fieldLifts.1; ⟨m, h, h1, h2⟩

/-- **Proposition 7.1, quaternionic case.** The least size of a quaternionic psd lift of the
Albert cone exists and lies in `[7, 9]`. -/
theorem quatLift_least_mem_Icc :
    ∃ m, IsLeast {k | Nonempty (QuatPsdLift k)} m ∧ m ∈ Set.Icc 7 9 :=
  let ⟨m, h, h1, h2⟩ := fieldLifts.2; ⟨m, h, h1, h2⟩

end FiniteMemory.Twelve
