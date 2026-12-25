module

public import FiniteMemoryTargets.RecordBridge
public import FiniteMemoryTargets.TwelveBridge
public import FiniteMemoryTargets.DynamicsBridge
public import FiniteMemoryTargets.AlbertModel
public import FiniteMemoryTargets.AlbertExclusionBridge
public import FiniteMemoryTargets.AmplitudeBridge
public import FiniteMemoryTargets.ClassificationBridge
public import FiniteMemoryTargets.StationaryBinaryLaw
public import FiniteMemory.Core.PairingRank
public import FiniteMemory.Chains.NineLetterSeparation

public section
namespace FiniteMemoryTargets
open scoped ComplexOrder

/-- For a Zariski-dense quasi-realization over a simple Euclidean Jordan algebra, the function has
no nonnegative realization. Every finite CP realization of the function compresses to the support of
its reachable states. The quotient maps the positive semidefinite matrices in the reachable span onto the
cone of squares or its negative. The range of every minimal-rank idempotent splits into matrix blocks
whose sizes sum to at most the compressed dimension. One block contains an irreducible invariant
subspace on which the associated map of the block's Lie algebra homomorphism is a Jordan
representation. -/
theorem amplitudes_of_realization {A : Type*} [Fintype A] {N d}
    (J : JordanSpace N) (M : Model A N) (p : List A → ℝ) (hp : models M p J) :
    ¬ classicalLaw p ∧ ∀ (x : Mat d) (K : A → List (Mat d)), x.PosSemidef → x.trace = 1 →
    deviceLaw K x = p → ∃ (m : ℕ) (V : Rect d m), 0 < m ∧ m ≤ d ∧ V.conjTranspose * V = 1 ∧
    (∀ w, let y := reached K x w; V * (V.conjTranspose * y * V) * V.conjTranspose = y) ∧
    (∃ y ∈ reach K x, (V.conjTranspose * y * V).PosDef) ∧
    (∃ U, leastCorner M (compress K V) U) ∧ ∀ U, leastCorner M (compress K V) U →
      containsAmplitudes J M (compress K V) (V.conjTranspose * x * V) U :=
  public_amplitudes J M p hp

/-- For a Zariski-dense quasi-realization of a normalized stationary function on words whose
letter operators are positive multiples of elements of `coneGroup J`, a CP realization of
dimension `d` exists exactly when the Jordan algebra has a Jordan representation of size at most
`d`. Thus a finite CP realization exists exactly outside the Albert case, and the least dimension
is attained by a normalized stationary CP realization. The least dimension is `n` for real or
complex Hermitian matrices and `2*n` for quaternionic Hermitian matrices (`n ≥ 3`), and
`2^(m/2)` for a spin factor with `m ≥ 2`, using natural-number division. -/
theorem stationary_memory_classification {A : Type*} [Fintype A] {N : ℕ}
    (J : JordanSpace N) (M : Model A N) (p : List A → ℝ) (hp : models M p J)
    (hstat : ∀ w, (∑ a, p (a :: w)) = p w ∧ (∑ a, p (w ++ [a])) = p w)
    (hletters : ∀ a, ∃ c : ℝ, 0 < c ∧ ∃ g ∈ coneGroup J, M.letter a = c • g) :
    ((∃ d, realizes p d) ↔ ¬ isAlbert J) ∧
    (∀ d, realizes p d ↔ ∃ m ≤ d, ∃ φ, jordanRep (d := m) J φ) ∧
    (∀ d, IsLeast {k | realizes p k} d → stationaryDevice p d) ∧
    (∀ n ≥ 3, (matrixType J ℝ n ∨ matrixType J ℂ n → IsLeast {k | realizes p k} n) ∧
       (matrixType J (Quaternion ℝ) n → IsLeast {k | realizes p k} (2*n))) ∧
    (∀ m ≥ 2, spinType J m → IsLeast {k | realizes p k} (2^(m/2))) :=
  public_classification J M p hp hstat hletters

theorem albert_record_model : recordModel := albert_model_data

theorem albert_exclusion {A : Type*} [Fintype A] {N} (J : JordanSpace N) (M : Model A N)
    (p : List A → ℝ) (hp : models M p J) (h : isAlbert J) : ∀ d, ¬ realizes p d :=
  public_albert_exclusion J M p hp h

open FiniteMemory FiniteMemory.Albert FiniteMemory.Chains in
/-- The nine-letter process has no finite CP realization. For each positive bound on the bond
dimension, no purification of at most that bond dimension reproduces the sufficiently long
marginals, and the total variation bound for normalized functions with such purifications tends to
one. -/
theorem record_through_time : (∀ d, ¬ realizes record d) ∧
    ∀ d, 0 < d → (∃ N, ∀ L ≥ N, ¬ fits d (fun w : Word Letter L => record (List.ofFn w))) ∧
    ∃ k : ℕ, 0 < k ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (L : ℕ), 0 < L → ∀ q : Word Letter L → ℝ, fits d q → (∑ w, q w) = 1 →
      1 - (1 - δ^2) ^ (((L / k : ℕ) : ℝ) / 2) ≤
        (∑ w, |record (List.ofFn w) - q w|) / 2 := by
  have hr : record = nineLetterLaw := funext record_eq
  rw [hr]
  constructor
  · intro d hd
    obtain ⟨C⟩ := (realizes_iff nineLetterLaw d).mp hd
    exact nineLetter_no_finite_CPRealization C
  intro d hd
  let ρ : AlbertDensity := ⟨tracialStart, tracialStart_density⟩
  obtain ⟨k, hk, hfail, δ, hδ, hδ1, _, _, hTV⟩ := nineLetter_uniform_variation (pow_pos hd 2)
  refine ⟨⟨k,fun L hL hfit => ?_⟩, k,hk,δ,hδ,hδ1,?_⟩
  · exact nineLetter_no_chain_of_ge ρ hL (hfail ρ) (chainFits_of_public hfit)
  · intro L _ q hq hsum
    have hchain := chainFits_of_public hq
    have hpos (w) : 0 ≤ q w := by
      obtain ⟨_,C,_,hC⟩ := hchain
      rw [← hC w]
      exact C.weight_nonnegative w
    exact hTV L ρ ⟨q,hpos,hsum⟩ hchain

/-- A function with a Zariski-dense quasi-realization on the Albert algebra has no finite CP
realization. The nine-letter process has a Zariski-dense 27-dimensional quasi-realization on the Albert
algebra with letter operators that are positive multiples of elements of `coneGroup J`. Its word
probabilities
are nonnegative and rational, and it is normalized and stationary. At every Hankel block its complex
positive semidefinite rank is at most twelve. At every fixed positive bound on the bond dimension,
purifications fail to reproduce the sufficiently long marginals. The total variation bound for
normalized functions with such purifications tends to one, allowing different maps at each site and
length. -/
theorem albert_record_separation {A : Type*} [Fintype A] {N} (J : JordanSpace N) (M : Model A N)
    (p : List A → ℝ) (hp : models M p J) :
    (isAlbert J → ∀ d, ¬ realizes p d) ∧ recordModel ∧ recordProbabilities ∧
      (∀ s t, cutFactors s t) ∧ throughTime :=
  ⟨albert_exclusion J M p hp,albert_record_model,record_probabilities,record_cut,record_through_time⟩

/-- The least size of a complex psd lift of the Albert cone is twelve
(Theorem 6.9(1); `FiniteMemory.Twelve.complexLift_isLeast_twelve`). -/
theorem complex_lift_least_twelve : IsLeast {k | complexLift k} 12 := by
  simpa only [complexLift_iff] using FiniteMemory.Twelve.complexLift_isLeast_twelve

/-- Every Hankel block of the nine-letter process with both word lengths large enough has complex
psd rank exactly twelve (Theorem 6.9(2); `FiniteMemory.Twelve.cut_psdRank_twelve`). -/
theorem cut_psd_rank_twelve : ∃ n₀ : ℕ, ∀ s t, n₀ ≤ s → n₀ ≤ t → IsLeast {d | psdFactors s t d} 12 := by
  simpa only [psdFactors_iff] using FiniteMemory.Twelve.cut_psdRank_twelve

/-- The least size of a real psd lift exists and lies in [14, 17]; the least quaternionic size exists
and lies in [7, 9] (Proposition 7.1). -/
theorem field_lift_ranges : (∃ m, IsLeast {k | realLift k} m ∧ 14 ≤ m ∧ m ≤ 17) ∧
    (∃ m, IsLeast {k | quatLift k} m ∧ 7 ≤ m ∧ m ≤ 9) := by
  obtain ⟨m, hm, h⟩ := FiniteMemory.Twelve.realLift_least_mem_Icc
  obtain ⟨n, hn, h'⟩ := FiniteMemory.Twelve.quatLift_least_mem_Icc
  simp only [← realLift_iff, ← quatLift_iff] at hm hn
  exact ⟨⟨m, hm, h⟩, ⟨n, hn, h'⟩⟩

/-- A real subspace of 𝕆² has dimension at most ten if a complex structure on it preserves
its intersections with the line at infinity and every octonionic line `{(x, x m)}` (Lemma 6.7). -/
theorem spread_finrank_le_ten (W : Submodule ℝ (Oct × Oct)) (I : W →ₗ[ℝ] W)
    (hI : ∀ w, I (I w) = -w)
    (hinf : ∀ w : W, (w : Oct × Oct) ∈ lineAtInfinity → (I w : Oct × Oct) ∈ lineAtInfinity)
    (hslope : ∀ (m : Oct) (w : W), (w : Oct × Oct) ∈ slopeLine m → (I w : Oct × Oct) ∈ slopeLine m) :
    Module.finrank ℝ W ≤ 10 :=
  FiniteMemory.Twelve.spread W I hI hinf hslope

/-- Word density (Lemma 6.8): the normalized states reached by the nine-letter process are states
and are dense in the state space. -/
theorem word_density :
    Set.range normalizedState ⊆ densityStates ∧ densityStates ⊆ closure (Set.range normalizedState) :=
  FiniteMemory.Twelve.word_density

end FiniteMemoryTargets
