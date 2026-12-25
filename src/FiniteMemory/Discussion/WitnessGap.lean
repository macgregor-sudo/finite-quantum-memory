module

public import FiniteMemory.Discussion.WitnessWord
public import FiniteMemory.Discussion.FixedCPComparators
public import FiniteMemory.Chains.OptionalIdealMenu

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open FiniteMemory.Chains FiniteMemory.Albert AlbertSequential AlbertSequential.NativeAnalysis

namespace FiniteMemory.Discussion

variable {A : Type*} [Fintype A]

/-- Equality at the specified length determines every shorter probability by normalization. -/
theorem normalized_word_eq_of_distribution_eq
    {p q : WordLaw A} (hp : p.Normalized) (hq : q.Normalized) {L : ℕ}
    (he : WordLaw.distributionAt p hp L = WordLaw.distributionAt q hq L)
    (w : List A) (hw : w.length ≤ L) : p w = q w := by
  let j : Fin (L+1) := ⟨w.length, Nat.lt_succ_of_le hw⟩
  have h := congrArg (fun P => prefixMarginal L P j) he
  rw [prefixMarginal_eq_of_consistent _ (WordLaw.distributionAt_dropLast p hp),
    prefixMarginal_eq_of_consistent _ (WordLaw.distributionAt_dropLast q hq)] at h
  have hword := congrArg (fun D => Distribution.mass D w.get) h
  simpa only [WordLaw.distributionAt, List.ofFn_get] using hword

set_option maxHeartbeats 500000 in
/-- At length `d² + 26` the total variation distance between the process, from any start, and a
normalized CP realization of dimension `d` has a positive minimum, which is attained. The same
minimum gives a geometric lower bound at every length. -/
theorem albert_fixedCP_witnessGap [Nonempty A] (M : AlbertLetterSystem A)
    (hcont : ∀ a, Continuous (M.letter a)) {d : ℕ} (hd : 0 < d)
    (hExclude : ∀ ρ, ¬ Nonempty (CPRealization (M.lawFrom ρ) d)) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧
      (∃ (ρ : AlbertDensity) (R : FixedCPData A d) (hR : IsNormalizedFiniteCPModel R),
        (M.distribution ρ (d^2+26)).totalVariation (fixedCPDistribution R hR (d^2+26)) = δ) ∧
      (∀ (ρ : AlbertDensity) (R : FixedCPData A d) (hR : IsNormalizedFiniteCPModel R),
        δ ≤ (M.distribution ρ (d^2+26)).totalVariation (fixedCPDistribution R hR (d^2+26))) ∧
      ∀ (n : ℕ) (ρ : AlbertDensity) (R : FixedCPData A d) (hR : IsNormalizedFiniteCPModel R),
        1 - (1 - δ^2) ^ (((n/(d^2+26) : ℕ) : ℝ) / 2) ≤
          (M.distribution ρ n).totalVariation (fixedCPDistribution R hR n) := by
  let k := d^2+26
  let _ : CompactSpace AlbertDensity := isCompact_iff_compactSpace.mp isCompact_density_set
  let _ : Nonempty AlbertDensity := ⟨⟨tracialStart, tracialStart_density⟩⟩
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hex (ρ : AlbertDensity) : M.distribution ρ k ∉ fixedCPComparators k d := by
    rintro ⟨R, hR, he⟩
    obtain ⟨w, hw, hn⟩ := albert_witnessWord (M.lawFrom ρ) M.letter ρ.val ρ.property.2
      (fun w => Jordan.Native.nativeTrace_apply _) d (hExclude ρ) (R.1 ()) (hR.1 ())
      (fixedCPLetter R) (fixedCPLetter_cp R hR)
    apply hn
    exact (normalized_word_eq_of_distribution_eq (M.lawFrom_normalized ρ)
      (fixedCPWordLaw_normalized R hR) he w hw).symm
  obtain ⟨δ, hδ, hδ1, ⟨ρ, _, ⟨R, hR, rfl⟩, hatt⟩, hgap⟩ := exists_attainedGap
    (fun ρ => M.distribution ρ k) (fixedCPComparators k d)
    (continuous_albertDistribution M.letter M.positive M.trace_sum hcont k)
    (compact_fixedCPComparators k d) (nonempty_fixedCPComparators k hd) hex
  refine ⟨δ, hδ, hδ1, ⟨ρ, R, hR, hatt⟩,
    fun σ T hT => hgap σ _ ⟨T, hT, rfl⟩, ?_⟩
  intro n σ T hT
  apply prefixBlockAmplification (k := k) _ _ hδ.le hδ1
  intro j u hp hq
  obtain ⟨σ', hσ'⟩ := stableNextBlock_albertDistribution M.letter M.positive M.trace_sum
    n k (M.distribution σ n) ⟨σ, rfl⟩ hk j u hp
  rw [← hσ']
  exact hgap σ' _ (stableNextBlock_fixedCPComparators d n k _
    ⟨T, hT, rfl⟩ hk j u hq)

/-- For a set of unsharp settings whose tested atoms generate the Albert algebra, with setting
probabilities summing to one, the total variation gap between the recorded process and normalized
CP realizations of dimension `d` is attained at length `d² + 26` and gives a geometric lower bound
at every length. -/
theorem recordedMenu_fixedCP_witnessGap {m : ℕ} (hm : 0 < m) (F : Fin m → UnsharpSetting)
    (hGen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2))
    (π : Fin m → ℝ) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1)
    {d : ℕ} (hd : 0 < d) :
    let M := recordedAlbertLetterSystem F π hπ hπsum
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧
      (∃ (ρ : AlbertDensity) (R : FixedCPData (MenuLetter F) d) (hR : IsNormalizedFiniteCPModel R),
        (M.distribution ρ (d^2+26)).totalVariation (fixedCPDistribution R hR (d^2+26)) = δ) ∧
      (∀ (ρ : AlbertDensity) (R : FixedCPData (MenuLetter F) d) (hR : IsNormalizedFiniteCPModel R),
        δ ≤ (M.distribution ρ (d^2+26)).totalVariation (fixedCPDistribution R hR (d^2+26))) ∧
      ∀ (n : ℕ) (ρ : AlbertDensity) (R : FixedCPData (MenuLetter F) d) (hR : IsNormalizedFiniteCPModel R),
        1 - (1 - δ^2) ^ (((n/(d^2+26) : ℕ) : ℝ) / 2) ≤
          (M.distribution ρ n).totalVariation (fixedCPDistribution R hR n) := by
  let i : Fin m := ⟨0, hm⟩
  have h : Nonempty (F i).Outcome := by cases F i <;> unfold UnsharpSetting.Outcome <;> infer_instance
  let : Nonempty (MenuLetter F) := ⟨⟨i, Classical.choice h⟩⟩
  exact albert_fixedCP_witnessGap (recordedAlbertLetterSystem F π hπ hπsum)
    (continuous_recordedMenuLetter F π hπ) hd
    (fun ρ => recordedMenu_no_finite_CPRealization F hGen π hπ ρ.val ρ.property)

end FiniteMemory.Discussion
