module

public import FiniteMemory.Chains.UniformGap
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace FiniteMemory.Chains

variable {A : Type*} [Fintype A]

/-- Keep all whole consecutive blocks of length `k` in a length-`L` word. -/
noncomputable def wholeBlocks {L : ℕ} (P : Distribution (Word A L)) (k : ℕ) :
    Distribution (Word (Word A k) (L / k)) :=
  (prefixMarginal L P
    ⟨(L/k)*k, Nat.lt_succ_of_le (Nat.div_mul_le_self L k)⟩).reindex (blockWordEquiv A (L/k) k)

/-- A terminal fragment shorter than one block leaves the amplification lower bound valid. -/
theorem prefixBlockAmplification {L k : ℕ} (P Q : Distribution (Word A L))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : HasBlockGap (wholeBlocks P k) (wholeBlocks Q k) δ) :
    1 - (1 - δ^2) ^ (((L/k : ℕ) : ℝ) / 2) ≤ P.totalVariation Q := by
  have hb := blockTotalVariation _ _ hδ0 hδ1 h
  unfold wholeBlocks at hb
  rw [Distribution.totalVariation_reindex] at hb
  exact hb.trans (totalVariation_prefix_le _ _ _)

open Filter Topology in
/-- The lower bound at length `L` tends to one as `L` grows, including the case of a unit block
gap. -/
theorem blockLowerBound_tendsto_one {k : ℕ} (hk : 0 < k) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Tendsto (fun L : ℕ => 1 - (1 - δ^2) ^ (((L/k : ℕ) : ℝ) / 2)) atTop (𝓝 1) := by
  have hbase : 0 ≤ 1 - δ^2 := by nlinarith only [hδ.le, hδ1, mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
  have hb : 1 - δ^2 < 1 := by nlinarith only [sq_pos_of_pos hδ]
  have hd : Tendsto (fun L : ℕ => L / k) atTop atTop := by
    refine tendsto_atTop.2 fun n => (eventually_ge_atTop (n*k)).mono ?_
    exact fun L hL => (Nat.le_div_iff_mul_le hk).mpr hL
  have he : Tendsto (fun L : ℕ => ((L/k : ℕ) : ℝ) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hd).atTop_div_const (by norm_num)
  have hpow := (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hb).comp he
  simpa only [sub_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow

/-- A family is stable under next-block conditioning if each next-block distribution
at a positive prefix belongs to its length-`k` family. -/
def StableNextBlock (F : ∀ n, Set (Distribution (Word A n))) : Prop :=
  ∀ n k (P : Distribution (Word A n)), P ∈ F n → 1 ≤ k →
    ∀ (j : Fin (n/k)) (u : Word (Word A k) j.val)
      (hp : 0 < dropLast (prefixMarginal (n/k) (wholeBlocks P k) j.succ) u),
      nextGiven (prefixMarginal (n/k) (wholeBlocks P k) j.succ) u hp ∈ F k

section

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]

/-- For compact, prefix-consistent classes of finite marginals, pointwise exact
exclusion and closure under conditioning give one attained block gap for every start.
The endpoint permits a different LPS at each length. -/
theorem uniformVariationOfExclusion
    (P : ∀ n, S → Distribution (Word A n)) (Q : ∀ n, Set (Distribution (Word A n)))
    (hP : ∀ n, Continuous fun s => (P n s).mass)
    (hQc : ∀ n, IsCompact (Distribution.mass '' Q n))
    (hQne : ∀ n, (Q n).Nonempty)
    (hPdrop : ∀ n s, dropLast (P (n+1) s) = P n s)
    (hQdrop : ∀ n ⦃q⦄, q ∈ Q (n+1) → dropLast q ∈ Q n)
    (hPnext : StableNextBlock (fun n => Set.range (P n)))
    (hQnext : StableNextBlock Q)
    (hexclude : ∀ s, ∃ n, 1 ≤ n ∧ P n s ∉ Q n) :
    ∃ k, 1 ≤ k ∧ (∀ s, P k s ∉ Q k) ∧
      ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ (∃ s q, q ∈ Q k ∧ (P k s).totalVariation q = δ) ∧
      (∀ s q, q ∈ Q k → δ ≤ (P k s).totalVariation q) ∧
      ∀ L s q, q ∈ Q L →
        1 - (1 - δ^2) ^ (((L/k : ℕ) : ℝ) / 2) ≤ (P L s).totalVariation q := by
  obtain ⟨k, hk, he⟩ := exists_uniformExclusionHorizon P Q hP hQc hPdrop hQdrop hexclude
  obtain ⟨δ, hδ, hδ1, hatt, hgap⟩ := exists_attainedGap (P k) (Q k) (hP k) (hQc k) (hQne k) he
  refine ⟨k, hk, he, δ, hδ, hδ1, hatt, hgap, fun L s q hq => ?_⟩
  apply prefixBlockAmplification _ _ hδ.le hδ1
  intro j u hp hq'
  obtain ⟨s', hs'⟩ := hPnext L k (P L s) ⟨s, rfl⟩ hk j u hp
  rw [← hs']
  exact hgap s' _ (hQnext L k q hq hk j u hq')

end
end FiniteMemory.Chains
