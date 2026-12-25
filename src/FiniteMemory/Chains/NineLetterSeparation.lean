module

public import FiniteMemory.Amplitudes.AlbertExclusion
public import FiniteMemory.Chains.TracialRecovery
public import FiniteMemory.Chains.ChainPurification
public import FiniteMemory.Chains.Periodic

@[expose] public section
noncomputable section

open Filter Topology

namespace FiniteMemory.Chains

open AlbertSequential FiniteMemory.Albert

/-- The joint random-setting marginal from any start state. -/
def nineLetterDistributionFrom (ρ : AlbertDensity) (L : ℕ) : Distribution (Word NineLetter L) :=
  albertDistribution nineLetterMap (fun a _ hx => nineLetterMap_positive a hx) nineLetterMap_trace_sum L ρ

def nineLetterDistribution (L : ℕ) : Distribution (Word NineLetter L) :=
  WordLaw.distributionAt nineLetterLaw nineLetterLaw_normalized L

theorem nineLetterDistribution_tracial (L : ℕ) :
    nineLetterDistributionFrom ⟨tracialStart, tracialStart_density⟩ L = nineLetterDistribution L := by
  apply Distribution.ext_mass
  funext w
  rfl

/-- From every start, some marginal has no LPS in CP form with bond dimensions at most `d`. -/
theorem nineLetter_exists_nonfitting_horizon_from {d : ℕ} (hd : 0 < d) (ρ : AlbertDensity) :
    ∃ L, 1 ≤ L ∧ ¬ ChainFits (nineLetterDistributionFrom ρ L).mass d := by
  by_contra! h
  apply nineLetter_no_stationaryStream d
  apply nineLetter_tracial_stream_of_fits hd ρ
  exact h

theorem nineLetter_no_chain_of_ge {d k L : ℕ} (ρ : AlbertDensity) (hkL : k ≤ L)
    (hk : ¬ ChainFits (nineLetterDistributionFrom ρ k).mass d) :
    ¬ ChainFits (nineLetterDistributionFrom ρ L).mass d := by
  intro h
  let j : Fin (L+1) := ⟨k, Nat.lt_succ_of_le hkL⟩
  have hp := chainFits_prefix (nineLetterDistributionFrom ρ L) h j
  rw [prefixMarginal_eq_of_consistent (nineLetterDistributionFrom ρ)
    (fun n => albertDistribution_dropLast _ _ _ n ρ)] at hp
  obtain ⟨D, C, hD, _, hC⟩ := hp
  exact hk ⟨D, C, hD, hC⟩

private theorem chainFits_weaken {A : Type*} {L d e : ℕ} {p : Word A L → ℝ}
    (h : ChainFits p d) (hde : d ≤ e) : ChainFits p e := by
  obtain ⟨D, C, hD, hC⟩ := h
  exact ⟨D, C, hD.trans hde, hC⟩

/-- For every `d` and every start, from some length on no LPS in CP form or Kraus form with bond
dimension at most `d` reproduces the marginal, nor does a periodic one, for which the length for
`d²` is used. -/
theorem nineLetter_eventually_no_chain_or_lps {d : ℕ} (hd : 0 < d) (ρ : AlbertDensity) :
    ∃ k, 1 ≤ k ∧ ∀ L, k ≤ L →
      ¬ ChainFits (nineLetterDistributionFrom ρ L).mass d ∧
      (∀ (D : Bonds L) (O : OpenLPS NineLetter D), D.maxDim ≤ d →
        ¬ O.Reproduces (nineLetterDistributionFrom ρ L).mass) ∧
      (∀ (D : Bonds L) (P : PeriodicLPS NineLetter D), D.maxDim ≤ d →
        ¬ P.Reproduces (nineLetterDistributionFrom ρ L).mass) := by
  obtain ⟨k, hk, h⟩ := nineLetter_exists_nonfitting_horizon_from (pow_pos hd 2) ρ
  refine ⟨k, hk, fun L hL => ?_⟩
  have hx := nineLetter_no_chain_of_ge ρ hL h
  have hdsq : d ≤ d^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hd
  refine ⟨fun hD => hx (chainFits_weaken hD hdsq), fun D O hD hO => ?_, fun _ P hD hP => ?_⟩
  · exact hx (chainFits_weaken ⟨D, O.toPositiveEndChain, hD, O.toPositiveEndChain_reproduces hO⟩ hdsq)
  · exact hx (P.chainFits_sq hD hP)

/-- The puri-rank of the nine-letter process from any state
tends to infinity along the positive lengths. -/
theorem nineLetter_leastBond_tendsto_from (ρ : AlbertDensity) :
    Tendsto (fun n : ℕ => leastBond (L := n+1) (Nat.succ_pos n)
      (nineLetterDistributionFrom ρ (n+1)).mass (nineLetterDistributionFrom ρ (n+1)).nonnegative)
      atTop atTop := by
  apply tendsto_atTop.2
  intro d
  obtain ⟨k, _, hk⟩ := nineLetter_exists_nonfitting_horizon_from (Nat.succ_pos d) ρ
  refine (eventually_ge_atTop k).mono fun n hn => ?_
  have hex := nineLetter_no_chain_of_ge ρ (hn.trans (Nat.le_succ n)) hk
  by_contra! h
  apply hex
  have hf := leastBond_fits (L := n+1) (Nat.succ_pos n)
    (nineLetterDistributionFrom ρ (n+1)).mass (nineLetterDistributionFrom ρ (n+1)).nonnegative
  exact chainFits_weaken hf ((Nat.le_of_lt h).trans (Nat.le_succ d))

theorem nineLetter_leastBond_tendsto :
    Tendsto (fun n : ℕ => leastBond (L := n+1) (Nat.succ_pos n)
      (nineLetterDistribution (n+1)).mass (nineLetterDistribution (n+1)).nonnegative) atTop atTop := by
  have h := nineLetter_leastBond_tendsto_from ⟨tracialStart, tracialStart_density⟩
  simpa only [nineLetterDistribution_tracial] using h

/-- The exact uniform total-variation bound on the concrete process. The block
length and its positive attained gap work for every state and every length. -/
theorem nineLetter_uniform_variation {d : ℕ} (hd : 0 < d) :
    ∃ k, 1 ≤ k ∧ (∀ ρ, ¬ ChainFits (nineLetterDistributionFrom ρ k).mass d) ∧
      ∃ δ, 0 < δ ∧ δ ≤ 1 ∧
      (∃ ρ q, ChainFits q.mass d ∧ (nineLetterDistributionFrom ρ k).totalVariation q = δ) ∧
      (∀ ρ q, ChainFits q.mass d → δ ≤ (nineLetterDistributionFrom ρ k).totalVariation q) ∧
      ∀ L ρ (q : Distribution (Word NineLetter L)), ChainFits q.mass d →
        1 - (1 - δ^2) ^ (((L/k : ℕ) : ℝ) / 2) ≤ (nineLetterDistributionFrom ρ L).totalVariation q :=
  uniformAlbertVariationOf_chainExclusion nineLetterMap (fun a _ hx => nineLetterMap_positive a hx)
    nineLetterMap_trace_sum continuous_nineLetterMap hd (nineLetter_exists_nonfitting_horizon_from hd)

/-- With a fixed bond-dimension bound, total variation tends to one even when the LPS and
start state are chosen separately at each length. -/
theorem nineLetter_variation_tendsto_one {d : ℕ} (hd : 0 < d)
    (ρ : ℕ → AlbertDensity) (q : ∀ L, Distribution (Word NineLetter L))
    (hq : ∀ L, ChainFits (q L).mass d) :
    Tendsto (fun L => (nineLetterDistributionFrom (ρ L) L).totalVariation (q L)) atTop (𝓝 1) := by
  obtain ⟨k, hk, _, δ, hδ, hδ1, _, _, h⟩ := nineLetter_uniform_variation hd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (blockLowerBound_tendsto_one hk hδ hδ1)
    tendsto_const_nhds (fun L => h L (ρ L) (q L) (hq L))
    (fun L => (nineLetterDistributionFrom (ρ L) L).totalVariation_le_one (q L))

end FiniteMemory.Chains
