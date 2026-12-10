module

public import FiniteMemory.Chains.Normalization
public import FiniteMemory.Chains.PrefixChain
public import FiniteMemory.Chains.UniformGap

@[expose] public section

namespace FiniteMemory.Chains

variable {A : Type*} [Fintype A]

theorem PositiveEndChain.prefixMarginal_prefixDistribution {L : ℕ} {D : Bonds L}
    (C : PositiveEndChain A D) (hC : C.IsNormalized) (n : ℕ) (hn : n ≤ L) (j : Fin (n+1)) :
    prefixMarginal n (C.prefixDistribution hC n hn) j =
      C.prefixDistribution hC j.val ((Nat.le_of_lt_succ j.isLt).trans hn) := by
  induction n with
  | zero =>
    have hj : j = Fin.last 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    subst j
    exact prefix_last (C.prefixDistribution hC 0 hn)
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · exact prefix_last (C.prefixDistribution hC (n+1) hn)
    · rw [prefix_castSucc, C.dropLast_prefixDistribution]
      exact ih (Nat.le_of_succ_le hn) j

/-- An LPS in CP form for the whole process yields one for its prefix with the same
bond-dimension bound. -/
theorem chainFits_prefix {N d : ℕ} (P : Distribution (Word A N))
    (h : ChainFits P.mass d) (j : Fin (N+1)) :
    NormalizedFits (prefixMarginal N P j).mass d := by
  obtain ⟨D, C, hD, hC⟩ := h
  obtain ⟨C', hC'n, hC'⟩ := C.exists_normalized_same_bonds P hC
  have he : C'.prefixDistribution hC'n N le_rfl = P := by
    apply Distribution.ext_mass
    funext w
    exact (C'.weight_eq_prefixDistribution hC'n w).symm.trans (hC' w)
  rw [← he, C'.prefixMarginal_prefixDistribution]
  exact C'.truncate_normalizedFits hC'n hD _

/-- The puri-rank of a consistent family is nondecreasing in the observed horizon. -/
theorem leastBond_mono (P : ∀ n, Distribution (Word A n))
    (hP : ∀ n, dropLast (P (n+1)) = P n) {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    leastBond hn (P n).mass (P n).nonnegative ≤
      leastBond (hn.trans hm) (P m).mass (P m).nonnegative := by
  let d := leastBond (hn.trans hm) (P m).mass (P m).nonnegative
  have hfit : ChainFits (P m).mass d := leastBond_fits _ _ _
  let j : Fin (m+1) := ⟨n, Nat.lt_succ_of_le hm⟩
  have hp := chainFits_prefix (P m) hfit j
  rw [prefixMarginal_eq_of_consistent P hP] at hp
  obtain ⟨D, C, hD, _, hC⟩ := hp
  exact leastBond_le_of_fits hn (P n).nonnegative ⟨D, C, hD, hC⟩

end FiniteMemory.Chains
