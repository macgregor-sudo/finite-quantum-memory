module

public import FiniteMemory.Chains.GroupedPrefix
public import FiniteMemory.Chains.ConditionalChain

@[expose] public section

namespace FiniteMemory.Chains

variable {A : Type*} [Fintype A]

private theorem prefixDistribution_cast {N : ℕ} {D : Bonds N}
    (C : PositiveEndChain A D) (hC : C.IsNormalized) {m n : ℕ}
    (e : m = n) (hm : m ≤ N) (w : Word A n) :
    C.prefixDistribution hC m hm (w ∘ Fin.cast e) =
      C.prefixDistribution hC n (e ▸ hm) w := by
  subst n
  rfl

/-- If an LPS of bond dimension at most `d` reproduces a distribution on words, then one with the
same bound reproduces each distribution of the next block given a prefix of positive probability. -/
theorem stableNextBlock_chainComparators {d : ℕ} (hd : 0 < d) :
    StableNextBlock (fun n => chainComparators A n d) := by
  intro L k P hP _ j u hp
  obtain ⟨C, hC, hr⟩ := exists_uniform_normalizedFit P hd hP
  have hEq : C.prefixDistribution hC L le_rfl = P := by
    apply Distribution.ext_mass
    funext w
    exact (C.weight_eq_prefixDistribution hC w).symm.trans (hr w)
  subst P
  let r := j.val*k
  let x : Word A r := blockWordEquiv A j.val k u
  have hrk : r+k ≤ L := by
    change j.val*k+k ≤ L
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right k (Nat.succ_le_of_lt j.isLt)).trans (Nat.div_mul_le_self L k)
  let Rp := C.prefixDistribution hC (r+k) hrk
  let Pp := C.prefixDistribution hC r ((Nat.le_add_right _ _).trans hrk)
  have hden : dropLast (prefixMarginal (L/k)
      (wholeBlocks (C.prefixDistribution hC L le_rfl) k) j.succ) u = Pp x := by
    rw [dropLast_prefix_succ, wholeBlocks_prefix_eq, C.prefixMarginal_prefixDistribution]
    rfl
  have hx : 0 < Pp x := hden ▸ hp
  let N := C.afterPrefix hrk x (Pp x)⁻¹ (inv_nonneg.mpr hx.le)
  have hN : N.IsNormalized := C.afterPrefix_normalized hC hrk x hx
  change ChainFits _ d
  refine ⟨Bonds.uniform k d hd, N, Bonds.maxDim_le.mpr (fun _ => le_rfl), fun v => ?_⟩
  change N.weight v =
    (prefixMarginal (L/k) (wholeBlocks (C.prefixDistribution hC L le_rfl) k)
      j.succ (Fin.snoc u v)) / _
  rw [hden]
  have hnum : prefixMarginal (L/k) (wholeBlocks (C.prefixDistribution hC L le_rfl) k)
        j.succ (Fin.snoc u v) = Rp (joinWords x v) := by
    rw [wholeBlocks_prefix_eq, C.prefixMarginal_prefixDistribution]
    change C.prefixDistribution hC ((j.val+1)*k) _
      (blockWordEquiv A (j.val+1) k (Fin.snoc u v)) = _
    rw [blockWordEquiv_snoc]
    exact prefixDistribution_cast C hC (Nat.succ_mul j.val k) _ _
  rw [hnum]
  exact C.afterPrefix_weight_conditional hC hrk x hx v

section

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S] [Nonempty A]

/-- The class of normalized LPS in CP form of bounded bond dimension admits the uniform
bound on the whole process, given that for every start there is a length at which no such
LPS reproduces the marginal, and that the marginals are closed under conditioning on a block. -/
theorem uniformVariationOf_chainExclusion (P : ∀ n, S → Distribution (Word A n))
    {d : ℕ} (hd : 0 < d) (hP : ∀ n, Continuous fun s => (P n s).mass)
    (hPdrop : ∀ n s, dropLast (P (n+1) s) = P n s)
    (hPnext : StableNextBlock (fun n => Set.range (P n)))
    (hexclude : ∀ s, ∃ n, 1 ≤ n ∧ ¬ ChainFits (P n s).mass d) :
    ∃ k, 1 ≤ k ∧ (∀ s, ¬ ChainFits (P k s).mass d) ∧
      ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ (∃ s q, ChainFits q.mass d ∧ (P k s).totalVariation q = δ) ∧
      (∀ s q, ChainFits q.mass d → δ ≤ (P k s).totalVariation q) ∧
      ∀ L s (q : Distribution (Word A L)), ChainFits q.mass d →
        1 - (1 - δ^2) ^ (((L/k : ℕ) : ℝ) / 2) ≤ (P L s).totalVariation q :=
  uniformVariationOfExclusion P (fun n => chainComparators A n d) hP
    (fun _ => compact_chainComparators hd) (fun _ => nonempty_chainComparators hd)
    hPdrop (fun _ _ h => chainComparators_dropLast h)
    hPnext (stableNextBlock_chainComparators hd) hexclude

end

end FiniteMemory.Chains
