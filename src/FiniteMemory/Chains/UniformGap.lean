module

public import FiniteMemory.Chains.WordMarginals
public import Mathlib.Topology.Order.Compact

@[expose] public section

open scoped BigOperators

namespace FiniteMemory.Chains

namespace Distribution

variable {X : Type*} [Fintype X]

theorem ext_mass {P Q : Distribution X} (h : P.mass = Q.mass) : P = Q := by
  cases P
  cases Q
  congr

theorem eq_of_totalVariation_eq_zero {P Q : Distribution X} (h : P.totalVariation Q = 0) :
    P = Q := by
  have hs : (∑ x, |P x - Q x|) = 0 := by
    unfold totalVariation at h
    linarith
  apply ext_mass
  funext x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => abs_nonneg (P y - Q y))).mp
    hs x (Finset.mem_univ x)
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

theorem totalVariation_le_one (P Q : Distribution X) : P.totalVariation Q ≤ 1 := by
  unfold totalVariation
  apply (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr
  calc
    (∑ x, |P x - Q x|) ≤ ∑ x, (P x + Q x) := by
      apply Finset.sum_le_sum
      intro x _
      have hp := P.nonnegative x
      have hq := Q.nonnegative x
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = 1 * 2 := by simp [Finset.sum_add_distrib, P.sum_mass, Q.sum_mass]; norm_num

end Distribution

section UniformGap

variable {A S : Type*} [Fintype A] [TopologicalSpace S] [CompactSpace S] [Nonempty S]

omit [Nonempty S] in
/-- A continuous compact family with no start fitting every length has a common
finite length at which every start is excluded, provided both families of marginals are consistent
under prefix
marginalization. -/
theorem exists_uniformExclusionHorizon
    (P : ∀ n, S → Distribution (Word A n)) (Q : ∀ n, Set (Distribution (Word A n)))
    (hP : ∀ n, Continuous fun s => (P n s).mass)
    (hQ : ∀ n, IsCompact (Distribution.mass '' Q n))
    (hPdrop : ∀ n s, dropLast (P (n+1) s) = P n s)
    (hQdrop : ∀ n ⦃q⦄, q ∈ Q (n+1) → dropLast q ∈ Q n)
    (hexclude : ∀ s, ∃ n, 1 ≤ n ∧ P n s ∉ Q n) :
    ∃ k, 1 ≤ k ∧ ∀ s, P k s ∉ Q k := by
  let F : ℕ → Set S := fun n => {s | P (n+1) s ∈ Q (n+1)}
  have hF : ∀ n, IsClosed (F n) := by
    intro n
    have hpre : F n = (fun s => (P (n+1) s).mass) ⁻¹' (Distribution.mass '' Q (n+1)) := by
      ext s
      constructor
      · intro hs
        exact ⟨P (n+1) s, hs, rfl⟩
      · rintro ⟨q, hq, he⟩
        change P (n+1) s ∈ Q (n+1)
        simpa only [Distribution.ext_mass he] using hq
    rw [hpre]
    exact (hQ (n+1)).isClosed.preimage (hP (n+1))
  have hanti : Antitone F := by
    apply antitone_nat_of_succ_le
    intro n s hs
    change P (n+2) s ∈ Q (n+2) at hs
    change P (n+1) s ∈ Q (n+1)
    rw [← hPdrop (n+1)]
    exact hQdrop (n+1) hs
  by_contra! h
  have hnonempty : ∀ n, (F n).Nonempty := by
    intro n
    obtain ⟨s, hs⟩ := h (n+1) (Nat.succ_pos n)
    exact ⟨s, hs⟩
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F (fun n => hanti (Nat.le_succ n)) hnonempty (hF 0).isCompact hF
  obtain ⟨n, hn, he⟩ := hexclude s
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact he (Set.mem_iInter.mp hs n)

set_option maxHeartbeats 600000 in
/-- A common length at which a compact class of distributions excludes every start gives a positive
minimum TV gap, attained by a start state and a member of the class. -/
theorem exists_attainedGap {k : ℕ}
    (P : S → Distribution (Word A k)) (Q : Set (Distribution (Word A k)))
    (hP : Continuous fun s => (P s).mass)
    (hQc : IsCompact (Distribution.mass '' Q)) (hQne : Q.Nonempty)
    (hexclude : ∀ s, P s ∉ Q) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ (∃ s q, q ∈ Q ∧ (P s).totalVariation q = δ) ∧
      ∀ s q, q ∈ Q → δ ≤ (P s).totalVariation q := by
  let U : Set (S × (Word A k → ℝ)) := Set.univ ×ˢ (Distribution.mass '' Q)
  let f : S × (Word A k → ℝ) → ℝ := fun x => (∑ w, |P x.1 w - x.2 w|) / 2
  have hU : IsCompact U := isCompact_univ.prod hQc
  have hUn : U.Nonempty := Set.univ_nonempty.prod (hQne.image _)
  have hf : Continuous f :=
    (continuous_finsetSum _ fun w _ =>
      ((continuous_apply w |>.comp (hP.comp continuous_fst)).sub
        ((continuous_apply w).comp continuous_snd)).abs).div_const 2
  obtain ⟨x, hx, hmin⟩ := hU.exists_isMinOn hUn hf.continuousOn
  obtain ⟨q, hq, he⟩ := hx.2
  have hδ : 0 < (P x.1).totalVariation q := by
    apply lt_of_le_of_ne (Distribution.totalVariation_nonneg _ _)
    intro hz
    have he := Distribution.eq_of_totalVariation_eq_zero hz.symm
    exact hexclude x.1 (he.symm ▸ hq)
  refine ⟨(P x.1).totalVariation q, hδ, (P x.1).totalVariation_le_one q, ⟨x.1, q, hq, rfl⟩, ?_⟩
  intro s' q' hq'
  have hm : (s', q'.mass) ∈ U := ⟨Set.mem_univ _, q', hq', rfl⟩
  have hfx : f x = (P x.1).totalVariation q := by
    unfold f Distribution.totalVariation
    rw [← he]
  exact hfx ▸ hmin hm

end UniformGap
end FiniteMemory.Chains
