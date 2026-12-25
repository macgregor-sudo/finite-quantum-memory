module

public import FiniteMemory.Noise.DisclosureFixed
public import FiniteMemory.Chains.NineLetterSeparation

@[expose] public section

open scoped BigOperators Topology

namespace FiniteMemory.Noise

open Chains Albert

variable {O : Type*} [Fintype O]

/-- Partial recording of the nine-letter process from any state. -/
theorem nineLetter_disclosure_leastBond_tendsto (ρ : AlbertDensity) (f : NineLetter → O)
    (q : ∀ n, Fin n → ℝ) (h₀ : ∀ n t, 0 ≤ q n t) (h₁ : ∀ n t, q n t ≤ 1)
    (hq : ∀ n t, 0 < q n t) :
    Filter.Tendsto (fun n : ℕ => leastBond (Nat.succ_pos n)
      (disclose f (nineLetterDistributionFrom ρ (n + 1)) (q (n + 1)) (h₀ (n + 1)) (h₁ (n + 1))).mass
      (disclose f (nineLetterDistributionFrom ρ (n + 1)) (q (n + 1)) (h₀ (n + 1)) (h₁ (n + 1))).nonnegative)
      Filter.atTop Filter.atTop :=
  disclose_leastBond_tendsto f (nineLetterDistributionFrom ρ) q h₀ h₁ hq
    (nineLetter_leastBond_tendsto_from ρ)

/-- For a positive fixed rate, no finite CP realization reproduces the nine-letter process in which
the full letter is recorded at that rate and otherwise only its image under `f`. -/
theorem nineLetter_disclosure_noFixedCP (ρ : AlbertDensity) (f : NineLetter → O)
    (q : ℝ) (hq : 0 < q) (h₁ : q ≤ 1) :
    ∀ d, ¬ Nonempty (CPRealization (constantDisclosureLaw nineLetterMap
      (fun a _ hx => nineLetterMap_positive a hx) ρ f q hq.le h₁) d) :=
  constantDisclosureLaw_noFixedCP nineLetterMap
    (fun a _ hx => nineLetterMap_positive a hx) nineLetterMap_trace_sum ρ f q hq h₁
    (nineLetter_leastBond_tendsto_from ρ)

end FiniteMemory.Noise
