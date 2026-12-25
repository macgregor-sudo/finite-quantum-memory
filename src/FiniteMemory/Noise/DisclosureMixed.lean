module

public import FiniteMemory.Noise.DisclosureFixed
public import FiniteMemory.Chains.GeneralMenuSeparation

@[expose] public section

open scoped BigOperators
open Filter

namespace FiniteMemory.Noise

open Chains Albert AlbertSequential

variable {m n : ℕ} (hm : 0 < m) (F : Fin m → UnsharpSetting) (G : Fin n → IdealSetting)
    (hGen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2))
    (γ : Fin m → ℝ) (θ : Fin n → ℝ) (hγ : ∀ j, 0 < γ j) (hθ : ∀ j, 0 < θ j)
    (hSum : (∑ j, γ j) + (∑ j, θ j) = 1)
    {O : Type*} [Fintype O]

local notation "M₀" => mixedRecordedAlbertLetterSystem F G γ θ hγ hθ hSum

include hm hGen in
/-- Arbitrarily small positive sitewise recording rates preserve divergence for the full set of
settings. -/
theorem mixedMenu_disclosure_leastBond_tendsto (ρ : AlbertDensity) (outcome : MixedMenuLetter F G → O)
    (q : ℕ → ℝ) (hq : ∀ t, 0 < q t) (h₁ : ∀ t, q t ≤ 1) :
    Tendsto (fun L : ℕ =>
      let P := disclose outcome ((M₀).distribution ρ (L+1)) (fun t => q t.val)
        (fun t => (hq t.val).le) (fun t => h₁ t.val)
      leastBond (Nat.succ_pos L) P.mass P.nonnegative) atTop atTop :=
  disclose_leastBond_tendsto outcome ((M₀).distribution ρ) (fun _ t => q t.val)
    (fun _ t => (hq t.val).le) (fun _ t => h₁ t.val) (fun _ t => hq t.val)
    (mixedMenu_leastBond_tendsto hm F G hGen γ θ hγ hθ hSum ρ)

include hm hGen in
/-- At a constant positive recording rate, the process of the set of unsharp and ideal
settings together has no finite CP realization. -/
theorem mixedMenu_disclosure_noFixedCP (ρ : AlbertDensity) (outcome : MixedMenuLetter F G → O)
    (q : ℝ) (hq : 0 < q) (h₁ : q ≤ 1) :
    ∀ d, ¬ Nonempty (CPRealization
      (constantDisclosureLaw (M₀).letter (M₀).positive ρ outcome q hq.le h₁) d) :=
  constantDisclosureLaw_noFixedCP (M₀).letter (M₀).positive (M₀).trace_sum ρ outcome q hq h₁
    (mixedMenu_leastBond_tendsto hm F G hGen γ θ hγ hθ hSum ρ)

end FiniteMemory.Noise
