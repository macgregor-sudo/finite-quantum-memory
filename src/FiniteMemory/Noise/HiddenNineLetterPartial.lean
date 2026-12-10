module

public import FiniteMemory.Noise.HiddenNineLetter

/-! # Partial recording of the settings of the nine-letter process

At site `t < L` the setting is recorded with probability `β t`, giving the letter
`Sum.inl (s, o)`. Otherwise the letter is `Sum.inr o`. The choices are independent across
sites, as in `disclose Prod.snd` with schedule `β`. At `β = 0` the process is supported on
words without setting labels and equals the outcome marginal in `nineLetter_erased_classical`.
Its total variation from the partially recorded process is `1 - ∏ (1 - β t)`, bounded above
by `∑ β t`. With positive recording probability at every site the puri-rank remains
unbounded by `nineLetter_disclosure_leastBond_tendsto` with `f = Prod.snd`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace FiniteMemory.Noise

open Chains FiniteMemory.Albert

/-- Weierstrass product inequality on a finite index set. -/
theorem one_sub_prod_one_sub_le_sum {ι : Type*} (s : Finset ι) (β : ι → ℝ)
    (h₀ : ∀ t, 0 ≤ β t) (h₁ : ∀ t, β t ≤ 1) :
    1 - ∏ t ∈ s, (1 - β t) ≤ ∑ t ∈ s, β t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hP0 : 0 ≤ ∏ t ∈ s, (1 - β t) := Finset.prod_nonneg fun t _ => sub_nonneg.mpr (h₁ t)
    have hP1 : ∏ t ∈ s, (1 - β t) ≤ 1 :=
      Finset.prod_le_one₀ (fun t _ => sub_nonneg.mpr (h₁ t)) (fun t _ => sub_le_self _ (h₀ t))
    nlinarith [h₀ a, h₁ a]

/-- With no settings recorded, the probabilities on words without setting labels equal
those of the outcome marginal. -/
theorem disclose_zero_hidden_eq_relabel {A B : Type*} [Fintype A] [Fintype B] {L : ℕ}
    (f : A → B) (P : Distribution (Word A L)) (v : Word B L) :
    (disclose f P (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)).mass (Sum.inr ∘ v) =
      (relabel f P).mass v := by
  classical
  change (∑ u, wordKernel (disclosureKernel f (fun _ => 0)) u (Sum.inr ∘ v) * P.mass u) =
    ∑ u, wordKernel (relabelKernel f) u v * P.mass u
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  unfold wordKernel
  apply Finset.prod_congr rfl
  intro t _
  simp [relabelKernel]

/-- At any state and horizon `L`, with independent recording probabilities
`β t ∈ [0,1]`, total variation from the process with no settings recorded is
`1 - ∏ (1 - β t)`, at most `∑ β t`. The latter process is supported on words without
setting labels, where it equals the outcome marginal. -/
theorem nineLetter_partialErasure_totalVariation (ρ : AlbertDensity) (L : ℕ) (β : Fin L → ℝ)
    (h₀ : ∀ t, 0 ≤ β t) (h₁ : ∀ t, β t ≤ 1) :
    (∀ w, ¬ FullyHidden w →
        (disclose Prod.snd (nineLetterDistributionFrom ρ L) (fun _ => 0) (fun _ => le_rfl)
          (fun _ => zero_le_one)).mass w = 0) ∧
      (∀ v : Word (Fin 3) L,
        (disclose Prod.snd (nineLetterDistributionFrom ρ L) (fun _ => 0) (fun _ => le_rfl)
          (fun _ => zero_le_one)).mass (Sum.inr ∘ v) =
          (relabel Prod.snd (nineLetterDistributionFrom ρ L)).mass v) ∧
      (disclose Prod.snd (nineLetterDistributionFrom ρ L) β h₀ h₁).totalVariation
          (disclose Prod.snd (nineLetterDistributionFrom ρ L) (fun _ => 0) (fun _ => le_rfl)
            (fun _ => zero_le_one)) = 1 - ∏ t, (1 - β t) ∧
      1 - ∏ t, (1 - β t) ≤ ∑ t, β t :=
  ⟨fun w hw => disclose_zero_of_tag Prod.snd _ w hw,
    fun v => disclose_zero_hidden_eq_relabel Prod.snd _ v,
    disclose_totalVariation Prod.snd _ β h₀ h₁,
    one_sub_prod_one_sub_le_sum Finset.univ β h₀ h₁⟩

end FiniteMemory.Noise
