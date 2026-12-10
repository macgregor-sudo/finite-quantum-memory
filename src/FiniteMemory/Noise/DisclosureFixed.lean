module

public import FiniteMemory.Noise.DisclosureNative

@[expose] public section

open scoped BigOperators

namespace FiniteMemory.Noise

open Chains AlbertSequential AlbertSequential.NativeAnalysis

variable {A O : Type*} {L : ℕ}

theorem nativePositive_sum {I : Type*} (s : Finset I) (x : I → Albert)
    (h : ∀ i ∈ s, IsPositive (x i)) : IsPositive (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPositive_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPositive_add _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The homogeneous letter maps obtained by choosing one fixed recording rate. -/
noncomputable def constantDisclosureLetter [Fintype A] (T : A → Module.End ℝ Albert)
    (f : A → O) (q : ℝ) : DisclosureAlphabet A O → Module.End ℝ Albert :=
  albertDisclosureLetter T f (fun _ : Fin 1 => q) 0

theorem constantDisclosureLetter_positive [Fintype A] (T : A → Module.End ℝ Albert)
    (hT : ∀ a x, IsPositive x → IsPositive (T a x))
    (f : A → O) (q : ℝ) (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    ∀ b x, IsPositive x → IsPositive (constantDisclosureLetter T f q b x) := by
  intro b x hx
  unfold constantDisclosureLetter albertDisclosureLetter
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  exact nativePositive_sum _ _ fun a _ => isPositive_smul _ _
    (disclosureKernel_nonnegative f (fun _ : Fin 1 => q) (fun _ => h₀) (fun _ => h₁) 0 a b)
    (hT a x hx)

/-- The homogeneous function on words at a fixed recording rate. -/
noncomputable def constantDisclosureLaw [Fintype A] (T : A → Module.End ℝ Albert)
    (hT : ∀ a x, IsPositive x → IsPositive (T a x))
    (ρ : AlbertDensity) (f : A → O) (q : ℝ) (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    WordLaw (DisclosureAlphabet A O) :=
  Albert.lawFromPositiveLetters (constantDisclosureLetter T f q)
    (constantDisclosureLetter_positive T hT f q h₀ h₁) ρ.val ρ.property

theorem constantDisclosureLaw_apply [Fintype A] [Fintype O] (T : A → Module.End ℝ Albert)
    (hT : ∀ a x, IsPositive x → IsPositive (T a x))
    (htrace : ∀ x, ∑ a, albertTrace (T a x) = albertTrace x)
    (ρ : AlbertDensity) (f : A → O) (q : ℝ) (h₀ : 0 ≤ q) (h₁ : q ≤ 1)
    (w : Word (DisclosureAlphabet A O) L) :
    constantDisclosureLaw T hT ρ f q h₀ h₁ (List.ofFn w) =
      (disclose f (albertDistribution T hT htrace L ρ) (fun _ => q)
        (fun _ => h₀) (fun _ => h₁)).mass w := by
  rw [albertDisclosure_mass]
  change Jordan.Native.nativeTrace (wordMap (constantDisclosureLetter T f q) (List.ofFn w) ρ.val) =
    Jordan.Native.nativeTrace (runLinearWord (V := fun _ => Albert) ρ.val
      (fun _ => constantDisclosureLetter T f q) L le_rfl w)
  rw [runLinearWord_constant]

/-- Any finite CP realization would bound all the original puri-ranks. -/
theorem constantDisclosureLaw_noFixedCP [Fintype A] [Fintype O] (T : A → Module.End ℝ Albert)
    (hT : ∀ a x, IsPositive x → IsPositive (T a x))
    (htrace : ∀ x, ∑ a, albertTrace (T a x) = albertTrace x)
    (ρ : AlbertDensity) (f : A → O) (q : ℝ) (hq : 0 < q) (h₁ : q ≤ 1)
    (hdiv : Filter.Tendsto (fun n : ℕ =>
      leastBond (Nat.succ_pos n) (albertDistribution T hT htrace (n + 1) ρ).mass
        (albertDistribution T hT htrace (n + 1) ρ).nonnegative)
      Filter.atTop Filter.atTop) :
    ∀ d, ¬ Nonempty (CPRealization (constantDisclosureLaw T hT ρ f q hq.le h₁) d) := by
  intro d ⟨C⟩
  have hle (n : ℕ) :
      leastBond (Nat.succ_pos n) (albertDistribution T hT htrace (n + 1) ρ).mass
        (albertDistribution T hT htrace (n + 1) ρ).nonnegative ≤ d := by
    have hc := fixedRealization_chainFits C (n + 1)
    simp only [constantDisclosureLaw_apply T hT htrace] at hc
    exact leastBond_le_of_fits (Nat.succ_pos n) _
      (chainFits_of_disclose f _ (fun _ => q) (fun _ => hq.le) (fun _ => h₁) (fun _ => hq) hc)
  have he := (Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hdiv) (d+1)))
  obtain ⟨N,hN⟩ := he
  have hh := hN N le_rfl
  have hNle := hle N
  omega

/-- For one outcome k, sum the original maps with that outcome. -/
noncomputable def albertOutcomeLetter [Fintype A] (T : A → Module.End ℝ Albert)
    (f : A → O) (o : O) : Module.End ℝ Albert :=
  ∑ a, relabelKernel (L := 1) f 0 a o • T a

theorem relabel_albert_mass [Fintype A] [Fintype O] (T : A → Module.End ℝ Albert)
    (hT : ∀ a x, IsPositive x → IsPositive (T a x))
    (htrace : ∀ x, ∑ a, albertTrace (T a x) = albertTrace x)
    (ρ : AlbertDensity) (f : A → O) (w : Word O L) :
    (relabel f (albertDistribution T hT htrace L ρ)).mass w =
      Jordan.Native.nativeTrace (wordMap (albertOutcomeLetter T f) (List.ofFn w) ρ.val) := by
  rw [← runLinearWord_constant (L := L) _ _ L le_rfl]
  unfold albertOutcomeLetter
  have hs : (fun (_ : Fin L) o => ∑ a, relabelKernel (L := 1) f 0 a o • T a) =
      (fun t o => ∑ a, relabelKernel (L := L) f t a o • T a) := rfl
  rw [hs, runLinearWord_mix, map_sum]
  change (∑ u, wordKernel (relabelKernel f) u w *
    Jordan.Native.nativeTrace (wordMap T (List.ofFn u) ρ.val)) = _
  apply Finset.sum_congr rfl
  intro u _
  rw [map_smul, runLinearWord_constant]
  rfl

end FiniteMemory.Noise
