module

public import FiniteMemory.Jordan.EIVWhiteRoots
public import FiniteMemory.Jordan.AbsoluteRootSurjection

/-! The two white absolute simple roots restrict, in some order, to the two
simple roots of the Albert split plane. The split plane is the span of the `H_a`; absolute roots
are those of the complexified Lie algebra, not the restricted ones. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Jordan.Native

open LieAlgebra Module
open scoped BigOperators TensorProduct

private theorem two_term_positive_root {I R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing I R M N} (b : P.Base) (ℓ : M →+ ℝ) {p q : I}
    (hp : p ∈ b.support) (hq : q ∈ b.support) (hpq : p ≠ q)
    (h₁ : 0 ≤ ℓ (P.root p)) (h₂ : 0 ≤ ℓ (P.root q))
    (hblack : ∀ i ∈ b.support, i ≠ p → i ≠ q → ℓ (P.root i) = 0)
    (i : I) (hi : 0 < ℓ (P.root i)) :
    ∃ m n : ℕ, m • ℓ (P.root p) + n • ℓ (P.root q) = ℓ (P.root i) := by
  classical
  obtain ⟨f, _, he⟩ := b.exists_root_eq_sum_nat_or_neg i
  have hs : ∑ j ∈ b.support, f j • ℓ (P.root j) =
      f p • ℓ (P.root p) + f q • ℓ (P.root q) := by
    rw [← Finset.sum_pair hpq (f := fun j => f j • ℓ (P.root j))]
    apply Eq.symm
    have hsub : ({p, q} : Finset I) ⊆ b.support := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hp
      · rwa [Finset.mem_singleton.mp hj]
    apply Finset.sum_subset hsub
    intro j hj hj'
    have hn : j ≠ p ∧ j ≠ q := by simpa using hj'
    rw [hblack j hj hn.1 hn.2, smul_zero]
  have hnn : 0 ≤ f p • ℓ (P.root p) + f q • ℓ (P.root q) :=
    add_nonneg (nsmul_nonneg h₁ _) (nsmul_nonneg h₂ _)
  rcases he with he | he
  · exact ⟨f p, f q, by simpa only [map_sum, map_nsmul, hs] using (congrArg ℓ he).symm⟩
  · have hf := congrArg ℓ he
    simp only [map_neg, map_sum, map_nsmul, hs] at hf
    linarith

local notation "𝔤C" => ℂ ⊗[ℝ] data.reducedStructureLie
local notation "α" => EuclideanJordanData.Frame.differenceWeight (0 : Fin 3) 1
local notation "γ" => EuclideanJordanData.Frame.differenceWeight (1 : Fin 3) 2

local instance : IsKilling ℂ 𝔤C := by
  let : HasTrivialRadical ℝ data.reducedStructureLie := hasTrivialRadical_reducedStructureLie
  exact (TauCeti.isKilling_baseChange_iff ℝ ℂ data.reducedStructureLie).mpr inferInstance

set_option maxHeartbeats 1000000 in
theorem two_white_absolute_restrictions {H : LieSubalgebra ℂ 𝔤C} [H.IsCartanSubalgebra]
    (ι : SplitDiagonal 3 → H) (hι : ∀ a, (ι a : 𝔤C) = 1 ⊗ₜ[ℝ] standardFrame.diagonalLieMap a)
    (b : (IsKilling.rootSystem H).Base) {p q : H.root}
    (hp : p ∈ b.support) (hq : q ∈ b.support) (hpq : p ≠ q)
    (hp₀ : 0 < ((p : H → ℂ) (ι separatingDiagonal)).re)
    (hq₀ : 0 < ((q : H → ℂ) (ι separatingDiagonal)).re)
    (hblack : ∀ i ∈ b.support, i ≠ p → i ≠ q → (i : H → ℂ) (ι separatingDiagonal) = 0) :
    ((∀ a, (p : H → ℂ) (ι a) = (α a : ℂ)) ∧ (∀ a, (q : H → ℂ) (ι a) = (γ a : ℂ))) ∨
    ((∀ a, (p : H → ℂ) (ι a) = (γ a : ℂ)) ∧ (∀ a, (q : H → ℂ) (ι a) = (α a : ℂ))) := by
  let ℓ : (H →ₗ[ℂ] ℂ) →+ ℝ :=
    { toFun := fun f => (f (ι separatingDiagonal)).re
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨s, hs⟩ := complexAbsoluteRoot_restricts ι hι p
  obtain ⟨t, ht⟩ := complexAbsoluteRoot_restricts ι hι q
  have es : ℓ ((IsKilling.rootSystem H).root p) = restrictedRootFamilyWeight s separatingDiagonal :=
    congrArg Complex.re (hs _)
  have et : ℓ ((IsKilling.rootSystem H).root q) = restrictedRootFamilyWeight t separatingDiagonal :=
    congrArg Complex.re (ht _)
  obtain ⟨r₂, hr₂⟩ := exists_complexAbsoluteRoot_restricting ι hι ⟨(0, 1), by decide⟩
  obtain ⟨r₅, hr₅⟩ := exists_complexAbsoluteRoot_restricting ι hι ⟨(1, 2), by decide⟩
  have expand (z : ℕ) (hz : 0 < z) (h : ∃ r : H.root, (r : H → ℂ) (ι separatingDiagonal) = z) :
      ∃ m n : ℕ, m • restrictedRootFamilyWeight s separatingDiagonal +
        n • restrictedRootFamilyWeight t separatingDiagonal = z := by
    obtain ⟨r, hr⟩ := h
    have er : ℓ ((IsKilling.rootSystem H).root r) = z := by simpa [ℓ] using congrArg Complex.re hr
    rw [← es, ← et, ← er]
    apply two_term_positive_root b ℓ hp hq hpq hp₀.le hq₀.le
    · exact fun j hj hjp hjq => congrArg Complex.re (hblack j hj hjp hjq)
    · rw [er]; exact_mod_cast hz
  have e₂ : (r₂ : H → ℂ) (ι separatingDiagonal) = (2 : ℂ) :=
    (hr₂ _).trans (by rw [separatingWeight_eq_intCast]; norm_num [separatingWeightInt, separatingValues])
  have e₅ : (r₅ : H → ℂ) (ι separatingDiagonal) = (5 : ℂ) :=
    (hr₅ _).trans (by rw [separatingWeight_eq_intCast]; norm_num [separatingWeightInt, separatingValues])
  have gen₂ := expand 2 (by decide) ⟨r₂, by simpa using e₂⟩
  have gen₅ := expand 5 (by decide) ⟨r₅, by simpa using e₅⟩
  have he := two_positive_generators_at_separator separatingDiagonal separatingDiagonal_strictAnti
    (u := restrictedRootFamilyWeight s) (v := restrictedRootFamilyWeight t)
    ⟨(restrictedWeightSpace_ne_bot_iff _).mpr ⟨s, rfl⟩, es ▸ hp₀⟩
    ⟨(restrictedWeightSpace_ne_bot_iff _).mpr ⟨t, rfl⟩, et ▸ hq₀⟩
    (by simpa using gen₂) (by simpa using gen₅)
  rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact Or.inl ⟨by simpa [hu] using hs, by simpa [hv] using ht⟩
  · exact Or.inr ⟨by simpa [hu] using hs, by simpa [hv] using ht⟩

end FiniteMemory.Jordan.Native
