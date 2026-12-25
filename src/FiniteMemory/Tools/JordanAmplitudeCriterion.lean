/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Stationary.Criterion
public import FiniteMemory.Tools.JordanHalfWeightDimension

@[expose] public section

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

open LieAlgebra Module
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} (F : J.Frame J.rank)
  [IsKilling ℂ (ℂ ⊗[ℝ] J.reducedStructureLie)]
  {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] J.reducedStructureLie)} [H.IsCartanSubalgebra]
  (base : (IsKilling.rootSystem H).Base)
  (iota : ∀ a : Fin J.rank → ℝ, (∑ i, a i = 0) → H)
  (hiota : ∀ a ha,
    (iota a ha : ℂ ⊗[ℝ] J.reducedStructureLie) = 1 ⊗ₜ[ℝ] F.diagonalElement a ha)
  (hchamber : ∀ a ha, Antitone a → ∀ j ∈ base.support,
    0 ≤ (((IsKilling.rootSystem H).root j) (iota a ha)).re)
  {A κ : Type*} [Fintype A] [Fintype κ] [DecidableEq κ] {p : WordLaw A}
  (M : LinearModel p E) (hJ : J.IsSimple) (hr : 2 ≤ J.rank)
  (b : Basis κ ℝ E) (hdense : M.DenseWordUnitsIn b J.coneGroup) (hM : M.Minimal)
  (hLetters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ),
    0 < c ∧ g ∈ J.coneGroup ∧ M.letter a = c • g.val)
  (hN : p.Normalized) (hS : p.Stationary)

include hiota hchamber M hJ hr b hdense hM hLetters hN hS

/-- A CP realization of dimension `d` of the normalized stationary process exists precisely
when a half-weight irreducible has dimension at most `d`. -/
theorem finiteRealization_iff_halfWeightAmplitude_le {d : ℕ} :
    Nonempty (CPRealization p d) ↔
      ∃ m ≤ d, Nonempty (HalfWeightAmplitude base iota (by omega) m) := by
  rw [J.finiteRealization_iff_embedding_le M hJ hr b hdense hM hLetters hN hS]
  constructor
  · rintro ⟨m, hm, ⟨j⟩⟩
    obtain ⟨k, hk, hA⟩ := F.exists_halfWeightAmplitude_of_embedding base iota
      (by omega) hiota hchamber hJ j
    exact ⟨k, hk.trans hm, hA⟩
  · rintro ⟨m, hm, ⟨A⟩⟩
    exact ⟨m, hm, A.embedding F hiota hchamber hr hJ⟩

/-- At the least half-weight dimension a CP realization can be chosen both normalized
and stationary. -/
theorem least_finiteRealization_of_least_halfWeightAmplitude {d : ℕ}
    (hmin : IsLeast {m | Nonempty (HalfWeightAmplitude base iota (by omega) m)} d) :
    IsLeast {k : ℕ | Nonempty (CPRealization p k)} d ∧
      ∃ Q : CPRealization p d, Q.Normalized ∧ Q.Stationary :=
  J.least_finiteRealization_of_least_embedding M hJ hr b hdense hM hLetters hN hS
    ((F.isLeast_halfWeightAmplitude_iff_isLeast_faithfulEmbedding base iota
      (by omega) hiota hchamber hr hJ d).mp hmin)

end FiniteMemory.Jordan.EuclideanJordanData.Frame
