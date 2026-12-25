/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Amplitudes.HighestEmbedding
public import FiniteMemory.Jordan.Speciality
public import FiniteMemory.Tools.JordanEmbeddingBlock
public import Mathlib.Data.ENat.Lattice

@[expose] public section

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

open AlbertSequential LieAlgebra Module
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)
  [IsKilling ℂ (ℂ ⊗[ℝ] J.reducedStructureLie)]
  {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] J.reducedStructureLie)} [H.IsCartanSubalgebra]
  (base : (IsKilling.rootSystem H).Base)
  (iota : ∀ a : Fin n → ℝ, (∑ i, a i = 0) → H)
  (hn : 0 < n)

/-- A finite-dimensional irreducible complex representation whose highest weight takes `H_a` to
`a₁`. The complex inner product supplies a carrier and may be arbitrary. -/
structure HalfWeightAmplitude (d : ℕ) where
  carrier : Type
  [normed : NormedAddCommGroup carrier]
  [inner : InnerProductSpace ℂ carrier]
  [finite : FiniteDimensional ℂ carrier]
  dimension : finrank ℂ carrier = d
  action : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ carrier
  firstHighest : HasFirstHighest action base iota hn

variable (hiota : ∀ a ha,
    (iota a ha : ℂ ⊗[ℝ] J.reducedStructureLie) = 1 ⊗ₜ[ℝ] F.diagonalElement a ha)
  (hchamber : ∀ a ha, Antitone a → ∀ j ∈ base.support,
    0 ≤ (((IsKilling.rootSystem H).root j) (iota a ha)).re)

include hiota hchamber

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- An arbitrary Jordan representation (faithful and unital, by Hermitian matrices) of size `d`
supplies a half-weight irreducible of size at most `d`, without a function on words or a CP
realization. -/
theorem exists_halfWeightAmplitude_of_embedding (hJ : J.IsSimple) {d : ℕ}
    (j : FaithfulHermitianJordanEmbedding J.product d) :
    ∃ m ≤ d, Nonempty (HalfWeightAmplitude base iota hn m) := by
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := Nat.eq_zero_of_le_zero h
    subst d
    exact hJ.1 (j.injective (Subsingleton.elim (j.map J.unit) (j.map 0)))
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let : InnerProductSpace ℂ (EuclideanSpace ℂ (Fin d)) := PiLp.innerProductSpace (fun _ => ℂ)
  obtain ⟨W, s, hW, hir, _, hc, _, hp, _⟩ :=
    J.exists_irreducibleAction_of_hermitianEmbedding (V := EuclideanSpace ℂ (Fin d))
      hJ (J.matrixEmbeddingOperator j)
      (J.matrixEmbeddingOperator_preserves j) (J.matrixEmbeddingOperator_unit j)
      (J.matrixEmbeddingOperator_star j)
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
  have hdim : finrank ℂ W ≤ d := by
    simpa using W.finrank_le
  have hhighest : HasFirstHighest s base iota hn :=
    F.firstHighest_of_jordan s base iota hiota hchamber hn hJ hc hp hir
  exact ⟨finrank ℂ W, hdim, ⟨{
    carrier := W
    normed := inferInstance
    inner := inferInstance
    finite := inferInstance
    dimension := rfl
    action := s
    firstHighest := hhighest }⟩⟩

variable {base iota hn} in
set_option backward.isDefEq.respectTransparency false in
/-- The Jordan representation obtained from a half-weight irreducible has exactly its dimension. -/
theorem HalfWeightAmplitude.embedding {d : ℕ} (A : HalfWeightAmplitude base iota hn d)
    (hr : 2 ≤ n) (hJ : J.IsSimple) : Nonempty (FaithfulHermitianJordanEmbedding J.product d) := by
  let : NormedAddCommGroup A.carrier := A.normed
  let : InnerProductSpace ℂ A.carrier := A.inner
  let : FiniteDimensional ℂ A.carrier := A.finite
  exact A.dimension ▸ F.faithfulEmbedding_of_firstHighest A.action base iota hr hJ hiota hchamber
    A.firstHighest

/-- A half-weight irreducible exists precisely when the algebra has a
Jordan representation. -/
theorem exists_halfWeightAmplitude_iff_faithfulEmbedding (hr : 2 ≤ n) (hJ : J.IsSimple) :
    (∃ d, Nonempty (HalfWeightAmplitude base iota hn d)) ↔
      ∃ d, Nonempty (FaithfulHermitianJordanEmbedding J.product d) := by
  constructor
  · rintro ⟨d, ⟨A⟩⟩
    exact ⟨d, A.embedding F hiota hchamber hr hJ⟩
  · rintro ⟨d, ⟨j⟩⟩
    obtain ⟨m, _, hA⟩ := F.exists_halfWeightAmplitude_of_embedding base iota hn hiota hchamber hJ j
    exact ⟨m, hA⟩

theorem exists_halfWeightAmplitude_iff_special (hr : 2 ≤ n) (hJ : J.IsSimple) :
    (∃ d, Nonempty (HalfWeightAmplitude base iota hn d)) ↔ J.product.HasAssociativeJordanEmbedding :=
  (F.exists_halfWeightAmplitude_iff_faithfulEmbedding base iota hn hiota hchamber hr hJ).trans
    (J.product.finiteHermitianEmbedding_iff_associativeJordanEmbedding_native J.associative_inner)

/-- The two least dimensions agree, including the infinite value when neither class exists. -/
theorem inf_halfWeightAmplitude_eq_inf_faithfulEmbedding (hr : 2 ≤ n) (hJ : J.IsSimple) :
    (⨅ (d : ℕ) (_ : Nonempty (HalfWeightAmplitude base iota hn d)), (d : ℕ∞)) =
      ⨅ (d : ℕ) (_ : Nonempty (FaithfulHermitianJordanEmbedding J.product d)), (d : ℕ∞) := by
  apply le_antisymm
  · refine le_iInf fun d => le_iInf fun ⟨j⟩ => ?_
    obtain ⟨m, hm, hA⟩ := F.exists_halfWeightAmplitude_of_embedding base iota hn hiota hchamber hJ j
    exact iInf_le_of_le m (iInf_le_of_le hA (by exact_mod_cast hm))
  · refine le_iInf fun d => le_iInf fun ⟨A⟩ => ?_
    exact iInf_le_of_le d (iInf_le _ (A.embedding F hiota hchamber hr hJ))

set_option maxHeartbeats 650000 in
/-- A finite size minimizes irreducible half-weight dimensions exactly when it minimizes
the sizes of Jordan representations. -/
theorem isLeast_halfWeightAmplitude_iff_isLeast_faithfulEmbedding (hr : 2 ≤ n) (hJ : J.IsSimple) (d : ℕ) :
    IsLeast {m | Nonempty (HalfWeightAmplitude base iota hn m)} d ↔
      IsLeast {m | Nonempty (FaithfulHermitianJordanEmbedding J.product m)} d := by
  constructor
  · intro h
    obtain ⟨A⟩ := h.1
    refine ⟨A.embedding F hiota hchamber hr hJ, ?_⟩
    rintro k ⟨j⟩
    obtain ⟨m, hm, hA⟩ := F.exists_halfWeightAmplitude_of_embedding base iota hn hiota hchamber hJ j
    exact (h.2 hA).trans hm
  · intro h
    obtain ⟨j⟩ := h.1
    obtain ⟨m, hm, ⟨A⟩⟩ := F.exists_halfWeightAmplitude_of_embedding base iota hn hiota hchamber hJ j
    have he : m = d := hm.antisymm (h.2 (A.embedding F hiota hchamber hr hJ))
    refine ⟨he ▸ ⟨A⟩, ?_⟩
    rintro k ⟨B⟩
    exact h.2 (B.embedding F hiota hchamber hr hJ)

end FiniteMemory.Jordan.EuclideanJordanData.Frame
