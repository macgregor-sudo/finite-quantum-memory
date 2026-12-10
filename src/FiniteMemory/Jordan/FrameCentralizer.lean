module

public import FiniteMemory.Jordan.SpectralFrame
public import FiniteMemory.Jordan.NativeRoots

/-! The centralizer of the split traceless elements `H_a` of a Jordan frame consists of
frame-fixed derivations and traceless diagonal multiplication operators. -/

@[expose] public section
noncomputable section

open AlbertSequential Module
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)

local notation "L" => J.product.product

/-- Centrality with respect to every traceless element `H_a`. -/
def CentralizesFrameDiagonal (Z : End ℝ E) : Prop :=
  ∀ (a : Fin n → ℝ), (∑ i, a i = 0) → ⁅(2 : ℝ) • L (F.diagonal a), Z⁆ = 0

theorem centralizesFrameDiagonal_iff {Z : End ℝ E} (hZ : Z ∈ J.reducedStructureLie) :
    F.CentralizesFrameDiagonal Z ↔ ∃ (D : End ℝ E) (a : Fin n → ℝ), J.IsDerivation D ∧
      (∀ i, D (F.atom i) = 0) ∧ (∑ i, a i = 0) ∧ Z = D + L (F.diagonal a) := by
  constructor
  · intro hcen
    obtain ⟨D, x, hD, hx, rfl⟩ := J.mem_reducedStructureLie.mp hZ
    have hunit (y : E) : L y J.unit = y :=
      (J.product.commutative y J.unit).trans (J.product.unit_left y)
    have hanti (y : E) : ⁅L y, D⁆ = -L (D y) := by
      rw [← J.derivation_commutator hD, Ring.lie_def, Ring.lie_def, neg_sub]
    have hcomm_atom_full (i : Fin n) : ⁅L (F.atom i), D + L x⁆ = 0 := by
      have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
      let a (j : Fin n) : ℝ := (if j = i then (n : ℝ) else 0) - 1
      have ha : ∑ j, a j = 0 := by simp [a, Finset.sum_sub_distrib]
      have hdiag : F.diagonal a = (n : ℝ) • F.atom i - J.unit := by
        simp only [diagonal, a, sub_smul, ite_smul, zero_smul, one_smul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, F.sum_eq_unit]
      have h := hcen a ha
      rw [smul_lie, smul_eq_zero] at h
      have hh := h.resolve_left two_ne_zero
      rw [hdiag, map_sub, map_smul, sub_lie, smul_lie] at hh
      have hu : L J.unit = (1 : End ℝ E) := by ext y; exact J.product.unit_left y
      rw [hu, Ring.lie_def (1 : End ℝ E), one_mul, mul_one, sub_self, sub_zero, smul_eq_zero] at hh
      exact hh.resolve_left hn
    have hfixed (i : Fin n) : D (F.atom i) = 0 := by
      have h := hcomm_atom_full i
      rw [lie_add, hanti, Ring.lie_def] at h
      have he := LinearMap.congr_fun h J.unit
      simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sub_apply, mul_apply_eq_comp,
        hunit, J.product.commutative (F.atom i) x, sub_self, add_zero, LinearMap.zero_apply,
        neg_eq_zero] at he
      exact he
    have hcomm_atom (i : Fin n) : ⁅L (F.atom i), L x⁆ = 0 := by
      have h := hcomm_atom_full i
      rwa [lie_add, hanti, hfixed i, map_zero, neg_zero, zero_add] at h
    let a (i : Fin n) : ℝ := J.traceForm (F.atom i) (L x (F.atom i))
    have hdiag (i : Fin n) : L x (F.atom i) = a i • F.atom i := by
      let y := L x (F.atom i)
      have h := hcomm_atom i
      rw [Ring.lie_def] at h
      have he := LinearMap.congr_fun (sub_eq_zero.mp h) (F.atom i)
      change L (F.atom i) y = L x (L (F.atom i) (F.atom i)) at he
      rw [(F.isAtom i).1] at he
      have hu : J.product.quadraticRepresentation (F.atom i) y = y := by
        rw [J.product.quadraticRepresentation_apply, (F.isAtom i).1, he, he]
        module
      exact hu.symm.trans (J.atom_compression (F.isAtom i) y)
    have he : x = F.diagonal a := by
      have h := congrArg (L x) F.sum_eq_unit
      simpa only [map_sum, hunit, hdiag, diagonal] using h.symm
    refine ⟨D, a, hD, hfixed, ?_, congrArg (fun y => D + L y) he⟩
    rwa [he, F.trace_diagonal] at hx
  · rintro ⟨D, a, hD, hfixed, _, rfl⟩ b _
    have hdb : D (F.diagonal b) = 0 := by
      simp only [diagonal, map_sum, map_smul, hfixed, smul_zero, Finset.sum_const_zero]
    have hb : ⁅L (F.diagonal b), D⁆ = -L (D (F.diagonal b)) := by
      rw [← J.derivation_commutator hD, Ring.lie_def, Ring.lie_def, neg_sub]
    rw [smul_lie, lie_add, hb, hdb, map_zero, neg_zero,
      zero_add, Ring.lie_def, (F.commute_diagonal_multiplications b a).eq, sub_self, smul_zero]

end FiniteMemory.Jordan.EuclideanJordanData.Frame

namespace FiniteMemory.Jordan.Native

/-- The standard Albert split Cartan has the claimed centralizer, whose
frame-fixed derivation summand has dimension 28. The sum is unique by
`EuclideanJordanData.reducedStructure_decomposition_unique`. -/
theorem restricted_root_centralizer {Z : End ℝ Glennie.Albert} (hZ : Z ∈ data.reducedStructureLie) :
    standardFrame.CentralizesFrameDiagonal Z ↔
      ∃ (D : data.derivations) (a : Fin 3 → ℝ), D ∈ frameFixedDerivations ∧ (∑ i, a i = 0) ∧
        Z = D.val + data.product.product (standardFrame.diagonal a) := by
  rw [standardFrame.centralizesFrameDiagonal_iff hZ]
  constructor
  · rintro ⟨D, a, hD, hF, ha, h⟩
    exact ⟨⟨D, hD⟩, a, hF, ha, h⟩
  · rintro ⟨D, a, hF, ha, h⟩
    exact ⟨D.val, a, D.property, hF, ha, h⟩

end FiniteMemory.Jordan.Native
