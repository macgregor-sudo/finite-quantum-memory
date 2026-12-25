module

public import FiniteMemory.Jordan.StructureLie

/-! Restricted-root actions on the frame and the normalized split `sl₂` triple. -/

@[expose] public section
noncomputable section

open AlbertSequential Module
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)

local notation "L" => J.product.product

theorem raise_from_source_slot {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {z y : E} (hz : z ∈ F.slot i j) (hy : y ∈ F.slot j k) :
    F.raise i j z y = (2 : ℝ) • L z y ∧ L z y ∈ F.slot i k := by
  have hzy := F.product_shared_slot hij hik hjk hz hy
  refine ⟨?_, hzy⟩
  have hA : L (F.difference i j) y = (-1 / 2 : ℝ) • y := by
    rw [difference, map_sub, LinearMap.sub_apply, F.mul_atom_slot_other hy hij hik,
      F.mul_atom_slot_left hy]
    module
  have hB : L (F.difference i j) (L z y) = (1 / 2 : ℝ) • L z y := by
    rw [difference, map_sub, LinearMap.sub_apply, F.mul_atom_slot_left hzy,
      F.mul_atom_slot_other hzy hij.symm hjk, sub_zero]
  rw [raise, LinearMap.add_apply, F.slotDerivation_apply, hA, hB, map_smul]
  module

theorem raise_from_target_slot {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {z y : E} (hz : z ∈ F.slot i j) (hy : y ∈ F.slot i k) :
    F.raise i j z y = 0 := by
  have hzy : L z y ∈ F.slot j k :=
    F.product_shared_slot hij.symm hjk hik (F.slot_comm i j ▸ hz) hy
  have hA : L (F.difference i j) y = (1 / 2 : ℝ) • y := by
    rw [difference, map_sub, LinearMap.sub_apply, F.mul_atom_slot_left hy,
      F.mul_atom_slot_other hy hij.symm hjk, sub_zero]
  have hB : L (F.difference i j) (L z y) = (-1 / 2 : ℝ) • L z y := by
    rw [difference, map_sub, LinearMap.sub_apply, F.mul_atom_slot_other hzy hij hik,
      F.mul_atom_slot_left hzy]
    module
  rw [raise, LinearMap.add_apply, F.slotDerivation_apply, hA, hB, map_smul]
  module

theorem slotDerivation_reverse (i j : Fin n) (z : E) :
    F.slotDerivation j i z = -F.slotDerivation i j z := by
  ext x
  simp only [slotDerivation_apply, difference, map_sub, LinearMap.sub_apply, LinearMap.neg_apply]
  abel

theorem raise_reverse (i j : Fin n) (z : E) :
    F.raise j i z = L z - F.slotDerivation i j z := by
  rw [raise, F.slotDerivation_reverse i j z, sub_eq_add_neg]

theorem slotDerivation_diagonal (a : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    {z : E} (hz : z ∈ F.slot i j) :
    F.slotDerivation i j z (F.diagonal a) = -((a i - a j) / 2) • z := by
  classical
  have hterm (k : Fin n) : a k • F.slotDerivation i j z (F.atom k) =
      (if k = i then (-a i / 2) • z else 0) + (if k = j then (a j / 2) • z else 0) := by
    by_cases hki : k = i
    · subst k
      simp only [ite_true, hij, ite_false, add_zero, F.slotDerivation_left hij hz]
      module
    by_cases hkj : k = j
    · subst k
      simp only [ite_true, hij.symm, ite_false, zero_add, F.slotDerivation_right hij hz]
      module
    simp only [hki, hkj, ite_false, F.slotDerivation_other hki hkj hz, smul_zero, add_zero]
  simp only [diagonal, map_sum, map_smul, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  module

private theorem bracket_frameAtoms_sum {i j : Fin n} (hij : i ≠ j)
    {z : E} (hz : z ∈ F.slot i j) :
    ⁅L (F.atom i), L z⁆ + ⁅L (F.atom j), L z⁆ = 0 := by
  have hq : L (F.atom i + F.atom j) (F.atom i + F.atom j) = F.atom i + F.atom j := by
    simp only [map_add, LinearMap.add_apply, (F.isAtom i).1, (F.isAtom j).1,
      F.orthogonal i j hij, F.orthogonal j i hij.symm, add_zero, zero_add]
  have hzq : L (F.atom i + F.atom j) z = z := by
    rw [map_add, LinearMap.add_apply, F.mul_atom_slot_left hz, F.mul_atom_slot_right hz]
    module
  have he : ⁅L (F.atom i + F.atom j), L z⁆ = 0 := by
    ext x
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      J.product.peirceOne_commute _ z x hq hzq, sub_self, LinearMap.zero_apply]
  simpa only [map_add, add_lie] using he

theorem bracket_diagonal_slot (a : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    {z : E} (hz : z ∈ F.slot i j) :
    ⁅L (F.diagonal a), L z⁆ = ((a i - a j) / 2) • F.slotDerivation i j z := by
  classical
  have hD : F.slotDerivation i j z = ⁅L (F.atom i), L z⁆ - ⁅L (F.atom j), L z⁆ := by
    change ⁅L (F.difference i j), L z⁆ = _
    rw [difference, map_sub, sub_lie]
  have hsum := bracket_frameAtoms_sum F hij hz
  have hfirst : ⁅L (F.atom i), L z⁆ = (1 / 2 : ℝ) • F.slotDerivation i j z := by
    rw [hD]
    linear_combination (norm := module) (1 / 2 : ℝ) • hsum
  have hsecond : ⁅L (F.atom j), L z⁆ = (-1 / 2 : ℝ) • F.slotDerivation i j z := by
    rw [hD]
    linear_combination (norm := module) (1 / 2 : ℝ) • hsum
  have hterm (k : Fin n) :
      a k • ⁅L (F.atom k), L z⁆ =
        (if k = i then (a i / 2) • F.slotDerivation i j z else 0) +
        (if k = j then (-a j / 2) • F.slotDerivation i j z else 0) := by
    by_cases hki : k = i
    · subst k
      simp only [ite_true, hij, ite_false, add_zero, hfirst]
      module
    by_cases hkj : k = j
    · subst k
      simp only [ite_true, hij.symm, ite_false, zero_add, hsecond]
      module
    have hzero : ⁅L (F.atom k), L z⁆ = 0 := by
      ext x
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        J.product.peirceZero_commute _ z x (F.isAtom k).1 (F.mul_atom_slot_other hz hki hkj),
        sub_self, LinearMap.zero_apply]
    simp only [hki, hkj, ite_false, hzero, smul_zero, add_zero]
  simp only [diagonal, map_sum, map_smul, sum_lie, smul_lie, hterm,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  module

theorem raise_bracket_diagonal (a : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    {z : E} (hz : z ∈ F.slot i j) :
    ⁅(2 : ℝ) • L (F.diagonal a), F.raise i j z⁆ = (a i - a j) • F.raise i j z := by
  have hD : J.IsDerivation (F.slotDerivation i j z) :=
    J.product.innerDerivation_product _ _
  have hcross : ⁅L (F.diagonal a), F.slotDerivation i j z⁆ =
      -L (F.slotDerivation i j z (F.diagonal a)) := by
    rw [← J.derivation_commutator hD]
    simp only [Ring.lie_def, neg_sub]
  rw [raise, smul_lie, lie_add, F.bracket_diagonal_slot a hij hz, hcross,
    F.slotDerivation_diagonal a hij hz, map_smul]
  module

/-- The root weight `tᵢ - tⱼ` evaluated on the actions of all elements `H_a`. -/
def HasSlotRootWeight (i j : Fin n) (z : E) : Prop :=
  ∀ a : Fin n → ℝ,
    ⁅(2 : ℝ) • L (F.diagonal a), F.raise i j z⁆ = (a i - a j) • F.raise i j z

theorem hasSlotRootWeight {i j : Fin n} (hij : i ≠ j) {z : E} (hz : z ∈ F.slot i j) :
    F.HasSlotRootWeight i j z :=
  fun a => F.raise_bracket_diagonal a hij hz

theorem raise_mem_reducedStructureLie {i j : Fin n} {z : E} (hz : z ∈ F.slot i j) :
    F.raise i j z ∈ J.reducedStructureLie := by
  apply J.reducedStructureLie.add_mem
  · exact J.multiplication_mem_reducedStructureLie (F.trace_slot hz)
  · exact J.derivation_mem_reducedStructureLie (J.product.innerDerivation_product _ _)

theorem diagonal_difference {i j : Fin n} (hij : i ≠ j) :
    F.diagonal (fun k => if k = i then 1 else if k = j then -1 else 0) = F.difference i j := by
  classical
  have h (k : Fin n) :
      (if k = i then (1 : ℝ) else if k = j then -1 else 0) • F.atom k =
        (if k = i then F.atom k else 0) - (if k = j then F.atom k else 0) := by
    by_cases hi : k = i
    · subst k
      simp [hij]
    by_cases hj : k = j
    · subst k
      simp [hij.symm]
    simp [hi, hj]
  simp only [diagonal, difference, h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- The two opposite Peirce root operators and the operator `H_a` with `a = e_i - e_j`
form an `sl₂` triple when the vector of the off-diagonal Peirce space squares to the sum of its
atoms. -/
theorem slot_sl2 {i j : Fin n} (hij : i ≠ j) {z : E} (hz : z ∈ F.slot i j)
    (hz2 : L z z = F.atom i + F.atom j) :
    let H := (2 : ℝ) • L (F.difference i j)
    let e := F.raise i j z
    let f := F.raise j i z
    ⁅H, e⁆ = (2 : ℝ) • e ∧ ⁅H, f⁆ = (-2 : ℝ) • f ∧ ⁅e, f⁆ = H := by
  dsimp only
  let a : Fin n → ℝ := fun k => if k = i then 1 else if k = j then -1 else 0
  have hd : F.diagonal a = F.difference i j := F.diagonal_difference hij
  have ha : a i - a j = 2 := by norm_num [a, hij.symm]
  have ha' : a j - a i = -2 := by norm_num [a, hij.symm]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hd, F.raise_bracket_diagonal a hij hz, ha]
  · rw [← hd, F.raise_bracket_diagonal a hij.symm (F.slot_comm i j ▸ hz), ha']
  · have hD : J.IsDerivation (F.slotDerivation i j z) := J.product.innerDerivation_product _ _
    have hpos : ⁅F.slotDerivation i j z, L z⁆ = L (F.difference i j) := by
      rw [J.derivation_commutator hD, F.slotDerivation_on_normalized_slot hij hz hz2]
    have hneg : ⁅L z, F.slotDerivation i j z⁆ = -L (F.difference i j) := by
      rw [← hpos]
      simp only [Ring.lie_def, neg_sub]
    rw [F.raise_reverse i j z]
    change ⁅L z + F.slotDerivation i j z, L z - F.slotDerivation i j z⁆ = _
    rw [add_lie, lie_sub, lie_sub, lie_self, lie_self, hpos, hneg]
    module

end FiniteMemory.Jordan.EuclideanJordanData.Frame
