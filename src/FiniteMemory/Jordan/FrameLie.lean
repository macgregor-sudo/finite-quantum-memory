module

public import FiniteMemory.Jordan.Peirce
public import JordanRegularTrace

/-! The derivations and raising operators attached to a pair of frame atoms. -/

@[expose] public section
noncomputable section

open AlbertSequential

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)

local notation "L" => J.product.product

def difference (i j : Fin n) : E := F.atom i - F.atom j

theorem mul_difference_left {i j : Fin n} (hij : i ≠ j) :
    L (F.difference i j) (F.atom i) = F.atom i := by
  simp only [difference, map_sub, LinearMap.sub_apply, (F.isAtom i).1,
    F.orthogonal j i hij.symm, sub_zero]

theorem mul_difference_right {i j : Fin n} (hij : i ≠ j) :
    L (F.difference i j) (F.atom j) = -F.atom j := by
  simp only [difference, map_sub, LinearMap.sub_apply, (F.isAtom j).1,
    F.orthogonal i j hij, zero_sub]

theorem mul_difference_other {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    L (F.difference i j) (F.atom k) = 0 := by
  simp only [difference, map_sub, LinearMap.sub_apply,
    F.orthogonal i k hki.symm, F.orthogonal j k hkj.symm, sub_self]

theorem mul_difference_slot {i j : Fin n} {z : E} (hz : z ∈ F.slot i j) :
    L (F.difference i j) z = 0 := by
  simp only [difference, map_sub, LinearMap.sub_apply,
    F.mul_atom_slot_left hz, F.mul_atom_slot_right hz, sub_self]

def slotDerivation (i j : Fin n) (z : E) : E →ₗ[ℝ] E :=
  J.product.innerDerivation (F.difference i j) z

theorem slotDerivation_apply (i j : Fin n) (z x : E) :
    F.slotDerivation i j z x =
      L (F.difference i j) (L z x) - L z (L (F.difference i j) x) := rfl

theorem slotDerivation_left {i j : Fin n} (hij : i ≠ j) {z : E} (hz : z ∈ F.slot i j) :
    F.slotDerivation i j z (F.atom i) = (-1 / 2 : ℝ) • z := by
  have hzAtom : L z (F.atom i) = (1 / 2 : ℝ) • z :=
    (J.product.commutative _ _).trans (F.mul_atom_slot_left hz)
  rw [F.slotDerivation_apply, hzAtom, map_smul, F.mul_difference_slot hz,
    F.mul_difference_left hij, hzAtom, smul_zero, zero_sub]
  module

theorem slotDerivation_right {i j : Fin n} (hij : i ≠ j) {z : E} (hz : z ∈ F.slot i j) :
    F.slotDerivation i j z (F.atom j) = (1 / 2 : ℝ) • z := by
  have hzAtom : L z (F.atom j) = (1 / 2 : ℝ) • z :=
    (J.product.commutative _ _).trans (F.mul_atom_slot_right hz)
  rw [F.slotDerivation_apply, hzAtom, map_smul, F.mul_difference_slot hz,
    F.mul_difference_right hij, map_neg, hzAtom, smul_zero, zero_sub, neg_neg]

theorem slotDerivation_other {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j)
    {z : E} (hz : z ∈ F.slot i j) :
    F.slotDerivation i j z (F.atom k) = 0 := by
  have hzAtom : L z (F.atom k) = 0 :=
    (J.product.commutative _ _).trans (F.mul_atom_slot_other hz hki hkj)
  rw [F.slotDerivation_apply, hzAtom, F.mul_difference_other hki hkj, map_zero, map_zero, sub_zero]

theorem slotDerivation_slot {i j : Fin n} (hij : i ≠ j) {z w : E}
    (hz : z ∈ F.slot i j) (hw : w ∈ F.slot i j) :
    F.slotDerivation i j z w = (J.traceForm z w / 2) • F.difference i j := by
  rw [F.slotDerivation_apply, F.mul_difference_slot hw, map_zero, sub_zero,
    F.product_same_slot hij hz hw, map_smul, map_add, F.mul_difference_left hij,
    F.mul_difference_right hij, difference, sub_eq_add_neg]

theorem slotDerivation_on_difference {i j : Fin n} (hij : i ≠ j) {z : E} (hz : z ∈ F.slot i j) :
    F.slotDerivation i j z (F.difference i j) = -z := by
  rw [difference, map_sub, F.slotDerivation_left hij hz, F.slotDerivation_right hij hz]
  module

theorem slotDerivation_on_normalized_slot {i j : Fin n} (hij : i ≠ j) {z : E}
    (hz : z ∈ F.slot i j) (hsquare : L z z = F.atom i + F.atom j) :
    F.slotDerivation i j z z = F.difference i j := by
  rw [F.slotDerivation_apply, F.mul_difference_slot hz, map_zero, sub_zero, hsquare,
    map_add, F.mul_difference_left hij, F.mul_difference_right hij, difference, sub_eq_add_neg]

/-- The restricted-root raising operator in the frame indexed by the ordered pair. -/
def raise (i j : Fin n) (z : E) : E →ₗ[ℝ] E := L z + F.slotDerivation i j z

theorem raise_source {i j : Fin n} (hij : i ≠ j) {z : E} (hz : z ∈ F.slot i j) :
    F.raise i j z (F.atom j) = z := by
  rw [raise, LinearMap.add_apply, F.slotDerivation_right hij hz, J.product.commutative z,
    F.mul_atom_slot_right hz]
  module

theorem raise_target {i j : Fin n} (hij : i ≠ j) {z : E} (hz : z ∈ F.slot i j) :
    F.raise i j z (F.atom i) = 0 := by
  rw [raise, LinearMap.add_apply, F.slotDerivation_left hij hz, J.product.commutative z,
    F.mul_atom_slot_left hz]
  module

theorem raise_other {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j)
    {z : E} (hz : z ∈ F.slot i j) : F.raise i j z (F.atom k) = 0 := by
  rw [raise, LinearMap.add_apply, F.slotDerivation_other hki hkj hz,
    J.product.commutative z, F.mul_atom_slot_other hz hki hkj, add_zero]

theorem raise_same_slot {i j : Fin n} (hij : i ≠ j) {z w : E}
    (hz : z ∈ F.slot i j) (hw : w ∈ F.slot i j) :
    F.raise i j z w = J.traceForm z w • F.atom i := by
  rw [raise, LinearMap.add_apply, F.slotDerivation_slot hij hz hw, F.product_same_slot hij hz hw,
    difference]
  module

end FiniteMemory.Jordan.EuclideanJordanData.Frame
