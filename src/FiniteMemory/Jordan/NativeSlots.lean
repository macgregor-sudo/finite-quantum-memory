module

public import FiniteMemory.Jordan.Native
public import AlbertDerivationSlots
public import OctonionGeometry

/-! The three off-diagonal Peirce spaces of the frame are exactly copies of the real octonions. -/

@[expose] public section
noncomputable section

open AlbertSequential AlbertSequential.NativeAnalysis

namespace FiniteMemory.Jordan.Native

theorem slot_mem (k : Fin 3) (x : Octonion) :
    coordinateEquiv (derivationUpperSlot k x) ∈
      standardFrame.slot (derivationFirst k) (derivationSecond k) := by
  apply (data.product.mem_frameJointSpace _ _).mpr
  intro i
  change data.product.product (coordinateEquiv (diagAtom i))
      (coordinateEquiv (derivationUpperSlot k x)) =
    derivationSlotWeight i k • coordinateEquiv (derivationUpperSlot k x)
  rw [← map_product, jordanMul_diagAtom_upperSlot, map_smul]

theorem slot_coordinate_reconstruct (k : Fin 3)
    (x : standardFrame.slot (derivationFirst k) (derivationSecond k)) :
    coordinateEquiv (derivationUpperSlot k (derivationSlotCoord k (coordinateEquiv.symm x.val))) =
      x.val := by
  let y := coordinateEquiv.symm x.val
  have hx : coordinateEquiv y = x.val := coordinateEquiv.apply_symm_apply _
  have hl : jordanMul (diagAtom (derivationFirst k)) y = (1 / 2 : ℝ) • y := by
    apply coordinateEquiv.injective
    rw [map_smul, map_product, hx]
    exact standardFrame.mul_atom_slot_left x.property
  have hr : jordanMul (diagAtom (derivationSecond k)) y = (1 / 2 : ℝ) • y := by
    apply coordinateEquiv.injective
    rw [map_smul, map_product, hx]
    exact standardFrame.mul_atom_slot_right x.property
  have he := derivationUpper_extract k y
  rw [hr, jordanMul_smul_right, hl, smul_smul, smul_smul] at he
  norm_num at he
  exact (congrArg coordinateEquiv he.symm).trans hx

def slotEquiv (k : Fin 3) :
    Octonion ≃ₗ[ℝ] standardFrame.slot (derivationFirst k) (derivationSecond k) where
  toFun x := ⟨coordinateEquiv (derivationUpperSlot k x), slot_mem k x⟩
  invFun x := derivationSlotCoord k (coordinateEquiv.symm x.val)
  left_inv x := by
    change derivationSlotCoord k (coordinateEquiv.symm
      (coordinateEquiv (derivationUpperSlot k x))) = x
    rw [coordinateEquiv.symm_apply_apply, derivationSlotCoord_upperSlot, ite_eq_left rfl]
  right_inv x := Subtype.ext (slot_coordinate_reconstruct k x)
  map_add' x y := by apply Subtype.ext; simp only [map_add, Submodule.coe_add]
  map_smul' a x := by apply Subtype.ext; simp only [map_smul, Submodule.coe_smul, RingHom.id_apply]

private theorem slot_edge_cases (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 3, (i = derivationFirst k ∧ j = derivationSecond k) ∨
      (j = derivationFirst k ∧ i = derivationSecond k) := by
  fin_cases i <;> fin_cases j <;> simp_all [derivationFirst, derivationSecond, Fin.exists_fin_succ]

theorem slot_dimension (i j : Fin 3) (hij : i ≠ j) :
    Module.finrank ℝ (standardFrame.slot i j) = 8 := by
  obtain ⟨k, h | h⟩ := slot_edge_cases i j hij
  · rw [h.1, h.2, ← (slotEquiv k).finrank_eq, oct_finrank]
  · rw [h.1, h.2, standardFrame.slot_comm, ← (slotEquiv k).finrank_eq,
      oct_finrank]

theorem slot_nonzero (i j : Fin 3) (hij : i ≠ j) : standardFrame.slot i j ≠ ⊥ := by
  intro h
  have hdim := slot_dimension i j hij
  rw [h, finrank_bot] at hdim
  norm_num at hdim

theorem isSimple : data.IsSimple := by
  apply standardFrame.simple_of_slots _ slot_nonzero
  intro h
  have ht := data.trace_unit
  rw [h, map_zero, rank_eq_three] at ht
  norm_num at ht

end FiniteMemory.Jordan.Native
