module

public import FiniteMemory.Albert.SlotGeneration
public import FiniteMemory.Jordan.FrameRoots
public import FiniteMemory.Jordan.NativeSlots

/-! The three standard positive root operators in the coordinates given by the octonionic upper
off-diagonal entries. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Jordan Module
open scoped BigOperators

local notation "φ" => Native.coordinateEquiv

def nativeRaise (i j : Fin 3) (z : Albert) : End ℝ Albert :=
  Native.coordinateEquiv.symm.toLinearMap.comp
    ((Native.standardFrame.raise i j (φ z)).comp Native.coordinateEquiv.toLinearMap)

theorem nativeRaise_transport (i j : Fin 3) (z x : Albert) :
    φ (nativeRaise i j z x) = Native.standardFrame.raise i j (φ z) (φ x) := by
  simp only [nativeRaise,LinearMap.comp_apply,LinearEquiv.coe_coe,
    Native.coordinateEquiv.apply_symm_apply]

private theorem standardFrame_atom_native (i : Fin 3) :
    Native.standardFrame.atom i = φ (diagAtom i) := rfl

private theorem nativeRaise_source {i j : Fin 3} (hij : i ≠ j)
    {z : Albert} (hz : φ z ∈ Native.standardFrame.slot i j) :
    nativeRaise i j z (diagAtom j) = z := by
  apply Native.coordinateEquiv.injective
  rw [nativeRaise_transport]
  simpa only [standardFrame_atom_native] using Native.standardFrame.raise_source hij hz

private theorem nativeRaise_target {i j : Fin 3} (hij : i ≠ j)
    {z : Albert} (hz : φ z ∈ Native.standardFrame.slot i j) :
    nativeRaise i j z (diagAtom i) = 0 := by
  apply Native.coordinateEquiv.injective
  rw [nativeRaise_transport, map_zero]
  simpa only [standardFrame_atom_native] using Native.standardFrame.raise_target hij hz

private theorem nativeRaise_other {i j k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j)
    {z : Albert} (hz : φ z ∈ Native.standardFrame.slot i j) :
    nativeRaise i j z (diagAtom k) = 0 := by
  apply Native.coordinateEquiv.injective
  rw [nativeRaise_transport, map_zero]
  simpa only [standardFrame_atom_native] using Native.standardFrame.raise_other hki hkj hz

private theorem nativeRaise_same_slot {i j : Fin 3} (hij : i ≠ j)
    {z w : Albert} (hz : φ z ∈ Native.standardFrame.slot i j) (hw : φ w ∈ Native.standardFrame.slot i j) :
    nativeRaise i j z w = tracePairing z w • diagAtom i := by
  apply Native.coordinateEquiv.injective
  rw [nativeRaise_transport, map_smul, ← Native.map_traceForm]
  simpa only [standardFrame_atom_native] using Native.standardFrame.raise_same_slot hij hz hw

private theorem nativeRaise_source_slot {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {z w : Albert} (hz : φ z ∈ Native.standardFrame.slot i j) (hw : φ w ∈ Native.standardFrame.slot j k) :
    nativeRaise i j z w = (2 : ℝ) • jordanMul z w := by
  apply Native.coordinateEquiv.injective
  rw [nativeRaise_transport, map_smul, Native.map_product]
  exact (Native.standardFrame.raise_from_source_slot hij hik hjk hz hw).1

private theorem nativeRaise_target_slot {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {z w : Albert} (hz : φ z ∈ Native.standardFrame.slot i j) (hw : φ w ∈ Native.standardFrame.slot i k) :
    nativeRaise i j z w = 0 := by
  apply Native.coordinateEquiv.injective
  rw [nativeRaise_transport, map_zero]
  exact Native.standardFrame.raise_from_target_slot hij hik hjk hz hw

private theorem mem_slot01 (w : Octonion) : φ (slotElem01 w) ∈ Native.standardFrame.slot 0 1 :=
  Native.slot_mem 0 w

private theorem mem_slot02 (w : Octonion) : φ (slotElem02 w) ∈ Native.standardFrame.slot 0 2 :=
  Native.slot_mem 1 w

private theorem mem_slot12 (w : Octonion) : φ (slotElem12 w) ∈ Native.standardFrame.slot 1 2 :=
  Native.slot_mem 2 w

private theorem mem_slot10 (w : Octonion) : φ (slotElem01 w) ∈ Native.standardFrame.slot 1 0 :=
  Native.standardFrame.slot_comm 0 1 ▸ mem_slot01 w

private theorem mem_slot20 (w : Octonion) : φ (slotElem02 w) ∈ Native.standardFrame.slot 2 0 :=
  Native.standardFrame.slot_comm 0 2 ▸ mem_slot02 w

private theorem mem_slot21 (w : Octonion) : φ (slotElem12 w) ∈ Native.standardFrame.slot 2 1 :=
  Native.standardFrame.slot_comm 1 2 ▸ mem_slot12 w

private theorem trace01 (u v : Octonion) :
    tracePairing (slotElem01 u) (slotElem01 v) = 2 * octDot u v := by
  rw [tracePairing_eq_coords]
  simp [slotElem01,upperSlot,octDot_zero_left]

private theorem trace02 (u v : Octonion) :
    tracePairing (slotElem02 u) (slotElem02 v) = 2 * octDot u v := by
  rw [tracePairing_eq_coords]
  simp [slotElem02,upperSlot,octDot_zero_left]

private theorem trace12 (u v : Octonion) :
    tracePairing (slotElem12 u) (slotElem12 v) = 2 * octDot u v := by
  rw [tracePairing_eq_coords]
  simp [slotElem12,upperSlot,octDot_zero_left]

theorem nativeRaise_01 (u : Octonion) (x : Albert) :
    nativeRaise 0 1 (slotElem01 u) x =
      (2 * octDot u (x.2 0)) • diagAtom 0 +
        (x.1 1) • slotElem01 u + slotElem02 (octonionMul u (x.2 2)) := by
  have h := mem_slot01 u
  conv_lhs => rw [FiniteMemory.Albert.native_diagonal_slot_expansion x]
  simp only [map_add,map_smul,nativeRaise_target (by decide : (0 : Fin 3) ≠ 1) h,
    nativeRaise_source (by decide : (0 : Fin 3) ≠ 1) h,
    nativeRaise_other (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) h,
    nativeRaise_same_slot (by decide : (0 : Fin 3) ≠ 1) h (mem_slot01 (x.2 0)),
    nativeRaise_target_slot (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2) h (mem_slot02 (x.2 1)),
    nativeRaise_source_slot (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2) h (mem_slot12 (x.2 2)),
    trace01,jordanMul_slotElem01_slotElem12,smul_zero,zero_add,add_zero,smul_smul]
  norm_num
  abel

theorem nativeRaise_02 (u : Octonion) (x : Albert) :
    nativeRaise 0 2 (slotElem02 u) x =
      (2 * octDot u (x.2 1)) • diagAtom 0 +
        (x.1 2) • slotElem02 u + slotElem01 (octonionMul u (octonionConj (x.2 2))) := by
  have h := mem_slot02 u
  conv_lhs => rw [FiniteMemory.Albert.native_diagonal_slot_expansion x]
  simp only [map_add,map_smul,nativeRaise_target (by decide : (0 : Fin 3) ≠ 2) h,
    nativeRaise_source (by decide : (0 : Fin 3) ≠ 2) h,
    nativeRaise_other (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2) h,
    nativeRaise_same_slot (by decide : (0 : Fin 3) ≠ 2) h (mem_slot02 (x.2 1)),
    nativeRaise_target_slot (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (2 : Fin 3) ≠ 1) h (mem_slot01 (x.2 0)),
    nativeRaise_source_slot (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (2 : Fin 3) ≠ 1) h (mem_slot21 (x.2 2)),
    trace02,jordanMul_slotElem02_slotElem12,smul_zero,zero_add,add_zero,smul_smul]
  norm_num
  abel

theorem nativeRaise_12 (u : Octonion) (x : Albert) :
    nativeRaise 1 2 (slotElem12 u) x =
      (2 * octDot u (x.2 2)) • diagAtom 1 +
        (x.1 2) • slotElem12 u + slotElem01 (octonionMul (x.2 1) (octonionConj u)) := by
  have h := mem_slot12 u
  conv_lhs => rw [FiniteMemory.Albert.native_diagonal_slot_expansion x]
  simp only [map_add,map_smul,nativeRaise_target (by decide : (1 : Fin 3) ≠ 2) h,
    nativeRaise_source (by decide : (1 : Fin 3) ≠ 2) h,
    nativeRaise_other (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) h,
    nativeRaise_same_slot (by decide : (1 : Fin 3) ≠ 2) h (mem_slot12 (x.2 2)),
    nativeRaise_target_slot (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 0) h (mem_slot10 (x.2 0)),
    nativeRaise_source_slot (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 0) h (mem_slot20 (x.2 1)),
    trace12,jordanMul_comm (slotElem12 u) (slotElem02 (x.2 1)),
    jordanMul_slotElem02_slotElem12,smul_zero,zero_add,add_zero,smul_smul]
  norm_num
  abel

end FiniteMemory.Lift
