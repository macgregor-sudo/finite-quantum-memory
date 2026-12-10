module

public import FiniteMemory.Noise.UpdateRigidity
public import FiniteMemory.Albert.RationalFrames
public import FiniteMemory.Jordan.NativeSlots

/-! Compatible readouts and incompatible updates on the three specified Albert frames. -/
@[expose] public section
noncomputable section
namespace FiniteMemory.Noise
open FiniteMemory.Jordan FiniteMemory.Albert
open AlbertSequential AlbertSequential.FiveTest

def referenceFrame (i : Fin 3) := Native.frame (rationalFrames i)

theorem referenceFrames_distinct : Set.range (referenceFrame 0).atom ≠ Set.range (referenceFrame 1).atom := by
  intro he
  obtain ⟨j,hj⟩ := (he ▸ Set.mem_range_self (0 : Fin 3) :
    (referenceFrame 1).atom 0 ∈ Set.range (referenceFrame 0).atom)
  change Native.coordinateEquiv ((rationalFrames 0).atom j) =
    Native.coordinateEquiv ((rationalFrames 1).atom 0) at hj
  have h := congrArg (fun x : AlbertSequential.Albert => octonionReal (x.2 1))
    (Native.coordinateEquiv.injective hj)
  rw [← rationalFrameCoordinates_cast, ← rationalFrameCoordinates_cast] at h
  simp only [castA_o1, ← castO_real] at h
  have hq : ∀ j : Fin 3, (rationalFrameCoordinates 0 j).o1.real ≠
      (rationalFrameCoordinates 1 0).o1.real := by decide +kernel
  exact hq j (by exact_mod_cast h)

theorem referenceFrames_joint_readout {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1/2) :
    JointReadout Native.data (referenceFrame 0) (referenceFrame 1) (referenceFrame 2) η
      (fun i j k => noisyParent Native.data η ((referenceFrame 0).atom i)
        ((referenceFrame 1).atom j) ((referenceFrame 2).atom k)) :=
  noisy_joint_readout _ _ _ _ h0 h1

theorem referenceFrames_no_joint_update {s t u : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) :
    ¬ ∃ T : Fin 3 → Fin 3 → Fin 3 → Module.End ℝ Glennie.Albert,
      (∀ i, ∑ j, ∑ k, T i j k = Native.data.product.quadraticRepresentation
        (outcomeElement Native.data s ((referenceFrame 0).atom i))) ∧
      (∀ j, ∑ i, ∑ k, T i j k = Native.data.product.quadraticRepresentation
        (outcomeElement Native.data t ((referenceFrame 1).atom j))) ∧
      (∀ k, ∑ i, ∑ j, T i j k = Native.data.product.quadraticRepresentation
        (outcomeElement Native.data u ((referenceFrame 2).atom k))) :=
  no_joint_update Native.data Native.isSimple _ _ _ hs hs' ht ht' (.inl referenceFrames_distinct)

end FiniteMemory.Noise
