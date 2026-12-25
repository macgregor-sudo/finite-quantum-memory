module

public import FiniteMemory.Jordan.NativeSlots
public import FiniteMemory.Jordan.FrameRoots
public import AlbertDerivationDimension

/-! The explicit root actions and the dimensions of the derivations on the
Albert frame, in the Albert algebra with its trace inner product. -/

@[expose] public section
noncomputable section

open AlbertSequential AlbertSequential.NativeAnalysis Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.Native

/-- The action of the two orientations of a restricted root on the standard Albert frame
and its Peirce spaces. -/
theorem restricted_root_action {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {z : Glennie.Albert} (hz : z ∈ standardFrame.slot i j) :
    let X := standardFrame.raise i j z
    X (standardFrame.atom j) = z ∧
    (∀ w ∈ standardFrame.slot i j, X w = data.traceForm z w • standardFrame.atom i) ∧
    (∀ y ∈ standardFrame.slot j k,
      X y = (2 : ℝ) • data.product.product z y ∧
        X y ∈ standardFrame.slot i k) ∧
    X (standardFrame.atom i) = 0 ∧ X (standardFrame.atom k) = 0 ∧
    (∀ y ∈ standardFrame.slot i k, X y = 0) ∧
    standardFrame.raise j i z = data.product.product z - standardFrame.slotDerivation i j z := by
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact standardFrame.raise_source hij hz
    · intro w hw
      exact standardFrame.raise_same_slot hij hz hw
    · intro y hy
      obtain ⟨ha, hs⟩ := standardFrame.raise_from_source_slot hij hik hjk hz hy
      exact ⟨ha, ha.symm ▸ (standardFrame.slot i k).smul_mem (2 : ℝ) hs⟩
    · exact standardFrame.raise_target hij hz
    · exact standardFrame.raise_other hik.symm hjk.symm hz
    · intro y hy
      exact standardFrame.raise_from_target_slot hij hik hjk hz hy
    · exact standardFrame.raise_reverse i j z

/-- The frame root has the restricted weight on the off-diagonal Peirce space of its ordered
pair. -/
theorem restricted_root_weight {i j : Fin 3} (hij : i ≠ j)
    {z : Glennie.Albert} (hz : z ∈ standardFrame.slot i j) :
    standardFrame.HasSlotRootWeight i j z :=
  standardFrame.hasSlotRootWeight hij hz

theorem conjugate_mem_derivations_iff (D : End ℝ Albert) :
    coordinateEquiv.conj D ∈ data.derivations ↔ D ∈ albertDerivations := by
  change data.IsDerivation (coordinateEquiv.conj D) ↔
    ∀ x y, D (jordanMul x y) = jordanMul (D x) y + jordanMul x (D y)
  constructor
  · intro h x y
    apply coordinateEquiv.injective
    have hxy := h (coordinateEquiv x) (coordinateEquiv y)
    simpa only [LinearEquiv.conj_apply_apply, ← map_product, coordinateEquiv.symm_apply_apply,
      map_add] using hxy
  · intro h u v
    obtain ⟨x, rfl⟩ := coordinateEquiv.surjective u
    obtain ⟨y, rfl⟩ := coordinateEquiv.surjective v
    simpa only [LinearEquiv.conj_apply_apply, ← map_product, coordinateEquiv.symm_apply_apply,
      map_add] using congrArg coordinateEquiv (h x y)

theorem map_derivations :
    albertDerivations.map coordinateEquiv.conj.toLinearMap = data.derivations.toSubmodule := by
  ext D
  obtain ⟨A, rfl⟩ := coordinateEquiv.conj.surjective D
  rw [Submodule.mem_map_equiv, coordinateEquiv.conj.symm_apply_apply]
  exact (conjugate_mem_derivations_iff A).symm

def derivationEquiv : AlbertDerivation ≃ₗ[ℝ] data.derivations :=
  coordinateEquiv.conj.ofSubmodules _ _ map_derivations

theorem finrank_derivations : Module.finrank ℝ data.derivations = 52 :=
  derivationEquiv.finrank_eq.symm.trans finrank_albertDerivation

/-- The derivations annihilating each member of the standard frame. -/
def frameFixedDerivations : Submodule ℝ data.derivations where
  carrier := {D | ∀ i, D.val (standardFrame.atom i) = 0}
  zero_mem' _ := rfl
  add_mem' {D A} hD hA i := by change D.val _ + A.val _ = _; rw [hD i, hA i, zero_add]
  smul_mem' a D hD i := by change a • D.val _ = _; rw [hD i, smul_zero]

theorem derivationEquiv_mem_frameFixed_iff (D : AlbertDerivation) :
    derivationEquiv D ∈ frameFixedDerivations ↔ D ∈ AlbertFrameFixedDerivation := by
  rw [LinearMap.mem_ker, albertDerivationFrameCoords_zero_iff]
  change (∀ i, (coordinateEquiv.conj D.val) (coordinateEquiv (diagAtom i)) = 0) ↔ _
  simp only [LinearEquiv.conj_apply_apply, coordinateEquiv.symm_apply_apply]
  constructor
  · intro h i
    exact coordinateEquiv.injective ((h i).trans (map_zero _).symm)
  · intro h i
    rw [h i, map_zero]

theorem map_frameFixedDerivations :
    (AlbertFrameFixedDerivation : Submodule ℝ AlbertDerivation).map derivationEquiv.toLinearMap =
      frameFixedDerivations := by
  ext D
  obtain ⟨A, rfl⟩ := derivationEquiv.surjective D
  rw [Submodule.mem_map_equiv, derivationEquiv.symm_apply_apply]
  exact (derivationEquiv_mem_frameFixed_iff A).symm

def frameFixedDerivationEquiv : AlbertFrameFixedDerivation ≃ₗ[ℝ] frameFixedDerivations :=
  derivationEquiv.ofSubmodules _ _ map_frameFixedDerivations

theorem finrank_frameFixedDerivations : Module.finrank ℝ frameFixedDerivations = 28 :=
  frameFixedDerivationEquiv.finrank_eq.symm.trans finrank_albertFrameFixedDerivation

end FiniteMemory.Jordan.Native
