module

public import FiniteMemory.Jordan.FrameCentralizer
public import NativeAtomSpanning

/-! Dimensions of the reduced structure Lie algebra (the Lie algebra of the group `G` of the cone)
and its Albert realization. -/

@[expose] public section
noncomputable section

open AlbertSequential Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

theorem finrank_traceless_add_one (hJ : J.IsSimple) : finrank ℝ J.traceless + 1 = finrank ℝ E := by
  have htr : Function.Surjective J.trace := by
    intro r
    refine ⟨(r / J.trace J.unit) • J.unit, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (J.trace_unit_ne_zero hJ)]
  have h := J.trace.finrank_range_add_finrank_ker
  change finrank ℝ J.trace.range + finrank ℝ J.traceless = finrank ℝ E at h
  rw [LinearMap.range_eq_top.mpr htr, finrank_top, finrank_self, Nat.add_comm] at h
  exact h

theorem finrank_reducedStructureLie (hJ : J.IsSimple) :
    finrank ℝ J.reducedStructureLie = finrank ℝ J.derivations + (finrank ℝ E - 1) := by
  let L := J.product.product
  let D := J.derivations.toSubmodule
  let P := J.traceless.map L
  have hunit (x : E) : L x J.unit = x := (J.product.commutative _ _).trans (J.product.unit_left x)
  have hdis : Disjoint D P := by
    rw [disjoint_iff_inf_le]
    rintro A ⟨hA, x, hx, h⟩
    have hDx := J.derivation_unit (show J.IsDerivation A from hA)
    rw [← h, hunit] at hDx
    rw [← h, hDx, map_zero]
    exact Submodule.zero_mem _
  have hfinP : finrank ℝ P = finrank ℝ J.traceless := by
    have hi : Function.Injective (L.comp J.traceless.subtype) := by
      intro x y h
      apply Subtype.ext
      change L x.val = L y.val at h
      simpa only [hunit] using LinearMap.congr_fun h J.unit
    have hmap : (L.comp J.traceless.subtype).range = P := by
      ext A
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.val, x.property, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [← hmap, LinearMap.finrank_range_of_inj hi]
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq D P
  rw [hdis.eq_bot, finrank_bot, add_zero, hfinP] at hfin
  change finrank ℝ (D ⊔ P : Submodule ℝ (End ℝ E)) = _
  rw [hfin, show finrank ℝ J.traceless = finrank ℝ E - 1 by
    rw [← J.finrank_traceless_add_one hJ, Nat.add_sub_cancel]]
  rfl

end FiniteMemory.Jordan.EuclideanJordanData

namespace FiniteMemory.Jordan.Native

theorem finrank_reducedStructureLie : finrank ℝ data.reducedStructureLie = 78 := by
  rw [data.finrank_reducedStructureLie isSimple, finrank_derivations, ← coordinateEquiv.finrank_eq,
    AlbertSequential.native_finrank]

end FiniteMemory.Jordan.Native
