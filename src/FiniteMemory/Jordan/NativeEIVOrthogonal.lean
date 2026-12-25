module

public import FiniteMemory.Jordan.NativeSplitDual
public import FiniteMemory.Jordan.NativeEIV

/-! The dual of the split plane for the numbered absolute E IV diagram. The split plane is the span
of the `H_a`; the absolute diagram is that of the complexified Lie algebra. -/

@[expose] public section
noncomputable section

open LieAlgebra LieAlgebra.IsKilling Module TauCeti
open scoped TensorProduct

namespace FiniteMemory.Jordan.Native

local notation "𝔤C" => ℂ ⊗[ℝ] data.reducedStructureLie
local notation "α" => EuclideanJordanData.Frame.differenceWeight (0 : Fin 3) 1
local notation "γ" => EuclideanJordanData.Frame.differenceWeight (1 : Fin 3) 2

local instance : IsKilling ℂ 𝔤C := by
  let : IsSimple ℂ 𝔤C := isSimple_complexified_reducedStructureLie
  infer_instance

/-- Indices 1 through 4 in zero-based coordinates, the black nodes in Bourbaki numbering. -/
def blackEIVIndex : Fin 4 ↪ Fin 6 where
  toFun i := ⟨i.val + 1, by omega⟩
  inj' i j h := Fin.ext (by have he := congrArg Fin.val h; change i.val + 1 = j.val + 1 at he; omega)

theorem range_blackEIVIndex : Set.range blackEIVIndex = ({1, 2, 3, 4} : Set (Fin 6)) := by
  ext j
  change (∃ i : Fin 4, blackEIVIndex i = j) ↔ (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4)
  fin_cases j <;> decide

theorem blackEIVIndex_ne_zero (i : Fin 4) : blackEIVIndex i ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  change i.val + 1 = 0 at he
  omega

theorem blackEIVIndex_ne_five (i : Fin 4) : blackEIVIndex i ≠ 5 := by
  intro h
  have he := congrArg Fin.val h
  change i.val + 1 = 5 at he
  omega

def blackEIVRoots {H : LieSubalgebra ℂ 𝔤C} [H.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem H).Base) (label : b.support ≃ Fin 6) : Fin 4 → Dual ℂ H :=
  fun i => (IsKilling.rootSystem H).root (label.symm (blackEIVIndex i)).val

theorem blackEIVRoots_linearIndependent {H : LieSubalgebra ℂ 𝔤C} [H.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem H).Base) (label : b.support ≃ Fin 6) :
    LinearIndependent ℂ (blackEIVRoots b label) :=
  b.linearIndepOn_root.comp _ (label.symm.injective.comp blackEIVIndex.injective)

/-- In a labelled E IV basis of the complex algebra, restriction sends the orthogonal
complement of the four black simple roots isomorphically to the dual of the split plane. -/
def eivOrthogonalRestriction {H : LieSubalgebra ℂ 𝔤C} [H.IsCartanSubalgebra]
    (hH : finrank ℂ H = 6) (hs : complexifySubalgebra standardFrame.splitCartan ≤ H)
    (b : (IsKilling.rootSystem H).Base) (label : b.support ≃ Fin 6)
    (hR : ∀ j : b.support, ∀ a, (j.val : H → ℂ) (complexCartanSplitInclusion H hs a) =
      if label j = 0 then (α a : ℂ) else if label j = 5 then (γ a : ℂ) else 0) :
    (invForm (H := H)).orthogonal (Submodule.span ℂ (Set.range (blackEIVRoots b label))) ≃ₗ[ℂ]
      Dual ℂ (splitPlaneInCartan H) := by
  apply orthogonalBlackSpanRestrictEquiv H hs hH (blackEIVRoots b label) (blackEIVRoots_linearIndependent b label)
  intro i a
  change ((label.symm (blackEIVIndex i)).val : H → ℂ) (complexCartanSplitInclusion H hs a) = 0
  rw [hR, label.apply_symm_apply, ite_eq_right (blackEIVIndex_ne_zero i), ite_eq_right (blackEIVIndex_ne_five i)]

set_option maxHeartbeats 1000000 in
/-- In the E IV diagram, the two white simple roots restrict to the two simple
restricted roots, and the orthogonal complement of the four black roots is the dual of
the split plane. -/
theorem exists_native_eiv_with_orthogonal_split_dual :
    ∃ (H : LieSubalgebra ℂ 𝔤C) (_c : H.IsCartanSubalgebra)
      (hs : complexifySubalgebra standardFrame.splitCartan ≤ H), finrank ℂ H = 6 ∧
      ∃ (b : (IsKilling.rootSystem H).Base) (label : b.support ≃ Fin 6),
        (∀ i j, b.cartanMatrix i j = CartanMatrix.E 6 (label i) (label j)) ∧
        (∀ j : b.support, ∀ a, (j.val : H → ℂ) (complexCartanSplitInclusion H hs a) =
          if label j = 0 then (α a : ℂ) else if label j = 5 then (γ a : ℂ) else 0) ∧
        Nonempty ((invForm (H := H)).orthogonal (Submodule.span ℂ (Set.range (blackEIVRoots b label))) ≃ₗ[ℂ]
          Dual ℂ (splitPlaneInCartan H)) := by
  apply exists_native_eiv_base.elim
  intro H h
  apply h.elim
  intro hC h
  let := hC
  apply h.elim
  intro hs h
  refine ⟨H, hC, hs, h.1, ?_⟩
  apply h.2.elim
  intro b hb
  apply hb.elim
  intro label ht
  exact ⟨b, label, ht.1, ht.2, ⟨eivOrthogonalRestriction h.1 hs b label ht.2⟩⟩

end FiniteMemory.Jordan.Native
