module

public import FiniteMemory.Amplitudes.EIVMarkedCartan
public import FiniteMemory.Jordan.AbsoluteWhiteRoots
public import FiniteMemory.Jordan.BlackRank
public import FiniteMemory.Jordan.NativeCompactTypeD

/-! The marked absolute root system of the reduced structure Lie algebra of the Albert algebra,
that is, the root system of its complexification, not the restricted one.
The numbering is oriented by the order of the three atoms of the frame. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Jordan.Native

open LieAlgebra Module
open scoped TensorProduct

local notation "𝔤C" => ℂ ⊗[ℝ] data.reducedStructureLie
local notation "α" => EuclideanJordanData.Frame.differenceWeight (0 : Fin 3) 1
local notation "γ" => EuclideanJordanData.Frame.differenceWeight (1 : Fin 3) 2

local instance : IsKilling ℂ 𝔤C := by
  let : IsSimple ℂ 𝔤C := isSimple_complexified_reducedStructureLie
  infer_instance

private def diagramFlip : Fin 6 ≃ Fin 6 := (Equiv.swap 0 5).trans (Equiv.swap 2 4)

private theorem diagramFlip_data :
    (∀ i j, CartanMatrix.E 6 (diagramFlip i) (diagramFlip j) = CartanMatrix.E 6 i j) ∧
    (∀ i, diagramFlip i = 0 ↔ i = 5) ∧ (∀ i, diagramFlip i = 5 ↔ i = 0) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · constructor <;> intro i <;> fin_cases i <;> decide

private theorem marked_compatible_base {H : LieSubalgebra ℂ 𝔤C} [H.IsCartanSubalgebra]
    (hH : finrank ℂ H = 6) (ι : SplitDiagonal 3 → H)
    (hι : ∀ a, (ι a : 𝔤C) = 1 ⊗ₜ[ℝ] standardFrame.diagonalLieMap a)
    (b : (IsKilling.rootSystem H).Base)
    (hc : ∀ a : SplitDiagonal 3, Antitone a.val → ∀ j ∈ b.support,
      0 ≤ ((j : H → ℂ) (ι a)).re ∧ ((j : H → ℂ) (ι a)).im = 0) :
    ∃ l : b.support ≃ Fin 6, (∀ i j, b.cartanMatrix i j = CartanMatrix.E 6 (l i) (l j)) ∧
      ∀ j : b.support, heightFunctional ι ((IsKilling.rootSystem H).root j.val) ≠ 0 ↔
        l j = 0 ∨ l j = 5 := by
  let : IsSimple ℂ 𝔤C := isSimple_complexified_reducedStructureLie
  let : (IsKilling.rootSystem H).IsIrreducible :=
    IsKilling.isSimple_iff_isIrreducible.mpr isSimple_complexified_reducedStructureLie
  have hd : finrank ℂ 𝔤C = 78 := Module.finrank_baseChange.trans finrank_reducedStructureLie
  have counts := EIV.root_counts_of_finrank (K := ℂ) (L := 𝔤C) H b hd hH
  have bounds := heightFunctional_marking_premises (H := H) ι hι b hc
  apply EIV.marked_cartan_of_two_white (P := IsKilling.rootSystem H)
    b (heightFunctional (H := H) ι) counts.1 counts.2 bounds.1 bounds.2.1
  apply le_trans bounds.2.2
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩

set_option maxHeartbeats 600000 in
/-- In any compatible base for a six-dimensional Cartan containing the split
plane, the span of the `H_a`, the two white absolute simple roots are the two simple restricted
roots and the other four absolute simple roots vanish. -/
theorem eivBase_of_compatible {H : LieSubalgebra ℂ 𝔤C} [H.IsCartanSubalgebra]
    (hH : finrank ℂ H = 6) (ι : SplitDiagonal 3 → H)
    (hι : ∀ a, (ι a : 𝔤C) = 1 ⊗ₜ[ℝ] standardFrame.diagonalLieMap a)
    (b : (IsKilling.rootSystem H).Base)
    (hc : ∀ a : SplitDiagonal 3, Antitone a.val → ∀ j ∈ b.support,
      0 ≤ ((j : H → ℂ) (ι a)).re ∧ ((j : H → ℂ) (ι a)).im = 0) :
    ∃ label : b.support ≃ Fin 6,
      (∀ i j, b.cartanMatrix i j = CartanMatrix.E 6 (label i) (label j)) ∧
      ∀ j : b.support, ∀ a, (j.val : H → ℂ) (ι a) =
        if label j = 0 then (α a : ℂ) else if label j = 5 then (γ a : ℂ) else 0 := by
  classical
  apply (marked_compatible_base (H := H) hH ι hι b hc).elim
  intro l info
  have hC := info.1
  have marked := info.2
  let p := l.symm 0
  let q := l.symm 5
  have hp : l p = 0 := l.apply_symm_apply 0
  have hq : l q = 5 := l.apply_symm_apply 5
  have hne : (p.val : H.root) ≠ q.val := by
    intro h
    have hh := congrArg l (Subtype.ext h : p = q)
    rw [hp, hq] at hh
    exact (by decide : (0 : Fin 6) ≠ 5) hh
  have zero (j : b.support) : (∀ a, (j.val : H → ℂ) (ι a) = 0) ↔ l j ≠ 0 ∧ l j ≠ 5 := by
    have iffZero := heightFunctional_eq_zero_iff_on_split (H := H) ι hι j.val
    refine iffZero.symm.trans ⟨fun hz => ?_, fun hz => ?_⟩
    · exact ⟨fun hi => (marked j).2 (Or.inl hi) hz, fun hi => (marked j).2 (Or.inr hi) hz⟩
    · exact not_not.mp (fun hn => ((marked j).1 hn).elim hz.1 hz.2)
  have positive (j : b.support) (hj : l j = 0 ∨ l j = 5) :
      0 < ((j.val : H → ℂ) (ι separatingDiagonal)).re := by
    have hValid := hc _ separatingDiagonal_strictAnti.antitone j.val j.property
    apply lt_of_le_of_ne hValid.1
    intro he
    have h0 : (j.val : H → ℂ) (ι separatingDiagonal) = 0 := Complex.ext he.symm hValid.2
    have hz := (zero j).mp ((complexAbsoluteRoot_separating_eq_zero_iff (H := H) ι hι _).mp h0)
    exact hj.elim hz.1 hz.2
  have black (j : H.root) (hj : j ∈ b.support) (hjp : j ≠ p.val) (hjq : j ≠ q.val) :
      (j : H → ℂ) (ι separatingDiagonal) = 0 := by
    let z : b.support := ⟨j, hj⟩
    apply (zero z).mpr _ separatingDiagonal
    exact ⟨fun h => hjp (congrArg Subtype.val (l.injective (h.trans hp.symm))),
      fun h => hjq (congrArg Subtype.val (l.injective (h.trans hq.symm)))⟩
  have pair := two_white_absolute_restrictions (H := H) ι hι b p.property q.property hne
    (positive p (Or.inl hp)) (positive q (Or.inr hq)) black
  have formula {u v : SplitDiagonal 3 →ₗ[ℝ] ℝ}
      (hu : ∀ a, (p.val : H → ℂ) (ι a) = (u a : ℂ))
      (hv : ∀ a, (q.val : H → ℂ) (ι a) = (v a : ℂ)) (j : b.support) (a : SplitDiagonal 3) :
      (j.val : H → ℂ) (ι a) = if l j = 0 then (u a : ℂ) else if l j = 5 then (v a : ℂ) else 0 := by
    split_ifs with h k
    · exact (congrArg (fun w : b.support => (w.val : H → ℂ) (ι a))
        (l.injective (h.trans hp.symm))).trans (hu a)
    · exact (congrArg (fun w : b.support => (w.val : H → ℂ) (ι a))
        (l.injective (k.trans hq.symm))).trans (hv a)
    · exact (zero j).mpr ⟨h, k⟩ a
  apply pair.elim
  · intro h
    exact ⟨l, hC, formula h.1 h.2⟩
  · intro hPair
    refine ⟨l.trans diagramFlip, fun i j => (hC i j).trans (diagramFlip_data.1 _ _).symm, ?_⟩
    intro j a
    refine (formula hPair.1 hPair.2 j a).trans ?_
    simp only [Equiv.trans_apply, diagramFlip_data.2.1, diagramFlip_data.2.2]
    by_cases h : l j = 0 <;> simp [h]

set_option maxHeartbeats 1000000 in
/-- The algebra admits the compatible absolute E IV diagram, with the
specified split-plane inclusion and all six restrictions. -/
theorem exists_native_eiv_base :
    ∃ (H : LieSubalgebra ℂ 𝔤C) (_c : H.IsCartanSubalgebra)
      (hs : complexifySubalgebra standardFrame.splitCartan ≤ H), finrank ℂ H = 6 ∧
      ∃ (b : (IsKilling.rootSystem H).Base) (label : b.support ≃ Fin 6),
        (∀ i j, b.cartanMatrix i j = CartanMatrix.E 6 (label i) (label j)) ∧
        ∀ j : b.support, ∀ a, (j.val : H → ℂ) (complexCartanSplitInclusion H hs a) =
          if label j = 0 then (α a : ℂ) else if label j = 5 then (γ a : ℂ) else 0 := by
  apply exists_complexCartan_of_rank_six_containing_split.elim
  intro H dataH
  let := dataH.1
  let hs := dataH.2.2
  refine ⟨H, dataH.1, hs, dataH.2.1, ?_⟩
  let ι := complexCartanSplitInclusion H hs
  have hι := complexCartanSplitInclusion_val H hs
  apply (exists_compatibleAbsoluteBase (H := H) ι hι).elim
  intro b hb
  exact ⟨b, eivBase_of_compatible (H := H) dataH.2.1 ι hι b hb.2.1⟩

end FiniteMemory.Jordan.Native
