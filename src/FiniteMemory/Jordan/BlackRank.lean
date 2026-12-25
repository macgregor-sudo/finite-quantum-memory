/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Jordan.AbsoluteRootSurjection
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! At least two absolute simple roots have nonzero restriction to the split plane, the span of the
`H_a`. Absolute roots are those of the complexified Lie algebra, not the restricted ones. -/

@[expose] public section

noncomputable section

open Module

namespace FiniteMemory.Jordan.EIV

variable {J K H W : Type*} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup W] [Module K W] {P : RootPairing J K (Dual K H) H} [P.IsRootSystem]

/-- Any subset of simple roots whose complement is killed by a surjective linear map contains
at least as many roots as the target dimension. -/
theorem finrank_le_card_simpleSupport_of_surjective (b : P.Base)
    (T : Dual K H →ₗ[K] W) (hT : Function.Surjective T) (p : b.support → Prop) [DecidablePred p]
    (hzero : ∀ i : b.support, ¬ p i → T (P.root i.val) = 0) :
    finrank K W ≤ (Finset.univ.filter p).card := by
  classical
  let U := Finset.univ.filter p
  let g (i : b.support) : W := T (P.root i.val)
  let B := U.image g
  have hSpan : Submodule.span K (Set.range g) = ⊤ := by
    have he : g = T ∘ b.toWeightBasis := by
      funext i
      change T (P.root i.val) = T (b.toWeightBasis i)
      rw [b.toWeightBasis_apply]
    rw [he, Set.range_comp, ← Submodule.map_span, b.toWeightBasis.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr hT]
  have hB : Submodule.span K (B : Set W) = ⊤ := by
    apply top_unique
    rw [← hSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : p i
    · exact Submodule.subset_span (show g i ∈ B from
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    · change T (P.root i.val) ∈ Submodule.span K (B : Set W)
      rw [hzero i hi]
      exact Submodule.zero_mem _
  have hCard := finrank_span_finset_le_card (R := K) B
  rw [Set.finrank, hB, finrank_top] at hCard
  exact hCard.trans (Finset.card_image_le : B.card ≤ U.card)

end FiniteMemory.Jordan.EIV

namespace FiniteMemory.Jordan.Native

open LieAlgebra LieModule
open scoped TensorProduct Classical

local notation "𝔤C" => (ℂ ⊗[ℝ] data.reducedStructureLie)

local instance nativeHeightKilling : IsKilling ℂ 𝔤C := by
  let : IsSimple ℂ 𝔤C := isSimple_complexified_reducedStructureLie
  infer_instance

variable {H : LieSubalgebra ℂ 𝔤C} [H.IsCartanSubalgebra]
  (ι : SplitDiagonal 3 → H)
  (hι : ∀ a, (ι a : 𝔤C) = 1 ⊗ₜ[ℝ] standardFrame.diagonalLieMap a)

/-- The ordered split direction on which the two positive restricted simple roots both have value one. -/
def heightDiagonal : SplitDiagonal 3 :=
  ⟨![(1 : ℝ), 0, -1], by norm_num [diagonalSum, Fin.sum_univ_three]⟩

theorem heightDiagonal_antitone : Antitone heightDiagonal.val := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [heightDiagonal]

def heightFunctional : Dual ℂ H →+ ℝ :=
  Complex.reAddGroupHom.comp (LinearMap.applyₗ (R := ℂ) (ι heightDiagonal)).toAddMonoidHom

omit [H.IsCartanSubalgebra] in
theorem heightFunctional_apply (f : Dual ℂ H) : heightFunctional ι f = (f (ι heightDiagonal)).re := rfl

private def firstProbe : SplitDiagonal 3 :=
  ⟨![(2 / 3 : ℝ), -1 / 3, -1 / 3], by norm_num [diagonalSum, Fin.sum_univ_three]⟩

private def secondProbe : SplitDiagonal 3 :=
  ⟨![(1 / 3 : ℝ), 1 / 3, -2 / 3], by norm_num [diagonalSum, Fin.sum_univ_three]⟩

private def twoProbes : Dual ℂ H →ₗ[ℂ] ℂ × ℂ :=
  (LinearMap.applyₗ (R := ℂ) (ι firstProbe)).prod (LinearMap.applyₗ (R := ℂ) (ι secondProbe))

include hι in
private theorem twoProbes_surjective : Function.Surjective (twoProbes ι) := by
  let i : RootIndex := ⟨(0, 1), by decide⟩
  let j : RootIndex := ⟨(1, 2), by decide⟩
  obtain ⟨α, hα⟩ := exists_complexAbsoluteRoot_restricting ι hι i
  obtain ⟨γ, hγ⟩ := exists_complexAbsoluteRoot_restricting ι hι j
  let P := IsKilling.rootSystem H
  have hu : twoProbes ι (P.root α) = (1, 0) := by
    apply Prod.ext
    · change (P.root α) (ι firstProbe) = 1
      rw [IsKilling.rootSystem_root_apply, hα firstProbe]
      norm_num [i, firstProbe, restrictedRootFamilyWeight, EuclideanJordanData.Frame.differenceWeight]
    · change (P.root α) (ι secondProbe) = 0
      rw [IsKilling.rootSystem_root_apply, hα secondProbe]
      norm_num [i, secondProbe, restrictedRootFamilyWeight, EuclideanJordanData.Frame.differenceWeight]
  have hv : twoProbes ι (P.root γ) = (0, 1) := by
    apply Prod.ext
    · change (P.root γ) (ι firstProbe) = 0
      rw [IsKilling.rootSystem_root_apply, hγ firstProbe]
      norm_num [j, firstProbe, restrictedRootFamilyWeight, EuclideanJordanData.Frame.differenceWeight]
    · change (P.root γ) (ι secondProbe) = 1
      rw [IsKilling.rootSystem_root_apply, hγ secondProbe]
      norm_num [j, secondProbe, restrictedRootFamilyWeight, EuclideanJordanData.Frame.differenceWeight]
  rintro ⟨a, b⟩
  refine ⟨a • P.root α + b • P.root γ, ?_⟩
  simp [map_add, map_smul, hu, hv]

private theorem heightWeight_cases (i : Option RootIndex) :
    let w := restrictedRootFamilyWeight i heightDiagonal
    w = -2 ∨ w = -1 ∨ (w = 0 ∧ i = none) ∨ w = 1 ∨ w = 2 := by
  cases i with
  | none => simp [restrictedRootFamilyWeight]
  | some i =>
    rcases i with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> norm_num at hab <;>
      norm_num [restrictedRootFamilyWeight, heightDiagonal, EuclideanJordanData.Frame.differenceWeight]

include hι in
theorem heightFunctional_root_cases (α : H.root) :
    let w := heightFunctional ι ((IsKilling.rootSystem H).root α)
    w = -2 ∨ w = -1 ∨ w = 0 ∨ w = 1 ∨ w = 2 := by
  obtain ⟨i, hi⟩ := complexAbsoluteRoot_restricts ι hι α
  have he : heightFunctional ι ((IsKilling.rootSystem H).root α) = restrictedRootFamilyWeight i heightDiagonal := by
    rw [heightFunctional_apply, IsKilling.rootSystem_root_apply, hi heightDiagonal, Complex.ofReal_re]
  rw [he]
  rcases heightWeight_cases i with h | h | ⟨h, _⟩ | h | h
  all_goals simp [h]

include hι in
/-- A root has height value zero exactly when it vanishes on the full split plane. -/
theorem heightFunctional_eq_zero_iff_on_split (α : H.root) :
    heightFunctional ι ((IsKilling.rootSystem H).root α) = 0 ↔ ∀ a, (α : H → ℂ) (ι a) = 0 := by
  refine ⟨fun hz a => ?_, fun hz => ?_⟩
  · obtain ⟨i, hi⟩ := complexAbsoluteRoot_restricts ι hι α
    rw [heightFunctional_apply, IsKilling.rootSystem_root_apply, hi heightDiagonal, Complex.ofReal_re] at hz
    have hi0 : i = none := by
      rcases heightWeight_cases i with h | h | ⟨_, h⟩ | h | h
      · linarith
      · linarith
      · exact h
      · linarith
      · linarith
    simp [hi a, hi0, restrictedRootFamilyWeight]
  · rw [heightFunctional_apply, IsKilling.rootSystem_root_apply, hz heightDiagonal, Complex.zero_re]

include hι in
/-- The two independent simple restrictions force at least two nonzero absolute simple
values at the height diagonal. -/
theorem two_le_card_nonzero_simple_at_heightDiagonal (b : (IsKilling.rootSystem H).Base) :
    2 ≤ (Finset.univ.filter (fun j : b.support =>
      heightFunctional ι ((IsKilling.rootSystem H).root j.val) ≠ 0)).card := by
  let P := IsKilling.rootSystem H
  let p (j : b.support) := heightFunctional ι (P.root j.val) ≠ 0
  have hzero (j : b.support) (hj : ¬ p j) : twoProbes ι (P.root j.val) = 0 := by
    have hz := (heightFunctional_eq_zero_iff_on_split ι hι j.val).mp (not_not.mp hj)
    apply Prod.ext
    · change (P.root j.val) (ι firstProbe) = 0
      rw [IsKilling.rootSystem_root_apply, hz firstProbe]
    · change (P.root j.val) (ι secondProbe) = 0
      rw [IsKilling.rootSystem_root_apply, hz secondProbe]
  have h := EIV.finrank_le_card_simpleSupport_of_surjective b (twoProbes ι)
    (twoProbes_surjective ι hι) p hzero
  simpa only [Module.finrank_prod, Module.finrank_self] using h

include hι in
/-- These are the root-value premises of the marked Cartan classification. -/
theorem heightFunctional_marking_premises (b : (IsKilling.rootSystem H).Base)
    (hCompat : ∀ a : SplitDiagonal 3, Antitone a.val → ∀ j ∈ b.support,
      0 ≤ ((j : H → ℂ) (ι a)).re ∧ ((j : H → ℂ) (ι a)).im = 0) :
    (∀ α : H.root, heightFunctional ι ((IsKilling.rootSystem H).root α) ≤ 2) ∧
    (∀ j : b.support, heightFunctional ι ((IsKilling.rootSystem H).root j.val) = 0 ∨
      1 ≤ heightFunctional ι ((IsKilling.rootSystem H).root j.val)) ∧
    2 ≤ (Finset.univ.filter (fun j : b.support =>
      heightFunctional ι ((IsKilling.rootSystem H).root j.val) ≠ 0)).card := by
  refine ⟨?_, ?_, two_le_card_nonzero_simple_at_heightDiagonal ι hι b⟩
  · intro α
    rcases heightFunctional_root_cases ι hι α with h | h | h | h | h <;> linarith
  · intro j
    have hPos : 0 ≤ heightFunctional ι ((IsKilling.rootSystem H).root j.val) := by
      rw [heightFunctional_apply, IsKilling.rootSystem_root_apply]
      exact (hCompat heightDiagonal heightDiagonal_antitone j.val j.property).1
    rcases heightFunctional_root_cases ι hι j.val with h | h | h | h | h
    · linarith
    · linarith
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inr (by linarith)

end FiniteMemory.Jordan.Native
