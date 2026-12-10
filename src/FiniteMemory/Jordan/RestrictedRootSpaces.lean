module

public import FiniteMemory.Jordan.StructureDimensions
public import Mathlib.Algebra.DirectSum.Module

/-! The restricted root spaces, defined as joint eigenspaces of the
traceless elements `H_a`. -/

@[expose] public section
noncomputable section

open AlbertSequential Module
open scoped BigOperators DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan

def diagonalSum (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ i, a i
  map_add' a b := Finset.sum_add_distrib
  map_smul' r a := by
    change (∑ i, r • a i) = r • ∑ i, a i
    rw [Finset.smul_sum]

abbrev SplitDiagonal (n : ℕ) := (diagonalSum n).ker

abbrev OrderedFramePair (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≠ ij.2}

namespace EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)

local notation "L" => J.product.product

def diagonalLinear : (Fin n → ℝ) →ₗ[ℝ] E where
  toFun := F.diagonal
  map_add' a b := by simp only [diagonal, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp only [diagonal, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
    ← smul_smul, Finset.smul_sum]

theorem diagonal_injective : Function.Injective F.diagonal := by
  intro a b h
  funext i
  have he : a i • F.atom i = b i • F.atom i := by
    rw [← F.mul_diagonal_atom a i, ← F.mul_diagonal_atom b i, h]
  exact smul_left_injective ℝ (F.isAtom i).2.1 he

def diagonalLieMap : SplitDiagonal n →ₗ[ℝ] J.reducedStructureLie :=
  ((2 : ℝ) • (J.product.product.comp (F.diagonalLinear.comp (SplitDiagonal n).subtype))).codRestrict _
    fun a => (F.diagonalElement a.val a.property).property

def raiseSlot {i j : Fin n} : (F.slot i j) →ₗ[ℝ] J.reducedStructureLie :=
  ((L + ((LieAlgebra.ad ℝ (End ℝ E) (L (F.difference i j))).comp L)).comp (F.slot i j).subtype).codRestrict _
    fun z => (F.raiseElement z.property).property

theorem raiseElement_mem_range {i j : Fin n} {z : E} (hz : z ∈ F.slot i j) :
    F.raiseElement hz ∈ (F.raiseSlot (i := i) (j := j)).range :=
  ⟨⟨z, hz⟩, rfl⟩

def orderedRootSubmodule (ij : OrderedFramePair n) : Submodule ℝ J.reducedStructureLie :=
  (F.raiseSlot (i := ij.val.1) (j := ij.val.2)).range

theorem raiseSlot_injective {i j : Fin n} (hij : i ≠ j) : Function.Injective (F.raiseSlot (i := i) (j := j)) := by
  intro z w hw
  apply Subtype.ext
  have h := congrArg (fun X : J.reducedStructureLie => X.val (F.atom j)) hw
  change F.raise i j z.val (F.atom j) = F.raise i j w.val (F.atom j) at h
  rwa [F.raise_source hij z.property, F.raise_source hij w.property] at h

def restrictedWeightSpace (β : SplitDiagonal n →ₗ[ℝ] ℝ) : Submodule ℝ J.reducedStructureLie :=
  ⨅ a : SplitDiagonal n,
    (LieAlgebra.ad ℝ J.reducedStructureLie (F.diagonalLieMap a)).eigenspace (β a)

theorem mem_restrictedWeightSpace (β : SplitDiagonal n →ₗ[ℝ] ℝ) {Z : J.reducedStructureLie} :
    Z ∈ F.restrictedWeightSpace β ↔ ∀ a : SplitDiagonal n, ⁅F.diagonalLieMap a, Z⁆ = β a • Z := by
  simp only [restrictedWeightSpace, Submodule.mem_iInf, End.mem_eigenspace_iff, LieAlgebra.ad_apply]

theorem mem_zeroWeightSpace_iff_centralizes {Z : J.reducedStructureLie} :
    Z ∈ F.restrictedWeightSpace 0 ↔ F.CentralizesFrameDiagonal Z.val := by
  rw [F.mem_restrictedWeightSpace]
  simp only [LinearMap.zero_apply, zero_smul]
  constructor
  · intro h a ha
    exact congrArg (fun T : J.reducedStructureLie => T.val) (h ⟨a, ha⟩)
  · intro h a
    exact Subtype.ext (h a.val a.property)

def differenceWeight (i j : Fin n) : SplitDiagonal n →ₗ[ℝ] ℝ :=
  ((LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j).comp (SplitDiagonal n).subtype

theorem range_raiseSlot_le_restrictedWeightSpace {i j : Fin n} (hij : i ≠ j) :
    (F.raiseSlot (i := i) (j := j)).range ≤ F.restrictedWeightSpace (differenceWeight i j) := by
  rintro _ ⟨z, rfl⟩
  rw [F.mem_restrictedWeightSpace]
  intro a
  apply Subtype.ext
  exact F.raise_bracket_diagonal a.val hij z.property

end EuclideanJordanData.Frame

private theorem finrank_iSup_eq_sum_of_indep {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] {S : ι → Submodule ℝ V} (hS : iSupIndep S) :
    finrank ℝ (⨆ i, S i : Submodule ℝ V) = ∑ i, finrank ℝ (S i) := by
  classical
  rw [Submodule.iSup_eq_range_dfinsupp_lsum, LinearMap.finrank_range_of_inj hS.dfinsupp_lsum_injective]
  exact Module.finrank_directSum ℝ (fun i => ↥(S i))

private theorem complete_eigenspaces_of_dimension_sum {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] (T : End ℝ V) (weight : ι → ℝ) (hw : Function.Injective weight)
    (S : ι → Submodule ℝ V) (hS : ∀ i, S i ≤ T.eigenspace (weight i))
    (hdim : (∑ i, finrank ℝ (S i)) = finrank ℝ V) :
    (∀ i, T.eigenspace (weight i) = S i) ∧ (⨆ i, S i) = ⊤ ∧
      ∀ μ, T.HasEigenvalue μ → μ ∈ Set.range weight := by
  classical
  let A (i : ι) := T.eigenspace (weight i)
  have hA : iSupIndep A := T.eigenspaces_iSupIndep.comp hw
  have hi : iSupIndep S := hA.mono hS
  have hspan : (⨆ i, S i) = ⊤ := Submodule.eq_top_of_finrank_eq
    ((finrank_iSup_eq_sum_of_indep hi).trans hdim)
  have heq (i : ι) : A i = S i := by
    symm
    apply Submodule.eq_of_le_of_finrank_le (hS i)
    by_contra! ht
    have hl : (∑ j, finrank ℝ (S j)) < ∑ j, finrank ℝ (A j) :=
      Finset.sum_lt_sum (fun j _ => Submodule.finrank_mono (hS j)) ⟨i, Finset.mem_univ _, ht⟩
    rw [hdim, ← finrank_iSup_eq_sum_of_indep hA] at hl
    exact (not_lt_of_ge (Submodule.finrank_le _)) hl
  refine ⟨heq, hspan, fun μ hμ => ?_⟩
  by_contra hn
  have hAll : (⨆ ν ∈ Set.range weight, T.eigenspace ν) = ⊤ := by
    refine top_unique ?_
    rw [← hspan]
    apply iSup_le
    intro i
    exact (hS i).trans ((le_iSup (fun _ : weight i ∈ Set.range weight => T.eigenspace (weight i)) ⟨i, rfl⟩).trans
      (le_iSup (fun ν => ⨆ _ : ν ∈ Set.range weight, T.eigenspace ν) (weight i)))
  have hdis := T.eigenspaces_iSupIndep.disjoint_biSup hn
  rw [hAll, disjoint_top] at hdis
  exact hμ hdis

private theorem nonzero_inter_eigenfamily_of_invariant {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] (T : End ℝ V) (weight : ι → ℝ) (S : ι → Submodule ℝ V)
    (hE : ∀ i, T.eigenspace (weight i) = S i) (hSpan : (⨆ i, S i) = ⊤)
    (W : Submodule ℝ V) (hW : W ≠ ⊥) (hWInv : Set.MapsTo T W W) :
    ∃ i z, z ∈ W ∧ z ∈ S i ∧ z ≠ 0 := by
  classical
  by_contra! hnone
  let D (i : ι) : End ℝ V := T - weight i • 1
  have hD (i : ι) : Set.MapsTo (D i) W W := by
    intro x hx
    change T x - weight i • x ∈ W
    exact W.sub_mem (hWInv hx) (W.smul_mem _ hx)
  let R (i : ι) : End ℝ W := (D i).restrict (hD i)
  have hR (i : ι) : Function.Injective (R i) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    apply Subtype.ext
    have h := congrArg (fun x : W => x.val) hz
    change T z.val - weight i • z.val = 0 at h
    have he : z.val ∈ S i := (hE i) ▸ (End.mem_eigenspace_iff.mpr (sub_eq_zero.mp h))
    exact hnone i z.val z.property he
  have hAct {i : ι} {z : V} (hz : z ∈ S i) (j : ι) :
      D j z = (weight i - weight j) • z := by
    have he : T z = weight i • z := End.mem_eigenspace_iff.mp ((hE i).symm ▸ hz)
    change T z - weight j • z = _
    rw [he, sub_smul]
  have hActProd (l : List ι) {i : ι} {z : V} (hz : z ∈ S i) :
      (l.map D).prod z = (l.map (fun j => weight i - weight j)).prod • z := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, map_smul,
        hAct hz j, smul_smul, mul_comm]
  let l := (Finset.univ : Finset ι).toList
  have hZero : (l.map D).prod = 0 := by
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← hSpan]
    apply iSup_le
    intro i z hz
    apply LinearMap.mem_ker.mpr
    rw [hActProd l hz, List.prod_eq_zero, zero_smul]
    refine List.mem_map.mpr ⟨i, ?_, sub_self _⟩
    exact Finset.mem_toList.mpr (Finset.mem_univ _)
  have hTransfer (l' : List ι) (z : W) : ((l'.map R).prod z).val = (l'.map D).prod z.val := by
    induction l' with
    | nil => rfl
    | cons i l' ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      change D i (((l'.map R).prod z).val) = _
      rw [ih]
  have hInj (l' : List ι) : Function.Injective (l'.map R).prod := by
    induction l' with
    | nil => exact Function.injective_id
    | cons i l' ih => exact (hR i).comp ih
  obtain ⟨z, hz, hz0⟩ := W.ne_bot_iff.mp hW
  let z' : W := ⟨z, hz⟩
  have hkill : (l.map R).prod z' = 0 := by
    apply Subtype.ext
    rw [hTransfer, hZero]
    rfl
  exact hz0 (congrArg Subtype.val (hInj l (hkill.trans ((l.map R).prod.map_zero).symm)))

namespace Native

local notation "E" => Glennie.Albert
local notation "𝔤" => data.reducedStructureLie
local notation "L" => data.product.product

abbrev RootIndex := OrderedFramePair 3

abbrev rootSubmodule := standardFrame.orderedRootSubmodule

theorem finrank_rootSubmodule (ij : RootIndex) : finrank ℝ (rootSubmodule ij) = 8 := by
  unfold rootSubmodule EuclideanJordanData.Frame.orderedRootSubmodule
  rw [LinearMap.finrank_range_of_inj (standardFrame.raiseSlot_injective ij.property),
    slot_dimension _ _ ij.property]

theorem raiseSlot_mem_rootSubmodule (ij : RootIndex) (z : standardFrame.slot ij.val.1 ij.val.2) :
    standardFrame.raiseSlot z ∈ rootSubmodule ij := by
  unfold rootSubmodule EuclideanJordanData.Frame.orderedRootSubmodule
  exact ⟨z, rfl⟩

theorem finrank_splitDiagonal_three : finrank ℝ (SplitDiagonal 3) = 2 := by
  have hs : Function.Surjective (diagonalSum 3) := by
    intro r
    refine ⟨![r, 0, 0], ?_⟩
    simp [diagonalSum, Fin.sum_univ_three]
  have h := (diagonalSum 3).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  change 1 + finrank ℝ (SplitDiagonal 3) = 3 at h
  omega

private def fixedDerivationLieMap : frameFixedDerivations →ₗ[ℝ] 𝔤 :=
  (data.derivations.toSubmodule.subtype.comp frameFixedDerivations.subtype).codRestrict _
    fun D => data.derivation_mem_reducedStructureLie D.val.property

private def centralizerMap : frameFixedDerivations × SplitDiagonal 3 →ₗ[ℝ] 𝔤 :=
  fixedDerivationLieMap.comp (LinearMap.fst ℝ _ _) +
    (1 / 2 : ℝ) • standardFrame.diagonalLieMap.comp (LinearMap.snd ℝ _ _)

private theorem centralizerMap_apply (D : frameFixedDerivations) (a : SplitDiagonal 3) :
    (centralizerMap (D, a)).val = D.val.val + L (standardFrame.diagonal a.val) := by
  change D.val.val + (1 / 2 : ℝ) • ((2 : ℝ) • L (standardFrame.diagonal a.val)) = _
  module

private theorem centralizerMap_injective : Function.Injective centralizerMap := by
  rintro ⟨D, a⟩ ⟨D', a'⟩ h
  have hh := congrArg Subtype.val h
  rw [centralizerMap_apply, centralizerMap_apply] at hh
  obtain ⟨hD, ha⟩ := data.reducedStructure_decomposition_unique D.val.property D'.val.property hh
  exact Prod.ext (Subtype.ext (Subtype.ext hD)) (Subtype.ext (standardFrame.diagonal_injective ha))

set_option maxHeartbeats 800000 in
private theorem centralizer_eq_range : standardFrame.restrictedWeightSpace 0 = centralizerMap.range := by
  ext Z
  rw [standardFrame.mem_zeroWeightSpace_iff_centralizes, restricted_root_centralizer Z.property]
  constructor
  · rintro ⟨D, a, hD, ha, hsum⟩
    exact ⟨(⟨D, hD⟩, ⟨a, ha⟩), Subtype.ext ((centralizerMap_apply _ _).trans hsum.symm)⟩
  · rintro ⟨⟨D, a⟩, rfl⟩
    exact ⟨D.val, a.val, D.property, a.property, centralizerMap_apply _ _⟩

theorem finrank_restrictedWeightSpace_zero : finrank ℝ (standardFrame.restrictedWeightSpace 0) = 30 := by
  rw [centralizer_eq_range, LinearMap.finrank_range_of_inj centralizerMap_injective,
    Module.finrank_prod, finrank_frameFixedDerivations, finrank_splitDiagonal_three]

def restrictedRootFamilyWeight : Option RootIndex → SplitDiagonal 3 →ₗ[ℝ] ℝ
  | none => 0
  | some ij => EuclideanJordanData.Frame.differenceWeight ij.val.1 ij.val.2

def restrictedRootFamily : Option RootIndex → Submodule ℝ 𝔤
  | none => standardFrame.restrictedWeightSpace 0
  | some ij => rootSubmodule ij

theorem restrictedRootFamily_le_weightSpace (i : Option RootIndex) :
    restrictedRootFamily i ≤ standardFrame.restrictedWeightSpace (restrictedRootFamilyWeight i) := by
  cases i with
  | none => rfl
  | some ij => exact standardFrame.range_raiseSlot_le_restrictedWeightSpace ij.property

def separatingValues : Fin 3 → ℤ := ![3, 1, -4]

def separatingDiagonal : SplitDiagonal 3 :=
  ⟨fun i => (separatingValues i : ℝ), by
    change (∑ i : Fin 3, (separatingValues i : ℝ)) = 0
    norm_num [separatingValues, Fin.sum_univ_three]⟩

def separatingWeightInt : Option RootIndex → ℤ
  | none => 0
  | some ij => separatingValues ij.val.1 - separatingValues ij.val.2

private theorem separatingWeightInt_injective : Function.Injective separatingWeightInt := by decide

theorem separatingWeight_eq_intCast (i : Option RootIndex) :
    restrictedRootFamilyWeight i separatingDiagonal = (separatingWeightInt i : ℝ) := by
  cases i with
  | none => simp [restrictedRootFamilyWeight, separatingWeightInt]
  | some ij =>
    change (separatingValues ij.val.1 : ℝ) - (separatingValues ij.val.2 : ℝ) = _
    rw [separatingWeightInt, Int.cast_sub]

theorem separatingWeight_injective :
    Function.Injective (fun i => restrictedRootFamilyWeight i separatingDiagonal) := by
  intro i j h
  change restrictedRootFamilyWeight i separatingDiagonal = restrictedRootFamilyWeight j separatingDiagonal at h
  rw [separatingWeight_eq_intCast, separatingWeight_eq_intCast] at h
  exact separatingWeightInt_injective (Int.cast_injective h)

def separatingAdjoint : End ℝ 𝔤 :=
  LieAlgebra.ad ℝ 𝔤 (standardFrame.diagonalLieMap separatingDiagonal)

private theorem restrictedRootFamily_dimension_sum :
    (∑ i : Option RootIndex, finrank ℝ (restrictedRootFamily i)) = finrank ℝ 𝔤 := by
  rw [Fintype.sum_option, show finrank ℝ (restrictedRootFamily none) = 30 from finrank_restrictedWeightSpace_zero,
    finrank_reducedStructureLie]
  have hr (ij : RootIndex) : finrank ℝ (restrictedRootFamily (some ij)) = 8 := finrank_rootSubmodule ij
  have hc : Fintype.card RootIndex = 6 := by decide
  simp only [hr, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
  norm_num

theorem separatingAdjoint_complete :
    (∀ i, separatingAdjoint.eigenspace (restrictedRootFamilyWeight i separatingDiagonal) = restrictedRootFamily i) ∧
      (⨆ i, restrictedRootFamily i) = ⊤ ∧
      ∀ μ, separatingAdjoint.HasEigenvalue μ →
        μ ∈ Set.range (fun i => restrictedRootFamilyWeight i separatingDiagonal) :=
  complete_eigenspaces_of_dimension_sum separatingAdjoint _ separatingWeight_injective restrictedRootFamily
    (fun i => (restrictedRootFamily_le_weightSpace i).trans
      (iInf_le (fun a : SplitDiagonal 3 =>
        (LieAlgebra.ad ℝ 𝔤 (standardFrame.diagonalLieMap a)).eigenspace
          (restrictedRootFamilyWeight i a)) separatingDiagonal)) restrictedRootFamily_dimension_sum

theorem restrictedRootFamily_eq_weightSpace (i : Option RootIndex) :
    restrictedRootFamily i = standardFrame.restrictedWeightSpace (restrictedRootFamilyWeight i) := by
  refine le_antisymm (restrictedRootFamily_le_weightSpace i) ?_
  rw [← separatingAdjoint_complete.1 i]
  exact iInf_le _ separatingDiagonal

theorem restrictedRootFamily_iSup_eq_top : (⨆ i, restrictedRootFamily i) = ⊤ :=
  separatingAdjoint_complete.2.1

theorem restrictedRootFamily_iSupIndep : iSupIndep restrictedRootFamily := by
  have h := separatingAdjoint.eigenspaces_iSupIndep.comp separatingWeight_injective
  exact h.mono fun i => (separatingAdjoint_complete.1 i).ge

theorem exists_restrictedRootComponent_in_invariantSubmodule (W : Submodule ℝ 𝔤) (hW : W ≠ ⊥)
    (hWInv : ∀ a : SplitDiagonal 3, ∀ Z ∈ W, ⁅standardFrame.diagonalLieMap a, Z⁆ ∈ W) :
    ∃ i Z, Z ∈ W ∧ Z ∈ restrictedRootFamily i ∧ Z ≠ 0 :=
  nonzero_inter_eigenfamily_of_invariant separatingAdjoint _ restrictedRootFamily
    separatingAdjoint_complete.1 restrictedRootFamily_iSup_eq_top W hW (hWInv separatingDiagonal · ·)

theorem restrictedWeightSpace_ne_bot_iff (β : SplitDiagonal 3 →ₗ[ℝ] ℝ) :
    standardFrame.restrictedWeightSpace β ≠ ⊥ ↔ β ∈ Set.range restrictedRootFamilyWeight := by
  constructor
  · intro h
    obtain ⟨Z, hZ, hz0⟩ := (standardFrame.restrictedWeightSpace β).ne_bot_iff.mp h
    have hz := (standardFrame.mem_restrictedWeightSpace β).mp hZ
    have he : separatingAdjoint.HasEigenvalue (β separatingDiagonal) := by
      apply (separatingAdjoint.eigenspace (β separatingDiagonal)).ne_bot_iff.mpr
      exact ⟨Z, End.mem_eigenspace_iff.mpr (hz separatingDiagonal), hz0⟩
    obtain ⟨i, hi⟩ := separatingAdjoint_complete.2.2 _ he
    change restrictedRootFamilyWeight i separatingDiagonal = β separatingDiagonal at hi
    have hZi : Z ∈ restrictedRootFamily i := by
      rw [← separatingAdjoint_complete.1 i, hi]
      exact End.mem_eigenspace_iff.mpr (hz separatingDiagonal)
    have hz' := (standardFrame.mem_restrictedWeightSpace (restrictedRootFamilyWeight i)).mp
      (restrictedRootFamily_le_weightSpace i hZi)
    refine ⟨i, ?_⟩
    ext a
    exact smul_left_injective ℝ hz0 ((hz' a).symm.trans (hz a))
  · rintro ⟨i, rfl⟩
    rw [← restrictedRootFamily_eq_weightSpace]
    intro h
    have he : finrank ℝ (restrictedRootFamily i) = 0 := by rw [h, finrank_bot]
    cases i with
    | none => exact (by decide : 30 ≠ 0) (finrank_restrictedWeightSpace_zero.symm.trans he)
    | some ij => exact (by decide : 8 ≠ 0) ((finrank_rootSubmodule ij).symm.trans he)

local notation "α" => EuclideanJordanData.Frame.differenceWeight (0 : Fin 3) 1
local notation "γ" => EuclideanJordanData.Frame.differenceWeight (1 : Fin 3) 2
local notation "η" => EuclideanJordanData.Frame.differenceWeight (0 : Fin 3) 2

theorem ordered_differenceWeight_pos_iff (a : SplitDiagonal 3) (ha : StrictAnti a.val) (i j : Fin 3) :
    0 < EuclideanJordanData.Frame.differenceWeight i j a ↔ i < j := by
  change 0 < a.val i - a.val j ↔ i < j
  exact sub_pos.trans ha.lt_iff_gt

def positiveRestrictedRoots (a : SplitDiagonal 3) : Set (SplitDiagonal 3 →ₗ[ℝ] ℝ) :=
  {β | standardFrame.restrictedWeightSpace β ≠ ⊥ ∧ 0 < β a}

theorem positiveRestrictedRoots_eq (a : SplitDiagonal 3) (ha : StrictAnti a.val) :
    positiveRestrictedRoots a = {α, γ, η} := by
  ext β
  change (standardFrame.restrictedWeightSpace β ≠ ⊥ ∧ 0 < β a) ↔ β ∈ ({α, γ, η} : Set _)
  rw [restrictedWeightSpace_ne_bot_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨i, rfl⟩, hpos⟩
    cases i with
    | none => simp [restrictedRootFamilyWeight] at hpos
    | some p =>
      obtain ⟨⟨i, j⟩, hij⟩ := p
      have hh := (ordered_differenceWeight_pos_iff a ha i j).mp hpos
      fin_cases i <;> fin_cases j <;> norm_num at hh <;> simp [restrictedRootFamilyWeight]
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨some ⟨(0, 1), by decide⟩, rfl⟩, (ordered_differenceWeight_pos_iff a ha 0 1).mpr (by decide)⟩
    · exact ⟨⟨some ⟨(1, 2), by decide⟩, rfl⟩, (ordered_differenceWeight_pos_iff a ha 1 2).mpr (by decide)⟩
    · exact ⟨⟨some ⟨(0, 2), by decide⟩, rfl⟩, (ordered_differenceWeight_pos_iff a ha 0 2).mpr (by decide)⟩

theorem positive_nonsimple_root_eq_sum : η = α + γ := by
  ext a
  change a.val 0 - a.val 2 = (a.val 0 - a.val 1) + (a.val 1 - a.val 2)
  ring

def simplePositiveRestrictedRoots (a : SplitDiagonal 3) : Set (SplitDiagonal 3 →ₗ[ℝ] ℝ) :=
  {β | β ∈ positiveRestrictedRoots a ∧
    ¬ ∃ μ ∈ positiveRestrictedRoots a, ∃ ν ∈ positiveRestrictedRoots a, β = μ + ν}

theorem simplePositiveRestrictedRoots_eq (a : SplitDiagonal 3) (ha : StrictAnti a.val) :
    simplePositiveRestrictedRoots a = {α, γ} := by
  have hlist := positiveRestrictedRoots_eq a ha
  have hα : α separatingDiagonal = 2 := by
    change (separatingValues 0 : ℝ) - (separatingValues 1 : ℝ) = 2
    norm_num [separatingValues]
  have hγ : γ separatingDiagonal = 5 := by
    change (separatingValues 1 : ℝ) - (separatingValues 2 : ℝ) = 5
    norm_num [separatingValues]
  have hη : η separatingDiagonal = 7 := by
    rw [positive_nonsimple_root_eq_sum, LinearMap.add_apply, hα, hγ]
    norm_num
  have hval {β : SplitDiagonal 3 →ₗ[ℝ] ℝ} (h : β ∈ positiveRestrictedRoots a) :
      β separatingDiagonal = 2 ∨ β separatingDiagonal = 5 ∨ β separatingDiagonal = 7 := by
    rw [hlist] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl
    · exact Or.inl hα
    · exact Or.inr (Or.inl hγ)
    · exact Or.inr (Or.inr hη)
  ext β
  change (β ∈ positiveRestrictedRoots a ∧
    ¬ ∃ μ ∈ positiveRestrictedRoots a, ∃ ν ∈ positiveRestrictedRoots a, β = μ + ν) ↔ β ∈ ({α, γ} : Set _)
  constructor
  · rintro ⟨hpos, hind⟩
    rw [hlist] at hpos
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpos ⊢
    rcases hpos with h | h | rfl
    · exact Or.inl h
    · exact Or.inr h
    · exact (hind ⟨α, by simp [hlist], γ, by simp [hlist], positive_nonsimple_root_eq_sum⟩).elim
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    have hβ : β separatingDiagonal = 2 ∨ β separatingDiagonal = 5 := by
      rcases h with rfl | rfl
      · exact Or.inl hα
      · exact Or.inr hγ
    refine ⟨by rw [hlist]; rcases h with rfl | rfl <;> simp, ?_⟩
    rintro ⟨μ, hμ, ν, hν, he⟩
    have hv := congrArg (fun ω : SplitDiagonal 3 →ₗ[ℝ] ℝ => ω separatingDiagonal) he
    change β separatingDiagonal = μ separatingDiagonal + ν separatingDiagonal at hv
    rcases hβ with hβ | hβ <;> rcases hval hμ with h2 | h2 | h2 <;>
      rcases hval hν with h3 | h3 | h3 <;> linarith

end Native
end FiniteMemory.Jordan
