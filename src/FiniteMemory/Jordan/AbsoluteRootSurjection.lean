module

public import FiniteMemory.Tools.AlbertCompatibleBase
public import FiniteMemory.Jordan.NativeComplexSimple

/-! Every nonzero restricted root is the restriction of an absolute root, that is, of a root of the
complexified Lie algebra. -/

public section
noncomputable section

namespace FiniteMemory.Jordan.Native

open LieAlgebra LieModule Module
open scoped TensorProduct

private theorem exists_root_evaluation_of_nonzero_eigenvalue
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L}
    [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    (x : H) {z : K} (hz : z ≠ 0)
    (he : (LieAlgebra.ad K L (x : L)).HasEigenvalue z) :
    ∃ α : H.root, (α : H → K) x = z := by
  by_contra h
  let A := LieAlgebra.ad K L (x : L)
  let S : Set K := {t | t ≠ z}
  let W : Submodule K L := ⨆ t ∈ S, A.eigenspace t
  have hW (t : K) (ht : t ∈ S) : A.eigenspace t ≤ W :=
    le_iSup_of_le t (le_iSup_of_le ht le_rfl)
  have hroot (t : H → K) : (rootSpace H t).toSubmodule ≤ A.eigenspace (t x) := by
    intro y hy
    exact End.mem_eigenspace_iff.mpr (IsKilling.lie_eq_smul_of_mem_rootSpace hy x)
  have hCartan : H.toLieSubmodule.toSubmodule ≤ W := by
    have hzero := hroot 0
    simp only [rootSpace_zero_eq] at hzero
    exact hzero.trans (hW 0 (Ne.symm hz))
  have hspan := congrArg LieSubmodule.toSubmodule (cartan_sup_iSup_rootSpace_eq_top H)
  simp only [LieSubmodule.sup_toSubmodule, LieSubmodule.iSup_toSubmodule,
    LieSubmodule.top_toSubmodule] at hspan
  have hTop : W = ⊤ := by
    apply top_unique
    rw [← hspan]
    refine sup_le hCartan (iSup₂_le fun α hα => (hroot α).trans (hW (α x) ?_))
    exact fun hαx => h ⟨⟨α, by simpa using hα⟩, hαx⟩
  have hd := A.eigenspaces_iSupIndep.disjoint_biSup (show z ∉ S from fun hn => hn rfl)
  change Disjoint (A.eigenspace z) W at hd
  rw [hTop, disjoint_top] at hd
  exact he hd

local notation "𝔤" => data.reducedStructureLie
local notation "𝔤C" => (ℂ ⊗[ℝ] 𝔤)

local instance nativeAbsoluteRootKilling : IsKilling ℂ 𝔤C := by
  let : IsSimple ℂ 𝔤C := isSimple_complexified_reducedStructureLie
  infer_instance

variable {H : LieSubalgebra ℂ 𝔤C} [H.IsCartanSubalgebra]
  (ι : SplitDiagonal 3 → H)
  (hι : ∀ a, (ι a : 𝔤C) = 1 ⊗ₜ[ℝ] standardFrame.diagonalLieMap a)

include hι in
/-- Every nonzero restricted root of the split plane, the span of the `H_a`, lifts to an absolute
root of a containing splitting Cartan, with equality on the entire real split plane. -/
theorem exists_complexAbsoluteRoot_restricting (ij : RootIndex) :
    ∃ α : H.root, ∀ a, (α : H → ℂ) (ι a) =
      (restrictedRootFamilyWeight (some ij) a : ℂ) := by
  let t : ℂ := (restrictedRootFamilyWeight (some ij) separatingDiagonal : ℂ)
  have ht : t ≠ 0 := by
    intro ht
    have hn : t = (restrictedRootFamilyWeight none separatingDiagonal : ℂ) := by
      simpa [restrictedRootFamilyWeight] using ht
    have hc := separatingWeight_injective (Complex.ofReal_injective hn)
    exact Option.some_ne_none _ hc
  have hne : restrictedRootFamily (some ij) ≠ ⊥ := by
    intro hh
    have hdim : finrank ℝ (restrictedRootFamily (some ij)) = 8 := finrank_rootSubmodule ij
    rw [hh, finrank_bot] at hdim
    norm_num at hdim
  obtain ⟨X, hX, hX₀⟩ := (Submodule.ne_bot_iff _).mp hne
  let Z : 𝔤C := 1 ⊗ₜ[ℝ] X
  have hZ₀ : Z ≠ 0 := by
    intro hZ
    apply hX₀
    apply LieComplexification.realInclusion_injective 𝔤
    simpa only [LieComplexification.realInclusion_apply, TensorProduct.tmul_zero] using hZ
  have hZ : Z ∈ (splitAdjointComplex separatingDiagonal).eigenspace t := by
    rw [separatingComplexEigenspace]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hX
  have he : (LieAlgebra.ad ℂ 𝔤C (ι separatingDiagonal : 𝔤C)).HasEigenvalue t := by
    rw [hι]
    exact End.hasEigenvalue_of_hasEigenvector ⟨hZ, hZ₀⟩
  obtain ⟨α, hα⟩ := exists_root_evaluation_of_nonzero_eigenvalue (ι separatingDiagonal) ht he
  obtain ⟨i, hi⟩ := complexAbsoluteRoot_restricts ι hι α
  have hidx : i = some ij :=
    separatingWeight_injective (Complex.ofReal_injective ((hi separatingDiagonal).symm.trans hα))
  exact ⟨α, hidx ▸ hi⟩

include hι in
/-- A nonzero real weight with a nonzero joint eigenspace is the full restriction
of an absolute root of any containing splitting Cartan. -/
theorem exists_complexAbsoluteRoot_of_restrictedWeightSpace_ne_bot
    (β : SplitDiagonal 3 →ₗ[ℝ] ℝ) (hβ : β ≠ 0)
    (hspace : standardFrame.restrictedWeightSpace β ≠ ⊥) :
    ∃ α : H.root, ∀ a, (α : H → ℂ) (ι a) = (β a : ℂ) := by
  obtain ⟨i, rfl⟩ := (restrictedWeightSpace_ne_bot_iff β).mp hspace
  cases i with
  | none => exact (hβ rfl).elim
  | some ij => exact exists_complexAbsoluteRoot_restricting ι hι ij

end FiniteMemory.Jordan.Native
