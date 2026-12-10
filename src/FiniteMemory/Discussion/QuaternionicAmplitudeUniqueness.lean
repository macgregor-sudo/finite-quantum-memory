module

public import FiniteMemory.Discussion.QuaternionicHighestWeights
public import FiniteMemory.Discussion.TypeAUpperHighest
public import FiniteMemory.Amplitudes.JordanHighest

/-! For each compatible Cartan and chamber, the quaternionic defining representation is the unique
irreducible representation with the required highest restricted weight. -/

@[expose] public section
noncomputable section

open scoped Quaternion FiniteMemory BigOperators Matrix TensorProduct
open Module LieAlgebra LieAlgebra.SpecialLinear LieModule TauCeti FiniteMemory.Jordan FiniteMemory.Tools
open FiniteMemory.Amplitudes
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {r : ℕ} (C : HermitianMatrixCoordinates J.product ℍ[ℝ] (r+1))
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

local notation "N" => Fin (r+1)
local notation "D" => Fin (2*r+2)
local notation "SL" => sl D ℂ
set_option hygiene false in
local notation "L" => (ℂ ⊗[ℝ] J.reducedStructureLie)

private theorem quaternionicPair_monotone : Monotone (quaternionicPair (r+1)) := by
  intro a b hab
  change (quaternionicPair (r+1) a).val ≤ (quaternionicPair (r+1) b).val
  rw [quaternionicPair_val,quaternionicPair_val]
  exact Nat.div_le_div_right hab

variable [IsKilling ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The half-weight representation is the literal defining complex quaternionic module.
The Cartan and its positive chamber are arbitrary compatible choices on the frame. -/
theorem quaternionic_halfWeight_module_unique (hJ : J.IsSimple) (hr : 2 ≤ r)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (base : (IsKilling.rootSystem H).Base)
    (iota : ∀ a : N → ℝ, (∑ i, a i = 0) → H)
    (hiota : ∀ a ha, (iota a ha : L) = 1 ⊗ₜ[ℝ] C.diagonalFrame.diagonalElement a ha)
    (hchamber : ∀ a ha, Antitone a → ∀ j ∈ base.support,
      0 ≤ (((IsKilling.rootSystem H).root j) (iota a ha)).re)
    (hs : EuclideanJordanData.Frame.HasFirstHighest s base iota (by omega)) :
    ∃ u : V ≃ₗ[ℂ] (D → ℂ), ∀ Z : L, ∀ x : V,
      u ((complexifyLieHom s) Z x) =
        (C.quaternionicOrderedConeComplexification hJ (by omega) Z).val.mulVec (u x) := by
  classical
  let f := complexifyLieHom s
  let G := C.quaternionicOrderedConeComplexification hJ (by omega)
  let p : SL →ₗ⁅ℂ⁆ End ℂ V := f.comp G.symm.toLieHom
  let : LieRingModule L V := LieRingModule.compLieHom V f
  let : LieModule ℂ L V := LieModule.compLieHom V f
  obtain ⟨hir,μ,v,hv,_,hres⟩ := hs
  let : LieModule.IsIrreducible ℂ L V := hir
  have hgen : LieSubmodule.lieSpan ℂ L ({v} : Set V) = ⊤ :=
    lieSpan_singleton_eq_top_of_ne_zero hv.ne_zero
  have hp (A : SL) (x : V) : p A x = f (G.symm A) x := rfl
  have hir' (W : Submodule ℂ V) (hW : ∀ A : SL, Set.MapsTo (p A) W W) : W = ⊥ ∨ W = ⊤ := by
    let Q : LieSubmodule ℂ L V := {
      toSubmodule := W
      lie_mem := by
        intro Z x hx
        change f Z x ∈ W
        have h := hW (G Z) hx
        rwa [hp, LieEquiv.symm_apply_apply] at h }
    exact (IsSimpleOrder.eq_bot_or_eq_top Q).imp
      (fun h => congrArg LieSubmodule.toSubmodule h) (fun h => congrArg LieSubmodule.toSubmodule h)
  have hDiag (a : N → ℝ) (ha : ∑ i, a i = 0) :
      G (iota a ha : L) = (pairedSplitCartan a ha).val := by
    rw [hiota]
    exact Subtype.ext (C.quaternionicOrderedConeComplexification_frameDiagonal hJ (by omega) a ha)
  have hAct (a : N → ℝ) (ha : ∑ i, a i = 0) :
      p (pairedSplitCartan a ha).val = f (iota a ha : L) := by
    change f (G.symm (pairedSplitCartan a ha).val) = _
    rw [← hDiag a ha,LieEquiv.symm_apply_apply]
  have hres0 (a : N → ℝ) (ha : ∑ i, a i = 0) : μ (iota a ha) = (a 0 : ℂ) := by
    have h := hres a ha
    have hz : (⟨0,by omega⟩ : N) = 0 := Fin.ext rfl
    simpa only [hz] using h
  have hbound (a : N → ℝ) (ha : ∑ i, a i = 0) (haord : Antitone a) (z : ℂ)
      (hz : (p (pairedSplitCartan a ha).val).HasEigenvalue z) : z.re ≤ a 0 := by
    rw [hAct] at hz
    have h := eigenvalue_le_highest_at_chamber base (iota a ha)
      (hchamber a ha haord) hv hgen z hz
    rwa [hres0,Complex.ofReal_re] at h
  let a : N → ℝ := quaternionicExtremeTest r
  have ha : ∑ i, a i = 0 := quaternionicExtremeTest_trace
  have a₀ : a 0 = 1 := by
    have h : (0 : N) ≠ Fin.last r := by
      intro h
      have hh := congrArg Fin.val h
      simp only [Fin.val_zero,Fin.val_last] at hh
      omega
    simp [a,quaternionicExtremeTest,Pi.single_apply,h]
  have heig : (p (pairedSplitCartan a ha).val).HasEigenvalue (1 : ℂ) := by
    apply End.hasEigenvalue_of_hasEigenvector
    refine ⟨End.mem_eigenspace_iff.mpr ?_,hv.ne_zero⟩
    rw [hAct]
    exact (hv.lie_eq_smul (iota a ha)).trans (by rw [hres0,a₀,Complex.ofReal_one])
  have hAord : Antitone a := quaternionicExtremeTest_antitone (by omega)
  obtain ⟨ν,w,hw,hν,hd,hu⟩ := typeA_highestVector_of_topDiagonal p (pairedSplitCartan a ha)
    (fun i => a (quaternionicPair (r+1) i)) rfl (hAord.comp_monotone quaternionicPair_monotone)
    1 (by simpa using heig) (fun z hz => a₀ ▸ hbound a ha hAord z hz)
  let b : N → ℝ := quaternionicEndTest r
  have hb : ∑ i, b i = 0 := quaternionicEndTest_trace
  have b₀ : b 0 = 1 := by
    have h : (0 : N) ≠ Fin.last r := by
      intro h
      have hh := congrArg Fin.val h
      simp only [Fin.val_zero,Fin.val_last] at hh
      omega
    simp [b,quaternionicEndTest,Pi.single_apply,h]
  have hνb : (ν (pairedSplitCartan b hb)).re ≤ 1 := by
    rw [← b₀]
    apply hbound b hb quaternionicEndTest_antitone
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr (hd _),hw⟩
  have hν0 : ν = specialLinearFundamentalWeight (2*r+1) ℂ 0 :=
    quaternionicOrdinaryHighest_unique hr ν (typeA_simpleCoroot_integral p ν w hw hd hu)
      (by simpa [a] using hν) hνb
  have hd' (A : specialLinearDiagonalCartan (2*r+1) ℂ) :
      p A.val w = specialLinearEpsilon (2*r+1) ℂ (0 : D) A • w := by
    rw [typeA_firstCoordinate_eq_fundamental,← hν0]
    exact hd A
  obtain ⟨u,hu⟩ := typeA_standard_module_unique p hir' w hw hd' hu
  refine ⟨u,fun Z x => ?_⟩
  have h := hu (G Z) x
  rwa [hp,LieEquiv.symm_apply_apply] at h

end FiniteMemory.HermitianMatrixCoordinates
