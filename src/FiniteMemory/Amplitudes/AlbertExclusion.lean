module

public import FiniteMemory.Amplitudes.ConeLieCorner
public import FiniteMemory.Amplitudes.DenseAlbertFixed
public import FiniteMemory.Tools.CornerAmplitude

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Tools FiniteMemory.Amplitudes FiniteMemory.Jordan Module
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory

theorem no_albert_denseSemigroup {d : ℕ} {D : QuotientDatum d Glennie.Albert}
    (S : IntertwiningSemigroup D) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ Glennie.Albert)
    (hd : (Native.data.coneGroup : Set (End ℝ Glennie.Albert)ˣ) ⊆
      relativeZariskiClosure b (S.units ⊓ Native.data.coneGroup : Subgroup _)) : False := by
  let : Nontrivial Glennie.Albert := ⟨⟨Native.data.unit,0,Native.isSimple.1⟩⟩
  let : LieAlgebra.HasTrivialRadical ℝ Native.data.reducedStructureLie :=
    Native.hasTrivialRadical_reducedStructureLie
  let J := Native.data
  let G := operatorGroup J.coneGroup
  let e := (LieEquiv.ofEq J.reducedStructureLie (endLieAlgebra J.coneGroup)
    (congrArg SetLike.coe (J.endLieAlgebra_coneGroup_eq Native.isSimple).symm)).trans
    (operatorTangentEquiv J.coneGroup)
  let : FiniteDimensional ℝ (operatorSubgroupLie G) := finiteDimensional_operatorSubgroupLie G
  let : LieAlgebra.IsKilling ℝ (operatorSubgroupLie G) := e.isKilling
  let : TopologicalSpace (End ℝ Glennie.Albert)ˣ := endUnitTopology
  have hset : (G : Set _) = (endUnitToContinuous (V := Glennie.Albert)) '' (J.coneGroup : Set (End ℝ Glennie.Albert)ˣ) := by
    ext g
    constructor
    · intro hg
      exact ⟨endUnitToContinuous.symm g,hg,endUnitToContinuous.apply_symm_apply g⟩
    · rintro ⟨g,hg,rfl⟩
      change endUnitToContinuous.symm (endUnitToContinuous g) ∈ J.coneGroup
      simpa using hg
  have hc : IsConnected (G : Set (Glennie.Albert →L[ℝ] Glennie.Albert)ˣ) := by
    rw [hset]
    exact J.coneGroup_isConnected.image _
      (continuous_induced_dom : Continuous (endUnitToContinuous (V := Glennie.Albert))).continuousOn
  let : ConnectedSpace G := isConnected_iff_connectedSpace.mp hc
  obtain ⟨U, hF, hUU, hrank, ⟨C⟩⟩ := S.exists_least_rank_blockCorner
  obtain ⟨r, _, hr⟩ := C.exists_tracelessLieAction S hF hrank b J.coneGroup J.coneGroup_isClosed hd
  apply C.no_albert_matrixLieLift S hF (r.comp e.toLieHom)
  intro Z x
  obtain ⟨y,hy,hq⟩ := hr (e Z) x
  exact ⟨y,hy,hq.trans (operatorTangentEquiv_apply J.coneGroup _ _)⟩

namespace Chains
open FiniteMemory.Albert

theorem no_nineLetter_paddedSemigroup {r : ℕ} {D : QuotientDatum r Glennie.Albert}
    (P : IntertwiningSemigroup D)
    (h : ∀ (w : List NineLetter) (ell : ℕ), w.length = 6*ell → ∀ t : ℝ, 0 < t →
      t • (hilbertFutureMap w).toLinearMap ∈ P.projected) : False :=
  no_albert_denseSemigroup P (Module.finBasis ℝ Glennie.Albert)
    (nineLetter_coneGroup_le_recurrent_inter _ P h)

theorem nineLetter_no_finite_CPRealization {d : ℕ} (C : CPRealization nineLetterLaw d) : False := by
  obtain ⟨_,_,P,h⟩ := exists_nineLetter_fixedSemigroup C
  exact no_nineLetter_paddedSemigroup P h

theorem nineLetter_no_stationaryStream (d : ℕ) :
    ¬ (stationaryStreamSet nineLetterLaw d).Nonempty := by
  intro hs
  obtain ⟨_,_,P,_,_,_,h⟩ := exists_nineLetter_recurrentSemigroup_of_stream hs
  exact no_nineLetter_paddedSemigroup P h

theorem nineLetter_exists_nonfitting_horizon {d : ℕ} (hd : 0 < d) :
    ∃ L, 1 ≤ L ∧ ¬ ChainFits (WordLaw.distributionAt nineLetterLaw nineLetterLaw_normalized L).mass d := by
  by_contra! h
  exact nineLetter_no_stationaryStream d (stationaryStreamSet_nonempty _ _ hd h)

end Chains
end FiniteMemory

namespace FiniteMemory

theorem no_albert_CPRealization_of_minimal_dense {A : Type*} {p : WordLaw A} {d : ℕ}
    (L : LinearModel p Glennie.Albert) (minimal : L.Minimal)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ Glennie.Albert)
    (dense : L.DenseWordUnitsIn b Native.data.coneGroup) (C : CPRealization p d) : False := by
  obtain ⟨T⟩ := exists_compressedRealization C L minimal
  apply no_albert_denseSemigroup T.semigroup b
  change (Native.data.coneGroup : Set _) ⊆ relativeZariskiClosure b
    (T.semigroup.projected.units ⊓ Native.data.coneGroup : Subgroup _)
  rwa [T.projected_eq]

end FiniteMemory
