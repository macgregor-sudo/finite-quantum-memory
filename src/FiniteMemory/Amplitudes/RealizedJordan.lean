module

public import FiniteMemory.Amplitudes.JordanBlock
public import FiniteMemory.Amplitudes.ConeLieCorner
public import FiniteMemory.Tools.CornerAmplitude
public import FiniteMemory.Corner.Compression

@[expose] public section
noncomputable section
open AlbertSequential FiniteMemory.Tools FiniteMemory.Amplitudes Module
open scoped Matrix Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.BlockCorner

variable {d : ℕ} {U : MatrixMap d} {hU : IsCP U} {hUU : U * U = U}
    (C : BlockCorner U hU hUU)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {J : Jordan.EuclideanJordanData E}
    {n : ℕ} {D : QuotientDatum d E}

theorem exists_reducedMatrixLieLift (hJ : J.IsSimple) (S : IntertwiningSemigroup D)
    (hF : U ∈ S.fiber) (hrank : ∀ T ∈ S.fiber, endomorphismRank U ≤ endomorphismRank T)
    (b : Basis ι ℝ E) (hd : (J.coneGroup : Set (End ℝ E)ˣ) ⊆
      relativeZariskiClosure b (S.units ⊓ J.coneGroup : Subgroup _)) :
    ∃ r : J.reducedStructureLie →ₗ⁅ℝ⁆ C.algebra, (∀ Z k, Matrix.trace (r Z k) = 0) ∧
      ∀ (Z : J.reducedStructureLie) (x : C.reachable D), ∃ y : C.reachable D,
        (∀ k, y.val k = r Z k * x.val k + x.val k * (r Z k)ᴴ) ∧
        C.quotient S hF y = Z.val (C.quotient S hF x) := by
  let : Nontrivial E := ⟨⟨J.unit,0,hJ.1⟩⟩
  let : LieAlgebra.HasTrivialRadical ℝ J.reducedStructureLie := J.reducedStructure_hasTrivialRadical hJ
  let G := operatorGroup J.coneGroup
  let e := (LieEquiv.ofEq J.reducedStructureLie (endLieAlgebra J.coneGroup)
    (congrArg SetLike.coe (J.endLieAlgebra_coneGroup_eq hJ).symm)).trans (operatorTangentEquiv J.coneGroup)
  let : FiniteDimensional ℝ (operatorSubgroupLie G) := finiteDimensional_operatorSubgroupLie G
  let : LieAlgebra.IsKilling ℝ (operatorSubgroupLie G) := e.isKilling
  let : TopologicalSpace (End ℝ E)ˣ := endUnitTopology
  have hset : (G : Set _) = (endUnitToContinuous (V := E)) '' (J.coneGroup : Set (End ℝ E)ˣ) := by
    ext g
    constructor
    · intro hg
      exact ⟨endUnitToContinuous.symm g,hg,endUnitToContinuous.apply_symm_apply g⟩
    · rintro ⟨g,hg,rfl⟩
      change endUnitToContinuous.symm (endUnitToContinuous g) ∈ J.coneGroup
      simpa using hg
  have hc : IsConnected (G : Set (E →L[ℝ] E)ˣ) := by
    rw [hset]
    exact J.coneGroup_isConnected.image _
      (continuous_induced_dom : Continuous (endUnitToContinuous (V := E))).continuousOn
  let : ConnectedSpace G := isConnected_iff_connectedSpace.mp hc
  obtain ⟨r,ht,hr⟩ := C.exists_tracelessLieAction S hF hrank b J.coneGroup J.coneGroup_isClosed hd
  refine ⟨r.comp e.toLieHom,fun Z => ht (e Z),fun Z x => ?_⟩
  obtain ⟨y,hy,hq⟩ := hr (e Z) x
  exact ⟨y,hy,hq.trans (operatorTangentEquiv_apply J.coneGroup _ _)⟩

theorem exists_irreducibleJordan_of_dense (F : J.Frame n) (hn : 2 ≤ n) (hJ : J.IsSimple)
    (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (hrank : ∀ T ∈ S.fiber, endomorphismRank U ≤ endomorphismRank T)
    (b : Basis ι ℝ E) (hd : (J.coneGroup : Set (End ℝ E)ˣ) ⊆
      relativeZariskiClosure b (S.units ⊓ J.coneGroup : Subgroup _)) :
    ∃ (r : J.reducedStructureLie →ₗ⁅ℝ⁆ C.algebra) (k : Fin C.blockCount)
      (W : Submodule ℂ (Fin (C.blockSize k) → ℂ))
      (hi : ∀ Z, Set.MapsTo (C.blockRepresentation r k Z) W W),
      (∀ Z k, Matrix.trace (r Z k) = 0) ∧
      (∀ (Z : J.reducedStructureLie) (x : C.reachable D), ∃ y : C.reachable D,
        (∀ k, y.val k = r Z k * x.val k + x.val k * (r Z k)ᴴ) ∧
        C.quotient S hF y = Z.val (C.quotient S hF x)) ∧
      IrreducibleIn (C.blockRepresentation r k) W ∧ finrank ℂ W ≤ C.blockSize k ∧ C.blockSize k ≤ d ∧
      let φ := J.representationCandidate hJ (restrictAction (C.blockRepresentation r k) W hi)
      Function.Injective φ ∧ φ J.unit = 1 ∧ J.PreservesJordanProduct φ := by
  obtain ⟨r,ht,hl⟩ := C.exists_reducedMatrixLieLift hJ S hF hrank b hd
  obtain ⟨k,W,hi,hir,hh⟩ := C.exists_irreducibleJordan_of_matrixLieLift F hn hJ S hF r hl
  exact ⟨r,k,W,hi,ht,hl,hir,hh⟩

end FiniteMemory.BlockCorner
