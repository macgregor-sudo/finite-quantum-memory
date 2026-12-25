module

public import FiniteMemory.Amplitudes.CartanCompatibility

@[expose] public section
noncomputable section
open AlbertSequential FiniteMemory.Tools FiniteMemory.Amplitudes Module Set
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Amplitudes

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {V H : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]

def transportAction (g : V ≃ₗ[ℂ] H) (s : L →ₗ⁅ℝ⁆ End ℂ V) : L →ₗ⁅ℝ⁆ End ℂ H :=
  ((g.conjAlgEquiv ℂ).restrictScalars ℝ).toAlgHom.toLieHom.comp s

end FiniteMemory.Amplitudes

namespace FiniteMemory.BlockCorner

variable {d : ℕ} {U : MatrixMap d} {hU : IsCP U} {hUU : U * U = U}
    (C : BlockCorner U hU hUU)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Jordan.EuclideanJordanData E} {D : QuotientDatum d E}

structure HermitianJordanConstituent (hJ : J.IsSimple) (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber) where
  r : J.reducedStructureLie →ₗ⁅ℝ⁆ C.algebra
  traceless : ∀ Z k, Matrix.trace (r Z k) = 0
  intertwines : ∀ (Z : J.reducedStructureLie) (x : C.reachable D), ∃ y : C.reachable D,
    (∀ k, y.val k = r Z k * x.val k + x.val k * (r Z k)ᴴ) ∧ C.quotient S hF y = Z.val (C.quotient S hF x)
  k : Fin C.blockCount
  W : Submodule ℂ (Fin (C.blockSize k) → ℂ)
  invariant : ∀ Z, Set.MapsTo (C.blockRepresentation r k Z) W W
  irreducible : IrreducibleIn (C.blockRepresentation r k) W
  dimension : finrank ℂ W ≤ C.blockSize k ∧ C.blockSize k ≤ d
  basis : W ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ W))
  compatible : J.CompatibleHermitian (transportAction basis (restrictAction (C.blockRepresentation r k) W invariant))
  jordan : let φ := J.representationCandidate hJ
              (transportAction basis (restrictAction (C.blockRepresentation r k) W invariant))
           Function.Injective φ ∧ φ J.unit = 1 ∧ J.PreservesJordanProduct φ

/-- A given lift of the Lie algebra action to the blocks is the one used in the irreducible
constituent obtained. -/
theorem exists_hermitianJordanConstituent_of_lift {n : ℕ} (F : J.Frame n) (hn : 2 ≤ n) (hJ : J.IsSimple)
    (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (r : J.reducedStructureLie →ₗ⁅ℝ⁆ C.algebra) (ht : ∀ Z k, Matrix.trace (r Z k) = 0)
    (hl : ∀ (Z : J.reducedStructureLie) (x : C.reachable D), ∃ y : C.reachable D,
      (∀ k, y.val k = r Z k * x.val k + x.val k * (r Z k)ᴴ) ∧
        C.quotient S hF y = Z.val (C.quotient S hF x)) :
    ∃ B : C.HermitianJordanConstituent hJ S hF, B.r = r := by
  obtain ⟨k,W,hi,hir,hnw,hnd,hf,hu,hp⟩ := C.exists_irreducibleJordan_of_matrixLieLift F hn hJ S hF r hl
  let s := C.blockRepresentation r k
  let sW := restrictAction s W hi
  let φ := J.representationCandidate hJ sW
  obtain ⟨e,he⟩ := J.compatibleCoordinates_of_irreducibleJordan hJ s W hi hir hf hp
  let α := (e.conjAlgEquiv ℂ).restrictScalars ℝ
  let sH := transportAction e sW
  let ψ := J.representationCandidate hJ sH
  have hψ (x : E) : ψ x = α (φ x) := by
    change J.representationCandidate hJ sH x = α (J.representationCandidate hJ sW x)
    rw [J.representationCandidate_apply,J.representationCandidate_apply,map_add,map_smul,map_smul,map_one]
    rfl
  have hv (x : E) (v : W) : ψ x (e v) = e (φ x v) := by
    rw [hψ]
    change e (φ x (e.symm (e v))) = _
    rw [e.symm_apply_apply]
  have hs (x : E) : (ψ x).IsSymmetric := by
    intro v w
    obtain ⟨v,rfl⟩ := e.surjective v
    obtain ⟨w,rfl⟩ := e.surjective w
    rw [hv,hv]
    exact he x v w
  refine ⟨⟨r,ht,hl,k,W,hi,hir,⟨hnw,hnd⟩,e,J.compatibleHermitian_of_candidate_symmetric hJ sH hs,?_,?_,?_⟩,rfl⟩
  · intro x y hxy
    exact hf (α.injective (by simpa only [hψ] using (show ψ x = ψ y from hxy)))
  · exact J.representationCandidate_unit hJ sH
  · intro x y
    change ψ _ = (1/2:ℝ) • (ψ x * ψ y + ψ y * ψ x)
    rw [hψ,hψ,hψ,hp,map_smul,map_add,map_mul,map_mul]

theorem exists_hermitianJordanConstituent {n : ℕ} (F : J.Frame n) (hn : 2 ≤ n) (hJ : J.IsSimple)
    (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (hrank : ∀ T ∈ S.fiber, endomorphismRank U ≤ endomorphismRank T)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (hd : (J.coneGroup : Set (End ℝ E)ˣ) ⊆ relativeZariskiClosure b (S.units ⊓ J.coneGroup : Subgroup _)) :
    Nonempty (C.HermitianJordanConstituent hJ S hF) := by
  obtain ⟨r,ht,hl⟩ := C.exists_reducedMatrixLieLift hJ S hF hrank b hd
  obtain ⟨B,_⟩ := C.exists_hermitianJordanConstituent_of_lift F hn hJ S hF r ht hl
  exact ⟨B⟩

end FiniteMemory.BlockCorner

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (J : EuclideanJordanData E) {A : Type*} {p : WordLaw A} {d n : ℕ}

theorem realization_contains_hermitianJordanConstituent (F : J.Frame n) (hn : 2 ≤ n) (hJ : J.IsSimple)
    (L : LinearModel p E) (hL : L.Minimal) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (hd : L.DenseWordUnitsIn b J.coneGroup) (Q : CPRealization p d) :
    ∃ T : CompressedRealization Q L, T.dim ≤ d ∧ ∀ (U : MatrixMap T.dim) (hF : U ∈ T.semigroup.fiber)
      (hUU : U*U=U) (_hrank : ∀ Y ∈ T.semigroup.fiber, endomorphismRank U ≤ endomorphismRank Y)
      (C : BlockCorner U (T.semigroup.cp (g := 1) hF) hUU),
      Nonempty (C.HermitianJordanConstituent hJ T.semigroup hF) := by
  obtain ⟨T⟩ := exists_compressedRealization Q L hL
  refine ⟨T,T.dim_le,fun U hF hUU hrank C => C.exists_hermitianJordanConstituent F hn hJ T.semigroup hF hrank b ?_⟩
  change (J.coneGroup : Set _) ⊆ relativeZariskiClosure b (T.semigroup.projected.units ⊓ J.coneGroup : Subgroup _)
  rwa [T.projected_eq]

end FiniteMemory.Jordan.EuclideanJordanData
