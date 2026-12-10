module

public import FiniteMemory.Amplitudes.IrreducibleJordan
public import FiniteMemory.Amplitudes.AlbertCorner

@[expose] public section
noncomputable section
open AlbertSequential FiniteMemory.Amplitudes Module
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.BlockCorner

variable {d : ℕ} {U : MatrixMap d} {hU : IsCP U} {hUU : U * U = U}
    (C : BlockCorner U hU hUU)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Jordan.EuclideanJordanData E} {n : ℕ} {D : QuotientDatum d E}

def blockRepresentation (r : J.reducedStructureLie →ₗ⁅ℝ⁆ C.algebra) (k : Fin C.blockCount) :=
  ((Matrix.toLinAlgEquiv' (n := Fin (C.blockSize k)) (R := ℂ)).restrictScalars ℝ).toAlgHom.toLieHom.comp
    (((Pi.evalAlgHom ℝ (fun i => ComplexMatrix (C.blockSize i)) k).toLieHom).comp r)

theorem exists_irreducibleJordan_of_matrixLieLift (F : J.Frame n) (hn : 2 ≤ n) (hJ : J.IsSimple)
    (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (r : J.reducedStructureLie →ₗ⁅ℝ⁆ C.algebra)
    (lift : ∀ (Z : J.reducedStructureLie) (x : C.reachable D),
      ∃ y : C.reachable D, (∀ k, y.val k = r Z k * x.val k + x.val k * (r Z k)ᴴ) ∧
          C.quotient S hF y = Z.val (C.quotient S hF x)) :
    ∃ (k : Fin C.blockCount) (W : Submodule ℂ (Fin (C.blockSize k) → ℂ))
      (hi : ∀ Z, Set.MapsTo (C.blockRepresentation r k Z) W W),
      IrreducibleIn (C.blockRepresentation r k) W ∧ finrank ℂ W ≤ C.blockSize k ∧
      C.blockSize k ≤ d ∧
      let φ := J.representationCandidate hJ (restrictAction (C.blockRepresentation r k) W hi)
      Function.Injective φ ∧ φ J.unit = 1 ∧ J.PreservesJordanProduct φ := by
  classical
  let s := C.blockRepresentation r
  have hl (Z : J.reducedStructureLie) (x : C.reachable D) :
      ∃ y : C.reachable D, (y : C.algebra) =
        congruenceGenerator (Jordan.EuclideanJordanData.Frame.actionMatrix s Z) x ∧
          C.quotient S hF y = Z.val (C.quotient S hF x) := by
    obtain ⟨y,hy,hq⟩ := lift Z x
    refine ⟨y,funext fun k => ?_,hq⟩
    have hm : (s k Z).toMatrix' = r Z k := LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _
    change y.val k = (s k Z).toMatrix' * x.val k + x.val k * ((s k Z).toMatrix')ᴴ
    simpa only [hm] using hy k
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let a := Jordan.EuclideanJordanData.Frame.differenceCoefficients i j
  have ha := Jordan.EuclideanJordanData.Frame.differenceCoefficients_sum i j
  have hdiff : i ≠ j := by simp [i,j]
  have hz : (F.diagonalElement a ha).val ≠ 0 := by
    intro h
    have hh := LinearMap.congr_fun h (F.atom i)
    change (2:ℝ) • J.product.product (F.diagonal a) (F.atom i) = 0 at hh
    rw [F.mul_diagonal_atom] at hh
    have ht := congrArg J.trace hh
    norm_num [a,Jordan.EuclideanJordanData.Frame.differenceCoefficients,hdiff,
      J.trace_atom (F.isAtom i)] at ht
  obtain ⟨k,μ,hμ,he⟩ := F.exists_block_eigenvalue_of_ne_zero hJ i s (C.reachable D)
    (C.quotient S hF) (C.quotient_surjective S hF) hl a ha hz
  have hs := F.frameUpperBound_of_blockLift s hJ i (C.reachable D) (C.quotient S hF) hl
    C.trace D.u (fun _ h hn => (C.trace_pos_of_ne_zero h hn).ne') (C.quotient_trace S hF)
    (C.start D) (C.start_posDef S hF) k
  obtain ⟨W,hi,hir,hdata⟩ := F.exists_irreducibleJordan_of_attainment (by omega) hJ (s k) hs a ha hμ he
  refine ⟨k,W,hi,hir,?_,?_,hdata⟩
  · simpa using Submodule.finrank_le W
  · exact (Finset.single_le_sum (f := C.blockSize) (fun i _ => Nat.zero_le _) (Finset.mem_univ k)).trans C.blockSize_sum

end FiniteMemory.BlockCorner
