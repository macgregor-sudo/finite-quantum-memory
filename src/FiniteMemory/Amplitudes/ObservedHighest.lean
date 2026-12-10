module

public import FiniteMemory.Amplitudes.JordanHighest
public import FiniteMemory.Amplitudes.ObservedWeights

@[expose] public section
noncomputable section
namespace FiniteMemory.BlockCorner.HermitianJordanConstituent
open FiniteMemory.Tools FiniteMemory.Amplitudes FiniteMemory.Jordan LieAlgebra LieModule Module
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {d : ℕ} {U : MatrixMap d} {hU : IsCP U} {hUU : U*U=U}
    {C : BlockCorner U hU hUU} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J : EuclideanJordanData E} {hJ : J.IsSimple}
    {D : QuotientDatum d E} {S : IntertwiningSemigroup D} {hF : U ∈ S.fiber}
    (B : C.HermitianJordanConstituent hJ S hF)

theorem action_irreducible (W : Submodule ℂ (EuclideanSpace ℂ (Fin (finrank ℂ B.W))))
    (hi : J.InvariantComplexSubspace B.action W) : W = ⊥ ∨ W = ⊤ := by
  let e := B.basis
  let s := C.blockRepresentation B.r B.k
  let r := restrictAction s B.W B.invariant
  let P := W.comap e.toLinearMap
  have hin (Z) : Set.MapsTo (r Z) P P := by
    intro v hv
    have h := hi Z hv
    change e (r Z (e.symm (e v))) ∈ W at h
    rwa [e.symm_apply_apply] at h
  have hm : P.map e.toLinearMap = W := Submodule.map_comap_eq_of_surjective e.surjective _
  rcases irreducibleIn_restriction s B.W B.invariant B.irreducible P hin with h|h
  · exact Or.inl (by simpa [h] using hm.symm)
  · exact Or.inr (by simpa [h,Submodule.map_top,e.range] using hm.symm)

theorem ordinaryHighestOnObservedBlock {n : ℕ} (F : J.Frame n) (hn : 0<n)
    [IsKilling ℂ (ℂ ⊗[ℝ] J.reducedStructureLie)]
    {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] J.reducedStructureLie)} [H.IsCartanSubalgebra]
    (base : (IsKilling.rootSystem H).Base)
    (iota : ∀ a : Fin n → ℝ, (∑ i, a i = 0) → H)
    (hiota : ∀ a ha, (iota a ha : ℂ ⊗[ℝ] J.reducedStructureLie) = 1 ⊗ₜ[ℝ] F.diagonalElement a ha)
    (hchamber : ∀ a ha, Antitone a → ∀ j ∈ base.support, 0 ≤ (((IsKilling.rootSystem H).root j) (iota a ha)).re) :
    EuclideanJordanData.Frame.HasFirstHighest B.action base iota hn ∧
      finrank ℂ B.W ≤ C.blockSize B.k ∧ C.blockSize B.k ≤ d := by
  let : Nontrivial B.W := Submodule.nontrivial_iff_ne_bot.mpr B.irreducible.1
  let : Nontrivial (EuclideanSpace ℂ (Fin (finrank ℂ B.W))) := B.basis.symm.toEquiv.nontrivial
  exact ⟨F.firstHighest_of_jordan B.action base iota hiota hchamber hn hJ B.compatible B.jordan.2.2 B.action_irreducible,B.dimension⟩

end FiniteMemory.BlockCorner.HermitianJordanConstituent
