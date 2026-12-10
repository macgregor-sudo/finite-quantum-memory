/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Amplitudes.IrreducibleJordan
public import FiniteMemory.Capacity.OperatorEmbedding
public import FiniteMemory.Tools.JordanEmbeddingAction

@[expose] public section

namespace FiniteMemory.Jordan.EuclideanJordanData

open AlbertSequential Amplitudes Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : EuclideanJordanData E}

private def preservingSubspace (W : Submodule ℂ V) : LieSubalgebra ℝ (End ℂ V) where
  carrier := {X | Set.MapsTo X W W}
  zero_mem' := fun _ _ => W.zero_mem
  add_mem' hX hY := fun _ hv => W.add_mem (hX hv) (hY hv)
  smul_mem' r _ hX := fun _ hv => W.smul_mem (r : ℂ) (hX hv)
  lie_mem' hX hY := fun _ hv => W.sub_mem (hX (hY hv)) (hY (hX hv))

private theorem exists_irreducibleEmbeddingBlock [Nontrivial V]
    (φ : E →ₗ[ℝ] End ℂ V) (hφ : J.PreservesJordanProduct φ) (hu : φ J.unit = 1)
    (hs : ∀ x, star (φ x) = φ x) :
    ∃ (W : Submodule ℂ V) (ψ : E →ₗ[ℝ] End ℂ W),
      W ≠ ⊥ ∧ (∀ x (v : W), (ψ x v).val = φ x v.val) ∧
      J.PreservesJordanProduct ψ ∧ ψ J.unit = 1 ∧ (∀ x, star (ψ x) = ψ x) ∧
      ∀ P : Submodule ℂ W, (∀ x, Set.MapsTo (ψ x) P P) → P = ⊥ ∨ P = ⊤ := by
  let K := LieSubalgebra.lieSpan ℝ (End ℂ V) (Set.range φ)
  obtain ⟨W, _, hW, hIrr⟩ := exists_irreducibleIn K.incl ⊤ top_ne_bot
    (fun _ _ _ => Submodule.mem_top)
  have hφW (x : E) : Set.MapsTo (φ x) W W :=
    hW ⟨φ x, LieSubalgebra.subset_lieSpan ⟨x, rfl⟩⟩
  let ψ : E →ₗ[ℝ] End ℂ W :=
    { toFun := fun x => (φ x).restrict (hφW x)
      map_add' := fun x y => LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (φ.map_add x y) v.val)
      map_smul' := fun r x => LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (φ.map_smul r x) v.val) }
  refine ⟨W, ψ, hIrr.1, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro x y
    apply LinearMap.ext
    intro v
    exact Subtype.ext (LinearMap.congr_fun (hφ x y) v.val)
  · apply LinearMap.ext
    intro v
    exact Subtype.ext (LinearMap.congr_fun hu v.val)
  · intro x
    apply (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp
    intro v w
    exact ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr (hs x)) v.val w.val
  · intro P hP
    let Q := P.map W.subtype
    have hQ : Q ≤ W := by
      rintro _ ⟨v, _, rfl⟩
      exact v.property
    have hφQ : ∀ x, Set.MapsTo (φ x) Q Q := by
      intro x v hv
      obtain ⟨w, hw, rfl⟩ := hv
      exact ⟨ψ x w, hP x hw, rfl⟩
    have hK : K ≤ preservingSubspace Q := LieSubalgebra.lieSpan_le.mpr (by
      rintro _ ⟨x, rfl⟩
      exact hφQ x)
    have hmap := Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective
    rcases hIrr.2 Q hQ (fun Z => hK Z.property) with h | h
    · exact Or.inl (hmap (h.trans (Submodule.map_bot W.subtype).symm))
    · apply Or.inr
      apply hmap
      rwa [Submodule.map_top, Submodule.range_subtype]

variable (J)

set_option backward.isDefEq.respectTransparency false in
/-- Compress any unital Hermitian Jordan embedding to an irreducible invariant block.
The block carries a trace-zero action of the reduced structure Lie algebra.
The map `φ_s` associated with that action is exactly the compressed embedding. -/
theorem exists_irreducibleAction_of_hermitianEmbedding [Nontrivial V]
    (hJ : J.IsSimple) (φ : E →ₗ[ℝ] End ℂ V)
    (hφ : J.PreservesJordanProduct φ) (hu : φ J.unit = 1) (hHerm : ∀ x, star (φ x) = φ x) :
    ∃ (W : Submodule ℂ V) (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ W),
      W ≠ ⊥ ∧ (∀ P : Submodule ℂ W, J.InvariantComplexSubspace s P → P = ⊥ ∨ P = ⊤) ∧
      (∀ Z, LinearMap.trace ℂ W (s Z) = 0) ∧ J.CompatibleHermitian s ∧
      Function.Injective (J.representationCandidate hJ s) ∧
      J.PreservesJordanProduct (J.representationCandidate hJ s) ∧
      ∀ x (v : W), ((J.representationCandidate hJ s x) v).val = φ x v.val := by
  obtain ⟨W, ψ, hW, hψW, hψ, hψu, hψs, hIrr⟩ := exists_irreducibleEmbeddingBlock φ hφ hu hHerm
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
  obtain ⟨s, htr, hc, he, _⟩ := exists_compatibleAction_of_irreducibleEmbedding hJ ψ hψ hψu hψs hIrr
  refine ⟨W, s, hW, ?_, htr, hc, he.symm ▸ J.injective_of_preservesJordanProduct hJ hψ hψu,
    he.symm ▸ hψ, he.symm ▸ hψW⟩
  intro P hP
  apply hIrr
  intro x v hv
  rw [← he, J.representationCandidate_apply]
  change (2 : ℝ) • s (J.centeredMultiplication hJ x) v + J.unitCoefficient x • v ∈ P
  exact P.add_mem (P.smul_mem (2 : ℂ) (hP _ hv)) (P.smul_mem (J.unitCoefficient x : ℂ) hv)

/-- A faithful Hermitian matrix embedding read as Hermitian operators in the standard
orthonormal basis. -/
noncomputable def matrixEmbeddingOperator {d : ℕ} (e : FaithfulHermitianJordanEmbedding J.product d) :
    E →ₗ[ℝ] End ℂ (EuclideanSpace ℂ (Fin d)) :=
  let f := (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin d) ℂ)).toAlgEquiv.symm
  (f.restrictScalars ℝ).toLinearMap.comp e.map

theorem matrixEmbeddingOperator_unit {d : ℕ} (e : FaithfulHermitianJordanEmbedding J.product d) :
    J.matrixEmbeddingOperator e J.unit = 1 := by
  let f := LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin d) ℂ)
  change f.symm (e.map J.unit) = _
  rw [e.unit, map_one]

theorem matrixEmbeddingOperator_preserves {d : ℕ} (e : FaithfulHermitianJordanEmbedding J.product d) :
    J.PreservesJordanProduct (J.matrixEmbeddingOperator e) := by
  intro x y
  let g := (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin d) ℂ)).toAlgEquiv.symm
  let f := g.restrictScalars ℝ
  change f (e.map (J.product.product x y)) =
    (1 / 2 : ℝ) • (f (e.map x) * f (e.map y) + f (e.map y) * f (e.map x))
  rw [e.jordan, map_smul, map_add, map_mul, map_mul]

theorem matrixEmbeddingOperator_star {d : ℕ} (e : FaithfulHermitianJordanEmbedding J.product d) (x : E) :
    star (J.matrixEmbeddingOperator e x) = J.matrixEmbeddingOperator e x := by
  let f := LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin d) ℂ)
  apply f.injective
  change f (star (f.symm (e.map x))) = f (f.symm (e.map x))
  rw [map_star, f.apply_symm_apply]
  exact e.hermitian x

end FiniteMemory.Jordan.EuclideanJordanData
