/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemoryTargets.PublicJordan
public import FiniteMemory.Capacity.SharpFamilies

@[expose] public section

noncomputable section

namespace FiniteMemoryTargets

open AlbertSequential FiniteMemory Module Matrix
open scoped FiniteMemory Quaternion

variable {N : ℕ} (Q : JordanSpace N)

/-- The matrix coordinates of the statement interface range over the entire Hermitian carrier. -/
theorem public_matrix_coordinates {K : Type*} [Ring K] [StarRing K] [Algebra ℝ K] [StarModule ℝ K]
    {n : ℕ} (h : matrixType Q K n) : Nonempty (HermitianMatrixCoordinates (publicData Q).product K n) := by
  obtain ⟨f, hf, hunit, hRange, hprod⟩ := h
  let e := (publicBasis N).equivFun
  let H := selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) K)
  let F : PublicHilbert N →ₗ[ℝ] H := (f.comp e.toLinearMap).codRestrict H fun x => by
    have hx : f (e x) ∈ Set.range f := ⟨e x, rfl⟩
    rw [hRange] at hx
    exact hx
  have hInj : Function.Injective F := fun _ _ hxy => e.injective (hf (congrArg Subtype.val hxy))
  have hSurj : Function.Surjective F := by
    intro X
    have hX : (X : Matrix (Fin n) (Fin n) K) ∈ Set.range f := by
      rw [hRange]
      exact X.property
    obtain ⟨x, hx⟩ := hX
    refine ⟨e.symm x, Subtype.ext ?_⟩
    change f (e (e.symm x)) = X.val
    rwa [e.apply_symm_apply]
  let c := LinearEquiv.ofBijective F ⟨hInj, hSurj⟩
  refine ⟨⟨c, ?_, fun x y => ?_⟩⟩
  · change f (e (publicData Q).unit) = 1
    exact (congrArg f (publicData_unit Q)).trans hunit
  · change f (e ((publicData Q).product.product x y)) = (1 / 2 : ℝ) •
      (f (e x) * f (e y) + f (e y) * f (e x))
    have hxy := hprod (e x) (e y)
    rw [← publicData_product Q x y, two_smul] at hxy
    linear_combination (norm := module) (1 / 2 : ℝ) • hxy

theorem public_spin_coordinates {m : ℕ} (h : spinType Q m) :
    Nonempty (SpinFactorCoordinates (publicData Q).product (PublicHilbert m)) := by
  obtain ⟨f, hunit, hprod⟩ := h
  let e := (publicBasis N).equivFun
  let w := (publicBasis m).equivFun
  let c := (e.trans f).trans ((LinearEquiv.refl ℝ ℝ).prodCongr w.symm)
  have hInner (u v : Space m) : inner ℝ (w.symm u) (w.symm v) = u ⬝ᵥ v := by
    have hh := orthonormalCoordinates_dot (EuclideanSpace.basisFun (Fin m) ℝ) (w.symm u) (w.symm v)
    change w (w.symm u) ⬝ᵥ w (w.symm v) = _ at hh
    simpa only [w.apply_symm_apply] using hh.symm
  refine ⟨⟨c, ?_, fun x y => ?_⟩⟩
  · change ((f (e (publicData Q).unit)).1, w.symm (f (e (publicData Q).unit)).2) = (1, 0)
    rw [publicData_unit, hunit, map_zero]
  · let a := f (e x)
    let b := f (e y)
    change ((f (e ((publicData Q).product.product x y))).1,
        w.symm (f (e ((publicData Q).product.product x y))).2) =
      (a.1 * b.1 + inner ℝ (w.symm a.2) (w.symm b.2), a.1 • w.symm b.2 + b.1 • w.symm a.2)
    rw [publicData_product, hprod]
    change (a.1 * b.1 + a.2 ⬝ᵥ b.2, w.symm (a.1 • b.2 + b.1 • a.2)) = _
    rw [hInner, map_add, map_smul, map_smul]

theorem public_matrix_least_embeddings (n : ℕ) (hn : 3 ≤ n) :
    (matrixType Q ℝ n ∨ matrixType Q ℂ n →
      IsLeast {d | Nonempty (FaithfulHermitianJordanEmbedding (publicData Q).product d)} n) ∧
    (matrixType Q (Quaternion ℝ) n →
      IsLeast {d | Nonempty (FaithfulHermitianJordanEmbedding (publicData Q).product d)} (2*n)) := by
  constructor
  · rintro (hr | hc)
    · obtain ⟨C⟩ := public_matrix_coordinates Q hr
      exact C.isLeast_real_embedding_dim (publicData_simple Q)
    · obtain ⟨C⟩ := public_matrix_coordinates Q hc
      exact C.isLeast_complex_embedding_dim (publicData_simple Q)
  · intro hq
    obtain ⟨C⟩ := public_matrix_coordinates Q hq
    exact C.isLeast_quaternionic_embedding_dim (by omega) (publicData_simple Q)

theorem public_spin_least_embeddings (m : ℕ) (hm : 2 ≤ m) (h : spinType Q m) :
    IsLeast {d | Nonempty (FaithfulHermitianJordanEmbedding (publicData Q).product d)} (2^(m/2)) := by
  obtain ⟨S⟩ := public_spin_coordinates Q h
  have hd : finrank ℝ (PublicHilbert m) = m := finrank_euclideanSpace_fin
  have hdim : 2 ≤ finrank ℝ (PublicHilbert m) := hd.symm ▸ hm
  simpa only [hd] using S.isLeast_embedding_dim hdim (publicData_simple Q)

end FiniteMemoryTargets
