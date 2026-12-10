/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Stationary.SymmetricConeLocalGroup
public import JordanIdealOrthogonal

@[expose] public section

noncomputable section

open AlbertSequential Module
namespace FiniteMemory

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace GeometricSymmetricCone

variable {C : Set E} (S : GeometricSymmetricCone C)

include S

/-- Koecher–Vinberg existence on the original real Hilbert space. -/
theorem exists_jordanData : ∃ J : Jordan.EuclideanJordanData E, J.cone = C := by
  obtain ⟨e, he, hfix⟩ := S.exists_interior_fixed_by_orthogonal
  let D : CartanEvaluation (lieAlgebra C) e := ⟨S.lieAlgebra_one_mem,
    ⟨S.generatorEvaluation_injective he, S.generatorEvaluation_surjective e he hfix⟩,
    fun _ hX hsk => S.skew_fixes_of_orthogonal_fixed e hfix hX hsk⟩
  exact ⟨D.jordanData, D.jordanData_cone_eq S.isClosed he S.selfDual
    (fun _ hX => S.exp_mapsTo_interior hX)⟩

end GeometricSymmetricCone

/-- An irreducible open cone is never linearly isomorphic to a product of two symmetric cones
on nontrivial spaces. -/
def IsIrreducibleCone (Ω : Set E) : Prop :=
  ∀ (F G : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [Nontrivial F] [Nontrivial G] (K : Set F) (L : Set G),
    GeometricSymmetricCone K → GeometricSymmetricCone L →
    ∀ f : E ≃ₗ[ℝ] F × G, ¬ ∀ x, f x ∈ interior K ×ˢ interior L ↔ x ∈ Ω

namespace Jordan.EuclideanJordanData

theorem cone_is_geometricSymmetric (J : EuclideanJordanData E) : GeometricSymmetricCone J.cone where
  selfDual := J.product.squareCone_self_dual J.associative_inner
  solid := ⟨J.unit, J.unit_mem_interiorCone⟩
  homogeneous := fun _ hx _ hy => J.interiorCone_homogeneous hx hy

theorem rank_le_carrier_finrank (J : EuclideanJordanData E) : J.rank ≤ finrank ℝ E := by
  obtain ⟨F, _, _⟩ := J.spectral_resolution_at_rank J.unit
  have hOrth : Pairwise fun i j => inner ℝ (F.atom i) (F.atom j) = 0 := by
    intro i j hij
    rw [← (F.isAtom i).1, J.associative_inner, F.orthogonal i j hij, inner_zero_right]
  have hIndep := linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun i => (F.isAtom i).2.1) hOrth
  simpa only [Fintype.card_fin] using hIndep.fintype_card_le_finrank

theorem rank_ge_two_iff_finrank_ge_two (J : EuclideanJordanData E) (hS : J.IsSimple) :
    2 ≤ J.rank ↔ 2 ≤ finrank ℝ E := by
  refine ⟨fun h => h.trans J.rank_le_carrier_finrank, fun hd => ?_⟩
  have hrpos := rank_pos_of_simple hS
  by_contra! h
  have hr1 : J.rank = 1 := by omega
  have hD := (J.rankOneCoordinates hr1).finrank_eq
  rw [Module.finrank_self] at hD
  omega

theorem isSimple_of_irreducible_cone [Nontrivial E] (J : EuclideanJordanData E)
    (hC : IsIrreducibleCone J.interiorCone) : J.IsSimple := by
  have hu : J.unit ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hux := J.product.unit_left x
    rw [show J.product.unit = 0 from h, map_zero, LinearMap.zero_apply] at hux
    exact hx hux.symm
  refine ⟨hu, fun I hI => ?_⟩
  by_contra! hbad
  have hI0 : I ≠ ⊥ := hbad.1
  have hK0 : Iᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hbad.2
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  let : Nontrivial I := ⟨⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
  let : Nontrivial Iᗮ := ⟨⟨⟨y, hy⟩, 0, fun h => hy0 (congrArg Subtype.val h)⟩⟩
  have hK := J.product.isJordanIdeal_orthogonal J.associative_inner I hI
  let Q : EuclideanJordanData I := ⟨J.product.orthogonalIdealProduct J.associative_inner I hI,
    J.product.orthogonalIdealProduct_inner J.associative_inner I hI⟩
  let R : EuclideanJordanData Iᗮ := ⟨J.product.orthogonalIdealProduct J.associative_inner Iᗮ hK,
    J.product.orthogonalIdealProduct_inner J.associative_inner Iᗮ hK⟩
  let f : E ≃ₗ[ℝ] I × Iᗮ := (I.prodEquivOfIsCompl Iᗮ I.isCompl_orthogonal).symm
  let F := f.toContinuousLinearEquiv.toHomeomorph
  have hSq (a : I) (b : Iᗮ) : f.symm (Q.product.product a a, R.product.product b b) =
      J.product.product (f.symm (a, b)) (f.symm (a, b)) := by
    change J.product.product a.val a.val + J.product.product b.val b.val =
      J.product.product (a.val + b.val) (a.val + b.val)
    have hz := J.product.ideal_orthogonal_product_zero J.associative_inner I hI a.val b.val a.property b.property
    simp only [map_add, LinearMap.add_apply, J.product.commutative b.val a.val, hz, add_zero, zero_add]
  have hSq' (a : I) (b : Iᗮ) :
      f (J.product.product (f.symm (a, b)) (f.symm (a, b))) = (Q.product.product a a, R.product.product b b) :=
    (congrArg f (hSq a b).symm).trans (f.apply_symm_apply _)
  have hclosed : F ⁻¹' (Q.cone ×ˢ R.cone) = J.cone := by
    ext z
    change f z ∈ Q.cone ×ˢ R.cone ↔ z ∈ J.cone
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨f.symm (a, b), f.injective ?_⟩
      rw [hSq']
      exact Prod.ext ha hb
    · rintro ⟨w, rfl⟩
      have h := hSq' (f w).1 (f w).2
      rw [Prod.mk.eta, f.symm_apply_apply] at h
      rw [h]
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hopen : F ⁻¹' (interior Q.cone ×ˢ interior R.cone) = J.interiorCone := by
    rw [← interior_prod_eq, F.preimage_interior, hclosed]
    rfl
  exact hC I Iᗮ Q.cone R.cone Q.cone_is_geometricSymmetric R.cone_is_geometricSymmetric f
    (fun z => Set.ext_iff.mp hopen z)

end Jordan.EuclideanJordanData

namespace GeometricSymmetricCone

variable {C : Set E} (S : GeometricSymmetricCone C)

include S

/-- Every irreducible symmetric cone of dimension at least two has a simple presentation
of rank at least two. The dimension guard excludes the one-dimensional symmetric ray. -/
theorem exists_conePresentation (hC : IsIrreducibleCone (interior C)) (hd : 2 ≤ finrank ℝ E) :
    Nonempty (ConePresentation (interior C)) := by
  let : Nontrivial E := finrank_pos_iff.mp (show 0 < finrank ℝ E by omega)
  obtain ⟨J, hJ⟩ := S.exists_jordanData
  have hi : J.interiorCone = interior C := congrArg interior hJ
  have hS : J.IsSimple := J.isSimple_of_irreducible_cone (by rwa [hi])
  exact ⟨⟨J, hi, hS, (J.rank_ge_two_iff_finrank_ge_two hS).mpr hd⟩⟩

/-- The arbitrary-cone classification with the identity-component determinant-one group. -/
theorem finite_iff_not_albert_cone (hC : IsIrreducibleCone (interior C)) (hd : 2 ≤ finrank ℝ E)
    {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι] {p : WordLaw A}
    (L : LinearModel p E) (b : Basis ι ℝ E)
    (dense : L.DenseWordUnitsIn b (connectedDetOneConeGroup (interior C))) (minimal : L.Minimal)
    (letters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ),
      0 < c ∧ g ∈ connectedDetOneConeGroup (interior C) ∧ L.letter a = c • g.val)
    (hN : p.Normalized) (hS : p.Stationary) :
    (∃ d, Nonempty (CPRealization p d)) ↔ ¬ IsAlbertCone (interior C) := by
  obtain ⟨P⟩ := S.exists_conePresentation hC hd
  exact P.finite_iff_not_albert_cone L b dense minimal letters hN hS

end GeometricSymmetricCone
end FiniteMemory
