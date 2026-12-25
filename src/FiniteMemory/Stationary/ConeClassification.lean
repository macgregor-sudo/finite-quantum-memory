/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Capacity.SharpFamilies
public import FiniteMemory.Jordan.ConeCorrespondence
public import FiniteMemory.Jordan.Speciality
public import FiniteMemory.Stationary.Criterion

@[expose] public section

noncomputable section

namespace FiniteMemory

open AlbertSequential Module Jordan Tools

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def linearSetAutomorphisms (Ω : Set E) : Subgroup ((End ℝ E)ˣ) where
  carrier := {g | ∀ x, g.val x ∈ Ω ↔ x ∈ Ω}
  one_mem' := by intro x; rfl
  mul_mem' {g h} hg hh := fun x => (hg (h.val x)).trans (hh x)
  inv_mem' {g} hg := by
    intro x
    have hx := hg ((g⁻¹).val x)
    change (g.val * (g⁻¹).val) x ∈ Ω ↔ _ at hx
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq_self] at hx
    exact hx.symm

local instance : TopologicalSpace ((End ℝ E)ˣ) := endUnitTopology
local instance : IsTopologicalGroup ((End ℝ E)ˣ) :=
  isTopologicalGroup_induced (endUnitToContinuous (V := E))

/-- The connected determinant-one subgroup of the linear automorphisms of a set. -/
def connectedDetOneConeGroup (Ω : Set E) : Subgroup ((End ℝ E)ˣ) :=
  (Subgroup.connectedComponentOfOne (linearSetAutomorphisms Ω)).map
    (linearSetAutomorphisms Ω).subtype ⊓ EuclideanJordanData.determinantOne E

theorem linearSetAutomorphisms_interiorCone (J : EuclideanJordanData E) :
    linearSetAutomorphisms J.interiorCone = J.openConeAutomorphisms := rfl

theorem connectedDetOneConeGroup_interiorCone (J : EuclideanJordanData E) :
    connectedDetOneConeGroup J.interiorCone = J.coneGroup := rfl

def IsAlbertCone (Ω : Set E) : Prop :=
  ∃ f : E ≃ₗ[ℝ] Glennie.Albert, ∀ x, f x ∈ Jordan.Native.data.interiorCone ↔ x ∈ Ω

theorem isAlbertCone_interiorCone_iff (J : EuclideanJordanData E) :
    IsAlbertCone J.interiorCone ↔ J.IsAlbert := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hu, hp⟩ := J.exists_jordanEquiv_of_interiorConeLinearEquiv Jordan.Native.data f hf
    let e := Jordan.Native.coordinateEquiv
    refine ⟨g.trans e.symm, ?_, fun x y => ?_⟩
    · change e.symm (g J.unit) = albertUnit
      rw [hu, ← Jordan.Native.map_unit, e.symm_apply_apply]
    · apply e.injective
      change e (e.symm (g (J.product.product x y))) = e (jordanMul (e.symm (g x)) (e.symm (g y)))
      rw [Jordan.Native.map_product, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, hp]
  · rintro ⟨g, _, hp⟩
    let e := Jordan.Native.coordinateEquiv
    let f := g.trans e
    have hφ (x y : E) : f (J.product.product x y) = Jordan.Native.data.product.product (f x) (f y) :=
      (congrArg e (hp x y)).trans (Jordan.Native.map_product _ _)
    let H := f.toContinuousLinearEquiv.toHomeomorph
    have hC : H ⁻¹' Jordan.Native.data.cone = J.cone := by
      ext x
      change f x ∈ Jordan.Native.data.cone ↔ x ∈ J.cone
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨f.symm y, f.injective ?_⟩
        rw [hφ, f.apply_symm_apply]
        exact hy
      · rintro ⟨y, rfl⟩
        exact ⟨f y, hφ y y⟩
    have hInt : H ⁻¹' Jordan.Native.data.interiorCone = J.interiorCone := by
      rw [EuclideanJordanData.interiorCone, EuclideanJordanData.interiorCone, H.preimage_interior, hC]
    exact ⟨f, fun x => Set.ext_iff.mp hInt x⟩

/-- A presentation of `Ω` as the interior of the cone of squares of a simple Euclidean Jordan
product of rank at least two. -/
structure ConePresentation (Ω : Set E) where
  jordan : EuclideanJordanData E
  same_interior : jordan.interiorCone = Ω
  simple : jordan.IsSimple
  rank_ge_two : 2 ≤ jordan.rank

namespace ConePresentation

variable {Ω : Set E} (P : ConePresentation Ω)

theorem coneGroup_eq : connectedDetOneConeGroup Ω = P.jordan.coneGroup := by
  exact (congrArg connectedDetOneConeGroup P.same_interior).symm.trans
    (connectedDetOneConeGroup_interiorCone P.jordan)

variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι] {p : WordLaw A} (L : LinearModel p E)

include P in
theorem finite_iff_not_albert_cone (b : Basis ι ℝ E) (hdense : L.DenseWordUnitsIn b (connectedDetOneConeGroup Ω))
    (hm : L.Minimal)
    (hLetters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ),
      0 < c ∧ g ∈ connectedDetOneConeGroup Ω ∧ L.letter a = c • g.val)
    (hN : p.Normalized) (hS : p.Stationary) : (∃ d, Nonempty (CPRealization p d)) ↔ ¬ IsAlbertCone Ω := by
  rw [P.coneGroup_eq] at hdense hLetters
  have hA : IsAlbertCone Ω ↔ P.jordan.IsAlbert :=
    (congrArg IsAlbertCone P.same_interior).symm.to_iff.trans (isAlbertCone_interiorCone_iff P.jordan)
  rw [hA, ← P.jordan.finiteHermitianEmbedding_iff_not_isAlbert P.simple]
  constructor
  · rintro ⟨d, ⟨Q⟩⟩
    obtain ⟨m, _, hm'⟩ := P.jordan.embedding_of_finiteRealization L P.simple P.rank_ge_two b hdense hm Q
    exact ⟨m, hm'⟩
  · rintro ⟨d, ⟨j⟩⟩
    obtain ⟨Q, _, _⟩ := P.jordan.exists_normalized_stationary_of_dense_embedding L j P.simple b hdense hLetters hm hN hS
    exact ⟨d, ⟨Q⟩⟩

theorem least_of_least_embedding (b : Basis ι ℝ E) (hdense : L.DenseWordUnitsIn b (connectedDetOneConeGroup Ω))
    (hm : L.Minimal)
    (hLetters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ),
      0 < c ∧ g ∈ connectedDetOneConeGroup Ω ∧ L.letter a = c • g.val)
    (hN : p.Normalized) (hS : p.Stationary) {d : ℕ}
    (hLeast : IsLeast {m : ℕ | Nonempty (FaithfulHermitianJordanEmbedding P.jordan.product m)} d) :
    IsLeast {k : ℕ | Nonempty (CPRealization p k)} d ∧ ∃ Q : CPRealization p d, Q.Normalized ∧ Q.Stationary := by
  rw [P.coneGroup_eq] at hdense hLetters
  exact P.jordan.least_finiteRealization_of_least_embedding L P.simple P.rank_ge_two b hdense hm hLetters hN hS hLeast

end ConePresentation
end FiniteMemory
