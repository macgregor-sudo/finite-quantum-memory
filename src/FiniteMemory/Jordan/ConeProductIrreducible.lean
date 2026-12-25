module

public import FiniteMemory.Jordan.ConeCorrespondence
public import FiniteMemory.Stationary.SymmetricConeCorrespondence
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! A simple Euclidean Jordan algebra has an irreducible open cone of squares. -/

@[expose] public section
noncomputable section

open AlbertSequential Set WithLp
open scoped RealInnerProductSpace

namespace FiniteMemory.Jordan.EuclideanJordanData

universe u

variable {E F G : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

private def componentProduct (P : UnitalJordanProduct F) (Q : UnitalJordanProduct G) :
    UnitalJordanProduct (F × G) where
  product :=
    { toFun := fun x => ((P.product x.1).comp (LinearMap.fst ℝ F G)).prod
        ((Q.product x.2).comp (LinearMap.snd ℝ F G))
      map_add' := by intros; ext <;> simp
      map_smul' := by intros; ext <;> simp }
  unit := (P.unit, Q.unit)
  commutative x y := Prod.ext (P.commutative x.1 y.1) (Q.commutative x.2 y.2)
  unit_left x := Prod.ext (P.unit_left x.1) (Q.unit_left x.2)
  jordan_identity x y := Prod.ext (P.jordan_identity x.1 y.1) (Q.jordan_identity x.2 y.2)

local notation "e₂" => WithLp.linearEquiv 2 ℝ (F × G)

private def productData (P : EuclideanJordanData F) (Q : EuclideanJordanData G) :
    EuclideanJordanData (WithLp 2 (F × G)) where
  product := (componentProduct P.product Q.product).transportProduct e₂
  associative_inner x y z := by
    simp only [WithLp.prod_inner_apply]
    change ⟪P.product.product (ofLp x).1 (ofLp y).1, (ofLp z).1⟫ +
      ⟪Q.product.product (ofLp x).2 (ofLp y).2, (ofLp z).2⟫ =
      ⟪(ofLp x).1, P.product.product (ofLp y).1 (ofLp z).1⟫ +
      ⟪(ofLp x).2, Q.product.product (ofLp y).2 (ofLp z).2⟫
    rw [P.associative_inner, Q.associative_inner]

private theorem productData_mem_cone (P : EuclideanJordanData F) (Q : EuclideanJordanData G)
    (x : WithLp 2 (F × G)) : x ∈ (productData P Q).cone ↔ ofLp x ∈ P.cone ×ˢ Q.cone := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨(ofLp z).1, rfl⟩, ⟨(ofLp z).2, rfl⟩⟩
  · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    refine ⟨toLp 2 (v, w), ?_⟩
    apply (e₂).injective
    exact Prod.ext hv hw

private theorem productData_mem_interiorCone (P : EuclideanJordanData F) (Q : EuclideanJordanData G)
    (x : WithLp 2 (F × G)) : x ∈ (productData P Q).interiorCone ↔ ofLp x ∈ P.interiorCone ×ˢ Q.interiorCone := by
  let f := (WithLp.prodContinuousLinearEquiv 2 ℝ F G).toHomeomorph
  have hset : (productData P Q).cone = f ⁻¹' (P.cone ×ˢ Q.cone) :=
    Set.ext (productData_mem_cone P Q)
  change x ∈ interior ((productData P Q).cone) ↔ f x ∈ interior P.cone ×ˢ interior Q.cone
  rw [hset, ← f.preimage_interior, interior_prod_eq]
  rfl

/-- A decomposition of the open cone as a product would pull a proper nonzero ideal back to the algebra. -/
theorem isIrreducibleCone_of_isSimple (J : EuclideanJordanData E) (hJ : J.IsSimple) :
    IsIrreducibleCone J.interiorCone := by
  intro F G _ _ _ _ _ _ _ _ C D hC hD f hf
  obtain ⟨P, rfl⟩ := hC.exists_jordanData
  obtain ⟨Q, rfl⟩ := hD.exists_jordanData
  let K := productData P Q
  let e := WithLp.linearEquiv 2 ℝ (F × G)
  let f₂ : E ≃ₗ[ℝ] WithLp 2 (F × G) := f.trans e.symm
  obtain ⟨g, _, hg⟩ := J.exists_jordanEquiv_of_interiorConeLinearEquiv K f₂ fun x =>
    (productData_mem_interiorCone P Q (f₂ x)).trans (hf x)
  let π : E →ₗ[ℝ] G := (LinearMap.snd ℝ F G).comp (e.toLinearMap.comp g.toLinearMap)
  let I := π.ker
  have hI : J.product.IsJordanIdeal I := by
    intro x hx y
    have hx₀ : (ofLp (g x)).2 = 0 := LinearMap.mem_ker.mp hx
    apply LinearMap.mem_ker.mpr
    change (ofLp (g (J.product.product y x))).2 = 0
    rw [hg]
    change Q.product.product (ofLp (g y)).2 (ofLp (g x)).2 = 0
    rw [hx₀, map_zero]
  rcases hJ.2 I hI with hI | hI
  · obtain ⟨v, hv⟩ := exists_ne (0 : F)
    let x := g.symm (toLp 2 (v, 0))
    have hx : g x = toLp 2 (v, 0) := g.apply_symm_apply _
    have hmem : x ∈ I := LinearMap.mem_ker.mpr (by
      change (ofLp (g x)).2 = 0
      rw [hx])
    have hx₀ : x = 0 := by
      rw [hI] at hmem
      exact hmem
    apply hv
    have he := congrArg (fun z : WithLp 2 (F × G) => (ofLp z).1) hx
    rw [hx₀, map_zero] at he
    exact he.symm
  · obtain ⟨w, hw⟩ := exists_ne (0 : G)
    let x := g.symm (toLp 2 (0, w))
    have hx : g x = toLp 2 (0, w) := g.apply_symm_apply _
    have hmem : x ∈ I := hI ▸ Submodule.mem_top
    have h₀ : (ofLp (g x)).2 = 0 := LinearMap.mem_ker.mp hmem
    rw [hx] at h₀
    exact hw h₀

theorem isIrreducibleCone_iff_isSimple (J : EuclideanJordanData E) [Nontrivial E] :
    IsIrreducibleCone J.interiorCone ↔ J.IsSimple :=
  ⟨J.isSimple_of_irreducible_cone, J.isIrreducibleCone_of_isSimple⟩

end FiniteMemory.Jordan.EuclideanJordanData
