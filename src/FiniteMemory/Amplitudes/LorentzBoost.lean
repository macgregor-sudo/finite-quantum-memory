module

public import FiniteMemory.Jordan.SpinFamilyGeometry

@[expose] public section

namespace AlbertSequential.SpinFactorCoordinates
open FiniteMemory.Jordan
open scoped InnerProductSpace

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {J : EuclideanJordanData E}
  (S : SpinFactorCoordinates J.product W)

/-- The normalized Lorentz generator is the Jordan multiplication by a spatial vector. -/
noncomputable def nativeBoost (u : W) := J.product.product (S.coordinates.symm (0,u))

theorem nativeBoost_apply (u : W) (x : E) :
    S.coordinates (S.nativeBoost u x) =
      (⟪u,(S.coordinates x).2⟫_ℝ, (S.coordinates x).1 • u) := by
  simp [nativeBoost,S.product]

/-- Both light rays are eigenlines and the whole orthogonal spatial
complement is killed. This fixes the boost normalization before complexification. -/
theorem nativeBoost_light (u : W) (hu : ‖u‖ = 1) :
    S.nativeBoost u (S.coordinates.symm (1,u)) = S.coordinates.symm (1,u) ∧
    S.nativeBoost u (S.coordinates.symm (1,-u)) = -S.coordinates.symm (1,-u) ∧
    ∀ v : W, ⟪u,v⟫_ℝ = 0 → S.nativeBoost u (S.coordinates.symm (0,v)) = 0 := by
  have h : ⟪u,u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  refine ⟨S.coordinates.injective ?_,S.coordinates.injective ?_,fun v hv => S.coordinates.injective ?_⟩ <;>
    simp_all [S.nativeBoost_apply]

/-- For the two frame atoms with coordinates (1,±u)/2, the restricted
element 2L_{τ(c₁−c₂)} is exactly 2τ times the normalized boost. -/
theorem framePair_boost (u : W) (τ : ℝ) :
    let p := S.coordinates.symm ((1/2:ℝ),(1/2:ℝ) • u)
    let q := S.coordinates.symm ((1/2:ℝ),-((1/2:ℝ) • u))
    (2:ℝ) • J.product.product (τ • (p-q)) = (2*τ) • S.nativeBoost u := by
  intro p q
  have h : p-q = S.coordinates.symm (0,u) := by
    apply S.coordinates.injective
    rw [map_sub]
    simp only [p,q,LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · norm_num
    · change (1/2:ℝ) • u - -((1/2:ℝ) • u) = u
      module
  rw [h,map_smul,smul_smul]
  rfl

end AlbertSequential.SpinFactorCoordinates
