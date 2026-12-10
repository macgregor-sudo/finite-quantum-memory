module

public import FiniteMemory.Corner.QuotientCone
public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

@[expose] public section
noncomputable section
open Module Matrix MvPolynomial TauCeti Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace FiniteMemory.Amplitudes

variable {ι σ : Type*} [Fintype ι] [Fintype σ]
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

private theorem coordinate_sum (b : Basis ι ℝ V) (x : ι → ℝ) :
    ∑ i, x i • b i = b.equivFun.symm x := by
  simpa only [← b.equivFun_apply, LinearEquiv.apply_symm_apply] using b.sum_repr (b.equivFun.symm x)

theorem coordinate_linear_polynomial (b : Basis ι ℝ V) (c : Basis σ ℝ W) (f : V →ₗ[ℝ] W) :
    ∃ p : σ → MvPolynomial ι ℝ, ∀ x j, eval x (p j) = c.equivFun (f (b.equivFun.symm x)) j := by
  refine ⟨fun j => ∑ i, X i * C (c.equivFun (f (b i)) j), ?_⟩
  intro x j
  rw [← coordinate_sum]
  simp [map_sum, map_smul]

theorem coordinate_quadratic_polynomial (b : Basis ι ℝ V) (c : Basis σ ℝ W) (f : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    ∃ p : σ → MvPolynomial ι ℝ, ∀ x j,
      eval x (p j) = c.equivFun (f (b.equivFun.symm x) (b.equivFun.symm x)) j := by
  refine ⟨fun j => ∑ i, ∑ k, X i * (X k * C (c.equivFun (f (b k) (b i)) j)), ?_⟩
  intro x j
  rw [← coordinate_sum]
  simp [map_sum, map_smul, Finset.mul_sum]

variable {d : ℕ}

private def gramBilinear : ComplexMatrix d →ₗ[ℝ] ComplexMatrix d →ₗ[ℝ] ComplexMatrix d where
  toFun X := {
    toFun := fun Y => Xᴴ * Y
    map_add' := fun _ _ => Matrix.mul_add _ _ _
    map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  map_add' X Y := by ext Z : 1; change (X+Y)ᴴ * Z = _; rw [conjTranspose_add, Matrix.add_mul]; rfl
  map_smul' r X := by ext Z : 1; change (r • X)ᴴ * Z = _; rw [conjTranspose_smul, star_trivial, Matrix.smul_mul]; rfl

/-- The PSD cone in any real basis of the full complex matrix space is a polynomial image. -/
theorem isSemialgebraic_psd (b : Basis ι ℝ (ComplexMatrix d)) :
    IsSemialgebraic (b.equivFun '' {X | X.PosSemidef}) := by
  obtain ⟨p,hp⟩ := coordinate_quadratic_polynomial b b gramBilinear
  convert (isSemialgebraic_univ (σ := ι) (R := ℝ)).image_eval p using 1
  ext y
  constructor
  · rintro ⟨X,hX,rfl⟩
    obtain ⟨Z,hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
    refine ⟨b.equivFun Z, Set.mem_univ _, ?_⟩
    funext j
    change eval (b.equivFun Z) (p j) = _
    rw [hp, b.equivFun.symm_apply_apply, hZ]
    rfl
  · rintro ⟨v,_,rfl⟩
    let Z := b.equivFun.symm v
    exact ⟨Zᴴ * Z, posSemidef_conjTranspose_mul_self Z, funext fun j => (hp v j).symm⟩

/-- Tarski–Seidenberg for the reachable positive matrix image, in any real target basis. -/
theorem isSemialgebraic_quotientCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : QuotientDatum d E) (e : Basis σ ℝ E) : IsSemialgebraic (e.equivFun '' D.positiveCone) := by
  let b := Module.finBasis ℝ (ComplexMatrix d)
  let r := Module.finBasis ℝ D.R
  obtain ⟨p,hp⟩ := coordinate_linear_polynomial r b D.R.subtype
  let S := {v | ((r.equivFun.symm v : D.R) : ComplexMatrix d).PosSemidef}
  have hs : IsSemialgebraic S := by
    convert (isSemialgebraic_psd b).preimage_eval p using 1
    ext v
    have he := funext (hp v)
    change _ ↔ (fun j => eval v (p j)) ∈ b.equivFun '' _
    rw [he, b.equivFun.injective.mem_set_image]
    rfl
  obtain ⟨q,hq⟩ := coordinate_linear_polynomial r e D.q
  convert hs.image_eval q using 1
  ext v
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨r.equivFun x, ?_, ?_⟩
    · change ((r.equivFun.symm (r.equivFun x) : D.R) : ComplexMatrix d).PosSemidef
      rwa [r.equivFun.symm_apply_apply]
    · funext j
      change eval (r.equivFun x) (q j) = _
      rw [hq, r.equivFun.symm_apply_apply]
  · rintro ⟨w,hw,rfl⟩
    exact ⟨_, ⟨r.equivFun.symm w,hw,rfl⟩, funext fun j => (hq w j).symm⟩

end FiniteMemory.Amplitudes
