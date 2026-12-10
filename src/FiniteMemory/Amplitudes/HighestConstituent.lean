module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.Lie.HighestWeight.Existence
public import TauCeti.Algebra.Lie.Submodule.DirectSum
public import TauCeti.Algebra.Lie.HighestWeight.Module
public import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
public import FiniteMemory.Amplitudes.Chamber

@[expose] public section
noncomputable section

open LieAlgebra LieModule Module TauCeti
namespace FiniteMemory.Amplitudes

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
variable {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
variable {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
  [FiniteDimensional ℂ M]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real part of a complex Cartan weight restricted to the split Cartan. -/
def restrictedReal (ι : E →ₗ[ℝ] H) (μ : Dual ℂ H) : E →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((μ.restrictScalars ℝ).comp ι)

/-- In an irreducible constituent a restricted weight attaining the chamber bound
forces its dominant integral highest weight to have the same restriction. -/
theorem highestWeight_of_attained_restriction [LieModule.IsIrreducible ℂ L M]
    (base : (IsKilling.rootSystem H).Base) (ι : E →ₗ[ℝ] H) (C : Set E)
    {x : E} (hx : x ∈ interior C) (topWeight : E →ₗ[ℝ] ℝ)
    (positive : ∀ j ∈ base.support, 0 ≤ (((IsKilling.rootSystem H).root j) (ι x)).re)
    (upper : ∀ (χ : Weight ℂ H M) z, z ∈ C → 2 * ((χ (ι z)).re) ≤ topWeight z)
    (attained : ∃ χ : Weight ℂ H M, 2 * (χ (ι x)).re = topWeight x) :
    ∃ (μ : Dual ℂ H) (v : M), IsHighestWeightVector base μ v ∧ IsDominantIntegral base μ ∧
      (2 : ℝ) • restrictedReal ι μ = topWeight := by
  obtain ⟨μ, v, hv, hg⟩ := exists_isHighestWeightVector_and_lieSpan_eq_top (M := M) base
  obtain ⟨χ, hχ⟩ := attained
  have hc := sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
    hv hg (chi := (χ : Dual ℂ H)) (by simpa using χ.genWeightSpace_ne_bot)
  obtain ⟨f, hf⟩ := (mem_posRootCone _ _).mp hc
  have hd := congrArg (fun m : Dual ℂ H => (m (ι x)).re) hf
  simp only [LinearMap.sub_apply, Complex.sub_re, LinearMap.sum_apply, LinearMap.smul_apply,
    Complex.re_sum, Complex.re_nsmul] at hd
  have hnon : 0 ≤ ∑ j ∈ base.support, f j • (((IsKilling.rootSystem H).root j) (ι x)).re :=
    Finset.sum_nonneg fun j hj => nsmul_nonneg (positive j hj) _
  refine ⟨μ, v, hv, hv.isDominantIntegral, eq_of_le_at_interior hx (f := (2:ℝ) • restrictedReal ι μ) ?_ ?_⟩
  · intro z hz
    change 2 * (μ (ι z)).re ≤ topWeight z
    simpa only [IsHighestWeightVector.coe_weight] using upper hv.weight z hz
  · change 2 * (μ (ι x)).re = topWeight x
    have hup := upper hv.weight x (interior_subset hx)
    simp only [IsHighestWeightVector.coe_weight] at hup
    change _ - (χ (ι x)).re = _ at hd
    linarith

omit [FiniteDimensional ℂ L] [H.IsCartanSubalgebra] in
/-- Weyl's decomposition supplies an invariant irreducible submodule inside the
representation space on which any specified occurring Cartan weight still occurs. -/
theorem exists_irreducible_with_weight (χ : Dual ℂ H) (v : M) (hv : v ≠ 0)
    (eig : ∀ t : H, ⁅(t : L), v⁆ = χ t • v) :
    ∃ N : LieSubmodule ℂ L M, LieModule.IsIrreducible ℂ L N ∧
      ∃ z : N, z ≠ 0 ∧ ∀ t : H, ⁅(t : L), z⁆ = χ t • z := by
  classical
  obtain ⟨k, N, hN, hI⟩ := exists_isInternal_isIrreducible_of_isKilling ℂ L M
  obtain ⟨i, hi⟩ : ∃ i, hN.lieModuleProjection i v ≠ 0 := by
    by_contra! h
    apply hv
    rw [← hN.sum_lieModuleProjection_apply v]
    simp [h]
  have hmem : hN.lieModuleProjection i v ∈ N i := by
    rw [← hN.lieModuleProjection_range i]
    exact ⟨v, rfl⟩
  refine ⟨N i, hI i, ⟨_, hmem⟩, fun hz => hi (congrArg Subtype.val hz), ?_⟩
  intro t
  apply Subtype.ext
  change ⁅(t : L), hN.lieModuleProjection i v⁆ = χ t • hN.lieModuleProjection i v
  rw [← LieModuleHom.map_lie, eig, map_smul]

/-- The signed chamber test finds a genuine irreducible submodule, a dominant integral
highest weight, and its full complex restriction to the real split Cartan. -/
theorem exists_irreducible_halfWeight (base : (IsKilling.rootSystem H).Base) (ι : E →ₗ[ℝ] H)
    (C : Set E) {x : E} (hx : x ∈ interior C) (topWeight : E →ₗ[ℝ] ℝ)
    (positive : ∀ j ∈ base.support, 0 ≤ (((IsKilling.rootSystem H).root j) (ι x)).re)
    (upper : ∀ (χ : Dual ℂ H) (v : M), v ≠ 0 → (∀ t : H, ⁅(t : L), v⁆ = χ t • v) →
      ∀ z ∈ C, 2 * (χ (ι z)).re ≤ topWeight z)
    (realWeights : ∀ (χ : Dual ℂ H) (v : M), v ≠ 0 → (∀ t : H, ⁅(t : L), v⁆ = χ t • v) →
      ∀ z, (χ (ι z)).im = 0)
    (χ : Dual ℂ H) (v : M) (hv : v ≠ 0) (eig : ∀ t : H, ⁅(t : L), v⁆ = χ t • v)
    (attained : 2 * (χ (ι x)).re = topWeight x) :
    ∃ (N : LieSubmodule ℂ L M) (μ : Dual ℂ H) (z : N), LieModule.IsIrreducible ℂ L N ∧
      IsHighestWeightVector base μ z ∧ IsDominantIntegral base μ ∧
      (∀ a, 2 * μ (ι a) = (topWeight a : ℂ)) ∧ finrank ℂ N ≤ finrank ℂ M := by
  obtain ⟨N, hI, y, hy, hye⟩ := exists_irreducible_with_weight χ v hv eig
  let := hI
  have liftEq {w : N} {μ : Dual ℂ H} (hw : ∀ t : H, ⁅(t : L), w⁆ = μ t • w) (t : H) :
      ⁅(t : L), (w : M)⁆ = μ t • (w : M) := congrArg Subtype.val (hw t)
  have nz {w : N} (hw : w ≠ 0) : (w : M) ≠ 0 := fun e => hw (Subtype.ext e)
  have hyw : y ∈ genWeightSpace N (χ : H → ℂ) := mem_genWeightSpace_iff_forall_lie_eq_smul.mpr hye
  let ψ : Weight ℂ H N := ⟨χ, fun e => hy (by simpa [e] using hyw)⟩
  obtain ⟨μ, z, hz, hd, hr⟩ := highestWeight_of_attained_restriction (M := N) base ι C hx topWeight
    positive (fun ω a ha => by
      obtain ⟨w, hw, hw0⟩ := ω.exists_ne_zero
      apply upper (ω : Dual ℂ H) w (nz hw0) _ a ha
      exact liftEq (mem_genWeightSpace_iff_forall_lie_eq_smul.mp hw)) ⟨ψ, attained⟩
  refine ⟨N, μ, z, hI, hz, hd, ?_, N.toSubmodule.finrank_le⟩
  intro a
  have hr' := DFunLike.congr_fun hr a
  change 2 * (μ (ι a)).re = topWeight a at hr'
  have hi := realWeights μ z (nz hz.ne_zero) (liftEq hz.lie_eq_smul) a
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hi, hr']

end FiniteMemory.Amplitudes
