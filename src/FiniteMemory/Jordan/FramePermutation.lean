module

public import FiniteMemory.Jordan.SpectralFrame

public import FiniteMemory.Jordan.DerivationExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.GroupTheory.Perm.Sign

/-! Peirce rotations implement every permutation of a simple Jordan frame
by exponentials of derivations. -/

@[expose] public section
noncomputable section

open FiniteMemory.Tools Module
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem expEnd_pi_of_rotation (D : End ℝ E) (x : E) (hx : D (D x) = -x) :
    expEnd (Real.pi • D) x = -x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let A := End.toContinuousLinearMap (𝕜 := ℝ) E D
  let U (t : ℝ) : E →L[ℝ] E := NormedSpace.exp (t • (-A))
  let q (t : ℝ) : E := Real.cos t • x + Real.sin t • D x
  have hq (t : ℝ) : HasDerivAt q (A (q t)) t := by
    have h := ((Real.hasDerivAt_cos t).smul_const x).add ((Real.hasDerivAt_sin t).smul_const (D x))
    have he : A (q t) = (-Real.sin t) • x + Real.cos t • D x := by
      change D (Real.cos t • x + Real.sin t • D x) = _
      rw [map_add, map_smul, map_smul, hx, smul_neg, neg_smul, add_comm]
    rw [he]
    exact h
  have hU (t : ℝ) : HasDerivAt U (-(U t * A)) t := by
    simpa only [U, mul_neg] using hasDerivAt_exp_smul_const (-A) t
  let r (t : ℝ) := U t (q t)
  have hr (t : ℝ) : HasDerivAt r 0 t := by
    have h := (hU t).clm_apply (hq t)
    simpa only [r, neg_apply, mul_apply_eq_comp, neg_add_cancel] using h
  have h := is_const_of_deriv_eq_zero (fun t => (hr t).differentiableAt) (fun t => (hr t).deriv) Real.pi 0
  have hv : expEnd ((-Real.pi) • D) (-x) = x := by
    have hExp : U Real.pi = (End.toContinuousLinearMap (𝕜 := ℝ) E) (expEnd ((-Real.pi) • D)) := by
      simp only [U, expEnd, smul_neg, neg_smul, A]
      rfl
    have hU0 : U 0 = 1 := by simp [U]
    have hpoint : ((End.toContinuousLinearMap (𝕜 := ℝ) E) (expEnd ((-Real.pi) • D))) (-x) =
        expEnd ((-Real.pi) • D) (-x) := rfl
    rw [← hpoint]
    simpa only [r, q, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero,
      neg_one_smul, zero_smul, one_smul, add_zero, hU0, one_apply_eq_self, hExp] using h
  have hh := congrArg (expEnd (Real.pi • D)) hv
  change (expEnd (Real.pi • D) * expEnd ((-Real.pi) • D)) (-x) = expEnd (Real.pi • D) x at hh
  rw [← expEnd_add_of_commute (((Commute.refl D).smul_left Real.pi).smul_right (-Real.pi)),
    ← add_smul, add_neg_cancel, zero_smul, expEnd_zero, one_apply_eq_self] at hh
  exact hh.symm

namespace EuclideanJordanData.Frame

variable {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)

theorem exists_derivationExp_swap (hJ : J.IsSimple) (i j : Fin n) (hij : i ≠ j) :
    ∃ Z : J.reducedStructureLie, J.IsDerivation Z.val ∧
      ∀ k, expEnd Z.val (F.atom k) = F.atom (Equiv.swap i j k) := by
  obtain ⟨z, hz, hzsq⟩ := F.exists_normalized_slot hJ hij
  let D := F.slotDerivation i j z
  have hD : J.IsDerivation D := J.product.innerDerivation_product _ _
  let Z := Real.pi • D
  have hZ : J.IsDerivation Z := J.derivations.smul_mem _ hD
  refine ⟨⟨Z, J.derivation_mem_reducedStructureLie hZ⟩, hZ, ?_⟩
  let d := F.difference i j
  let u := F.atom i + F.atom j
  have hd : D d = -z := F.slotDerivation_on_difference hij hz
  have hz' : D z = d := F.slotDerivation_on_normalized_slot hij hz hzsq
  have hd₂ : D (D d) = -d := by rw [hd, map_neg, hz']
  have hdu : expEnd Z d = -d := expEnd_pi_of_rotation D d hd₂
  have hDu : Z u = (0 : ℝ) • u := by
    change (Real.pi • D) (F.atom i + F.atom j) = _
    simp only [LinearMap.smul_apply, map_add, D,
      F.slotDerivation_left hij hz, F.slotDerivation_right hij hz]
    module
  have hfix : expEnd Z u = u := by
    rw [expEnd_apply_eigenvector _ _ _ hDu, Real.exp_zero, one_smul]
  intro k
  by_cases hki : k = i
  · subst k
    rw [Equiv.swap_apply_left]
    have he : F.atom i = (1 / 2 : ℝ) • (u + d) := by dsimp [u, d, difference]; module
    rw [he, map_smul, map_add, hfix, hdu]
    dsimp [u, d, difference]
    module
  by_cases hkj : k = j
  · subst k
    rw [Equiv.swap_apply_right]
    have he : F.atom j = (1 / 2 : ℝ) • (u - d) := by dsimp [u, d, difference]; module
    rw [he, map_smul, map_sub, hfix, hdu]
    dsimp [u, d, difference]
    module
  · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hzero : Z (F.atom k) = (0 : ℝ) • F.atom k := by
      change (Real.pi • D) (F.atom k) = _
      rw [LinearMap.smul_apply, F.slotDerivation_other hki hkj hz, smul_zero, zero_smul]
    rw [expEnd_apply_eigenvector _ _ _ hzero, Real.exp_zero, one_smul]

theorem exists_expProduct_permutation (hJ : J.IsSimple) (σ : Equiv.Perm (Fin n)) :
    ∃ zs : List J.reducedStructureLie, (∀ Z ∈ zs, J.IsDerivation Z.val) ∧
      ∀ k, ((zs.map fun Z => expEnd Z.val).prod) (F.atom k) = F.atom (σ k) := by
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · exact ⟨[], by simp, fun _ => rfl⟩
  · intro p i j hij hp
    obtain ⟨zs, hzs, hps⟩ := hp
    obtain ⟨Z, hZ, hsw⟩ := F.exists_derivationExp_swap hJ i j hij
    refine ⟨Z :: zs, ?_, ?_⟩
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | h
      · exact hZ
      · exact hzs X h
    · intro k
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, hps, hsw]
      rfl

/-- The transposition acts on frame coefficients by the reflection in their difference. -/
theorem swap_diagonalCoefficients_eq_reflection (i j : Fin n) (hij : i ≠ j) (a : Fin n → ℝ) :
    (fun k => a (Equiv.swap i j k)) = a - (a i - a j) • differenceCoefficients i j := by
  classical
  funext k
  change a (Equiv.swap i j k) = a k - (a i - a j) * differenceCoefficients i j k
  by_cases hki : k = i
  · subst k
    rw [Equiv.swap_apply_left]
    simp [differenceCoefficients, hij]
  · by_cases hkj : k = j
    · subst k
      rw [Equiv.swap_apply_right]
      simp [differenceCoefficients, hki]
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
      simp [differenceCoefficients, hki, hkj]

/-- The frame permutation exponentials permute the coefficients `a` of the elements `H_a`. -/
theorem exists_expProduct_diagonal_permutation (hJ : J.IsSimple) (σ : Equiv.Perm (Fin n)) :
    ∃ zs : List J.reducedStructureLie, (∀ Z ∈ zs, J.IsDerivation Z.val) ∧
      ∀ a : Fin n → ℝ, ((zs.map fun Z => expEnd Z.val).prod) (F.diagonal a) =
        F.diagonal (a ∘ σ.symm) := by
  obtain ⟨zs, hzs, h⟩ := F.exists_expProduct_permutation hJ σ
  refine ⟨zs, hzs, fun a => ?_⟩
  simp only [diagonal, map_sum, map_smul, h, Function.comp_apply]
  simpa only [Equiv.symm_apply_apply] using (Equiv.sum_comp σ (fun k => a (σ.symm k) • F.atom k))

end EuclideanJordanData.Frame
end FiniteMemory.Jordan
