/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Amplitudes.JordanHighest
public import FiniteMemory.Discussion.ComplexConeStandardUniqueness
public import FiniteMemory.Tools.RealSymmetricConeWeights

@[expose] public section

noncomputable section

open FiniteMemory.Tools FiniteMemory.Amplitudes FiniteMemory.Jordan
open LieAlgebra LieAlgebra.SpecialLinear LieModule Module TauCeti
open scoped Matrix.Norms.L2Operator TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {r : ℕ} (C : HermitianMatrixCoordinates J.product ℝ (r + 2))
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

local notation "I" => Fin (r + 2)
local notation "M" => Matrix I I ℂ
local notation "SL" => sl I ℂ
set_option hygiene false in
local notation "L" => (ℂ ⊗[ℝ] J.reducedStructureLie)

private def orderedCoefficients (r : ℕ) (i : Fin (r + 2)) : ℝ :=
  (∑ k : Fin (r + 2), (k.val : ℝ)) - (r + 2 : ℝ) * (i.val : ℝ)

private theorem orderedCoefficients_sum (r : ℕ) : ∑ i : Fin (r + 2), orderedCoefficients r i = 0 := by
  simp [orderedCoefficients, Finset.sum_sub_distrib, ← Finset.mul_sum, nsmul_eq_mul]

private theorem orderedCoefficients_strict (r : ℕ) : StrictAnti (orderedCoefficients r) := by
  intro i j hij
  unfold orderedCoefficients
  have ht : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from hij)
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left ht (by positivity)) _

variable [IsKilling ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every admissible irreducible of the real symmetric cone is the defining complex module.
The Cartan and chamber data may be any compatible choices on the ordered frame. -/
theorem real_halfWeight_module_unique
    (hJ : J.IsSimple) (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (base : (IsKilling.rootSystem H).Base)
    (iota : ∀ a : I → ℝ, (∑ i, a i = 0) → H)
    (hiota : ∀ a ha, (iota a ha : L) = 1 ⊗ₜ[ℝ] C.diagonalFrame.diagonalElement a ha)
    (hchamber : ∀ a ha, Antitone a → ∀ j ∈ base.support,
      0 ≤ (((IsKilling.rootSystem H).root j) (iota a ha)).re)
    (hs : EuclideanJordanData.Frame.HasFirstHighest s base iota (by omega)) :
    ∃ e : V ≃ₗ[ℂ] (I → ℂ), ∀ Z : L, ∀ x : V, e ((complexifyLieHom s) Z x) =
      (C.realReducedComplexifiedEquiv hJ (by omega) Z).val.mulVec (e x) := by
  let f := complexifyLieHom s
  let e := C.realReducedComplexifiedEquiv hJ (by omega)
  let p := f.comp e.symm.toLieHom
  let : LieRingModule L V := LieRingModule.compLieHom V f
  let : LieModule ℂ L V := LieModule.compLieHom V f
  obtain ⟨hir, mu, v, hv, _, hvres⟩ := hs
  let : LieModule.IsIrreducible ℂ L V := hir
  have hgen : LieSubmodule.lieSpan ℂ L ({v} : Set V) = ⊤ :=
    lieSpan_singleton_eq_top_of_ne_zero hv.ne_zero
  have hp (A : SL) (x : V) : p A x = f (e.symm A) x := rfl
  have hir' (W : Submodule ℂ V) (hW : ∀ A : SL, Set.MapsTo (p A) W W) : W = ⊥ ∨ W = ⊤ := by
    let N : LieSubmodule ℂ L V := {
      toSubmodule := W
      lie_mem := by
        intro Z x hx
        change f Z x ∈ W
        have h := hW (e Z) hx
        rwa [hp, LieEquiv.symm_apply_apply] at h }
    exact (IsSimpleOrder.eq_bot_or_eq_top N).imp
      (fun h => congrArg LieSubmodule.toSubmodule h) (fun h => congrArg LieSubmodule.toSubmodule h)
  have hDiag (a : I → ℝ) (ha : ∑ i, a i = 0) :
      e (iota a ha : L) = (realFrameDiagonalCartan a ha).val := by
    rw [hiota]
    exact C.realReducedComplexifiedEquiv_frameDiagonal hJ a ha
  have hvDiag (D : specialLinearDiagonalCartan (r + 1) ℂ) :
      p D.val v = specialLinearEpsilon (r + 1) ℂ (0 : I) D • v := by
    let A : M := D.val.val
    let a (i : I) := (A i i).re
    let b (i : I) := (A i i).im
    have ht : A.trace = 0 := D.val.property
    have ha : ∑ i, a i = 0 := by simpa [a, Matrix.trace, Complex.re_sum] using congrArg Complex.re ht
    have hb : ∑ i, b i = 0 := by simpa [b, Matrix.trace, Complex.im_sum] using congrArg Complex.im ht
    have hA : A.IsDiag := (mem_specialLinearDiagonalCartan_iff (r + 1) ℂ D.val).mp D.property
    have hD : e.symm D.val = (iota a ha : L) + Complex.I • (iota b hb : L) := by
      apply e.injective
      change e (e.symm D.val) = e ((iota a ha : L) + Complex.I • (iota b hb : L))
      rw [LieEquiv.apply_symm_apply, map_add, map_smul, hDiag, hDiag]
      apply Subtype.ext
      change A = Matrix.diagonal (fun i => (a i : ℂ)) + Complex.I • Matrix.diagonal (fun i => (b i : ℂ))
      ext i j
      by_cases h : i = j
      · subst j
        simpa [a, b, Matrix.add_apply, Matrix.smul_apply, mul_comm] using (Complex.re_add_im (A i i)).symm
      · simp [hA h, Matrix.diagonal, h]
    have hz : (⟨0, by omega⟩ : I) = 0 := Fin.ext rfl
    have h₁ : f (iota a ha : L) v = (a (0 : I) : ℂ) • v :=
      (hv.lie_eq_smul (iota a ha)).trans (by rw [hvres, hz])
    have h₂ : f (iota b hb : L) v = (b (0 : I) : ℂ) • v :=
      (hv.lie_eq_smul (iota b hb)).trans (by rw [hvres, hz])
    rw [hp, hD, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h₁, h₂,
      smul_smul, ← add_smul, specialLinearEpsilon_apply]
    exact congrArg (· • v) (by simpa [a, b, mul_comm] using Complex.re_add_im (A 0 0))
  have hvUpper (i j : I) (hij : i < j) :
      p (single i j hij.ne (1 : ℂ)) v = 0 := by
    let a := orderedCoefficients r
    have ha : ∑ k, a k = 0 := orderedCoefficients_sum r
    let h := iota a ha
    let A : SL := single i j hij.ne 1
    let U := e.symm A
    let q : ℂ := (a i - a j : ℝ)
    have hq : 0 < q.re := by
      change 0 < a i - a j
      exact sub_pos.mpr (orderedCoefficients_strict r hij)
    have hbr : ⁅(h : L), U⁆ = q • U := by
      apply e.injective
      change e ⁅(iota a ha : L), e.symm A⁆ = e (q • e.symm A)
      rw [e.map_lie, map_smul, e.apply_symm_apply, hDiag]
      apply Subtype.ext
      change Matrix.diagonal (fun k => (a k : ℂ)) * Matrix.single i j 1 -
        Matrix.single i j 1 * Matrix.diagonal (fun k => (a k : ℂ)) =
        q • Matrix.single i j 1
      ext k l
      by_cases hk : i = k <;> by_cases hl : j = l <;>
        simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single, Matrix.smul_apply,
          hk, hl, q, Complex.ofReal_sub]
    have hhv : f (h : L) v = mu h • v := hv.lie_eq_smul h
    have he := LinearMap.congr_fun (f.map_lie (h : L) U) v
    rw [hbr, map_smul] at he
    change q • f U v = f (h : L) (f U v) - f U (f (h : L) v) at he
    rw [hhv, map_smul] at he
    have hEig : f (h : L) (f U v) = (mu h + q) • f U v := by
      calc
        _ = (f (h : L) (f U v) - mu h • f U v) + mu h • f U v := (sub_add_cancel _ _).symm
        _ = _ := by rw [← he, add_smul, add_comm]
    by_contra hne
    have hUpper := eigenvalue_le_highest_at_chamber base h
      (hchamber a ha (orderedCoefficients_strict r).antitone) hv hgen (mu h + q) (by
        change (f (h : L)).HasEigenvalue _
        exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr hEig, hne⟩)
    simp only [Complex.add_re] at hUpper
    linarith
  obtain ⟨u, hu⟩ := typeA_standard_module_unique p hir' v hv.ne_zero hvDiag hvUpper
  refine ⟨u, fun Z x => ?_⟩
  have h := hu (e Z) x
  rwa [hp, LieEquiv.symm_apply_apply] at h

end FiniteMemory.HermitianMatrixCoordinates
