/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public section

namespace FiniteMemory.Tools

variable {ι κ V : Type*}

/-- Evaluation coordinates for a real matrix. -/
def matrixEntries (X : Matrix ι ι ℝ) : ι × ι → ℝ := fun ij => X ij.1 ij.2

variable [Fintype ι] [DecidableEq ι]

/-- Zariski closure relative to the invertible matrices. -/
def matrixZariskiClosure (R : Set (Matrix ι ι ℝ)ˣ) : Set (Matrix ι ι ℝ)ˣ :=
  {g | ∀ p : MvPolynomial (ι × ι) ℝ,
      (∀ r ∈ R, MvPolynomial.eval (matrixEntries (r : Matrix ι ι ℝ)) p = 0) →
      MvPolynomial.eval (matrixEntries (g : Matrix ι ι ℝ)) p = 0}

theorem subset_matrixZariskiClosure (R : Set (Matrix ι ι ℝ)ˣ) :
    R ⊆ matrixZariskiClosure R := fun _ hg _ hp => hp _ hg

theorem matrixZariskiClosure_mono {R S : Set (Matrix ι ι ℝ)ˣ} (h : R ⊆ S) :
    matrixZariskiClosure R ⊆ matrixZariskiClosure S := fun _ hg _ hp =>
  hg _ fun _ hr => hp _ (h hr)

section Coordinates

open MvPolynomial

private noncomputable def entryMatrix (ij : ι × ι) : Matrix ι ι ℝ := by
  classical
  exact Matrix.of fun i j => if (i, j) = ij then 1 else 0

private theorem matrix_entry_expansion (X : Matrix ι ι ℝ) :
    (∑ ij : ι × ι, matrixEntries X ij • entryMatrix ij) = X := by
  classical
  ext i j
  simp [Matrix.sum_apply, entryMatrix, matrixEntries, mul_ite,
    eq_comm (a := (i, j))]

/-- A linear map of matrix spaces pulls back every polynomial in entries to a polynomial. -/
theorem exists_eval_linear (L : Matrix ι ι ℝ →ₗ[ℝ] Matrix κ κ ℝ)
    (p : MvPolynomial (κ × κ) ℝ) :
    ∃ q : MvPolynomial (ι × ι) ℝ, ∀ X : Matrix ι ι ℝ,
      eval (matrixEntries X) q = eval (matrixEntries (L X)) p := by
  classical
  let coord (xy : κ × κ) : MvPolynomial (ι × ι) ℝ :=
    ∑ ij : ι × ι, C (matrixEntries (L (entryMatrix ij)) xy) * MvPolynomial.X ij
  refine ⟨aeval coord p, fun X => ?_⟩
  change aeval (matrixEntries X) (aeval coord p) = aeval (matrixEntries (L X)) p
  rw [comp_aeval_apply]
  suffices he : (fun xy => aeval (matrixEntries X) (coord xy)) = matrixEntries (L X) by rw [he]
  funext xy
  have h := congrArg (fun T : Matrix κ κ ℝ => matrixEntries T xy)
    (congrArg L (matrix_entry_expansion X))
  rw [map_sum] at h
  simpa [coord, aeval_C, matrixEntries, Matrix.sum_apply, mul_comm] using h

/-- Every linear functional on a matrix space is a polynomial in the entries. -/
theorem exists_eval_linearFunctional (L : Matrix ι ι ℝ →ₗ[ℝ] ℝ) :
    ∃ q : MvPolynomial (ι × ι) ℝ, ∀ X : Matrix ι ι ℝ, eval (matrixEntries X) q = L X := by
  refine ⟨∑ ij : ι × ι, C (L (entryMatrix ij)) * MvPolynomial.X ij, fun T => ?_⟩
  have h := congrArg L (matrix_entry_expansion T)
  rw [map_sum] at h
  simpa [mul_comm] using h

variable [AddCommGroup V] [Module ℝ V]

/-- The matrix of an invertible endomorphism in a specified basis, as a matrix unit. -/
noncomputable def matrixUnit (b : Module.Basis ι ℝ V) :
    (Module.End ℝ V)ˣ →* (Matrix ι ι ℝ)ˣ :=
  Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom

/-- The relative Zariski closure of invertible endomorphisms in basis coordinates. -/
noncomputable def relativeZariskiClosure (b : Module.Basis ι ℝ V)
    (R : Set (Module.End ℝ V)ˣ) : Set (Module.End ℝ V)ˣ :=
  matrixUnit b ⁻¹' matrixZariskiClosure (matrixUnit b '' R)

theorem subset_relativeZariskiClosure (b : Module.Basis ι ℝ V) (R : Set (Module.End ℝ V)ˣ) :
    R ⊆ relativeZariskiClosure b R := fun g hg =>
  subset_matrixZariskiClosure _ ⟨g, hg, rfl⟩

theorem relativeZariskiClosure_mono (b : Module.Basis ι ℝ V) {R S : Set (Module.End ℝ V)ˣ}
    (h : R ⊆ S) : relativeZariskiClosure b R ⊆ relativeZariskiClosure b S :=
  fun _ hg => matrixZariskiClosure_mono (Set.image_mono h) hg

theorem relativeZariskiClosure_le [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι ℝ V) (b' : Module.Basis κ ℝ V) (R : Set (Module.End ℝ V)ˣ) :
    relativeZariskiClosure b R ⊆ relativeZariskiClosure b' R := by
  intro g hg p hp
  let e := (LinearMap.toMatrixAlgEquiv b).toLinearEquiv
  let e' := (LinearMap.toMatrixAlgEquiv b').toLinearEquiv
  let L := (e.symm.trans e').toLinearMap
  have hL (h : (Module.End ℝ V)ˣ) :
      L (matrixUnit b h : Matrix ι ι ℝ) = (matrixUnit b' h : Matrix κ κ ℝ) := by
    change e' (e.symm (e (h : Module.End ℝ V))) = e' h
    rw [LinearEquiv.symm_apply_apply]
  obtain ⟨q, hq⟩ := exists_eval_linear L p
  rw [← hL g, ← hq]
  apply hg q
  rintro _ ⟨h, hh, rfl⟩
  rw [hq, hL]
  exact hp _ ⟨h, hh, rfl⟩

/-- Relative real Zariski closure is independent of the choice of matrix coordinates. -/
theorem relativeZariskiClosure_eq [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι ℝ V) (b' : Module.Basis κ ℝ V) (R : Set (Module.End ℝ V)ˣ) :
    relativeZariskiClosure b R = relativeZariskiClosure b' R :=
  Set.Subset.antisymm (relativeZariskiClosure_le b b' R) (relativeZariskiClosure_le b' b R)

end Coordinates

end FiniteMemory.Tools
