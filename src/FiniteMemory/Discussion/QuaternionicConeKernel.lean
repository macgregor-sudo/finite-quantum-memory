module

public import FiniteMemory.Discussion.QuaternionicConeGroup
public import FiniteMemory.Tools.MatrixSelfAdjointCentralizer

/-! The projective kernel for congruence on quaternionic Hermitian matrices. -/

@[expose] public section
noncomputable section

open scoped Quaternion FiniteMemory Matrix
open Module FiniteMemory.Jordan

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℍ[ℝ] n)

local notation "Q" => Matrix (Fin n) (Fin n) ℍ[ℝ]
local notation "H" => selfAdjoint.submodule ℝ Q

private theorem star_single_quaternion (i j : Fin n) (a : ℍ[ℝ]) :
    star (Matrix.single i j a : Q) = Matrix.single j i (star a) := by
  apply Matrix.ext
  intro r s
  change star (Matrix.single i j a s r) = Matrix.single j i (star a) r s
  by_cases hs : i = s <;> by_cases hr : j = r <;> simp [Matrix.single,hs,hr]

private theorem quaternion_scalar_if_central (a : ℍ[ℝ]) (ha : ∀ b : ℍ[ℝ], a*b = b*a) :
    a = (a.re : ℍ[ℝ]) := by
  let i : ℍ[ℝ] := ⟨0,1,0,0⟩
  let j : ℍ[ℝ] := ⟨0,0,1,0⟩
  have hi := congrArg (fun q : ℍ[ℝ] => q.imK) (ha j)
  have hj := congrArg (fun q : ℍ[ℝ] => q.imK) (ha i)
  have hk := congrArg (fun q : ℍ[ℝ] => q.imJ) (ha i)
  simp only [Quaternion.imK_mul,Quaternion.imJ_mul,i,j] at hi hj hk
  change _ = _ at hi hj hk
  norm_num at hi hj hk
  apply Quaternion.ext
  · rfl
  · rw [Quaternion.imI_coe]; linarith
  · rw [Quaternion.imJ_coe]; linarith
  · rw [Quaternion.imK_coe]; linarith

private theorem quaternionCongruence_kernel_commute (V : quaternionicSL n)
    (h : C.quaternionCongruenceSL V = 1) : V.val.val * star V.val.val = 1 ∧
    ∀ Y : H, V.val.val * Y.val = Y.val * V.val.val := by
  have hfix (x : E) : V.val.val * C.matrixCoordinates x * star V.val.val = C.matrixCoordinates x := by
    rw [← C.quaternionCongruenceSL_apply V x,h,Units.val_one,one_apply_eq_self]
  have hunit : V.val.val * star V.val.val = 1 := by
    have hu : C.matrixCoordinates J.unit = 1 := C.unit
    simpa only [hu,mul_one] using hfix J.unit
  have hstar : star V.val.val * V.val.val = 1 := by
    have he := Units.inv_eq_of_mul_eq_one_right hunit
    rw [← he,Units.inv_mul]
  refine ⟨hunit,?_⟩
  intro Y
  have hY := hfix (C.coordinates.symm Y)
  change V.val.val * (C.coordinates (C.coordinates.symm Y)).val * star V.val.val =
    (C.coordinates (C.coordinates.symm Y)).val at hY
  rw [C.coordinates.apply_symm_apply] at hY
  have he := congrArg (fun Z : Q => Z * V.val.val) hY
  simpa only [mul_assoc,hstar,mul_one] using he

/-- A quaternionic matrix commuting with every Hermitian matrix is a real scalar. -/
theorem quaternionic_commutes_hermitian_real_scalar (hn : 2 ≤ n) (A : Q)
    (hcomm : ∀ Y : H, A * Y.val = Y.val * A) : ∃ r : ℝ, A = r • (1 : Q) := by
  obtain ⟨a,ha⟩ := FiniteMemory.Tools.mem_range_scalar_of_commutes_selfAdjoint A
    (fun X hX => hcomm ⟨X,hX⟩)
  have hadd (i : Fin n) : A i i = a := by
    rw [← ha,Matrix.scalar_apply,Matrix.diagonal_apply_eq]
  have hpair (i j : Fin n) (hne : i ≠ j) (q : ℍ[ℝ]) : A i i * q = q * A j j := by
    let Y : H := ⟨Matrix.single i j q + Matrix.single j i (star q),by
      change star (Matrix.single i j q + Matrix.single j i (star q) : Q) = _
      rw [star_add,star_single_quaternion,star_single_quaternion,star_star,add_comm]⟩
    have he := congrArg (fun Z : Q => Z i j) (hcomm Y)
    change (A * (Matrix.single i j q + Matrix.single j i (star q))) i j =
      ((Matrix.single i j q + Matrix.single j i (star q)) * A) i j at he
    rwa [mul_add,add_mul,Matrix.add_apply,Matrix.add_apply,Matrix.mul_single_apply_same,
      Matrix.single_mul_apply_same,Matrix.mul_single_apply_of_ne _ _ _ _ _ hne.symm,
      Matrix.single_mul_apply_of_ne _ _ _ _ _ hne,add_zero,add_zero] at he
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have hh := congrArg Fin.val h; simp [i,j] at hh
  have hs : a = (a.re : ℍ[ℝ]) := by
    apply quaternion_scalar_if_central
    intro q
    have hh := hpair i j hij q
    rwa [hadd i,hadd j] at hh
  let r := a.re
  have hA : A = (r : ℝ) • (1 : Q) := by
    rw [← ha]
    apply Matrix.ext
    intro s t
    by_cases hst : s = t
    · subst t
      rw [Matrix.scalar_apply,Matrix.diagonal_apply_eq,hs]
      simp [Matrix.smul_apply,r, ← Quaternion.coe_mul_eq_smul]
    · simp [Matrix.scalar_apply,Matrix.smul_apply,hst]
  exact ⟨r,hA⟩

/-- The kernel is exactly the two real scalar matrices `I` and `-I`. -/
theorem quaternionCongruenceSL_mem_ker_iff (hn : 2 ≤ n) (V : quaternionicSL n) :
    V ∈ C.quaternionCongruenceSL.ker ↔ V.val.val = 1 ∨ V.val.val = -1 := by
  constructor
  · intro h
    obtain ⟨hunit,hcomm⟩ := C.quaternionCongruence_kernel_commute V h
    let A : Q := V.val.val
    obtain ⟨r,hA⟩ := quaternionic_commutes_hermitian_real_scalar hn A hcomm
    let i : Fin n := ⟨0,by omega⟩
    have hr : r * r = 1 := by
      change A * star A = 1 at hunit
      rw [hA,star_smul,star_one,star_trivial,Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul] at hunit
      have he := congrArg (fun Z : Q => (Z i i).re) hunit
      simpa [Matrix.smul_apply] using he
    have hz : r = 1 ∨ r = -1 := by
      have hmul : (r-1)*(r+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hmul with h | h
      · left; linarith
      · right; linarith
    rcases hz with hz | hz
    · left; change A = 1; rw [hA,hz,one_smul]
    · right; change A = -1; rw [hA,hz,neg_one_smul]
  · rintro (h | h)
    all_goals
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      apply LinearMap.ext
      intro x
      apply C.matrixCoordinates_injective
      simp [C.quaternionCongruenceSL_apply,h]

end FiniteMemory.HermitianMatrixCoordinates
