module

public import FiniteMemory.Capacity.MatrixFamilies
public import FiniteMemory.Jordan.SlotEmbeddingLower
public import Mathlib.Data.Matrix.Basis

/-! Diagonal primitive frames and the off-diagonal Peirce directions
in the real, complex, and quaternionic matrix Jordan families. -/

@[expose] public section
noncomputable section

open AlbertSequential Module
open scoped BigOperators FiniteMemory Quaternion

namespace FiniteMemory.HermitianMatrixCoordinates

open Jordan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {K : Type*} [DivisionRing K] [StarRing K] [Algebra ℝ K] [StarModule ℝ K]
  {n : ℕ} (C : HermitianMatrixCoordinates J.product K n)

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "L" => J.product.product

omit [Algebra ℝ K] [StarModule ℝ K] in
private theorem star_single (i j : Fin n) (q : K) :
    star (Matrix.single i j q : M) = Matrix.single j i (star q) := by
  ext a b
  change star (Matrix.single i j q b a) = Matrix.single j i (star q) a b
  by_cases ha : j = a <;> by_cases hb : i = b <;> simp [Matrix.single, ha, hb]

def matrixCoordinates : E →ₗ[ℝ] M :=
  (selfAdjoint.submodule ℝ M).subtype.comp C.coordinates.toLinearMap

theorem matrixCoordinates_injective : Function.Injective C.matrixCoordinates :=
  Subtype.coe_injective.comp C.coordinates.injective

def diagonalAtom (i : Fin n) : E :=
  C.coordinates.symm ⟨Matrix.single i i 1, by
    change star (Matrix.single i i (1 : K)) = _
    rw [star_single, star_one]⟩

@[simp] theorem diagonalAtom_coordinates (i : Fin n) :
    C.matrixCoordinates (C.diagonalAtom i) = Matrix.single i i 1 := by
  change (C.coordinates (C.coordinates.symm _)).val = _
  rw [C.coordinates.apply_symm_apply]

omit [StarRing K] [StarModule ℝ K] in
private theorem diagonal_jordan_fixed {i : Fin n} {X : M}
    (h : X = (1 / 2 : ℝ) • (Matrix.single i i 1 * X + X * Matrix.single i i 1)) :
    X = Matrix.single i i (X i i) := by
  ext a b
  by_cases ha : a = i
  · subst a
    by_cases hb : b = i
    · subst b
      simp
    · have he := congrArg (fun A : M => A i b) h
      change X i b = (1 / 2 : ℝ) •
        (((Matrix.single i i 1 : M) * X) i b + (X * (Matrix.single i i 1 : M)) i b) at he
      rw [Matrix.single_mul_apply_same, Matrix.mul_single_apply_of_ne (1 : K) i i i b hb X,
        one_mul, add_zero] at he
      have hzero : X i b = 0 := by linear_combination (norm := module) (2 : ℝ) • he
      simp [hzero, Matrix.single, Ne.symm hb]
  · by_cases hb : b = i
    · subst b
      have he := congrArg (fun A : M => A a i) h
      change X a i = (1 / 2 : ℝ) •
        (((Matrix.single i i 1 : M) * X) a i + (X * (Matrix.single i i 1 : M)) a i) at he
      rw [Matrix.single_mul_apply_of_ne (1 : K) i i a i ha X, Matrix.mul_single_apply_same,
        mul_one, zero_add] at he
      have hzero : X a i = 0 := by linear_combination (norm := module) (2 : ℝ) • he
      simp [hzero, Matrix.single, Ne.symm ha]
    · have he := congrArg (fun A : M => A a b) h
      change X a b = (1 / 2 : ℝ) •
        (((Matrix.single i i 1 : M) * X) a b + (X * (Matrix.single i i 1 : M)) a b) at he
      rw [Matrix.single_mul_apply_of_ne (1 : K) i i a b ha X, Matrix.mul_single_apply_of_ne (1 : K) i i a b hb X,
        add_zero, smul_zero] at he
      simp [he, Matrix.single, Ne.symm ha, Ne.symm hb]

theorem diagonalAtom_isAtom (i : Fin n) : J.IsAtom (C.diagonalAtom i) := by
  let c := C.diagonalAtom i
  have h := C.diagonalAtom_coordinates i
  refine ⟨?_, ?_, ?_⟩
  · apply C.matrixCoordinates_injective
    have e := C.product c c
    change C.matrixCoordinates (L c c) = (1 / 2 : ℝ) •
      (C.matrixCoordinates c * C.matrixCoordinates c + C.matrixCoordinates c * C.matrixCoordinates c) at e
    rw [e, h, Matrix.single_mul_single_same, one_mul]
    module
  · intro hz
    have e := congrArg (fun A : M => A i i) (h.symm.trans ((congrArg C.matrixCoordinates hz).trans (map_zero _)))
    simp at e
  · intro x y hx _ hxy hsum
    have hcx : L c x = x := by
      change x + y = c at hsum
      rw [← hsum, map_add, LinearMap.add_apply, hx, J.product.commutative y x, hxy, add_zero]
    have hfix := C.product c x
    change C.matrixCoordinates (L c x) = (1 / 2 : ℝ) •
      (C.matrixCoordinates c * C.matrixCoordinates x + C.matrixCoordinates x * C.matrixCoordinates c) at hfix
    rw [hcx, h] at hfix
    let X := C.matrixCoordinates x
    have hX : X = Matrix.single i i (X i i) := diagonal_jordan_fixed hfix
    have hXX : X * X = X := by
      have e := C.product x x
      change C.matrixCoordinates (L x x) = (1 / 2 : ℝ) • (X * X + X * X) at e
      rw [hx] at e
      change X = (1 / 2 : ℝ) • (X * X + X * X) at e
      linear_combination (norm := module) -e
    have hscalar : X i i * X i i = X i i := by
      rw [hX, Matrix.single_mul_single_same] at hXX
      simpa only [Matrix.single_apply_same] using congrArg (fun A : M => A i i) hXX
    have hi : X i i = 0 ∨ X i i = 1 := IsIdempotentElem.eq_zero_or_one hscalar
    rcases hi with hz | he
    · left
      apply C.matrixCoordinates_injective
      change X = C.matrixCoordinates 0
      rw [hX, hz, Matrix.single_zero, map_zero]
    · right
      have he' : x = c := C.matrixCoordinates_injective (hX.trans (he ▸ h.symm))
      exact add_left_cancel (he' ▸ hsum.trans (add_zero c).symm)

def diagonalFrame : J.Frame n where
  atom := C.diagonalAtom
  isAtom := C.diagonalAtom_isAtom
  orthogonal i j hij := by
    apply C.matrixCoordinates_injective
    have h := C.product (C.diagonalAtom i) (C.diagonalAtom j)
    change C.matrixCoordinates (L (C.diagonalAtom i) (C.diagonalAtom j)) = (1 / 2 : ℝ) •
      (C.matrixCoordinates (C.diagonalAtom i) * C.matrixCoordinates (C.diagonalAtom j) +
        C.matrixCoordinates (C.diagonalAtom j) * C.matrixCoordinates (C.diagonalAtom i)) at h
    rw [h, map_zero, diagonalAtom_coordinates, diagonalAtom_coordinates,
      Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      add_zero, smul_zero]
  sum_eq_unit := by
    apply C.matrixCoordinates_injective
    rw [map_sum]
    simp only [diagonalAtom_coordinates]
    exact (Matrix.sum_single_one (α := K)).trans C.unit.symm

include C in
theorem rank_eq_matrixSize : J.rank = n := (J.frame_size_eq_rank C.diagonalFrame).symm

include C in
theorem matrixSize_le_embedding_dim (hJ : J.IsSimple) {d : ℕ}
    (e : FaithfulHermitianJordanEmbedding J.product d) : n ≤ d := by
  rw [← C.rank_eq_matrixSize]
  exact Nat.le_of_dvd (EuclideanJordanData.embedding_dim_pos e hJ)
    (EuclideanJordanData.rank_dvd_embedding_dim e hJ)

private def offdiagMatrix (i j : Fin n) : K →ₗ[ℝ] M where
  toFun z := Matrix.single i j z + Matrix.single j i (star z)
  map_add' a b := by
    simp only [star_add, Matrix.single_add]
    abel
  map_smul' a b := by
    ext s t
    by_cases hs : i = s <;> by_cases ht : j = t <;> by_cases hs' : j = s <;> by_cases ht' : i = t <;>
      simp [Matrix.single, hs, ht, hs', ht', star_smul, smul_add]

theorem coefficient_finrank_le_slot [FiniteDimensional ℝ K] {i j : Fin n} (hij : i ≠ j) :
    finrank ℝ K ≤ finrank ℝ (C.diagonalFrame.slot i j) := by
  let A := offdiagMatrix (K := K) i j
  have hAst (z : K) : A z ∈ selfAdjoint.submodule ℝ M := by
    change star (Matrix.single i j z + Matrix.single j i (star z)) = _
    rw [star_add, star_single, star_single, star_star, add_comm]
    rfl
  let f : K →ₗ[ℝ] E := C.coordinates.symm.toLinearMap.comp (A.codRestrict _ hAst)
  have hf (z : K) : C.matrixCoordinates (f z) = A z := by
    change (C.coordinates (C.coordinates.symm _)).val = _
    rw [C.coordinates.apply_symm_apply]
    rfl
  have haLeft (z : K) : L (C.diagonalAtom i) (f z) = (1 / 2 : ℝ) • f z := by
    apply C.matrixCoordinates_injective
    have h := C.product (C.diagonalAtom i) (f z)
    change C.matrixCoordinates (L (C.diagonalAtom i) (f z)) = (1 / 2 : ℝ) •
      (C.matrixCoordinates (C.diagonalAtom i) * C.matrixCoordinates (f z) +
        C.matrixCoordinates (f z) * C.matrixCoordinates (C.diagonalAtom i)) at h
    rw [h, map_smul, diagonalAtom_coordinates, hf]
    change (1 / 2 : ℝ) • ((Matrix.single i i 1 : M) *
      (Matrix.single i j z + Matrix.single j i (star z)) +
      (Matrix.single i j z + Matrix.single j i (star z)) * Matrix.single i i 1) =
      (1 / 2 : ℝ) • (Matrix.single i j z + Matrix.single j i (star z))
    simp only [mul_add, add_mul, Matrix.single_mul_single_same, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      add_zero, zero_add]
  have haRight (z : K) : L (C.diagonalAtom j) (f z) = (1 / 2 : ℝ) • f z := by
    apply C.matrixCoordinates_injective
    have h := C.product (C.diagonalAtom j) (f z)
    change C.matrixCoordinates (L (C.diagonalAtom j) (f z)) = (1 / 2 : ℝ) •
      (C.matrixCoordinates (C.diagonalAtom j) * C.matrixCoordinates (f z) +
        C.matrixCoordinates (f z) * C.matrixCoordinates (C.diagonalAtom j)) at h
    rw [h, map_smul, diagonalAtom_coordinates, hf]
    change (1 / 2 : ℝ) • ((Matrix.single j j 1 : M) *
      (Matrix.single i j z + Matrix.single j i (star z)) +
      (Matrix.single i j z + Matrix.single j i (star z)) * Matrix.single j j 1) =
      (1 / 2 : ℝ) • (Matrix.single i j z + Matrix.single j i (star z))
    simp only [mul_add, add_mul, Matrix.single_mul_single_same, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      add_zero, zero_add, add_comm]
  let g := f.codRestrict (C.diagonalFrame.slot i j) fun z =>
    (C.diagonalFrame.mem_slot_iff hij).mpr ⟨J.mem_peirceSpace.mpr (haLeft z),
      J.mem_peirceSpace.mpr (haRight z)⟩
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  intro x y h
  have hh := congrArg (fun v : C.diagonalFrame.slot i j => C.matrixCoordinates v.val) h
  change C.matrixCoordinates (f x) = C.matrixCoordinates (f y) at hh
  rw [hf, hf] at hh
  have hxy := congrArg (fun X : M => X i j) hh
  change (Matrix.single i j x + Matrix.single j i (star x) : M) i j =
    (Matrix.single i j y + Matrix.single j i (star y) : M) i j at hxy
  simpa [Matrix.single, hij.symm] using hxy

end FiniteMemory.HermitianMatrixCoordinates

namespace FiniteMemory.HermitianMatrixCoordinates

open Jordan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n d : ℕ}

theorem quaternionic_embedding_dim_lower (C : HermitianMatrixCoordinates J.product ℍ[ℝ] n)
    (hn : 2 ≤ n) (hJ : J.IsSimple) (e : FaithfulHermitianJordanEmbedding J.product d) : 2 * n ≤ d := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; exact (by decide : 0 ≠ (1 : ℕ)) (congrArg Fin.val h)
  have hd := C.coefficient_finrank_le_slot hij
  rw [Quaternion.finrank_eq_four] at hd
  rw [← C.rank_eq_matrixSize]
  exact C.diagonalFrame.twice_rank_le_embedding_dim_of_slot e hJ hij (by omega)

end FiniteMemory.HermitianMatrixCoordinates
