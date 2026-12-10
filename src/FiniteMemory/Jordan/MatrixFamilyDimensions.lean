module

public import FiniteMemory.Jordan.PeirceMatrixFamilies
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Complex.Module

/-! The diagonal and strictly upper triangle give independent real
coordinates on each associative Hermitian matrix family. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.HermitianMatrixCoordinates

open Module
open scoped Quaternion FiniteMemory

variable {n : ℕ} {K : Type*} [Ring K] [StarRing K] [Algebra ℝ K] [StarModule ℝ K]
local notation "H" => selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) K)
local notation "D" => selfAdjoint.submodule ℝ K
local notation "U" => AlbertSequential.UnitalJordanProduct.IncreasingFramePairs n

private def coordinatesUpper : H →ₗ[ℝ] ((Fin n → D) × (U → K)) where
  toFun X := (fun i => ⟨X.val i i, congrArg (fun Y : Matrix (Fin n) (Fin n) K => Y i i) X.property⟩,
    fun p => X.val p.val.1 p.val.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coordinatesUpper_bijective : Function.Bijective (coordinatesUpper (n := n) (K := K)) := by
  constructor
  · intro X Y h
    apply Subtype.ext
    funext i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact congrArg (fun v : (Fin n → D) × (U → K) => v.2 ⟨(i,j),hlt⟩) h
    · exact congrArg (fun v : (Fin n → D) × (U → K) => (v.1 i).val) h
    · have he := congrArg (fun v : (Fin n → D) × (U → K) => v.2 ⟨(j,i),hgt⟩) h
      change X.val j i = Y.val j i at he
      have hx := congrArg (fun Z : Matrix (Fin n) (Fin n) K => Z i j) X.property
      have hy := congrArg (fun Z : Matrix (Fin n) (Fin n) K => Z i j) Y.property
      exact hx.symm.trans ((congrArg star he).trans hy)
  · rintro ⟨d,u⟩
    let Y : Matrix (Fin n) (Fin n) K := fun i j =>
      if h : i < j then u ⟨(i,j),h⟩
      else if h : j < i then star (u ⟨(j,i),h⟩) else (d i).val
    have hY : IsSelfAdjoint Y := by
      ext i j
      change star (Y j i) = Y i j
      rcases lt_trichotomy i j with h | rfl | h
      · simp [Y,h,h.not_gt]
      · simp only [Y,lt_irrefl,dite_false]
        exact (d i).property
      · simp [Y,h,h.not_gt]
    refine ⟨⟨Y,hY⟩, Prod.ext ?_ ?_⟩
    · funext i
      apply Subtype.ext
      change Y i i = (d i).val
      simp [Y]
    · funext ⟨⟨i,j⟩,h⟩
      change Y i j = _
      simp [Y,h]

private theorem upper_card : Fintype.card U = n.choose 2 := by
  rw [Fintype.card_subtype]
  simpa using (Fintype.card_product_filter_lt (α := Fin n))

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : AlbertSequential.UnitalJordanProduct E}

theorem carrier_finrank [FiniteDimensional ℝ K] (C : HermitianMatrixCoordinates P K n) :
    finrank ℝ E = n * finrank ℝ D + n.choose 2 * finrank ℝ K := by
  let e := LinearEquiv.ofBijective (coordinatesUpper (n := n) (K := K)) coordinatesUpper_bijective
  rw [C.coordinates.finrank_eq,e.finrank_eq,Module.finrank_prod]
  simp [Module.finrank_pi_fintype,upper_card]

private def quaternionSelfAdjoint : (selfAdjoint.submodule ℝ ℍ[ℝ]) ≃ₗ[ℝ] ℝ where
  toFun q := q.val.re
  invFun r := ⟨(r : ℍ[ℝ]), by change star (r : ℍ[ℝ]) = _; simp⟩
  left_inv q := Subtype.ext (Quaternion.star_eq_self.mp q.property).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem real_carrier_finrank (C : HermitianMatrixCoordinates P ℝ n) :
    finrank ℝ E = n + n.choose 2 := by
  have h : selfAdjoint.submodule ℝ ℝ = ⊤ := top_unique fun x _ => (rfl : star x = x)
  rw [C.carrier_finrank,h,finrank_top]
  simp

theorem complex_carrier_finrank (C : HermitianMatrixCoordinates P ℂ n) :
    finrank ℝ E = n + 2 * n.choose 2 := by
  have h : finrank ℝ (selfAdjoint.submodule ℝ ℂ) = 1 :=
    Complex.selfAdjointEquiv.finrank_eq.trans (finrank_self ℝ)
  rw [C.carrier_finrank,h,Complex.finrank_real_complex]
  omega

theorem quaternion_carrier_finrank (C : HermitianMatrixCoordinates P ℍ[ℝ] n) :
    finrank ℝ E = n + 4 * n.choose 2 := by
  rw [C.carrier_finrank, quaternionSelfAdjoint.finrank_eq, finrank_self, Quaternion.finrank_eq_four]
  omega

private theorem twice_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, mul_comm]
  exact Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self n)

theorem real_carrier_dimension (C : HermitianMatrixCoordinates P ℝ n) :
    finrank ℝ E = n * (n+1) / 2 := by
  rw [C.real_carrier_finrank]
  have h := twice_choose_two n
  cases n with
  | zero => decide
  | succ k =>
    simp only [Nat.add_one_sub_one] at h
    have he : (k+1) * (k+1+1) = 2 * ((k+1) + (k+1).choose 2) := by nlinarith
    rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem complex_carrier_dimension (C : HermitianMatrixCoordinates P ℂ n) :
    finrank ℝ E = n ^ 2 := by
  rw [C.complex_carrier_finrank, twice_choose_two]
  cases n with
  | zero => decide
  | succ k => simp [pow_two]; ring

theorem quaternion_carrier_dimension (C : HermitianMatrixCoordinates P ℍ[ℝ] n) :
    finrank ℝ E = n * (2*n-1) := by
  rw [C.quaternion_carrier_finrank, show 4 * n.choose 2 = 2 * (2 * n.choose 2) by omega, twice_choose_two]
  cases n with
  | zero => decide
  | succ k =>
    rw [show 2*(k+1)-1 = 2*k+1 by omega, Nat.add_one_sub_one]
    ring

end FiniteMemory.HermitianMatrixCoordinates

namespace FiniteMemory.Jordan.EuclideanJordanData

open scoped Quaternion
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a specified frame size at least three the four alternatives in the
simple Jordan classification are pairwise disjoint. -/
theorem matrixFamilies_exclusive (J : EuclideanJordanData E) (hJ : J.IsSimple)
    {n : ℕ} (hn : 3 ≤ n) :
    (HermitianMatrixCoordinates J.product ℝ n →
      ¬ Nonempty (HermitianMatrixCoordinates J.product ℂ n) ∧
      ¬ Nonempty (HermitianMatrixCoordinates J.product ℍ[ℝ] n) ∧ ¬ J.IsAlbert) ∧
    (HermitianMatrixCoordinates J.product ℂ n →
      ¬ Nonempty (HermitianMatrixCoordinates J.product ℍ[ℝ] n) ∧ ¬ J.IsAlbert) ∧
    (HermitianMatrixCoordinates J.product ℍ[ℝ] n → ¬ J.IsAlbert) := by
  have hp : 0 < n.choose 2 := Nat.choose_pos (by omega)
  have hs := (J.finiteHermitianEmbedding_iff_not_isAlbert hJ).mp
  refine ⟨fun C => ⟨?_, ?_, hs ⟨_, ⟨C.realEmbedding⟩⟩⟩,
    fun C => ⟨?_, hs ⟨_, ⟨C.complexEmbedding⟩⟩⟩, fun C => hs ⟨_, ⟨C.quaternionicEmbedding⟩⟩⟩
  · rintro ⟨B⟩
    have := C.real_carrier_finrank
    have := B.complex_carrier_finrank
    omega
  · rintro ⟨B⟩
    have := C.real_carrier_finrank
    have := B.quaternion_carrier_finrank
    omega
  · rintro ⟨B⟩
    have := C.complex_carrier_finrank
    have := B.quaternion_carrier_finrank
    omega

end FiniteMemory.Jordan.EuclideanJordanData
