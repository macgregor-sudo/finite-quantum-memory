module

public import FiniteMemory.Jordan.EIVRestriction
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

open Module
open scoped BigOperators

namespace FiniteMemory.Jordan.EIV

private def inverseCartanNumerator : Matrix (Fin 6) (Fin 6) ℤ :=
  !![4,3,5,6,4,2; 3,6,6,9,6,3; 5,6,10,12,8,4;
     6,9,12,18,12,6; 4,6,8,12,10,5; 2,3,4,6,5,4]

private theorem inverseCartanNumerator_mul : ∀ i j : Fin 6,
    (∑ k, inverseCartanNumerator i k * CartanMatrix.E 6 k j) =
      if i = j then 3 else 0 := by decide

section OrdinaryBase

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] {P : RootPairing ι K M N}
  [P.IsRootSystem] [P.IsCrystallographic]

/-- The simple root as a functional on the absolute coroot space, that is, the coroot space of the
complexified Lie algebra, not of the restricted roots. -/
def ordinarySimpleFunctional (b : P.Base) (numbering : Fin 6 ≃ b.support) (i : Fin 6) :
    Dual K N := P.toLinearMap (P.root (numbering i : b.support))

/-- The absolute fundamental weight in the specified numbering, dual to its simple coroot. -/
def ordinaryFundamentalWeight (b : P.Base) (numbering : Fin 6 ≃ b.support) (i : Fin 6) :
    Dual K N := by
  classical
  exact b.toCoweightBasis.dualBasis (numbering i)

omit [CharZero K] [P.IsCrystallographic] in
theorem ordinaryFundamentalWeight_apply_coroot (b : P.Base)
    (numbering : Fin 6 ≃ b.support) (i j : Fin 6) :
    ordinaryFundamentalWeight b numbering i (P.coroot (numbering j : b.support)) =
      if i = j then 1 else 0 := by
  classical
  rw [← b.toCoweightBasis_apply, ordinaryFundamentalWeight, Basis.dualBasis_apply_self]
  by_cases h : i = j
  · subst j
    simp
  · have h' : numbering j ≠ numbering i := fun he => h (numbering.injective he.symm)
    simp [h, h']

private theorem ordinaryFundamentalWeight_eq_sum (b : P.Base)
    (numbering : Fin 6 ≃ b.support)
    (hCartan : ∀ i j, b.cartanMatrix (numbering i) (numbering j) = CartanMatrix.E 6 i j)
    (i : Fin 6) :
    ordinaryFundamentalWeight b numbering i =
      ∑ k, ((inverseCartanNumerator i k : K) / 3) • ordinarySimpleFunctional b numbering k := by
  classical
  apply b.toCoweightBasis.ext
  intro s
  obtain ⟨j,rfl⟩ := numbering.surjective s
  have hpair (k : Fin 6) :
      ordinarySimpleFunctional b numbering k (b.toCoweightBasis (numbering j)) =
        (CartanMatrix.E 6 k j : K) := by
    rw [ordinarySimpleFunctional, b.toCoweightBasis_apply, P.root_coroot_eq_pairing,
      ← b.algebraMap_cartanMatrixIn_apply ℤ, ← hCartan]
    rfl
  have hinv :
      (∑ k, (inverseCartanNumerator i k : K) * (CartanMatrix.E 6 k j : K)) =
        if i = j then 3 else 0 := by
    have hi := congrArg (fun z : ℤ => (z : K)) (inverseCartanNumerator_mul i j)
    push_cast at hi
    split_ifs at hi ⊢ <;> exact hi
  rw [ordinaryFundamentalWeight, Basis.dualBasis_apply_self]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hpair, smul_eq_mul]
  have hsum : (∑ k, ((inverseCartanNumerator i k : K) / 3) * (CartanMatrix.E 6 k j : K)) =
      (∑ k, (inverseCartanNumerator i k : K) * (CartanMatrix.E 6 k j : K)) / 3 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum, hinv]
  by_cases h : i = j
  · subst j
    norm_num
  · have h' : numbering i ≠ numbering j := fun he => h (numbering.injective he)
    simp [h, Ne.symm h']

end OrdinaryBase

section Restriction

variable {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]

/-- First restricted fundamental weight of the A₂ simple pair `α, γ`. -/
def leftRestrictedFundamental (α γ : W) : W := (2 / 3 : K) • α + (1 / 3 : K) • γ

/-- Second restricted fundamental weight of the A₂ simple pair `α, γ`. -/
def rightRestrictedFundamental (α γ : W) : W := (1 / 3 : K) • α + (2 / 3 : K) • γ

variable {ι M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [Finite ι] {P : RootPairing ι K M N} [P.IsRootSystem] [P.IsCrystallographic]

/-- Restrict each absolute fundamental weight of the marked E₆ base. The two
coefficients are in restricted fundamental coordinates for the simple pair `α, γ`. -/
theorem restrict_ordinaryFundamentalWeight (b : P.Base) (numbering : Fin 6 ≃ b.support)
    (hCartan : ∀ i j, b.cartanMatrix (numbering i) (numbering j) = CartanMatrix.E 6 i j)
    (res : Dual K N →ₗ[K] W) (α γ : W)
    (hLeft : res (ordinarySimpleFunctional b numbering 0) = α)
    (hRight : res (ordinarySimpleFunctional b numbering 5) = γ)
    (hBlack : ∀ i : Fin 4, res (ordinarySimpleFunctional b numbering ⟨i.val+1, by omega⟩) = 0)
    (i : Fin 6) :
    res (ordinaryFundamentalWeight b numbering i) =
      ((fundamental i).1 : K) • leftRestrictedFundamental (K := K) α γ +
      ((fundamental i).2 : K) • rightRestrictedFundamental (K := K) α γ := by
  have h₁ : res (ordinarySimpleFunctional b numbering 1) = 0 := hBlack 0
  have h₂ : res (ordinarySimpleFunctional b numbering 2) = 0 := hBlack 1
  have h₃ : res (ordinarySimpleFunctional b numbering 3) = 0 := hBlack 2
  have h₄ : res (ordinarySimpleFunctional b numbering 4) = 0 := hBlack 3
  rw [ordinaryFundamentalWeight_eq_sum b numbering hCartan, map_sum]
  simp only [map_smul]
  rw [Fin.sum_univ_six]
  simp only [hLeft, h₁, h₂, h₃, h₄, hRight, smul_zero, add_zero]
  fin_cases i <;>
    norm_num [inverseCartanNumerator, fundamental, leftRestrictedFundamental, rightRestrictedFundamental] <;>
    module

end Restriction

/-- Apply the same calculation to the restriction along a split Cartan inclusion. -/
theorem ordinaryFundamentalWeight_comp
    {ι K M N A : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup A] [Module K A] [Finite ι]
    {P : RootPairing ι K M N} [P.IsRootSystem] [P.IsCrystallographic]
    (b : P.Base) (numbering : Fin 6 ≃ b.support)
    (hCartan : ∀ i j, b.cartanMatrix (numbering i) (numbering j) = CartanMatrix.E 6 i j)
    (incl : A →ₗ[K] N) (α γ : Dual K A)
    (hLeft : (ordinarySimpleFunctional b numbering 0).comp incl = α)
    (hRight : (ordinarySimpleFunctional b numbering 5).comp incl = γ)
    (hBlack : ∀ i : Fin 4, (ordinarySimpleFunctional b numbering ⟨i.val+1, by omega⟩).comp incl = 0)
    (i : Fin 6) :
    (ordinaryFundamentalWeight b numbering i).comp incl =
      ((fundamental i).1 : K) • leftRestrictedFundamental (K := K) α γ +
      ((fundamental i).2 : K) • rightRestrictedFundamental (K := K) α γ :=
  restrict_ordinaryFundamentalWeight b numbering hCartan incl.dualMap α γ hLeft hRight hBlack i

end FiniteMemory.Jordan.EIV
