module

public import FiniteMemory.Discussion.ComplexConeComplexification
public import TauCeti.Algebra.Lie.SpecialLinear.Character
public import Mathlib.Algebra.Lie.Sl2

@[expose] public section

noncomputable section

open LieAlgebra Module TauCeti
open scoped Matrix.Norms.L2Operator BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

variable {r : ℕ}

local notation "I" => Fin (r + 2)
local notation "SL" => SpecialLinear.sl I ℂ
local notation "T" => specialLinearDiagonalCartan (r+1) ℂ
local notation "M" => Matrix I I ℂ

/-- The two-by-two elementary triple on a pair of distinct coordinates. -/
theorem elementarySl2 {i j : I} (hij : i ≠ j) :
    IsSl2Triple
      (SpecialLinear.singleSubSingle i j (1 : ℂ))
      (SpecialLinear.single i j hij (1 : ℂ))
      (SpecialLinear.single j i hij.symm (1 : ℂ)) := by
  let H := SpecialLinear.singleSubSingle i j (1 : ℂ)
  have hne : H ≠ 0 := by
    intro h
    have he := congrArg (fun X : SL => X.val i i) h
    simp [H, Matrix.sub_apply, Matrix.single, hij.symm] at he
  refine ⟨hne, ?_, ?_, ?_⟩
  · apply Subtype.ext
    simp only [SpecialLinear.sl_bracket, SpecialLinear.val_single, SpecialLinear.val_singleSubSingle,
      Matrix.single_mul_single_same, one_mul]
  · apply Subtype.ext
    change (Matrix.single i i (1 : ℂ) - Matrix.single j j 1) * Matrix.single i j 1 -
      Matrix.single i j 1 * (Matrix.single i i 1 - Matrix.single j j 1) = _
    simp [sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, hij.symm,
      two_smul]
  · apply Subtype.ext
    change (Matrix.single i i (1 : ℂ) - Matrix.single j j 1) * Matrix.single j i 1 -
      Matrix.single j i 1 * (Matrix.single i i 1 - Matrix.single j j 1) = _
    simp [sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, hij,
      two_smul]
    abel

section Representations

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (s : SpecialLinear.sl (Fin (r + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ V)

/-- Integrality of every simple-coroot value for a finite-dimensional
highest vector. The lowering string is taken in its corresponding elementary sl₂. -/
theorem typeA_simpleCoroot_integral (μ : Module.Dual ℂ T) (v : V) (hv : v ≠ 0)
    (hdiag : ∀ D : T, s D.val v = μ D • v)
    (hupper : ∀ (i j : I) (hij : i < j), s (SpecialLinear.single i j hij.ne (1 : ℂ)) v = 0)
    (i : Fin (r+1)) :
    ∃ m : ℕ, μ (specialLinearDiagonalCartanBasis (r+1) ℂ i) = (m : ℂ) := by
  have hij : i.castSucc < i.succ := Nat.lt_succ_self _
  let h := SpecialLinear.singleSubSingle i.castSucc i.succ (1 : ℂ)
  let e := SpecialLinear.single i.castSucc i.succ hij.ne (1 : ℂ)
  let f := SpecialLinear.single i.succ i.castSucc hij.ne.symm (1 : ℂ)
  let mu := μ (specialLinearDiagonalCartanBasis (r+1) ℂ i)
  have t : IsSl2Triple h e f := elementarySl2 hij.ne
  have hEigen : s h v = mu • v := by
    simpa only [specialLinearDiagonalCartanBasis_apply, h, mu] using
      hdiag (specialLinearDiagonalCartanBasis (r+1) ℂ i)
  by_cases hz : s h = 0
  · rw [hz, LinearMap.zero_apply, eq_comm, smul_eq_zero_iff_left hv] at hEigen
    exact ⟨0, by simpa [mu] using hEigen⟩
  have t' : IsSl2Triple (s h) (s e) (s f) := by
    refine ⟨hz, (s.map_lie e f).symm.trans (congrArg s t.lie_e_f), ?_, ?_⟩
    · calc
        ⁅s h,s e⁆ = s ⁅h,e⁆ := (s.map_lie h e).symm
        _ = s (2 • e) := congrArg s t.lie_h_e_nsmul
        _ = 2 • s e := map_nsmul s 2 e
    · calc
        ⁅s h,s f⁆ = s ⁅h,f⁆ := (s.map_lie h f).symm
        _ = s (-(2 • f)) := congrArg s t.lie_h_f_nsmul
        _ = -(2 • s f) := by rw [map_neg, map_nsmul]
  have hp : t'.HasPrimitiveVectorWith v mu :=
    ⟨hv, hEigen, hupper i.castSucc i.succ hij⟩
  exact hp.exists_nat

end Representations

/-- The coordinate weight at the first diagonal position is the first fundamental
weight, for the pinned standard simple-coroot basis. -/
theorem typeA_firstCoordinate_eq_fundamental :
    specialLinearEpsilon (r+1) ℂ (0 : I) =
      specialLinearFundamentalWeight (r+1) ℂ 0 := by
  apply (specialLinearDiagonalCartanBasis (r+1) ℂ).ext
  intro i
  rw [specialLinearEpsilon_apply_specialLinearDiagonalCartanBasis,
    specialLinearFundamentalWeight_apply_specialLinearDiagonalCartanBasis]
  have hsu : (0 : I) ≠ i.succ := by
    intro h
    exact (Nat.succ_ne_zero i.val) (congrArg Fin.val h).symm
  have hcast : (0 : I) = i.castSucc ↔ i = 0 := by
    constructor
    · intro he
      apply Fin.ext
      exact (congrArg Fin.val he).symm
    · rintro rfl
      rfl
  simp [hsu,hcast]

/-- The only dominant integral pairs that restrict to the first coordinate on
the common real diagonal are the first fundamental weight in one factor and zero
in the other. The premises evaluate the restriction on the simple coroots. -/
theorem complexHalfWeight_labels (μ ν : Module.Dual ℂ T)
    (hμ : ∀ i, ∃ p : ℕ, μ (specialLinearDiagonalCartanBasis (r+1) ℂ i) = (p : ℂ))
    (hν : ∀ i, ∃ q : ℕ, ν (specialLinearDiagonalCartanBasis (r+1) ℂ i) = (q : ℂ))
    (hres : ∀ i, μ (specialLinearDiagonalCartanBasis (r+1) ℂ i) +
      ν (specialLinearDiagonalCartanBasis (r+1) ℂ i) =
        specialLinearEpsilon (r+1) ℂ (0 : I) (specialLinearDiagonalCartanBasis (r+1) ℂ i)) :
    (μ = specialLinearFundamentalWeight (r+1) ℂ 0 ∧ ν = 0) ∨
      (μ = 0 ∧ ν = specialLinearFundamentalWeight (r+1) ℂ 0) := by
  classical
  choose a ha using hμ
  choose b hb using hν
  have he (i : Fin (r+1)) : a i + b i = if i = 0 then 1 else 0 := by
    have h := hres i
    rw [ha, hb, typeA_firstCoordinate_eq_fundamental,
      specialLinearFundamentalWeight_apply_specialLinearDiagonalCartanBasis] at h
    by_cases hi : i = 0
    · rw [ite_eq_left hi] at h ⊢
      exact_mod_cast h
    · rw [ite_eq_right hi] at h ⊢
      exact_mod_cast h
  have hz (i : Fin (r+1)) (hi : i ≠ 0) : a i = 0 ∧ b i = 0 := by
    have h := he i
    rw [ite_eq_right hi] at h
    omega
  have h0 : a 0 = 1 ∧ b 0 = 0 ∨ a 0 = 0 ∧ b 0 = 1 := by
    have h := he 0
    simp only [ite_true, eq_self] at h
    omega
  rcases h0 with ⟨ha0,hb0⟩ | ⟨ha0,hb0⟩
  · left
    constructor <;> apply (specialLinearDiagonalCartanBasis (r+1) ℂ).ext
    · intro i
      rw [ha, specialLinearFundamentalWeight_apply_specialLinearDiagonalCartanBasis]
      by_cases hi : i = 0
      · subst i; simp [ha0]
      · simp [hi, (hz i hi).1]
    · intro i
      rw [hb, LinearMap.zero_apply]
      by_cases hi : i = 0
      · subst i; simp [hb0]
      · simp [(hz i hi).2]
  · right
    constructor <;> apply (specialLinearDiagonalCartanBasis (r+1) ℂ).ext
    · intro i
      rw [ha, LinearMap.zero_apply]
      by_cases hi : i = 0
      · subst i; simp [ha0]
      · simp [(hz i hi).1]
    · intro i
      rw [hb, specialLinearFundamentalWeight_apply_specialLinearDiagonalCartanBasis]
      by_cases hi : i = 0
      · subst i; simp [hb0]
      · simp [hi, (hz i hi).2]

end FiniteMemory.HermitianMatrixCoordinates
