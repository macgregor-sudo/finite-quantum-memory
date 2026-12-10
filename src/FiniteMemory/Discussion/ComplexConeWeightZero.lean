module

public import FiniteMemory.Discussion.ComplexConeHighestWeights
public import TauCeti.Algebra.Lie.SpecialLinear.Root.Basis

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

/-- A diagonal difference, viewed inside the standard Cartan. -/
def standardCartanDifference (i j : I) : T :=
  ⟨SpecialLinear.singleSubSingle i j (1 : ℂ),
    (mem_specialLinearDiagonalCartan_iff (r+1) ℂ _).mpr (by
      intro a b hab
      simp only [SpecialLinear.val_singleSubSingle, Matrix.sub_apply]
      have h₁ : (Matrix.single i i (1 : ℂ)) a b = 0 := by
        by_cases t : i = a
        · subst i; simp [Matrix.single, hab]
        · simp [Matrix.single, t]
      have h₂ : (Matrix.single j j (1 : ℂ)) a b = 0 := by
        by_cases t : j = a
        · subst j; simp [Matrix.single, hab]
        · simp [Matrix.single, t]
      rw [h₁, h₂, sub_self])⟩

/-- The image of an elementary lowering operator kills a weight-zero highest vector. -/
theorem typeA_weightZero_lowering {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (s : SL →ₗ⁅ℂ⁆ End ℂ V) (v : V) (hv : v ≠ 0) {i j : I} (hij : i < j)
    (hd : s (standardCartanDifference i j).val v = 0)
    (he : s (SpecialLinear.single i j hij.ne (1 : ℂ)) v = 0) :
    s (SpecialLinear.single j i hij.ne.symm (1 : ℂ)) v = 0 := by
  let h := SpecialLinear.singleSubSingle i j (1 : ℂ)
  let e := SpecialLinear.single i j hij.ne (1 : ℂ)
  let f := SpecialLinear.single j i hij.ne.symm (1 : ℂ)
  have t : IsSl2Triple h e f := elementarySl2 hij.ne
  have hlie : ⁅s h,s f⁆ = -(2 • s f) := by
    calc
      ⁅s h,s f⁆ = s ⁅h,f⁆ := (s.map_lie h f).symm
      _ = s (-(2 • f)) := congrArg s t.lie_h_f_nsmul
      _ = -(2 • s f) := by rw [map_neg, map_nsmul]
  by_cases hh : s h = 0
  · have hz₀ : (2 : ℕ) • s f = 0 := neg_eq_zero.mp (by simpa only [hh, zero_lie] using hlie.symm)
    have hz : (2 : ℂ) • s f = 0 := by simpa only [two_smul] using hz₀
    change s f v = 0
    rw [(smul_eq_zero.mp hz).resolve_left (by norm_num), LinearMap.zero_apply]
  · have t' : IsSl2Triple (s h) (s e) (s f) := by
      refine ⟨hh, (s.map_lie e f).symm.trans (congrArg s t.lie_e_f), ?_, hlie⟩
      calc
        ⁅s h,s e⁆ = s ⁅h,e⁆ := (s.map_lie h e).symm
        _ = s (2 • e) := congrArg s t.lie_h_e_nsmul
        _ = 2 • s e := map_nsmul s 2 e
    have hp : t'.HasPrimitiveVectorWith v (0 : ℂ) :=
      ⟨hv, by rw [zero_smul]; change s h v = 0; exact hd, he⟩
    have hpow := hp.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by norm_num)
    simp only [Nat.zero_add, pow_one, LieModule.toEnd_apply_apply] at hpow
    change ⁅s f,v⁆ = 0
    exact hpow

/-- A zero-weight highest vector is killed by the entire complex type-A factor. -/
theorem typeA_weightZero_killed {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (s : SL →ₗ⁅ℂ⁆ End ℂ V) (v : V) (hv : v ≠ 0)
    (hd : ∀ D : T, s D.val v = 0)
    (he : ∀ (i j : I) (hij : i < j), s (SpecialLinear.single i j hij.ne (1 : ℂ)) v = 0) :
    ∀ A, s A v = 0 := by
  let kv : SL →ₗ[ℂ] V :=
    { toFun A := s A v
      map_add' A B := by rw [map_add, LinearMap.add_apply]
      map_smul' c A := by rw [map_smul, LinearMap.smul_apply]; rfl }
  suffices hk : kv = 0 from fun A => by
    have h := LinearMap.congr_fun hk A
    change s A v = 0 at h
    exact h
  apply (specialLinearRootBasis (r+1) ℂ).ext
  intro x
  change s (specialLinearRootBasis (r+1) ℂ x) v = 0
  cases x with
  | inl i =>
    rw [specialLinearRootBasis_inl, specialLinearCorootBasis_apply]
    exact hd (standardCartanDifference i.castSucc i.succ)
  | inr p =>
    rw [specialLinearRootBasis_inr]
    let i := p.val.1
    let j := p.val.2
    have hij : i ≠ j := p.property
    have hroot : specialLinearSignedRoot (r+1) ℂ i j hij =
        (specialLinearRootSign (r+1) ℂ i j) • SpecialLinear.single i j hij (1 : ℂ) := by
      apply Subtype.ext
      change (specialLinearSignedRoot (r+1) ℂ i j hij).val =
        (specialLinearRootSign (r+1) ℂ i j) • Matrix.single i j (1 : ℂ)
      rw [specialLinearSignedRoot_val, Matrix.smul_single, smul_eq_mul, mul_one]
    change s (specialLinearSignedRoot (r+1) ℂ i j hij) v = 0
    rw [hroot, map_smul, LinearMap.smul_apply]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [he i j h, smul_zero]
    · rw [typeA_weightZero_lowering s v hv h (hd (standardCartanDifference j i)) (he j i h),
        smul_zero]

end FiniteMemory.HermitianMatrixCoordinates
