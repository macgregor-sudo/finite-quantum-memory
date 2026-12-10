module

public import FiniteMemory.Discussion.ComplexConeWeightZero
public import TauCeti.Algebra.Lie.GeneralLinear.Uniqueness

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
local notation "N" => I → ℂ

/-- Project onto the trace-zero Lie algebra by removing the scalar component. -/
def generalLinearToSpecial : M →ₗ⁅ℂ⁆ SL where
  toFun A := ⟨A - (A.trace / (r+2 : ℂ)) • 1, by
    have hn : (r+2 : ℂ) ≠ 0 := by exact_mod_cast (show r+2 ≠ 0 by omega)
    change (A - (A.trace / (r+2 : ℂ)) • 1).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    rw [div_mul_cancel₀ _ hn, sub_self]⟩
  map_add' A B := by
    apply Subtype.ext
    change A+B - ((A+B).trace/(r+2 : ℂ)) • (1 : M) =
      (A - (A.trace/(r+2 : ℂ)) • 1) + (B - (B.trace/(r+2 : ℂ)) • 1)
    rw [Matrix.trace_add, add_div, add_smul]
    abel
  map_smul' z A := by
    apply Subtype.ext
    change z • A - ((z • A).trace/(r+2 : ℂ)) • (1 : M) =
      z • (A - (A.trace/(r+2 : ℂ)) • 1)
    rw [Matrix.trace_smul, smul_eq_mul, mul_div_assoc, smul_sub, smul_smul]
  map_lie' {A B} := by
    apply Subtype.ext
    have h := LieAlgebra.matrix_trace_commutator_zero I ℂ A B
    change (A*B-B*A).trace = 0 at h
    change A*B-B*A - ((A*B-B*A).trace/(r+2 : ℂ)) • (1 : M) =
      (A-(A.trace/(r+2 : ℂ)) • 1) * (B-(B.trace/(r+2 : ℂ)) • 1) -
        (B-(B.trace/(r+2 : ℂ)) • 1) * (A-(A.trace/(r+2 : ℂ)) • 1)
    rw [h, zero_div, zero_smul, sub_zero]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
    rw [mul_comm (B.trace/(r+2 : ℂ)) (A.trace/(r+2 : ℂ))]
    abel

theorem generalLinearToSpecial_apply (A : M) :
    (generalLinearToSpecial A).val = A - (A.trace / (r+2 : ℂ)) • 1 := rfl

theorem generalLinearToSpecial_coe (A : SL) : generalLinearToSpecial A.val = A := by
  apply Subtype.ext
  rw [generalLinearToSpecial_apply, show A.val.trace = 0 from A.property,
    zero_div, zero_smul, sub_zero]

section Representations

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (s : SpecialLinear.sl (Fin (r+2)) ℂ →ₗ⁅ℂ⁆ End ℂ V)

/-- Extend a special-linear representation so that a scalar matrix acts by its scalar. -/
def extendWithStandardCenter : M →ₗ⁅ℂ⁆ End ℂ V where
  toFun A := s (generalLinearToSpecial A) + (A.trace / (r+2 : ℂ)) • 1
  map_add' A B := by
    simp only [map_add, Matrix.trace_add, add_div, add_smul]
    abel
  map_smul' z A := by
    change s (generalLinearToSpecial (z • A)) + ((z • A).trace/(r+2 : ℂ)) • (1 : End ℂ V) =
      z • (s (generalLinearToSpecial A) + (A.trace/(r+2 : ℂ)) • 1)
    simp only [map_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, smul_add, smul_smul]
  map_lie' {A B} := by
    change s (generalLinearToSpecial ⁅A,B⁆) + ((⁅A,B⁆ : M).trace/(r+2 : ℂ)) • (1 : End ℂ V) =
      ⁅s (generalLinearToSpecial A)+(A.trace/(r+2 : ℂ)) • 1,
        s (generalLinearToSpecial B)+(B.trace/(r+2 : ℂ)) • 1⁆
    simp only [LieAlgebra.matrix_trace_commutator_zero, zero_div, zero_smul, add_zero, LieHom.map_lie,
      lie_add, add_lie, smul_lie, lie_smul]
    simp [Ring.lie_def]

theorem extendWithStandardCenter_apply (A : M) :
    (extendWithStandardCenter s) A = s (generalLinearToSpecial A) + (A.trace / (r+2 : ℂ)) • 1 := rfl

theorem extendWithStandardCenter_coe (A : SL) :
    (extendWithStandardCenter s) A.val = s A := by
  rw [extendWithStandardCenter_apply, generalLinearToSpecial_coe, show A.val.trace = 0 from A.property,
    zero_div, zero_smul, add_zero]

end Representations

/-- The standard action of complex matrices on coordinate vectors. -/
def standardGeneralLinearAction : M →ₗ⁅ℂ⁆ End ℂ N where
  toLinearMap := Matrix.toLin'.toLinearMap
  map_lie' {A B} := by
    change ((A*B-B*A).toLin') = A.toLin' * B.toLin' - B.toLin' * A.toLin'
    rw [map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]
    rfl

/-- The highest-weight uniqueness theorem applied to matrices with the standard central action. -/
theorem typeA_standard_module_unique {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : SL →ₗ⁅ℂ⁆ End ℂ V)
    (hir : ∀ W : Submodule ℂ V, (∀ A, Set.MapsTo (s A) W W) → W = ⊥ ∨ W = ⊤)
    (v : V) (hv : v ≠ 0)
    (hd : ∀ D : T, s D.val v = specialLinearEpsilon (r+1) ℂ (0 : I) D • v)
    (he : ∀ (i j : I) (hij : i < j), s (SpecialLinear.single i j hij.ne (1 : ℂ)) v = 0) :
    ∃ e : V ≃ₗ[ℂ] N, ∀ A : SL, ∀ x : V, e (s A x) = A.val.mulVec (e x) := by
  let g := extendWithStandardCenter s
  let p := standardGeneralLinearAction (r := r)
  let actV : LieRingModule M V := LieRingModule.compLieHom V g
  let _ : LieRingModule M V := actV
  let _ : LieModule ℂ M V := LieModule.compLieHom V g
  let actN : LieRingModule M N := LieRingModule.compLieHom N p
  let _ : LieRingModule M N := actN
  let _ : LieModule ℂ M N := LieModule.compLieHom N p
  let _ : Nontrivial V := ⟨v,0,hv⟩
  let _ : LieModule.IsIrreducible ℂ M V := LieModule.IsIrreducible.mk fun W hW => by
    have hs : ∀ A : SL, Set.MapsTo (s A) W.toSubmodule W.toSubmodule := by
      intro A x hx
      have hl := W.lie_mem (x := A.val) hx
      change g A.val x ∈ W at hl
      rwa [extendWithStandardCenter_coe] at hl
    rcases hir _ hs with h | h
    · exact (hW ((LieSubmodule.toSubmodule_eq_bot W).mp h)).elim
    · exact (LieSubmodule.toSubmodule_eq_top W).mp h
  let _ : LieModule.IsIrreducible ℂ M N := LieModule.IsIrreducible.mk fun W hW => by
    have hs : ∀ (i j : I), i ≠ j → ∀ x ∈ W.toSubmodule, (Matrix.single i j (1 : ℂ)).mulVec x ∈ W.toSubmodule := by
      intro i j hij x hx
      exact W.lie_mem (x := Matrix.single i j (1 : ℂ)) hx
    rcases stable_under_elementary_eq_bot_or_top (by omega : 2 ≤ r+2) W.toSubmodule hs with h | h
    · exact (hW ((LieSubmodule.toSubmodule_eq_bot W).mp h)).elim
    · exact (LieSubmodule.toSubmodule_eq_top W).mp h
  let chi : I → ℂ := Pi.single 0 1
  have hvh : IsGlHighestWeightVector chi v := by
    apply isGlHighestWeightVector_iff.mpr
    refine ⟨hv, ?_, ?_⟩
    · intro i
      let B : M := Matrix.single i i 1
      have hb : B.trace = 1 := Matrix.trace_single_eq_same i 1
      let D : T := ⟨generalLinearToSpecial B, (mem_specialLinearDiagonalCartan_iff (r+1) ℂ _).mpr (by
        intro j k hjk
        rw [generalLinearToSpecial_apply]
        by_cases h : i = j
        · subst i; simp [B, Matrix.sub_apply, Matrix.single, Matrix.smul_apply, hjk]
        · simp [B, Matrix.sub_apply, Matrix.single, Matrix.smul_apply, hjk, h])⟩
      have hx : s (generalLinearToSpecial B) v =
          ((B 0 0) - (1/(r+2 : ℂ))) • v := by
        have hh := hd D
        rw [specialLinearEpsilon_apply] at hh
        change s (generalLinearToSpecial B) v = ((generalLinearToSpecial B).val 0 0) • v at hh
        rwa [generalLinearToSpecial_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          ite_eq_left rfl, smul_eq_mul, mul_one, hb] at hh
      change g B v = chi i • v
      rw [extendWithStandardCenter_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
        hx, hb, ← add_smul, sub_add_cancel]
      congr 1
      unfold B chi
      by_cases hi : i = 0 <;> simp [Matrix.single, hi, eq_comm]
    · intro i j hij
      change g (Matrix.single i j 1) v = 0
      exact (congrArg (fun F : End ℂ V => F v) (extendWithStandardCenter_coe s
        (SpecialLinear.single i j hij.ne (1 : ℂ)))).trans (he i j hij)
  let w : N := Pi.single 0 1
  have hwh : IsGlHighestWeightVector chi w := by
    apply isGlHighestWeightVector_iff.mpr
    refine ⟨fun h => by have hh := congrFun h 0; simp [w] at hh, ?_, ?_⟩
    · intro i
      change (Matrix.single i i (1 : ℂ)).mulVec w = chi i • w
      rw [Matrix.single_mulVec_eq, one_mul]
      by_cases hi : i = 0
      · subst i; rfl
      · simp [w, chi, hi]
    · intro i j hij
      change (Matrix.single i j (1 : ℂ)).mulVec w = 0
      rw [Matrix.single_mulVec_eq, one_mul]
      have hj : j ≠ 0 := fun h => by subst j; exact (Nat.not_lt_zero _) hij
      simp [w, hj]
  let e := lieModuleEquivOfIsGlHighestWeightVector hvh hwh
  refine ⟨e.toLinearEquiv, ?_⟩
  intro A x
  have h := e.map_lie A.val x
  change e (g A.val x) = A.val.mulVec (e x) at h
  rwa [extendWithStandardCenter_coe] at h

end FiniteMemory.HermitianMatrixCoordinates
