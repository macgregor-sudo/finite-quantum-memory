module

public import FiniteMemory.Discussion.ComplexConeAmplitudes
public import FiniteMemory.Tools.ComplexLieAction
public import Mathlib.Algebra.Lie.Prod

@[expose] public section

noncomputable section

open scoped TensorProduct Matrix.Norms.L2Operator
open FiniteMemory.Tools LieAlgebra


attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

variable {n : ℕ}

local notation "M" => ComplexMatrix n
local notation "Rsl" => complexTraceless n
local notation "Csl" => SpecialLinear.sl (Fin n) ℂ

local instance complexSlRealLieAlgebra (n : ℕ) : LieAlgebra ℝ (SpecialLinear.sl (Fin n) ℂ) :=
  LieAlgebra.RestrictScalars.lieAlgebra (R := ℝ) (A := ℂ) (L := SpecialLinear.sl (Fin n) ℂ)

@[simp] theorem conjugateAmplitude_involutive (X : M) :
    conjugateAmplitudeMatrix n (conjugateAmplitudeMatrix n X) = X := by
  ext i j
  simp

theorem conjugateAmplitude_smul_complex (z : ℂ) (X : M) :
    conjugateAmplitudeMatrix n (z • X) = star z • conjugateAmplitudeMatrix n X := by
  ext i j
  simp only [conjugateAmplitudeMatrix_apply, Matrix.smul_apply, smul_eq_mul, star_mul]
  exact mul_comm _ _

theorem trace_conjugateAmplitude (X : M) :
    (conjugateAmplitudeMatrix n X).trace = star X.trace := by
  unfold Matrix.trace Matrix.diag
  simp only [conjugateAmplitudeMatrix_apply, star_sum]

def realToComplexSl : Rsl →ₗ⁅ℝ⁆ Csl where
  toFun A := ⟨A.val, A.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

def realToConjugateSl : Rsl →ₗ⁅ℝ⁆ Csl where
  toFun A := ⟨conjugateAmplitudeMatrix n A.val, by
    change (conjugateAmplitudeMatrix n A.val).trace = 0
    rw [trace_conjugateAmplitude, show A.val.trace = 0 from A.property, star_zero]⟩
  map_add' A B := Subtype.ext (map_add _ A.val B.val)
  map_smul' r A := Subtype.ext (map_smul _ r A.val)
  map_lie' {A B} := by
    apply Subtype.ext
    change conjugateAmplitudeMatrix n (A.val * B.val - B.val * A.val) = _
    simp only [map_sub, map_mul]
    rfl

/-- The holomorphic and antiholomorphic projections on the complexified real special linear algebra. -/
def complexificationSplit (n : ℕ) :
    (ℂ ⊗[ℝ] complexTraceless n) →ₗ⁅ℂ⁆
      (SpecialLinear.sl (Fin n) ℂ × SpecialLinear.sl (Fin n) ℂ) :=
  complexifyLieHom (realToComplexSl.prod realToConjugateSl)

theorem complexificationSplit_tmul (z : ℂ) (B : Rsl) :
    (complexificationSplit n (z ⊗ₜ[ℝ] B)).1.val = z • B.val ∧
      (complexificationSplit n (z ⊗ₜ[ℝ] B)).2.val = z • conjugateAmplitudeMatrix n B.val :=
  ⟨rfl, rfl⟩

private theorem exists_one_I_tensors (t : ℂ ⊗[ℝ] Rsl) :
    ∃ X Y : Rsl, t = (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y := by
  induction t using TensorProduct.inductionOn with
  | tmul z B =>
    refine ⟨z.re • B, z.im • B, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    congr 1
    simp only [Complex.real_smul, mul_one]
    exact (Complex.re_add_im z).symm
  | add x y hx hy =>
    obtain ⟨U,V,he⟩ := hx
    obtain ⟨W,Z,hf⟩ := hy
    refine ⟨U+W,V+Z, ?_⟩
    rw [he,hf,TensorProduct.tmul_add,TensorProduct.tmul_add]
    abel

theorem complexificationSplit_bijective (n : ℕ) :
    Function.Bijective (complexificationSplit n) := by
  constructor
  · apply (injective_iff_map_eq_zero (complexificationSplit n).toLinearMap).mpr
    intro t ht
    obtain ⟨X,Y,rfl⟩ := exists_one_I_tensors t
    have he₁ := congrArg (fun Q : SpecialLinear.sl (Fin n) ℂ × SpecialLinear.sl (Fin n) ℂ => Q.1.val) ht
    have he₂ := congrArg (fun Q : SpecialLinear.sl (Fin n) ℂ × SpecialLinear.sl (Fin n) ℂ => Q.2.val) ht
    simp only [LieHom.coe_toLinearMap, map_add, Prod.fst_add, Prod.fst_zero, AddMemClass.coe_add,
      ZeroMemClass.coe_zero, (complexificationSplit_tmul 1 X).1,
      (complexificationSplit_tmul Complex.I Y).1, one_smul] at he₁
    simp only [LieHom.coe_toLinearMap, map_add, Prod.snd_add, Prod.snd_zero, AddMemClass.coe_add,
      ZeroMemClass.coe_zero, (complexificationSplit_tmul 1 X).2,
      (complexificationSplit_tmul Complex.I Y).2, one_smul] at he₂
    have he := congrArg (conjugateAmplitudeMatrix n) he₂
    rw [map_add, conjugateAmplitude_smul_complex, conjugateAmplitude_involutive,
      conjugateAmplitude_involutive, map_zero, show star Complex.I = -Complex.I by simp] at he
    have hy : Y.val = 0 := by
      have h := he₁.trans he.symm
      have hf : (2 * Complex.I) • Y.val = 0 := by
        linear_combination (norm := module) h
      exact (smul_eq_zero.mp hf).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have hx : X.val = 0 := by simpa only [hy, smul_zero, add_zero] using he₁
    rw [show X = 0 from Subtype.ext hx, show Y = 0 from Subtype.ext hy]
    simp
  · rintro ⟨U,V⟩
    let X : ComplexMatrix n := (1/2 : ℂ) • (U.val + conjugateAmplitudeMatrix n V.val)
    let Y : ComplexMatrix n := (-Complex.I / 2) • (U.val - conjugateAmplitudeMatrix n V.val)
    have hu : U.val.trace = 0 := U.property
    have hv : V.val.trace = 0 := V.property
    have hX : X.trace = 0 := by
      simp [X, Matrix.trace_smul, Matrix.trace_add, trace_conjugateAmplitude, hu, hv]
    have hY : Y.trace = 0 := by
      simp [Y, Matrix.trace_smul, Matrix.trace_sub, trace_conjugateAmplitude, hu, hv]
    let X' : complexTraceless n := ⟨X,hX⟩
    let Y' : complexTraceless n := ⟨Y,hY⟩
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] X' + Complex.I ⊗ₜ[ℝ] Y', ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      simp only [map_add, Prod.fst_add, AddMemClass.coe_add, (complexificationSplit_tmul 1 X').1,
        (complexificationSplit_tmul Complex.I Y').1, one_smul]
      change X + Complex.I • Y = U.val
      unfold X Y
      have hc : Complex.I * (-Complex.I / 2) = 1 / 2 := by
        rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]
      rw [smul_smul, hc]
      module
    · apply Subtype.ext
      simp only [map_add, Prod.snd_add, AddMemClass.coe_add, (complexificationSplit_tmul 1 X').2,
        (complexificationSplit_tmul Complex.I Y').2, one_smul]
      change conjugateAmplitudeMatrix n X + Complex.I • conjugateAmplitudeMatrix n Y = V.val
      unfold X Y
      rw [conjugateAmplitude_smul_complex, conjugateAmplitude_smul_complex, map_add, map_sub,
        conjugateAmplitude_involutive]
      have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
      have hi : star (-Complex.I / 2) = Complex.I / 2 := by simp
      have hc : Complex.I * (Complex.I / 2) = -(1 / 2) := by
        rw [← mul_div_assoc, Complex.I_mul_I, neg_div]
      rw [hhalf, hi, smul_smul, hc]
      module

/-- The complexified real special linear algebra is the direct sum of its
standard and conjugate complex special-linear factors. -/
def complexifiedMatrixSlEquiv (n : ℕ) :
    (ℂ ⊗[ℝ] complexTraceless n) ≃ₗ⁅ℂ⁆
      (SpecialLinear.sl (Fin n) ℂ × SpecialLinear.sl (Fin n) ℂ) :=
  LieEquiv.ofBijective (complexificationSplit n) (complexificationSplit_bijective n)

end FiniteMemory.HermitianMatrixCoordinates
