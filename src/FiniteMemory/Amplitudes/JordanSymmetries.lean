module

public import FiniteMemory.Amplitudes.CompactNormalizer
public import FiniteMemory.Jordan.Representation
public import FiniteMemory.Jordan.StructureTangent
public import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Amplitudes Module Set
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : EuclideanJordanData E)

theorem isCompact_idempotents : IsCompact {p : E | J.product.product p p = p} := by
  let B := J.product.product.toContinuousBilinearMap
  have hc : IsClosed {p : E | J.product.product p p = p} :=
    isClosed_eq (B.continuous₂.comp (continuous_id.prodMk continuous_id)) continuous_id
  apply (isCompact_closedBall (0 : E) ‖J.unit‖).of_isClosed_subset hc
  intro p hp
  rw [Metric.mem_closedBall,dist_zero_right]
  change J.product.product p p = p at hp
  have he := J.associative_inner p p J.unit
  rw [hp,J.product.commutative p J.unit,J.product.unit_left,real_inner_self_eq_norm_sq] at he
  nlinarith [real_inner_le_norm p J.unit,norm_nonneg p,norm_nonneg J.unit]

variable {A : Type*} [Ring A] [Algebra ℝ A] (φ : E →ₗ[ℝ] A)

theorem jordanMap_square (hp : J.PreservesJordanProduct φ) (x : E) :
    φ (J.product.product x x) = φ x * φ x := by
  rw [hp,← two_smul ℝ,smul_smul]
  norm_num

theorem jordanMap_quadratic (hp : J.PreservesJordanProduct φ) (a x : E) :
    φ (J.product.quadraticRepresentation a x) = φ a * φ x * φ a := by
  rw [J.product.quadraticRepresentation_apply,map_sub,map_smul,hp a,hp a,hp,J.jordanMap_square φ hp]
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,mul_assoc]
  module


variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

def idempotentImage (φ : E →ₗ[ℝ] M) : Set M := φ '' {p | J.product.product p p = p}

theorem isCompact_idempotentImage (φ : E →ₗ[ℝ] M) : IsCompact (J.idempotentImage φ) :=
  J.isCompact_idempotents.image φ.continuous_of_finiteDimensional

theorem reflection_mul_self (φ : E →ₗ[ℝ] M) (hp : J.PreservesJordanProduct φ)
    (hu : φ J.unit = 1) (p : E) (hi : J.product.product p p = p) :
    φ ((2:ℝ) • p - J.unit) * φ ((2:ℝ) • p - J.unit) = 1 := by
  have he := J.jordanMap_square φ hp p
  rw [hi] at he
  rw [map_sub,map_smul,hu,two_smul,sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add,he.symm]
  abel

theorem reflection_mem_normalizer (φ : E →ₗ[ℝ] M) (hf : Function.Injective φ)
    (hp : J.PreservesJordanProduct φ) (hu : φ J.unit = 1)
    (p : E) (hi : J.product.product p p = p) :
    φ ((2:ℝ) • p - J.unit) ∈ normalizerMonoid (J.idempotentImage φ) := by
  let a := (2:ℝ) • p - J.unit
  let T := φ a
  have ht : T*T = 1 := J.reflection_mul_self φ hp hu p hi
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    let y := J.product.quadraticRepresentation a x
    have hy : φ y = T * φ x * T := J.jordanMap_quadratic φ hp a x
    have hxs : φ x * φ x = φ x := (J.jordanMap_square φ hp x).symm.trans (congrArg φ hx)
    refine ⟨φ y,⟨y,?_,rfl⟩,?_⟩
    · apply hf
      rw [J.jordanMap_square φ hp, hy]
      calc
        T * φ x * T * (T * φ x * T) = T * φ x * (T*T) * φ x * T := by simp only [mul_assoc]
        _ = T * (φ x * φ x) * T := by rw [ht,mul_one,mul_assoc T (φ x) (φ x)]
        _ = _ := by rw [hxs]
    · rw [hy,mul_assoc _ T T,ht,mul_one]
  · have hh := congrArg (fun A : M => ‖A.det‖) ht
    simp only [Matrix.det_mul,Matrix.det_one,norm_mul,norm_one] at hh
    nlinarith [norm_nonneg T.det]

end FiniteMemory.Jordan.EuclideanJordanData
