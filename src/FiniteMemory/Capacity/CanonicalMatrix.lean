/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Capacity.MatrixFamilies
public import JordanProductTransport
public import TauCeti.Analysis.Matrix.Frobenius

@[expose] public section

noncomputable section

namespace FiniteMemory

open AlbertSequential
open scoped Quaternion Matrix.Norms.Frobenius FiniteMemory

variable {K : Type*} [Ring K] [StarRing K] [Algebra ℝ K] [StarModule ℝ K] {n : ℕ}

abbrev HermitianMatrixSpace (K : Type*) (n : ℕ) [Ring K] [StarRing K]
    [Algebra ℝ K] [StarModule ℝ K] := ↥(selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) K))

def halfAnticommutator (x y : HermitianMatrixSpace K n) : HermitianMatrixSpace K n :=
  ⟨(1 / 2 : ℝ) • (x.val * y.val + y.val * x.val), by
    change star ((1 / 2 : ℝ) • (x.val * y.val + y.val * x.val)) = _
    rw [star_smul, star_trivial, star_add, star_mul, star_mul, x.property, y.property, add_comm]⟩

/-- The full self-adjoint matrix space with half the anticommutator as product. -/
def fullHermitianProduct (K : Type*) (n : ℕ) [Ring K] [StarRing K] [Algebra ℝ K] [StarModule ℝ K] :
    UnitalJordanProduct (HermitianMatrixSpace K n) where
  product := LinearMap.mk₂ ℝ halfAnticommutator
    (by intros; apply Subtype.ext; dsimp [halfAnticommutator]; simp only [add_mul, mul_add]; module)
    (by intros; apply Subtype.ext; dsimp [halfAnticommutator];
        simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]; module)
    (by intros; apply Subtype.ext; dsimp [halfAnticommutator]; simp only [add_mul, mul_add]; module)
    (by intros; apply Subtype.ext; dsimp [halfAnticommutator];
        simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]; module)
  unit := ⟨1, star_one _⟩
  commutative x y := Subtype.ext (by change (1 / 2 : ℝ) • (_ + _) = (1 / 2 : ℝ) • (_ + _); rw [add_comm])
  unit_left x := Subtype.ext (by
    change (1 / 2 : ℝ) • (1 * x.val + x.val * 1) = x.val
    rw [one_mul, mul_one]
    module)
  jordan_identity x y := by
    apply Subtype.ext
    change (halfAnticommutator (halfAnticommutator x y) (halfAnticommutator x x)).val =
      (halfAnticommutator x (halfAnticommutator y (halfAnticommutator x x))).val
    dsimp only [halfAnticommutator]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_add, smul_smul, mul_assoc]
    abel

/-- A faithful complex star representation gives the real Frobenius norm on a full matrix family. -/
structure HermitianHilbertModel (K : Type*) (n : ℕ) [Ring K] [StarRing K] [Algebra ℝ K] where
  dim : ℕ
  starMap : Matrix (Fin n) (Fin n) K →⋆ₐ[ℝ] ComplexMatrix dim
  injective : Function.Injective starMap

namespace HermitianHilbertModel

variable (P : HermitianHilbertModel K n)

def Carrier (_ : HermitianHilbertModel K n) := HermitianMatrixSpace K n

instance : AddCommGroup P.Carrier := inferInstanceAs (AddCommGroup (HermitianMatrixSpace K n))
instance instCarrierModule : Module ℝ P.Carrier := inferInstanceAs (Module ℝ (HermitianMatrixSpace K n))

def coordinates : P.Carrier ≃ₗ[ℝ] HermitianMatrixSpace K n := LinearEquiv.refl ℝ _

def complexCoordinates : P.Carrier →ₗ[ℝ] HermitianMatrixSpace ℂ P.dim :=
  ((P.starMap.toLinearMap.comp (selfAdjoint.submodule ℝ _).subtype).comp P.coordinates.toLinearMap).codRestrict _
    (fun x => by
      change star (P.starMap (P.coordinates x).val) = P.starMap (P.coordinates x).val
      rw [← map_star, (P.coordinates x).property])

theorem complexCoordinates_injective : Function.Injective P.complexCoordinates := by
  intro x y h
  apply P.coordinates.injective
  apply Subtype.ext
  exact P.injective (congrArg Subtype.val h)

def ambient : P.Carrier →ₗ[ℝ] ComplexMatrix P.dim :=
  (selfAdjoint.submodule ℝ _).subtype.comp P.complexCoordinates

theorem ambient_injective : Function.Injective P.ambient :=
  Subtype.val_injective.comp P.complexCoordinates_injective

instance : NormedAddCommGroup P.Carrier :=
  NormedAddCommGroup.induced _ _ P.ambient.toAddMonoidHom P.ambient_injective

instance : FiniteDimensional ℝ P.Carrier :=
  FiniteDimensional.of_injective P.ambient P.ambient_injective

instance instCarrierNormedSpace : NormedSpace ℝ P.Carrier where
  __ := instCarrierModule P
  norm_smul_le r x := by
    change ‖P.ambient (r • x)‖ ≤ ‖r‖ * ‖P.ambient x‖
    rw [map_smul]
    exact norm_smul_le r (P.ambient x)

instance : InnerProductSpace ℝ P.Carrier where
  __ := instCarrierNormedSpace P
  inner x y := inner ℝ (P.ambient x) (P.ambient y)
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) (P.ambient x)
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm (𝕜 := ℝ) (P.ambient x) (P.ambient y)
  add_left x y z := by rw [map_add, inner_add_left]
  smul_left x y r := by
    rw [map_smul]
    change inner ℝ (r • P.ambient x) (P.ambient y) = r * inner ℝ (P.ambient x) (P.ambient y)
    simp only [Matrix.frobenius_inner_def, Matrix.smul_apply, real_inner_smul_left, Finset.mul_sum]

def product : UnitalJordanProduct P.Carrier := (fullHermitianProduct K n).transportProduct P.coordinates

theorem coe_product (x y : P.Carrier) : (P.coordinates (P.product.product x y)).val =
    (1 / 2 : ℝ) • ((P.coordinates x).val * (P.coordinates y).val +
      (P.coordinates y).val * (P.coordinates x).val) :=
  congrArg Subtype.val ((fullHermitianProduct K n).transportProduct_apply P.coordinates x y)

theorem coe_complexCoordinates_product (x y : P.Carrier) :
    (P.complexCoordinates (P.product.product x y)).val =
    (1 / 2 : ℝ) • ((P.complexCoordinates x).val * (P.complexCoordinates y).val +
      (P.complexCoordinates y).val * (P.complexCoordinates x).val) := by
  change P.starMap (P.coordinates (P.product.product x y)).val = _
  rw [P.coe_product, map_smul, map_add, map_mul, map_mul]
  rfl

/-- The full Hermitian matrix Jordan algebra with its induced real Frobenius form. -/
def jordan : Jordan.EuclideanJordanData P.Carrier where
  product := P.product
  associative_inner x y z := by
    have hInner (a b : P.Carrier) : inner ℝ a b =
        ((P.complexCoordinates a).val * (P.complexCoordinates b).val).trace.re := by
      change inner ℝ (P.ambient a) (P.ambient b) = (P.ambient a * P.ambient b).trace.re
      rw [Matrix.trace_mul_comm, Matrix.frobenius_inner_def]
      simp only [real_inner_eq_re_inner, RCLike.inner_apply', Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have ha : (P.ambient a).conjTranspose = P.ambient a := (P.complexCoordinates a).property
      have he := congrArg (fun X : ComplexMatrix P.dim => X j i) ha
      change star ((P.ambient a) i j) = (P.ambient a) j i at he
      rw [← he, mul_comm]
      rfl
    rw [hInner, hInner, P.coe_complexCoordinates_product, P.coe_complexCoordinates_product]
    congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_cycle' (P.complexCoordinates x).val (P.complexCoordinates z).val
      (P.complexCoordinates y).val]

def matrixCoordinates : HermitianMatrixCoordinates P.jordan.product K n where
  coordinates := P.coordinates
  unit := congrArg Subtype.val ((fullHermitianProduct K n).transportProduct_unit P.coordinates)
  product := P.coe_product

/-- The closed cone is the set of squares of full Hermitian matrices in the indicated family. -/
theorem mem_cone_iff_square (x : P.Carrier) : x ∈ P.jordan.cone ↔
    ∃ Y : HermitianMatrixSpace K n, (P.coordinates x).val = Y.val * Y.val := by
  have hSq (y : P.Carrier) : (P.coordinates (P.product.product y y)).val =
      (P.coordinates y).val * (P.coordinates y).val := by
    rw [P.coe_product]
    module
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨P.coordinates y, hSq y⟩
  · rintro ⟨Y, hY⟩
    refine ⟨P.coordinates.symm Y, P.coordinates.injective (Subtype.ext ?_)⟩
    change (P.coordinates x).val = (P.coordinates
      (P.product.product (P.coordinates.symm Y) (P.coordinates.symm Y))).val
    rw [hSq, P.coordinates.apply_symm_apply]
    exact hY

/-- The open positive cone in the full Hermitian matrix space. -/
def positiveInterior : Set P.Carrier := interior {x |
  ∃ Y : HermitianMatrixSpace K n, (P.coordinates x).val = Y.val * Y.val}

theorem positiveInterior_eq : P.positiveInterior = P.jordan.interiorCone := by
  change interior _ = interior P.jordan.cone
  congr 1
  exact Set.ext fun x => (P.mem_cone_iff_square x).symm

def real (n : ℕ) : HermitianHilbertModel ℝ n :=
  ⟨n, HermitianMatrixCoordinates.starMapMatrix (RCLike.ofRealStarAlgHom (K := ℂ)) n,
    HermitianMatrixCoordinates.starMapMatrix_injective Complex.ofReal_injective n⟩

def complex (n : ℕ) : HermitianHilbertModel ℂ n :=
  ⟨n, StarAlgHom.id ℝ _, Function.injective_id⟩

def quaternionic (n : ℕ) : HermitianHilbertModel ℍ[ℝ] n :=
  ⟨2 * n, (HermitianMatrixCoordinates.flattenQuaternionBlocks n).toStarAlgHom.comp
    (HermitianMatrixCoordinates.starMapMatrix Quaternion.toComplexMatrix n),
    (HermitianMatrixCoordinates.flattenQuaternionBlocks n).injective.comp
      (HermitianMatrixCoordinates.starMapMatrix_injective Quaternion.toComplexMatrix_injective n)⟩

end HermitianHilbertModel
end FiniteMemory
