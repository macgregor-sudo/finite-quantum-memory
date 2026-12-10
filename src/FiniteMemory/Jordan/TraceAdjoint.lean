module

public import FiniteMemory.Jordan.StructureLie
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Determinant

/-! Adjoint of an endomorphism with respect to the canonical spectral trace
form. This is independent of the auxiliary Hilbert form used to certify
Euclideanity. -/

@[expose] public section
noncomputable section

open AlbertSequential Module
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

def traceBilinForm : LinearMap.BilinForm ℝ E := J.product.functionalProductForm J.trace

@[simp] theorem traceBilinForm_apply (x y : E) :
    J.traceBilinForm x y = J.traceForm x y := rfl

theorem traceBilinForm_symm : J.traceBilinForm.IsSymm :=
  ⟨J.traceForm_comm⟩

theorem traceBilinForm_nondegenerate : J.traceBilinForm.Nondegenerate := by
  constructor <;> intro x hx <;> by_contra hn <;> exact (J.traceForm_self_pos hn).ne' (hx x)

def traceAdjoint (T : End ℝ E) : End ℝ E :=
  J.traceBilinForm.leftAdjointOfNondegenerate J.traceBilinForm_nondegenerate T

theorem traceAdjoint_pair (T : End ℝ E) (x y : E) :
    J.traceForm (J.traceAdjoint T x) y = J.traceForm x (T y) :=
  J.traceBilinForm.isAdjointPairLeftAdjointOfNondegenerate J.traceBilinForm_nondegenerate T x y

theorem traceAdjoint_eq_of_pairing {T A : End ℝ E}
    (h : ∀ x y, J.traceForm (A x) y = J.traceForm x (T y)) :
    J.traceAdjoint T = A :=
  ((J.traceBilinForm.isAdjointPair_iff_eq_of_nondegenerate J.traceBilinForm_nondegenerate A T).mp h).symm

@[simp] theorem traceAdjoint_one : J.traceAdjoint (1 : End ℝ E) = 1 :=
  J.traceAdjoint_eq_of_pairing (fun _ _ => rfl)

theorem traceAdjoint_add (T A : End ℝ E) :
    J.traceAdjoint (T + A) = J.traceAdjoint T + J.traceAdjoint A := by
  apply J.traceAdjoint_eq_of_pairing
  intro x y
  change J.traceBilinForm ((J.traceAdjoint T + J.traceAdjoint A) x) y =
    J.traceBilinForm x ((T + A) y)
  simp only [LinearMap.add_apply, map_add, traceBilinForm_apply, J.traceAdjoint_pair]

theorem traceAdjoint_smul (r : ℝ) (T : End ℝ E) : J.traceAdjoint (r • T) = r • J.traceAdjoint T := by
  apply J.traceAdjoint_eq_of_pairing
  intro x y
  change J.traceBilinForm ((r • J.traceAdjoint T) x) y = J.traceBilinForm x ((r • T) y)
  simp only [LinearMap.smul_apply, map_smul, traceBilinForm_apply, J.traceAdjoint_pair]

def traceAdjointLinear : End ℝ E →ₗ[ℝ] End ℝ E where
  toFun := J.traceAdjoint
  map_add' := J.traceAdjoint_add
  map_smul' := J.traceAdjoint_smul

theorem traceAdjoint_mul (T A : End ℝ E) :
    J.traceAdjoint (T * A) = J.traceAdjoint A * J.traceAdjoint T := by
  apply J.traceAdjoint_eq_of_pairing
  intro x y
  simp only [mul_apply_eq_comp, J.traceAdjoint_pair]

@[simp] theorem traceAdjoint_involutive (T : End ℝ E) :
    J.traceAdjoint (J.traceAdjoint T) = T := by
  apply J.traceAdjoint_eq_of_pairing
  intro x y
  rw [J.traceForm_comm (T x) y, J.traceForm_comm x (J.traceAdjoint T y), J.traceAdjoint_pair]

@[simp] theorem traceAdjoint_multiplication (x : E) :
    J.traceAdjoint (J.product.product x) = J.product.product x := by
  apply J.traceAdjoint_eq_of_pairing
  intro y z
  rw [J.product.commutative x y, J.traceForm_associative]

theorem traceAdjoint_derivation {D : End ℝ E} (hD : J.IsDerivation D) :
    J.traceAdjoint D = -D := by
  apply J.traceAdjoint_eq_of_pairing
  intro x y
  change J.traceBilinForm ((-D) x) y = J.traceBilinForm x (D y)
  simp only [LinearMap.neg_apply, map_neg, traceBilinForm_apply]
  linarith [J.derivation_traceForm_skew hD x y]

theorem toMatrix_traceAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) (T : End ℝ E) :
    let d := J.traceBilinForm.dualBasis J.traceBilinForm_nondegenerate b
    LinearMap.toMatrix d d (J.traceAdjoint T) = Matrix.transpose (LinearMap.toMatrix b b T) := by
  let B := J.traceBilinForm
  let hB := J.traceBilinForm_nondegenerate
  let d := B.dualBasis hB b
  change LinearMap.toMatrix d d (J.traceAdjoint T) = _
  ext i j
  simp only [LinearMap.toMatrix_apply, Matrix.transpose_apply]
  have hd : d.repr (J.traceAdjoint T (d j)) i = B (J.traceAdjoint T (d j)) (b i) :=
    B.dualBasis_repr_apply hB b _ _
  have hb : b.repr (T (b i)) j = B (T (b i)) (d j) := by
    rw [← B.dualBasis_dualBasis hB J.traceBilinForm_symm b]
    exact B.dualBasis_repr_apply hB d _ _
  rw [hd, hb]
  change J.traceForm (J.traceAdjoint T (d j)) (b i) = J.traceForm (T (b i)) (d j)
  rw [J.traceAdjoint_pair, J.traceForm_comm]

theorem trace_traceAdjoint (T : End ℝ E) :
    LinearMap.trace ℝ E (J.traceAdjoint T) = LinearMap.trace ℝ E T := by
  let b := finBasis ℝ E
  let d := J.traceBilinForm.dualBasis J.traceBilinForm_nondegenerate b
  rw [LinearMap.trace_eq_matrix_trace ℝ d, LinearMap.trace_eq_matrix_trace ℝ b,
    J.toMatrix_traceAdjoint b T, Matrix.trace_transpose]

theorem det_traceAdjoint (T : End ℝ E) :
    LinearMap.det (J.traceAdjoint T) = LinearMap.det T := by
  let b := finBasis ℝ E
  let d := J.traceBilinForm.dualBasis J.traceBilinForm_nondegenerate b
  rw [← LinearMap.det_toMatrix d, ← LinearMap.det_toMatrix b, J.toMatrix_traceAdjoint b T,
    Matrix.det_transpose]

theorem operatorTrace_derivation {D : End ℝ E} (hD : J.IsDerivation D) :
    LinearMap.trace ℝ E D = 0 := by
  have h := J.trace_traceAdjoint D
  rw [J.traceAdjoint_derivation hD, map_neg] at h
  linarith

theorem traceAdjoint_mem_reducedStructureLie {Z : End ℝ E} (hZ : Z ∈ J.reducedStructureLie) :
    J.traceAdjoint Z ∈ J.reducedStructureLie := by
  obtain ⟨D, x, hD, hx, rfl⟩ := J.mem_reducedStructureLie.mp hZ
  rw [J.traceAdjoint_add, J.traceAdjoint_derivation hD, J.traceAdjoint_multiplication]
  exact J.reducedStructureLie.add_mem
    (J.reducedStructureLie.neg_mem (J.derivation_mem_reducedStructureLie hD))
    (J.multiplication_mem_reducedStructureLie hx)

end FiniteMemory.Jordan.EuclideanJordanData
