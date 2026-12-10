module

public import FiniteMemory.Tools.ComplexLieAction
public import FiniteMemory.Amplitudes.OddWitt

@[expose] public section
namespace FiniteMemory.Amplitudes
open Matrix FiniteMemory.Tools
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem mem_diagonal_skew {K : Type*} [CommRing K] (g : ι → K) (A : Matrix ι ι K) :
    A ∈ skewAdjointMatricesLieSubalgebra (diagonal g) ↔
    ∀ i j, A j i * g j = g i * -A i j := by
  rw [mem_skewAdjointMatricesLieSubalgebra,mem_skewAdjointMatricesSubmodule]
  change Aᵀ * diagonal g = diagonal g * -A ↔ _
  constructor
  · intro h i j
    simpa using congrFun (congrFun h i) j
  · intro h
    ext i j; simpa using h i j

variable (g : ι → ℝ)
local notation "Lr" => skewAdjointMatricesLieSubalgebra (diagonal g)
local notation "Lc" => skewAdjointMatricesLieSubalgebra (diagonal fun i => (g i : ℂ))

def diagonalSkewComplexification : (ℂ ⊗[ℝ] Lr) →ₗ⁅ℂ⁆ Lc := by
  let f := complexifyLieHom ((Algebra.ofId ℝ ℂ).mapMatrix.toLieHom.comp (Lr).incl)
  refine { toLinearMap := f.toLinearMap.codRestrict _ (fun t => ?_)
           map_lie' := fun {x y} => Subtype.ext (f.map_lie x y) }
  induction t using TensorProduct.inductionOn with
  | tmul z A =>
    change z • A.val.map Complex.ofReal ∈ Lc
    apply (Lc).smul_mem
    apply (mem_diagonal_skew _ _).mpr
    intro i j
    have h := (mem_diagonal_skew _ _).mp A.prop i j
    simp only [Matrix.map_apply]
    exact_mod_cast h
  | add a b ha hb => rw [map_add]; exact (Lc).add_mem ha hb

theorem diagonalSkewComplexification_tmul (z : ℂ) (A : Lr) :
    (diagonalSkewComplexification g (z ⊗ₜ[ℝ] A)).val = z • A.val.map Complex.ofReal := rfl

theorem one_I_tensor {V : Type*} [AddCommGroup V] [Module ℝ V] (t : ℂ ⊗[ℝ] V) :
    ∃ A B : V, t = (1:ℂ) ⊗ₜ[ℝ] A + Complex.I ⊗ₜ[ℝ] B := by
  induction t using TensorProduct.inductionOn with
  | tmul z B =>
    refine ⟨z.re • B,z.im • B,?_⟩
    rw [TensorProduct.tmul_smul,TensorProduct.tmul_smul,TensorProduct.smul_tmul',
      TensorProduct.smul_tmul',← TensorProduct.add_tmul]
    congr 1
    simp only [Complex.real_smul,mul_one]
    exact (Complex.re_add_im z).symm
  | add a b ha hb =>
    obtain ⟨A,B,rfl⟩ := ha
    obtain ⟨C,D,rfl⟩ := hb
    exact ⟨A+C,B+D,by rw [TensorProduct.tmul_add,TensorProduct.tmul_add]; abel⟩

/-- The complexified real Lorentz Lie algebra consists of all complex
solutions to its skew-adjoint equation, with its original infinitesimals. -/
def realDiagonalSkewEquiv : (ℂ ⊗[ℝ] Lr) ≃ₗ⁅ℂ⁆ Lc := by
  apply LieEquiv.ofBijective (diagonalSkewComplexification g)
  constructor
  · apply (injective_iff_map_eq_zero (diagonalSkewComplexification g).toLinearMap).mpr
    intro t ht
    obtain ⟨A,B,rfl⟩ := one_I_tensor t
    have e := congrArg Subtype.val ht
    change ((diagonalSkewComplexification g) _).val = 0 at e
    rw [map_add,AddMemClass.coe_add,diagonalSkewComplexification_tmul,
      diagonalSkewComplexification_tmul,one_smul] at e
    have h (i j : ι) := congrFun (congrFun e i) j
    have za : A = 0 := Subtype.ext (Matrix.ext fun i j => by
      simpa [Matrix.add_apply,Matrix.smul_apply] using congrArg Complex.re (h i j))
    have zb : B = 0 := Subtype.ext (Matrix.ext fun i j => by
      simpa [Matrix.add_apply,Matrix.smul_apply] using congrArg Complex.im (h i j))
    simp [za,zb]
  · intro X
    have he := (mem_diagonal_skew _ _).mp X.prop
    let A : Lr := ⟨X.val.map Complex.re, (mem_diagonal_skew _ _).mpr (fun i j => by
      simpa using congrArg Complex.re (he i j))⟩
    let B : Lr := ⟨X.val.map Complex.im, (mem_diagonal_skew _ _).mpr (fun i j => by
      simpa using congrArg Complex.im (he i j))⟩
    refine ⟨(1:ℂ) ⊗ₜ[ℝ] A + Complex.I ⊗ₜ[ℝ] B,Subtype.ext ?_⟩
    rw [map_add,AddMemClass.coe_add,diagonalSkewComplexification_tmul,
      diagonalSkewComplexification_tmul,one_smul]
    ext i j
    simpa [A,B,Matrix.add_apply,Matrix.smul_apply,mul_comm] using Complex.re_add_im (X.val i j)

end
end FiniteMemory.Amplitudes
