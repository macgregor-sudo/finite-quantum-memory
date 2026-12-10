module

public import FiniteMemory.Jordan.Defect
public import FiniteMemory.Jordan.StructureLie
public import Mathlib.Tactic.NoncommRing

/-! A real-linear map with the frame multiplication laws and derivation
covariance preserves the full Jordan product. -/

@[expose] public section
noncomputable section

open AlbertSequential Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)
variable {A : Type*} [Ring A] [Algebra ℝ A]

def PreservesJordanProduct (φ : E →ₗ[ℝ] A) : Prop :=
  ∀ x y, φ (J.product.product x y) = (1 / 2 : ℝ) • (φ x * φ y + φ y * φ x)

def jordanDefect (φ : E →ₗ[ℝ] A) : E →ₗ[ℝ] E →ₗ[ℝ] A :=
  LinearMap.mk₂ ℝ
    (fun x y => φ (J.product.product x y) - (1 / 2 : ℝ) • (φ x * φ y + φ y * φ x))
    (fun x y z => by simp only [map_add, LinearMap.add_apply, add_mul, mul_add, smul_add]; abel)
    (fun a x y => by
      simp only [map_smul, LinearMap.smul_apply, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_add, smul_sub, smul_smul]
      module)
    (fun x y z => by simp only [map_add, mul_add, add_mul, smul_add]; abel)
    (fun a x y => by
      simp only [map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_sub,
        smul_smul]
      module)

theorem jordanDefect_apply (φ : E →ₗ[ℝ] A) (x y : E) :
    J.jordanDefect φ x y =
      φ (J.product.product x y) - (1 / 2 : ℝ) • (φ x * φ y + φ y * φ x) := rfl

theorem jordanDefect_symmetric (φ : E →ₗ[ℝ] A) (x y : E) :
    J.jordanDefect φ x y = J.jordanDefect φ y x := by
  rw [J.jordanDefect_apply, J.jordanDefect_apply, J.product.commutative x y,
    add_comm (φ x * φ y)]

theorem jordanDefect_covariant (φ : E →ₗ[ℝ] A) {D : End ℝ E} (hD : J.IsDerivation D)
    (S : A) (hcov : ∀ x, ⁅S, φ x⁆ = φ (D x)) (x y : E) :
    ⁅S, J.jordanDefect φ x y⁆ = J.jordanDefect φ (D x) y + J.jordanDefect φ x (D y) := by
  have hmul (a b : A) : ⁅S, a * b⁆ = ⁅S, a⁆ * b + a * ⁅S, b⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  simp only [J.jordanDefect_apply, lie_sub, lie_smul, lie_add, hmul, hcov, hD x y,
    map_add, smul_add]
  abel

theorem Frame.preservesJordanProduct_of_covariance {n : ℕ} (F : J.Frame n)
    (φ : E →ₗ[ℝ] A) (S : Fin n → Fin n → E → A)
    (hdiag : ∀ i j, φ (J.product.product (F.atom i) (F.atom j)) =
      (1 / 2 : ℝ) • (φ (F.atom i) * φ (F.atom j) + φ (F.atom j) * φ (F.atom i)))
    (hcov : ∀ i j z, z ∈ F.slot i j → ∀ x, ⁅S i j z, φ x⁆ = φ (F.slotDerivation i j z x)) :
    J.PreservesJordanProduct φ := by
  let op (i j : Fin n) (z : E) : A →ₗ[ℝ] A :=
    { toFun := fun a => ⁅S i j z, a⁆
      map_add' := fun _ _ => lie_add _ _ _
      map_smul' := fun _ _ => lie_smul _ _ _ }
  have h := F.symmetricBilinear_eq_zero_of_frame (J.jordanDefect φ) op
    (J.jordanDefect_symmetric φ)
    (fun i j => by rw [J.jordanDefect_apply, hdiag i j, sub_self])
    (fun i j z hz x y => J.jordanDefect_covariant φ
      (J.product.innerDerivation_product _ _) (S i j z) (hcov i j z hz) x y)
  intro x y
  have hh := LinearMap.congr_fun (LinearMap.congr_fun h x) y
  rw [J.jordanDefect_apply, LinearMap.zero_apply, LinearMap.zero_apply] at hh
  exact sub_eq_zero.mp hh

theorem injective_of_preservesJordanProduct [Nontrivial A] (hJ : J.IsSimple)
    {φ : E →ₗ[ℝ] A} (hφ : J.PreservesJordanProduct φ) (hu : φ J.unit = 1) :
    Function.Injective φ := by
  have hI : J.product.IsJordanIdeal φ.ker := by
    intro x hx y
    apply LinearMap.mem_ker.mpr
    rw [hφ, LinearMap.mem_ker.mp hx, mul_zero, zero_mul, add_zero, smul_zero]
  rcases hJ.2 φ.ker hI with h | h
  · exact LinearMap.ker_eq_bot.mp h
  · have hz : J.unit ∈ φ.ker := h.symm ▸ Submodule.mem_top
    exact (one_ne_zero (α := A) (hu.symm.trans (LinearMap.mem_ker.mp hz))).elim

end FiniteMemory.Jordan.EuclideanJordanData
