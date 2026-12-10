module

public import FiniteMemory.Jordan.FrameLie
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Lie.OfAssociative

/-! The concrete reduced structure Lie algebra of a Euclidean Jordan algebra,
with its derivations and traceless multiplication operators on the same carrier. -/

@[expose] public section
noncomputable section

open AlbertSequential Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

local notation "L" => J.product.product

def IsDerivation (D : End ℝ E) : Prop :=
  ∀ x y, D (L x y) = L (D x) y + L x (D y)

theorem bracket_isDerivation {D A : End ℝ E}
    (hD : J.IsDerivation D) (hA : J.IsDerivation A) : J.IsDerivation ⁅D, A⁆ := by
  intro x y
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, hA x y, hD x y,
    map_add, hD (A x) y, hD x (A y), hA (D x) y, hA x (D y), map_sub, LinearMap.sub_apply]
  abel

/-- All real derivations of the given Jordan product. -/
def derivations : LieSubalgebra ℝ (End ℝ E) where
  carrier := {D | J.IsDerivation D}
  zero_mem' := by intro x y; simp
  add_mem' {D A} hD hA := by
    intro x y
    simp only [LinearMap.add_apply, hD x y, hA x y, map_add]
    abel
  smul_mem' a D hD := by
    intro x y
    simp only [LinearMap.smul_apply, hD x y, map_smul, smul_add]
  lie_mem' := J.bracket_isDerivation

theorem mem_derivations {D : End ℝ E} : D ∈ J.derivations ↔ J.IsDerivation D := Iff.rfl

theorem innerDerivation_mem (x y : E) : J.product.innerDerivation x y ∈ J.derivations :=
  J.product.innerDerivation_product x y

theorem innerCommutator_isDerivation (x y : E) : J.IsDerivation ⁅L x, L y⁆ :=
  J.product.innerDerivation_product x y

theorem derivation_unit {D : End ℝ E} (hD : J.IsDerivation D) : D J.unit = 0 := by
  have h := hD J.unit J.unit
  rw [J.product.unit_left, J.product.commutative (D J.unit) J.unit,
    J.product.unit_left] at h
  linear_combination (norm := module) -h

theorem derivation_commutator {D : End ℝ E} (hD : J.IsDerivation D) (x : E) :
    ⁅D, L x⁆ = L (D x) := by
  ext y
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, hD x y]
  abel

theorem trace_halfPeirce {c x : E} (hc : J.IsIdempotent c)
    (hx : L c x = (1 / 2 : ℝ) • x) : J.trace x = 0 := by
  have h := J.traceForm_associative c c x
  simp only [traceForm, hc, hx, map_smul, smul_eq_mul] at h
  linarith

theorem derivation_trace_atom {D : End ℝ E} (hD : J.IsDerivation D)
    {c : E} (hc : J.IsAtom c) : J.trace (D c) = 0 := by
  have h := hD c c
  rw [hc.1, J.product.commutative (D c) c] at h
  apply J.trace_halfPeirce hc.1
  linear_combination (norm := module) (-1 / 2 : ℝ) • h

theorem derivation_trace {D : End ℝ E} (hD : J.IsDerivation D) (x : E) :
    J.trace (D x) = 0 := by
  obtain ⟨n, F, a, ha⟩ := J.spectral_resolution x
  rw [ha, map_sum, map_sum]
  simp only [map_smul, J.derivation_trace_atom hD (F.isAtom _), smul_zero, Finset.sum_const_zero]

theorem derivation_traceForm_skew {D : End ℝ E} (hD : J.IsDerivation D) (x y : E) :
    J.traceForm (D x) y + J.traceForm x (D y) = 0 := by
  have h := J.derivation_trace hD (L x y)
  rwa [hD, map_add] at h

def structureSubmodule : Submodule ℝ (End ℝ E) :=
  J.derivations.toSubmodule ⊔ J.traceless.map L

theorem mem_structureSubmodule {Z : End ℝ E} :
    Z ∈ J.structureSubmodule ↔ ∃ D x, J.IsDerivation D ∧ J.trace x = 0 ∧ Z = D + L x := by
  rw [structureSubmodule, Submodule.mem_sup]
  constructor
  · rintro ⟨D, hD, A, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨D, x, hD, LinearMap.mem_ker.mp hx, rfl⟩
  · rintro ⟨D, x, hD, hx, rfl⟩
    exact ⟨D, hD, L x, ⟨x, LinearMap.mem_ker.mpr hx, rfl⟩, rfl⟩

/-- The intrinsic Lie algebra `Der(J) + L(J₀)` inside real endomorphisms. -/
def reducedStructureLie : LieSubalgebra ℝ (End ℝ E) where
  toSubmodule := J.structureSubmodule
  lie_mem' {Z W} hZ hW := by
    obtain ⟨D, x, hD, _, rfl⟩ := J.mem_structureSubmodule.mp hZ
    obtain ⟨A, y, hA, _, rfl⟩ := J.mem_structureSubmodule.mp hW
    apply J.mem_structureSubmodule.mpr
    have hcross : ⁅L x, A⁆ = -L (A x) := by
      rw [← J.derivation_commutator hA x]
      simp only [Ring.lie_def, neg_sub]
    refine ⟨⁅D, A⁆ + J.product.innerDerivation x y, D y - A x,
      J.derivations.add_mem (J.bracket_isDerivation hD hA) (J.innerDerivation_mem x y),
      by rw [map_sub, J.derivation_trace hD, J.derivation_trace hA, sub_self], ?_⟩
    have hinner : ⁅L x, L y⁆ = J.product.innerDerivation x y := rfl
    simp only [add_lie, lie_add, J.derivation_commutator hD, hcross, hinner, map_sub]
    abel

theorem mem_reducedStructureLie {Z : End ℝ E} :
    Z ∈ J.reducedStructureLie ↔ ∃ D x, J.IsDerivation D ∧ J.trace x = 0 ∧ Z = D + L x :=
  J.mem_structureSubmodule

theorem derivation_mem_reducedStructureLie {D : End ℝ E} (hD : J.IsDerivation D) :
    D ∈ J.reducedStructureLie :=
  J.mem_reducedStructureLie.mpr ⟨D, 0, hD, by simp, by simp⟩

theorem multiplication_mem_reducedStructureLie {x : E} (hx : J.trace x = 0) :
    L x ∈ J.reducedStructureLie :=
  J.mem_reducedStructureLie.mpr ⟨0, x, J.derivations.zero_mem, hx, by simp⟩

theorem reducedStructure_decomposition_unique {D A : End ℝ E} {x y : E}
    (hD : J.IsDerivation D) (hA : J.IsDerivation A) (h : D + L x = A + L y) :
    D = A ∧ x = y := by
  have he := LinearMap.congr_fun h J.unit
  simp only [LinearMap.add_apply, J.derivation_unit hD, J.derivation_unit hA, zero_add] at he
  rw [J.product.commutative x J.unit, J.product.commutative y J.unit] at he
  simp only [J.product.unit_left] at he
  subst y
  exact ⟨add_right_cancel h, rfl⟩

end FiniteMemory.Jordan.EuclideanJordanData
