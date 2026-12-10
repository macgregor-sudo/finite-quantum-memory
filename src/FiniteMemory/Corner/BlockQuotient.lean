/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.CornerBlocks

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} {U : MatrixMap d} {hU : IsCP U} {hUU : U * U = U}

def rangeSandwich (U T : MatrixMap d) : U.toLinearMap.range →ₗ[ℂ] U.toLinearMap.range :=
  ((U * T * U).toLinearMap.comp U.toLinearMap.range.subtype).codRestrict _
    (fun X => ⟨T (U X), rfl⟩)

theorem rangeSandwich_cp {T : MatrixMap d} (hT : IsCP T) (hU : IsCP U) : IsCPOn (rangeSandwich U T) :=
  IsCPOn.of_ambient ((hU.mul hT).mul hU) (fun _ => rfl)

namespace BlockCorner

variable (C : BlockCorner U hU hUU)

def inducedMap (T : MatrixMap d) : C.algebra →ₗ[ℂ] C.algebra :=
  C.theta.toLinearMap.comp ((rangeSandwich U T).comp C.theta.symm.toLinearMap)

def trace : C.algebra →ₗ[ℝ] ℝ :=
  (matrixTraceLinear d).comp
    ((U.toLinearMap.range.subtype.comp C.theta.symm.toLinearMap).restrictScalars ℝ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (D : QuotientDatum d V)

def encodeReachable : IntertwiningSemigroup.cornerReachable D U →ₗ[ℝ] C.algebra :=
  (C.theta.toLinearMap.restrictScalars ℝ).comp
    ((IntertwiningSemigroup.cornerReachable D U).subtype.codRestrict
      (U.toLinearMap.range.restrictScalars ℝ) (fun X => by
        obtain ⟨A, _, hA⟩ := X.property
        exact ⟨A, hA⟩))

theorem encodeReachable_injective : Function.Injective (C.encodeReachable D) := by
  intro X Y h
  apply Subtype.ext
  exact congrArg (fun Z : U.toLinearMap.range => (Z : ComplexMatrix d)) (C.theta.injective h)

abbrev reachable := (C.encodeReachable D).range

def reachableEquiv : IntertwiningSemigroup.cornerReachable D U ≃ₗ[ℝ] C.reachable D :=
  LinearEquiv.ofBijective (C.encodeReachable D).rangeRestrict
    ⟨fun _ _ h => C.encodeReachable_injective D (congrArg Subtype.val h), by
      rintro ⟨_, ⟨X, rfl⟩⟩
      exact ⟨X, rfl⟩⟩

variable {D} (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)

def quotient : C.reachable D →ₗ[ℝ] V :=
  (S.cornerQuotient hF).comp (C.reachableEquiv D).symm.toLinearMap

theorem quotient_surjective : Function.Surjective (C.quotient S hF) :=
  (S.cornerQuotient_surjective hF).comp (C.reachableEquiv D).symm.surjective

theorem quotient_trace (X : C.reachable D) : C.trace X = D.u (C.quotient S hF X) := by
  obtain ⟨Y, rfl⟩ := (C.reachableEquiv D).surjective X
  have h := S.cornerQuotient_trace hF Y
  change matrixTrace ((C.theta.symm (C.theta _)) : ComplexMatrix d) =
    D.u (S.cornerQuotient hF ((C.reachableEquiv D).symm (C.reachableEquiv D Y)))
  rw [C.theta.symm_apply_apply, (C.reachableEquiv D).symm_apply_apply]
  exact h

def start (D : QuotientDatum d V) : C.reachable D :=
  C.reachableEquiv D ⟨U D.X₀, ⟨D.X₀, D.X₀.property, rfl⟩⟩

theorem quotient_start : C.quotient S hF (C.start D) = D.q D.X₀ := by
  unfold quotient start
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact S.cornerQuotient_apply_image hF D.X₀ _

theorem inducedMap_intertwines {T : MatrixMap d} {g : V →L[ℝ] V} (hT : (T, g) ∈ S.members) :
    ∃ h : ∀ X : C.reachable D, C.inducedMap T X ∈ C.reachable D,
      ∀ X : C.reachable D, C.quotient S hF ⟨C.inducedMap T X, h X⟩ = g (C.quotient S hF X) := by
  obtain ⟨hR, _, hQ⟩ := S.cornerQuotient_induced hF hUU hT
  let cover (X : C.reachable D) := (C.reachableEquiv D).symm X
  let Y (X : C.reachable D) : IntertwiningSemigroup.cornerReachable D U :=
    ⟨(U * T * U) (cover X), hR (cover X)⟩
  have hForward (Z : IntertwiningSemigroup.cornerReachable D U) :
      C.encodeReachable D ⟨(U * T * U) Z, hR Z⟩ = C.inducedMap T (C.reachableEquiv D Z) := by
    change C.theta (_ : U.toLinearMap.range) = C.theta (rangeSandwich U T (C.theta.symm (C.theta _)))
    rw [C.theta.symm_apply_apply]
    rfl
  have hEncode (X : C.reachable D) : C.encodeReachable D (Y X) = C.inducedMap T X := by
    have h := hForward (cover X)
    rw [(C.reachableEquiv D).apply_symm_apply X] at h
    exact h
  refine ⟨fun X => ⟨Y X, hEncode X⟩, fun X => ?_⟩
  have hX : (⟨C.inducedMap T X, ⟨Y X, hEncode X⟩⟩ : C.reachable D) = C.reachableEquiv D (Y X) :=
    Subtype.ext (hEncode X).symm
  rw [hX, quotient, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact hQ (cover X)

end BlockCorner

end FiniteMemory
