/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ChoiCompletePositivity
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.Group.Submonoid.Units

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped Matrix.Norms.L2Operator ComplexOrder

abbrev ComplexMatrix (d : ℕ) := AlbertSequential.ComplexMatrix d

/-- The operator norm on the matrix space is the norm induced by the Euclidean vector norm. -/
abbrev MatrixMap (d : ℕ) := ComplexMatrix d →L[ℂ] ComplexMatrix d

/-- Positivity at every finite matrix amplification. -/
abbrev IsCP {d : ℕ} (T : MatrixMap d) : Prop :=
  AlbertSequential.IsCompletelyPositiveMatrixMap T

def matrixTrace {d : ℕ} (X : ComplexMatrix d) : ℝ := X.trace.re

/-- Hermitian representatives of a finite-dimensional state quotient. -/
structure QuotientDatum (d : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  dim_pos : 0 < d
  R : Submodule ℝ (ComplexMatrix d)
  hermitian : ∀ X : R, (X : ComplexMatrix d).IsHermitian
  positive_span : Submodule.span ℝ {X : ComplexMatrix d | X ∈ R ∧ X.PosSemidef} = R
  q : R →ₗ[ℝ] V
  surjective : Function.Surjective q
  u : Module.Dual ℝ V
  trace_eq : ∀ X : R, matrixTrace (X : ComplexMatrix d) = u (q X)
  X₀ : R
  μ₀ : ℝ
  μ₀_pos : 0 < μ₀
  lower_bound : ((X₀ : ComplexMatrix d) - (μ₀ : ℂ) • (1 : ComplexMatrix d)).PosSemidef

namespace QuotientDatum

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Preserves (D : QuotientDatum d V) (T : MatrixMap d) : Prop :=
  ∀ X : D.R, T X ∈ D.R

def Intertwines (D : QuotientDatum d V) (T : MatrixMap d) (g : V →L[ℝ] V) : Prop :=
  ∃ hT : D.Preserves T, ∀ X : D.R, D.q ⟨T X, hT X⟩ = g (D.q X)

end QuotientDatum

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure IntertwiningSemigroup (D : QuotientDatum d V) where
  members : Submonoid (MatrixMap d × (V →L[ℝ] V))
  closed : IsClosed (members : Set (MatrixMap d × (V →L[ℝ] V)))
  cp : ∀ {T g}, (T, g) ∈ members → IsCP T
  intertwines : ∀ {T g}, (T, g) ∈ members → D.Intertwines T g

namespace IntertwiningSemigroup

variable {D : QuotientDatum d V}

def projected (P : IntertwiningSemigroup D) : Submonoid (Module.End ℝ V) :=
  let f : MatrixMap d × (V →L[ℝ] V) →* Module.End ℝ V :=
    { toFun := fun p => p.2.toLinearMap
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  P.members.map f

def units (P : IntertwiningSemigroup D) : Subgroup (Module.End ℝ V)ˣ := P.projected.units

def fiber (P : IntertwiningSemigroup D) : Submonoid (MatrixMap d) where
  carrier := {T | (T, 1) ∈ P.members}
  one_mem' := P.members.one_mem
  mul_mem' {T T'} hT hT' := by simpa using P.members.mul_mem hT hT'

end IntertwiningSemigroup

end FiniteMemory
