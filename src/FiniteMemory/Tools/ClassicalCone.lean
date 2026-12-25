/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.Reachable
public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

@[expose] public section

namespace FiniteMemory

open scoped NNReal

variable {A : Type*} {p : WordLaw A} {n : ℕ}

/-- A nonnegative realization of finite size: letters, start and readout have nonnegative
entries. -/
structure ClassicalRealization (p : WordLaw A) (n : ℕ) where
  matrix : A → Matrix (Fin n) (Fin n) ℝ
  initial : Fin n → ℝ
  terminal : Fin n → ℝ
  matrix_nonneg : ∀ a i j, 0 ≤ matrix a i j
  initial_nonneg : ∀ i, 0 ≤ initial i
  terminal_nonneg : ∀ i, 0 ≤ terminal i
  weight_eq : ∀ w, ∑ i, terminal i * ((wordMap matrix w).mulVec initial) i = p w

namespace ClassicalRealization

noncomputable def linearModel (C : ClassicalRealization p n) : LinearModel p (Fin n → ℝ) where
  letter := Matrix.toLinAlgEquiv'.toMonoidHom ∘ C.matrix
  start := C.initial
  readout := ∑ i, C.terminal i • LinearMap.proj i
  eval w := by
    rw [← map_wordMap Matrix.toLinAlgEquiv'.toMonoidHom C.matrix w]
    change (∑ i, C.terminal i • LinearMap.proj i)
      (Matrix.toLinAlgEquiv' (wordMap C.matrix w) C.initial) = p w
    simpa [LinearMap.sum_apply, smul_eq_mul, Matrix.toLinAlgEquiv'_apply] using C.weight_eq w

theorem letter_nonnegative (C : ClassicalRealization p n) (a : A) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : ∀ i, 0 ≤ C.linearModel.letter a x i := by
  intro i
  change 0 ≤ Matrix.toLinAlgEquiv' (C.matrix a) x i
  rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (C.matrix_nonneg a i j) (hx j))

theorem word_nonnegative (C : ClassicalRealization p n) (w : List A) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : ∀ i, 0 ≤ C.linearModel.wordMap w x i := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih (C.letter_nonnegative a hx)

theorem readout_nonnegative (C : ClassicalRealization p n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ C.linearModel.readout x := by
  simpa [linearModel, LinearMap.sum_apply, smul_eq_mul] using
    Finset.sum_nonneg (fun i _ => mul_nonneg (C.terminal_nonneg i) (hx i))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The reachable-state image of a finite nonnegative realization gives a closed,
finitely generated salient cone invariant under the group of units of the closed word
monoid. -/
theorem exists_invariant_finitelyGenerated_cone (C : ClassicalRealization p n)
    (L : LinearModel p V) (hL : L.Minimal) :
    ∃ K : PointedCone ℝ V, K.FG ∧ IsClosed (K : Set V) ∧ (K : ConvexCone ℝ V).Salient ∧
      Submodule.span ℝ (K : Set V) = ⊤ ∧
      ∀ g ∈ L.wordUnits, K.map (g : Module.End ℝ V) = K := by
  let M := C.linearModel
  obtain ⟨q, _, hqState, hqRead, hqLetter⟩ := M.exists_reachable_quotient L hL
  let coord (i : Fin n) : Module.Dual ℝ M.reachable := (LinearMap.proj i).comp M.reachable.subtype
  let I : Module.Dual ℝ M.reachable →ₗ[ℝ] Module.Dual ℝ M.reachable := LinearMap.id
  let R := PointedCone.dual I (Set.range coord)
  have hR (x : M.reachable) : x ∈ R ↔ ∀ i, 0 ≤ (x : Fin n → ℝ) i := by
    change (∀ ⦃f⦄, f ∈ Set.range coord → 0 ≤ I f x) ↔ _
    exact ⟨fun h i => h (Set.mem_range_self i), by rintro h _ ⟨i, rfl⟩; exact h i⟩
  have hRfg : R.FG := (PointedCone.DualFG.dual_of_finite I (Set.finite_range coord)).fg
  let K := R.map q
  have hKfg : K.FG := hRfg.map (q : M.reachable →ₗ[ℝ≥0] V)
  have hClosed : IsClosed (K : Set V) := by
    obtain ⟨s, hs⟩ := hKfg.cone_dualFG
    rw [← hs]
    exact PointedCone.isClosed_dual (fun f => f.continuous_of_finiteDimensional)
  let E (a : A) : Module.End ℝ M.reachable :=
    (M.letter a).restrict (fun x hx => M.letter_mem_reachable a hx)
  have hE (a : A) (x : M.reachable) : q (E a x) = L.letter a (q x) := hqLetter a x
  have hEval (w : List A) (x : M.reachable) :
      L.readout (L.wordMap w (q x)) = M.readout (M.wordMap w (x : Fin n → ℝ)) := by
    induction w generalizing x with
    | nil => exact (hqRead x).symm
    | cons a w ih =>
      change L.readout (L.wordMap w (L.letter a (q x))) =
        M.readout (M.wordMap w (M.letter a (x : Fin n → ℝ)))
      rw [← hE]
      exact ih (E a x)
  refine ⟨K, hKfg, hClosed, ?_, ?_, ?_⟩
  · intro x hx hne hnx
    obtain ⟨y, hy, rfl⟩ := PointedCone.mem_map.mp hx
    obtain ⟨z, hz, hqz⟩ := PointedCone.mem_map.mp hnx
    apply hne
    apply L.eq_of_observable hL.2
    intro w
    have hp₁ : 0 ≤ L.readout (L.wordMap w (q y)) := by
      rw [hEval]
      exact C.readout_nonnegative (C.word_nonnegative w ((hR y).mp hy))
    have hp₂ : 0 ≤ L.readout (L.wordMap w (q z)) := by
      rw [hEval]
      exact C.readout_nonnegative (C.word_nonnegative w ((hR z).mp hz))
    rw [hqz, map_neg, map_neg, neg_nonneg] at hp₂
    simpa using le_antisymm hp₂ hp₁
  · apply top_unique
    rw [← hL.1]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    apply Submodule.subset_span
    have hInit : ∀ i, 0 ≤ M.start i := C.initial_nonneg
    exact PointedCone.mem_map.mpr ⟨⟨M.wordMap w M.start, M.word_state_mem_reachable w⟩,
      (hR _).mpr (C.word_nonnegative w hInit), hqState w⟩
  · have hLetter (a : A) : Set.MapsTo (L.letter a) (K : Set V) K := by
      rintro x ⟨y, hy, rfl⟩
      exact PointedCone.mem_map.mpr ⟨E a y,
        (hR _).mpr (C.letter_nonnegative a ((hR y).mp hy)), hE a y⟩
    have hSmul (c : ℝ) (hc : 0 < c) : Set.MapsTo (fun x : V => c • x) (K : Set V) K :=
      fun x hx => K.smul_mem hc.le hx
    intro g hg
    have hF := L.mapsTo_of_mem_closedWordSemigroup hClosed hSmul hLetter
      (L.closedWordSemigroup.val_mem_of_mem_units hg)
    have hI := L.mapsTo_of_mem_closedWordSemigroup hClosed hSmul hLetter
      (L.closedWordSemigroup.inv_val_mem_of_mem_units hg)
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hF hx
    · intro x hx
      refine PointedCone.mem_map.mpr ⟨(↑g⁻¹ : Module.End ℝ V) x, hI hx, ?_⟩
      exact congrArg (fun T : Module.End ℝ V => T x) (Units.mul_inv g)

end ClassicalRealization

end FiniteMemory
