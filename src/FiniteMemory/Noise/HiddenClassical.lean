module

public import FiniteMemory.Noise.HiddenPolytope
public import FiniteMemory.Noise.HiddenBinary
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

open scoped BigOperators Matrix

namespace FiniteMemory.Noise

open Chains

/-- Fixed nonnegative transition matrices for every start in a set. -/
structure ClassicalFamily {A V : Type*} [Fintype A] [AddCommGroup V] [Module ℝ V]
    (τ : V →ₗ[ℝ] ℝ) (H : A → Module.End ℝ V) (K : Set V) where
  size : ℕ
  size_pos : 0 < size
  letter : A → Matrix (Fin size) (Fin size) ℝ
  nonnegative : ∀ a i j, 0 ≤ letter a i j
  normalized : ∀ j, (∑ a, ∑ i, letter a i j) = 1
  realizes : ∀ x ∈ K, ∃ π : Distribution (Fin size), ∀ w : List A,
    (∑ i, (wordMap (fun a => (letter a).mulVecLin) w π.mass) i) = τ (wordMap H w x)

private theorem sum_finset_equiv {V M : Type*} [AddCommMonoid M]
    (S : Finset V) (e : Fin S.card ≃ S) (f : V → M) :
    (∑ i, f (e i : V)) = ∑ y ∈ S, f y := by
  classical
  change (∑ i : Fin S.card, (f ∘ Subtype.val) (e i)) = _
  rw [e.sum_comp]
  exact Finset.sum_attach _ _

/-- An invariant finite hull at trace one gives a normalized nonnegative realization. -/
theorem classicalFamily_of_invariantHull {A V : Type*}
    [Fintype A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : V →L[ℝ] ℝ) (H : A → V →L[ℝ] V) (K : Set V) (hK : K.Nonempty)
    (hnorm : ∀ x, (∑ a, τ (H a x)) = τ x)
    (S : Finset V) (hKS : K ⊆ convexHull ℝ (↑S : Set V))
    (hS : ∀ x ∈ S, τ x = 1 ∧ ∀ a, 0 < τ (H a x) ∧
      normalizedLetter τ H a x ∈ convexHull ℝ (↑S : Set V)) :
    Nonempty (ClassicalFamily τ.toLinearMap (fun a => (H a).toLinearMap) K) := by
  classical
  have hs : S.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    obtain ⟨x, hx⟩ := hK
    simpa [he] using hKS hx
  let e : Fin S.card ≃ S := by
    simpa only [Fintype.card_coe] using (Fintype.equivFin S).symm
  let v (i : Fin S.card) : V := e i
  have hVertex (i : Fin S.card) : v i ∈ S := (e i).property
  have hτ (i : Fin S.card) : τ (v i) = 1 := (hS _ (hVertex i)).1
  have repr (x : V) (hx : x ∈ convexHull ℝ (↑S : Set V)) :
      ∃ π : Distribution (Fin S.card), (∑ i, π.mass i • v i) = x := by
    obtain ⟨c, hc, hs, hrep⟩ := Finset.mem_convexHull'.mp hx
    refine ⟨⟨fun i => c (v i), fun i => hc _ (hVertex i),
      (sum_finset_equiv S e c).trans hs⟩, ?_⟩
    exact (sum_finset_equiv S e (fun y => c y • y)).trans hrep
  let μ (a : A) (j : Fin S.card) : Distribution (Fin S.card) :=
    (repr _ ((hS _ (hVertex j)).2 a).2).choose
  have hμ (a : A) (j : Fin S.card) :
      ∑ i, (μ a j).mass i • v i = normalizedLetter τ H a (v j) :=
    (repr _ ((hS _ (hVertex j)).2 a).2).choose_spec
  let T (a : A) : Matrix (Fin S.card) (Fin S.card) ℝ := fun i j => τ (H a (v j)) * (μ a j).mass i
  have hT (a : A) (j : Fin S.card) : ∑ i, T a i j = τ (H a (v j)) := by
    change (∑ i, τ (H a (v j)) * (μ a j).mass i) = _
    rw [← Finset.mul_sum, (μ a j).sum_mass, mul_one]
  have hColumn (a : A) (j : Fin S.card) : (∑ i, T a i j • v i) = H a (v j) := by
    change (∑ i, (τ (H a (v j)) * (μ a j).mass i) • v i) = _
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hμ, normalizedLetter, smul_smul,
      mul_inv_cancel₀ ((hS _ (hVertex j)).2 a).1.ne', one_smul]
  let eval (u : Fin S.card → ℝ) := ∑ i, u i • v i
  have eval_trace (u : Fin S.card → ℝ) : τ (eval u) = ∑ i, u i := by
    simp [eval, map_sum, map_smul, hτ]
  have eval_letter (a : A) (u : Fin S.card → ℝ) :
      eval ((T a).mulVecLin u) = H a (eval u) := by
    calc
      _ = ∑ j, u j • (∑ i, T a i j • v i) := by
        simp only [eval, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_smul,
          Finset.smul_sum, smul_smul, mul_comm]
        exact Finset.sum_comm
      _ = _ := by simp [eval, hColumn, map_sum, map_smul]
  have eval_word (w : List A) (u : Fin S.card → ℝ) :
      eval (wordMap (fun a => (T a).mulVecLin) w u) =
        wordMap (fun a => (H a).toLinearMap) w (eval u) := by
    induction w generalizing u with
    | nil => rfl
    | cons a w ih =>
      simp only [wordMap_cons, mul_apply_eq_comp]
      rw [ih, eval_letter]
      rfl
  refine ⟨⟨S.card, Finset.card_pos.mpr hs, T, ?_, ?_, ?_⟩⟩
  · intro a i j
    exact mul_nonneg ((hS _ (hVertex j)).2 a).1.le ((μ a j).nonnegative i)
  · intro j
    simp_rw [hT, hnorm, hτ]
  · intro x hx
    obtain ⟨π, hπ⟩ := repr _ (hKS hx)
    refine ⟨π, fun w => ?_⟩
    change eval π.mass = x at hπ
    rw [← eval_trace, eval_word, hπ]
    rfl

/-- If each letter keeps `τ` positive on a compact set of starts and the letters together preserve
`τ`, it suffices for a nonnegative realization that every two letters carry this set into one open
set whose elements, normalized by `τ`, lie in the compact set. -/
theorem classicalFamily_of_twoStepInterior {A V : Type*}
    [Fintype A] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (τ : V →L[ℝ] ℝ) (H : A → V →L[ℝ] V)
    (K U : Set V) (hK : IsCompact K) (hne : K.Nonempty) (hU : IsOpen U)
    (hKtrace : ∀ x ∈ K, τ x = 1)
    (hUnorm : ∀ x ∈ U, 0 < τ x → (τ x)⁻¹ • x ∈ K)
    (hOne : ∀ x ∈ K, ∀ a, 0 < τ (H a x))
    (hTwo : ∀ x ∈ K, ∀ a b, H b (H a x) ∈ U ∧ 0 < τ (H b (H a x)))
    (hnorm : ∀ x, (∑ a, τ (H a x)) = τ x) :
    Nonempty (ClassicalFamily τ.toLinearMap (fun a => (H a).toLinearMap) K) := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨S, hKS, hS⟩ :=
    exists_twoStepInvariantHull τ H e (hKtrace e he) K U hK hU hKtrace hUnorm hOne hTwo
  exact classicalFamily_of_invariantHull τ H K ⟨e, he⟩ hnorm S hKS hS

end FiniteMemory.Noise
