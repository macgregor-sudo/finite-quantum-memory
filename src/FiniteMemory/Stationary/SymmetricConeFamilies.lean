/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Stationary.SymmetricConeCorrespondence
public import FiniteMemory.Capacity.CanonicalSpin
public import FiniteMemory.Capacity.CanonicalMatrix

@[expose] public section

noncomputable section

namespace FiniteMemory.GeometricSymmetricCone

open AlbertSequential Module Jordan
open scoped Quaternion FiniteMemory

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {C : Set E} (S : GeometricSymmetricCone C) (J' : EuclideanJordanData E')

variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
  {p : WordLaw A} (L : LinearModel p E) (b : Basis ι ℝ E)

/-- The least dimension of a CP realization is attained by a normalized stationary one. -/
def OptimalCPRealization (p : WordLaw A) (d : ℕ) : Prop :=
  IsLeast {k : ℕ | Nonempty (CPRealization p k)} d ∧
    ∃ Q : CPRealization p d, Q.Normalized ∧ Q.Stationary

include S in
/-- Every non-Albert cone in the classification admits a normalized stationary CP realization
of least dimension. -/
theorem exists_optimal_iff_not_albert (hC : IsIrreducibleCone (interior C))
    (hd : 2 ≤ finrank ℝ E) (dense : L.DenseWordUnitsIn b (connectedDetOneConeGroup (interior C)))
    (minimal : L.Minimal)
    (letters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ),
      0 < c ∧ g ∈ connectedDetOneConeGroup (interior C) ∧ L.letter a = c • g.val)
    (hN : p.Normalized) (hS : p.Stationary) :
    (∃ d, OptimalCPRealization p d) ↔ ¬ IsAlbertCone (interior C) := by
  classical
  constructor
  · rintro ⟨d, _, Q, _, _⟩
    exact (S.finite_iff_not_albert_cone hC hd L b dense minimal letters hN hS).mp ⟨d, ⟨Q⟩⟩
  · intro hA
    obtain ⟨P⟩ := S.exists_conePresentation hC hd
    have hP : ¬ P.jordan.IsAlbert := by
      rw [← isAlbertCone_interiorCone_iff, P.same_interior]
      exact hA
    have hE := (P.jordan.finiteHermitianEmbedding_iff_not_isAlbert P.simple).mpr hP
    have hLeast : IsLeast {d : ℕ | Nonempty (FaithfulHermitianJordanEmbedding P.jordan.product d)} (Nat.find hE) :=
      ⟨Nat.find_spec hE, fun _ he => Nat.find_min' hE he⟩
    exact ⟨_, P.least_of_least_embedding L b dense minimal letters hN hS hLeast⟩

private theorem matrixCoordinates_of_jordanEquiv {P : EuclideanJordanData E}
    (g : E ≃ₗ[ℝ] E') (hu : g P.unit = J'.unit)
    (hprod : ∀ x y, g (P.product.product x y) = J'.product.product (g x) (g y))
    {K : Type*} [Ring K] [StarRing K] [Algebra ℝ K] [StarModule ℝ K] {n : ℕ}
    (M : HermitianMatrixCoordinates J'.product K n) :
    Nonempty (HermitianMatrixCoordinates P.product K n) := by
  refine ⟨⟨g.trans M.coordinates, ?_, fun x y => ?_⟩⟩
  · change (M.coordinates (g P.unit) : Matrix (Fin n) (Fin n) K) = 1
    rw [hu, M.unit]
  · change (M.coordinates (g (P.product.product x y)) : Matrix (Fin n) (Fin n) K) = _
    rw [hprod, M.product]
    rfl

include S in
/-- The least sizes for the Hermitian matrix families transport along a linear isomorphism of open
cones. -/
theorem matrix_family_optimizers (hC : IsIrreducibleCone (interior C)) (hd : 2 ≤ finrank ℝ E)
    (f : E ≃ₗ[ℝ] E') (hf : ∀ x, f x ∈ J'.interiorCone ↔ x ∈ interior C)
    (dense : L.DenseWordUnitsIn b (connectedDetOneConeGroup (interior C))) (minimal : L.Minimal)
    (letters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ),
      0 < c ∧ g ∈ connectedDetOneConeGroup (interior C) ∧ L.letter a = c • g.val)
    (hN : p.Normalized) (hS : p.Stationary) (n : ℕ) (hn : 3 ≤ n) :
    (Nonempty (HermitianMatrixCoordinates J'.product ℝ n) → OptimalCPRealization p n) ∧
    (Nonempty (HermitianMatrixCoordinates J'.product ℂ n) → OptimalCPRealization p n) ∧
    (Nonempty (HermitianMatrixCoordinates J'.product ℍ[ℝ] n) → OptimalCPRealization p (2 * n)) := by
  obtain ⟨P⟩ := S.exists_conePresentation hC hd
  obtain ⟨g, hu, hprod⟩ := P.jordan.exists_jordanEquiv_of_interiorConeLinearEquiv J' f
    (by simpa only [P.same_interior] using hf)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨M⟩
    obtain ⟨M'⟩ := matrixCoordinates_of_jordanEquiv J' g hu hprod M
    exact P.least_of_least_embedding L b dense minimal letters hN hS
      (M'.isLeast_real_embedding_dim P.simple)
  · rintro ⟨M⟩
    obtain ⟨M'⟩ := matrixCoordinates_of_jordanEquiv J' g hu hprod M
    exact P.least_of_least_embedding L b dense minimal letters hN hS
      (M'.isLeast_complex_embedding_dim P.simple)
  · rintro ⟨M⟩
    obtain ⟨M'⟩ := matrixCoordinates_of_jordanEquiv J' g hu hprod M
    exact P.least_of_least_embedding L b dense minimal letters hN hS
      (M'.isLeast_quaternionic_embedding_dim (by omega) P.simple)

/-- The open geometric cone is linearly isomorphic to the interior of the full matrix squares. -/
def IsMatrixCone (Ω : Set E) {K : Type*} [Ring K] [StarRing K] [Algebra ℝ K] [StarModule ℝ K]
    {n : ℕ} (M : HermitianHilbertModel K n) : Prop :=
  ∃ f : E ≃ₗ[ℝ] M.Carrier, ∀ x, f x ∈ M.positiveInterior ↔ x ∈ Ω

include S in
/-- The three canonical full matrix cones have sizes `n`, `n`, and `2*n`. -/
theorem canonical_matrix_family_optimizers (hC : IsIrreducibleCone (interior C)) (hd : 2 ≤ finrank ℝ E)
    (dense : L.DenseWordUnitsIn b (connectedDetOneConeGroup (interior C))) (minimal : L.Minimal)
    (letters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ),
      0 < c ∧ g ∈ connectedDetOneConeGroup (interior C) ∧ L.letter a = c • g.val)
    (hN : p.Normalized) (hS : p.Stationary) (n : ℕ) (hn : 3 ≤ n) :
    (IsMatrixCone (interior C) (HermitianHilbertModel.real n) → OptimalCPRealization p n) ∧
    (IsMatrixCone (interior C) (HermitianHilbertModel.complex n) → OptimalCPRealization p n) ∧
    (IsMatrixCone (interior C) (HermitianHilbertModel.quaternionic n) → OptimalCPRealization p (2 * n)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    let M := HermitianHilbertModel.real n
    have h : ∀ x, f x ∈ M.jordan.interiorCone ↔ x ∈ interior C := by
      intro x
      rw [← M.positiveInterior_eq]
      exact hf x
    exact (S.matrix_family_optimizers M.jordan L b hC hd f h dense minimal letters hN hS n hn).1
      ⟨M.matrixCoordinates⟩
  · rintro ⟨f, hf⟩
    let M := HermitianHilbertModel.complex n
    have h : ∀ x, f x ∈ M.jordan.interiorCone ↔ x ∈ interior C := by
      intro x
      rw [← M.positiveInterior_eq]
      exact hf x
    exact (S.matrix_family_optimizers M.jordan L b hC hd f h dense minimal letters hN hS n hn).2.1
      ⟨M.matrixCoordinates⟩
  · rintro ⟨f, hf⟩
    let M := HermitianHilbertModel.quaternionic n
    have h : ∀ x, f x ∈ M.jordan.interiorCone ↔ x ∈ interior C := by
      intro x
      rw [← M.positiveInterior_eq]
      exact hf x
    exact (S.matrix_family_optimizers M.jordan L b hC hd f h dense minimal letters hN hS n hn).2.2
      ⟨M.matrixCoordinates⟩

include S in
/-- On a Lorentz cone the least dimension is that of the spin factor, attained by a normalized
stationary CP realization. -/
theorem lorentz_family_optimizer {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (hC : IsIrreducibleCone (interior C)) (hW : 2 ≤ finrank ℝ W)
    (f : E ≃ₗ[ℝ] ℝ × W) (hf : ∀ x, ‖(f x).2‖ < (f x).1 ↔ x ∈ interior C)
    (dense : L.DenseWordUnitsIn b (connectedDetOneConeGroup (interior C))) (minimal : L.Minimal)
    (letters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ),
      0 < c ∧ g ∈ connectedDetOneConeGroup (interior C) ∧ L.letter a = c • g.val)
    (hN : p.Normalized) (hS : p.Stationary) : OptimalCPRealization p (2 ^ (finrank ℝ W / 2)) := by
  let J' := canonicalSpinData W
  let M := canonicalSpinCoordinates W
  have hd : 2 ≤ finrank ℝ E := by
    rw [f.finrank_eq, Module.finrank_prod, Module.finrank_self]
    omega
  obtain ⟨P⟩ := S.exists_conePresentation hC hd
  let h := f.trans M.coordinates.symm
  have h' (x : E) : h x ∈ J'.interiorCone ↔ x ∈ P.jordan.interiorCone := by
    rw [M.mem_interiorCone_iff_norm_lt, P.same_interior]
    change ‖(M.coordinates (M.coordinates.symm (f x))).2‖ <
      (M.coordinates (M.coordinates.symm (f x))).1 ↔ x ∈ interior C
    rw [M.coordinates.apply_symm_apply]
    exact hf x
  obtain ⟨g, hu, hprod⟩ := P.jordan.exists_jordanEquiv_of_interiorConeLinearEquiv J' h h'
  let M' : SpinFactorCoordinates P.jordan.product W := ⟨g.trans M.coordinates, by
    change M.coordinates (g P.jordan.unit) = (1, 0)
    rw [hu, M.unit], fun x y => by
    change M.coordinates (g (P.jordan.product.product x y)) = _
    rw [hprod, M.product]
    rfl⟩
  exact P.least_of_least_embedding L b dense minimal letters hN hS
    (M'.isLeast_embedding_dim hW P.simple)

end FiniteMemory.GeometricSymmetricCone
