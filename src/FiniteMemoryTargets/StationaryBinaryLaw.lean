/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Stationary.BinaryWordLaw
public import FiniteMemoryTargets.ClassificationBridge

/-! Zariski-dense normalized stationary processes exist on every simple Euclidean Jordan algebra of rank
at least two. -/

@[expose] public section
noncomputable section

namespace FiniteMemoryTargets

open FiniteMemory FiniteMemory.Jordan FiniteMemory.Tools Module

/-- Proposition 5.4. One two-outcome measurement for each atom of a spanning set, all of strength
\(q>1\), gives a normalized stationary process with a Zariski-dense quasi-realization, started from
the maximally mixed state. The dimensions of its finite CP realizations agree
with the sizes that can contain a faithful unital complex Jordan representation. -/
theorem stationary_binary_test_law {N m : ℕ} (J : JordanSpace N)
    (c : Fin m → PublicHilbert N) (hc : ∀ s, (publicData J).IsAtom (c s))
    (hspan : Submodule.span ℝ (Set.range c) = ⊤)
    (q : ℝ) (hq : 1 < q) (weight : Fin m → ℝ)
    (hweight : ∀ s, 0 < weight s) (hsum : ∑ s, weight s = 1) :
    let L := (publicData J).binaryTestModel c q weight (publicData_simple J) hweight
    let p := (publicData J).binaryTestLaw c q weight (publicData_simple J) hweight
    let M := modelCoordinates L (publicBasis N)
    models M p J ∧
      (∀ w, (∑ a, p (a :: w)) = p w ∧ (∑ a, p (w ++ [a])) = p w) ∧
      (∀ a, ∃ r : ℝ, 0 < r ∧ ∃ g ∈ coneGroup J, M.letter a = r • g) ∧
      (∀ d, realizes p d ↔ ∃ n ≤ d, ∃ φ, jordanRep (d := n) J φ) := by
  let D := publicData J
  let hD := publicData_simple J
  let b := publicBasis N
  let L := D.binaryTestModel c q weight hD hweight
  let p := D.binaryTestLaw c q weight hD hweight
  let M := modelCoordinates L b
  change models M p J ∧ _ ∧ _ ∧ _
  have hdense := D.binaryTestModel_dense c q weight hD b hc hspan hq hweight
  have hmin := D.wordModel_minimal_of_dense hD b L hdense
  obtain ⟨hR, hO⟩ := modelCoordinates_minimal L b hmin
  have hm : models M p J :=
    ⟨p.empty, fun w => ⟨p.nonneg w, modelCoordinates_probability L b w⟩, hR, hO,
      (coordinate_density L b (publicData_square J)).mp hdense⟩
  have hNS := D.binaryTestLaw_normalized_stationary c q weight hD hc hsum hweight hmin
  have hcons (w : List (Fin m × Bool)) :
      (∑ a, p (a :: w)) = p w ∧ (∑ a, p (w ++ [a])) = p w := ⟨hNS.2 w, hNS.1 w⟩
  have hletters (a : Fin m × Bool) :
      ∃ r : ℝ, 0 < r ∧ ∃ g ∈ coneGroup J, M.letter a = r • g := by
    obtain ⟨r, g, hr, hg, hletter⟩ := D.binaryTestModel_letters c q weight hD hc hq hweight a
    refine ⟨r, hr, (matrixUnit b g : EndR N),
      (coordinate_coneGroup b (publicData_square J) g).mp hg, ?_⟩
    change LinearMap.toMatrixAlgEquiv b (L.letter a) = _
    rw [hletter, map_smul]
    rfl
  exact ⟨hm, hcons, hletters, (public_classification J M p hm hcons hletters).2.1⟩

private theorem exists_spanning_atoms {N : ℕ} (J : JordanSpace N) :
    ∃ (m : ℕ) (_ : 0 < m) (c : Fin m → PublicHilbert N),
      (∀ s, (publicData J).IsAtom (c s)) ∧ Submodule.span ℝ (Set.range c) = ⊤ := by
  let D := publicData J
  let b := publicBasis N
  let F (i : Fin N) : D.Frame D.rank := (D.spectral_resolution_at_rank (b i)).choose
  let a (i : Fin N) : Fin D.rank → ℝ := (D.spectral_resolution_at_rank (b i)).choose_spec.choose
  have ha (i : Fin N) : b i = ∑ j, a i j • (F i).atom j :=
    (D.spectral_resolution_at_rank (b i)).choose_spec.choose_spec
  let c (s : Fin (N * D.rank)) : PublicHilbert N :=
    let ij : Fin N × Fin D.rank := finProdFinEquiv.symm s
    (F ij.1).atom ij.2
  have hN : 0 < N := by
    apply Nat.pos_of_ne_zero
    intro h
    subst N
    exact publicData_unit_ne_zero J (Subsingleton.elim _ _)
  have hm : 0 < N * D.rank := Nat.mul_pos hN (Nat.zero_lt_two.trans_le (publicData_rank J))
  refine ⟨N * D.rank, hm, c, ?_, top_unique ?_⟩
  · intro s
    exact (F (finProdFinEquiv.symm s).1).isAtom _
  · rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [ha]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨finProdFinEquiv (i, j), by simp only [c, Equiv.symm_apply_apply]⟩

/-- Every simple Euclidean Jordan algebra of rank at least two has a process satisfying
the hypotheses of Theorem 5.1. The construction uses strength two and uniform settings. -/
theorem exists_dense_stationary_word_law {N : ℕ} (J : JordanSpace N) :
    ∃ (m : ℕ) (M : Model (Fin m × Bool) N) (p : List (Fin m × Bool) → ℝ),
      models M p J ∧
      (∀ w, (∑ a, p (a :: w)) = p w ∧ (∑ a, p (w ++ [a])) = p w) ∧
      (∀ a, ∃ r : ℝ, 0 < r ∧ ∃ g ∈ coneGroup J, M.letter a = r • g) ∧
      (∀ d, realizes p d ↔ ∃ n ≤ d, ∃ φ, jordanRep (d := n) J φ) := by
  obtain ⟨m, hm, c, hc, hspan⟩ := exists_spanning_atoms J
  let weight (_ : Fin m) : ℝ := (m : ℝ)⁻¹
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hw (s : Fin m) : 0 < weight s := inv_pos.mpr hm'
  have hsum : ∑ s, weight s = 1 := by
    simp only [weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hm'.ne'
  exact ⟨m, _, _, stationary_binary_test_law J c hc hspan 2 (by norm_num) weight hw hsum⟩

end FiniteMemoryTargets
