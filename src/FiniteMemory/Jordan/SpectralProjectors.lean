module

public import FiniteMemory.Jordan.SpectralInvariant
public import FiniteMemory.Jordan.DiagonalWeights

/-! The joint frame eigenvalues give the projector identities on the ranges
of the operators `s(H_a)` with `a = e_i - e_j`. The equal-eigenvalue case is killed by every
one of these operators. -/

@[expose] public section
noncomputable section

open Module
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem exists_jointAtomEigenvalues (hn : 0 < n) (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (χ : Fin n × Fin n → ℂ) (v : V)
    (hv : ∀ i j, s (F.differenceElement i j) v = χ (i, j) • v) :
    ∃ p : Fin n → ℂ, ∀ i, J.representationCandidate hJ s (F.atom i) v = p i • v := by
  let P (i : Fin n) := J.representationCandidate hJ s (F.atom i)
  let p (i : Fin n) := (∑ j, χ (i, j) + 1) / (n : ℂ)
  refine ⟨p, fun i => ?_⟩
  have hnz : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum : ∑ j, s (F.differenceElement i j) = (n : ℂ) • P i - 1 := by
    simp_rw [← F.representationCandidate_atoms_sub hJ s]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      F.representationCandidate_atoms_sum hJ s, Nat.cast_smul_eq_nsmul]
  have h := LinearMap.congr_fun hsum v
  simp only [LinearMap.sum_apply, hv, ← Finset.sum_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self] at h
  have hp : (n : ℂ) • P i v = (∑ j, χ (i, j) + 1) • v := by
    rw [add_smul, one_smul]
    exact (sub_eq_iff_eq_add.mp h.symm)
  apply smul_right_injective V hnz
  change (n : ℂ) • P i v = (n : ℂ) • p i • v
  rw [hp, smul_smul]
  dsimp only [p]
  rw [mul_div_cancel₀ _ hnz]

theorem jointFrameCases (hn : 0 < n) (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hs : F.SpectralUpperBound s)
    (χ : Fin n × Fin n → ℂ) {v : V} (hv0 : v ≠ 0)
    (hv : ∀ i j, s (F.differenceElement i j) v = χ (i, j) • v) :
    (∀ i j, s (F.differenceElement i j) v = 0) ∨
      ∃ k, ∀ i, J.representationCandidate hJ s (F.atom i) v = if i = k then v else 0 := by
  obtain ⟨p, hP⟩ := exists_jointAtomEigenvalues F hn hJ s χ v hv
  have hsum : ∑ i, p i = 1 := by
    have h := LinearMap.congr_fun (F.representationCandidate_atoms_sum hJ s) v
    simp only [LinearMap.sum_apply, hP, ← Finset.sum_smul, one_apply_eq_self] at h
    apply smul_left_injective ℂ hv0
    simpa only [one_smul] using h
  have hdiff (i j : Fin n) : p i - p j = χ (i, j) := by
    apply smul_left_injective ℂ hv0
    have h := LinearMap.congr_fun (F.representationCandidate_atoms_sub hJ s i j) v
    simpa only [LinearMap.sub_apply, hP, ← sub_smul, hv] using h
  have hχ (i j : Fin n) : χ (i, j) = -1 ∨ χ (i, j) = 0 ∨ χ (i, j) = 1 :=
    slotDiagonal_eigenvalue_cases (F.differenceElement_cube hJ s hs i j)
      (((s (F.differenceElement i j)).eigenspace (χ (i, j))).ne_bot_iff.mpr
        ⟨v, End.mem_eigenspace_iff.mpr (hv i j), hv0⟩)
  have him (i j : Fin n) : (p i).im = (p j).im := by
    have h := congrArg Complex.im (hdiff i j)
    rcases hχ i j with h' | h' | h' <;> rw [h', Complex.sub_im] at h <;> norm_num at h <;> linarith
  have him0 (i : Fin n) : (p i).im = 0 := by
    have h := congrArg Complex.imLm hsum
    rw [map_sum] at h
    change (∑ i, (p i).im) = 0 at h
    simp only [him _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn.ne')
  let w (i : Fin n) := (p i).re
  have hreal (i : Fin n) : p i = (w i : ℂ) := Complex.ext rfl (him0 i)
  have hws : ∑ i, w i = 1 := by
    have h := congrArg Complex.reLm hsum
    rw [map_sum] at h
    exact h
  have hbound (a : Fin n → ℝ) (m : ℝ) (ha : ∑ i, a i = 0) (hm : ∀ i, a i ≤ m) :
      ∑ i, w i * a i ≤ m := by
    let μ : ℂ := ∑ i, (a i : ℂ) * p i
    have he : s (F.diagonalElement a ha) v = μ • v := by
      rw [F.representationCandidate_diagonalElement hJ s a ha]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, hP, μ, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i _
      change (a i : ℂ) • p i • v = ((a i : ℂ) * p i) • v
      rw [smul_smul]
    have hb := hs a ha m hm μ (((s (F.diagonalElement a ha)).eigenspace μ).ne_bot_iff.mpr
      ⟨v, End.mem_eigenspace_iff.mpr he, hv0⟩)
    change Complex.reLm (∑ i, (a i : ℂ) * p i) ≤ m at hb
    rw [map_sum] at hb
    change (∑ i, ((a i : ℂ) * p i).re) ≤ m at hb
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
      w, mul_comm] using hb
  have hpair (i j : Fin n) : w i - w j = -1 ∨ w i - w j = 0 ∨ w i - w j = 1 := by
    have h := congrArg Complex.re (hdiff i j)
    rcases hχ i j with he | he | he <;> rw [he, Complex.sub_re] at h <;> norm_num at h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases coordinateWeights_eq_or_vertex w hws
    (coordinateWeights_nonnegative hn w hws hbound) hpair with he | ⟨k, hk⟩
  · left
    intro i j
    rw [hv i j, ← hdiff i j, hreal i, hreal j, he i j, sub_self, zero_smul]
  · right
    refine ⟨k, fun i => ?_⟩
    rw [hP i, hreal i, hk]
    split <;> simp

theorem projectors_mul_on_nonzeroWeightSubmodule (hn : 0 < n) (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hs : F.SpectralUpperBound s)
    (i j : Fin n) (v : V) (hv : v ∈ F.nonzeroWeightSubmodule s) :
    J.representationCandidate hJ s (F.atom i) (J.representationCandidate hJ s (F.atom j) v) =
      if i = j then J.representationCandidate hJ s (F.atom i) v else 0 := by
  let P (i : Fin n) := J.representationCandidate hJ s (F.atom i)
  let H (k : Fin n × Fin n) := s (F.differenceElement k.1 k.2)
  let T : End ℂ V := P i * P j - if i = j then P i else 0
  have hzero (kl : Fin n × Fin n) : T * H kl = 0 := by
    have htop : (⊤ : Submodule ℂ V) ≤ (T * H kl).ker := by
      rw [← simultaneous_slotDiagonals_span H
        (fun a b _ => F.differenceElements_commute s a.1 a.2 b.1 b.2)
        (fun a => F.differenceElement_cube hJ s hs a.1 a.2)]
      apply iSup_le
      intro χ x hx
      apply LinearMap.mem_ker.mpr
      by_cases hx0 : x = 0
      · rw [hx0, map_zero]
      have hχ (a b : Fin n) : H (a, b) x = χ (a, b) • x :=
        End.mem_eigenspace_iff.mp (iInf_le (fun k => (H k).eigenspace (χ k)) (a, b) hx)
      rcases F.jointFrameCases hn hJ s hs χ hx0 hχ with h | ⟨k, hk⟩
      · rw [mul_apply_eq_comp, h kl.1 kl.2, map_zero]
      · have hPx (l : Fin n) : P l x = if l = k then x else 0 := hk l
        have hxT : T x = 0 := by
          change P i (P j x) - (if i = j then P i else 0) x = 0
          by_cases hij : i = j
          · subst j
            by_cases hik : i = k <;> simp only [ite_true, hPx, hik, ite_false, map_zero, sub_self]
          · by_cases hjk : j = k
            · have hik : i ≠ k := fun h => hij (h.trans hjk.symm)
              simp only [ite_false, LinearMap.zero_apply, hPx, hjk, ite_true, hik, sub_zero]
            · simp only [hij, ite_false, LinearMap.zero_apply, hPx, hjk, map_zero, sub_self]
        rw [mul_apply_eq_comp, hχ kl.1 kl.2, map_smul, hxT, smul_zero]
    exact LinearMap.ker_eq_top.mp (top_unique htop)
  have hker : F.nonzeroWeightSubmodule s ≤ T.ker := by
    apply iSup_le
    rintro kl _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (hzero kl) x)
  have h := LinearMap.mem_ker.mp (hker hv)
  change P i (P j v) - (if i = j then P i else 0) v = 0 at h
  by_cases hij : i = j <;> simpa only [hij, ite_true, ite_false, LinearMap.zero_apply]
    using sub_eq_zero.mp h

end FiniteMemory.Jordan.EuclideanJordanData.Frame
