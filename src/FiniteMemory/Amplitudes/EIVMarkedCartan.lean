module

public import FiniteMemory.Amplitudes.EIVRootWitness

@[expose] public section
namespace FiniteMemory.Jordan.EIV
open TauCeti
noncomputable section

theorem white_mark_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    (m : I → ℤ) (u : I → ℝ) (hm : ∀ i, 1 ≤ m i) (hu : ∀ i, u i = 0 ∨ 1 ≤ u i)
    (hwhite : 2 ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card)
    (hs : ∑ i, (m i : ℝ) * u i ≤ 2) (i : I) (hi : u i ≠ 0) : m i = 1 := by
  classical
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp hwhite
  have hpair : ∃ j, i ≠ j ∧ u j ≠ 0 := by
    by_cases h : i = a
    · exact ⟨b,h ▸ hab,(Finset.mem_filter.mp hb).2⟩
    · exact ⟨a,h,(Finset.mem_filter.mp ha).2⟩
  obtain ⟨j,hij,hj⟩ := hpair
  have hn (k : I) : 0 ≤ (m k : ℝ) * u k := by
    have hh := hu k
    have hmr : (1:ℝ) ≤ m k := by exact_mod_cast hm k
    exact mul_nonneg (by linarith) (by rcases hh with h|h <;> linarith)
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i,j} : Finset I))
    (fun k _ _ => hn k)
  rw [Finset.sum_pair hij] at hsub
  have hi' := (hu i).resolve_left hi
  have hj' := (hu j).resolve_left hj
  have hmi : (1:ℝ) ≤ m i := by exact_mod_cast hm i
  have hmj : (1:ℝ) ≤ m j := by exact_mod_cast hm j
  have hmi' : (m i : ℝ) ≤ (m i : ℝ) * u i := by nlinarith [mul_nonneg (sub_nonneg.mpr hmi) (sub_nonneg.mpr hi')]
  have hmj' : (1:ℝ) ≤ (m j : ℝ) * u j := one_le_mul_of_one_le_of_one_le hmj hj'
  have : (m i : ℝ) = 1 := by linarith
  exact_mod_cast this

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] {P : RootPairing ι K M N}
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base)

omit [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
/-- Two positive simple-root evaluations of size at least one exhaust the
budget of two on a root. Every nonzero simple node has mark one. -/
theorem white_mark_of_actual_root [DecidableEq b.support] (F : M →+ ℝ)
    (hroot : ∀ r, F (P.root r) ≤ 2) (hpos : ∀ i : b.support, F (P.root i) = 0 ∨ 1 ≤ F (P.root i))
    (hwhite : 2 ≤ (Finset.univ.filter (fun j : b.support => F (P.root j) ≠ 0)).card)
    (lab : b.support ≃ Fin 6) (m : Marks) (hm : ∀ j, 1 ≤ m j)
    (hr : ∃ r : ι, ∀ j : b.support, b.rootCoefficients r j = m (lab j)) :
    ∀ j : b.support, F (P.root j) ≠ 0 → m (lab j) = 1 := by
  obtain ⟨r,hr⟩ := hr
  apply white_mark_eq_one (fun i => m (lab i)) _ (fun i => hm _) hpos hwhite
  have h := hroot r
  rw [← b.sum_rootCoefficients_smul_root r,map_sum] at h
  simpa only [map_zsmul,zsmul_eq_mul,hr] using h

/-- The full marking follows from one explicit positive root in each candidate
and the rank-six, 72-root classification. The numbering is zero-based. -/
theorem marked_cartan_of_two_white (F : M →+ ℝ) (hrank : b.support.card = 6)
    (hcount : Nat.card ι = 72) (hroot : ∀ r, F (P.root r) ≤ 2)
    (hpos : ∀ i : b.support, F (P.root i) = 0 ∨ 1 ≤ F (P.root i))
    (hwhite : 2 ≤ (Finset.univ.filter (fun j : b.support => F (P.root j) ≠ 0)).card) :
    ∃ lab : b.support ≃ Fin 6,
      (∀ i j, b.cartanMatrix i j = CartanMatrix.E 6 (lab i) (lab j)) ∧
      ∀ j : b.support, F (P.root j) ≠ 0 ↔ lab j = 0 ∨ lab j = 5 := by
  classical
  obtain ⟨a,d,ha,hd,had⟩ := Finset.one_lt_card_iff.mp hwhite
  have ha := (Finset.mem_filter.mp ha).2
  have hd := (Finset.mem_filter.mp hd).2
  rcases rank_six_cartan_candidates b hrank hcount with he | hb | hc
  · obtain ⟨lab,hA⟩ := (hasCartanType_iff b .E6).mp he
    simp only [DynkinType.cartanMatrix_E6] at hA
    have h := white_mark_of_actual_root b F hroot hpos hwhite lab eMarks (by decide)
      (exists_eMarks_root b lab hA)
    have heq : ∀ j, eMarks j = 1 ↔ j = 0 ∨ j = 5 := by decide
    have hw (j : b.support) (hj : F (P.root j) ≠ 0) := (heq _).mp (h j hj)
    refine ⟨lab,hA,fun j => ⟨hw j,fun hj => ?_⟩⟩
    have hn := lab.injective.ne had
    have pair {x y v p q : Fin 6} (hxy : x ≠ y) (hx : x = p ∨ x = q)
        (hy : y = p ∨ y = q) (hv : v = p ∨ v = q) : v = x ∨ v = y := by grind
    have hmem := pair hn (hw a ha) (hw d hd) hj
    rcases hmem with h|h
    · exact (lab.injective h).symm ▸ ha
    · exact (lab.injective h).symm ▸ hd
  · obtain ⟨lab,hA⟩ := (hasCartanType_iff b (.B 6)).mp hb
    simp only [DynkinType.cartanMatrix_B] at hA
    have h := white_mark_of_actual_root b F hroot hpos hwhite lab bMarks (by decide)
      (exists_bMarks_root b lab hA)
    have heq : ∀ j, bMarks j = 1 → j = 0 := by decide
    exact (had (lab.injective ((heq _ (h a ha)).trans (heq _ (h d hd)).symm))).elim
  · obtain ⟨lab,hA⟩ := (hasCartanType_iff b (.C 6)).mp hc
    simp only [DynkinType.cartanMatrix_C] at hA
    have h := white_mark_of_actual_root b F hroot hpos hwhite lab cMarks (by decide)
      (exists_cMarks_root b lab hA)
    have heq : ∀ j, cMarks j = 1 → j = 5 := by decide
    exact (had (lab.injective ((heq _ (h a ha)).trans (heq _ (h d hd)).symm))).elim

end
end FiniteMemory.Jordan.EIV
