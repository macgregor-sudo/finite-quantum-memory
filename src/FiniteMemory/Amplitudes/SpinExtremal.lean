module

public import FiniteMemory.Amplitudes.SpinDegree
public import FiniteMemory.Amplitudes.OddWitt

@[expose] public section
namespace FiniteMemory.Amplitudes
open TauCeti Module
open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-- The last orthogonal coordinate is zero.  The other coordinates are strictly
decreasing, so this lies inside the absolute type D positive chamber.
Here "absolute" means of the complexified Lie algebra, not restricted. -/
def spinHeight (n : ℕ) (i : Fin n) : ℝ := (n-1-i.val : ℕ)

def spinHeightCartan (n : ℕ) := typeDDiagonalEquiv (fun i : Fin n => (spinHeight n i : ℂ))

theorem spinHeight_weight (n : ℕ) (s : Finset (Fin n)) :
    typeDWeightEquiv (spinWeight ℂ s) (spinHeightCartan n) =
      ((∑ i : Fin n, (if i ∈ s then 1/2 else -(1/2) : ℝ) * spinHeight n i : ℝ) : ℂ) := by
  rw [typeDWeightEquiv_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  simp [spinHeightCartan,spinWeight_apply,typeDDiagonalMatrix_apply]
  split_ifs <;> norm_num

theorem spinHeight_weight_le (n : ℕ) (s : Finset (Fin n)) :
    (typeDWeightEquiv (spinWeight ℂ s) (spinHeightCartan n)).re ≤
      (typeDWeightEquiv (spinWeight ℂ Finset.univ) (spinHeightCartan n)).re := by
  simp only [spinHeight_weight,Complex.ofReal_re,Finset.mem_univ,ite_true]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (by dsimp [spinHeight]; positivity)

theorem spinHeight_erase_last (n : ℕ) (hn : 0 < n) :
    typeDWeightEquiv (spinWeight ℂ (Finset.univ.erase (⟨n-1,by omega⟩ : Fin n))) (spinHeightCartan n) =
      typeDWeightEquiv (spinWeight ℂ Finset.univ) (spinHeightCartan n) := by
  simp only [spinHeight_weight,Finset.mem_univ,ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : i = ⟨n-1,by omega⟩
  · subst i
    simp [spinHeight]
  · simp [he]

theorem vanishes_above_eigenbasis {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    (b : Basis ι ℂ V) (T : End ℂ V) (χ : ι → ℂ) (hb : ∀ i, T (b i) = χ i • b i)
    {μ : ℂ} (hl : ∀ i, (χ i).re < μ.re) {v : V} (hv : T v = μ • v) : v = 0 := by
  classical
  have he (j : ι) : b.repr (T v) j = χ j * b.repr v j := by
    have hc : (b.coord j).comp T = χ j • (b.coord j) := by
      apply b.ext
      intro i
      by_cases hij : i = j
      · subst i; simp [hb]
      · simp [hb, Basis.coord_apply, Ne.symm hij]
    exact DFunLike.congr_fun hc v
  apply b.repr.injective
  ext i
  have h := he i
  rw [hv,map_smul] at h
  change μ * b.repr v i = χ i * b.repr v i at h
  have hn : μ ≠ χ i := fun eq => (hl i).ne (congrArg Complex.re eq).symm
  simpa using (mul_eq_mul_right_iff.mp h).resolve_left hn

/-- Every positive absolute root space for this chamber annihilates both
exterior extremal lines.  The proof uses their split Lie action and
works also for the low orthogonal ranks. -/
theorem spin_extremal_annihilated (n : ℕ) (hn : 0 < n)
    (s : Finset (Fin n)) (hs : s = .univ ∨ s = Finset.univ.erase ⟨n-1,by omega⟩)
    (X : LieAlgebra.Orthogonal.typeD (Fin n) ℂ) (a : ℝ) (ha : 0 < a)
    (hX : ⁅(spinHeightCartan n).val,X⁆ = (a:ℂ) • X) :
    (splitEvenPolarization ℂ n).typeDSpinLieRep (splitEvenBasis ℂ n) (splitEvenPolarization_line ℂ n)
      X ((splitEvenBasis ℂ n).ExteriorAlgebra s) = 0 := by
  let P := splitEvenPolarization ℂ n
  let b := splitEvenBasis ℂ n
  let hline := splitEvenPolarization_line ℂ n
  let ρ := P.typeDSpinLieRep b hline
  let H := (spinHeightCartan n).val
  let w (t : Finset (Fin n)) := typeDWeightEquiv (spinWeight ℂ t) (spinHeightCartan n)
  have hb (t) : ρ H (b.ExteriorAlgebra t) = w t • b.ExteriorAlgebra t :=
    P.typeDSpinLieRep_apply_cartan_exteriorBasis b hline _ _
  have htop : w s = w .univ := hs.elim (fun h => by rw [h]) (fun h => by rw [h]; exact spinHeight_erase_last n hn)
  have he := congrArg (fun T : End ℂ (ExteriorAlgebra ℂ P.W) => T (b.ExteriorAlgebra s)) (ρ.map_lie H X)
  rw [hX,map_smul] at he
  change (a:ℂ) • ρ X (b.ExteriorAlgebra s) =
    ρ H (ρ X (b.ExteriorAlgebra s)) - ρ X (ρ H (b.ExteriorAlgebra s)) at he
  rw [hb,map_smul] at he
  apply vanishes_above_eigenbasis b.ExteriorAlgebra (ρ H) w hb (μ := (a:ℂ) + w s)
  · intro i
    rw [Complex.add_re,Complex.ofReal_re,htop]
    linarith [spinHeight_weight_le n i]
  · rw [add_smul]
    exact (eq_sub_iff_add_eq.mp he).symm

/-- The selected height is regular for the full complex orthogonal Lie
algebra, even though its last orthogonal coordinate is zero. -/
theorem spinHeight_regular (n : ℕ) (X : LieAlgebra.Orthogonal.typeD (Fin n) ℂ)
    (h : ⁅X,(spinHeightCartan n).val⁆ = 0) : X ∈ typeDDiagonalCartan ℂ (Fin n) := by
  apply mem_typeDDiagonalCartan_iff_isDiag.mpr
  intro a b hab
  have e := congrArg (fun Z : LieAlgebra.Orthogonal.typeD (Fin n) ℂ => Z.val a b) h
  change (⁅X,(spinHeightCartan n).val⁆ : LieAlgebra.Orthogonal.typeD (Fin n) ℂ).val a b = 0 at e
  rw [spinHeightCartan,lie_typeDDiagonalEquiv_apply] at e
  rcases mul_eq_zero.mp e with he | he
  · have he := sub_eq_zero.mp he
    have inj : Function.Injective (spinHeight n) := by
      intro i j hij
      dsimp [spinHeight] at hij
      have hnat : n-1-i.val = n-1-j.val := by exact_mod_cast hij
      exact Fin.ext (by omega)
    have hn (i : Fin n) : 0 ≤ spinHeight n i := by dsimp [spinHeight]; positivity
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [typeDDiagonalValue_inl,Complex.ofReal_inj] at he
        exact (hab (congrArg Sum.inl (inj he.symm))).elim
      | inr j =>
        have hreal := congrArg Complex.re he
        simp only [typeDDiagonalValue_inr,typeDDiagonalValue_inl,Complex.neg_re,Complex.ofReal_re] at hreal
        have hij : i = j := inj (by linarith [hn i,hn j])
        subst j
        linear_combination (1/2:ℂ) * (LieAlgebra.Orthogonal.typeD.apply_inl_inr X i i)
    | inr i =>
      cases b with
      | inl j =>
        have hreal := congrArg Complex.re he
        simp only [typeDDiagonalValue_inr,typeDDiagonalValue_inl,Complex.neg_re,Complex.ofReal_re] at hreal
        have hij : i = j := inj (by linarith [hn i,hn j])
        subst j
        linear_combination (1/2:ℂ) * (LieAlgebra.Orthogonal.typeD.apply_inr_inl X i i)
      | inr j =>
        simp only [typeDDiagonalValue_inr,neg_inj,Complex.ofReal_inj] at he
        exact (hab (congrArg Sum.inr (inj he.symm))).elim
  · exact he

end
end FiniteMemory.Amplitudes
