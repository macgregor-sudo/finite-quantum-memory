module

public import FiniteMemory.Discussion.QuaternionicFrameWeights
public import FiniteMemory.Discussion.ComplexConeStandardUniqueness

/-! The half-weight condition leaves only the first fundamental type-A weight. -/

@[expose] public section
noncomputable section

open scoped FiniteMemory Quaternion BigOperators Matrix TensorProduct
open AlbertSequential Module FiniteMemory.Jordan LieAlgebra LieAlgebra.SpecialLinear TauCeti
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

variable {r : ℕ}
local notation "N" => Fin (r+1)
local notation "D" => Fin (2*r+2)
local notation "K" => Fin (2*r+1)
local notation "T" => specialLinearDiagonalCartan (2*r+1) ℂ
local notation "kLast" => Fin.last (2*r)
local notation "dLast" => Fin.last (2*r+1)

/-- The diagonal matrix with each entry of a traceless list `a` repeated twice, in the diagonal
Cartan subalgebra of the complexified Lie algebra. -/
def pairedSplitCartan (a : N → ℝ) (ha : ∑ i, a i = 0) : T := by
  let X : ComplexMatrix (2*r+2) := Matrix.diagonal fun j => (a (quaternionicPair (r+1) j) : ℂ)
  have ht : X.trace = 0 := by
    rw [show X.trace = ∑ j : D, (a (quaternionicPair (r+1) j) : ℂ) from Matrix.trace_diagonal _]
    let e := quaternionicPairedIndex (r+1)
    calc
      (∑ j : D, (a (quaternionicPair (r+1) j) : ℂ)) =
          ∑ p : N × Fin 2, (a p.1 : ℂ) := by
            apply Fintype.sum_equiv e.symm
            intro i
            rfl
      _ = ∑ i : N, ∑ _ : Fin 2, (a i : ℂ) :=
        Fintype.sum_prod_type (fun p : N × Fin 2 => (a p.1 : ℂ))
      _ = 0 := by
        simp only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
          ← Complex.ofReal_sum,ha,Complex.ofReal_zero,mul_zero]
  exact ⟨⟨X,ht⟩,(mem_specialLinearDiagonalCartan_iff (2*r+1) ℂ _).mpr (Matrix.isDiag_diagonal _)⟩

/-- The traceless test with endpoints `+1` and `-1`. -/
def quaternionicExtremeTest (r : ℕ) : Fin (r+1) → ℝ :=
  Pi.single 0 1 - Pi.single (Fin.last r) 1

@[simp] theorem quaternionicExtremeTest_trace :
    ∑ i : N, quaternionicExtremeTest r i = 0 := by
  simp [quaternionicExtremeTest,Finset.sum_sub_distrib]

/-- The ordered test whose last coordinate is `-r` and all others are `1`. -/
def quaternionicEndTest (r : ℕ) : Fin (r+1) → ℝ :=
  fun i => 1 - (r+1 : ℝ) * ((Pi.single (Fin.last r) (1 : ℝ) : Fin (r+1) → ℝ) i)

@[simp] theorem quaternionicEndTest_trace :
    ∑ i : N, quaternionicEndTest r i = 0 := by
  simp [quaternionicEndTest,Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem quaternionicExtremeTest_antitone (hr : 0 < r) : Antitone (quaternionicExtremeTest r) := by
  intro i j hj
  have hf : (0 : N) ≠ Fin.last r := by intro h; exact hr.ne' (congrArg Fin.val h).symm
  have h₀ : j = 0 → i = 0 := by
    intro h
    subst j
    exact Fin.ext (Nat.eq_zero_of_le_zero hj)
  have h₁ : i = Fin.last r → j = Fin.last r := fun h => le_antisymm (Fin.le_last j) (h ▸ hj)
  simp only [quaternionicExtremeTest,Pi.sub_apply,Pi.single_apply]
  split_ifs <;> simp_all <;> norm_num

theorem quaternionicEndTest_antitone : Antitone (quaternionicEndTest r) := by
  intro i j hij
  have hi : i = Fin.last r → j = Fin.last r := fun h => le_antisymm (Fin.le_last j) (h ▸ hij)
  simp only [quaternionicEndTest,Pi.single_apply]
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  split_ifs <;> simp_all <;> linarith

private theorem pair_zero_iff (j : D) : quaternionicPair (r+1) j = 0 ↔ j = 0 ∨ j = 1 := by
  simp only [Fin.ext_iff,quaternionicPair_val,Fin.val_zero,Fin.val_one]
  omega

private theorem pair_last_iff (j : D) :
    quaternionicPair (r+1) j = Fin.last r ↔ j = (kLast).castSucc ∨ j = dLast := by
  simp only [Fin.ext_iff,quaternionicPair_val,Fin.val_last,Fin.val_castSucc]
  omega

def quaternionicExtremeCoefficient (i : K) : ℕ :=
  if i = 0 ∨ i = kLast then 1 else 2

/-- The fundamental values on the endpoint test are `1` at the ends and `2` in the interior. -/
theorem quaternionicFundamental_onExtreme (hr : 0 < r) (i : K) :
    specialLinearFundamentalWeight (2*r+1) ℂ i
      (pairedSplitCartan (quaternionicExtremeTest r) quaternionicExtremeTest_trace) =
      (quaternionicExtremeCoefficient i : ℂ) := by
  rw [specialLinearFundamentalWeight_eq_sum,LinearMap.sum_apply]
  have hPair (j : D) :
      (quaternionicExtremeTest r (quaternionicPair (r+1) j) : ℂ) =
      (((Pi.single 0 1 : D → ℂ) j) + ((Pi.single 1 1 : D → ℂ) j)) -
        (((Pi.single (kLast).castSucc 1 : D → ℂ) j) + ((Pi.single dLast 1 : D → ℂ) j)) := by
    simp only [quaternionicExtremeTest,Pi.sub_apply,Pi.single_apply,Complex.ofReal_sub]
    have h₀ : (0 : D) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
    have h₁ : ((kLast).castSucc : D) ≠ dLast := by intro h; have := congrArg Fin.val h; simp at this
    simp only [pair_zero_iff,pair_last_iff]
    split_ifs <;> simp_all [eq_comm] <;> norm_num
    all_goals simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_last,Fin.val_one] at *
    all_goals omega
  have hweight (j : D) : specialLinearEpsilon (2*r+1) ℂ j
      (pairedSplitCartan (quaternionicExtremeTest r) quaternionicExtremeTest_trace) =
      (quaternionicExtremeTest r (quaternionicPair (r+1) j) : ℂ) := by
    rw [specialLinearEpsilon_apply]
    exact Matrix.diagonal_apply_eq _ _
  simp_rw [hweight,hPair,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hLast : ¬ dLast ≤ i.castSucc := by
    change ¬ 2*r+1 ≤ i.val
    exact Nat.not_le.mpr i.isLt
  have hPenult : (kLast).castSucc ≤ i.castSucc ↔ i = kLast := by
    change 2*r ≤ i.val ↔ i = kLast
    rw [Fin.ext_iff,Fin.val_last]
    omega
  have hOne : (1 : D) ≤ i.castSucc ↔ i ≠ 0 := by
    change 1 ≤ i.val ↔ i ≠ 0
    rw [ne_eq,Fin.ext_iff,Fin.val_zero]
    omega
  have hNe : (0 : K) ≠ kLast := by intro h; have := congrArg Fin.val h; simp at this; omega
  simp only [Pi.single_apply,Finset.sum_ite_eq,Finset.mem_Iic,Fin.zero_le,hOne,hPenult,hLast,
    ite_false,ite_true,quaternionicExtremeCoefficient]
  by_cases h0 : i = 0
  · simp [h0,hNe,hr.ne']
  have h1 : (1 : D) ≤ i.castSucc := hOne.mpr h0
  by_cases hl : i = kLast
  · simp [h0,hl,hr.ne']
  · norm_num [h0,hl,h1]

private theorem lastFundamental_eq_negLast (A : T) :
    specialLinearFundamentalWeight (2*r+1) ℂ kLast A = -A.val.val dLast dLast := by
  rw [specialLinearFundamentalWeight_eq_sum,LinearMap.sum_apply]
  have hs : Finset.Iic (kLast).castSucc = (Finset.univ : Finset D).erase dLast := by
    ext i
    simp only [Finset.mem_Iic,Finset.mem_erase,Finset.mem_univ,and_true,Fin.le_def]
    rw [ne_eq,Fin.ext_iff,Fin.val_last]
    have h := i.isLt
    simp only [Fin.val_castSucc,Fin.val_last]
    omega
  rw [hs]
  have h := Finset.sum_erase_add (s := (Finset.univ : Finset D))
    (f := fun j => specialLinearEpsilon (2*r+1) ℂ j A) (Finset.mem_univ dLast)
  simp only [specialLinearEpsilon_apply] at h ⊢
  have htr : ∑ i : D, A.val.val i i = 0 := A.val.property
  rw [htr] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The last fundamental weight takes the value `r` on the terminal test. -/
theorem quaternionicLastFundamental_onEnd :
    specialLinearFundamentalWeight (2*r+1) ℂ kLast
      (pairedSplitCartan (quaternionicEndTest r) quaternionicEndTest_trace) = (r : ℂ) := by
  rw [lastFundamental_eq_negLast]
  have hp : quaternionicPair (r+1) (dLast : D) = Fin.last r := (pair_last_iff dLast).mpr (Or.inr rfl)
  change -((Matrix.diagonal (fun j : D => (quaternionicEndTest r (quaternionicPair (r+1) j) : ℂ))) dLast dLast) = _
  rw [Matrix.diagonal_apply_eq,hp]
  simp [quaternionicEndTest]

/-- At rank at least three, the two ordered tests already force the first fundamental weight. -/
theorem quaternionicOrdinaryHighest_unique (hr : 2 ≤ r) (μ : Module.Dual ℂ T)
    (hDominant : ∀ i : K, ∃ m : ℕ, μ (specialLinearDiagonalCartanBasis (2*r+1) ℂ i) = (m : ℂ))
    (hExtreme : μ (pairedSplitCartan (quaternionicExtremeTest r) quaternionicExtremeTest_trace) = 1)
    (hEnd : (μ (pairedSplitCartan (quaternionicEndTest r) quaternionicEndTest_trace)).re ≤ 1) :
    μ = specialLinearFundamentalWeight (2*r+1) ℂ 0 := by
  classical
  choose m hm using hDominant
  have hμ : μ = ∑ i : K, (m i : ℂ) • specialLinearFundamentalWeight (2*r+1) ℂ i := by
    apply (specialLinearDiagonalCartanBasis (2*r+1) ℂ).ext
    intro i
    simp only [hm,LinearMap.sum_apply,LinearMap.smul_apply,
      specialLinearFundamentalWeight_apply_specialLinearDiagonalCartanBasis,smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp
  have hsum : ∑ i : K, m i * quaternionicExtremeCoefficient i = 1 := by
    rw [hμ,LinearMap.sum_apply] at hExtreme
    simp only [LinearMap.smul_apply,smul_eq_mul,quaternionicFundamental_onExtreme (by omega : 0 < r)] at hExtreme
    exact_mod_cast hExtreme
  have hb (i : K) : m i * quaternionicExtremeCoefficient i ≤ 1 := hsum ▸ Finset.single_le_sum (f := fun i =>
    m i * quaternionicExtremeCoefficient i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hsupport (i : K) (hi : i ≠ 0) (hl : i ≠ kLast) : m i = 0 := by
    have h := hb i
    simp [quaternionicExtremeCoefficient,hi,hl] at h
    omega
  have hLast : m kLast = 0 := by
    by_contra! hn
    have hk : m kLast = 1 := by
      have h := hb kLast
      simp [quaternionicExtremeCoefficient] at h
      omega
    have hm0 (i : K) (hi : i ≠ kLast) : m i = 0 := by
      have hz := Finset.sum_erase_add (s := (Finset.univ : Finset K))
        (f := fun j => m j * quaternionicExtremeCoefficient j) (Finset.mem_univ kLast)
      rw [hsum,hk,quaternionicExtremeCoefficient,if_pos (Or.inr rfl),one_mul] at hz
      have hh : ∑ j ∈ (Finset.univ : Finset K).erase kLast, m j * quaternionicExtremeCoefficient j = 0 := by omega
      have hi₀ := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (m j * quaternionicExtremeCoefficient j))).mp hh i
        (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
      have hp : quaternionicExtremeCoefficient i ≠ 0 := by simp [quaternionicExtremeCoefficient]; split_ifs <;> decide
      exact (mul_eq_zero.mp hi₀).resolve_right hp
    have hμlast : μ = specialLinearFundamentalWeight (2*r+1) ℂ kLast := by
      rw [hμ,Finset.sum_eq_single kLast]
      · rw [hk,Nat.cast_one,one_smul]
      · intro i _ hi; simp [hm0 i hi]
      · simp
    rw [hμlast,quaternionicLastFundamental_onEnd,Complex.natCast_re] at hEnd
    exact (not_lt_of_ge hEnd) (by exact_mod_cast (show 1 < r by omega))
  have hm₀ (i : K) (hi : i ≠ 0) : m i = 0 := by
    by_cases h : i = kLast
    · simpa [h] using hLast
    · exact hsupport i hi h
  have hfirst : m 0 = 1 := by
    rw [Finset.sum_eq_single (0 : K)] at hsum
    · simpa [quaternionicExtremeCoefficient] using hsum
    · intro i _ hi; simp [hm₀ i hi]
    · simp
  rw [hμ,Finset.sum_eq_single (0 : K)]
  · rw [hfirst,Nat.cast_one,one_smul]
  · intro i _ hi; simp [hm₀ i hi]
  · simp

end FiniteMemory.HermitianMatrixCoordinates
