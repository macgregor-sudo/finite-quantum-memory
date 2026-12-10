module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! A real weight bounded by the largest coordinate on the traceless diagonal
is either zero or a coordinate weight when all coordinate differences are
integral and lie between minus one and one. -/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace FiniteMemory.Jordan

theorem coordinateWeights_nonnegative {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hsum : ∑ i, w i = 1)
    (hbound : ∀ (a : Fin n → ℝ) (m : ℝ), (∑ i, a i) = 0 →
      (∀ i, a i ≤ m) → ∑ i, w i * a i ≤ m) (i : Fin n) : 0 ≤ w i := by
  let a (j : Fin n) : ℝ := 1 - if j = i then (n : ℝ) else 0
  have ha : ∑ j, a j = 0 := by
    simp [a, Finset.sum_sub_distrib]
  have ha1 (j) : a j ≤ 1 := by
    by_cases hj : j = i <;> simp [a, hj]
  have hb := hbound a 1 ha ha1
  have hdot : ∑ j, w j * a j = 1 - w i * n := by
    simp [a, mul_sub, mul_ite, Finset.sum_sub_distrib, hsum]
  rw [hdot] at hb
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  by_contra! hw
  have hprod := mul_neg_of_neg_of_pos hw hn'
  linarith

/-- A probability vector with integral pair differences has equal entries
or is a single vertex of the simplex. -/
theorem coordinateWeights_eq_or_vertex {n : ℕ} (w : Fin n → ℝ)
    (hsum : ∑ i, w i = 1)
    (hnonneg : ∀ i, 0 ≤ w i)
    (hpair : ∀ i j, w i - w j = -1 ∨ w i - w j = 0 ∨ w i - w j = 1) :
    (∀ i j, w i = w j) ∨ ∃ j, ∀ i, w i = if i = j then 1 else 0 := by
  have hle (i : Fin n) : w i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  by_cases heq : ∀ i j, w i = w j
  · exact Or.inl heq
  · right
    push Not at heq
    obtain ⟨i, j, hij⟩ := heq
    have hone : ∃ k, w k = 1 := by
      rcases hpair i j with h | h | h
      · exact ⟨j, by linarith [hnonneg i, hle j]⟩
      · exact (hij (sub_eq_zero.mp h)).elim
      · exact ⟨i, by linarith [hnonneg j, hle i]⟩
    obtain ⟨k, hk⟩ := hone
    have hz (l : Fin n) (hlk : l ≠ k) : w l = 0 := by
      have hsum' := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) w (Finset.mem_univ k)
      rw [hsum, hk] at hsum'
      have hle' := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ.erase k) => hnonneg j)
        (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩)
      linarith [hnonneg l]
    refine ⟨k, fun i => ?_⟩
    by_cases hi : i = k
    · subst i
      simp [hk]
    · simp [hi, hz i hi]

/-- The surviving characters under the half-weight bound. -/
theorem diagonal_weight_cases {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hsum : ∑ i, w i = 1)
    (hbound : ∀ (a : Fin n → ℝ) (m : ℝ), (∑ i, a i) = 0 →
      (∀ i, a i ≤ m) → ∑ i, w i * a i ≤ m)
    (hpair : ∀ i j, w i - w j = -1 ∨ w i - w j = 0 ∨ w i - w j = 1) :
    (∀ a : Fin n → ℝ, (∑ i, a i) = 0 → ∑ i, w i * a i = 0) ∨
      ∃ j, ∀ a : Fin n → ℝ, (∑ i, a i) = 0 → ∑ i, w i * a i = a j := by
  rcases coordinateWeights_eq_or_vertex w hsum
    (coordinateWeights_nonnegative hn w hsum hbound) hpair with heq | ⟨k, hk⟩
  · left
    intro a ha
    let i : Fin n := ⟨0, hn⟩
    calc
      ∑ j, w j * a j = ∑ j, w i * a j := Finset.sum_congr rfl fun j _ => by rw [heq j i]
      _ = 0 := by rw [← Finset.mul_sum, ha, mul_zero]
  · right
    refine ⟨k, fun a _ => ?_⟩
    simp_rw [hk, ite_mul, one_mul, zero_mul]
    simp

end FiniteMemory.Jordan
