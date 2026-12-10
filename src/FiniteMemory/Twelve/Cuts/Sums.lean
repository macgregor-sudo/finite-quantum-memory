module

public import FiniteMemory.Twelve.Defs
public import FiniteMemoryTargets.RecordBridge

/-!
Step 9 of the proof of Theorem 6.9 (Hankel blocks), part 1: sums over prefixes and suffixes of a fixed
length, and the identities of the nine-letter process they satisfy (stationarity and normalization).
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.CutsAux

open FiniteMemoryTargets

/-- `preSum k F x = ∑_{|w| = k} F (w ++ x)`. -/
def preSum {M : Type*} [AddCommMonoid M] : ℕ → (List Letter → M) → List Letter → M
  | 0, F, x => F x
  | k + 1, F, x => ∑ a, preSum k F (a :: x)

/-- `sufSum k F x = ∑_{|w| = k} F (x ++ w)`. -/
def sufSum {M : Type*} [AddCommMonoid M] : ℕ → (List Letter → M) → List Letter → M
  | 0, F, x => F x
  | k + 1, F, x => ∑ a, sufSum k F (x ++ [a])

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

@[simp] theorem preSum_zero (F : List Letter → M) (x : List Letter) : preSum 0 F x = F x := rfl
theorem preSum_succ (k : ℕ) (F : List Letter → M) (x : List Letter) :
    preSum (k + 1) F x = ∑ a, preSum k F (a :: x) := rfl
@[simp] theorem sufSum_zero (F : List Letter → M) (x : List Letter) : sufSum 0 F x = F x := rfl
theorem sufSum_succ (k : ℕ) (F : List Letter → M) (x : List Letter) :
    sufSum (k + 1) F x = ∑ a, sufSum k F (x ++ [a]) := rfl

theorem map_preSum (φ : M →+ N) (k : ℕ) (F : List Letter → M) (x : List Letter) :
    φ (preSum k F x) = preSum k (fun y => φ (F y)) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [preSum_succ, map_sum, ih]

theorem map_sufSum (φ : M →+ N) (k : ℕ) (F : List Letter → M) (x : List Letter) :
    φ (sufSum k F x) = sufSum k (fun y => φ (F y)) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [sufSum_succ, map_sum, ih]

theorem preSum_congr (k : ℕ) {F G : List Letter → M} (x : List Letter)
    (h : ∀ y, y.length = k + x.length → F y = G y) : preSum k F x = preSum k G x := by
  induction k generalizing x with
  | zero => exact h x (by simp)
  | succ k ih =>
    simp only [preSum_succ]
    refine Finset.sum_congr rfl fun a _ => ih _ fun y hy => h y ?_
    rw [hy, List.length_cons]; omega

theorem sufSum_congr (k : ℕ) {F G : List Letter → M} (x : List Letter)
    (h : ∀ y, y.length = k + x.length → F y = G y) : sufSum k F x = sufSum k G x := by
  induction k generalizing x with
  | zero => exact h x (by simp)
  | succ k ih =>
    simp only [sufSum_succ]
    refine Finset.sum_congr rfl fun a _ => ih _ fun y hy => h y ?_
    rw [hy, List.length_append, List.length_singleton]; omega

theorem preSum_add (k : ℕ) (F G : List Letter → M) (x : List Letter) :
    preSum k (fun y => F y + G y) x = preSum k F x + preSum k G x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [preSum_succ, ih, Finset.sum_add_distrib]

theorem preSum_mul (k : ℕ) (c : ℝ) (F : List Letter → ℝ) (x : List Letter) :
    preSum k (fun y => c * F y) x = c * preSum k F x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [preSum_succ, ih, Finset.mul_sum]

theorem preSum_nonneg (k : ℕ) {F : List Letter → ℝ} (hF : ∀ y, 0 ≤ F y) (x : List Letter) :
    0 ≤ preSum k F x := by
  induction k generalizing x with
  | zero => exact hF x
  | succ k ih => exact Finset.sum_nonneg fun a _ => ih _

theorem sufSum_nonneg (k : ℕ) {F : List Letter → ℝ} (hF : ∀ y, 0 ≤ F y) (x : List Letter) :
    0 ≤ sufSum k F x := by
  induction k generalizing x with
  | zero => exact hF x
  | succ k ih => exact Finset.sum_nonneg fun a _ => ih _

theorem card_letter : Fintype.card Letter = 9 := by simp [Letter]

theorem preSum_le (k : ℕ) {F : List Letter → ℝ} {B : ℝ} (hF : ∀ y, F y ≤ B) (x : List Letter) :
    preSum k F x ≤ 9 ^ k * B := by
  induction k generalizing x with
  | zero => simpa using hF x
  | succ k ih =>
    rw [preSum_succ]
    calc ∑ a, preSum k F (a :: x) ≤ ∑ _a : Letter, 9 ^ k * B :=
          Finset.sum_le_sum fun a _ => ih _
      _ = 9 ^ (k + 1) * B := by
          rw [Finset.sum_const, Finset.card_univ, card_letter, nsmul_eq_mul, pow_succ]
          push_cast; ring

/-- A suffix sum is at most the full sum over words of the total length. -/
theorem sufSum_le_total (k : ℕ) {F : List Letter → ℝ} (hF : ∀ y, 0 ≤ F y) (v : List Letter) :
    sufSum k F v ≤ sufSum (v.length + k) F [] := by
  have key : ∀ (w x : List Letter), sufSum k F (x ++ w) ≤ sufSum (w.length + k) F x := by
    intro w
    induction w with
    | nil => intro x; simp
    | cons a w ih =>
      intro x
      have he : (a :: w).length + k = (w.length + k) + 1 := by simp; omega
      rw [he, sufSum_succ]
      calc sufSum k F (x ++ a :: w) = sufSum k F ((x ++ [a]) ++ w) := by simp
        _ ≤ sufSum (w.length + k) F (x ++ [a]) := ih _
        _ ≤ ∑ b, sufSum (w.length + k) F (x ++ [b]) :=
          Finset.single_le_sum (f := fun b => sufSum (w.length + k) F (x ++ [b]))
            (fun b _ => sufSum_nonneg _ hF _) (Finset.mem_univ a)
  simpa using key v []

/-- Stationarity: summing the process over prefixes. -/
theorem preSum_record (k : ℕ) (z x : List Letter) :
    preSum k (fun y => record (y ++ z)) x = record (x ++ z) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [preSum_succ]
    simp only [ih, List.cons_append]
    exact ((record_probabilities.2 (x ++ z)).2.2.2)

/-- Normalization: summing the process over suffixes. -/
theorem sufSum_record (k : ℕ) (z x : List Letter) :
    sufSum k (fun y => record (z ++ y)) x = record (z ++ x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [sufSum_succ]
    simp only [ih, ← List.append_assoc]
    exact ((record_probabilities.2 (z ++ x)).2.2.1)

theorem record_nonneg (w : List Letter) : 0 ≤ record w := (record_probabilities.2 w).1

theorem record_le_one (w : List Letter) : record w ≤ 1 := by
  induction w with
  | nil => exact record_probabilities.1.le
  | cons a w ih =>
    have h := (record_probabilities.2 w).2.2.2
    have hle : record (a :: w) ≤ ∑ b, record (b :: w) :=
      Finset.single_le_sum (f := fun b => record (b :: w)) (fun b _ => record_nonneg _)
        (Finset.mem_univ a)
    linarith

end FiniteMemory.Twelve.CutsAux
