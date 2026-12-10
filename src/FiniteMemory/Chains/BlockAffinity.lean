module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace FiniteMemory.Chains

/-- A probability distribution on a finite type, with entries and total mass in the reals. -/
structure Distribution (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonnegative : ∀ x, 0 ≤ mass x
  sum_mass : ∑ x, mass x = 1

namespace Distribution

variable {X Y : Type*} [Fintype X] [Fintype Y]

instance : CoeFun (Distribution X) (fun _ => X → ℝ) := ⟨Distribution.mass⟩

noncomputable def totalVariation (P Q : Distribution X) : ℝ :=
  (∑ x, |P x - Q x|) / 2

noncomputable def affinity (P Q : Distribution X) : ℝ :=
  ∑ x, Real.sqrt (P x * Q x)

theorem totalVariation_nonneg (P Q : Distribution X) : 0 ≤ totalVariation P Q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem affinity_nonneg (P Q : Distribution X) : 0 ≤ affinity P Q :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

private theorem affinity_eq_sum_roots (P Q : Distribution X) :
    affinity P Q = ∑ x, Real.sqrt (P x) * Real.sqrt (Q x) := by
  simp only [affinity, Real.sqrt_mul (P.nonnegative _)]

private theorem sum_root_sub_sq (P Q : Distribution X) :
    (∑ x, (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2) = 2 - 2 * affinity P Q := by
  calc
    _ = ∑ x, (P x + Q x - 2 * (Real.sqrt (P x) * Real.sqrt (Q x))) := by
      apply Finset.sum_congr rfl
      intro x _
      nlinarith only [Real.sq_sqrt (P.nonnegative x), Real.sq_sqrt (Q.nonnegative x)]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← affinity_eq_sum_roots, P.sum_mass, Q.sum_mass]
      ring

private theorem sum_root_add_sq (P Q : Distribution X) :
    (∑ x, (Real.sqrt (P x) + Real.sqrt (Q x)) ^ 2) = 2 + 2 * affinity P Q := by
  calc
    _ = ∑ x, (P x + Q x + 2 * (Real.sqrt (P x) * Real.sqrt (Q x))) := by
      apply Finset.sum_congr rfl
      intro x _
      nlinarith only [Real.sq_sqrt (P.nonnegative x), Real.sq_sqrt (Q.nonnegative x)]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← affinity_eq_sum_roots, P.sum_mass, Q.sum_mass]
      ring

private theorem abs_sub_eq_root_factors (P Q : Distribution X) (x : X) :
    |P x - Q x| = |Real.sqrt (P x) - Real.sqrt (Q x)| *
      (Real.sqrt (P x) + Real.sqrt (Q x)) := by
  rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (P x)) (Real.sqrt_nonneg (Q x))),
    ← abs_mul]
  congr 1
  nlinarith only [Real.sq_sqrt (P.nonnegative x), Real.sq_sqrt (Q.nonnegative x)]

theorem one_sub_affinity_le_totalVariation (P Q : Distribution X) :
    1 - affinity P Q ≤ totalVariation P Q := by
  have hs : (∑ x, (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2) ≤ ∑ x, |P x - Q x| := by
    apply Finset.sum_le_sum
    intro x _
    rw [abs_sub_eq_root_factors P Q x, ← sq_abs, pow_two]
    have hleft := Real.sqrt_nonneg (P x)
    have hright := Real.sqrt_nonneg (Q x)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [sum_root_sub_sq] at hs
  unfold totalVariation
  linarith

theorem sq_totalVariation_le_one_sub_sq_affinity (P Q : Distribution X) :
    totalVariation P Q ^ 2 ≤ 1 - affinity P Q ^ 2 := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => |Real.sqrt (P x) - Real.sqrt (Q x)|)
    (fun x => Real.sqrt (P x) + Real.sqrt (Q x))
  simp only [← abs_sub_eq_root_factors P Q, sq_abs, sum_root_sub_sq, sum_root_add_sq] at hs
  unfold totalVariation
  nlinarith only [hs]

/-- Reindexing preserves the numerical entries and their total mass. -/
noncomputable def reindex (P : Distribution X) (e : Y ≃ X) : Distribution Y where
  mass y := P (e y)
  nonnegative y := P.nonnegative (e y)
  sum_mass := (e.sum_comp P.mass).trans P.sum_mass

theorem totalVariation_reindex (P Q : Distribution X) (e : Y ≃ X) :
    totalVariation (P.reindex e) (Q.reindex e) = totalVariation P Q := by
  unfold totalVariation
  congr 1
  exact e.sum_comp (fun x => |P x - Q x|)

end Distribution

abbrev Word (A : Type*) (n : ℕ) := Fin n → A

section Prefix

variable {B : Type*} [Fintype B]

theorem sum_snoc {n : ℕ} (f : Word B (n+1) → ℝ) :
    (∑ w, f w) = ∑ u : Word B n, ∑ a : B, f (Fin.snoc u a) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => B)).sum_comp f, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The prefix distribution obtained by summing out the last letter. -/
noncomputable def dropLast {n : ℕ} (P : Distribution (Word B (n+1))) :
    Distribution (Word B n) where
  mass u := ∑ a, P (Fin.snoc u a)
  nonnegative _u := Finset.sum_nonneg fun _ _ => P.nonnegative _
  sum_mass := (sum_snoc P.mass).symm.trans P.sum_mass

/-- The marginal on the first `j` letters, summing out all later letters. -/
noncomputable def prefixMarginal : (k : ℕ) → Distribution (Word B k) →
    (j : Fin (k+1)) → Distribution (Word B j.val)
  | 0, P, j => (Fin.eq_zero j).symm ▸ P
  | k+1, P, j => Fin.lastCases P (fun j' => prefixMarginal k (dropLast P) j') j

@[simp] theorem prefix_last {k : ℕ} (P : Distribution (Word B k)) :
    prefixMarginal k P (Fin.last k) = P := by
  cases k <;> simp [prefixMarginal]

@[simp] theorem prefix_castSucc {k : ℕ} (P : Distribution (Word B (k+1)))
    (j : Fin (k+1)) :
    prefixMarginal (k+1) P j.castSucc = prefixMarginal k (dropLast P) j := by
  simp [prefixMarginal]

private theorem prefix_castSucc_succ {k : ℕ} (P : Distribution (Word B (k+1)))
    (j : Fin k) :
    prefixMarginal (k+1) P j.castSucc.succ = prefixMarginal k (dropLast P) j.succ :=
  prefix_castSucc P j.succ

private theorem prefix_last_succ {k : ℕ} (P : Distribution (Word B (k+1))) :
    prefixMarginal (k+1) P (Fin.last k).succ = P :=
  prefix_last P

theorem dropLast_prefix_succ {k : ℕ} (P : Distribution (Word B k)) (j : Fin k) :
    dropLast (prefixMarginal k P j.succ) = prefixMarginal k P j.castSucc := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [prefix_last_succ, prefix_castSucc, prefix_last]
    · rw [prefix_castSucc_succ, prefix_castSucc]
      exact ih (dropLast P) j

theorem totalVariation_dropLast_le {n : ℕ} (P Q : Distribution (Word B (n+1))) :
    (dropLast P).totalVariation (dropLast Q) ≤ P.totalVariation Q := by
  unfold Distribution.totalVariation
  rw [sum_snoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro u _
  change |(∑ a, P (Fin.snoc u a)) - (∑ a, Q (Fin.snoc u a))| ≤ _
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs ..

/-- Taking a prefix marginal cannot increase total variation. -/
theorem totalVariation_prefix_le {k : ℕ} (P Q : Distribution (Word B k)) (j : Fin (k+1)) :
    (prefixMarginal k P j).totalVariation (prefixMarginal k Q j) ≤ P.totalVariation Q := by
  induction k with
  | zero =>
    have hj : j = Fin.last 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    subst j
    rw [prefix_last, prefix_last]
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [prefix_last, le_refl]
    · rw [prefix_castSucc, prefix_castSucc]
      exact (ih (dropLast P) (dropLast Q) j).trans (totalVariation_dropLast_le P Q)

/-- The distribution of the next letter given a prefix of positive mass. -/
noncomputable def nextGiven {n : ℕ} (P : Distribution (Word B (n+1))) (u : Word B n)
    (hu : 0 < dropLast P u) : Distribution B where
  mass a := P (Fin.snoc u a) / dropLast P u
  nonnegative a := div_nonneg (P.nonnegative _) hu.le
  sum_mass := by
    simp only [← Finset.sum_div]
    exact div_self hu.ne'

private theorem affinity_snoc_le {n : ℕ} (P Q : Distribution (Word B (n+1))) (c : ℝ)
    (h : ∀ (u : Word B n) (hp : 0 < dropLast P u) (hq : 0 < dropLast Q u),
      Distribution.affinity (nextGiven P u hp) (nextGiven Q u hq) ≤ c) :
    Distribution.affinity P Q ≤ c * Distribution.affinity (dropLast P) (dropLast Q) := by
  unfold Distribution.affinity
  rw [sum_snoc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  by_cases hp : 0 < dropLast P u
  · by_cases hq : 0 < dropLast Q u
    · have hf (a : B) :
          P (Fin.snoc u a) = dropLast P u * nextGiven P u hp a := by
        exact (mul_div_cancel₀ _ hp.ne').symm
      have hg (a : B) :
          Q (Fin.snoc u a) = dropLast Q u * nextGiven Q u hq a := by
        exact (mul_div_cancel₀ _ hq.ne').symm
      calc
        _ = Real.sqrt (dropLast P u * dropLast Q u) *
            Distribution.affinity (nextGiven P u hp) (nextGiven Q u hq) := by
          unfold Distribution.affinity
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          calc
            _ = Real.sqrt ((dropLast P u * dropLast Q u) *
                (nextGiven P u hp a * nextGiven Q u hq a)) := by
              congr 1
              rw [hf a, hg a]
              ring
            _ = _ := Real.sqrt_mul (mul_nonneg hp.le hq.le) _
        _ ≤ _ := by
          rw [mul_comm c]
          exact mul_le_mul_of_nonneg_left (h u hp hq) (Real.sqrt_nonneg _)
    · have hq0 : dropLast Q u = 0 := le_antisymm (le_of_not_gt hq) ((dropLast Q).nonnegative u)
      have hz (a : B) : Q (Fin.snoc u a) = 0 := by
        refine le_antisymm (?_ : Q (Fin.snoc u a) ≤ 0) (Q.nonnegative _)
        calc
          _ ≤ ∑ b : B, Q (Fin.snoc u b) := Finset.single_le_sum (fun _ _ => Q.nonnegative _) (Finset.mem_univ a)
          _ = 0 := hq0
      simp [hq0, hz]
  · have hp0 : dropLast P u = 0 := le_antisymm (le_of_not_gt hp) ((dropLast P).nonnegative u)
    have hz (a : B) : P (Fin.snoc u a) = 0 := by
      refine le_antisymm (?_ : P (Fin.snoc u a) ≤ 0) (P.nonnegative _)
      calc
        _ ≤ ∑ b : B, P (Fin.snoc u b) := Finset.single_le_sum (fun _ _ => P.nonnegative _) (Finset.mem_univ a)
        _ = 0 := hp0
    simp [hp0, hz]

/-- Every jointly positive prefix has a conditional next-block gap of at least `δ`. -/
def HasBlockGap {k : ℕ} (P Q : Distribution (Word B k)) (δ : ℝ) : Prop :=
  ∀ (j : Fin k) (u : Word B j.val)
    (hp : 0 < dropLast (prefixMarginal k P j.succ) u)
    (hq : 0 < dropLast (prefixMarginal k Q j.succ) u),
    δ ≤ Distribution.totalVariation (nextGiven (prefixMarginal k P j.succ) u hp)
      (nextGiven (prefixMarginal k Q j.succ) u hq)

private theorem affinity_le_sqrt_of_gap {X : Type*} [Fintype X]
    (P Q : Distribution X) {δ : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ P.totalVariation Q) :
    P.affinity Q ≤ Real.sqrt (1 - δ^2) := by
  have ht := Distribution.sq_totalVariation_le_one_sub_sq_affinity P Q
  have hs : δ^2 ≤ P.totalVariation Q ^ 2 :=
    pow_le_pow_left₀ hδ h _
  have hr : 0 ≤ 1 - δ^2 := by
    nlinarith only [ht, hs, sq_nonneg (P.affinity Q)]
  nlinarith only [ht, hs, Real.sq_sqrt hr, P.affinity_nonneg Q, Real.sqrt_nonneg (1 - δ^2)]

private theorem affinity_le_block_power {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ {k : ℕ} (P Q : Distribution (Word B k)), HasBlockGap P Q δ →
      P.affinity Q ≤ Real.sqrt (1 - δ^2) ^ k := by
  intro k
  induction k with
  | zero =>
    intro P Q _
    have hp : P.mass default = 1 := by simpa [Finset.univ_unique] using P.sum_mass
    have hq : Q.mass default = 1 := by simpa [Finset.univ_unique] using Q.sum_mass
    simp [Distribution.affinity, Finset.univ_unique, hp, hq]
  | succ k ih =>
    intro P Q h
    have hprev : HasBlockGap (dropLast P) (dropLast Q) δ := by
      intro j u hp hq
      have hj := h j.castSucc
      simp only [prefix_castSucc_succ] at hj
      exact hj u hp hq
    have hlast := h (Fin.last k)
    simp only [prefix_last_succ] at hlast
    calc
      P.affinity Q ≤ Real.sqrt (1 - δ^2) * (dropLast P).affinity (dropLast Q) :=
        affinity_snoc_le P Q _ (fun u hp hq => affinity_le_sqrt_of_gap _ _ hδ (hlast u hp hq))
      _ ≤ Real.sqrt (1 - δ^2) ^ (k+1) := by
        rw [pow_succ' (Real.sqrt (1 - δ^2)) k]
        exact mul_le_mul_of_nonneg_left (ih _ _ hprev) (Real.sqrt_nonneg _)

/-- Iterated prefix conditioning on a finite block alphabet gives the full TV bound. -/
theorem blockTotalVariation {k : ℕ} (P Q : Distribution (Word B k))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : HasBlockGap P Q δ) :
    1 - (1 - δ^2) ^ ((k : ℝ) / 2) ≤ P.totalVariation Q := by
  have hbase : 0 ≤ 1 - δ^2 := by nlinarith only [hδ0, hδ1, mul_nonneg hδ0 (sub_nonneg.mpr hδ1)]
  calc
    1 - (1 - δ^2) ^ ((k : ℝ) / 2) = 1 - Real.sqrt (1 - δ^2) ^ k := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 - δ^2) ^ (1 / 2 : ℝ)) k,
        ← Real.rpow_mul hbase]
      congr 2
      ring
    _ ≤ 1 - P.affinity Q := sub_le_sub_left (affinity_le_block_power hδ0 P Q h) _
    _ ≤ _ := Distribution.one_sub_affinity_le_totalVariation P Q

/-- Consecutive blocks of size `L` in a word of length `k * L`. -/
def blockWordEquiv (A : Type*) (k L : ℕ) : Word (Word A L) k ≃ Word A (k * L) where
  toFun w i := w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun w b a := w (finProdFinEquiv (b, a))
  left_inv w := by
    funext b a
    simp
  right_inv w := by
    funext i
    exact congrArg w (Equiv.apply_symm_apply finProdFinEquiv i)

/-- The prefix marginal sums out every later block. The conditional function divides the joint
entry by the prefix mass. -/
theorem blockAmplification {A : Type*} [Fintype A] {k L : ℕ} (_hk : 1 ≤ k) (_hL : 1 ≤ L)
    (P Q : Distribution (Word A (k * L))) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : HasBlockGap (P.reindex (blockWordEquiv A k L)) (Q.reindex (blockWordEquiv A k L)) δ) :
    1 - (1 - δ^2) ^ ((k : ℝ) / 2) ≤ P.totalVariation Q := by
  simpa only [Distribution.totalVariation_reindex] using blockTotalVariation _ _ hδ0 hδ1 h

end Prefix
end FiniteMemory.Chains
