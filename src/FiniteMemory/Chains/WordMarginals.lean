module

public import FiniteMemory.Chains.BlockAffinity

@[expose] public section

open scoped BigOperators

namespace FiniteMemory.Chains

variable {A : Type*} [Fintype A]

/-- The one-point probability distribution on a finite alphabet. -/
noncomputable def Distribution.dirac (a : A) : Distribution A := by
  classical
  exact ⟨fun b => if b = a then 1 else 0, fun b => by split_ifs <;> norm_num, by simp⟩

/-- Consistency under deletion of the last letter identifies all prefix marginals. -/
theorem prefixMarginal_eq_of_consistent (P : ∀ n, Distribution (Word A n))
    (h : ∀ n, dropLast (P (n+1)) = P n) (k : ℕ) (j : Fin (k+1)) :
    prefixMarginal k (P k) j = P j.val := by
  induction k with
  | zero =>
    have hj : j = Fin.last 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    subst j
    exact prefix_last (P 0)
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · exact prefix_last (P (k+1))
    · rw [prefix_castSucc, h]
      exact ih j

/-- Concatenate fixed-length consecutive words from left to right. -/
def joinWords {n L : ℕ} (u : Word A n) (v : Word A L) : Word A (n + L) := Fin.append u v

omit [Fintype A] in
theorem blockWordEquiv_snoc {k L : ℕ} (u : Word (Word A L) k) (v : Word A L) :
    blockWordEquiv A (k+1) L (Fin.snoc u v) =
      joinWords (blockWordEquiv A k L u) v ∘ Fin.cast (Nat.succ_mul k L) := by
  funext i
  let e : Fin (k+1) × Fin L ≃ Fin ((k+1) * L) := finProdFinEquiv
  obtain ⟨⟨b, a⟩, rfl⟩ := e.surjective i
  refine Fin.lastCases ?_ (fun b => ?_) b
  · have he : Fin.cast (Nat.succ_mul k L) (e (Fin.last k, a)) = Fin.natAdd (k*L) a := by
      apply Fin.ext
      simp [e, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    change (Fin.snoc (α := fun _ => Word A L) u v (e.symm (e (Fin.last k, a))).1) (e.symm (e (Fin.last k, a))).2 =
      joinWords (blockWordEquiv A k L u) v (Fin.cast (Nat.succ_mul k L) (e (Fin.last k, a)))
    rw [e.symm_apply_apply, he]
    simp [joinWords]
  · have he : Fin.cast (Nat.succ_mul k L) (e (b.castSucc, a)) =
        Fin.castAdd L (finProdFinEquiv (b, a)) := Fin.ext rfl
    change (Fin.snoc (α := fun _ => Word A L) u v (e.symm (e (b.castSucc, a))).1) (e.symm (e (b.castSucc, a))).2 =
      joinWords (blockWordEquiv A k L u) v (Fin.cast (Nat.succ_mul k L) (e (b.castSucc, a)))
    rw [e.symm_apply_apply, he]
    simp only [Fin.snoc_castSucc, joinWords, Fin.append_left]
    change u b a = u (finProdFinEquiv.symm (finProdFinEquiv (b,a))).1
      (finProdFinEquiv.symm (finProdFinEquiv (b,a))).2
    rw [Equiv.symm_apply_apply]

/-- The prefix marginal is the sum over every completion by a suffix of the specified length. -/
theorem prefixMarginal_apply_sum_suffix {n k : ℕ}
    (P : Distribution (Word A (n+k))) (u : Word A n) :
    prefixMarginal (n+k) P ⟨n, Nat.lt_succ_of_le (Nat.le_add_right n k)⟩ u =
      ∑ v : Word A k, P (joinWords u v) := by
  induction k with
  | zero =>
    change prefixMarginal n P (Fin.last n) u = _
    rw [prefix_last, Finset.univ_unique, Finset.sum_singleton]
    congr 1
    funext i
    exact Fin.append_left _ _ i |>.symm
  | succ k ih =>
    change prefixMarginal (n+k+1) P
      (⟨n, Nat.lt_succ_of_le (Nat.le_add_right n k)⟩ : Fin (n+k+1)).castSucc u = _
    rw [prefix_castSucc, ih]
    let f (v : Word A (k+1)) := P (joinWords u v)
    change (∑ v : Word A k, ∑ a, P (Fin.snoc (joinWords u v) a)) = ∑ v, f v
    rw [sum_snoc f]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg P.mass (Fin.append_snoc u v a).symm

/-- Repeated restriction to a prefix gives the same distribution as direct restriction. -/
theorem prefixMarginal_prefixMarginal {L : ℕ} (P : Distribution (Word A L))
    (j : Fin (L+1)) (i : Fin (j.val+1)) :
    prefixMarginal j.val (prefixMarginal L P j) i =
      prefixMarginal L P ⟨i.val, lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) j.isLt⟩ := by
  induction L with
  | zero =>
    have hj : j = Fin.last 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    subst j
    rw [prefix_last]
    rfl
  | succ L ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j i
    · intro i
      rw [prefix_last]
      rfl
    · intro i
      rw [prefix_castSucc]
      have he := ih (dropLast P) j i
      change _ = prefixMarginal (L+1) P
        (⟨i.val, lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) j.isLt⟩ : Fin (L+1)).castSucc
      rw [prefix_castSucc]
      exact he

/-- A zero gap is feasible with positive mass on the unique prefix of length zero. -/
theorem blockAmplification_nonvacuous :
    ∃ P Q : Distribution (Word Bool (1 * 1)), HasBlockGap
      (P.reindex (blockWordEquiv Bool 1 1)) (Q.reindex (blockWordEquiv Bool 1 1)) 0 :=
  ⟨Distribution.dirac (fun _ => false), Distribution.dirac (fun _ => true),
    fun _ _ _ _ => Distribution.totalVariation_nonneg _ _⟩

end FiniteMemory.Chains
