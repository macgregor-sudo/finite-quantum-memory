module

public import FiniteMemory.Chains.TV

@[expose] public section

open scoped BigOperators

namespace FiniteMemory.Chains

variable {A : Type*} [Fintype A]

theorem prefixMarginal_apply_sum_suffix_cast {N r k : ℕ} (h : N = r + k)
    (P : Distribution (Word A N)) (u : Word A r) :
    prefixMarginal N P ⟨r, Nat.lt_succ_of_le (h.symm ▸ Nat.le_add_right r k)⟩ u =
      ∑ v : Word A k, P (joinWords u v ∘ Fin.cast h) := by
  subst N
  simpa only [Fin.cast_refl, Function.comp_id] using prefixMarginal_apply_sum_suffix P u

theorem dropLast_grouped {b k : ℕ} (P : Distribution (Word A ((b+1)*k))) :
    dropLast (P.reindex (blockWordEquiv A (b+1) k)) =
      (prefixMarginal ((b+1)*k) P
        ⟨b*k, Nat.lt_succ_of_le (Nat.mul_le_mul_right k (Nat.le_succ b))⟩).reindex
          (blockWordEquiv A b k) := by
  apply Distribution.ext_mass
  funext u
  change (∑ v : Word A k, P (blockWordEquiv A (b+1) k (Fin.snoc u v))) =
    prefixMarginal ((b+1)*k) P ⟨b*k, Nat.lt_succ_of_le (Nat.mul_le_mul_right k (Nat.le_succ b))⟩
      (blockWordEquiv A b k u)
  simp_rw [blockWordEquiv_snoc]
  exact (prefixMarginal_apply_sum_suffix_cast (Nat.succ_mul b k) P _).symm

theorem groupedPrefix_eq {L : ℕ} (P : Distribution (Word A L)) (k b : ℕ) (hb : b*k ≤ L)
    (j : Fin (b+1)) :
    prefixMarginal b
      ((prefixMarginal L P ⟨b*k, Nat.lt_succ_of_le hb⟩).reindex (blockWordEquiv A b k)) j =
      (prefixMarginal L P
        ⟨j.val*k, Nat.lt_succ_of_le ((Nat.mul_le_mul_right k (Nat.le_of_lt_succ j.isLt)).trans hb)⟩).reindex
          (blockWordEquiv A j.val k) := by
  induction b with
  | zero =>
    have hj : j = Fin.last 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    subst j
    rw [prefix_last]
    rfl
  | succ b ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [prefix_last]
      rfl
    · rw [prefix_castSucc, dropLast_grouped]
      let jb : Fin (L+1) := ⟨(b+1)*k, Nat.lt_succ_of_le hb⟩
      let ib : Fin (jb.val+1) := ⟨b*k, Nat.lt_succ_of_le (Nat.mul_le_mul_right k (Nat.le_succ b))⟩
      have he := prefixMarginal_prefixMarginal P jb ib
      change prefixMarginal b ((prefixMarginal jb.val (prefixMarginal L P jb) ib).reindex
          (blockWordEquiv A b k)) j = _
      rw [he]
      exact ih ((Nat.mul_le_mul_right k (Nat.le_succ b)).trans hb) j

theorem wholeBlocks_prefix_eq {L : ℕ} (P : Distribution (Word A L)) (k : ℕ)
    (j : Fin (L/k+1)) :
    prefixMarginal (L/k) (wholeBlocks P k) j =
      (prefixMarginal L P ⟨j.val*k, Nat.lt_succ_of_le ((Nat.mul_le_mul_right k
        (Nat.le_of_lt_succ j.isLt)).trans (Nat.div_mul_le_self L k))⟩).reindex
          (blockWordEquiv A j.val k) :=
  groupedPrefix_eq P k (L/k) (Nat.div_mul_le_self L k) j

end FiniteMemory.Chains
