module

public import FiniteMemory.Twelve.Cuts.Lift

/-!
Step 9 of the proof of Theorem 6.9 (Hankel blocks): `cuts_of_lowerBound`, Theorem 6.9(2) from the lower
bound of Theorem 6.9(1).

Every Hankel block has a psd factorization of size twelve (`FiniteMemoryTargets.record_cut`).
The rows of a block are indexed by the prefix (the past word), its columns by the suffix (the future
word). Conversely, psd factorizations pass to Hankel blocks with shorter word lengths (sum the
first letter of the prefix out by stationarity, the last letter of the suffix by normalization), and
if every square Hankel block had one of size `d` the Albert cone would have a complex psd lift of
size `d` (`CutsAux.lift_of_cuts`). So each `d < 12` fails at some square Hankel block, hence at
every Hankel block with longer prefixes and suffixes.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.CutsAux

open FiniteMemoryTargets Matrix
open scoped ComplexOrder

theorem hasPSD_pred_left (s t d : ℕ) (h : HasPSDFactorization (cutTable (s + 1) t) d) :
    HasPSDFactorization (cutTable s t) d := by
  obtain ⟨Q, R, hQ, hR, hQR⟩ := h
  refine ⟨fun u => ∑ a, Q (Fin.cons a u), R, fun u => Matrix.posSemidef_sum _ fun a _ => hQ _,
    hR, fun u v => ?_⟩
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  simp only [hQR, cutTable, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.cons_append]
  exact (record_probabilities.2 _).2.2.2

theorem hasPSD_pred_right (s t d : ℕ) (h : HasPSDFactorization (cutTable s (t + 1)) d) :
    HasPSDFactorization (cutTable s t) d := by
  obtain ⟨Q, R, hQ, hR, hQR⟩ := h
  refine ⟨Q, fun v => ∑ a, R (Fin.snoc v a), hQ, fun v => Matrix.posSemidef_sum _ fun a _ => hR _,
    fun u v => ?_⟩
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  simp only [hQR, cutTable, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
    List.concat_eq_append, ← List.append_assoc]
  exact (record_probabilities.2 _).2.2.1

theorem hasPSD_mono (d : ℕ) {s t s' t' : ℕ} (hs : s' ≤ s) (ht : t' ≤ t)
    (h : HasPSDFactorization (cutTable s t) d) : HasPSDFactorization (cutTable s' t') d := by
  have h1 : ∀ k, HasPSDFactorization (cutTable (s' + k) t) d →
      HasPSDFactorization (cutTable s' t) d := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih => exact fun hk => ih (hasPSD_pred_left _ _ _ hk)
  have h2 : ∀ k, HasPSDFactorization (cutTable s' (t' + k)) d →
      HasPSDFactorization (cutTable s' t') d := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih => exact fun hk => ih (hasPSD_pred_right _ _ _ hk)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact h2 l (h1 k h)

theorem hasPSD_twelve (s t : ℕ) : HasPSDFactorization (cutTable s t) 12 := by
  obtain ⟨Q, R, hQ, hR, h⟩ := record_cut s t
  exact ⟨Q, R, hQ, hR, fun u v => by rw [h]; rfl⟩

end FiniteMemory.Twelve.CutsAux

namespace FiniteMemory.Twelve

open CutsAux

/-- Step 9: the lower bound for lifts gives complex psd rank exactly twelve on all
Hankel blocks with sufficiently long prefixes and suffixes. -/
theorem cuts_of_lowerBound : LowerBoundStatement → TwelveCutStatement := by
  intro hlow
  have hN : ∀ d : Fin 12, ∃ N, ¬ HasPSDFactorization (cutTable N N) (d : ℕ) := by
    intro d
    by_contra hcon
    push Not at hcon
    have := hlow d (lift_of_cuts d hcon)
    omega
  choose N hN using hN
  refine ⟨∑ d, N d, fun s t hs ht => ⟨hasPSD_twelve s t, fun d hd => ?_⟩⟩
  by_contra hlt
  push Not at hlt
  have hle : N ⟨d, hlt⟩ ≤ ∑ d, N d :=
    Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  exact hN ⟨d, hlt⟩ (hasPSD_mono d (hle.trans hs) (hle.trans ht) hd)

end FiniteMemory.Twelve
