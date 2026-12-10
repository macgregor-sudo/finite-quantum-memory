module

public import FiniteMemory.Chains.Forward

@[expose] public section

open scoped BigOperators

namespace FiniteMemory.Noise

open Chains

variable {A B R : Type*} {L : ℕ}

/-- Sum over chronological words by splitting off the last letter. -/
theorem sum_words_snoc [Fintype A] {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Word A (n + 1) → M) :
    (∑ w, f w) = ∑ u : Word A n, ∑ a : A, f (Fin.snoc u a) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => A)).sum_comp f, Fintype.sum_prod_type]
  exact Finset.sum_comm

section Run

variable [CommSemiring R] {V : Fin (L + 1) → Type*}
    [(t : Fin (L + 1)) → AddCommMonoid (V t)]
    [(t : Fin (L + 1)) → Module R (V t)]

/-- Apply a sequence of linear letters at the first n sites. -/
def runLinearWord (start : V 0) (site : (t : Fin L) → A → (V t.castSucc →ₗ[R] V t.succ)) :
    (n : ℕ) → (hn : n ≤ L) → Word A n → V ⟨n, Nat.lt_succ_of_le hn⟩
  | 0, _, _ => start
  | n+1, hn, w => site ⟨n, Nat.lt_of_succ_le hn⟩ (w (Fin.last n))
      (runLinearWord start site n (Nat.le_of_succ_le hn) (Fin.init w))

theorem runLinearWord_eq_runSites (start : V 0)
    (site : (t : Fin L) → A → (V t.castSucc →ₗ[R] V t.succ))
    (w : Word A L) (n : ℕ) (hn : n ≤ L) :
    runLinearWord start site n hn (w ∘ Fin.castLE hn) =
      runSites (V := V) start (fun t => site t (w t)) n hn := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let t : Fin L := ⟨n, Nat.lt_of_succ_le hn⟩
    change site t (w t)
      (runLinearWord start site n (Nat.le_of_succ_le hn) (w ∘ Fin.castLE (Nat.le_of_succ_le hn))) =
      site t (w t) (runSites (V := V) start (fun t => site t (w t)) n (Nat.le_of_succ_le hn))
    rw [ih]

/-- Mixing letters independently at each site expands into the weighted sum over input words. -/
theorem runLinearWord_mix [Fintype A] (start : V 0)
    (site : (t : Fin L) → A → (V t.castSucc →ₗ[R] V t.succ)) (K : Fin L → A → B → R)
    (n : ℕ) (hn : n ≤ L) (w : Word B n) :
    runLinearWord start (fun t b => ∑ a, K t a b • site t a) n hn w =
      ∑ v : Word A n, (∏ j : Fin n, K (Fin.castLE hn j) (v j) (w j)) •
        runLinearWord start site n hn v := by
  induction n with
  | zero =>
    simp only [runLinearWord, Fin.prod_univ_zero]
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact (one_smul R start).symm
  | succ n ih =>
    let t : Fin L := ⟨n, Nat.lt_of_succ_le hn⟩
    let hn' : n ≤ L := Nat.le_of_succ_le hn
    change (∑ a, K t a (w (Fin.last n)) • site t a)
      (runLinearWord start (fun t b => ∑ a, K t a b • site t a) n hn' (Fin.init w)) = _
    rw [ih hn' (Fin.init w), sum_words_snoc]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro a _
    rw [Fin.prod_univ_castSucc, mul_comm (K t a (w (Fin.last n)))]
    simp only [runLinearWord, Fin.snoc_last, Fin.init_snoc, Fin.snoc_castSucc]
    rfl

end Run

end FiniteMemory.Noise
