module

public import FiniteMemory.Chains.Defs

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains.PositiveEndChain

variable {A : Type*} {L : ℕ} {D : Bonds L}

def forward (C : PositiveEndChain A D) :
    (n : ℕ) → (hn : n ≤ L) → Word A n → Square (D.dim ⟨n, Nat.lt_succ_of_le hn⟩)
  | 0, _, _ => C.start
  | n+1, hn, w => C.site ⟨n, Nat.lt_of_succ_le hn⟩ (w (Fin.last n))
      (forward C n (Nat.le_of_succ_le hn) (Fin.init w))

theorem forward_snoc (C : PositiveEndChain A D) {n : ℕ} (hn : n+1 ≤ L)
    (u : Word A n) (a : A) :
    C.forward (n+1) hn (Fin.snoc u a) =
      C.site ⟨n, Nat.lt_of_succ_le hn⟩ a (C.forward n (Nat.le_of_succ_le hn) u) := by
  simp [forward]

theorem forward_eq_reached (C : PositiveEndChain A D) (w : Word A L)
    (n : ℕ) (hn : n ≤ L) :
    C.forward n hn (w ∘ Fin.castLE hn) = C.reached w n hn := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let t : Fin L := ⟨n, Nat.lt_of_succ_le hn⟩
    change C.site t (w t) (C.forward n (Nat.le_of_succ_le hn)
        (w ∘ Fin.castLE (Nat.le_of_succ_le hn))) = C.site t (w t)
          (C.reached w n (Nat.le_of_succ_le hn))
    rw [ih]

theorem forward_positive (C : PositiveEndChain A D) (n : ℕ) (hn : n ≤ L)
    (u : Word A n) : (C.forward n hn u).PosSemidef := by
  induction n with
  | zero => exact C.start_positive
  | succ n ih => exact (C.site _ _).positive (ih _ (Fin.init u))

private theorem sum_snoc [Fintype A] {T : Type*} [AddCommMonoid T] {n : ℕ}
    (f : Word A (n+1) → T) :
    (∑ w, f w) = ∑ u : Word A n, ∑ a : A, f (Fin.snoc u a) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => A)).sum_comp f, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem forward_sum_trace [Fintype A] (C : PositiveEndChain A D) (hC : C.IsNormalized)
    (n : ℕ) (hn : n ≤ L) :
    (∑ w, Matrix.trace (C.forward n hn w)) = 1 := by
  induction n with
  | zero =>
    rw [Finset.univ_unique, Finset.sum_singleton]
    change Matrix.trace C.start = 1
    exact hC.1
  | succ n ih =>
    rw [sum_snoc]
    simp_rw [C.forward_snoc hn, hC.2.2]
    exact ih _

/-- The joint distribution at a chosen initial segment of a normalized sequence. -/
noncomputable def prefixDistribution [Fintype A] (C : PositiveEndChain A D) (hC : C.IsNormalized)
    (n : ℕ) (hn : n ≤ L) : Distribution (Word A n) where
  mass w := (Matrix.trace (C.forward n hn w)).re
  nonnegative w := (Complex.nonneg_iff.mp (C.forward_positive n hn w).trace_nonneg).1
  sum_mass := by
    change (∑ w, Complex.reCLM (Matrix.trace (C.forward n hn w))) = 1
    rw [← map_sum, C.forward_sum_trace hC]
    rfl

theorem weight_eq_prefixDistribution [Fintype A] (C : PositiveEndChain A D) (hC : C.IsNormalized)
    (w : Word A L) : C.weight w = C.prefixDistribution hC L le_rfl w := by
  unfold weight prefixDistribution
  rw [hC.2.1, one_mul, reachedLast]
  congr 2
  have hw : w ∘ Fin.castLE (show L ≤ L from le_rfl) = w := by
    funext i
    exact congrArg w (Fin.ext rfl)
  have h := C.forward_eq_reached w L le_rfl
  rw [hw] at h
  exact h.symm

theorem dropLast_prefixDistribution [Fintype A] (C : PositiveEndChain A D) (hC : C.IsNormalized)
    (n : ℕ) (hn : n+1 ≤ L) :
    dropLast (C.prefixDistribution hC (n+1) hn) =
      C.prefixDistribution hC n (Nat.le_of_succ_le hn) := by
  have hw : (dropLast (C.prefixDistribution hC (n+1) hn)).mass =
      (C.prefixDistribution hC n (Nat.le_of_succ_le hn)).mass := by
    funext w
    change (∑ a, Complex.reCLM (Matrix.trace (C.forward (n+1) hn (Fin.snoc w a)))) = _
    rw [← map_sum]
    simp_rw [C.forward_snoc hn, hC.2.2]
    rfl
  generalize hP : dropLast (C.prefixDistribution hC (n+1) hn) = P at hw ⊢
  generalize hQ : C.prefixDistribution hC n (Nat.le_of_succ_le hn) = Q at hw ⊢
  cases P
  cases Q
  congr

/-- Truncate an LPS in CP form at an earlier position and use the identity as its final effect. -/
noncomputable def truncate (C : PositiveEndChain A D) {n : ℕ} (hn : n ≤ L) :
    PositiveEndChain A ⟨fun j => D.dim (Fin.castLE (Nat.succ_le_succ hn) j),
      fun _j => D.positive _⟩ where
  start := C.start
  start_positive := C.start_positive
  finish := 1
  finish_positive := Matrix.PosSemidef.one
  site t := C.site (Fin.castLE hn t)

theorem truncate_normalized [Fintype A] (C : PositiveEndChain A D) (hC : C.IsNormalized)
    {n : ℕ} (hn : n ≤ L) : (C.truncate hn).IsNormalized :=
  ⟨hC.1, rfl, fun t X => hC.2.2 (Fin.castLE hn t) X⟩

theorem truncate_weight [Fintype A] (C : PositiveEndChain A D) (hC : C.IsNormalized)
    {n : ℕ} (hn : n ≤ L) (w : Word A n) :
    (C.truncate hn).weight w = C.prefixDistribution hC n hn w := by
  rw [(C.truncate hn).weight_eq_prefixDistribution (C.truncate_normalized hC hn)]
  have he (k : ℕ) (hk : k ≤ n) (u : Word A k) :
      (C.truncate hn).forward k hk u = C.forward k (hk.trans hn) u := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let t : Fin L := ⟨k, Nat.lt_of_succ_le (hk.trans hn)⟩
      change C.site t (u (Fin.last k)) ((C.truncate hn).forward k (Nat.le_of_succ_le hk) (Fin.init u)) =
        C.site t (u (Fin.last k)) (C.forward k ((Nat.le_of_succ_le hk).trans hn) (Fin.init u))
      rw [ih]
  change (Matrix.trace ((C.truncate hn).forward n le_rfl w)).re =
    (Matrix.trace (C.forward n hn w)).re
  rw [he]

/-- The prefix of a normalized LPS in CP form retains the same bound on every bond dimension. -/
theorem truncate_normalizedFits [Fintype A] (C : PositiveEndChain A D) (hC : C.IsNormalized)
    {d : ℕ} (hd : D.maxDim ≤ d) {n : ℕ} (hn : n ≤ L) :
    NormalizedFits (C.prefixDistribution hC n hn).mass d := by
  refine ⟨_, C.truncate hn, Bonds.maxDim_le.mpr (fun j => ?_),
    C.truncate_normalized hC hn, C.truncate_weight hC hn⟩
  exact Bonds.maxDim_le.mp hd _

end FiniteMemory.Chains.PositiveEndChain
