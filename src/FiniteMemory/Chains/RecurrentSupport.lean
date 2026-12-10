module

public import FiniteMemory.Chains.RankSupport

@[expose] public section

open scoped BigOperators ComplexOrder Matrix
open Filter Topology

namespace FiniteMemory.Chains

open AlbertSequential

variable {A : Type*} [Fintype A] {d : ℕ}

omit [Fintype A] in
theorem twoSidedShift_iterate_state (R : TwoSidedChoiData A d) (n : ℕ) (s : ℤ) :
    (twoSidedShift^[n] R).1 s = R.1 (s+(n:ℤ)) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (twoSidedShift^[n] R).1 (s+1) = _
    rw [ih, Nat.cast_succ]
    exact congrArg R.1 (by omega)

omit [Fintype A] in
theorem twoSidedShift_iterate_site (R : TwoSidedChoiData A d) (n : ℕ) (s : ℤ) :
    (twoSidedShift^[n] R).2 s = R.2 (s+(n:ℤ)) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (twoSidedShift^[n] R).2 (s+1) = _
    rw [ih, Nat.cast_succ]
    exact congrArg R.2 (by omega)

omit [Fintype A] in
theorem sixShift_state (R : TwoSidedChoiData A d) (n : ℕ) (s : ℤ) :
    ((twoSidedShift^[6])^[n] R).1 s = R.1 (s+(6*n:ℕ)) := by
  rw [← Function.iterate_mul, twoSidedShift_iterate_state]

/-- The recurrent stationary position can be taken with isometric support
frames at each return, converging to one support frame of the original position. -/
theorem exists_recurrentCutSupport_in_minimal (p : WordLaw A) (hs : p.Stationary)
    (hstream : (stationaryStreamSet p d).Nonempty) :
    ∃ M : Set (TwoSidedChoiData A d),
      Minimal (· ∈ InvariantClosedWithin (twoSidedSet p d) (twoSidedShift^[6])) M ∧
      ∃ R ∈ M, R ∈ twoSidedSet p d ∧ (∀ Z ∈ M, (Z.1 0).rank ≤ (R.1 0).rank) ∧
      ∃ (m : ℕ → ℕ) (J : ℕ → Rect d (R.1 0).rank) (K : Rect d (R.1 0).rank),
      StrictMono m ∧ Tendsto (fun n => (twoSidedShift^[6])^[m n] R) atTop (𝓝 R) ∧
      Tendsto J atTop (𝓝 K) ∧ Kᴴ * K = 1 ∧
      K * (Kᴴ * R.1 0 * K) * Kᴴ = R.1 0 ∧
      ∀ n, (R.1 (6*m n:ℕ)).rank = (R.1 0).rank ∧ (J n)ᴴ * J n = 1 ∧
        J n * ((J n)ᴴ * R.1 (6*m n:ℕ) * J n) * (J n)ᴴ = R.1 (6*m n:ℕ) := by
  obtain ⟨M, hM, R, hR, hmax, m, hm, hlim⟩ := exists_recurrentTwoSided_of_stream p hs hstream
  have hRv := hM.1.1 hR
  let Rn (n : ℕ) := (twoSidedShift^[6])^[m n] R
  let Xn (n : ℕ) := (Rn n).1 0
  have hRn (n : ℕ) : Rn n ∈ M := (hM.1.2.2.2.iterate _) hR
  have hXn (n : ℕ) : IsMatrixDensity (Xn n) := (hM.1.1 (hRn n)).1.1 0
  have hne n : Xn n ≠ 0 := by
    intro hz
    have ht := (hXn n).2
    rw [hz, Matrix.trace_zero] at ht
    exact zero_ne_one ht
  have hRne : R.1 0 ≠ 0 := by
    intro hz
    have ht := (hRv.1.1 0).2
    rw [hz, Matrix.trace_zero] at ht
    exact zero_ne_one ht
  have hlimX : Tendsto Xn atTop (𝓝 (R.1 0)) :=
    (((continuous_apply (0:ℤ)).comp continuous_fst).tendsto R).comp hlim
  obtain ⟨S⟩ := exists_faithfulSupport (R.1 0) (hRv.1.1 0).1 hRne
  obtain ⟨u, J, K, hu, hJlim, hK, hKrec, hJ⟩ :=
    exists_convergentSupportFrames_rank S Xn hlimX (fun n => (hXn n).1) hne (fun n => hmax _ (hRn n))
  refine ⟨M, hM, R, hR, hRv, hmax, m ∘ u, J, K, hm.comp hu, hlim.comp hu.tendsto_atTop, hJlim, hK, hKrec, fun n => ?_⟩
  have h := hJ n
  have he : Xn (u n) = R.1 (6*(m ∘ u) n:ℕ) := by
    change ((twoSidedShift^[6])^[m (u n)] R).1 0 = _
    rw [sixShift_state, zero_add]
    rfl
  rw [← he]
  exact h

theorem exists_recurrentCutSupport_of_stream (p : WordLaw A) (hs : p.Stationary)
    (hstream : (stationaryStreamSet p d).Nonempty) :
    ∃ R ∈ twoSidedSet p d, ∃ (m : ℕ → ℕ) (J : ℕ → Rect d (R.1 0).rank) (K : Rect d (R.1 0).rank),
      StrictMono m ∧ Tendsto (fun n => (twoSidedShift^[6])^[m n] R) atTop (𝓝 R) ∧
      Tendsto J atTop (𝓝 K) ∧ Kᴴ * K = 1 ∧
      K * (Kᴴ * R.1 0 * K) * Kᴴ = R.1 0 ∧
      ∀ n, (J n)ᴴ * J n = 1 ∧
        J n * ((J n)ᴴ * R.1 (6*m n:ℕ) * J n) * (J n)ᴴ = R.1 (6*m n:ℕ) := by
  obtain ⟨_, _, R, _, hR, _, m, J, K, hm, hret, hJ, hK, hKRec, h⟩ :=
    exists_recurrentCutSupport_in_minimal p hs hstream
  exact ⟨R, hR, m, J, K, hm, hret, hJ, hK, hKRec, fun n => (h n).2⟩

theorem exists_recurrentCutSupport (p : WordLaw A) (hp : p.Normalized) (hs : p.Stationary)
    (hd : 0 < d) (hfit : ∀ L, 1 ≤ L → ChainFits (WordLaw.distributionAt p hp L).mass d) :
    ∃ R ∈ twoSidedSet p d, ∃ (m : ℕ → ℕ) (J : ℕ → Rect d (R.1 0).rank) (K : Rect d (R.1 0).rank),
      StrictMono m ∧ Tendsto (fun n => (twoSidedShift^[6])^[m n] R) atTop (𝓝 R) ∧
      Tendsto J atTop (𝓝 K) ∧ Kᴴ * K = 1 ∧
      K * (Kᴴ * R.1 0 * K) * Kᴴ = R.1 0 ∧
      ∀ n, (J n)ᴴ * J n = 1 ∧
        J n * ((J n)ᴴ * R.1 (6*m n:ℕ) * J n) * (J n)ᴴ = R.1 (6*m n:ℕ) := by
  exact exists_recurrentCutSupport_of_stream p hs (stationaryStreamSet_nonempty p hp hd hfit)

end FiniteMemory.Chains
