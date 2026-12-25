module

public import FiniteMemory.Chains.Forward

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains

variable {A : Type*} [Fintype A]

/-- At position `t` the prefix witness stores a basis vector for each word of length `t`. -/
def prefixBonds (A : Type*) [Fintype A] [Nonempty A] (L : ℕ) : Bonds L :=
  ⟨fun t => Fintype.card (Word A t.val), fun _ => Fintype.card_pos⟩

noncomputable def prefixIndex (A : Type*) [Fintype A] (n : ℕ) :
    Word A n ≃ Fin (Fintype.card (Word A n)) :=
  Fintype.equivFin _

noncomputable def prefixLetter (A : Type*) [Fintype A] (n : ℕ) (a : A) :
    Rect (Fintype.card (Word A (n+1))) (Fintype.card (Word A n)) :=
  Matrix.of fun i j =>
    if i = prefixIndex A (n+1) (Fin.snoc ((prefixIndex A n).symm j) a) then 1 else 0

noncomputable def prefixKet (A : Type*) [Fintype A] (n : ℕ) (u : Word A n) :
    Square (Fintype.card (Word A n)) :=
  Matrix.single (prefixIndex A n u) (prefixIndex A n u) 1

theorem prefixKet_positive (n : ℕ) (u : Word A n) : (prefixKet A n u).PosSemidef := by
  unfold prefixKet
  rw [← Matrix.diagonal_single]
  refine Matrix.posSemidef_diagonal_iff.mpr (fun i => ?_)
  by_cases hi : i = prefixIndex A n u <;> simp [hi]

theorem prefixLetter_ket (n : ℕ) (u : Word A n) (a : A) :
    prefixLetter A n a * prefixKet A n u * (prefixLetter A n a)ᴴ =
      prefixKet A (n+1) (Fin.snoc u a) := by
  ext i j
  let K := prefixLetter A n a
  let x := prefixIndex A n u
  change (K * Matrix.single x x (1 : ℂ) * Kᴴ) i j = _
  calc
    _ = K i x * star (K j x) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
      · intro q _ hq
        rw [Matrix.mul_single_apply_of_ne (1 : ℂ) x x i q hq K, zero_mul]
      · simp
    _ = _ := by
      classical
      simp only [K, x, prefixLetter, Matrix.of_apply, Equiv.symm_apply_apply, prefixKet, Matrix.single_apply]
      split_ifs <;> simp_all; grind

noncomputable def prefixRecordingChain [Nonempty A] {L : ℕ} (p : Word A L → ℝ)
    (hp : ∀ w, 0 ≤ p w) : PositiveEndChain A (prefixBonds A L) where
  start := prefixKet A 0 Fin.elim0
  start_positive := prefixKet_positive _ _
  finish := Matrix.diagonal (fun i => (p ((prefixIndex A L).symm i) : ℂ))
  finish_positive := Matrix.posSemidef_diagonal_iff.mpr (fun i =>
    Complex.nonneg_iff.mpr ⟨hp _, by simp⟩)
  site t a := RectCPMap.ofKraus [prefixLetter A t.val a]

theorem prefixRecordingChain_forward [Nonempty A] {L : ℕ} (p : Word A L → ℝ)
    (hp : ∀ w, 0 ≤ p w) (n : ℕ) (hn : n ≤ L) (u : Word A n) :
    (prefixRecordingChain p hp).forward n hn u = prefixKet A n u := by
  induction n with
  | zero =>
    change prefixKet A 0 Fin.elim0 = prefixKet A 0 u
    exact congrArg (prefixKet A 0) (Subsingleton.elim _ _)
  | succ n ih =>
    change AlbertSequential.rectangularKrausAction [prefixLetter A n (u (Fin.last n))]
      ((prefixRecordingChain p hp).forward n (Nat.le_of_succ_le hn) (Fin.init u)) = _
    rw [ih]
    simp only [AlbertSequential.rectangularKrausAction_cons,
      AlbertSequential.rectangularKrausAction_nil, add_zero, prefixLetter_ket, Fin.snoc_init_self]

/-- Every nonnegative function on words of fixed length is reproduced
by the prefix-recording LPS in CP form. -/
theorem prefixRecordingChain_reproduces [Nonempty A] {L : ℕ} (p : Word A L → ℝ)
    (hp : ∀ w, 0 ≤ p w) : (prefixRecordingChain p hp).Reproduces p := by
  intro w
  let C := prefixRecordingChain p hp
  have h := C.forward_eq_reached w L le_rfl
  have he : (w ∘ Fin.castLE (show L ≤ L from le_rfl)) = w := by
    funext t
    rfl
  rw [he, prefixRecordingChain_forward] at h
  have hLast : C.reachedLast w = prefixKet A L w := h.symm
  change (Matrix.trace (C.finish * C.reachedLast w)).re = p w
  rw [hLast]
  change (Matrix.trace (Matrix.diagonal (fun i => (p ((prefixIndex A L).symm i) : ℂ)) *
    Matrix.single (prefixIndex A L w) (prefixIndex A L w) 1)).re = p w
  rw [Matrix.trace_mul_comm, Matrix.trace_single_mul]
  simp

theorem exists_chainFits {L : ℕ} (hL : 1 ≤ L) (p : Word A L → ℝ) (hp : ∀ w, 0 ≤ p w) :
    ∃ d, ChainFits p d := by
  cases isEmpty_or_nonempty A with
  | inl hempty =>
    let C : PositiveEndChain A (Bonds.uniform L 1 (by norm_num)) :=
      ⟨1, Matrix.PosSemidef.one, 1, Matrix.PosSemidef.one, fun _ a => hempty.elim a⟩
    exact ⟨1, _, C, Bonds.maxDim_le.mpr (fun _ => le_rfl),
      fun w => hempty.elim (w ⟨0, hL⟩)⟩
  | inr hne =>
    let _ : Nonempty A := hne
    exact ⟨(prefixBonds A L).maxDim, _, prefixRecordingChain p hp, le_rfl,
      prefixRecordingChain_reproduces p hp⟩

/-- The puri-rank of a nonnegative function `p` on words of length `L`: the least `d` such that an
LPS in CP form with bond dimensions at most `d` reproduces `p`. -/
noncomputable def leastBond {L : ℕ} (hL : 1 ≤ L) (p : Word A L → ℝ) (hp : ∀ w, 0 ≤ p w) : ℕ := by
  classical
  exact Nat.find (exists_chainFits hL p hp)

theorem leastBond_fits {L : ℕ} (hL : 1 ≤ L) (p : Word A L → ℝ) (hp : ∀ w, 0 ≤ p w) :
    ChainFits p (leastBond hL p hp) := by
  classical
  exact Nat.find_spec (exists_chainFits hL p hp)

theorem leastBond_le_of_fits {L : ℕ} (hL : 1 ≤ L) {p : Word A L → ℝ} (hp : ∀ w, 0 ≤ p w)
    {d : ℕ} (h : ChainFits p d) : leastBond hL p hp ≤ d := by
  classical
  exact Nat.find_min' (exists_chainFits hL p hp) h

end FiniteMemory.Chains
