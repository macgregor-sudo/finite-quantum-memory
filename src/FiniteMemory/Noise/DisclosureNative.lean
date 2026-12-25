module

public import FiniteMemory.Noise.DisclosureChain
public import FiniteMemory.Noise.DisclosureErasure
public import FiniteMemory.Chains.AlbertTV
public import FiniteMemory.Corner.Realization

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Noise

open Chains AlbertSequential

variable {A O : Type*} {L : ℕ}

/-- A homogeneous linear letter system gives the same word action by either of the two recursive
definitions. -/
theorem runLinearWord_constant {V R : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (T : A → Module.End R V) (x : V) (n : ℕ) (hn : n ≤ L) (w : Word A n) :
    runLinearWord (V := fun _ => V) x (fun _ => T) n hn w = wordMap T (List.ofFn w) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨⟨a, v⟩, rfl⟩ := Fin.snocEquiv (fun _ : Fin (n + 1) => A) |>.surjective w
    change runLinearWord (V := fun _ => V) x (fun _ => T) (n + 1) hn (Fin.snoc v a) =
      wordMap T (List.ofFn (Fin.snoc v a)) x
    rw [list_ofFn_snoc, wordMap_append, wordMap_singleton, mul_apply_eq_comp]
    simp only [runLinearWord, Fin.snoc_last, Fin.init_snoc, ih]

/-- The partially recorded letter at a given site, on the Albert space. -/
noncomputable def albertDisclosureLetter [Fintype A] (T : A → Module.End ℝ Albert)
    (f : A → O) (q : Fin L → ℝ) (t : Fin L) (b : DisclosureAlphabet A O) :
    Module.End ℝ Albert := ∑ a, disclosureKernel f q t a b • T a

theorem albertDisclosureLetter_tag [Fintype A] (T : A → Module.End ℝ Albert)
    (f : A → O) (q : Fin L → ℝ) (t : Fin L) (a : A) :
    albertDisclosureLetter T f q t (.inl a) = q t • T a := by
  classical
  unfold albertDisclosureLetter
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ hne
    simp [hne]
  · simp

theorem albertDisclosureLetter_hide [Fintype A] (T : A → Module.End ℝ Albert)
    (f : A → O) (q : Fin L → ℝ) (t : Fin L) (o : O) :
    albertDisclosureLetter T f q t (.inr o) =
      (by
        classical
        exact (1 - q t) • ∑ a ∈ Finset.univ.filter (fun a => f a = o), T a) := by
  classical
  unfold albertDisclosureLetter
  rw [Finset.smul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : f a = o <;> simp [ha]

theorem albertDisclosure_mass [Fintype A] [Fintype O]
    (T : A → Module.End ℝ Albert)
    (hT : ∀ a x, IsPositive x → IsPositive (T a x))
    (htrace : ∀ x, ∑ a, albertTrace (T a x) = albertTrace x)
    (ρ : AlbertDensity) (f : A → O) (q : Fin L → ℝ)
    (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1) (w : Word (DisclosureAlphabet A O) L) :
    (disclose f (albertDistribution T hT htrace L ρ) q h₀ h₁).mass w =
      Jordan.Native.nativeTrace (runLinearWord (V := fun _ => Albert) ρ.val
        (albertDisclosureLetter T f q) L le_rfl w) := by
  unfold albertDisclosureLetter
  rw [runLinearWord_mix, map_sum]
  change (∑ u, wordKernel (disclosureKernel f q) u w *
    Jordan.Native.nativeTrace (wordMap T (List.ofFn u) ρ.val)) = _
  apply Finset.sum_congr rfl
  intro u _
  rw [map_smul, runLinearWord_constant]
  rfl

/-- A CP realization reproduces the restriction to each finite length with constant bond
dimension. -/
theorem fixedRealization_chainFits {p : WordLaw A} {d : ℕ} (C : CPRealization p d) (L : ℕ) :
    ChainFits (fun w : Word A L => p (List.ofFn w)) d := by
  let D := Bonds.uniform L d C.dim_pos
  let C' : PositiveEndChain A D :=
    { start := C.start
      start_positive := C.start_psd
      finish := 1
      finish_positive := Matrix.PosSemidef.one
      site := fun _ a => ⟨(C.letter a).toLinearMap,
        (isRectCP_iff_rectAmplifiesPositive _).mpr (C.letter_cp a)⟩ }
  refine ⟨D, C', Bonds.maxDim_le.mpr (fun _ => le_rfl), ?_⟩
  intro w
  have h := runLinearWord_eq_runSites (V := fun _ => Square d) C.start
    (fun _ a => (C.letter a).toLinearMap) w L le_rfl
  have hw : w ∘ Fin.castLE (show L ≤ L from le_rfl) = w := by
    funext t
    exact congrArg w (Fin.ext rfl)
  rw [hw] at h
  change (Matrix.trace (1 * C'.reachedLast w)).re = _
  rw [one_mul]
  change matrixTrace (runSites (V := fun _ => Square d) C.start
    (fun t => (C.letter (w t)).toLinearMap) L le_rfl) = _
  rw [← h, runLinearWord_constant]
  have hword (v : List A) (X : Square d) :
      (wordMap (fun a => (C.letter a).toLinearMap) v) X = (wordMap C.letter v) X := by
    induction v generalizing X with
    | nil => rfl
    | cons a v ih =>
      rw [wordMap_cons, wordMap_cons]
      exact ih _
  rw [hword]
  exact C.realizes _

/-- Positive recording rates at every length transfer divergence of the puri-rank. -/
theorem disclose_leastBond_tendsto [Fintype A] [Fintype O] (f : A → O)
    (P : ∀ n, Distribution (Word A n)) (q : ∀ n, Fin n → ℝ)
    (h₀ : ∀ n t, 0 ≤ q n t) (h₁ : ∀ n t, q n t ≤ 1) (hq : ∀ n t, 0 < q n t)
    (h : Filter.Tendsto (fun n : ℕ =>
      leastBond (Nat.succ_pos n) (P (n + 1)).mass (P (n + 1)).nonnegative)
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => leastBond (Nat.succ_pos n)
      (disclose f (P (n + 1)) (q (n + 1)) (h₀ (n + 1)) (h₁ (n + 1))).mass
      (disclose f (P (n + 1)) (q (n + 1)) (h₀ (n + 1)) (h₁ (n + 1))).nonnegative)
      Filter.atTop Filter.atTop := by
  simpa only [disclose_leastBond _ _ _ _ _ _ (hq _)] using h

end FiniteMemory.Noise
