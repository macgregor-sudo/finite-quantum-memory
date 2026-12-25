module

public import FiniteMemory.Chains.RecurrentSemigroup

@[expose] public section
noncomputable section

open scoped BigOperators

namespace FiniteMemory.Chains

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Albert

variable {A : Type*}

/-- Positive letter operators on the Albert algebra, self-adjoint for the trace form, whose sum is
trace preserving and unital. That sum is the unread update (setting and outcome both discarded). -/
structure AlbertLetterSystem (A : Type*) [Fintype A] where
  letter : A → Module.End ℝ Albert
  positive : ∀ a x, IsPositive x → IsPositive (letter a x)
  adjoint : ∀ a x y, tracePairing (letter a x) y = tracePairing x (letter a y)
  trace_sum : ∀ x, ∑ a, albertTrace (letter a x) = albertTrace x
  unit_sum : ∑ a, letter a albertUnit = albertUnit

namespace AlbertLetterSystem

variable [Fintype A] (M : AlbertLetterSystem A)

abbrev tracialDensity : AlbertDensity := ⟨tracialStart, tracialStart_density⟩

def lawFrom (ρ : AlbertDensity) : WordLaw A :=
  lawFromPositiveLetters M.letter M.positive ρ.val ρ.property

def law : WordLaw A := M.lawFrom tracialDensity

def unread : Module.End ℝ Albert := ∑ a, M.letter a

def hilbertUnread : Module.End ℝ Glennie.Albert :=
  Jordan.Native.coordinateEquiv.toLinearMap.comp
    (M.unread.comp Jordan.Native.coordinateEquiv.symm.toLinearMap)

theorem lawFrom_apply (ρ : AlbertDensity) (w : List A) :
    M.lawFrom ρ w = Jordan.Native.nativeTrace (wordMap M.letter w ρ.val) := rfl

theorem lawFrom_normalized (ρ : AlbertDensity) : (M.lawFrom ρ).Normalized := by
  intro w
  simp only [lawFrom_apply, wordMap_append, wordMap_singleton, mul_apply_eq_comp,
    Jordan.Native.nativeTrace_apply, M.trace_sum]

theorem unread_trace (x : Albert) : albertTrace (M.unread x) = albertTrace x := by
  rw [← Jordan.Native.nativeTrace_apply (M.unread x), ← Jordan.Native.nativeTrace_apply x]
  simp only [unread, LinearMap.sum_apply, map_sum, Jordan.Native.nativeTrace_apply, M.trace_sum]

theorem unread_tracial : M.unread tracialStart = tracialStart := by
  simp only [unread, LinearMap.sum_apply, tracialStart, map_smul, M.unit_sum]

theorem hilbertUnread_transport (x : Albert) :
    Jordan.Native.coordinateEquiv (M.unread x) = M.hilbertUnread (Jordan.Native.coordinateEquiv x) := by
  simp only [hilbertUnread, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem hilbertUnread_trace (x : Glennie.Albert) : Jordan.Native.data.trace (M.hilbertUnread x) =
    Jordan.Native.data.trace x := by
  have h := M.hilbertUnread_transport (Jordan.Native.coordinateEquiv.symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [← h, Jordan.Native.map_trace, M.unread_trace, ← Jordan.Native.map_trace, LinearEquiv.apply_symm_apply]

theorem law_stationary : M.law.Stationary := by
  intro w
  simp only [law, lawFrom_apply, wordMap_cons, mul_apply_eq_comp]
  rw [← map_sum, ← map_sum]
  rw [← LinearMap.sum_apply]
  exact congrArg (fun x => Jordan.Native.nativeTrace (wordMap M.letter w x)) M.unread_tracial

theorem wordMap_trace_adjoint (w : List A) (x y : Albert) :
    tracePairing (wordMap M.letter w x) y = tracePairing x (wordMap M.letter w.reverse y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih =>
    simp only [wordMap_cons, mul_apply_eq_comp, List.reverse_cons, wordMap_append, wordMap_nil, one_apply_eq_self]
    rw [ih, M.adjoint]

def prefixState (w : List A) : Albert := wordMap M.letter w tracialStart

def future (w : List A) : Albert := wordMap M.letter w.reverse albertUnit

theorem law_append_pairing (u v : List A) : M.law (u++v) = tracePairing (M.prefixState u) (M.future v) := by
  rw [law, lawFrom_apply, Jordan.Native.nativeTrace_apply, wordMap_append, mul_apply_eq_comp,
    ← tracePairing_unit_right, M.wordMap_trace_adjoint]
  rfl

theorem future_trace (v : List A) : albertTrace (M.future v) = 3 * M.law v := by
  have hv := M.law_append_pairing [] v
  change M.law v = tracePairing ((1/3 : ℝ) • albertUnit) (M.future v) at hv
  rw [tracePairing_smul_left, tracePairing_comm albertUnit, tracePairing_unit_right] at hv
  linarith only [hv]

theorem future_coefficients_surjective (h : Submodule.span ℝ (Set.range M.prefixState) = ⊤) :
    Function.Surjective (nativeCoefficients M.future) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  refine ⟨Finsupp.single w.reverse (1/3 : ℝ), ?_⟩
  simp only [nativeCoefficients, Finsupp.linearCombination_single, prefixState, future, List.reverse_reverse]
  rw [tracialStart, map_smul]

theorem reverse_scalar_word (u : List A) (c : ℝ)
    (h : wordMap M.letter u = c • (1 : Module.End ℝ Albert)) :
    wordMap M.letter u.reverse = c • (1 : Module.End ℝ Albert) := by
  ext x
  let z := wordMap M.letter u.reverse x - c • x
  have hz (y : Albert) : tracePairing y z = 0 := by
    dsimp only [z]
    rw [tracePairing_sub_right, ← M.wordMap_trace_adjoint, h]
    change tracePairing (c • y) x - tracePairing y (c • x) = 0
    rw [tracePairing_smul_left, tracePairing_smul_right, sub_self]
  exact sub_eq_zero.mp ((tracePairing_self_eq_zero z).mp (hz z))

end AlbertLetterSystem

/-- Concatenate `n` copies of the same finite word. -/
def wordRepeat (w : List A) (n : ℕ) : List A := (List.replicate n w).flatten

theorem wordRepeat_length (w : List A) (n : ℕ) : (wordRepeat w n).length = n*w.length := by
  induction n with
  | zero => simp [wordRepeat]
  | succ n ih =>
    change (w ++ wordRepeat w n).length = (n+1)*w.length
    rw [List.length_append, ih, Nat.add_mul, one_mul, Nat.add_comm]

theorem wordMap_wordRepeat {V : Type*} [Monoid V] (T : A → V) (w : List A) (n : ℕ) :
    wordMap T (wordRepeat w n) = wordMap T w ^ n := by
  induction n with
  | zero => simp [wordRepeat, wordMap_nil]
  | succ n ih =>
    change wordMap T (w ++ wordRepeat w n) = _
    rw [wordMap_append, ih, pow_succ]

/-- Suppose a six-letter word acts as a positive scalar and a one-sided normalized LPS reproduces
the process from `e/3` of a spanning system. Then there is one closed semigroup of CP lifts,
obtained by padding, that is, by inserting copies of that word. -/
theorem exists_recurrentSemigroup_of_albertLetters [Fintype A] (M : AlbertLetterSystem A)
    (hReach : Submodule.span ℝ (Set.range M.prefixState) = ⊤)
    (w₀ : List A) (hw₀ : w₀.length = 6) (c : ℝ) (hc : 0 < c)
    (hwScalar : wordMap M.letter w₀ = c • (1 : Module.End ℝ Albert))
    {d : ℕ} (hstream : (stationaryStreamSet M.law d).Nonempty) :
    ∃ (r : ℕ) (D : QuotientDatum r Glennie.Albert) (P : IntertwiningSemigroup D),
      r ≤ d ∧ D.q D.X₀ = Jordan.Native.data.unit ∧ D.u = Jordan.Native.data.trace ∧
      ∀ (w : List A) (ell : ℕ), w.length = 6*ell → ∀ s : ℝ, 0 < s →
        s • (hilbertFutureMapOf M.letter w).toLinearMap ∈ P.projected := by
  have hRep (n : ℕ) : wordMap M.letter (wordRepeat w₀ n) = c^n • (1 : Module.End ℝ Albert) := by
    rw [wordMap_wordRepeat, hwScalar, smul_pow, one_pow]
  have hlen n : (wordRepeat w₀ n).length = 6*n := by rw [wordRepeat_length, hw₀, Nat.mul_comm]
  have hpadLaw (u : List A) (n : ℕ) : M.law (u ++ wordRepeat w₀ n) = c^n * M.law u := by
    simp only [AlbertLetterSystem.law, AlbertLetterSystem.lawFrom_apply, wordMap_append,
      hRep, smul_mul_assoc, one_mul, LinearMap.smul_apply, map_smul]
    rfl
  have hpadFuture (u v : List A) (n : ℕ) :
      M.future ((u ++ wordRepeat w₀ n) ++ v) = c^n • wordMap M.letter u.reverse (M.future v) := by
    unfold AlbertLetterSystem.future
    rw [List.reverse_append, List.reverse_append, wordMap_append, wordMap_append, M.reverse_scalar_word _ _ (hRep n)]
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, map_smul]
  exact exists_albert_recurrentSemigroup_of_stream M.letter M.law_stationary M.prefixState M.future
    hReach rfl (M.future_coefficients_surjective hReach) M.law_append_pairing M.future_trace
    (wordRepeat w₀) c hc hlen hpadLaw hpadFuture hstream

end FiniteMemory.Chains
