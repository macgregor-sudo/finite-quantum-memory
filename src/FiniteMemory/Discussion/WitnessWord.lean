module

public import FiniteMemory.Albert.FixedMenu
public import FiniteMemory.Corner.MatrixCP
public import HermitianCoordinates
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

open Module
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace FiniteMemory.Discussion

variable {A V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The real reachable span of words at most the given length. -/
def shortReachable (T : A → End ℝ V) (x : V) (n : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ {y | ∃ w : List A, w.length ≤ n ∧ wordMap T w x = y}

omit [FiniteDimensional ℝ V] in
private theorem shortReachable_mono (T : A → End ℝ V) (x : V) (n : ℕ) :
    shortReachable T x n ≤ shortReachable T x (n+1) := by
  apply Submodule.span_mono
  rintro y ⟨w, hw, he⟩
  exact ⟨w, hw.trans (Nat.le_succ n), he⟩

omit [FiniteDimensional ℝ V] in
private theorem shortReachable_step (T : A → End ℝ V) (x : V) (n : ℕ) (a : A)
    {y : V} (hy : y ∈ shortReachable T x n) : T a y ∈ shortReachable T x (n+1) := by
  apply Submodule.span_induction (p := fun z _ => T a z ∈ shortReachable T x (n+1))
    ?_ (by simp) (fun z w _ _ hz hw => by simpa using (shortReachable T x (n+1)).add_mem hz hw)
    (fun r z _ hz => by simpa using (shortReachable T x (n+1)).smul_mem r hz) hy
  rintro _ ⟨w, hw, rfl⟩
  apply Submodule.subset_span
  refine ⟨w ++ [a], by simpa using Nat.succ_le_succ hw, ?_⟩
  rw [wordMap_append, wordMap_singleton, mul_apply_eq_comp]

/-- Vanishing on all words of length at most the dimension minus one forces vanishing on every
word. -/
theorem all_words_of_short_annihilation (T : A → End ℝ V) (x : V) (hx : x ≠ 0)
    (f : V →ₗ[ℝ] ℝ)
    (hf : ∀ w : List A, w.length ≤ finrank ℝ V - 1 → f (wordMap T w x) = 0) :
    ∀ w : List A, f (wordMap T w x) = 0 := by
  let R := shortReachable T x
  have hxR (k : ℕ) : x ∈ R k := Submodule.subset_span ⟨[], by simp, rfl⟩
  have hnz : R 0 ≠ ⊥ := by
    intro he
    have hh := hxR 0
    rw [he, Submodule.mem_bot] at hh
    exact hx hh
  have hzero : 1 ≤ finrank ℝ (R 0) := Submodule.one_le_finrank_iff.mpr hnz
  have hstable : ∃ k, k < finrank ℝ V ∧ R k = R (k+1) := by
    by_contra! h
    have hdim (k : ℕ) : k ≤ finrank ℝ V → k+1 ≤ finrank ℝ (R k) := by
      induction k with
      | zero => exact fun _ => hzero
      | succ n ih =>
        intro hk
        have he : R n < R (n+1) :=
          lt_of_le_of_ne (shortReachable_mono T x n) (h n (Nat.lt_of_succ_le hk))
        have hlt := Submodule.finrank_lt_finrank_of_lt he
        have hi := ih (Nat.le_of_succ_le hk)
        omega
    have hge := hdim (finrank ℝ V) le_rfl
    have hle := (R (finrank ℝ V)).finrank_le
    omega
  obtain ⟨k, hk, he⟩ := hstable
  have hmem (w : List A) : wordMap T w x ∈ R k := by
    induction w using List.reverseRecOn with
    | nil => exact hxR k
    | append_singleton w a ih =>
      rw [wordMap_append, wordMap_singleton, mul_apply_eq_comp, he]
      exact shortReachable_step T x k a ih
  have hker : R k ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact hf w (hw.trans (by omega))
  exact fun w => hker (hmem w)

end FiniteMemory.Discussion

namespace FiniteMemory.Discussion

open AlbertSequential AlbertSequential.NativeAnalysis

/-- If a trace function has no CP realization of dimension d, then every density matrix with
one CP map per letter in dimension d disagrees with it on a word of length at most d²+26.
Trace preservation is not assumed. -/
theorem albert_witnessWord {A : Type*} (p : WordLaw A)
    (T : A → End ℝ Albert) (ρ : Albert) (hρ : albertTrace ρ = 1)
    (hp : ∀ w, p w = albertTrace (wordMap T w ρ))
    (d : ℕ) (hExclude : ¬ Nonempty (CPRealization p d))
    (σ : ComplexMatrix d) (hσ : IsMatrixDensity σ)
    (U : A → MatrixMap d) (hU : ∀ a, IsCP (U a)) :
    ∃ w : List A, w.length ≤ d^2+26 ∧ matrixTrace (wordMap U w σ) ≠ p w := by
  classical
  let : FiniteDimensional ℝ Albert := Jordan.Native.coordinateEquiv.symm.finiteDimensional
  let H := HermitianCoordinates d
  let enc := hermitianCoordinatesLinear d
  let dec := matrixFromHermitianCoordinatesLinear d
  let Step (a : A) : End ℝ (Albert × H) :=
    ((T a).comp (LinearMap.fst ℝ Albert H)).prod
      (((enc.comp ((U a).toLinearMap.restrictScalars ℝ)).comp dec).comp (LinearMap.snd ℝ Albert H))
  let f : (Albert × H) →ₗ[ℝ] ℝ :=
    Jordan.Native.nativeTrace.comp (LinearMap.fst ℝ Albert H) -
      ((matrixTraceLinear d).comp dec).comp (LinearMap.snd ℝ Albert H)
  have hdec (X : ComplexMatrix d) (hX : X.PosSemidef) : dec (enc X) = X :=
    matrixFromHermitianCoordinates_inverse X hX.isHermitian
  have hpsd (w : List A) (X : ComplexMatrix d) (hX : X.PosSemidef) :
      (wordMap U w X).PosSemidef := by
    induction w generalizing X with
    | nil => exact hX
    | cons a w ih => exact ih _ ((hU a).pos hX)
  have hRun (w : List A) (ρ' : Albert) (X : ComplexMatrix d) (hX : X.PosSemidef) :
      wordMap Step w (ρ', enc X) = (wordMap T w ρ', enc (wordMap U w X)) := by
    induction w generalizing ρ' X with
    | nil => rfl
    | cons a w ih =>
      simp only [wordMap_cons, mul_apply_eq_comp]
      have hs : Step a (ρ', enc X) = (T a ρ', enc (U a X)) := by
        change (T a ρ', enc (U a (dec (enc X)))) = _
        rw [hdec X hX]
      rw [hs, ih _ _ ((hU a).pos hX)]
  have hRead (w : List A) : f (wordMap Step w (ρ, enc σ)) =
      p w - matrixTrace (wordMap U w σ) := by
    rw [hRun w ρ σ hσ.1]
    change Jordan.Native.nativeTrace (wordMap T w ρ) -
      matrixTrace (dec (enc (wordMap U w σ))) = _
    rw [Jordan.Native.nativeTrace_apply, hdec _ (hpsd w σ hσ.1), hp]
  have hRank : finrank ℝ (Albert × H) - 1 = d^2 + 26 := by
    rw [Module.finrank_prod, NativeAnalysis.native_finrank]
    have h : finrank ℝ H = d^2 := by simp [H, HermitianCoordinates, Module.finrank_matrix, pow_two]
    rw [h]
    omega
  have hρne : ρ ≠ 0 := by
    intro h
    have he := hρ
    rw [h, albertTrace_zero] at he
    exact zero_ne_one he
  by_contra! hShort
  have hAll := all_words_of_short_annihilation Step (ρ, enc σ)
    (fun h => hρne (congrArg Prod.fst h)) f (fun w hw => by
      rw [hRank] at hw
      rw [hRead, hShort w hw, sub_self])
  apply hExclude
  exact ⟨⟨σ, hσ.1, congrArg Complex.re hσ.2, U, hU, fun w => by
    have h := hAll w
    rw [hRead, sub_eq_zero] at h
    exact h.symm⟩⟩

open scoped BigOperators
open FiniteMemory.Albert

/-- For unsharp settings whose tested atoms generate the Albert algebra, the values given by any
start and CP letter maps of size `d` differ from the conditional function on some word of length at
most `d^2+26`. -/
theorem conditionalMenu_witnessWord {m : ℕ} (F : Fin m → UnsharpSetting)
    (hGen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2))
    (ρ : Albert) (hρ : IsDensity ρ) (d : ℕ)
    (σ : ComplexMatrix d) (hσ : IsMatrixDensity σ)
    (U : MenuLetter F → MatrixMap d) (hU : ∀ a, IsCP (U a)) :
    ∃ w : List (MenuLetter F), w.length ≤ d^2+26 ∧
      matrixTrace (wordMap U w σ) ≠ conditionalMenuLaw F ρ hρ w :=
  albert_witnessWord _ (conditionalMenuLetter F) ρ hρ.2 (fun _ => Jordan.Native.nativeTrace_apply _) d
    (conditionalMenu_no_finite_CPRealization F hGen ρ hρ) σ hσ U hU

/-- The same for the function of recorded settings and outcomes, for unsharp
settings whose tested atoms generate the Albert algebra and positive setting coefficients. -/
theorem recordedMenu_witnessWord {m : ℕ} (F : Fin m → UnsharpSetting)
    (hGen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2))
    (π : Fin m → ℝ) (hπ : ∀ j, 0 < π j)
    (ρ : Albert) (hρ : IsDensity ρ) (d : ℕ)
    (σ : ComplexMatrix d) (hσ : IsMatrixDensity σ)
    (U : MenuLetter F → MatrixMap d) (hU : ∀ a, IsCP (U a)) :
    ∃ w : List (MenuLetter F), w.length ≤ d^2+26 ∧
      matrixTrace (wordMap U w σ) ≠ recordedMenuLaw F π hπ ρ hρ w :=
  albert_witnessWord _ (recordedMenuLetter F π) ρ hρ.2 (fun _ => Jordan.Native.nativeTrace_apply _) d
    (recordedMenu_no_finite_CPRealization F hGen π hπ ρ hρ) σ hσ U hU

end FiniteMemory.Discussion
