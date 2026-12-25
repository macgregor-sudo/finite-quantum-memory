module

public import FiniteMemoryTargets.Definitions
public import FiniteMemory.Corner.Realization
public import FiniteMemory.Chains.Periodic
public import FiniteMemory.Chains.RectangularCP

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open FiniteMemory FiniteMemory.Chains
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The two recursive definitions of applying the site maps in order coincide for arbitrary varying
bond dimensions, also at length zero. -/
theorem atEnd_eq {L : ℕ} {V : Fin (L+1) → Type*} (x : V 0)
    (f : (i : Fin L) → V i.castSucc → V i.succ) : atEnd x f = runSitesLast x f := by
  have h (n : ℕ) (hn : n ≤ L) : Fin.induction x f ⟨n, by omega⟩ = runSites x f n hn := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change Fin.induction (motive := V) x f (Fin.succ (⟨n, by omega⟩ : Fin L)) = _
      rw [Fin.induction_succ]
      exact congrArg (f ⟨n, by omega⟩) (ih (by omega))
  exact h L le_rfl

private theorem sum_amplitudes {I : Type*} [Fintype I] (f : I → ℂ) :
    (∑ i, f i * star (f i)) = ((∑ i, ‖f i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Complex.ofReal_sum, Complex.sq_norm, Complex.star_def, Complex.mul_conj]

/-- Each of the three forms gives an LPS in CP form of bond dimension at most `d²`. The CP and
Kraus forms keep the bound `d`; unfolding a periodic trace into CP form uses at most `d²`. -/
theorem chainFits_of_public {A : Type*} {d L : ℕ} {q : Word A L → ℝ}
    (h : fits d q) : Chains.ChainFits q (d^2) := by
  classical
  obtain ⟨dims, hdims, h⟩ := h
  let D : Bonds L := ⟨dims, fun i => (hdims i).1⟩
  have hD : D.maxDim ≤ d := Bonds.maxDim_le.mpr fun i => (hdims i).2
  have hd : d ≤ d^2 := by simpa [pow_two] using Nat.mul_le_mul_left d ((hdims 0).1.trans_le (hdims 0).2)
  rcases h with ⟨x,z,K,hx,hz,hw⟩ | ⟨b,K,l,r,B,C,hw⟩ | ⟨hm,b,K,hw⟩
  · let P : PositiveEndChain A D := ⟨x,hx,z,hz,fun i a => RectCPMap.ofKraus (K i a)⟩
    refine ⟨D, P, hD.trans hd, fun w => ?_⟩
    rw [hw, atEnd_eq]
    rfl
  · let P : OpenLPS A D := ⟨l,r,b,B,C,K⟩
    refine ⟨D, P.toPositiveEndChain, hD.trans hd, P.toPositiveEndChain_reproduces (fun w => ?_)⟩
    change (∑ i, P.amplitude w i * star (P.amplitude w i)) = _
    rw [sum_amplitudes, hw]
    simp only [OpenLPS.amplitude, transfer, atEnd_eq, P]
    rfl
  · let P : PeriodicLPS A D := ⟨hm,b,K⟩
    apply P.chainFits_sq hD
    intro w
    change (∑ i, P.amplitude w i * star (P.amplitude w i)) = _
    rw [sum_amplitudes, hw]
    simp only [PeriodicLPS.amplitude, transfer, atEnd_eq, P]
    rfl

theorem device_fold {A : Type*} {d : ℕ} (K : A → List (Mat d)) (T : A → MatrixMap d)
    (h : ∀ a x, T a x = applyK (K a) x) (w : List A) (x : Mat d) :
    w.foldl (fun y a => applyK (K a) y) x = wordMap T w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change w.foldl _ (applyK (K a) x) = wordMap T w (T a x)
    rw [h, ih]

/-- The CP realizations of the statement interface, which need not be normalized, are precisely
those of the library. -/
theorem realizes_iff {A : Type*} (p : WordLaw A) (d : ℕ) :
    realizes p d ↔ Nonempty (CPRealization p d) := by
  constructor
  · rintro ⟨x,K,hx,htr,hw⟩
    let T (a : A) : MatrixMap d := (RectCPMap.ofKraus (K a)).map.toContinuousLinearMap
    have ht (a : A) (y : Mat d) : T a y = applyK (K a) y := rfl
    refine ⟨⟨x, hx, congrArg Complex.re htr, T, fun a => ?_, fun w => ?_⟩⟩
    · exact AlbertSequential.krausAction_completelyPositive (K a)
    · rw [← device_fold K T ht]
      exact congrFun hw w
  · rintro ⟨C⟩
    choose K hK using fun a => (C.letter_cp a).exists_kraus
    refine ⟨C.start, K, C.start_psd, Complex.ext C.start_trace (Complex.nonneg_iff.mp C.start_psd.trace_nonneg).2.symm, ?_⟩
    funext w
    change (w.foldl _ C.start).trace.re = p w
    rw [device_fold K C.letter hK]
    exact C.realizes w

end FiniteMemoryTargets
