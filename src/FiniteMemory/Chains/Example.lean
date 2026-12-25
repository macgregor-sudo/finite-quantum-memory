module

public import FiniteMemory.Chains.Cuts
public import FiniteMemory.Albert.FrameFilter
public import FiniteMemory.Lift.WholeCone
public import NativeJordanQuadratic
public import NativeWordPurity
public import NativeTraceRiesz

@[expose] public section

noncomputable section

namespace FiniteMemory.Chains

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Albert
open scoped BigOperators

def nineLetterPrefix (w : List NineLetter) : {x : Albert // IsPositive x} :=
  ⟨wordMap nineLetterMap w tracialStart, nineLetterWord_positive w tracialStart tracialStart_density.1⟩

def nineLetterFuture (w : List NineLetter) : {x : Albert // IsPositive x} :=
  ⟨wordMap nineLetterMap w.reverse albertUnit,
    nineLetterWord_positive w.reverse albertUnit
      ⟨albertUnit, (jordanMul_albertUnit_left _).symm⟩⟩

theorem nineLetterLaw_append_pairing (u v : List NineLetter) :
    nineLetterLaw (u ++ v) = tracePairing (nineLetterPrefix u).val (nineLetterFuture v).val := by
  change Jordan.Native.nativeTrace (wordMap nineLetterMap (u ++ v) tracialStart) =
    tracePairing (wordMap nineLetterMap u tracialStart) (wordMap nineLetterMap v.reverse albertUnit)
  rw [Jordan.Native.nativeTrace_apply, ← tracePairing_unit_right, wordMap_append]
  exact nineLetterWord_trace_adjoint v _ _

/-- Every Hankel block of the nine-letter process, including an empty prefix or suffix, has a
positive
semidefinite factorization of size twelve. The prefix is the past word, the suffix the future
word. -/
theorem nineLetter_cut_psd_twelve (n m : ℕ) :
    HasPSDFactorization (cutHankel nineLetterLaw n m) 12 := by
  have h := Lift.albert_pairing_psd_twelve.precompose
    (fun u : Word NineLetter n => nineLetterPrefix (List.ofFn u))
    (fun v : Word NineLetter m => nineLetterFuture (List.ofFn v))
  have he : cutHankel nineLetterLaw n m =
      (fun u v => tracePairing (nineLetterPrefix (List.ofFn u)).val
        (nineLetterFuture (List.ofFn v)).val) :=
    funext fun u => funext fun v => nineLetterLaw_append_pairing _ _
  rw [he]
  exact h

private theorem quadratic_unit_add_smul (p x : Albert) (r : ℝ) :
    quadraticMap (albertUnit + r • p) x =
      x + (2*r) • jordanMul p x + (r^2) • quadraticMap p x := by
  unfold quadraticMap
  simp only [jordanMul_add_left, jordanMul_add_right, jordanMul_smul_left, jordanMul_smul_right,
    jordanMul_albertUnit_left, jordanMul_albertUnit_right]
  module

private theorem sharp_update_polynomial (p x : Albert) (hp : jordanMul p p = p) :
    quadraticMap p x = (1 / 6 : ℝ) •
      (quadraticMap (albertUnit + p) (quadraticMap (albertUnit + p) x) -
        (3 : ℝ) • quadraticMap (albertUnit + p) x + (2 : ℝ) • x) := by
  have hs : jordanMul (albertUnit + p) (albertUnit + p) = albertUnit + (3 : ℝ) • p := by
    simp only [jordanMul_add_left, jordanMul_add_right, jordanMul_albertUnit_left,
      jordanMul_albertUnit_right, hp]
    module
  have hf := quadraticMap_fundamental (albertUnit+p) albertUnit x
  rw [quadraticMap_unit_argument, hs, quadraticMap_unit_left] at hf
  rw [← hf, quadratic_unit_add_smul p x 3,
    show quadraticMap (albertUnit + p) x = x + (2 : ℝ) • jordanMul p x + quadraticMap p x by
      simpa using quadratic_unit_add_smul p x 1]
  module

private theorem complement_update_polynomial (p x : Albert) :
    quadraticMap (albertUnit - p) x =
      (2 : ℝ) • x - quadraticMap (albertUnit + p) x + (2 : ℝ) • quadraticMap p x := by
  rw [quadraticMap_complement,
    show quadraticMap (albertUnit + p) x = x + (2 : ℝ) • jordanMul p x + quadraticMap p x by
      simpa using quadratic_unit_add_smul p x 1]
  module

theorem nineLetter_reachable_full : nineLetterModel.reachable = ⊤ := by
  let R := nineLetterModel.reachable
  have hword (w : List NineLetter) : wordMap nineLetterMap w tracialStart ∈ R :=
    Submodule.subset_span ⟨w, rfl⟩
  have hletter (a : NineLetter) (x : Albert) (hx : x ∈ R) : nineLetterMap a x ∈ R := by
    refine Submodule.span_induction
      (p := fun x _ => nineLetterMap a x ∈ R) ?_ (by simp)
      (fun x y _ _ hx hy => by simpa using R.add_mem hx hy)
      (fun r x _ hx => by simpa using R.smul_mem r hx) hx
    rintro _ ⟨w, rfl⟩
    have hw := hword (w ++ [a])
    rwa [wordMap_append, wordMap_singleton, mul_apply_eq_comp] at hw
  have hunit : albertUnit ∈ R := by
    have h := R.smul_mem (3 : ℝ) (hword [])
    change (3 : ℝ) • ((1 / 3 : ℝ) • albertUnit) ∈ R at h
    rw [smul_smul, show (3 : ℝ)*(1/3) = 1 by norm_num, one_smul] at h
    exact h
  have hplus (a : NineLetter) (x : Albert) (hx : x ∈ R) :
      quadraticMap (albertUnit + nineLetterAtom a) x ∈ R := by
    have h := R.smul_mem (18 : ℝ) (hletter a x hx)
    rw [nineLetterMap_apply, smul_smul, show (18 : ℝ)*(1/18) = 1 by norm_num, one_smul] at h
    exact h
  have hsharp (a : NineLetter) (x : Albert) (hx : x ∈ R) :
      quadraticMap (nineLetterAtom a) x ∈ R := by
    have hp : jordanMul (nineLetterAtom a) (nineLetterAtom a) = nineLetterAtom a :=
      ((rationalFrames a.1).atoms a.2).1
    rw [sharp_update_polynomial _ _ hp]
    exact R.smul_mem _ (R.add_mem
      (R.sub_mem (hplus a _ (hplus a x hx)) (R.smul_mem _ (hplus a x hx))) (R.smul_mem _ hx))
  have hminus (a : NineLetter) (x : Albert) (hx : x ∈ R) :
      quadraticMap (albertUnit - nineLetterAtom a) x ∈ R := by
    rw [complement_update_polynomial]
    exact R.add_mem (R.sub_mem (R.smul_mem _ hx) (hplus a x hx)) (R.smul_mem _ (hsharp a x hx))
  have hspan : nativeWordEffectSpan nineLetterAtom ≤ R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    induction w with
    | nil => exact hunit
    | cons a w ih =>
      rcases a with ⟨a, outcome⟩
      cases outcome
      · exact hminus a _ ih
      · exact hsharp a _ ih
  rw [nativeWordEffectSpan_eq_top nineLetterAtom
    (fun a => (rationalFrames a.1).atoms a.2) rationalFrames_generate] at hspan
  exact top_unique hspan

private def traceDual : Albert →ₗ[ℝ] Module.Dual ℝ Albert where
  toFun := tracePairingFunctional
  map_add' x y := by
    ext z
    exact tracePairing_add_left x y z
  map_smul' r x := by
    ext z
    exact tracePairing_smul_left r x z

theorem nineLetter_observable_full : nineLetterModel.observable = ⊤ := by
  let O := nineLetterModel.observable
  have h (w : List NineLetter) : traceDual (nineLetterModel.wordMap w tracialStart) ∈ O := by
    have hw : nineLetterModel.readout.comp (nineLetterModel.wordMap w.reverse) ∈ O :=
      Submodule.subset_span ⟨w.reverse, rfl⟩
    have he : traceDual (nineLetterModel.wordMap w tracialStart) =
        (1 / 3 : ℝ) • (nineLetterModel.readout.comp (nineLetterModel.wordMap w.reverse)) := by
      ext y
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
      change tracePairing (wordMap nineLetterMap w tracialStart) y =
        (1 / 3 : ℝ) * Jordan.Native.nativeTrace (wordMap nineLetterMap w.reverse y)
      rw [Jordan.Native.nativeTrace_apply, nineLetterWord_trace_adjoint, tracialStart, tracePairing_smul_left,
        tracePairing_comm albertUnit, tracePairing_unit_right]
    rw [he]
    exact O.smul_mem _ hw
  have hle : nineLetterModel.reachable ≤ Submodule.comap traceDual O :=
    Submodule.span_le.mpr (by rintro _ ⟨w, rfl⟩; exact h w)
  rw [nineLetter_reachable_full] at hle
  apply top_unique
  intro f _
  let x := traceRepresentative f
  have hx : traceDual x = f := LinearMap.ext (traceRepresentative_pairing f)
  rw [← hx]
  exact hle (Submodule.mem_top (x := x))

/-- Both spans of the rational nine-letter quasi-realization are full. -/
theorem nineLetter_minimal : nineLetterModel.Minimal :=
  ⟨nineLetter_reachable_full, nineLetter_observable_full⟩

/-- The exact rank of Hankel blocks with long prefixes and suffixes and the size-six lower bound
follow from minimality of the given rational process and its verified stationary,
trace-preserving maps. -/
theorem nineLetter_deepCut :
    ∃ ell, ∀ n m, ell ≤ n → ell ≤ m →
      (cutHankel nineLetterLaw n m).rank = 27 ∧
        ∀ d, HasPSDFactorization (cutHankel nineLetterLaw n m) d → 6 ≤ d := by
  have hs : (∑ a, nineLetterModel.letter a) nineLetterModel.start = nineLetterModel.start := by
    rw [LinearMap.sum_apply]
    exact nineLetterMap_fixes_tracial_sum
  have hr (x : Albert) : nineLetterModel.readout ((∑ a, nineLetterModel.letter a) x) =
      nineLetterModel.readout x := by
    rw [LinearMap.sum_apply, map_sum]
    change (∑ a, Jordan.Native.nativeTrace (nineLetterMap a x)) = Jordan.Native.nativeTrace x
    simp only [Jordan.Native.nativeTrace_apply]
    exact nineLetterMap_trace_sum x
  let _ : FiniteDimensional ℝ Albert := recoveredCoordinateEquiv.symm.finiteDimensional
  obtain ⟨ell, he⟩ := exactSpans_eventually nineLetterModel nineLetter_minimal hs hr
  refine ⟨ell, fun n m hn hm => ?_⟩
  have hrank := cutHankel_rank nineLetterModel (he n hn).1 (he m hm).2
  rw [native_dimension] at hrank
  exact ⟨hrank, fun _ h => cutHankel_psd_size_lower hrank h⟩

/-- The quasi-realization of the nine-letter process has dimension 27, and every finite
real quasi-realization of the same process has dimension at least 27. -/
theorem nineLetter_minimum_linear_dimension :
    Module.finrank ℝ Albert = 27 ∧
      ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (_ : LinearModel nineLetterLaw V), 27 ≤ Module.finrank ℝ V := by
  refine ⟨native_dimension, fun V _ _ _ M => ?_⟩
  obtain ⟨ell, h⟩ := nineLetter_deepCut
  have hle := cutHankel_rank_le_model M ell ell
  rw [(h ell ell le_rfl le_rfl).1] at hle
  exact hle

end FiniteMemory.Chains
