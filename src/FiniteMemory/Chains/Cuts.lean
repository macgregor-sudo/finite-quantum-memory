module

public import FiniteMemory.Core.PairingRank
public import FiniteMemory.Core.Word
public import FiniteMemory.Chains.WordMarginals
public import Mathlib.Data.List.OfFn
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

open scoped BigOperators

namespace FiniteMemory.Chains

variable {A V : Type*} {p : WordLaw A} [AddCommGroup V] [Module ℝ V]

/-- The Hankel block with prefixes of exactly `n` letters and suffixes of exactly `m` letters.
The prefix is the past word, the suffix the future word. -/
def cutHankel (p : WordLaw A) (n m : ℕ) : Matrix (Word A n) (Word A m) ℝ :=
  fun u v => p (List.ofFn u ++ List.ofFn v)

def exactReachable (M : LinearModel p V) (n : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range fun u : Word A n => M.wordMap (List.ofFn u) M.start)

def exactObservable (M : LinearModel p V) (n : ℕ) : Submodule ℝ (Module.Dual ℝ V) :=
  Submodule.span ℝ (Set.range fun v : Word A n => M.readout.comp (M.wordMap (List.ofFn v)))

section ExactSpans

variable [Fintype A] (M : LinearModel p V)

private theorem exactReachable_mono
    (hstart : (∑ a, M.letter a) M.start = M.start) :
    Monotone (exactReachable M) := by
  apply monotone_nat_of_le_succ
  intro n
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  rw [← hstart]
  simp only [LinearMap.sum_apply, map_sum]
  apply Submodule.sum_mem
  intro a _
  have hu : M.wordMap (List.ofFn (Fin.cons (α := fun _ => A) a u)) M.start ∈
      exactReachable M (n+1) := Submodule.subset_span ⟨Fin.cons a u, rfl⟩
  simpa only [List.ofFn_cons, LinearModel.wordMap, wordMap_cons, mul_apply_eq_comp] using hu

private theorem exactObservable_mono
    (hread : ∀ x, M.readout ((∑ a, M.letter a) x) = M.readout x) :
    Monotone (exactObservable M) := by
  apply monotone_nat_of_le_succ
  intro n
  apply Submodule.span_le.mpr
  rintro _ ⟨v, rfl⟩
  have he : M.readout.comp (M.wordMap (List.ofFn v)) =
      ∑ a : A, M.readout.comp (M.wordMap (List.ofFn v ++ [a])) := by
    ext x
    change M.readout (M.wordMap (List.ofFn v) x) = _
    rw [← hread (M.wordMap (List.ofFn v) x)]
    simp [LinearMap.sum_apply, M.wordMap_append]
  change M.readout.comp (M.wordMap (List.ofFn v)) ∈ exactObservable M (n+1)
  rw [he]
  apply Submodule.sum_mem
  intro a _
  have ha : M.readout.comp (M.wordMap (List.ofFn (Fin.append v (fun _ : Fin 1 => a)))) ∈
      exactObservable M (n+1) := Submodule.subset_span ⟨_, rfl⟩
  have he : List.ofFn (Fin.append v (fun _ : Fin 1 => a)) = List.ofFn v ++ [a] := by
    rw [List.ofFn_fin_append]
    simp
  rw [he] at ha
  exact ha

/-- Stationarity and trace consistency let a single length threshold be used for both full spans. -/
theorem exactSpans_eventually [FiniteDimensional ℝ V] (hmin : M.Minimal)
    (hstart : (∑ a, M.letter a) M.start = M.start)
    (hread : ∀ x, M.readout ((∑ a, M.letter a) x) = M.readout x) :
    ∃ ell, ∀ n, ell ≤ n → exactReachable M n = ⊤ ∧ exactObservable M n = ⊤ := by
  have hmR := exactReachable_mono M hstart
  have hmO := exactObservable_mono M hread
  obtain ⟨r, hr⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℝ V) ⟨exactReachable M, hmR⟩
  obtain ⟨o, ho⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℝ (Module.Dual ℝ V)) ⟨exactObservable M, hmO⟩
  change ∀ m, r ≤ m → exactReachable M r = exactReachable M m at hr
  change ∀ m, o ≤ m → exactObservable M o = exactObservable M m at ho
  have hR : exactReachable M r = ⊤ := by
    apply top_unique
    rw [← hmin.1]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    have hw : M.wordMap w M.start ∈ exactReachable M w.length := by
      exact Submodule.subset_span ⟨w.get, by simp only [List.ofFn_get]⟩
    have hle : exactReachable M w.length ≤ exactReachable M (max r w.length) :=
      hmR (le_max_right _ _)
    rw [← hr _ (le_max_left _ _)] at hle
    exact hle hw
  have hO : exactObservable M o = ⊤ := by
    apply top_unique
    rw [← hmin.2]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    have hw : M.readout.comp (M.wordMap w) ∈ exactObservable M w.length := by
      exact Submodule.subset_span ⟨w.get, by simp only [List.ofFn_get]⟩
    have hle : exactObservable M w.length ≤ exactObservable M (max o w.length) :=
      hmO (le_max_right _ _)
    rw [← ho _ (le_max_left _ _)] at hle
    exact hle hw
  refine ⟨max r o, fun n hn => ?_⟩
  exact ⟨(hr _ ((le_max_left _ _).trans hn)).symm.trans hR,
    (ho _ ((le_max_right _ _).trans hn)).symm.trans hO⟩

end ExactSpans

/-- Full reachable and observable spaces at a position give the exact real rank of its Hankel
block. -/
theorem cutHankel_rank [Fintype A] (M : LinearModel p V) {n m : ℕ}
    (hR : exactReachable M n = ⊤) (hO : exactObservable M m = ⊤) :
    (cutHankel p n m).rank = Module.finrank ℝ V := by
  let T : V →ₗ[ℝ] (Word A m → ℝ) :=
    LinearMap.pi (fun v => M.readout.comp (M.wordMap (List.ofFn v)))
  have hinj : Function.Injective T := by
    intro x y hxy
    apply Module.eval_apply_injective ℝ
    apply LinearMap.ext
    intro f
    have hf : f ∈ exactObservable M m := by rw [hO]; exact Submodule.mem_top
    change f x = f y
    refine Submodule.span_induction (p := fun g _ => g x = g y) ?_ (by simp)
      (fun g h _ _ hg hh => by simp [hg, hh]) (fun a g _ hg => by simp [hg]) hf
    rintro _ ⟨v, rfl⟩
    exact congrFun hxy v
  have hrow : Set.range (cutHankel p n m).row =
      T '' (Set.range fun u : Word A n => M.wordMap (List.ofFn u) M.start) := by
    rw [← Set.range_comp]
    congr 1
    funext u v
    change p (List.ofFn u ++ List.ofFn v) =
      M.readout (M.wordMap (List.ofFn v) (M.wordMap (List.ofFn u) M.start))
    rw [← M.wordMap_apply_append, M.eval]
  rw [Matrix.rank_eq_finrank_span_row, hrow, ← Submodule.map_span,
    ← exactReachable, hR, Submodule.map_top, LinearMap.finrank_range_of_inj hinj]

/-- The exact rank of a Hankel block is a lower bound on the dimension of every finite
quasi-realization. -/
theorem cutHankel_rank_le_model [Fintype A] [FiniteDimensional ℝ V]
    (M : LinearModel p V) (n m : ℕ) :
    (cutHankel p n m).rank ≤ Module.finrank ℝ V := by
  let T : V →ₗ[ℝ] (Word A m → ℝ) :=
    LinearMap.pi (fun v => M.readout.comp (M.wordMap (List.ofFn v)))
  have hle : Submodule.span ℝ (Set.range (cutHankel p n m).row) ≤ LinearMap.range T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    refine ⟨M.wordMap (List.ofFn u) M.start, ?_⟩
    funext v
    change M.readout (M.wordMap (List.ofFn v) (M.wordMap (List.ofFn u) M.start)) =
      p (List.ofFn u ++ List.ofFn v)
    rw [← M.wordMap_apply_append, M.eval]
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le T)

/-- A rank-27 Hankel block needs complex psd factors of at least size six. -/
theorem cutHankel_psd_size_lower [Fintype A] {n m d : ℕ}
    (hRank : (cutHankel p n m).rank = 27) (h : HasPSDFactorization (cutHankel p n m) d) :
    6 ≤ d := by
  have hh := h.rank_le
  rw [hRank] at hh
  by_contra! hd
  interval_cases d <;> norm_num at hh

end FiniteMemory.Chains
