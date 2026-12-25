module

public import FiniteMemory.Chains.AlbertTV
public import FiniteMemory.Chains.Recurrence

@[expose] public section

open scoped BigOperators ComplexOrder Matrix
open Filter Topology

namespace FiniteMemory.Chains

open AlbertSequential

variable {A : Type*} {d : ℕ}

abbrev StreamChoiData (A : Type*) (d : ℕ) :=
  RawFiniteCPModel d Unit ℕ (fun _ => A)

/-- The map of a word on a finite segment of an infinite sequence, first letter first. -/
noncomputable def streamBranch (R : StreamChoiData A d) :
    ℕ → List A → Square d →ₗ[ℂ] Square d
  | _, [] => LinearMap.id
  | s, a::w => (streamBranch R (s+1) w).comp (choiLinearMap (R.2 s a))

noncomputable def streamProbability (R : StreamChoiData A d) (w : List A) : ℝ :=
  (Matrix.trace (streamBranch R 0 w (R.1 ()))).re

theorem streamBranch_append (R : StreamChoiData A d) (s : ℕ) (u v : List A) (X : Square d) :
    streamBranch R s (u ++ v) X = streamBranch R (s+u.length) v (streamBranch R s u X) := by
  induction u generalizing s X with
  | nil => rfl
  | cons a u ih =>
    change streamBranch R (s+1) (u++v) (choiAction (R.2 s a) X) =
      streamBranch R (s+(a::u).length) v (streamBranch R (s+1) u (choiAction (R.2 s a) X))
    rw [ih, List.length_cons, Nat.add_right_comm s 1 u.length, Nat.add_assoc]

theorem streamBranch_singleton (R : StreamChoiData A d) (s : ℕ) (a : A) (X : Square d) :
    streamBranch R s [a] X = choiAction (R.2 s a) X := rfl

theorem continuous_streamBranch (s : ℕ) (w : List A) :
    Continuous (fun z : StreamChoiData A d × Square d => streamBranch z.1 s w z.2) := by
  induction w generalizing s with
  | nil => exact continuous_snd
  | cons a w ih =>
    have hc : Continuous (fun z : StreamChoiData A d × Square d => z.1.2 s a) :=
      (continuous_apply a).comp ((continuous_apply s).comp (continuous_snd.comp continuous_fst))
    have ha := (continuous_choiAction d).comp (hc.prodMk continuous_snd)
    exact (ih (s+1)).comp (continuous_fst.prodMk ha)

theorem continuous_streamProbability (w : List A) :
    Continuous (fun R : StreamChoiData A d => streamProbability R w) := by
  have hr : Continuous (fun R : StreamChoiData A d => R.1 ()) :=
    (continuous_apply ()).comp continuous_fst
  have h := (continuous_streamBranch (d := d) 0 w).comp (continuous_id.prodMk hr)
  unfold streamProbability Matrix.trace Matrix.diag
  fun_prop

section

variable [Fintype A]

/-- Shift one site and replace the state by the unread post-measurement state. -/
noncomputable def streamShift (R : StreamChoiData A d) : StreamChoiData A d :=
  (fun _ => ∑ a, choiAction (R.2 0 a) (R.1 ()), fun n => R.2 (n+1))

theorem continuous_streamShift : Continuous (streamShift (A := A) (d := d)) := by
  unfold streamShift
  apply Continuous.prodMk
  · apply continuous_pi
    intro _
    apply continuous_finsetSum
    intro a _
    have hA : Continuous (fun R : StreamChoiData A d => R.2 0 a) :=
      (continuous_apply a).comp ((continuous_apply 0).comp continuous_snd)
    have hX : Continuous (fun R : StreamChoiData A d => R.1 ()) :=
      (continuous_apply ()).comp continuous_fst
    exact (continuous_choiAction d).comp (hA.prodMk hX)
  · apply continuous_pi
    intro n
    exact (continuous_apply (n+1)).comp continuous_snd

theorem streamShift_normalized (R : StreamChoiData A d) (h : IsNormalizedFiniteCPModel R) :
    IsNormalizedFiniteCPModel (streamShift R) := by
  refine ⟨fun _ => ⟨?_, ?_⟩, fun n a => h.2.1 (n+1) a, fun n => h.2.2 (n+1)⟩
  · apply Matrix.posSemidef_sum _
    intro a _
    let T : RectCPMap d d := ⟨choiLinearMap (R.2 0 a),
      (isRectCP_iff_rectAmplifiesPositive _).mpr
        ((choi_positive_iff_completelyPositive _).mp (h.2.1 0 a))⟩
    exact T.positive (h.1 ()).1
  · have htrace := (choiModelToLinearCP_normalized R h).2.2 0 (R.1 ())
    change Matrix.trace ((∑ a, choiLinearMap (R.2 0 a)) (R.1 ())) = _ at htrace
    rw [LinearMap.sum_apply] at htrace
    exact htrace.trans (h.1 ()).2

theorem streamBranch_shift (R : StreamChoiData A d) (s : ℕ) (w : List A) (X : Square d) :
    streamBranch (streamShift R) s w X = streamBranch R (s+1) w X := by
  induction w generalizing s X with
  | nil => rfl
  | cons a w ih =>
    change streamBranch (streamShift R) (s+1) w (choiAction (R.2 (s+1) a) X) =
      streamBranch R (s+1+1) w (choiAction (R.2 (s+1) a) X)
    exact ih _ _

theorem streamProbability_shift (R : StreamChoiData A d) (w : List A) :
    streamProbability (streamShift R) w = ∑ a, streamProbability R (a::w) := by
  unfold streamProbability
  rw [streamBranch_shift]
  change (Matrix.trace (streamBranch R 1 w (∑ a, choiAction (R.2 0 a) (R.1 ())))).re =
    ∑ a, (Matrix.trace (streamBranch R 1 w (choiAction (R.2 0 a) (R.1 ())))).re
  simp only [map_sum, Matrix.trace_sum, Complex.re_sum]

/-- The set of one-sided normalized LPS of bond dimension `d` that reproduce `p`. It is closed. -/
def stationaryStreamSet (p : WordLaw A) (d : ℕ) : Set (StreamChoiData A d) :=
  {R | IsNormalizedFiniteCPModel R ∧ ∀ w, streamProbability R w = p w}

theorem stationaryStreamSet_closed (p : WordLaw A) (d : ℕ) :
    IsClosed (stationaryStreamSet p d) := by
  let S : Set (StreamChoiData A d) := {R | IsNormalizedFiniteCPModel R}
  have he : stationaryStreamSet p d = S ∩
      ⋂ w : List A, {R | streamProbability R w = p w} := by ext R; simp [stationaryStreamSet, S]
  rw [he]
  exact (isCompact_normalized_finiteCPModels d Unit ℕ (fun _ => A)).isClosed.inter
    (isClosed_iInter (fun w => isClosed_eq (continuous_streamProbability w) continuous_const))

theorem stationaryStreamSet_compact (p : WordLaw A) (d : ℕ) :
    IsCompact (stationaryStreamSet p d) :=
  (isCompact_normalized_finiteCPModels d Unit ℕ (fun _ => A)).of_isClosed_subset
    (stationaryStreamSet_closed p d) (fun _ h => h.1)

theorem mapsTo_stationaryStreamSet (p : WordLaw A) (hp : p.Stationary) :
    Set.MapsTo (streamShift (A := A) (d := d)) (stationaryStreamSet p d) (stationaryStreamSet p d) := by
  intro R hR
  refine ⟨streamShift_normalized R hR.1, fun w => ?_⟩
  rw [streamProbability_shift]
  simp_rw [hR.2]
  exact hp w

/-- Extend a finite normalized Choi sequence beyond its length using its first site. -/
def extendChoiChain {n : ℕ} (R : ChainChoiData A (n+1) d) : StreamChoiData A d :=
  (R.1, fun t => if ht : t < n+1 then R.2 ⟨t, ht⟩ else R.2 0)

theorem extendChoiChain_normalized {n : ℕ} (R : ChainChoiData A (n+1) d)
    (hR : IsNormalizedFiniteCPModel R) : IsNormalizedFiniteCPModel (extendChoiChain R) := by
  refine ⟨hR.1, fun t a => ?_, fun t => ?_⟩
  · simp only [extendChoiChain]
    split
    · exact hR.2.1 _ a
    · exact hR.2.1 0 a
  · simp only [extendChoiChain]
    split
    · exact hR.2.2 _
    · exact hR.2.2 0

omit [Fintype A] in
theorem streamBranch_extendChoiChain {n : ℕ} {hd : 0 < d}
    (C : PositiveEndChain A (Bonds.uniform (n+1) d hd)) (j : ℕ) (hj : j ≤ n+1) (w : Word A j) :
    streamBranch (extendChoiChain (toChoiChain C)) 0 (List.ofFn w) C.start = C.forward j hj w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let R := extendChoiChain (toChoiChain C)
    let t : Fin (n+1) := ⟨j, Nat.lt_of_succ_le hj⟩
    have he : List.ofFn w = List.ofFn (Fin.init w) ++ [w (Fin.last j)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    let S : Square d := C.start
    change streamBranch R 0 (List.ofFn w) S = C.forward (j+1) hj w
    have hi : streamBranch R 0 (List.ofFn (Fin.init w)) S =
        C.forward j (Nat.le_of_succ_le hj) (Fin.init w) := ih _ _
    rw [he, streamBranch_append, List.length_ofFn, Nat.zero_add, streamBranch_singleton, hi]
    let T : Square d →ₗ[ℂ] Square d := (C.site t (w (Fin.last j))).map
    have hT : R.2 j (w (Fin.last j)) = linearMapChoi T := by
      change (if h : j < n+1 then (toChoiChain C).2 ⟨j,h⟩ else (toChoiChain C).2 0)
        (w (Fin.last j)) = _
      rw [dite_eq_left t.isLt]
      rfl
    change choiAction (R.2 j (w (Fin.last j))) (C.forward j (Nat.le_of_succ_le hj) (Fin.init w)) =
      T (C.forward j (Nat.le_of_succ_le hj) (Fin.init w))
    rw [hT]
    exact choiAction_linearMapChoi T (show Square d from C.forward j (Nat.le_of_succ_le hj) (Fin.init w))

/-- If for every length an LPS of bond dimension at most `d` reproduces the marginal of a normalized
function on words, then a one-sided normalized LPS of bond dimension `d` reproduces the function.
Subsequent shifts reproduce the same function when it is stationary. -/
theorem stationaryStreamSet_nonempty (p : WordLaw A) (hp : p.Normalized) (hd : 0 < d)
    (hfit : ∀ L, 1 ≤ L → ChainFits (WordLaw.distributionAt p hp L).mass d) :
    (stationaryStreamSet p d).Nonempty := by
  let F (n : ℕ) : Set (StreamChoiData A d) :=
    {R | IsNormalizedFiniteCPModel R ∧ ∀ w : List A, w.length ≤ n+1 → streamProbability R w = p w}
  have hF (n : ℕ) : IsClosed (F n) := by
    have he : F n = {R | IsNormalizedFiniteCPModel R} ∩
        ⋂ w : List A, ⋂ (_ : w.length ≤ n+1), {R | streamProbability R w = p w} := by
      ext R
      simp [F]
    rw [he]
    exact (isCompact_normalized_finiteCPModels d Unit ℕ (fun _ => A)).isClosed.inter
      (isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_eq (continuous_streamProbability w) continuous_const)
  have hFn (n : ℕ) : (F n).Nonempty := by
    let P := WordLaw.distributionAt p hp
    obtain ⟨C, hC, hr⟩ := exists_uniform_normalizedFit (P (n+1)) hd (hfit (n+1) (Nat.succ_pos n))
    let R := extendChoiChain (toChoiChain C)
    have ht := extendChoiChain_normalized _ (toChoiChain_normalized C hC)
    have he : C.prefixDistribution hC (n+1) le_rfl = P (n+1) := by
      apply Distribution.ext_mass
      funext w
      exact (C.weight_eq_prefixDistribution hC w).symm.trans (hr w)
    refine ⟨R, ht, fun w hw => ?_⟩
    let j : Fin (n+1+1) := ⟨w.length, Nat.lt_succ_of_le hw⟩
    have hj := congrArg (fun Q => prefixMarginal (n+1) Q j) he
    change prefixMarginal (n+1) (C.prefixDistribution hC (n+1) le_rfl) j =
      prefixMarginal (n+1) (P (n+1)) j at hj
    rw [C.prefixMarginal_prefixDistribution,
      prefixMarginal_eq_of_consistent P (WordLaw.distributionAt_dropLast p hp)] at hj
    unfold streamProbability
    change (Matrix.trace (streamBranch R 0 w C.start)).re = p w
    rw [← List.ofFn_get w, streamBranch_extendChoiChain]
    have hu := congrArg (fun Q : Distribution (Word A w.length) => Q.mass w.get) hj
    change (Matrix.trace (C.forward w.length hw w.get)).re = p (List.ofFn w.get) at hu
    exact hu
  have hm : ∀ n, F (n+1) ⊆ F n := by
    intro n R hR
    exact ⟨hR.1, fun w hw => hR.2 w (hw.trans (Nat.le_succ _))⟩
  have hc : IsCompact (F 0) :=
    (isCompact_normalized_finiteCPModels d Unit ℕ (fun _ => A)).of_isClosed_subset
      (hF 0) (fun _ h => h.1)
  obtain ⟨R, hr⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hm hFn hc hF
  refine ⟨R, (Set.mem_iInter.mp hr 0).1, fun w => ?_⟩
  exact (Set.mem_iInter.mp hr w.length).2 w (Nat.le_succ _)

end

end FiniteMemory.Chains
