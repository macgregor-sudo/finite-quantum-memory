module

public import FiniteMemory.Chains.StationaryStream
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Metrizable.Basic

@[expose] public section

open scoped BigOperators ComplexOrder Matrix
open Filter Topology

namespace FiniteMemory.Chains

open AlbertSequential

variable {A : Type*} [Fintype A] {d : ℕ}

abbrev TwoSidedChoiData (A : Type*) (d : ℕ) :=
  RawFiniteCPModel d ℤ ℤ (fun _ => A)

omit [Fintype A] in
/-- The integer-indexed state and Choi coordinates carry a metrizable product topology. -/
theorem twoSidedChoiData_metrizable [Countable A] : TopologicalSpace.MetrizableSpace (TwoSidedChoiData A d) := by
  change TopologicalSpace.MetrizableSpace
    ((ℤ → Fin d → Fin d → ℂ) × (ℤ → A → (Fin d × Fin d) → (Fin d × Fin d) → ℂ))
  infer_instance

theorem isCompact_normalized_twoSidedChoiData :
    IsCompact {R : TwoSidedChoiData A d | IsNormalizedFiniteCPModel R} :=
  isCompact_normalized_finiteCPModels d ℤ ℤ (fun _ => A)

/-- Reindex a two-sided sequence of site maps from the specified position; the site at
index `s` acts between positions `s` and `s+1`. -/
def windowStream (R : TwoSidedChoiData A d) (s : ℤ) : StreamChoiData A d :=
  (fun _ => R.1 s, fun n => R.2 (s+(n:ℤ)))

omit [Fintype A] in
theorem continuous_windowStream (s : ℤ) :
    Continuous (fun R : TwoSidedChoiData A d => windowStream R s) := by
  unfold windowStream
  exact (continuous_pi (fun _ => (continuous_apply s).comp continuous_fst)).prodMk
    (continuous_pi (fun n => (continuous_apply (s+(n:ℤ))).comp continuous_snd))

/-- Consistency of the hidden states across consecutive unread steps. -/
def biFlow (R : TwoSidedChoiData A d) (s : ℤ) : Prop :=
  (∑ a, choiAction (R.2 s a) (R.1 s)) = R.1 (s+1)

theorem isClosed_biFlow (s : ℤ) : IsClosed {R : TwoSidedChoiData A d | biFlow R s} := by
  apply isClosed_eq _ ((continuous_apply (s+1)).comp continuous_fst)
  apply continuous_finsetSum
  intro a _
  have ha : Continuous (fun R : TwoSidedChoiData A d => R.2 s a) :=
    (continuous_apply a).comp ((continuous_apply s).comp continuous_snd)
  have hX : Continuous (fun R : TwoSidedChoiData A d => R.1 s) :=
    (continuous_apply s).comp continuous_fst
  exact (continuous_choiAction d).comp (ha.prodMk hX)

omit [Fintype A] in
theorem isClosed_biWord (p : WordLaw A) (s : ℤ) (w : List A) :
    IsClosed {R : TwoSidedChoiData A d | streamProbability (windowStream R s) w = p w} := by
  exact isClosed_eq ((continuous_streamProbability w).comp (continuous_windowStream s)) continuous_const

/-- The two-sided normalized LPS of bond dimension `d` that reproduce `p` at every position. Each
carries a state at every integer position. -/
def twoSidedSet (p : WordLaw A) (d : ℕ) : Set (TwoSidedChoiData A d) :=
  {R | IsNormalizedFiniteCPModel R ∧
    ∀ s : ℤ, biFlow R s ∧ ∀ w, streamProbability (windowStream R s) w = p w}

theorem twoSidedSet_closed (p : WordLaw A) (d : ℕ) : IsClosed (twoSidedSet p d) := by
  have he : twoSidedSet p d = {R | IsNormalizedFiniteCPModel R} ∩
      ⋂ s : ℤ, ({R | biFlow R s} ∩
        ⋂ w : List A, {R | streamProbability (windowStream R s) w = p w}) := by
    ext R
    simp [twoSidedSet]
  rw [he]
  exact (isCompact_normalized_finiteCPModels d ℤ ℤ (fun _ => A)).isClosed.inter
    (isClosed_iInter fun s => (isClosed_biFlow s).inter (isClosed_iInter fun w => isClosed_biWord p s w))

theorem twoSidedSet_compact (p : WordLaw A) (d : ℕ) : IsCompact (twoSidedSet p d) :=
  (isCompact_normalized_finiteCPModels d ℤ ℤ (fun _ => A)).of_isClosed_subset
    (twoSidedSet_closed p d) (fun _ h => h.1)

theorem streamShift_iterate_site (R : StreamChoiData A d) (k n : ℕ) :
    ((streamShift^[k]) R).2 n = R.2 (n+k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((streamShift^[k]) R).2 (n+1) = _
    rw [ih, Nat.add_right_comm n 1 k, Nat.add_assoc]

noncomputable def centerStream (R : StreamChoiData A d) (n : ℕ) : TwoSidedChoiData A d :=
  (fun s => ((streamShift^[(s+(n:ℤ)).toNat]) R).1 (), fun s => R.2 (s+(n:ℤ)).toNat)

theorem centerStream_window (R : StreamChoiData A d) (n : ℕ) (s : ℤ)
    (hs : -(n:ℤ) ≤ s) :
    windowStream (centerStream R n) s = (streamShift^[(s+(n:ℤ)).toNat]) R := by
  apply Prod.ext
  · funext u
    cases u
    rfl
  · funext k
    rw [streamShift_iterate_site]
    change R.2 (s+(k:ℤ)+(n:ℤ)).toNat = R.2 (k+(s+(n:ℤ)).toNat)
    have ht : (s+(k:ℤ)+(n:ℤ)).toNat = k+(s+(n:ℤ)).toNat := by
      rw [add_right_comm s (k:ℤ) (n:ℤ), Int.toNat_add_nat (by omega), Nat.add_comm]
    exact congrArg R.2 ht

theorem centerStream_flow (R : StreamChoiData A d) (n : ℕ) (s : ℤ)
    (hs : -(n:ℤ) ≤ s) : biFlow (centerStream R n) s := by
  let k := (s+(n:ℤ)).toNat
  have hk : (s+1+(n:ℤ)).toNat = k+1 := by dsimp [k]; omega
  change (∑ a, choiAction (R.2 k a) (((streamShift^[k]) R).1 ())) =
    ((streamShift^[(s+1+(n:ℤ)).toNat]) R).1 ()
  rw [hk, Function.iterate_succ_apply']
  change _ = ∑ a, choiAction (((streamShift^[k]) R).2 0 a) (((streamShift^[k]) R).1 ())
  simp only [streamShift_iterate_site, Nat.zero_add]

theorem centerStream_normalized (p : WordLaw A) (hp : p.Stationary)
    (R : StreamChoiData A d) (hR : R ∈ stationaryStreamSet p d) (n : ℕ) :
    IsNormalizedFiniteCPModel (centerStream R n) := by
  have hX (s : ℤ) : (streamShift^[(s+(n:ℤ)).toNat]) R ∈ stationaryStreamSet p d :=
    ((mapsTo_stationaryStreamSet p hp).iterate _) hR
  exact ⟨fun s => (hX s).1.1 (), fun s a => hR.1.2.1 _ a, fun s => hR.1.2.2 _⟩

/-- Extend a one-sided normalized LPS of a stationary function on words to all integer positions,
by a compact intersection over the finite past segments. -/
theorem twoSidedSet_nonempty (p : WordLaw A) (hp : p.Stationary)
    (hne : (stationaryStreamSet p d).Nonempty) : (twoSidedSet p d).Nonempty := by
  obtain ⟨R, hR⟩ := hne
  let F (n : ℕ) : Set (TwoSidedChoiData A d) :=
    {Z | IsNormalizedFiniteCPModel Z ∧
      ∀ s : ℤ, -(n:ℤ) ≤ s → biFlow Z s ∧ ∀ w, streamProbability (windowStream Z s) w = p w}
  have hF (n : ℕ) : IsClosed (F n) := by
    have he : F n = {Z | IsNormalizedFiniteCPModel Z} ∩
        ⋂ s : ℤ, ⋂ (_ : -(n:ℤ) ≤ s), ({Z | biFlow Z s} ∩
          ⋂ w : List A, {Z | streamProbability (windowStream Z s) w = p w}) := by
      ext Z
      simp [F]
    rw [he]
    exact (isCompact_normalized_finiteCPModels d ℤ ℤ (fun _ => A)).isClosed.inter
      (isClosed_iInter fun s => isClosed_iInter fun _ =>
        (isClosed_biFlow s).inter (isClosed_iInter fun w => isClosed_biWord p s w))
  have hn (n : ℕ) : (F n).Nonempty := by
    refine ⟨centerStream R n, centerStream_normalized p hp R hR n, fun s hs => ?_⟩
    refine ⟨centerStream_flow R n s hs, fun w => ?_⟩
    rw [centerStream_window R n s hs]
    exact (((mapsTo_stationaryStreamSet p hp).iterate _) hR).2 w
  have hm : ∀ n, F (n+1) ⊆ F n := by
    intro n Z hZ
    exact ⟨hZ.1, fun s hs => hZ.2 s (by omega)⟩
  have hc : IsCompact (F 0) :=
    (isCompact_normalized_finiteCPModels d ℤ ℤ (fun _ => A)).of_isClosed_subset
      (hF 0) (fun _ h => h.1)
  obtain ⟨Z, hZ⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hm hn hc hF
  refine ⟨Z, (Set.mem_iInter.mp hZ 0).1, fun s => ?_⟩
  exact (Set.mem_iInter.mp hZ s.natAbs).2 s (by omega)

omit [Fintype A] in
def twoSidedShift (R : TwoSidedChoiData A d) : TwoSidedChoiData A d :=
  (fun s => R.1 (s+1), fun s => R.2 (s+1))

omit [Fintype A] in
theorem continuous_twoSidedShift : Continuous (twoSidedShift (A := A) (d := d)) := by
  unfold twoSidedShift
  exact (continuous_pi fun s => (continuous_apply (s+1)).comp continuous_fst).prodMk
    (continuous_pi fun s => (continuous_apply (s+1)).comp continuous_snd)

theorem mapsTo_twoSidedSet (p : WordLaw A) :
    Set.MapsTo (twoSidedShift (A := A) (d := d)) (twoSidedSet p d) (twoSidedSet p d) := by
  intro R hR
  refine ⟨⟨fun s => hR.1.1 (s+1), fun s a => hR.1.2.1 (s+1) a, fun s => hR.1.2.2 (s+1)⟩,
    fun s => ⟨(hR.2 (s+1)).1, fun w => ?_⟩⟩
  have he : windowStream (twoSidedShift R) s = windowStream R (s+1) := by
    apply Prod.ext
    · rfl
    · funext n
      change R.2 (s+(n:ℤ)+1) = R.2 (s+1+(n:ℤ))
      rw [add_right_comm]
  rw [he]
  exact (hR.2 (s+1)).2 w

/-- If a one-sided normalized LPS of bond dimension `d` reproduces a stationary function on words,
then a recurrent two-sided normalized LPS of bond dimension `d` reproduces it. The rank of its state
at
position zero is maximal in a minimal subsystem of the six-step shift. -/
theorem exists_recurrentTwoSided_of_stream (p : WordLaw A) (hs : p.Stationary)
    (hstream : (stationaryStreamSet p d).Nonempty) :
    ∃ M : Set (TwoSidedChoiData A d),
      Minimal (· ∈ InvariantClosedWithin (twoSidedSet p d) (twoSidedShift^[6])) M ∧
      ∃ R ∈ M, (∀ Z ∈ M, (Z.1 0).rank ≤ (R.1 0).rank) ∧
        ∃ m : ℕ → ℕ, StrictMono m ∧ Tendsto (fun n => (twoSidedShift^[6])^[m n] R) atTop (𝓝 R) := by
  let _ : FirstCountableTopology (TwoSidedChoiData A d) := by
    change FirstCountableTopology
      ((ℤ → Fin d → Fin d → ℂ) × (ℤ → A → (Fin d × Fin d) → (Fin d × Fin d) → ℂ))
    infer_instance
  have hne := twoSidedSet_nonempty p hs hstream
  exact exists_maximalRecurrent ((continuous_twoSidedShift (A := A) (d := d)).iterate 6)
    (twoSidedSet_compact p d) (twoSidedSet_closed p d) hne
    ((mapsTo_twoSidedSet p).iterate 6) (fun R => (R.1 0).rank) (fun R _ => by
      simpa only [Fintype.card_fin] using (R.1 0).rank_le_card_width)

theorem exists_recurrentTwoSided (p : WordLaw A) (hp : p.Normalized) (hs : p.Stationary)
    (hd : 0 < d) (hfit : ∀ L, 1 ≤ L → ChainFits (WordLaw.distributionAt p hp L).mass d) :
    ∃ M : Set (TwoSidedChoiData A d),
      Minimal (· ∈ InvariantClosedWithin (twoSidedSet p d) (twoSidedShift^[6])) M ∧
      ∃ R ∈ M, (∀ Z ∈ M, (Z.1 0).rank ≤ (R.1 0).rank) ∧
        ∃ m : ℕ → ℕ, StrictMono m ∧ Tendsto (fun n => (twoSidedShift^[6])^[m n] R) atTop (𝓝 R) := by
  exact exists_recurrentTwoSided_of_stream p hs (stationaryStreamSet_nonempty p hp hd hfit)

end FiniteMemory.Chains
