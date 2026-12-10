module

public import FiniteMemory.Chains.UniformBonds
public import FiniteMemory.Chains.Monotonicity
public import ChoiParameterCompactness
public import StationaryLinearCPModels

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains

open AlbertSequential

variable {A : Type*} [Fintype A] {L d : ℕ}

abbrev ChainChoiData (A : Type*) (L d : ℕ) :=
  RawFiniteCPModel d Unit (Fin L) (fun _ => A)

def chainChoiState (R : ChainChoiData A L d) (w : Word A L) (n : ℕ) (hn : n ≤ L) :
    Square d :=
  runSites (V := fun _ => Square d) (R.1 ()) (fun t X => choiAction (R.2 t (w t)) X) n hn

noncomputable def chainChoiTable (R : ChainChoiData A L d) (w : Word A L) : ℝ :=
  (Matrix.trace (chainChoiState R w L le_rfl)).re

omit [Fintype A] in
theorem continuous_chainChoiState (w : Word A L) (n : ℕ) (hn : n ≤ L) :
    Continuous (fun R : ChainChoiData A L d => chainChoiState R w n hn) := by
  induction n with
  | zero => exact (continuous_apply ()).comp continuous_fst
  | succ n ih =>
    let t : Fin L := ⟨n, Nat.lt_of_succ_le hn⟩
    have ht : Continuous (fun R : ChainChoiData A L d => R.2 t (w t)) :=
      (continuous_apply (w t)).comp ((continuous_apply t).comp continuous_snd)
    exact (continuous_choiAction d).comp (ht.prodMk (ih (Nat.le_of_succ_le hn)))

omit [Fintype A] in
theorem continuous_chainChoiTable : Continuous (chainChoiTable (A := A) (L := L) (d := d)) := by
  apply continuous_pi
  intro w
  have h := continuous_chainChoiState (d := d) w L le_rfl
  unfold chainChoiTable Matrix.trace Matrix.diag
  fun_prop

noncomputable def ofChoiChain (hd : 0 < d) (R : ChainChoiData A L d)
    (hR : IsNormalizedFiniteCPModel R) : PositiveEndChain A (Bonds.uniform L d hd) where
  start := R.1 ()
  start_positive := (hR.1 ()).1
  finish := 1
  finish_positive := Matrix.PosSemidef.one
  site t a :=
    ⟨choiLinearMap (R.2 t a),
      (isRectCP_iff_rectAmplifiesPositive _).mpr
        ((choi_positive_iff_completelyPositive (R.2 t a)).mp (hR.2.1 t a))⟩

theorem ofChoiChain_normalized (hd : 0 < d) (R : ChainChoiData A L d)
    (hR : IsNormalizedFiniteCPModel R) : (ofChoiChain hd R hR).IsNormalized := by
  refine ⟨(hR.1 ()).2, rfl, fun t X => ?_⟩
  have h := (choiModelToLinearCP_normalized R hR).2.2 t X
  change Matrix.trace ((∑ a, choiLinearMap (R.2 t a)) (show Square d from X)) = Matrix.trace X at h
  rw [LinearMap.sum_apply, Matrix.trace_sum] at h
  exact h

theorem ofChoiChain_reached_eq (hd : 0 < d) (R : ChainChoiData A L d)
    (hR : IsNormalizedFiniteCPModel R) (w : Word A L) (n : ℕ) (hn : n ≤ L) :
    (ofChoiChain hd R hR).reached w n hn = chainChoiState R w n hn := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let t : Fin L := ⟨n, Nat.lt_of_succ_le hn⟩
    change choiAction (R.2 t (w t)) ((ofChoiChain hd R hR).reached w n (Nat.le_of_succ_le hn)) =
      choiAction (R.2 t (w t)) (chainChoiState R w n (Nat.le_of_succ_le hn))
    rw [ih]

theorem ofChoiChain_weight (hd : 0 < d) (R : ChainChoiData A L d)
    (hR : IsNormalizedFiniteCPModel R) (w : Word A L) :
    (ofChoiChain hd R hR).weight w = chainChoiTable R w := by
  unfold PositiveEndChain.weight PositiveEndChain.reachedLast chainChoiTable
  change (Matrix.trace (1 * (ofChoiChain hd R hR).reached w L le_rfl)).re = _
  rw [one_mul, ofChoiChain_reached_eq]
  rfl

noncomputable def toChoiChain {hd : 0 < d} (C : PositiveEndChain A (Bonds.uniform L d hd)) :
    ChainChoiData A L d :=
  linearCPModelToChoi ((fun _ => C.start), fun t a => (C.site t a).map)

theorem toChoiChain_normalized {hd : 0 < d} (C : PositiveEndChain A (Bonds.uniform L d hd))
    (hC : C.IsNormalized) : IsNormalizedFiniteCPModel (toChoiChain C) := by
  apply linearCPModelToChoi_normalized
  refine ⟨fun _ => ⟨C.start_positive, hC.1⟩,
    fun t a => (isRectCP_iff_rectAmplifiesPositive _).mp (C.site t a).isCP, fun t X => ?_⟩
  rw [LinearMap.sum_apply, Matrix.trace_sum]
  exact hC.2.2 t X

omit [Fintype A] in
theorem toChoiChain_reached_eq {hd : 0 < d} (C : PositiveEndChain A (Bonds.uniform L d hd))
    (w : Word A L) (n : ℕ) (hn : n ≤ L) :
    chainChoiState (toChoiChain C) w n hn = C.reached w n hn := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let t : Fin L := ⟨n, Nat.lt_of_succ_le hn⟩
    let T : Square d →ₗ[ℂ] Square d := (C.site t (w t)).map
    change choiAction (linearMapChoi T)
        (chainChoiState (toChoiChain C) w n (Nat.le_of_succ_le hn)) =
      T (C.reached w n (Nat.le_of_succ_le hn))
    rw [choiAction_linearMapChoi, ih]

theorem toChoiChain_weight {hd : 0 < d} (C : PositiveEndChain A (Bonds.uniform L d hd))
    (hC : C.IsNormalized) (w : Word A L) : chainChoiTable (toChoiChain C) w = C.weight w := by
  unfold chainChoiTable PositiveEndChain.weight PositiveEndChain.reachedLast
  rw [hC.2.1, one_mul, toChoiChain_reached_eq]
  rfl

/-- The probability distributions reproduced by normalized LPS in CP form with bond dimensions at
most `d`. -/
def chainComparators (A : Type*) [Fintype A] (L d : ℕ) : Set (Distribution (Word A L)) :=
  {P | ChainFits P.mass d}

theorem mass_image_chainComparators (hd : 0 < d) :
    Distribution.mass '' chainComparators A L d =
      chainChoiTable '' {R : ChainChoiData A L d | IsNormalizedFiniteCPModel R} := by
  ext p
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨C, hC, hfit⟩ := exists_uniform_normalizedFit P hd hP
    refine ⟨toChoiChain C, toChoiChain_normalized C hC, ?_⟩
    funext w
    rw [toChoiChain_weight C hC]
    exact hfit w
  · rintro ⟨R, hR, rfl⟩
    let C := ofChoiChain hd R hR
    let P := C.prefixDistribution (ofChoiChain_normalized hd R hR) L le_rfl
    have he (w : Word A L) : C.weight w = P w :=
      C.weight_eq_prefixDistribution (ofChoiChain_normalized hd R hR) w
    refine ⟨P, ⟨_, C, Bonds.maxDim_le.mpr (fun _ => le_rfl), he⟩, ?_⟩
    funext w
    exact (he w).symm.trans (ofChoiChain_weight hd R hR w)

theorem compact_chainComparators (hd : 0 < d) :
    IsCompact (Distribution.mass '' chainComparators A L d) := by
  rw [mass_image_chainComparators hd]
  exact (isCompact_normalized_finiteCPModels d Unit (Fin L) (fun _ => A)).image
    continuous_chainChoiTable

theorem nonempty_chainComparators [Nonempty A] (hd : 0 < d) :
    (chainComparators A L d).Nonempty := by
  classical
  let a₀ := Classical.choice (inferInstance : Nonempty A)
  let C : PositiveEndChain A (Bonds.uniform L d hd) :=
    { start := PositiveEndChain.referenceDensity hd
      start_positive := PositiveEndChain.referenceDensity_positive _
      finish := 1
      finish_positive := Matrix.PosSemidef.one
      site := fun _ a => RectCPMap.ofKraus (if a = a₀ then [(1 : Square d)] else []) }
  have hC : C.IsNormalized := by
    refine ⟨Matrix.trace_single_eq_same _ _, rfl, fun t X => ?_⟩
    have hK (Y : Square d) : AlbertSequential.rectangularKrausAction [(1 : Square d)] Y = Y := by
      simp [AlbertSequential.rectangularKrausAction_cons, Matrix.conjTranspose_one]
    have he (a : A) : Matrix.trace (C.site t a X) = if a = a₀ then Matrix.trace X else 0 := by
      by_cases h : a = a₀
      · simp [C, h]
        exact congrArg (fun M : Square d => Matrix.trace M) (hK X)
      · simp [C, h]
    simp [he]
  refine ⟨C.prefixDistribution hC L le_rfl, ⟨_, C, Bonds.maxDim_le.mpr (fun _ => le_rfl), ?_⟩⟩
  intro w
  exact C.weight_eq_prefixDistribution hC w

theorem chainComparators_dropLast {P : Distribution (Word A (L+1))}
    (h : P ∈ chainComparators A (L+1) d) : dropLast P ∈ chainComparators A L d := by
  have he := chainFits_prefix P h (Fin.last L).castSucc
  rw [prefix_castSucc, prefix_last] at he
  obtain ⟨D, C, hD, _, hC⟩ := he
  exact ⟨D, C, hD, hC⟩

end FiniteMemory.Chains
