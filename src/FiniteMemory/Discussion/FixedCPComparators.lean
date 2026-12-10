module

public import FiniteMemory.Chains.StationaryStream
public import FiniteMemory.Corner.MatrixCP
public import StationaryLinearCPModels

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open FiniteMemory.Chains AlbertSequential

namespace FiniteMemory.Discussion

variable {A : Type*} {d : ℕ}

/-- A single initial state and one CP map per letter, represented by Choi matrices. -/
abbrev FixedCPData (A : Type*) (d : ℕ) := RawFiniteCPModel d Unit Unit (fun _ => A)

def fixedChoiStream (R : FixedCPData A d) : StreamChoiData A d := (R.1, fun _ => R.2 ())

def fixedCPLetter (R : FixedCPData A d) (a : A) : MatrixMap d :=
  (choiLinearMap (R.2 () a)).toContinuousLinearMap

theorem fixedCPLetter_cp [Fintype A] (R : FixedCPData A d) (hR : IsNormalizedFiniteCPModel R) (a : A) :
    IsCP (fixedCPLetter R a) :=
  (choi_positive_iff_completelyPositive _).mp (hR.2.1 () a)

theorem fixedCPWord_positive [Fintype A] (R : FixedCPData A d) (hR : IsNormalizedFiniteCPModel R)
    (w : List A) (X : ComplexMatrix d) (hX : X.PosSemidef) :
    (wordMap (fixedCPLetter R) w X).PosSemidef := by
  induction w generalizing X with
  | nil => exact hX
  | cons a w ih => exact ih _ ((fixedCPLetter_cp R hR a).pos hX)

def fixedCPWordLaw [Fintype A] (R : FixedCPData A d) (hR : IsNormalizedFiniteCPModel R) :
    WordLaw A where
  weight w := matrixTrace (wordMap (fixedCPLetter R) w (R.1 ()))
  empty := congrArg Complex.re (hR.1 ()).2
  nonneg w := matrixTrace_nonneg (fixedCPWord_positive R hR w _ (hR.1 ()).1)

theorem fixedCPWordLaw_normalized [Fintype A] (R : FixedCPData A d) (hR : IsNormalizedFiniteCPModel R) :
    (fixedCPWordLaw R hR).Normalized := by
  intro w
  let X := wordMap (fixedCPLetter R) w (R.1 ())
  have he := congrArg Complex.re ((choiModelToLinearCP_normalized R hR).2.2 () X)
  simp only [LinearMap.sum_apply, Matrix.trace_sum, Complex.re_sum, choiModelToLinearCP] at he
  change (∑ a, matrixTrace (wordMap (fixedCPLetter R) (w ++ [a]) (R.1 ()))) = matrixTrace X
  simp only [wordMap_append, wordMap_singleton, mul_apply_eq_comp, ← show
    (wordMap (fixedCPLetter R) w) (R.1 ()) = X from rfl]
  exact he

def fixedCPDistribution [Fintype A] (R : FixedCPData A d) (hR : IsNormalizedFiniteCPModel R)
    (n : ℕ) : Distribution (Word A n) :=
  WordLaw.distributionAt (fixedCPWordLaw R hR) (fixedCPWordLaw_normalized R hR) n

theorem fixedCPDistribution_dropLast [Fintype A] (R : FixedCPData A d)
    (hR : IsNormalizedFiniteCPModel R) (n : ℕ) :
    dropLast (fixedCPDistribution R hR (n+1)) = fixedCPDistribution R hR n :=
  WordLaw.distributionAt_dropLast _ _ _

def fixedCPComparators [Fintype A] (n : ℕ) (d : ℕ) : Set (Distribution (Word A n)) :=
  {P | ∃ (R : FixedCPData A d) (hR : IsNormalizedFiniteCPModel R), P = fixedCPDistribution R hR n}

theorem fixedChoiStream_branch (R : FixedCPData A d) (s : ℕ) (w : List A) (X : ComplexMatrix d) :
    streamBranch (fixedChoiStream R) s w X = wordMap (fixedCPLetter R) w X := by
  induction w generalizing s X with
  | nil => rfl
  | cons a w ih => exact ih (s+1) (fixedCPLetter R a X)

theorem continuous_fixedChoiStream : Continuous (fixedChoiStream (A := A) (d := d)) :=
  continuous_fst.prodMk (continuous_pi fun _ => (continuous_apply ()).comp continuous_snd)

theorem compact_fixedCPComparators [Fintype A] (n : ℕ) (d : ℕ) :
    IsCompact (Distribution.mass '' fixedCPComparators (A := A) n d) := by
  let f (R : FixedCPData A d) (w : Word A n) := streamProbability (fixedChoiStream R) (List.ofFn w)
  have hf : Continuous f := continuous_pi fun w =>
    (continuous_streamProbability (List.ofFn w)).comp continuous_fixedChoiStream
  have hmass (R : FixedCPData A d) (hR : IsNormalizedFiniteCPModel R) :
      (fixedCPDistribution R hR n).mass = f R := by
    funext w
    exact congrArg matrixTrace ((fixedChoiStream_branch R 0 (List.ofFn w) (R.1 ())).symm)
  have he : Distribution.mass '' fixedCPComparators (A := A) n d =
      f '' {R | IsNormalizedFiniteCPModel R} := by
    ext p
    constructor
    · rintro ⟨_, ⟨R, hR, rfl⟩, rfl⟩
      exact ⟨R, hR, (hmass R hR).symm⟩
    · rintro ⟨R, hR, rfl⟩
      exact ⟨_, ⟨R, hR, rfl⟩, hmass R hR⟩
  rw [he]
  exact (isCompact_normalized_finiteCPModels d Unit Unit (fun _ => A)).image hf

theorem nonempty_fixedCPComparators [Fintype A] [Nonempty A] (n : ℕ) (hd : 0 < d) :
    (fixedCPComparators (A := A) n d).Nonempty := by
  classical
  let a₀ := Classical.choice (inferInstance : Nonempty A)
  let R : RawStationaryLinearCPModel d Unit Unit (fun _ => A) :=
    (fun _ => PositiveEndChain.referenceDensity hd, fun _ a =>
      if a = a₀ then LinearMap.id else 0)
  have hn : IsNormalizedStationaryLinearCPModel R := by
    refine ⟨fun _ => ⟨PositiveEndChain.referenceDensity_positive _, Matrix.trace_single_eq_same _ _⟩,
      fun _ a => ?_, fun _ X => ?_⟩
    · change IsCompletelyPositiveMatrixMap (⇑(if a = a₀ then LinearMap.id else 0))
      split_ifs with h
      · exact IsCP.one (d := d)
      · exact fun _ _ _ => Matrix.PosSemidef.zero
    · rw [LinearMap.sum_apply]
      change Matrix.trace (∑ a : A, (if a = a₀ then LinearMap.id else 0) X) = X.trace
      have he (a : A) : (if a = a₀ then LinearMap.id else 0 : ComplexMatrix d →ₗ[ℂ] ComplexMatrix d) X =
          if a = a₀ then X else 0 := by split_ifs <;> rfl
      simp [he]
  exact ⟨_, linearCPModelToChoi R, linearCPModelToChoi_normalized R hn, rfl⟩

/-- Distributions of normalized CP realizations of dimension `d` stay in that class after
conditioning on any nonzero prefix. -/
theorem stableNextBlock_fixedCPComparators [Fintype A] (d : ℕ) :
    StableNextBlock (A := A) (fun n => fixedCPComparators n d) := by
  intro L k P hP _ j u hp
  obtain ⟨R, hR, rfl⟩ := hP
  let F n := fixedCPDistribution R hR n
  let r := j.val*k
  let x : Word A r := blockWordEquiv A j.val k u
  let Y := wordMap (fixedCPLetter R) (List.ofFn x) (R.1 ())
  let p := matrixTrace Y
  have hprefix (q : Fin (L/k+1)) :
      prefixMarginal (L/k) (wholeBlocks (F L) k) q =
        (F (q.val*k)).reindex (blockWordEquiv A q.val k) := by
    rw [wholeBlocks_prefix_eq, prefixMarginal_eq_of_consistent F
      (fixedCPDistribution_dropLast R hR)]
  have hden : dropLast (prefixMarginal (L/k) (wholeBlocks (F L) k) j.succ) u = p := by
    rw [dropLast_prefix_succ, hprefix]
    rfl
  have hpos : 0 < p := hden ▸ hp
  have hY := fixedCPWord_positive R hR (List.ofFn x) _ (hR.1 ()).1
  have htrace : Matrix.trace Y = (p : ℂ) := Complex.ext rfl
    (Complex.nonneg_iff.mp hY.trace_nonneg).2.symm
  let R' : FixedCPData A d := (fun _ => ((p⁻¹ : ℝ) : ℂ) • Y, R.2)
  have hR' : IsNormalizedFiniteCPModel R' := by
    refine ⟨fun _ => ⟨hY.smul (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hpos.le, rfl⟩), ?_⟩, hR.2⟩
    change Matrix.trace (((p⁻¹ : ℝ) : ℂ) • Y) = 1
    rw [Matrix.trace_smul, htrace, smul_eq_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  refine ⟨R', hR', ?_⟩
  apply Distribution.ext_mass
  funext v
  change prefixMarginal (L/k) (wholeBlocks (F L) k) j.succ (Fin.snoc u v) /
      dropLast (prefixMarginal (L/k) (wholeBlocks (F L) k) j.succ) u =
    matrixTrace (wordMap (fixedCPLetter R) (List.ofFn v) (((p⁻¹ : ℝ) : ℂ) • Y))
  rw [hden, hprefix]
  change matrixTrace (wordMap (fixedCPLetter R)
      (List.ofFn (blockWordEquiv A (j.val+1) k (Fin.snoc u v))) (R.1 ())) / p = _
  rw [blockWordEquiv_snoc]
  have he : List.ofFn (joinWords x v ∘ Fin.cast (Nat.succ_mul j.val k)) =
      List.ofFn x ++ List.ofFn v := by
    rw [List.ofFn_congr (Nat.succ_mul j.val k)]
    have hc : (fun i : Fin (j.val*k+k) => (joinWords x v ∘ Fin.cast (Nat.succ_mul j.val k))
        (Fin.cast (Nat.succ_mul j.val k).symm i)) = joinWords x v := by
      funext i
      rfl
    rw [hc]
    exact List.ofFn_fin_append _ _
  rw [he, wordMap_append, mul_apply_eq_comp, map_smul]
  unfold matrixTrace
  rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

end FiniteMemory.Discussion
