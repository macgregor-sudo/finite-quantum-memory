module

public import FiniteMemory.Chains.ComparatorConditioning
public import FiniteMemory.Albert.Menus
public import NativeDensityCompactness

@[expose] public section

open scoped BigOperators

namespace FiniteMemory.Chains

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Albert

variable {A : Type*} [Fintype A]

omit [Fintype A] in
theorem list_ofFn_snoc {n : ℕ} (u : Word A n) (a : A) :
    List.ofFn (Fin.snoc u a) = List.ofFn u ++ [a] := by
  rw [List.ofFn_succ']
  simp [List.concat_eq_append, Fin.snoc_castSucc]

/-- A consistent function on lists gives the marginal of exactly the specified length. -/
noncomputable def WordLaw.distributionAt (p : WordLaw A) (hp : p.Normalized) (n : ℕ) :
    Distribution (Word A n) where
  mass w := p (List.ofFn w)
  nonnegative w := p.nonneg _
  sum_mass := by
    induction n with
    | zero =>
      rw [Finset.univ_unique, Finset.sum_singleton]
      exact p.empty
    | succ n ih =>
      rw [sum_snoc]
      have he (u : Word A n) : (∑ a : A, p (List.ofFn (Fin.snoc u a))) = p (List.ofFn u) := by
        simp_rw [list_ofFn_snoc]
        exact hp _
      simp_rw [he]
      exact ih

theorem WordLaw.distributionAt_dropLast (p : WordLaw A) (hp : p.Normalized) (n : ℕ) :
    dropLast (WordLaw.distributionAt p hp (n+1)) = WordLaw.distributionAt p hp n := by
  apply Distribution.ext_mass
  funext u
  change (∑ a : A, p (List.ofFn (Fin.snoc u a))) = p (List.ofFn u)
  simp_rw [list_ofFn_snoc]
  exact hp _

abbrev AlbertDensity := {x : Albert // IsDensity x}

noncomputable def albertDistribution (T : A → Module.End ℝ Albert)
    (hT : ∀ a x, IsPositive x → IsPositive (T a x))
    (htrace : ∀ x, ∑ a, albertTrace (T a x) = albertTrace x)
    (n : ℕ) (ρ : AlbertDensity) : Distribution (Word A n) :=
  WordLaw.distributionAt (lawFromPositiveLetters T hT ρ.val ρ.property)
    (fun w => by
      have h := htrace (wordMap T w ρ.val)
      change (∑ a, Jordan.Native.nativeTrace (wordMap T (w ++ [a]) ρ.val)) =
        Jordan.Native.nativeTrace (wordMap T w ρ.val)
      simp only [wordMap_append, wordMap_singleton, mul_apply_eq_comp, Jordan.Native.nativeTrace_apply]
      exact h) n

theorem albertDistribution_dropLast (T : A → Module.End ℝ Albert)
    (hT : ∀ a x, IsPositive x → IsPositive (T a x))
    (htrace : ∀ x, ∑ a, albertTrace (T a x) = albertTrace x)
    (n : ℕ) (ρ : AlbertDensity) :
    dropLast (albertDistribution T hT htrace (n+1) ρ) = albertDistribution T hT htrace n ρ :=
  WordLaw.distributionAt_dropLast _ _ _

theorem continuous_albertDistribution (T : A → Module.End ℝ Albert)
    (hT : ∀ a x, IsPositive x → IsPositive (T a x))
    (htrace : ∀ x, ∑ a, albertTrace (T a x) = albertTrace x)
    (hcont : ∀ a, Continuous (T a)) (n : ℕ) :
    Continuous fun ρ : AlbertDensity => (albertDistribution T hT htrace n ρ).mass := by
  have wc (w : List A) : Continuous (fun x : Albert => wordMap T w x) := by
    induction w with
    | nil => exact continuous_id
    | cons a w ih => exact ih.comp (hcont a)
  apply continuous_pi
  intro w
  have h : Continuous (fun ρ : AlbertDensity => albertTrace (wordMap T (List.ofFn w) ρ.val)) :=
    continuous_albertTrace.comp ((wc _).comp continuous_subtype_val)
  change Continuous fun ρ : AlbertDensity => Jordan.Native.nativeTrace (wordMap T (List.ofFn w) ρ.val)
  simp only [Jordan.Native.nativeTrace_apply]
  exact h

/-- Conditioning the positive normalized Albert process at any positive prefix
gives the same letter operators from a normalized state, boundary included. -/
theorem stableNextBlock_albertDistribution (T : A → Module.End ℝ Albert)
    (hT : ∀ a x, IsPositive x → IsPositive (T a x))
    (htrace : ∀ x, ∑ a, albertTrace (T a x) = albertTrace x) :
    StableNextBlock (fun n => Set.range (albertDistribution T hT htrace n)) := by
  intro L k P hP _ j u hp
  obtain ⟨ρ, rfl⟩ := hP
  let F n := albertDistribution T hT htrace n ρ
  let r := j.val*k
  let x : Word A r := blockWordEquiv A j.val k u
  let Y := wordMap T (List.ofFn x) ρ.val
  let p := albertTrace Y
  have hprefix (q : Fin (L/k+1)) :
      prefixMarginal (L/k) (wholeBlocks (F L) k) q =
        (F (q.val*k)).reindex (blockWordEquiv A q.val k) := by
    rw [wholeBlocks_prefix_eq, prefixMarginal_eq_of_consistent F
      (fun n => albertDistribution_dropLast T hT htrace n ρ)]
  have hden : dropLast (prefixMarginal (L/k) (wholeBlocks (F L) k) j.succ) u = p := by
    rw [dropLast_prefix_succ, hprefix]
    change Jordan.Native.nativeTrace Y = p
    exact Jordan.Native.nativeTrace_apply Y
  have hpos : 0 < p := hden ▸ hp
  have hY : IsPositive Y := by
    have hw (w : List A) (z : Albert) (hz : IsPositive z) : IsPositive (wordMap T w z) := by
      induction w generalizing z with
      | nil => exact hz
      | cons a w ih => exact ih _ (hT a _ hz)
    exact hw _ _ ρ.property.1
  let σ : AlbertDensity :=
    ⟨p⁻¹ • Y, isPositive_smul _ _ (inv_nonneg.mpr hpos.le) hY, by
      rw [albertTrace_smul]
      exact inv_mul_cancel₀ hpos.ne'⟩
  refine ⟨σ, ?_⟩
  apply Distribution.ext_mass
  funext v
  change Jordan.Native.nativeTrace (wordMap T (List.ofFn v) σ.val) =
    prefixMarginal (L/k) (wholeBlocks (F L) k) j.succ (Fin.snoc u v) /
      dropLast (prefixMarginal (L/k) (wholeBlocks (F L) k) j.succ) u
  rw [hden, hprefix]
  change Jordan.Native.nativeTrace (wordMap T (List.ofFn v) (p⁻¹ • Y)) =
    Jordan.Native.nativeTrace (wordMap T
      (List.ofFn (blockWordEquiv A (j.val+1) k (Fin.snoc u v))) ρ.val) / p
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
  rw [he, wordMap_append, mul_apply_eq_comp, map_smul, map_smul]
  change p⁻¹ * Jordan.Native.nativeTrace (wordMap T (List.ofFn v) Y) =
    Jordan.Native.nativeTrace (wordMap T (List.ofFn v) Y) / p
  ring

/-- If every start has some length at which the bond-dimension bound `d` fails,
compactness gives one block length for all starts and a positive attained total variation
gap. Repeating the
block estimate bounds total variation at any length. -/
theorem uniformAlbertVariationOf_chainExclusion [Nonempty A]
    (T : A → Module.End ℝ Albert) (hT : ∀ a x, IsPositive x → IsPositive (T a x))
    (htrace : ∀ x, ∑ a, albertTrace (T a x) = albertTrace x)
    (hcont : ∀ a, Continuous (T a)) {d : ℕ} (hd : 0 < d)
    (hexclude : ∀ ρ, ∃ n, 1 ≤ n ∧ ¬ ChainFits (albertDistribution T hT htrace n ρ).mass d) :
    ∃ k, 1 ≤ k ∧ (∀ ρ, ¬ ChainFits (albertDistribution T hT htrace k ρ).mass d) ∧
      ∃ δ, 0 < δ ∧ δ ≤ 1 ∧
      (∃ ρ q, ChainFits q.mass d ∧ (albertDistribution T hT htrace k ρ).totalVariation q = δ) ∧
      (∀ ρ q, ChainFits q.mass d → δ ≤ (albertDistribution T hT htrace k ρ).totalVariation q) ∧
      ∀ L ρ (q : Distribution (Word A L)), ChainFits q.mass d →
        1 - (1 - δ^2) ^ (((L/k : ℕ) : ℝ) / 2) ≤ (albertDistribution T hT htrace L ρ).totalVariation q := by
  let _ : CompactSpace AlbertDensity := isCompact_iff_compactSpace.mp isCompact_density_set
  let _ : Nonempty AlbertDensity := ⟨⟨tracialStart, tracialStart_density⟩⟩
  exact uniformVariationOf_chainExclusion (albertDistribution T hT htrace) hd
    (continuous_albertDistribution T hT htrace hcont) (albertDistribution_dropLast T hT htrace)
    (stableNextBlock_albertDistribution T hT htrace) hexclude

end FiniteMemory.Chains
