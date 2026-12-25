module

public import FiniteMemory.Noise.HiddenDiagonal
public import FiniteMemory.Chains.Example
public import FiniteMemory.Chains.NineLetterSeparation
public import FiniteMemory.Chains.Monotonicity

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Discussion

open Chains Noise Albert

/-- Bond dimensions for four sites, with one-dimensional ends and a single nonclassical central bond. -/
def fourSiteBonds : Bonds 4 where
  dim := ![1, 9, 12, 9, 1]
  positive := by
    intro t
    fin_cases t <;> decide

def nineLetterIndex : NineLetter ≃ Fin 9 := finProdFinEquiv

private theorem trace_basis_mul (i : Fin 9) (X : Square 9) :
    Matrix.trace (basisDensity i * X) = X i i := by
  simp [basisDensity, Matrix.trace, Matrix.diagonal_mul, Finset.sum_ite_eq']

private theorem trace_basis_basis (a b : NineLetter) :
    Matrix.trace (basisDensity (nineLetterIndex a) * basisDensity (nineLetterIndex b)) =
      if a = b then (1 : ℂ) else 0 := by
  rw [trace_basis_mul]
  simp [basisDensity, nineLetterIndex.injective.eq_iff]

noncomputable def fourSiteFirst (a : NineLetter) : RectCPMap 9 1 :=
  RectCPMap.measurePrepare (basisDensity (nineLetterIndex a))
    (basisDensity_psd _) 1 Matrix.PosSemidef.one

noncomputable def fourSiteSecond (Q : Word NineLetter 2 → Square 12)
    (hQ : ∀ w, (Q w).PosSemidef) (b : NineLetter) : RectCPMap 12 9 :=
  mixCP (fun a : NineLetter => RectCPMap.measurePrepare (Q ![a,b]) (hQ _)
      (basisDensity (nineLetterIndex a)) (basisDensity_psd _))
    (fun _ => 1) (fun _ => zero_le_one)

noncomputable def fourSiteThird (R : Word NineLetter 2 → Square 12)
    (hR : ∀ w, (R w).PosSemidef) (c : NineLetter) : RectCPMap 9 12 :=
  mixCP (fun d : NineLetter => RectCPMap.measurePrepare
      (basisDensity (nineLetterIndex d)) (basisDensity_psd _) (R ![c,d]) (hR _))
    (fun _ => 1) (fun _ => zero_le_one)

noncomputable def fourSiteFourth (d : NineLetter) : RectCPMap 1 9 :=
  RectCPMap.measurePrepare 1 Matrix.PosSemidef.one
    (basisDensity (nineLetterIndex d)) (basisDensity_psd _)

/-- LPS in CP form from one factorization of size twelve at the middle position. -/
noncomputable def fourSiteChain (Q R : Word NineLetter 2 → Square 12)
    (hQ : ∀ w, (Q w).PosSemidef) (hR : ∀ w, (R w).PosSemidef) :
    PositiveEndChain NineLetter fourSiteBonds where
  start := 1
  start_positive := Matrix.PosSemidef.one
  finish := 1
  finish_positive := Matrix.PosSemidef.one
  site t a := by
    refine Fin.cases ?_ (fun i => ?_) t
    · exact fourSiteFirst a
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact fourSiteSecond Q hQ a
      · refine Fin.cases ?_ (fun k => ?_) j
        · exact fourSiteThird R hR a
        · refine Fin.cases ?_ (fun h => Fin.elim0 h) k
          exact fourSiteFourth a

private theorem first_apply (a : NineLetter) :
    fourSiteFirst a (1 : Square 1) = basisDensity (nineLetterIndex a) := by
  simp [fourSiteFirst, Matrix.trace]

private theorem second_apply (Q : Word NineLetter 2 → Square 12)
    (hQ : ∀ w, (Q w).PosSemidef) (a b : NineLetter) :
    fourSiteSecond Q hQ b (basisDensity (nineLetterIndex a)) = Q ![a,b] := by
  classical
  change (∑ a' : NineLetter, (1 : ℂ) • (RectCPMap.measurePrepare (Q ![a',b]) (hQ _)
      (basisDensity (nineLetterIndex a')) (basisDensity_psd _)).map) (basisDensity (nineLetterIndex a)) = _
  simp only [LinearMap.sum_apply, one_smul]
  have h (a' : NineLetter) :
    (RectCPMap.measurePrepare (Q ![a',b]) (hQ _)
      (basisDensity (nineLetterIndex a')) (basisDensity_psd _)).map (basisDensity (nineLetterIndex a)) =
      (if a' = a then (1 : ℂ) else 0) • Q ![a',b] := by
    rw [show (RectCPMap.measurePrepare _ _ _ _).map (basisDensity (nineLetterIndex a)) =
      (RectCPMap.measurePrepare (Q ![a',b]) (hQ _) (basisDensity (nineLetterIndex a'))
        (basisDensity_psd _)) (basisDensity (nineLetterIndex a)) from rfl,
      RectCPMap.measurePrepare_apply, trace_basis_basis a' a]
  simp_rw [h]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ hne
    simp [hne]
  · simp

private theorem third_fourth_apply (R : Word NineLetter 2 → Square 12)
    (hR : ∀ w, (R w).PosSemidef) (c d : NineLetter) (X : Square 12) :
    fourSiteFourth d (fourSiteThird R hR c X) =
      Matrix.trace (R ![c,d] * X) • (1 : Square 1) := by
  classical
  rw [fourSiteFourth, RectCPMap.measurePrepare_apply, trace_basis_mul]
  congr 1
  change ((∑ d' : NineLetter, (1 : ℂ) • (RectCPMap.measurePrepare
    (basisDensity (nineLetterIndex d')) (basisDensity_psd _) (R ![c,d']) (hR _)).map) X)
      (nineLetterIndex d) (nineLetterIndex d) = _
  simp only [LinearMap.sum_apply, one_smul, Matrix.sum_apply]
  have h (d' : NineLetter) :
      ((RectCPMap.measurePrepare (basisDensity (nineLetterIndex d')) (basisDensity_psd _)
        (R ![c,d']) (hR _)).map X) (nineLetterIndex d) (nineLetterIndex d) =
        if d' = d then Matrix.trace (R ![c,d'] * X) else 0 := by
    rw [show (RectCPMap.measurePrepare _ _ _ _).map X =
      (RectCPMap.measurePrepare (basisDensity (nineLetterIndex d')) (basisDensity_psd _)
        (R ![c,d']) (hR _)) X from rfl, RectCPMap.measurePrepare_apply]
    by_cases he : d' = d
    · subst d'
      simp [basisDensity]
    · have he' : nineLetterIndex d ≠ nineLetterIndex d' := fun eq => he (nineLetterIndex.injective eq.symm)
      simp [basisDensity, he, he']
  simp_rw [h]
  rw [Finset.sum_eq_single d]
  · simp
  · intro d' _ hne
    simp [hne]
  · simp

private theorem chronological_split (w : Word NineLetter 4) :
    List.ofFn w = List.ofFn (![w 0, w 1] : Word NineLetter 2) ++
      List.ofFn (![w 2, w 3] : Word NineLetter 2) := by
  have he : w = ![w 0, w 1, w 2, w 3] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [he]
  simp [List.ofFn_succ]

theorem fourSiteChain_weight (Q R : Word NineLetter 2 → Square 12)
    (hQ : ∀ w, (Q w).PosSemidef) (hR : ∀ w, (R w).PosSemidef)
    (w : Word NineLetter 4) :
    (fourSiteChain Q R hQ hR).weight w =
      (Matrix.trace (Q ![w 0,w 1] * R ![w 2,w 3])).re := by
  change (Matrix.trace ((1 : Square 1) * fourSiteFourth (w 3)
    (fourSiteThird R hR (w 2) (fourSiteSecond Q hQ (w 1)
      (fourSiteFirst (w 0) (1 : Square 1)))))).re = _
  rw [one_mul, first_apply, second_apply, third_fourth_apply, Matrix.trace_smul,
    Matrix.trace_mul_comm]
  simp [Matrix.trace]

/-- The nine-letter process from the maximally mixed state `e/3` has at four sites a normalized
LPS in CP form with bond dimensions 1, 9, 12, 9, 1. -/
theorem nineLetter_fourSite_normalized :
    ∃ C : PositiveEndChain NineLetter fourSiteBonds,
      C.IsNormalized ∧ C.Reproduces (nineLetterDistribution 4).mass := by
  obtain ⟨Q, R, hQ, hR, hQR⟩ := nineLetter_cut_psd_twelve 2 2
  let C := fourSiteChain Q R hQ hR
  apply PositiveEndChain.exists_normalized_same_bonds C (nineLetterDistribution 4)
  intro w
  rw [fourSiteChain_weight]
  exact (hQR ![w 0, w 1] ![w 2, w 3]).trans (congrArg nineLetterLaw (chronological_split w).symm)

theorem fourSiteBonds_maxDim : fourSiteBonds.maxDim = 12 := by decide

/-- The nine-letter marginal at each length 1 through 4 has an LPS in CP form of
bond dimension at most twelve. -/
theorem nineLetter_leastBond_le_twelve_of_le_four {L : ℕ} (hL : 1 ≤ L) (h4 : L ≤ 4) :
    leastBond hL (nineLetterDistribution L).mass (nineLetterDistribution L).nonnegative ≤ 12 := by
  obtain ⟨C, _, hC⟩ := nineLetter_fourSite_normalized
  have hfit : ChainFits (nineLetterDistribution 4).mass 12 :=
    ⟨fourSiteBonds, C, fourSiteBonds_maxDim.le, hC⟩
  let j : Fin 5 := ⟨L, Nat.lt_succ_of_le h4⟩
  have hj := chainFits_prefix (nineLetterDistribution 4) hfit j
  rw [prefixMarginal_eq_of_consistent nineLetterDistribution
    (fun n => WordLaw.distributionAt_dropLast _ _ n)] at hj
  obtain ⟨D, Dchain, hD, _, hDFit⟩ := hj
  exact leastBond_le_of_fits hL _ ⟨D, Dchain, hD, hDFit⟩

end FiniteMemory.Discussion
