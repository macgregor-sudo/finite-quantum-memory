module

public import FiniteMemory.Chains.Defs

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains

namespace RectCPMap

private theorem kraus_smul {m n : ℕ} (r : ℝ) (hr : 0 ≤ r) (K : List (Rect m n))
    (X : Square n) :
    AlbertSequential.rectangularKrausAction (K.map fun V => (Real.sqrt r : ℂ) • V) X =
      (r : ℂ) • AlbertSequential.rectangularKrausAction K X := by
  induction K with
  | nil => simp
  | cons V K ih =>
    simp only [List.map_cons, AlbertSequential.rectangularKrausAction_cons,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, ih, ← mul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hr]

/-- Nonnegative scalar multiplication preserves rectangular complete positivity. -/
noncomputable def rescale {m n : ℕ} (r : ℝ) (hr : 0 ≤ r) (T : RectCPMap m n) : RectCPMap m n where
  map := (r : ℂ) • T.map
  isCP := by
    obtain ⟨K, hK⟩ := T.isCP
    refine ⟨K.map (fun V => (Real.sqrt r : ℂ) • V), fun X => ?_⟩
    change (r : ℂ) • T.map X = _
    rw [hK, kraus_smul r hr]

@[simp] theorem rescale_apply {m n : ℕ} (r : ℝ) (hr : 0 ≤ r) (T : RectCPMap m n)
    (X : Square n) : T.rescale r hr X = (r : ℂ) • T X := rfl

theorem ext_map {m n : ℕ} {S T : RectCPMap m n} (h : ∀ X, S X = T X) : S = T := by
  cases S
  cases T
  congr
  apply LinearMap.ext h

end RectCPMap

namespace PositiveEndChain

variable {A : Type*} {L : ℕ} {D : Bonds L}

/-- Multiply every occurrence of a letter's map by its assigned nonnegative factor. -/
noncomputable def rescaleLetters (C : PositiveEndChain A D) (r : A → ℝ) (hr : ∀ a, 0 ≤ r a) :
    PositiveEndChain A D :=
  { C with site := fun t a => (C.site t a).rescale (r a) (hr a) }

theorem reached_rescale (C : PositiveEndChain A D) (r : A → ℝ) (hr : ∀ a, 0 ≤ r a)
    (w : Word A L) (n : ℕ) (hn : n ≤ L) :
    (C.rescaleLetters r hr).reached w n hn =
      (∏ i : Fin n, (r (w (Fin.castLE hn i)) : ℂ)) • C.reached w n hn := by
  induction n with
  | zero =>
    change C.start = (∏ i : Fin 0, (r (w (Fin.castLE hn i)) : ℂ)) • C.start
    rw [Fin.prod_univ_zero, one_smul]
  | succ n ih =>
    let t : Fin L := ⟨n, Nat.lt_of_succ_le hn⟩
    change (C.site t (w t)).rescale (r (w t)) (hr (w t))
        ((C.rescaleLetters r hr).reached w n (Nat.le_of_succ_le hn)) =
      (∏ i : Fin (n+1), (r (w (Fin.castLE hn i)) : ℂ)) •
        C.site t (w t) (C.reached w n (Nat.le_of_succ_le hn))
    rw [ih, Fin.prod_univ_castSucc, RectCPMap.rescale_apply]
    change (r (w t) : ℂ) • (C.site t (w t)).map (_ • _) = _
    rw [map_smul, smul_smul, mul_comm (r (w t) : ℂ)]
    rfl

theorem weight_rescale (C : PositiveEndChain A D) (r : A → ℝ) (hr : ∀ a, 0 ≤ r a)
    (w : Word A L) :
    (C.rescaleLetters r hr).weight w = (∏ i, r (w i)) * C.weight w := by
  have h := reached_rescale C r hr w L le_rfl
  change (C.rescaleLetters r hr).reachedLast w = (∏ i : Fin L, (r (w i) : ℂ)) • C.reachedLast w at h
  unfold weight
  change (Matrix.trace (C.finish * (C.rescaleLetters r hr).reachedLast w)).re = _
  rw [h, Matrix.mul_smul, Matrix.trace_smul]
  change (((∏ i : Fin L, (r (w i) : ℂ)) : ℂ) * _).re = _
  have hc : Complex.ofReal (∏ i : Fin L, r (w i)) = ∏ i, (r (w i) : ℂ) :=
    map_prod Complex.ofRealHom _ _
  rw [← hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem rescaleLetters_inverse (C : PositiveEndChain A D) (r : A → ℝ) (hr : ∀ a, 0 < r a) :
    (C.rescaleLetters r (fun a => (hr a).le)).rescaleLetters (fun a => (r a)⁻¹)
      (fun a => inv_nonneg.mpr (hr a).le) = C := by
  cases C with
  | mk start hs finish hf site =>
    unfold rescaleLetters
    congr 1
    funext t a
    apply RectCPMap.ext_map
    intro X
    simp only [RectCPMap.rescale_apply, smul_smul, ← Complex.ofReal_mul]
    rw [inv_mul_cancel₀ (hr a).ne', Complex.ofReal_one, one_smul]

/-- The weighted marginal of the recorded random-setting experiment. -/
noncomputable def weightedTable (p : Word A L → ℝ) (r : A → ℝ) (w : Word A L) : ℝ :=
  (∏ i, r (w i)) * p w

/-- Positive letter weights give a bijection between the LPS that reproduce `p` and
those that reproduce the weighted function, at fixed bond dimensions. -/
noncomputable def weightedEquiv (p : Word A L → ℝ) (r : A → ℝ) (hr : ∀ a, 0 < r a) :
    {C : PositiveEndChain A D // C.Reproduces p} ≃
      {C : PositiveEndChain A D // C.Reproduces (weightedTable p r)} where
  toFun C := ⟨C.val.rescaleLetters r (fun a => (hr a).le), fun w => by
    rw [weight_rescale, C.property w]; rfl⟩
  invFun C := ⟨C.val.rescaleLetters (fun a => (r a)⁻¹) (fun a => inv_nonneg.mpr (hr a).le), fun w => by
    rw [weight_rescale, C.property w, weightedTable, ← mul_assoc, ← Finset.prod_mul_distrib]
    simp [inv_mul_cancel₀ (hr _).ne']⟩
  left_inv C := Subtype.ext (rescaleLetters_inverse C.val r hr)
  right_inv C := Subtype.ext (by
    simpa only [inv_inv] using rescaleLetters_inverse C.val (fun a => (r a)⁻¹)
      (fun a => inv_pos.mpr (hr a)))

theorem rescaleSettings_normalized {M : Type*} {O : M → Type*} [Fintype M] [∀ m, Fintype (O m)]
    (C : PositiveEndChain (Sigma O) D) (π : M → ℝ) (hπ : ∀ m, 0 ≤ π m)
    (hsum : ∑ m, π m = 1) (hC : C.IsNormalizedForSettings) :
    (C.rescaleLetters (fun a => π a.1) (fun a => hπ a.1)).IsNormalized := by
  refine ⟨hC.1, hC.2.1, fun t X => ?_⟩
  change (∑ a : Sigma O, Matrix.trace ((C.site t a).rescale (π a.1) (hπ a.1) X)) = _
  rw [Fintype.sum_sigma]
  simp only [RectCPMap.rescale_apply, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum, hC.2.2]
  have hc : Complex.ofReal (∑ m, π m) = ∑ m, (π m : ℂ) :=
    map_sum Complex.ofRealHom _ _
  rw [← Finset.sum_mul, ← hc, hsum]
  simp

end PositiveEndChain
end FiniteMemory.Chains
