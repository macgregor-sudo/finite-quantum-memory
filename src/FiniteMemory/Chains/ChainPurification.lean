module

public import FiniteMemory.Chains.Purification
public import FiniteMemory.Chains.SettingWeights

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains

section

variable {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ} {D : Bonds L}

namespace PositiveEndChain

noncomputable def chosenKraus (C : PositiveEndChain A D) (t : Fin L) (a : A) :
    List (Rect (D.dim t.succ) (D.dim t.castSucc)) :=
  (C.site t a).isCP.choose

omit [Fintype A] [DecidableEq A] in
theorem chosenKraus_apply (C : PositiveEndChain A D) (t : Fin L) (a : A)
    (X : Square (D.dim t.castSucc)) :
    C.site t a X = AlbertSequential.rectangularKrausAction (C.chosenKraus t a) X :=
  (C.site t a).isCP.choose_spec X

abbrev TaggedKraus (C : PositiveEndChain A D) (t : Fin L) :=
  Σ a : A, Fin (C.chosenKraus t a).length

noncomputable def taggedTensor (C : PositiveEndChain A D) (t : Fin L) (a : A)
    (i : C.TaggedKraus t) : Rect (D.dim t.succ) (D.dim t.castSucc) :=
  if h : i.1 = a then (C.chosenKraus t a).get (h ▸ i.2) else 0

/-- Keep the two end bond spaces and append a copy of the physical letter to each site ancilla. -/
noncomputable def toOpenLPS (C : PositiveEndChain A D) : OpenLPS A D where
  leftAncilla := D.dim 0
  rightAncilla := D.dim (Fin.last L)
  ancilla t := Fintype.card (C.TaggedKraus t)
  left := (AlbertSequential.finiteSpectralSupport C.start_positive).root
  right := (AlbertSequential.finiteSpectralSupport C.finish_positive).root
  tensor t a i := C.taggedTensor t a ((Fintype.equivFin (C.TaggedKraus t)).symm i)

private theorem taggedTensor_Kraus (C : PositiveEndChain A D) (t : Fin L) (a : A)
    (X : Square (D.dim t.castSucc)) :
    (∑ i : C.TaggedKraus t, C.taggedTensor t a i * X * (C.taggedTensor t a i)ᴴ) =
      AlbertSequential.rectangularKrausAction (C.chosenKraus t a) X := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single a]
  · have h : ∀ i : Fin (C.chosenKraus t a).length,
        C.taggedTensor t a ⟨a, i⟩ = (C.chosenKraus t a).get i := by
      intro i
      simp [taggedTensor]
    simp only [h]
    rw [← rectKrausAction_ofFn, List.ofFn_get]
  · intro b _ hb
    simp [taggedTensor, hb]
  · simp

omit [Fintype A] [DecidableEq A] in
private theorem ext_data {F C : PositiveEndChain A D}
    (hs : F.start = C.start) (hf : F.finish = C.finish) (ht : F.site = C.site) : F = C := by
  cases F
  cases C
  congr

theorem toOpenLPS_toPositiveEndChain (C : PositiveEndChain A D) :
    C.toOpenLPS.toPositiveEndChain = C := by
  let F := C.toOpenLPS.toPositiveEndChain
  have hs : F.start = C.start := by
    let S := AlbertSequential.finiteSpectralSupport C.start_positive
    change S.root * S.rootᴴ = C.start
    rw [S.root_hermitian, S.root_sq]
  have hf : F.finish = C.finish := by
    let S := AlbertSequential.finiteSpectralSupport C.finish_positive
    change S.rootᴴ * S.root = C.finish
    rw [S.root_hermitian, S.root_sq]
  have ht : F.site = C.site := by
    funext t a
    apply RectCPMap.ext_map
    intro X
    change AlbertSequential.rectangularKrausAction (List.ofFn (C.toOpenLPS.tensor t a)) X = C.site t a X
    rw [rectKrausAction_ofFn, C.chosenKraus_apply]
    let e := Fintype.equivFin (C.TaggedKraus t)
    let g (i : C.TaggedKraus t) := C.taggedTensor t a i * X * (C.taggedTensor t a i)ᴴ
    change (∑ i, g (e.symm i)) = _
    rw [e.symm.sum_comp]
    exact C.taggedTensor_Kraus t a X
  exact ext_data hs hf ht

theorem toOpenLPS_reproduces (C : PositiveEndChain A D) {p : Word A L → ℝ}
    (hC : C.Reproduces p) : C.toOpenLPS.Reproduces p := by
  intro w
  rw [C.toOpenLPS.diagonal_eq_trace, C.toOpenLPS_toPositiveEndChain]
  let X := C.reachedLast w
  let H := AlbertSequential.finiteSpectralSupport C.finish_positive
  have hX : X.PosSemidef := C.reached_positive w L le_rfl
  have hP := (hX.mul_mul_conjTranspose_same H.root).trace_nonneg
  have htrace : Matrix.trace (H.root * X * H.rootᴴ) = Matrix.trace (C.finish * X) := by
    rw [H.root_hermitian, Matrix.trace_mul_comm, ← Matrix.mul_assoc, H.root_sq]
  rw [htrace] at hP
  have hre := hC w
  refine Complex.ext hre ?_
  simpa only [Complex.ofReal_im] using (Complex.nonneg_iff.mp hP).2.symm

omit [Fintype A] [DecidableEq A] in
private theorem runSites_zero_of_tensor_zero
    (P : OpenLPS A D) (w : Word A L) (i : P.AncillaIndex) (t : Fin L)
    (ht : P.tensor t (w t) (i.2.1 t) = 0) :
    P.amplitude w i = 0 := by
  have hRun (n : ℕ) (hn : n ≤ L) (h : t.val < n) :
      runSites (V := fun j => Rect (D.dim j) P.leftAncilla) P.left
        (fun s X => P.tensor s (w s) (i.2.1 s) * X) n hn = 0 := by
    induction n with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      let s : Fin L := ⟨n, Nat.lt_of_succ_le hn⟩
      change P.tensor s (w s) (i.2.1 s) *
        (show Rect (D.dim s.castSucc) P.leftAncilla from
          runSites (V := fun j => Rect (D.dim j) P.leftAncilla) P.left
            (fun s X => P.tensor s (w s) (i.2.1 s) * X) n (Nat.le_of_succ_le hn)) = 0
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | he
      · rw [ih _ hlt, Matrix.mul_zero]
      · have he' : s = t := Fin.ext he.symm
        have ht' := ht
        rw [← he'] at ht'
        rw [ht', Matrix.zero_mul]
  have hEnd : runSitesLast (V := fun j => Rect (D.dim j) P.leftAncilla) P.left
      (fun s X => P.tensor s (w s) (i.2.1 s) * X) = 0 :=
    hRun L le_rfl t.isLt
  simp [OpenLPS.amplitude, hEnd]

/-- The constructed LPS in Kraus form has the diagonal matrix of the marginal of `C` as its operator. -/
theorem toOpenLPS_operator_eq_diagonal (C : PositiveEndChain A D) {p : Word A L → ℝ}
    (hC : C.Reproduces p) :
    C.toOpenLPS.operator = Matrix.diagonal (fun w => (p w : ℂ)) := by
  classical
  ext w v
  by_cases h : w = v
  · subst v
    simp only [Matrix.diagonal_apply_eq]
    exact C.toOpenLPS_reproduces hC w
  · rw [Matrix.diagonal_apply_ne _ h]
    change (∑ i : C.toOpenLPS.AncillaIndex,
      C.toOpenLPS.amplitude w i * star (C.toOpenLPS.amplitude v i)) = 0
    apply Finset.sum_eq_zero
    intro i _
    have ht : ∃ t, w t ≠ v t := by
      by_contra! ha
      exact h (funext ha)
    obtain ⟨t, ht⟩ := ht
    let j := (Fintype.equivFin (C.TaggedKraus t)).symm (i.2.1 t)
    by_cases hw : j.1 = w t
    · have hv : j.1 ≠ v t := fun he => ht (hw.symm.trans he)
      have hz : C.toOpenLPS.tensor t (v t) (i.2.1 t) = 0 := by
        change C.taggedTensor t (v t) j = 0
        simp [taggedTensor, hv]
      rw [runSites_zero_of_tensor_zero _ _ _ t hz, star_zero, mul_zero]
    · have hz : C.toOpenLPS.tensor t (w t) (i.2.1 t) = 0 := by
        change C.taggedTensor t (w t) j = 0
        simp [taggedTensor, hw]
      rw [runSites_zero_of_tensor_zero _ _ _ t hz, zero_mul]

end PositiveEndChain
end
end FiniteMemory.Chains
