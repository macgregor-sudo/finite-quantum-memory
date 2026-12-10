module

public import AcceptedRootAtomAdapter

/-! A common unital subalgebra isomorphic to `Herm_3(ℂ)` for two complete Albert frames. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential

private theorem standard_window_contains_diag (i : Fin 3) :
    standardComplexWindow.Contains (diagAtom i) := by
  rw [standardComplexWindow_contains_iff]
  change (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ (0 : Quaternion ℝ) = 0 ∧
    (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ (0 : Quaternion ℝ) = 0 ∧
    (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ (0 : Quaternion ℝ) = 0
  simp

private theorem frame_fixed_preserves_real_slot01 (g : NativeAlbertAutomorphism)
    (hdiag : ∀ i, g.linearEquiv (diagAtom i) = diagAtom i)
    (hone : g.linearEquiv (slotElem01 octOne) = slotElem01 octOne)
    (x : Albert) (r : ℝ) (hx : x.2 0 = octonionScalar r) :
    (g.linearEquiv x).2 0 = octonionScalar r := by
  have hp := congrArg g.linearEquiv (peirce01_extract x)
  rw [map_smul, g.preserves_product, g.preserves_product, hdiag, hdiag,
    peirce01_extract, hx, octonionScalar_eq_smul, ← octOne_eq_scalar,
    map_smul, map_smul, hone] at hp
  have hc := congrArg (fun a : Albert => a.2 0) hp
  change (g.linearEquiv x).2 0 = (r • octOne : Octonion) at hc
  rw [octonionScalar_eq_smul, ← octOne_eq_scalar]
  exact hc

private theorem standard_window_contains_of_slots (x : Albert) (a b c d : ℝ)
    (h01 : x.2 0 = octonionScalar a)
    (h12 : x.2 2 = octonionScalar b)
    (h02 : x.2 1 = octonionScalar c + d • octI) :
    standardComplexWindow.Contains x := by
  rw [standardComplexWindow_contains_iff, h01, h12, h02]
  change (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ (0 : Quaternion ℝ) = 0 ∧
    0 + d * 0 = 0 ∧ 0 + d * 0 = 0 ∧ (0 : Quaternion ℝ) + d • 0 = 0 ∧
    (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ (0 : Quaternion ℝ) = 0
  simp

private theorem exists_frame_fixed_into_complex_window (x : Albert) :
    ∃ g : NativeAlbertAutomorphism,
      (∀ i, g.linearEquiv (diagAtom i) = diagAtom i) ∧
      standardComplexWindow.Contains (g.linearEquiv x) := by
  obtain ⟨h, hh, a, _, ha⟩ := exists_frameStab_slot01_real x
  obtain ⟨k, hk, hkone, b, _, hb⟩ :=
    exists_frameAnd01OneStab_slot12_real (h.linearEquiv x)
  let y := k.linearEquiv (h.linearEquiv x)
  have hy01 : y.2 0 = octonionScalar a :=
    frame_fixed_preserves_real_slot01 k hk hkone (h.linearEquiv x) a ha
  let c := octonionReal (y.2 1)
  let u := y.2 1 - octonionScalar c
  have hu : octonionReal u = 0 := by
    rw [octonionReal_sub, octonionReal_scalar, sub_self]
  obtain ⟨α, d, _, hd⟩ := exists_octAuto_imag_to_I u hu
  let g := octAutoToAlbertAuto α
  refine ⟨g.comp (k.comp h), ?_, ?_⟩
  · intro i
    change g.linearEquiv (k.linearEquiv (h.linearEquiv (diagAtom i))) = diagAtom i
    rw [hh, hk]
    exact octAutoToAlbertAuto_diagAtom α i
  · change standardComplexWindow.Contains (g.linearEquiv y)
    apply standard_window_contains_of_slots _ a b c d
    · change α.equiv (y.2 0) = _
      rw [hy01, α.map_scalar]
    · change α.equiv (y.2 2) = _
      rw [show y.2 2 = octonionScalar b from hb, α.map_scalar]
    · change α.equiv (y.2 1) = _
      have hy02 : y.2 1 = octonionScalar c + u := by
        dsimp only [u]
        abel
      rw [hy02, map_add, α.map_scalar, hd]

private theorem frame_in_subalgebra_of_gap (F : NativeJordanFrame) (B : NativeJordanSubalgebra)
    (hz : F.atom 2 - F.atom 0 ∈ B.carrier) :
    ∀ i, F.atom i ∈ B.carrier := by
  let z := F.atom 2 - F.atom 0
  have hsq : jordanMul z z = F.atom 2 + F.atom 0 := by
    dsimp only [z]
    rw [jordanMul_sub_left, jordanMul_sub_right, jordanMul_sub_right,
      (F.atoms 2).1, (F.atoms 0).1, F.orthogonal 2 0 (by decide),
      F.orthogonal 0 2 (by decide)]
    simp
  have hsum := F.sum_unit
  rw [Fin.sum_univ_three] at hsum
  have ha0 : (1 / 2 : ℝ) • (jordanMul z z - z) = F.atom 0 := by
    rw [hsq]
    dsimp only [z]
    module
  have ha1 : albertUnit - jordanMul z z = F.atom 1 := by
    rw [hsq, ← hsum]
    abel
  have ha2 : (1 / 2 : ℝ) • (jordanMul z z + z) = F.atom 2 := by
    rw [hsq]
    dsimp only [z]
    module
  have hs := B.product_mem z hz z hz
  intro i
  fin_cases i
  · exact ha0 ▸ B.carrier.smul_mem _ (B.carrier.sub_mem hs hz)
  · exact ha1 ▸ B.carrier.sub_mem B.unit_mem hs
  · exact ha2 ▸ B.carrier.smul_mem _ (B.carrier.add_mem hs hz)

/-- The full sets of three outcomes of both ordered frames lie in one unital
Jordan copy of the complex Hermitian qutrit. -/
theorem two_frames_common_complex_window (F G : NativeJordanFrame) :
    ∃ W : ComplexWindow, (∀ i, W.Contains (F.atom i)) ∧ (∀ i, W.Contains (G.atom i)) := by
  obtain ⟨h, hh⟩ := native_frame_to_standardFrame F
  obtain ⟨k, hk, hz⟩ := exists_frame_fixed_into_complex_window
    (h.linearEquiv (G.atom 2 - G.atom 0))
  let g := k.comp h
  let W := standardComplexWindow
  refine ⟨W.transport g.symm, ?_, ?_⟩
  · intro i
    rw [ComplexWindow.contains_transport_iff]
    change W.Contains (k.linearEquiv (h.linearEquiv (F.atom i)))
    rw [hh, hk]
    exact standard_window_contains_diag i
  · have hz' : (g.mapFrame G).atom 2 - (g.mapFrame G).atom 0 ∈ W.toSubalgebra.carrier := by
      change W.Contains (g.linearEquiv (G.atom 2) - g.linearEquiv (G.atom 0))
      rw [← map_sub]
      exact hz
    intro i
    rw [ComplexWindow.contains_transport_iff]
    exact frame_in_subalgebra_of_gap (g.mapFrame G) W.toSubalgebra hz' i

end FiniteMemory.Albert
