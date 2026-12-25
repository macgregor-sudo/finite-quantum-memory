module

public import FiniteMemory.Noise.HiddenRank
public import FiniteMemory.Noise.HiddenClassical
public import FiniteMemory.Jordan.ConeNormalization
public import FiniteMemory.Albert.Coordinates

@[expose] public section

open scoped BigOperators Topology

namespace FiniteMemory.Noise

open AlbertSequential AlbertSequential.NativeAnalysis
open FiniteMemory.Jordan

/-- A positive element has a nonnegative spectral expansion in three orthogonal atoms. -/
theorem exists_native_positive_spectrum (x : Albert) (hx : IsPositive x) :
    ∃ (F : NativeJordanFrame) (a : Fin 3 → ℝ),
      (∀ i, 0 ≤ a i) ∧ x = ∑ i, a i • F.atom i := by
  obtain ⟨g, a, hg⟩ := nativeDiagonalization x
  have ha (i : Fin 3) : 0 ≤ a i := by
    have h := tracePairing_positive_nonnegative (diagAtom i) (g.linearEquiv x)
      (isPositive_idempotent _ (diagAtom_isAtom i).1) (nativeAutomorphism_positive g x hx)
    rwa [tracePairing_diagAtom, hg] at h
  let F := g.symm.mapFrame Albert.diagonalFrame
  refine ⟨F, a, ha, ?_⟩
  apply g.linearEquiv.injective
  rw [hg, diagonalElement_eq_sum_atoms, map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro i _
  change a i • diagAtom i = a i • g.linearEquiv (g.linearEquiv.symm (diagAtom i))
  rw [g.linearEquiv.apply_symm_apply]

private theorem exists_positive_coefficient (x : Albert) (hx : x ≠ 0)
    (F : NativeJordanFrame) (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hr : x = ∑ i, a i • F.atom i) : ∃ i, 0 < a i := by
  by_contra! he
  have hzero (i : Fin 3) : a i = 0 := le_antisymm (he i) (ha i)
  apply hx
  rw [hr]
  simp only [hzero, zero_smul, Finset.sum_const_zero]

/-- A nonzero positive element that is not a multiple of an atom has two positive eigenvalues. -/
theorem exists_two_positive_spectral_values (x : Albert) (hx : IsPositive x) (hxne : x ≠ 0)
    (hNoRay : ∀ q, IsAtom q → ∀ c : ℝ, x ≠ c • q) :
    ∃ (F : NativeJordanFrame) (a : Fin 3 → ℝ) (i j : Fin 3),
      (∀ k, 0 ≤ a k) ∧ x = (∑ k, a k • F.atom k) ∧ i ≠ j ∧ 0 < a i ∧ 0 < a j := by
  obtain ⟨F, a, ha, hr⟩ := exists_native_positive_spectrum x hx
  obtain ⟨i, hi⟩ := exists_positive_coefficient x hxne F a ha hr
  have hj : ∃ j, i ≠ j ∧ 0 < a j := by
    by_contra! hj
    apply hNoRay (F.atom i) (F.atoms i) (a i)
    rw [hr, Finset.sum_eq_single i]
    · intro j _ hj'
      rw [le_antisymm (hj j hj'.symm) (ha j), zero_smul]
    · simp
  obtain ⟨j, hij, hj⟩ := hj
  exact ⟨F, a, i, j, ha, hr, hij, hi, hj⟩

private theorem third_atom_of_orthogonal_atoms (s t : Albert)
    (hs : IsAtom s) (ht : IsAtom t) (hst : jordanMul s t = 0) :
    IsAtom (albertUnit - (s + t)) := by
  have hi : jordanMul (s + t) (s + t) = s + t := by
    rw [jordanMul_add_left, jordanMul_add_right, jordanMul_add_right,
      jordanMul_comm t s, hs.1, ht.1, hst, add_zero, zero_add]
  constructor
  · exact complementary_idempotent _ hi
  · rw [albertTrace_sub, albertTrace_add, hs.2, ht.2]
    have hu : albertTrace albertUnit = 3 := by norm_num [albertTrace, albertUnit]
    rw [hu]
    norm_num

private theorem positive_pairing_of_no_rays (x y : Albert) (hx : IsPositive x) (hy : IsPositive y)
    (hxne : x ≠ 0) (hxRay : ∀ q, IsAtom q → ∀ c : ℝ, x ≠ c • q)
    (hyRay : ∀ q, IsAtom q → ∀ c : ℝ, y ≠ c • q) :
    0 < tracePairing x y := by
  have hnonneg := tracePairing_positive_nonnegative x y hx hy
  by_contra! h
  have hz := le_antisymm h hnonneg
  obtain ⟨F, a, i, j, ha, hr, hij, hi, hj⟩ := exists_two_positive_spectral_values x hx hxne hxRay
  rw [hr, tracePairing_sum_smul_left] at hz
  have hterm (k : Fin 3) : 0 ≤ a k * tracePairing (F.atom k) y :=
    mul_nonneg (ha k) (tracePairing_positive_nonnegative _ _ (isPositive_idempotent _ (F.atoms k).1) hy)
  have hzero (k : Fin 3) (hk : 0 < a k) : tracePairing (F.atom k) y = 0 := by
    have hb := Finset.single_le_sum (fun l _ => hterm l) (Finset.mem_univ k)
    rw [hz] at hb
    exact (mul_eq_zero.mp (le_antisymm hb (hterm k))).resolve_left hk.ne'
  let q := albertUnit - (F.atom i + F.atom j)
  have hq : IsAtom q := third_atom_of_orthogonal_atoms _ _ (F.atoms i) (F.atoms j) (F.orthogonal i j hij)
  have hc : tracePairing (albertUnit - q) y = 0 := by
    dsimp only [q]
    rw [sub_sub_cancel, tracePairing_add_left, hzero i hi, hzero j hj, add_zero]
  exact hyRay q hq _ (ray_of_complement_pairing_zero q y hq hy hc)

/-- Strict pairing with all atoms is an interior criterion. -/
theorem native_interior_of_atom_pairing (x : Albert)
    (hx : ∀ z, IsAtom z → 0 < tracePairing z x) :
    Native.coordinateEquiv x ∈ Native.data.interiorCone := by
  obtain ⟨F, a, hF⟩ := Native.data.spectral_resolution_at_rank (Native.coordinateEquiv x)
  change Native.coordinateEquiv x = F.diagonal a at hF
  rw [hF, EuclideanJordanData.Frame.diagonal_mem_interiorCone_iff]
  intro i
  let z := Native.coordinateEquiv.symm (F.atom i)
  have hza : IsAtom z := (Native.atom_iff z).mp (by simpa [z] using F.isAtom i)
  have hpair := hx z hza
  rw [← Native.map_traceForm, show Native.coordinateEquiv z = F.atom i by simp [z], hF,
    EuclideanJordanData.Frame.traceForm_atom_diagonal] at hpair
  exact hpair

variable {m : ℕ}

/-- Two averaged letters carry every state into the interior of the cone of squares. -/
theorem averagedBinaryLetter_twoStep_interior
    (p : Fin m → Albert) (hp : ∀ j, IsAtom (p j)) (hgen : GeneratesAlbert p)
    (r π : Fin m → ℝ) (hr : ∀ j, 1 < r j) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1)
    (a b : Bool) (ρ : Albert) (hρ : IsDensity ρ) :
    Native.coordinateEquiv (averagedBinaryLetter p r π b (averagedBinaryLetter p r π a ρ)) ∈
      Native.data.interiorCone := by
  let H := averagedBinaryLetter p r π
  have hPos (o : Bool) (x : Albert) (hx : IsPositive x) : IsPositive (H o x) :=
    averagedBinaryLetter_positive p r π (fun j => (hπ j).le) o x hx
  have hNZ (o : Bool) (x : Albert) (hx : IsAtom x) : H o x ≠ 0 := by
    have ht := averagedBinaryLetter_trace_pos p hp r π hr hπ hπsum o x
      (isPositive_idempotent _ hx.1) (native_atom_ne_zero x hx)
    exact fun h => by rw [show averagedBinaryLetter p r π o x = 0 from h, albertTrace_zero] at ht; exact (lt_irrefl _ ht)
  have hRay (o : Bool) (x : Albert) (hx : IsAtom x) (q : Albert) (hq : IsAtom q) (c : ℝ) :
      H o x ≠ c • q := averagedBinaryLetter_atom_not_ray p hp hgen r π hr hπ o x q hx hq c
  have hPair (x z : Albert) (hx : IsAtom x) (hz : IsAtom z) :
      0 < tracePairing (H b (H a x)) z := by
    change 0 < tracePairing (averagedBinaryLetter p r π b (H a x)) z
    rw [averagedBinaryLetter_selfAdjoint]
    exact positive_pairing_of_no_rays (H a x) (H b z)
      (hPos a x (isPositive_idempotent _ hx.1)) (hPos b z (isPositive_idempotent _ hz.1))
      (hNZ a x hx) (hRay a x hx) (hRay b z hz)
  apply native_interior_of_atom_pairing
  intro z hz
  change 0 < tracePairing z (H b (H a ρ))
  obtain ⟨F, c, hc, hF⟩ := exists_native_positive_spectrum ρ hρ.1
  have hρne : ρ ≠ 0 := by
    intro he
    have ht := hρ.2
    rw [he, albertTrace_zero] at ht
    exact zero_ne_one ht
  obtain ⟨i, hi⟩ := exists_positive_coefficient ρ hρne F c hc hF
  rw [tracePairing_comm z, hF, map_sum, map_sum]
  simp only [map_smul, tracePairing_sum_smul_left]
  exact lt_of_lt_of_le (mul_pos hi (hPair _ z (F.atoms i) hz))
    (Finset.single_le_sum (fun k _ => mul_nonneg (hc k) (hPair _ z (F.atoms k) hz).le) (Finset.mem_univ i))

/-- One stochastic matrix family works for every start of a generating set of binary
settings, with the settings unrecorded. -/
theorem hidden_generating_classical
    (p : Fin m → Albert) (hp : ∀ j, IsAtom (p j)) (hgen : GeneratesAlbert p)
    (r π : Fin m → ℝ) (hr : ∀ j, 1 < r j) (hπ : ∀ j, 0 < π j)
    (hπsum : ∑ j, π j = 1) :
    Nonempty (ClassicalFamily Jordan.Native.nativeTrace (averagedBinaryLetter p r π)
      {ρ : Albert | IsDensity ρ}) := by
  let : IsTopologicalAddGroup Octonion :=
    inferInstanceAs (IsTopologicalAddGroup (Quaternion ℝ × Quaternion ℝ))
  let : ContinuousSMul ℝ Octonion :=
    inferInstanceAs (ContinuousSMul ℝ (Quaternion ℝ × Quaternion ℝ))
  let : IsTopologicalAddGroup Albert :=
    inferInstanceAs (IsTopologicalAddGroup ((Fin 3 → ℝ) × (Fin 3 → Octonion)))
  let : ContinuousSMul ℝ Albert :=
    inferInstanceAs (ContinuousSMul ℝ ((Fin 3 → ℝ) × (Fin 3 → Octonion)))
  let : T2Space Octonion := inferInstanceAs (T2Space (Quaternion ℝ × Quaternion ℝ))
  let : T2Space Albert := inferInstanceAs (T2Space ((Fin 3 → ℝ) × (Fin 3 → Octonion)))
  let : FiniteDimensional ℝ Albert := Native.coordinateEquiv.symm.finiteDimensional
  let E := Native.coordinateEquiv
  let K : Set Glennie.Albert := E '' {ρ : Albert | IsDensity ρ}
  let U := Native.data.interiorCone
  let τ : Glennie.Albert →L[ℝ] ℝ := Native.data.trace.toContinuousLinearMap
  let H (o : Bool) : Glennie.Albert →L[ℝ] Glennie.Albert :=
    ((E.toLinearMap.comp (averagedBinaryLetter p r π o)).comp E.symm.toLinearMap).toContinuousLinearMap
  have hH (o : Bool) (x : Albert) : H o (E x) = E (averagedBinaryLetter p r π o x) := by
    change E (averagedBinaryLetter p r π o (E.symm (E x))) = _
    rw [E.symm_apply_apply]
  have hτ (x : Albert) : τ (E x) = albertTrace x := Native.map_trace x
  have density_ne_zero (x : Albert) (hx : IsDensity x) : x ≠ 0 := by
    intro he
    have ht := hx.2
    rw [he, albertTrace_zero] at ht
    exact zero_ne_one ht
  have hFamily : Nonempty (ClassicalFamily τ.toLinearMap (fun a => (H a).toLinearMap) K) := by
    refine classicalFamily_of_twoStepInterior τ H K U
      (isCompact_density_set.image E.toLinearMap.continuous_of_finiteDimensional)
      ⟨E (diagAtom 0), diagAtom 0, ⟨isPositive_idempotent _ (diagAtom_isAtom 0).1,
        (diagAtom_isAtom 0).2⟩, rfl⟩ isOpen_interior ?_ ?_ ?_ ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (hτ x).trans hx.2
    · intro x hx hp
      let y := E.symm x
      have he : E y = x := E.apply_symm_apply x
      have hypos := (Native.mem_cone_iff y).mp (by rw [show Native.coordinateEquiv y = x from he]; exact interior_subset hx)
      refine ⟨(τ x)⁻¹ • y, ?_, by rw [map_smul, he]⟩
      refine ⟨isPositive_smul _ _ (inv_nonneg.mpr hp.le) hypos, ?_⟩
      have ht : τ x = albertTrace y := by rw [← he]; exact hτ y
      rw [albertTrace_smul, ← ht, inv_mul_cancel₀ hp.ne']
    · rintro _ ⟨x, hx, rfl⟩ o
      rw [hH, hτ]
      exact averagedBinaryLetter_trace_pos p hp r π hr hπ hπsum o x hx.1 (density_ne_zero x hx)
    · rintro _ ⟨x, hx, rfl⟩ a b
      rw [hH, hH, hτ]
      refine ⟨averagedBinaryLetter_twoStep_interior p hp hgen r π hr hπ hπsum a b x hx, ?_⟩
      have hPos := averagedBinaryLetter_positive p r π (fun j => (hπ j).le) a x hx.1
      have ht := averagedBinaryLetter_trace_pos p hp r π hr hπ hπsum a x hx.1 (density_ne_zero x hx)
      have hne : averagedBinaryLetter p r π a x ≠ 0 := by
        intro he
        rw [he, albertTrace_zero] at ht
        exact lt_irrefl _ ht
      exact averagedBinaryLetter_trace_pos p hp r π hr hπ hπsum b _ hPos hne
    · intro x
      rw [← E.apply_symm_apply x]
      simp only [hH, hτ]
      exact averagedBinaryLetter_trace_sum p hp r π hπsum _
  obtain ⟨C⟩ := hFamily
  have hw (w : List Bool) (x : Albert) :
      wordMap (fun a => (H a).toLinearMap) w (E x) =
        E (wordMap (averagedBinaryLetter p r π) w x) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
      simp only [wordMap_cons, mul_apply_eq_comp, ContinuousLinearMap.coe_coe, hH, ih]
  refine ⟨⟨C.size, C.size_pos, C.letter, C.nonnegative, C.normalized, ?_⟩⟩
  intro x hx
  obtain ⟨μ, hμ⟩ := C.realizes (E x) ⟨x, hx, rfl⟩
  refine ⟨μ, fun w => ?_⟩
  have h := hμ w
  change (∑ i, (wordMap (fun a => (C.letter a).mulVecLin) w μ.mass) i) =
    τ (wordMap (fun a => (H a).toLinearMap) w (E x)) at h
  rw [hw, hτ] at h
  simpa only [Jordan.Native.nativeTrace_apply] using h

end FiniteMemory.Noise
