module

public import FiniteMemory.Noise.HiddenDiagonal
public import FiniteMemory.Noise.DisclosureNineLetter
public import FiniteMemory.Noise.DisclosureErasure

/-! # The nine-letter process with unrecorded settings

The nine-letter process uses three rational frames at sharpness `1/2` with uniform recorded
settings and has no finite CP realization. When the setting is unrecorded at every site,
the three-letter outcome process has a nonnegative realization for every Albert state.
The transition matrices are independent of the state.

The averaged letter operators carry atoms off every extreme ray. Two successive letters
then carry each state into the interior of the Albert cone, so the polytope criterion
`classicalFamily_of_twoStepInterior` applies, as in `hidden_generating_classical` for binary
settings. The argument uses two facts proved from the exact rational frame coordinates. The
three atoms with a given outcome have pairwise trace products different from `0` and `1`, and
no atom is orthogonal to all three.
-/

@[expose] public section
noncomputable section

open scoped BigOperators Topology

namespace FiniteMemory.Noise

open Chains AlbertSequential AlbertSequential.NativeAnalysis AlbertSequential.FiveTest
open FiniteMemory.Albert FiniteMemory.Jordan

/-- With the setting unrecorded, each outcome operator sums the three letter operators
that already carry the setting probability `1/3`. -/
def erasedNineLetterMap (o : Fin 3) : Module.End ℝ Albert :=
  albertOutcomeLetter nineLetterMap (Prod.snd : NineLetter → Fin 3) o


/-! ### Rank-one rays of the Albert cone -/

theorem isAtom_unit_sub_add (s t : Albert)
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

theorem exists_pos_coeff_of_ne_zero (x : Albert) (hx : x ≠ 0)
    (F : NativeJordanFrame) (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hr : x = ∑ i, a i • F.atom i) : ∃ i, 0 < a i := by
  by_contra! he
  have hzero (i : Fin 3) : a i = 0 := le_antisymm (he i) (ha i)
  apply hx
  rw [hr]
  simp only [hzero, zero_smul, Finset.sum_const_zero]

theorem pairing_pos_of_noRays (x y : Albert) (hx : IsPositive x) (hy : IsPositive y)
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
  have hq : IsAtom q := isAtom_unit_sub_add _ _ (F.atoms i) (F.atoms j) (F.orthogonal i j hij)
  have hc : tracePairing (albertUnit - q) y = 0 := by
    dsimp only [q]
    rw [sub_sub_cancel, tracePairing_add_left, hzero i hi, hzero j hj, add_zero]
  exact hyRay q hq _ (ray_of_complement_pairing_zero q y hq hy hc)

/-! ### The polytope route for any finite family of letters without rank-one atom images -/

section General

variable {A : Type*} [Fintype A] (H : A → Module.End ℝ Albert)

omit [Fintype A] in
/-- Two letters carry every state into the open cone when no letter sends an atom to a ray. -/
theorem twoStep_interior_of_noRays
    (hPos : ∀ a x, IsPositive x → IsPositive (H a x))
    (hSA : ∀ a x y, tracePairing (H a x) y = tracePairing x (H a y))
    (hTr : ∀ a x, IsPositive x → x ≠ 0 → 0 < albertTrace (H a x))
    (hRay : ∀ a x q (c : ℝ), IsAtom x → IsAtom q → H a x ≠ c • q)
    (a b : A) (ρ : Albert) (hρ : IsDensity ρ) :
    Native.coordinateEquiv (H b (H a ρ)) ∈ Native.data.interiorCone := by
  have hNZ (o : A) (x : Albert) (hx : IsAtom x) : H o x ≠ 0 := by
    have ht := hTr o x (isPositive_idempotent _ hx.1) (native_atom_ne_zero x hx)
    exact fun h => by rw [h, albertTrace_zero] at ht; exact lt_irrefl _ ht
  have hPair (x z : Albert) (hx : IsAtom x) (hz : IsAtom z) :
      0 < tracePairing (H b (H a x)) z := by
    rw [hSA]
    exact pairing_pos_of_noRays (H a x) (H b z)
      (hPos a x (isPositive_idempotent _ hx.1)) (hPos b z (isPositive_idempotent _ hz.1))
      (hNZ a x hx) (fun q hq c => hRay a x q c hx hq) (fun q hq c => hRay b z q c hz hq)
  apply native_interior_of_atom_pairing
  intro z hz
  obtain ⟨F, c, hc, hF⟩ := exists_native_positive_spectrum ρ hρ.1
  have hρne : ρ ≠ 0 := by
    intro he
    have ht := hρ.2
    rw [he, albertTrace_zero] at ht
    exact zero_ne_one ht
  obtain ⟨i, hi⟩ := exists_pos_coeff_of_ne_zero ρ hρne F c hc hF
  rw [tracePairing_comm z, hF, map_sum, map_sum]
  simp only [map_smul, tracePairing_sum_smul_left]
  exact lt_of_lt_of_le (mul_pos hi (hPair _ z (F.atoms i) hz))
    (Finset.single_le_sum (fun k _ => mul_nonneg (hc k) (hPair _ z (F.atoms k) hz).le)
      (Finset.mem_univ i))

/-- Generalization of `hidden_generating_classical` from averaged binary letter operators to any finite
family of positive, trace-form self-adjoint letters that keep traces of nonzero positive elements
positive, send no atom to an extreme ray, and sum to a trace-preserving map. -/
theorem classicalFamily_of_noRays
    (hPos : ∀ a x, IsPositive x → IsPositive (H a x))
    (hSA : ∀ a x y, tracePairing (H a x) y = tracePairing x (H a y))
    (hTr : ∀ a x, IsPositive x → x ≠ 0 → 0 < albertTrace (H a x))
    (hRay : ∀ a x q (c : ℝ), IsAtom x → IsAtom q → H a x ≠ c • q)
    (hSum : ∀ x, ∑ a, albertTrace (H a x) = albertTrace x) :
    Nonempty (ClassicalFamily Jordan.Native.nativeTrace H {ρ : Albert | IsDensity ρ}) := by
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
  let H' (o : A) : Glennie.Albert →L[ℝ] Glennie.Albert :=
    ((E.toLinearMap.comp (H o)).comp E.symm.toLinearMap).toContinuousLinearMap
  have hH (o : A) (x : Albert) : H' o (E x) = E (H o x) := by
    change E (H o (E.symm (E x))) = _
    rw [E.symm_apply_apply]
  have hτ (x : Albert) : τ (E x) = albertTrace x := Native.map_trace x
  have density_ne_zero (x : Albert) (hx : IsDensity x) : x ≠ 0 := by
    intro he
    have ht := hx.2
    rw [he, albertTrace_zero] at ht
    exact zero_ne_one ht
  have hFamily : Nonempty (ClassicalFamily τ.toLinearMap (fun a => (H' a).toLinearMap) K) := by
    refine classicalFamily_of_twoStepInterior τ H' K U
      (isCompact_density_set.image E.toLinearMap.continuous_of_finiteDimensional)
      ⟨E (diagAtom 0), diagAtom 0, ⟨isPositive_idempotent _ (diagAtom_isAtom 0).1,
        (diagAtom_isAtom 0).2⟩, rfl⟩ isOpen_interior ?_ ?_ ?_ ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (hτ x).trans hx.2
    · intro x hx hp
      let y := E.symm x
      have he : E y = x := E.apply_symm_apply x
      have hypos := (Native.mem_cone_iff y).mp
        (by rw [show Native.coordinateEquiv y = x from he]; exact interior_subset hx)
      refine ⟨(τ x)⁻¹ • y, ?_, by rw [map_smul, he]⟩
      refine ⟨isPositive_smul _ _ (inv_nonneg.mpr hp.le) hypos, ?_⟩
      have ht : τ x = albertTrace y := by rw [← he]; exact hτ y
      rw [albertTrace_smul, ← ht, inv_mul_cancel₀ hp.ne']
    · rintro _ ⟨x, hx, rfl⟩ o
      rw [hH, hτ]
      exact hTr o x hx.1 (density_ne_zero x hx)
    · rintro _ ⟨x, hx, rfl⟩ a b
      rw [hH, hH, hτ]
      refine ⟨twoStep_interior_of_noRays H hPos hSA hTr hRay a b x hx, ?_⟩
      have ht := hTr a x hx.1 (density_ne_zero x hx)
      have hne : H a x ≠ 0 := by
        intro he
        rw [he, albertTrace_zero] at ht
        exact lt_irrefl _ ht
      exact hTr b _ (hPos a x hx.1) hne
    · intro x
      rw [← E.apply_symm_apply x]
      simp only [hH, hτ]
      exact hSum _
  obtain ⟨C⟩ := hFamily
  have hw (w : List A) (x : Albert) :
      wordMap (fun a => (H' a).toLinearMap) w (E x) = E (wordMap H w x) := by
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
    τ (wordMap (fun a => (H' a).toLinearMap) w (E x)) at h
  rw [hw, hτ] at h
  simpa only [Jordan.Native.nativeTrace_apply] using h

end General

/-! ### Sums of `Q_{e+c}` over atoms without a common orthogonal atom -/

theorem quadraticMap_unit_add_atom (c x : Albert) (hc : IsAtom c) :
    quadraticMap (albertUnit + c) x = x + (2 : ℝ) • jordanMul c x + tracePairing c x • c := by
  have h := quadratic_split_action c x hc.1 2 1
  rw [show (2 : ℝ) • c + (1 : ℝ) • (albertUnit - c) = albertUnit + c by module] at h
  rw [h, NativeAnalysis.quadraticMap_atom c x hc]
  norm_num

/-- If three atoms have pairwise nonzero trace products, are pairwise distinct and have no common
orthogonal atom, then `x ↦ ∑ Q_{e+c_s} x` sends no atom onto an extreme ray. -/
theorem sum_quadratic_atom_not_ray (c : Fin 3 → Albert) (hc : ∀ s, IsAtom (c s))
    (hOverlap : ∀ s t, s ≠ t → tracePairing (c s) (c t) ≠ 0)
    (hDistinct : ∀ s t, s ≠ t → c s ≠ c t)
    (hNoOrth : ∀ z, IsAtom z → ¬ ∀ s, tracePairing z (c s) = 0)
    (x q : Albert) (hx : IsAtom x) (hq : IsAtom q) (k : ℝ) :
    (∑ s, quadraticMap (albertUnit + c s) x) ≠ k • q := by
  intro hEq
  let Y (s : Fin 3) := quadraticMap (albertUnit + c s) x
  have hY (s : Fin 3) : IsPositive (Y s) :=
    isPositive_quadraticMap _ _ (isPositive_idempotent x hx.1)
  have hcomp : IsPositive (albertUnit - q) :=
    isPositive_idempotent _ (complementary_idempotent q hq.1)
  have hqcomp : tracePairing (albertUnit - q) q = 0 := by
    rw [tracePairing, jordanMul_sub_left, jordanMul_albertUnit_left, hq.1, sub_self,
      albertTrace_zero]
  have hSumZero : (∑ s, tracePairing (albertUnit - q) (Y s)) = 0 := by
    have h := congrArg (tracePairing (albertUnit - q)) hEq
    rw [tracePairing_smul_right, hqcomp, mul_zero] at h
    rw [← h]
    rw [show (∑ s, quadraticMap (albertUnit + c s) x) = ∑ s, (1 : ℝ) • Y s by simp [Y],
      tracePairing_sum_smul_right]
    simp
  have hTerm (s : Fin 3) : 0 ≤ tracePairing (albertUnit - q) (Y s) :=
    tracePairing_positive_nonnegative _ _ hcomp (hY s)
  have hRay (s : Fin 3) : Y s = albertTrace (Y s) • q := by
    have hb := Finset.single_le_sum (fun i _ => hTerm i) (Finset.mem_univ s)
    rw [hSumZero] at hb
    exact ray_of_complement_pairing_zero q _ hq (hY s) (le_antisymm hb (hTerm s))
  have hExpand (s : Fin 3) : Y s = x + (2 : ℝ) • jordanMul (c s) x + tracePairing (c s) x • c s :=
    quadraticMap_unit_add_atom (c s) x (hc s)
  have hCross (z : Albert) (hzx : jordanMul x z = 0) (hzq : tracePairing z q = 0) (s : Fin 3) :
      tracePairing z (c s) * tracePairing (c s) x = 0 := by
    have hzx' : tracePairing z x = 0 := by
      rw [tracePairing, jordanMul_comm z x, hzx, albertTrace_zero]
    have hzj : tracePairing z (jordanMul (c s) x) = 0 := by
      rw [jordanMul_comm (c s) x, ← tracePairing_associative, jordanMul_comm z x,
        hzx, tracePairing, jordanMul_zero_left, albertTrace_zero]
    have h := congrArg (tracePairing z) (hRay s)
    rw [tracePairing_smul_right, hzq, mul_zero, hExpand s, tracePairing_add_right,
      tracePairing_add_right, tracePairing_smul_right, tracePairing_smul_right, hzx', hzj,
      mul_zero, zero_add, zero_add] at h
    rw [mul_comm]
    exact h
  have hFix (s : Fin 3) (h0 : tracePairing (c s) x = 0) : Y s = x := by
    have hj := (tracePairing_eq_zero_iff_jordanMul_eq_zero_of_isPositive (c s) x (hc s)
      (isPositive_idempotent _ hx.1)).mp h0
    rw [hExpand s, hj, h0, smul_zero, zero_smul, add_zero, add_zero]
  have hYtrace (s : Fin 3) (h0 : tracePairing (c s) x = 0) : albertTrace (Y s) = 1 := by
    rw [hFix s h0, hx.2]
  by_cases he : q = x
  · subst q
    have hAlt (s : Fin 3) : tracePairing (c s) x = 0 ∨ c s = x := by
      by_cases hj : tracePairing (c s) x = 0
      · exact Or.inl hj
      · right
        obtain ⟨a, b, _, _, _, hs, _⟩ := nativeCorner_spectralAtoms x hx 0
        have ha₀ : jordanMul x a = 0 := a.property
        have hb₀ : jordanMul x b = 0 := b.property
        have ha : tracePairing (a : Albert) (c s) = 0 := by
          apply (mul_eq_zero.mp (hCross a ha₀ ?_ s)).resolve_right hj
          rw [tracePairing, jordanMul_comm, ha₀, albertTrace_zero]
        have hb : tracePairing (b : Albert) (c s) = 0 := by
          apply (mul_eq_zero.mp (hCross b hb₀ ?_ s)).resolve_right hj
          rw [tracePairing, jordanMul_comm, hb₀, albertTrace_zero]
        have hcab : (a : Albert) + (b : Albert) = albertUnit - x := congrArg Subtype.val hs
        have hzero : tracePairing (albertUnit - x) (c s) = 0 := by
          rw [← hcab, tracePairing_add_left, ha, hb, add_zero]
        have hray := ray_of_complement_pairing_zero x (c s) hx
          (isPositive_idempotent _ (hc s).1) hzero
        rw [(hc s).2, one_smul] at hray
        exact hray
    apply hNoOrth x hx
    intro s
    rcases hAlt s with h | h
    · rw [tracePairing_comm]; exact h
    · exfalso
      let t : Fin 3 := s + 1
      have hts : t ≠ s := by fin_cases s <;> decide
      rcases hAlt t with h' | h'
      · exact hOverlap t s hts (by rw [h]; exact h')
      · exact hDistinct t s hts (h'.trans h.symm)
  · obtain ⟨z, hz, hzx, hzq⟩ := exists_common_orthogonal_atom x q hx hq
    apply hNoOrth z hz
    intro s
    have hsx : tracePairing (c s) x ≠ 0 := by
      intro h0
      have h := hRay s
      rw [hYtrace s h0, one_smul, hFix s h0] at h
      exact he h.symm
    exact (mul_eq_zero.mp (hCross z hzx hzq s)).resolve_right hsx

/-! ### The frame facts, from the exact rational coordinates -/

/-- Rational coordinates of the atom of outcome `o` at setting `s`. -/
def erasedAtomQ (o s : Fin 3) : QA := rationalFrameCoordinates s o

/-- Compression of the setting-1 atom into the Peirce-zero corner of the setting-0 atom. -/
def cornerCompressionQ (o : Fin 3) : QA :=
  (QA.unit.sub (erasedAtomQ o 0)).U (erasedAtomQ o 1)

/-- Its normalization: the atom of the corner on the ray of the compression. -/
def cornerAtomQ (o : Fin 3) : QA :=
  (cornerCompressionQ o).smul (cornerCompressionQ o).tr⁻¹

/-- The only atom orthogonal to both the setting-0 atom and `cornerAtomQ o`. -/
def cornerComplementQ (o : Fin 3) : QA :=
  QA.unit.sub ((erasedAtomQ o 0).add (cornerAtomQ o))

theorem erasedAtomQ_overlap :
    ∀ o s t : Fin 3, s ≠ t → (erasedAtomQ o s).tp (erasedAtomQ o t) ≠ 0 ∧
      (erasedAtomQ o s).tp (erasedAtomQ o t) ≠ 1 := by
  decide +kernel

theorem cornerAtomQ_idem : ∀ o : Fin 3, (cornerAtomQ o).jmul (cornerAtomQ o) = cornerAtomQ o := by
  decide +kernel

theorem cornerAtomQ_tr : ∀ o : Fin 3, (cornerAtomQ o).tr = 1 := by
  decide +kernel

theorem cornerAtomQ_orth : ∀ o : Fin 3, (erasedAtomQ o 0).jmul (cornerAtomQ o) = QA.zero := by
  decide +kernel

theorem cornerComplementQ_pairing : ∀ o : Fin 3, (cornerComplementQ o).tp (erasedAtomQ o 2) ≠ 0 := by
  decide +kernel

private theorem castA_zero' : castA QA.zero = 0 := by
  apply albert_ext' <;> simp [QA.zero, castO_zero] <;> rfl

theorem castA_erasedAtomQ (o s : Fin 3) : castA (erasedAtomQ o s) = nineLetterAtom (s, o) :=
  rationalFrameCoordinates_cast s o

theorem nineLetterAtom_isAtom (a : NineLetter) : IsAtom (nineLetterAtom a) :=
  (rationalFrames a.1).atoms a.2

theorem erased_overlap (o s t : Fin 3) (h : s ≠ t) :
    tracePairing (nineLetterAtom (s, o)) (nineLetterAtom (t, o)) ≠ 0 ∧
      nineLetterAtom (s, o) ≠ nineLetterAtom (t, o) := by
  obtain ⟨h0, h1⟩ := erasedAtomQ_overlap o s t h
  rw [← castA_erasedAtomQ, ← castA_erasedAtomQ, ← castA_tp]
  refine ⟨by exact_mod_cast h0, fun he => h1 ?_⟩
  have h' : tracePairing (castA (erasedAtomQ o s)) (castA (erasedAtomQ o t)) = 1 := by
    rw [← he, castA_erasedAtomQ]
    exact tracePairing_atom_self _ (nineLetterAtom_isAtom _)
  rw [← castA_tp] at h'
  exact_mod_cast h'

/-- No atom is orthogonal to the three atoms of one outcome. -/
theorem erased_noOrth (o : Fin 3) (z : Albert) (hz : IsAtom z) :
    ¬ ∀ s, tracePairing z (nineLetterAtom (s, o)) = 0 := by
  intro hall
  let c0 := castA (erasedAtomQ o 0)
  let ch := castA (cornerAtomQ o)
  have hc0 : IsAtom c0 := by
    rw [show c0 = nineLetterAtom (0, o) from castA_erasedAtomQ o 0]
    exact nineLetterAtom_isAtom _
  have hch : IsAtom ch :=
    ⟨by rw [← castA_jmul, cornerAtomQ_idem], by rw [← castA_tr, cornerAtomQ_tr]; norm_num⟩
  have hc0h : jordanMul c0 ch = 0 := by
    rw [← castA_jmul, cornerAtomQ_orth, castA_zero']
  have hz0 : tracePairing z c0 = 0 := by
    rw [show c0 = nineLetterAtom (0, o) from castA_erasedAtomQ o 0]; exact hall 0
  have hz1 : tracePairing z (castA (erasedAtomQ o 1)) = 0 := by
    rw [castA_erasedAtomQ]; exact hall 1
  have hz0j : jordanMul c0 z = 0 := by
    rw [jordanMul_comm]
    exact (tracePairing_eq_zero_iff_jordanMul_eq_zero_of_isPositive z c0 hz
      (isPositive_idempotent _ hc0.1)).mp hz0
  have hfix : quadraticMap (albertUnit - c0) z = z :=
    native_complement_quadratic_fixed_zero c0 z hc0.1 ((mem_nativePeirceZero _ _).mpr hz0j)
  have hcomp : castA (cornerCompressionQ o) =
      quadraticMap (albertUnit - c0) (castA (erasedAtomQ o 1)) := by
    rw [cornerCompressionQ, castA_U, castA_sub, castA_unit]
  have hzc : tracePairing z (castA (cornerCompressionQ o)) = 0 := by
    rw [hcomp, ← quadraticMap_self_adjoint, hfix, hz1]
  have hzh : tracePairing z ch = 0 := by
    change tracePairing z (castA ((cornerCompressionQ o).smul _)) = 0
    rw [castA_smul, tracePairing_smul_right, hzc, mul_zero]
  let p := albertUnit - (c0 + ch)
  have hp : IsAtom p := isAtom_unit_sub_add c0 ch hc0 hch hc0h
  have hzp : z = p := by
    have h := ray_of_complement_pairing_zero p z hp (isPositive_idempotent _ hz.1) (by
      dsimp only [p]
      rw [sub_sub_cancel, tracePairing_add_left, tracePairing_comm c0, hz0,
        tracePairing_comm ch, hzh, add_zero])
    rw [hz.2, one_smul] at h
    exact h
  have hpQ : p = castA (cornerComplementQ o) := by
    rw [cornerComplementQ, castA_sub, castA_add, castA_unit]
  have h2 := hall 2
  rw [hzp, hpQ, ← castA_erasedAtomQ, ← castA_tp] at h2
  exact cornerComplementQ_pairing o (by exact_mod_cast h2)

/-! ### Outcome operators with unrecorded settings -/

theorem erasedNineLetterMap_eq (o : Fin 3) :
    erasedNineLetterMap o = ∑ s : Fin 3, nineLetterMap (s, o) := by
  classical
  unfold erasedNineLetterMap albertOutcomeLetter
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single o]
  · simp [relabelKernel]
  · intro j _ hj
    simp [relabelKernel, hj]
  · simp

theorem erasedNineLetterMap_apply (o : Fin 3) (x : Albert) :
    erasedNineLetterMap o x =
      (1 / 18 : ℝ) • ∑ s : Fin 3, quadraticMap (albertUnit + nineLetterAtom (s, o)) x := by
  rw [erasedNineLetterMap_eq, LinearMap.sum_apply, Finset.smul_sum]
  simp only [nineLetterMap_apply]

theorem erasedNineLetterMap_positive (o : Fin 3) (x : Albert) (hx : IsPositive x) :
    IsPositive (erasedNineLetterMap o x) := by
  rw [erasedNineLetterMap_eq, LinearMap.sum_apply]
  exact nativePositive_sum _ _ fun s _ => nineLetterMap_positive _ hx

theorem erasedNineLetterMap_selfAdjoint (o : Fin 3) (x y : Albert) :
    tracePairing (erasedNineLetterMap o x) y = tracePairing x (erasedNineLetterMap o y) := by
  rw [erasedNineLetterMap_eq, LinearMap.sum_apply, LinearMap.sum_apply]
  rw [show (∑ s, nineLetterMap (s, o) x) = ∑ s, (1 : ℝ) • nineLetterMap (s, o) x by simp,
    show (∑ s, nineLetterMap (s, o) y) = ∑ s, (1 : ℝ) • nineLetterMap (s, o) y by simp,
    tracePairing_sum_smul_left, tracePairing_sum_smul_right]
  simp only [one_mul, nineLetterMap_self_adjoint]

theorem erasedNineLetterMap_trace_sum (x : Albert) :
    ∑ o, albertTrace (erasedNineLetterMap o x) = albertTrace x := by
  simp only [erasedNineLetterMap_eq, LinearMap.sum_apply, ← Jordan.Native.nativeTrace_apply,
    map_sum]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  simp only [Jordan.Native.nativeTrace_apply]
  exact nineLetterMap_trace_sum x

theorem erasedNineLetterMap_trace_pos (o : Fin 3) (x : Albert) (hx : IsPositive x) (hx₀ : x ≠ 0) :
    0 < albertTrace (erasedNineLetterMap o x) := by
  have htx : 0 < albertTrace x :=
    lt_of_le_of_ne (isPositive_trace_nonnegative _ hx)
      (fun h => hx₀ ((isPositive_trace_eq_zero _ hx).mp h.symm))
  have hterm (s : Fin 3) : albertTrace x ≤
      albertTrace (quadraticMap (albertUnit + nineLetterAtom (s, o)) x) := by
    have hc := nineLetterAtom_isAtom (s, o)
    have hsq : jordanMul (albertUnit + nineLetterAtom (s, o)) (albertUnit + nineLetterAtom (s, o)) =
        albertUnit + (3 : ℝ) • nineLetterAtom (s, o) := by
      simp only [jordanMul_add_left, jordanMul_add_right, jordanMul_albertUnit_left,
        jordanMul_albertUnit_right, hc.1]
      module
    rw [albertTrace_quadraticMap, hsq, tracePairing_add_left, tracePairing_smul_left,
      tracePairing_comm albertUnit, tracePairing_unit_right]
    have := tracePairing_positive_nonnegative _ _ (isPositive_idempotent _ hc.1) hx
    linarith
  rw [erasedNineLetterMap_apply, albertTrace_smul, ← Jordan.Native.nativeTrace_apply, map_sum]
  simp only [Jordan.Native.nativeTrace_apply]
  have hsum : 3 * albertTrace x ≤
      ∑ s : Fin 3, albertTrace (quadraticMap (albertUnit + nineLetterAtom (s, o)) x) := by
    have := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hterm s)
    simpa using this
  have : 0 < ∑ s : Fin 3, albertTrace (quadraticMap (albertUnit + nineLetterAtom (s, o)) x) := by
    linarith
  positivity

theorem erasedNineLetterMap_atom_not_ray (o : Fin 3) (x q : Albert) (hx : IsAtom x)
    (hq : IsAtom q) (k : ℝ) : erasedNineLetterMap o x ≠ k • q := by
  intro h
  rw [erasedNineLetterMap_apply] at h
  apply sum_quadratic_atom_not_ray (fun s => nineLetterAtom (s, o))
    (fun s => nineLetterAtom_isAtom _) (fun s t hst => (erased_overlap o s t hst).1)
    (fun s t hst => (erased_overlap o s t hst).2) (erased_noOrth o) x q hx hq (18 * k)
  rw [← smul_smul, ← h, smul_smul]
  norm_num

/-- The three outcome operators with unrecorded settings admit one nonnegative family for all
states. -/
theorem erasedNineLetter_classicalFamily :
    Nonempty (ClassicalFamily Jordan.Native.nativeTrace erasedNineLetterMap
      {ρ : Albert | IsDensity ρ}) :=
  classicalFamily_of_noRays erasedNineLetterMap
    (fun o x hx => erasedNineLetterMap_positive o x hx) erasedNineLetterMap_selfAdjoint
    erasedNineLetterMap_trace_pos (fun o x q k hx hq => erasedNineLetterMap_atom_not_ray o x q hx hq k)
    erasedNineLetterMap_trace_sum

/-- With the setting unrecorded at every site, the outcome marginal of the nine-letter process
has nonnegative transition matrices `T 0, T 1, T 2` of positive finite size, independent
of the Albert state. Their sum has unit column sums. Each state admits a probability
vector `x` with `p(o₁ … o_L) = 𝟙ᵀ T o_L ⋯ T o₁ x` for every length and word. -/
theorem nineLetter_erased_classical :
    ∃ (n : ℕ) (T : Fin 3 → Matrix (Fin n) (Fin n) ℝ), 0 < n ∧
      (∀ o i j, 0 ≤ T o i j) ∧ (∀ j, ∑ o, ∑ i, T o i j = 1) ∧
      ∀ ρ : AlbertDensity, ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
        ∀ (L : ℕ) (w : Word (Fin 3) L),
          (relabel Prod.snd (nineLetterDistributionFrom ρ L)).mass w =
            ∑ i, (wordMap (fun o => (T o).mulVecLin) (List.ofFn w) x) i := by
  obtain ⟨C⟩ := erasedNineLetter_classicalFamily
  refine ⟨C.size, C.letter, C.size_pos, C.nonnegative, C.normalized, fun ρ => ?_⟩
  obtain ⟨μ, hμ⟩ := C.realizes ρ.val ρ.property
  refine ⟨μ.mass, μ.nonnegative, μ.sum_mass, fun L w => ?_⟩
  rw [hμ (List.ofFn w)]
  change (relabel Prod.snd (albertDistribution nineLetterMap
    (fun a _ hx => nineLetterMap_positive a hx) nineLetterMap_trace_sum L ρ)).mass w = _
  rw [relabel_albert_mass]
  rfl

/-- Non-vacuity of the quantifier over starts. -/
example : Nonempty AlbertDensity := ⟨⟨tracialStart, tracialStart_density⟩⟩

end FiniteMemory.Noise
