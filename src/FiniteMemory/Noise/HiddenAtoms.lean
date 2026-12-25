module

public import FiniteMemory.Noise.HiddenBinary
public import NativeCornerSpectralCoordinates
public import SubalgebraCoordsAndLine
public import NativePureStates

@[expose] public section

open scoped BigOperators

namespace FiniteMemory.Noise

open AlbertSequential AlbertSequential.NativeAnalysis

theorem tracePairing_atom_self (p : Albert) (hp : IsAtom p) : tracePairing p p = 1 := by
  rw [tracePairing, hp.1, hp.2]

theorem native_atom_ne_zero (p : Albert) (hp : IsAtom p) : p ≠ 0 := by
  intro h
  have ht := hp.2
  rw [h, albertTrace_zero] at ht
  exact zero_ne_one ht

/-- Two atoms have a common orthogonal atom, including when they coincide. -/
theorem exists_common_orthogonal_atom (x q : Albert) (hx : IsAtom x) (hq : IsAtom q) :
    ∃ z, IsAtom z ∧ jordanMul x z = 0 ∧ tracePairing z q = 0 := by
  let c := quadraticMap (albertUnit - x) q
  obtain ⟨hc, hct, _, hxc⟩ := complementAtomCompression hx hq
  change jordanMul c c = albertTrace c • c at hc
  change 0 ≤ albertTrace c at hct
  change jordanMul x c = 0 at hxc
  have hcpos : IsPositive c := isPositive_quadraticMap _ _ (isPositive_idempotent q hq.1)
  have eq_pair (z : Albert) (hz : jordanMul x z = 0) : tracePairing z q = tracePairing z c := by
    have he := native_complement_quadratic_fixed_zero x z hx.1 (mem_nativePeirceZero x z |>.mpr hz)
    change tracePairing z q = tracePairing z (quadraticMap (albertUnit - x) q)
    rw [← quadraticMap_self_adjoint, he]
  by_cases ht : albertTrace c = 0
  · have hc0 := (isPositive_trace_eq_zero c hcpos).mp ht
    obtain ⟨z, _, hz, _, _, _, _⟩ := nativeCorner_spectralAtoms x hx 0
    refine ⟨z, hz, z.property, ?_⟩
    rw [eq_pair z z.property, hc0, tracePairing, jordanMul_zero_right, albertTrace_zero]
  · let a := (albertTrace c)⁻¹ • c
    have ha_smul : albertTrace c • a = c := by
      dsimp only [a]
      rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
    have ha : IsAtom a := by
      constructor
      · dsimp only [a]
        rw [jordanMul_smul_left, jordanMul_smul_right, hc]
        simp only [smul_smul]
        congr 1
        field_simp
      · dsimp only [a]
        rw [albertTrace_smul, inv_mul_cancel₀ ht]
    have hxa : jordanMul x a = 0 := by
      dsimp only [a]
      rw [jordanMul_smul_right, hxc, smul_zero]
    let z := albertUnit - (x + a)
    have hsum : jordanMul (x + a) (x + a) = x + a := by
      rw [jordanMul_add_left, jordanMul_add_right, jordanMul_add_right,
        jordanMul_comm a x, hx.1, ha.1, hxa, zero_add, add_zero]
    have hz : IsAtom z := by
      constructor
      · exact complementary_idempotent _ hsum
      · change albertTrace (albertUnit - (x + a)) = 1
        rw [albertTrace_sub, albertTrace_add, hx.2, ha.2]
        have hu : albertTrace albertUnit = 3 := by norm_num [albertTrace, albertUnit]
        rw [hu]
        norm_num
    have hxz : jordanMul x z = 0 := by
      dsimp only [z]
      rw [jordanMul_sub_right, jordanMul_add_right, jordanMul_albertUnit_right,
        hx.1, hxa, add_zero, sub_self]
    have haz : jordanMul a z = 0 := by
      dsimp only [z]
      rw [jordanMul_sub_right, jordanMul_add_right, jordanMul_albertUnit_right,
        jordanMul_comm a x, hxa, ha.1, zero_add, sub_self]
    refine ⟨z, hz, hxz, ?_⟩
    rw [eq_pair z hxz, ← ha_smul, tracePairing_smul_right, tracePairing_comm z a,
      tracePairing, haz, albertTrace_zero, mul_zero]

/-- Atoms with no component in the Peirce `1/2`-space of one fixed atom `q` cannot generate the
Albert algebra. -/
theorem not_generates_of_line {ι : Type*} (p : ι → Albert) (q : Albert) (hq : IsAtom q)
    (h : ∀ j, p j ∈ (lineSubalgebra q hq).carrier) : ¬ GeneratesAlbert p := by
  intro hgen
  exact (h3Copy_not_le_line .R (H3Subalgebra .R) ⟨JordanSubalgebraIso.refl _⟩ q hq)
    (fun x _ => hgen x (lineSubalgebra q hq) h)

/-- A positive element supported by a rank-one idempotent belongs to its ray. -/
theorem ray_of_complement_pairing_zero (q y : Albert) (hq : IsAtom q) (hy : IsPositive y)
    (h : tracePairing (albertUnit - q) y = 0) : y = albertTrace y • q := by
  have he := (idempotent_support_lemma (complementary_idempotent q hq.1) hy h).1
  rw [jordanMul_sub_left, jordanMul_albertUnit_left, sub_eq_zero] at he
  have he' : quadraticMap q y = y := by
    unfold quadraticMap
    rw [hq.1, ← he, ← he]
    module
  rw [NativeAnalysis.quadraticMap_atom q y hq] at he'
  have htrace := congrArg albertTrace he'
  rw [albertTrace_smul, hq.2, mul_one] at htrace
  simpa only [htrace] using he'.symm

end FiniteMemory.Noise
