module

public import FiniteMemoryTargets.RecordBridge
public import FiniteMemory.Twelve.Main

/-! Translate the Challenge statements on Albert cone lifts, Hankel-block ranks, Lemma 6.7 and
Lemma 6.8 to the statements proved in `FiniteMemory.Twelve.Main`. -/
@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open AlbertSequential
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false

theorem albertCone_eq : albertCone = FiniteMemory.Twelve.AlbertCone := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, jordan_eq y y⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (jordan_eq y y).trans hy.symm⟩

theorem complexLift_iff (k : ℕ) :
    complexLift k ↔ Nonempty (FiniteMemory.Twelve.ComplexPsdLift k) := by
  constructor
  · rintro ⟨S, χ, hS, hχ⟩
    exact ⟨⟨S, hS, χ, by rw [← albertCone_eq]; exact hχ⟩⟩
  · rintro ⟨L⟩
    exact ⟨L.slice, L.projection, L.hermitian, by rw [albertCone_eq]; exact L.image_psd⟩

theorem realLift_iff (k : ℕ) :
    realLift k ↔ Nonempty (FiniteMemory.Twelve.RealPsdLift k) := by
  constructor
  · rintro ⟨S, χ, hS, hχ⟩
    exact ⟨⟨S, hS, χ, by rw [← albertCone_eq]; exact hχ⟩⟩
  · rintro ⟨L⟩
    exact ⟨L.slice, L.projection, L.symmetric, by rw [albertCone_eq]; exact L.image_psd⟩

theorem quatLift_iff (k : ℕ) :
    quatLift k ↔ Nonempty (FiniteMemory.Twelve.QuatPsdLift k) := by
  constructor
  · rintro ⟨S, χ, hS, hχ⟩
    exact ⟨⟨S, hS, χ, by rw [← albertCone_eq]; exact hχ⟩⟩
  · rintro ⟨L⟩
    exact ⟨L.slice, L.projection, L.hermitian, by rw [albertCone_eq]; exact L.image_psd⟩

theorem psdFactors_iff (s t d : ℕ) :
    psdFactors s t d ↔ FiniteMemory.HasPSDFactorization (FiniteMemory.Twelve.cutTable s t) d := by
  constructor
  · rintro ⟨Q, R, hQ, hR, h⟩
    refine ⟨Q, R, hQ, hR, fun u v => ?_⟩
    simp [FiniteMemory.Twelve.cutTable, h u v]
  · rintro ⟨Q, R, hQ, hR, h⟩
    refine ⟨Q, R, hQ, hR, fun u v => ?_⟩
    rw [← FiniteMemory.hermitian_pairing_trace_real (hQ u).isHermitian (hR v).isHermitian, h]
    rfl

theorem slopeLine_eq (m : Oct) : slopeLine m = FiniteMemory.Twelve.lineSlope m := rfl

theorem lineAtInfinity_eq : lineAtInfinity = FiniteMemory.Twelve.lineInfinity := rfl

theorem normalizedState_eq : normalizedState = FiniteMemory.Twelve.prefixState := rfl

theorem densityStates_eq : densityStates = FiniteMemory.Twelve.densities := rfl

end FiniteMemoryTargets
