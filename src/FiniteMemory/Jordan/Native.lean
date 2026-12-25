module

public import FiniteMemory.Jordan.Peirce
public import Bridge.Atoms
public import HorizonFive.Symbols
public import NativeHalfSubspaces
public import NativeTraceRiesz

/-! The Euclidean data for the Albert algebra of the pinned dependency. The recovered copy of the
algebra in the `albert-sequential-measurements` dependency supplies the trace inner product, while
the original coordinates retain their published product, unit, trace, and positive cone. -/

@[expose] public section
noncomputable section

open AlbertSequential AlbertSequential.NativeAnalysis
open scoped BigOperators RealInnerProductSpace

namespace FiniteMemory.Jordan.Native

abbrev coordinateEquiv : Albert ≃ₗ[ℝ] Glennie.Albert := recoveredCoordinateEquiv

abbrev nativeProduct : UnitalJordanProduct Albert := HorizonFive.albertJordanProduct

/-- The product of the `albert-sequential-measurements` dependency, transported to the Albert
algebra with its trace inner product. -/
def data : EuclideanJordanData Glennie.Albert where
  product := nativeProduct.transportProduct coordinateEquiv.symm
  associative_inner x y z := by
    have hm (u v : Glennie.Albert) :
        (nativeProduct.transportProduct coordinateEquiv.symm).product u v = Glennie.jordan u v := by
      change coordinateEquiv (jordanMul (coordinateEquiv.symm u) (coordinateEquiv.symm v)) = _
      rw [recoveredCoordinateEquiv_jordanMul, coordinateEquiv.apply_symm_apply,
        coordinateEquiv.apply_symm_apply]
    rw [hm, hm]
    exact Glennie.inner_jordan_associative x y z

@[simp] theorem map_product (x y : Albert) :
    coordinateEquiv (jordanMul x y) = data.product.product (coordinateEquiv x) (coordinateEquiv y) := by
  change coordinateEquiv (jordanMul x y) =
    coordinateEquiv (jordanMul (coordinateEquiv.symm (coordinateEquiv x))
      (coordinateEquiv.symm (coordinateEquiv y)))
  rw [coordinateEquiv.symm_apply_apply, coordinateEquiv.symm_apply_apply]

@[simp] theorem map_unit : coordinateEquiv albertUnit = data.unit := rfl

@[simp] theorem map_quadratic (a x : Albert) :
    coordinateEquiv (quadraticMap a x) =
      data.product.quadraticRepresentation (coordinateEquiv a) (coordinateEquiv x) := by
  simp only [quadraticMap, two_smul, map_sub, map_add, map_product,
    data.product.quadraticRepresentation_apply]

theorem atom_iff (p : Albert) : data.IsAtom (coordinateEquiv p) ↔ AlbertSequential.IsAtom p := by
  rw [show data.IsAtom (coordinateEquiv p) ↔ nativeProduct.IsPrimitive p by
    change (nativeProduct.transportProduct coordinateEquiv.symm).IsPrimitive
      (coordinateEquiv p) ↔ _
    rw [nativeProduct.transportProduct_isPrimitive_iff, coordinateEquiv.symm_apply_apply],
    isAtom_iff_primitive]
  constructor
  · rintro ⟨hidem, hnz, hsplit⟩
    refine ⟨hidem, hnz, ?_⟩
    rintro ⟨q, r, hq, hr, hq0, hr0, hqr, hsum⟩
    exact (hsplit q r hq hr hqr hsum.symm).elim hq0 hr0
  · rintro ⟨hidem, hnz, hsplit⟩
    refine ⟨hidem, hnz, ?_⟩
    intro q r hq hr hqr hsum
    by_contra! h
    exact hsplit ⟨q, r, hq, hr, h.1, h.2, hqr, hsum.symm⟩

def nativeTrace : Albert →ₗ[ℝ] ℝ := tracePairingFunctional albertUnit

@[simp] theorem nativeTrace_apply (x : Albert) : nativeTrace x = albertTrace x := by
  change tracePairing albertUnit x = _
  rw [tracePairing_comm, tracePairing_unit_right]

theorem trace_eq : data.trace = nativeTrace.comp coordinateEquiv.symm.toLinearMap := by
  apply data.product.normalized_trace_unique data.associative_inner
  · exact fun _ h => data.trace_atom h
  · intro q hq
    have hp := (atom_iff (coordinateEquiv.symm q)).mp (by simpa using hq)
    exact (nativeTrace_apply _).trans hp.2

@[simp] theorem map_trace (x : Albert) :
    data.trace (coordinateEquiv x) = albertTrace x := by
  rw [trace_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
    coordinateEquiv.symm_apply_apply, nativeTrace_apply]

@[simp] theorem map_traceForm (x y : Albert) :
    data.traceForm (coordinateEquiv x) (coordinateEquiv y) = tracePairing x y := by
  rw [EuclideanJordanData.traceForm, ← map_product, map_trace]
  rfl

@[simp] theorem mem_cone_iff (x : Albert) : coordinateEquiv x ∈ data.cone ↔ IsPositive x := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨coordinateEquiv.symm y, coordinateEquiv.injective ?_⟩
    rw [map_product, coordinateEquiv.apply_symm_apply]
    exact hy
  · rintro ⟨y, rfl⟩
    exact ⟨coordinateEquiv y, map_product y y⟩

/-- Transport of the ordered frame of the `albert-sequential-measurements` dependency to
the Euclidean Jordan interface. -/
def frame (F : NativeJordanFrame) : data.Frame 3 where
  atom i := coordinateEquiv (F.atom i)
  isAtom i := (atom_iff _).mpr (F.atoms i)
  orthogonal i j hij := by rw [← map_product, F.orthogonal i j hij, map_zero]
  sum_eq_unit := by rw [← map_sum, F.sum_unit, map_unit]

def standardFrame : data.Frame 3 :=
  frame ⟨diagAtom, diagAtom_isAtom, fun _ _ hij => diagAtom_orthogonal hij, diagAtom_sum_eq_unit⟩

theorem rank_eq_three : data.rank = 3 := (data.frame_size_eq_rank standardFrame).symm

/-- For two Albert idempotents with zero trace pairing, the second lies in the first's
Peirce 0-space and their Jordan product vanishes. -/
theorem orthogonal_idempotents (c d : Albert) (hc : jordanMul c c = c)
    (hd : jordanMul d d = d) (hcd : tracePairing c d = 0) :
    d ∈ nativePeirceZero c ∧ jordanMul c d = 0 := by
  have h := data.orthogonal_idempotents_of_inner
    (c := coordinateEquiv c) (d := coordinateEquiv d)
    (by rw [show data.IsIdempotent (coordinateEquiv c) ↔
      data.product.product (coordinateEquiv c) (coordinateEquiv c) = coordinateEquiv c from Iff.rfl,
      ← map_product, hc])
    (by rw [show data.IsIdempotent (coordinateEquiv d) ↔
      data.product.product (coordinateEquiv d) (coordinateEquiv d) = coordinateEquiv d from Iff.rfl,
      ← map_product, hd])
    (by exact (recoveredCoordinateEquiv_tracePairing c d).trans hcd)
  have hzero : jordanMul c d = 0 := by
    apply coordinateEquiv.injective
    rw [map_product, map_zero]
    exact h.2
  exact ⟨(mem_nativePeirceZero c d).mpr hzero, hzero⟩

example : diagAtom 1 ∈ nativePeirceZero (diagAtom 0) ∧
    jordanMul (diagAtom 0) (diagAtom 1) = 0 := by
  exact orthogonal_idempotents _ _ (diagAtom_isAtom 0).1 (diagAtom_isAtom 1).1
    (by rw [tracePairing, diagAtom_orthogonal (by decide), albertTrace_zero])

end FiniteMemory.Jordan.Native
