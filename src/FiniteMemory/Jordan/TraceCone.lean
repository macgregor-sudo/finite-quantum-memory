module

public import FiniteMemory.Jordan.QuadraticExponential
public import FiniteMemory.Jordan.TraceAdjoint
public import JordanConeUnitInterior
public import PositiveBilinearNull
public import Mathlib.Analysis.Convex.Topology

/-! The square cone and the canonical trace pairing are dual to one another. -/

@[expose] public section
noncomputable section

open AlbertSequential Module
open scoped BigOperators

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

theorem trace_nonnegative_of_cone {x : E} (hx : x ∈ J.cone) : 0 ≤ J.trace x := by
  obtain ⟨y, rfl⟩ := hx
  by_cases hy : y = 0
  · simp [hy]
  exact (J.traceForm_self_pos hy).le

theorem trace_quadratic_left (c x : E) :
    J.trace (J.product.quadraticRepresentation c x) =
      J.traceForm (J.product.product c c) x := by
  rw [J.product.quadraticRepresentation_apply, map_sub, map_smul, smul_eq_mul]
  change 2 * J.traceForm c (J.product.product c x) -
    J.traceForm (J.product.product c c) x = J.traceForm (J.product.product c c) x
  rw [← J.traceForm_associative]
  ring

theorem traceForm_idempotent_cone_nonnegative {c x : E} (hc : J.IsIdempotent c)
    (hx : x ∈ J.cone) : 0 ≤ J.traceForm c x := by
  have h := J.trace_nonnegative_of_cone (J.quadratic_mem_cone c hx)
  rwa [J.trace_quadratic_left, hc] at h

theorem Frame.traceForm_atom_diagonal {n : ℕ} (F : J.Frame n) (a : Fin n → ℝ) (i : Fin n) :
    J.traceForm (F.atom i) (F.diagonal a) = a i := by
  rw [traceForm, J.product.commutative, F.mul_diagonal_atom, map_smul, J.trace_atom (F.isAtom i),
    smul_eq_mul, mul_one]

theorem Frame.diagonal_mem_cone_iff {n : ℕ} (F : J.Frame n) (a : Fin n → ℝ) :
    F.diagonal a ∈ J.cone ↔ ∀ i, 0 ≤ a i := by
  constructor
  · intro ha i
    have h := J.traceForm_idempotent_cone_nonnegative (F.isAtom i).1 ha
    rwa [Frame.traceForm_atom_diagonal] at h
  · intro ha
    refine ⟨F.diagonal (fun i => Real.sqrt (a i)), ?_⟩
    rw [F.diagonal_square]
    congr 1
    funext i
    exact (Real.sq_sqrt (ha i)).symm

theorem traceForm_cone_nonnegative {x y : E} (hx : x ∈ J.cone) (hy : y ∈ J.cone) :
    0 ≤ J.traceForm x y := by
  obtain ⟨n, F, a, ha⟩ := J.spectral_resolution x
  change x = F.diagonal a at ha
  have hcoeff : ∀ i, 0 ≤ a i := (Frame.diagonal_mem_cone_iff J F a).mp (ha ▸ hx)
  rw [ha, Frame.diagonal]
  change 0 ≤ J.traceBilinForm (∑ i, a i • F.atom i) y
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, traceBilinForm_apply,
    smul_eq_mul]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (hcoeff i) (J.traceForm_idempotent_cone_nonnegative (F.isAtom i).1 hy)

theorem cone_selfDual (x : E) : x ∈ J.cone ↔ ∀ y ∈ J.cone, 0 ≤ J.traceForm x y := by
  refine ⟨fun hx _ hy => J.traceForm_cone_nonnegative hx hy, ?_⟩
  intro h
  obtain ⟨n, F, a, ha⟩ := J.spectral_resolution x
  change x = F.diagonal a at ha
  rw [ha, Frame.diagonal_mem_cone_iff]
  intro i
  have hi := h (F.atom i) ⟨F.atom i, (F.isAtom i).1.symm⟩
  rwa [ha, J.traceForm_comm _ (F.atom i), Frame.traceForm_atom_diagonal] at hi

theorem traceAdjoint_maps_cone {T : End ℝ E}
    (hT : ∀ x ∈ J.cone, T x ∈ J.cone) {y : E} (hy : y ∈ J.cone) :
    J.traceAdjoint T y ∈ J.cone := by
  apply (J.cone_selfDual _).mpr
  intro x hx
  rw [J.traceAdjoint_pair]
  exact J.traceForm_cone_nonnegative hy (hT x hx)

theorem unit_mem_interiorCone : J.unit ∈ J.interiorCone :=
  J.product.unit_mem_interior_squareCone

theorem closure_interiorCone : closure J.interiorCone = J.cone := by
  rw [interiorCone, J.cone_convex.closure_interior_eq_closure_of_nonempty_interior
    ⟨J.unit, J.unit_mem_interiorCone⟩, J.cone_closed.closure_eq]

theorem cone_zero_pairing_support {c x : E} (hc : J.IsIdempotent c)
    (hx : x ∈ J.cone) (hcx : J.traceForm c x = 0) : J.product.product c x = 0 := by
  let B := J.product.functionalProductForm (J.traceBilinForm x)
  have hB (y z : E) : B y z = J.traceForm x (J.product.product y z) := rfl
  have hsym (y z : E) : B y z = B z y := by
    rw [hB, hB, J.product.commutative y z]
  have hpos (y : E) : 0 ≤ B y y :=
    J.traceForm_cone_nonnegative hx ⟨y, rfl⟩
  have hzero : B c c = 0 := by rw [hB, hc, J.traceForm_comm, hcx]
  have h := positiveBilinear_null_pair B hsym hpos c hzero (J.product.product x c)
  rw [hB, ← J.traceForm_associative, J.product.commutative x c] at h
  by_contra hn
  exact (J.traceForm_self_pos hn).ne' h

theorem trace_orthogonal_idempotents {c d : E} (hc : J.IsIdempotent c)
    (hd : J.IsIdempotent d) (hcd : J.traceForm c d = 0) :
    d ∈ J.peirceSpace c 0 ∧ J.product.product c d = 0 := by
  have h := J.cone_zero_pairing_support hc ⟨d, hd.symm⟩ hcd
  exact ⟨J.mem_peirceSpace.mpr (by rw [h, zero_smul]), h⟩

end FiniteMemory.Jordan.EuclideanJordanData
