/- SPDX-License-Identifier: Apache-2.0 -/

module

public import FiniteMemoryTargets.ReadModel
public import FiniteMemoryTargets.PublicJordan
public import FiniteMemoryTargets.WordCoordinates
public import FiniteMemory.Tools.ClassicalLie
public import FiniteMemory.Jordan.ConeGroupEquality
public import FiniteMemory.Jordan.StructureSemisimple

@[expose] public section

namespace FiniteMemoryTargets

open FiniteMemory FiniteMemory.Jordan FiniteMemory.Tools Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem centered_idempotent_ne_zero (J : EuclideanJordanData E) {p : E}
    (hp₀ : p ≠ 0) (hp₁ : p ≠ J.unit) (hpp : J.product.product p p = p) :
    J.traceZeroPart p ≠ 0 := by
  intro h
  let c := J.unitCoefficient p
  have hp : p = c • J.unit := sub_eq_zero.mp h
  have he : J.unit ≠ 0 := fun he => hp₀ (by simp [hp, he])
  have hs : (c * c) • J.unit = c • J.unit := by
    have h := hpp
    rw [hp, map_smul, J.product.commutative (c • J.unit) J.unit, J.product.unit_left, smul_smul] at h
    exact h
  have hcz : (c * c - c) • J.unit = 0 := by rw [sub_smul, hs, sub_self]
  have hc : c * c - c = 0 := (smul_eq_zero.mp hcz).resolve_right he
  have hc' : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hc]
  rcases mul_eq_zero.mp hc' with h₀ | h₁
  · exact hp₀ (by simpa [h₀] using hp)
  · exact hp₁ (by simpa [sub_eq_zero.mp h₁] using hp)

private theorem not_diagonal_coneGroup (J : EuclideanJordanData E) (hJ : J.IsSimple)
    [Nontrivial E] {x : E} (hx : x ≠ 0) (ht : J.trace x = 0) :
    ¬ SimultaneouslyDiagonalizable (J.coneGroup : Set (Module.End ℝ E)ˣ) := by
  intro h
  have hAb := isLieAbelian_endLieAlgebra_of_simultaneouslyDiagonalizable J.coneGroup h
  rw [J.endLieAlgebra_coneGroup_eq hJ] at hAb
  let : IsLieAbelian J.reducedStructureLie := hAb
  let : LieAlgebra.HasTrivialRadical ℝ J.reducedStructureLie := J.reducedStructure_hasTrivialRadical hJ
  have hsub := LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian ℝ J.reducedStructureLie
  let z : J.reducedStructureLie := ⟨J.product.product x, J.multiplication_mem_reducedStructureLie ht⟩
  have hz : z = 0 := hsub.elim z 0
  have hzero : J.product.product x J.unit = 0 :=
    congrArg (fun Z : J.reducedStructureLie => (Z : Module.End ℝ E) J.unit) hz
  rw [J.product.commutative x J.unit, J.product.unit_left] at hzero
  exact hx hzero

/-- The library's obstruction on an arbitrary simple Euclidean Jordan algebra with a nonzero
proper idempotent, expressed using the nonnegative-realization predicate of the statement
interface (`classicalLaw`). -/
theorem not_classical_of_nativeJordan {p : WordLaw A} {N : ℕ}
    (J : EuclideanJordanData E) (hJ : J.IsSimple)
    (hRank : ∃ e, e ≠ 0 ∧ e ≠ J.unit ∧ J.product.product e e = e)
    (L : LinearModel p E) (hL : L.Minimal) (b : Basis (Fin N) ℝ E)
    (hDense : L.DenseWordUnitsIn b J.coneGroup) : ¬ classicalLaw (fun w => p w) := by
  obtain ⟨e, he₀, he₁, hee⟩ := hRank
  let : Nontrivial E := ⟨⟨e, 0, he₀⟩⟩
  let : TopologicalSpace (Module.End ℝ E)ˣ := endUnitTopology
  let : PreconnectedSpace J.coneGroup :=
    isPreconnected_iff_preconnectedSpace.mp J.coneGroup_isConnected.isPreconnected
  have hrange : J.coneGroup.subtype.range = J.coneGroup := by
    ext g
    exact ⟨fun ⟨x, h⟩ => h ▸ x.property, fun h => ⟨⟨g, h⟩, rfl⟩⟩
  have hdiag := not_diagonal_coneGroup J hJ (centered_idempotent_ne_zero J he₀ he₁ hee)
    (J.trace_traceZeroPart hJ e)
  have hNo := ClassicalRealization.no_classical_realization_of_dense_wordUnits L hL
    J.coneGroup.subtype continuous_subtype_val b (by rwa [hrange]) (by rwa [hrange])
  rintro ⟨n, C, hvec, hmat, hw⟩
  refine hNo n ⟨⟨C.letter, C.start, C.readout, hmat, fun i => (hvec i).1,
    fun i => (hvec i).2, fun w => ?_⟩⟩
  simpa only [wordMatrix_eq, dotProduct] using hw w

set_option backward.isDefEq.respectTransparency false in
/-- In the statement interface, a function on words has no nonnegative realization when it has a
quasi-realization on a simple Jordan algebra of rank at least two whose units are Zariski dense in
`coneGroup J`. -/
theorem public_not_classical {N : ℕ} (J : JordanSpace N) (M : Model A N)
    (p : List A → ℝ) (hp : models M p J) : ¬ classicalLaw p := by
  rcases hp with ⟨hempty, heval, hreach, hobs, hdense⟩
  let P : WordLaw A := ⟨p, fun w => (heval w).1, hempty⟩
  let b := publicBasis N
  let L := readModel b M P fun w => (heval w).2
  have hcoords : modelCoordinates L b = M := coordinates_readModel b M P _
  have hL : L.Minimal := (modelCoordinates_minimal_iff b P L).mpr (by
    rw [hcoords]
    exact ⟨hreach, hobs⟩)
  have hDense : L.DenseWordUnitsIn b (publicData J).coneGroup := by
    apply (coordinate_density L b (publicData_square J)).mpr
    rw [hcoords]
    exact hdense
  have hIdem : ∃ y : PublicHilbert N, y ≠ 0 ∧ y ≠ (publicData J).unit ∧
      (publicData J).product.product y y = y := by
    obtain ⟨x, hx₀, hx₁, hxx⟩ := J.rankTwo
    refine ⟨b.equivFun.symm x, (b.equivFun.symm.map_eq_zero_iff.not.mpr hx₀), ?_, ?_⟩
    · intro he
      apply hx₁
      rw [← publicData_unit J, ← he, b.equivFun.apply_symm_apply]
    · apply b.equivFun.injective
      rw [publicData_product, b.equivFun.apply_symm_apply]
      simpa only [b.equivFun.apply_symm_apply] using hxx
  exact not_classical_of_nativeJordan (publicData J) (publicData_simple J) hIdem L hL b hDense

end FiniteMemoryTargets
