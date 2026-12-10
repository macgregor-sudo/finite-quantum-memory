/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Jordan.ConeGroupEquality
public import FiniteMemory.Stationary.CongruenceExponential
public import FiniteMemory.Stationary.InnerDerivations
public import FiniteMemory.Stationary.JordanGauge

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan.EuclideanJordanData

open AlbertSequential Module NormedSpace Tools
open scoped Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {d : ℕ} (ι : FaithfulHermitianJordanEmbedding J.product d)

/-- Invertible cone actions admitting an invertible matrix congruence on the Jordan image. -/
def congruenceActions : Subgroup ((End ℝ E)ˣ) where
  carrier := {g | ∃ V : (ComplexMatrix d)ˣ,
    ∀ x, matrixCongruence V.val (ι.map x) = ι.map (g.val x)}
  one_mem' := ⟨1, fun _ => by simp⟩
  mul_mem' {g h} := by
    rintro ⟨V, hV⟩ ⟨W, hW⟩
    refine ⟨V * W, fun x => ?_⟩
    rw [Units.val_mul, Units.val_mul, matrixCongruence_mul, hW, hV, mul_apply_eq_comp]
  inv_mem' {g} := by
    rintro ⟨V, hV⟩
    exact ⟨V⁻¹, embedding_inverse_congruence ι g V hV⟩

theorem exp_mem_congruenceActions (Z : End ℝ E) (B : ComplexMatrix d)
    (hB : ∀ x, congruenceTangent B (ι.map x) = ι.map (Z x)) :
    expEndUnit Z ∈ congruenceActions ι := by
  let : NormedAlgebra ℚ (ComplexMatrix d) := NormedAlgebra.restrictScalars ℚ ℝ _
  let V : (ComplexMatrix d)ˣ := (NormedSpace.isUnit_exp B).unit
  refine ⟨V, fun x => ?_⟩
  have h := expEnd_intertwines ι.map Z (congruenceTangent B) hB x
  rw [expEnd_congruenceTangent] at h
  simpa only [coe_expEndUnit, V, IsUnit.unit_spec, congruenceLinear_apply, matrixCongruence_apply,
    Matrix.star_eq_conjTranspose] using h

private theorem congruenceTangent_add_apply (B C X : ComplexMatrix d) :
    congruenceTangent (B + C) X = congruenceTangent B X + congruenceTangent C X := by
  simp only [congruenceTangent_apply, star_add, add_mul, mul_add]
  abel

private theorem congruenceTangent_smul_apply (r : ℝ) (B X : ComplexMatrix d) :
    congruenceTangent (r • B) X = r • congruenceTangent B X := by
  simp only [congruenceTangent_apply, star_smul, star_trivial, smul_add, Matrix.mul_smul, Matrix.smul_mul]

private theorem embedding_star (x : E) : star (ι.map x) = ι.map x := ι.hermitian x

private theorem has_infinitesimal_multiplication_lift (y : E) :
    ∃ B : ComplexMatrix d, ∀ x,
      congruenceTangent B (ι.map x) = ι.map (J.product.product y x) := by
  refine ⟨(1 / 2 : ℝ) • ι.map y, fun x => ?_⟩
  rw [congruenceTangent_smul_apply, congruenceTangent_apply, embedding_star ι, ι.jordan]

private theorem has_infinitesimal_innerDerivation_lift (y z : E) :
    ∃ B : ComplexMatrix d, ∀ x,
      congruenceTangent B (ι.map x) = ι.map (J.product.innerDerivation y z x) := by
  let B := ι.map y * ι.map z - ι.map z * ι.map y
  have hB : star B = -B := by
    change star (ι.map y * ι.map z - ι.map z * ι.map y) = _
    rw [star_sub, star_mul, star_mul, embedding_star ι, embedding_star ι, neg_sub]
  refine ⟨(1 / 4 : ℝ) • B, fun x => ?_⟩
  rw [congruenceTangent_smul_apply, congruenceTangent_apply, hB]
  simp only [B, J.product.innerDerivation_apply, map_sub, ι.jordan, mul_neg, sub_mul, mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, smul_add, smul_smul, Matrix.mul_assoc]
  module

theorem exists_infinitesimal_congruence_lift (Z : End ℝ E) (hZ : Z ∈ J.reducedStructureLie) :
    ∃ B : ComplexMatrix d, ∀ x, congruenceTangent B (ι.map x) = ι.map (Z x) := by
  obtain ⟨D, y, hD, _, rfl⟩ := J.mem_reducedStructureLie.mp hZ
  have hD' : D ∈ J.innerDerivationSpan := J.innerDerivationSpan_eq_derivations ▸ hD
  have hder : ∃ B : ComplexMatrix d, ∀ x, congruenceTangent B (ι.map x) = ι.map (D x) := by
    apply Submodule.span_induction (p := fun T _ => ∃ B : ComplexMatrix d,
      ∀ x, congruenceTangent B (ι.map x) = ι.map (T x)) _ _ _ _ hD'
    · rintro _ ⟨x, y, rfl⟩
      exact has_infinitesimal_innerDerivation_lift ι x y
    · exact ⟨0, fun _ => by simp⟩
    · rintro D R _ _ ⟨B, hB⟩ ⟨C, hC⟩
      exact ⟨B + C, fun x => by rw [congruenceTangent_add_apply, hB, hC, LinearMap.add_apply, map_add]⟩
    · rintro r D _ ⟨B, hB⟩
      exact ⟨r • B, fun x => by rw [congruenceTangent_smul_apply, hB, LinearMap.smul_apply, map_smul]⟩
  obtain ⟨B, hB⟩ := hder
  obtain ⟨C, hC⟩ := has_infinitesimal_multiplication_lift ι y
  exact ⟨B + C, fun x => by rw [congruenceTangent_add_apply, hB, hC, LinearMap.add_apply, map_add]⟩

/-- Infinitesimal covariance suffices for every letter in the connected determinant-one
group `G` of cone automorphisms. The witnesses may be chosen independently for individual letters. -/
theorem coneGroup_le_congruenceActions (hJ : J.IsSimple)
    (hLift : ∀ Z ∈ J.reducedStructureLie, ∃ B : ComplexMatrix d,
      ∀ x, congruenceTangent B (ι.map x) = ι.map (Z x)) :
    J.coneGroup ≤ congruenceActions ι := by
  let : Nontrivial E := ⟨J.unit, 0, hJ.1⟩
  rw [← J.expGeneratedGroup_eq_coneGroup hJ]
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨Z, hZ, rfl⟩
  obtain ⟨B, hB⟩ := hLift Z hZ
  exact exp_mem_congruenceActions ι Z B hB

variable {A : Type*} [Fintype A] {p : WordLaw A} {L : LinearModel p E}

theorem exists_normalized_stationary_of_infinitesimal_covariance (hJ : J.IsSimple)
    (hLift : ∀ Z ∈ J.reducedStructureLie, ∃ B : ComplexMatrix d,
      ∀ x, congruenceTangent B (ι.map x) = ι.map (Z x))
    (hLetters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ), 0 < c ∧ g ∈ J.coneGroup ∧ L.letter a = c • g.val)
    {u : E} (hu : u ∈ J.interiorCone) (hstart : L.start ∈ J.cone)
    (hread : ∀ x, L.readout x = J.traceForm u x)
    (hN : L.Normalized) (hS : L.Stationary) :
    ∃ Q : CPRealization p d, Q.Normalized ∧ Q.Stationary := by
  choose c g hc hg he using hLetters
  have hamplitude (a : A) : ∃ V : (ComplexMatrix d)ˣ,
      ∀ x, matrixCongruence V.val (ι.map x) = ι.map ((g a).val x) :=
    coneGroup_le_congruenceActions ι hJ hLift (hg a)
  choose V hV using hamplitude
  exact exists_cpRealization_of_embedding ι hJ ⟨g, c, fun a => (hc a).le, he, V, hV⟩
    hu hstart hread hN hS

include ι in
theorem exists_normalized_stationary_of_connected_embedding (hJ : J.IsSimple)
    (hLetters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ), 0 < c ∧ g ∈ J.coneGroup ∧ L.letter a = c • g.val)
    {u : E} (hu : u ∈ J.interiorCone) (hstart : L.start ∈ J.cone)
    (hread : ∀ x, L.readout x = J.traceForm u x)
    (hN : L.Normalized) (hS : L.Stationary) :
    ∃ Q : CPRealization p d, Q.Normalized ∧ Q.Stationary :=
  exists_normalized_stationary_of_infinitesimal_covariance ι hJ (exists_infinitesimal_congruence_lift ι)
    hLetters hu hstart hread hN hS

end FiniteMemory.Jordan.EuclideanJordanData
