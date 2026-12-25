module

public import FiniteMemory.Discussion.QuaternionicConeEquality
public import FiniteMemory.Stationary.Criterion

/-! The defining restricted weight and the least size for quaternionic Hermitian matrices. -/

@[expose] public section
noncomputable section

open scoped Quaternion FiniteMemory Matrix
open AlbertSequential Module FiniteMemory.Jordan

namespace FiniteMemory.HermitianMatrixCoordinates

/-- The two complex coordinates of each quaternionic defining coordinate. -/
def quaternionicBlockIndex (n : ℕ) : (Fin n × Fin 2) ≃ Fin (2*n) :=
  Fintype.equivOfCardEq (by simp [Nat.mul_comm])

/-- The real diagonal acts with its defining weight twice in every quaternionic block. -/
theorem quaternionicBlockRepresentation_realDiagonal {n : ℕ} (d : Fin n → ℝ) :
    quaternionicBlockRepresentation n (Matrix.diagonal fun i => (d i : ℍ[ℝ])) =
      Matrix.diagonal (fun j => (d ((quaternionicBlockIndex n).symm j).1 : ℂ)) := by
  let e := quaternionicBlockIndex n
  have hs (r : ℝ) : Quaternion.toComplexMatrix (r : ℍ[ℝ]) = r • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change Quaternion.toComplexMatrix (algebraMap ℝ ℍ[ℝ] r) = _
    rw [show Quaternion.toComplexMatrix (algebraMap ℝ ℍ[ℝ] r) = _ from
      Quaternion.toComplexMatrix.toAlgHom.commutes r,Algebra.algebraMap_eq_smul_one]
  apply Matrix.ext
  intro j k
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective j
  obtain ⟨⟨b,l⟩,rfl⟩ := e.surjective k
  have h (x y : Fin n × Fin 2) :
      quaternionicBlockRepresentation n (Matrix.diagonal fun a => (d a : ℍ[ℝ])) (e x) (e y) =
        Quaternion.toComplexMatrix ((Matrix.diagonal fun a => (d a : ℍ[ℝ])) x.1 y.1) x.2 y.2 := by
    change Quaternion.toComplexMatrix
      ((Matrix.diagonal fun a => (d a : ℍ[ℝ])) (e.symm (e x)).1 (e.symm (e y)).1)
      (e.symm (e x)).2 (e.symm (e y)).2 = _
    simp only [e.symm_apply_apply]
  rw [h]
  change _ = (Matrix.diagonal (fun j => (d (e.symm j).1 : ℂ))) (e (a,i)) (e (b,l))
  by_cases h : a = b
  · subst b
    by_cases h' : i = l
    · subst l
      simp [Matrix.diagonal_apply_eq,hs,Matrix.smul_apply,e.symm_apply_apply]
    · simp [Matrix.diagonal_apply_eq,hs,Matrix.smul_apply,h']
  · have hj : e (a,i) ≠ e (b,l) := fun he => h (congrArg Prod.fst (e.injective he))
    simp [Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ hj]

/-- The coordinate basis realizes the restricted weights `tᵢ`, each on two eigendirections. -/
theorem quaternionicDefining_restricted_weight {n : ℕ} (d : Fin n → ℝ) (i : Fin n) (k : Fin 2) :
    (quaternionicBlockRepresentation n (Matrix.diagonal fun j => (d j : ℍ[ℝ]))) *ᵥ
      Pi.single (quaternionicBlockIndex n (i,k)) 1 =
      Pi.single (quaternionicBlockIndex n (i,k)) (d i : ℂ) := by
  rw [quaternionicBlockRepresentation_realDiagonal,Matrix.diagonal_mulVec_single]
  simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℍ[ℝ] n)

include C

/-- For quaternionic Hermitian matrices: the real dimension, the rank and the least size of a
faithful Jordan representation. -/
theorem quaternionic_table_values (hJ : J.IsSimple) (hn : 2 ≤ n) :
    finrank ℝ E = n * (2*n-1) ∧ J.capacity = n ∧
      IsLeast {d : ℕ | Nonempty (FaithfulHermitianJordanEmbedding J.product d)} (2*n) :=
  ⟨C.quaternion_carrier_dimension,C.capacity_eq_matrixSize,C.isLeast_quaternionic_embedding_dim hn hJ⟩

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I] {p : WordLaw A} (L : LinearModel p E)

/-- For quaternionic Hermitian matrices a normalized stationary CP realization attains the least
size. -/
theorem quaternionic_least_finiteRealization (hJ : J.IsSimple) (hn : 2 ≤ n)
    (b : Basis I ℝ E) (hdense : L.DenseWordUnitsIn b J.coneGroup) (hm : L.Minimal)
    (hLetters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ),
      0 < c ∧ g ∈ J.coneGroup ∧ L.letter a = c • g.val)
    (hN : p.Normalized) (hS : p.Stationary) :
    IsLeast {k : ℕ | Nonempty (CPRealization p k)} (2*n) ∧
      ∃ R : CPRealization p (2*n), R.Normalized ∧ R.Stationary :=
  J.least_finiteRealization_of_least_embedding L hJ (C.rank_eq_matrixSize ▸ hn)
    b hdense hm hLetters hN hS (C.isLeast_quaternionic_embedding_dim hn hJ)

end FiniteMemory.HermitianMatrixCoordinates
