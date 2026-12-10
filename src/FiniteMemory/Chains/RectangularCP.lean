module

public import FiniteMemory.Chains.Purification
public import FiniteMemory.Corner.MatrixCompression

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains

private theorem kraus_amplifiesPositive {m n : ℕ} (K : List (Rect m n)) :
    FiniteMemory.RectAmplifiesPositive (AlbertSequential.rectangularKrausAction K) := by
  intro k Y hY
  induction K with
  | nil => exact Matrix.PosSemidef.zero
  | cons V K ih =>
    exact (FiniteMemory.matrixCongruence_amplifiesPositive V k Y hY).add ih

/-- Finite-dimensional rectangular Choi--Kraus equivalence, with both input and
output amplified by the same ancillary matrix dimension. -/
theorem isRectCP_iff_rectAmplifiesPositive {m n : ℕ} (T : Square n →ₗ[ℂ] Square m) :
    IsRectCP T ↔ FiniteMemory.RectAmplifiesPositive T := by
  constructor
  · rintro ⟨K, hK⟩ k Y hY
    have he : (⇑T) = AlbertSequential.rectangularKrausAction K := funext hK
    rw [he]
    exact kraus_amplifiesPositive K k Y hY
  · intro h
    classical
    let C : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
      fun a b => T (Matrix.single a.1 b.1 1) a.2 b.2
    have hC : C.PosSemidef := by
      convert h n (AlbertSequential.identityChoi n) (AlbertSequential.identityChoi_positive n) using 1
      ext ⟨i,k⟩ ⟨j,l⟩
      have he : (fun a b => AlbertSequential.identityChoi n (i,a) (j,b)) =
          (Matrix.single i j 1 : Square n) := by
        ext a b
        by_cases ha : i = a <;> by_cases hb : j = b <;>
          simp [AlbertSequential.identityChoi, Matrix.vecMulVec, ha, hb]
      change T (Matrix.single i j 1) k l = T _ k l
      rw [he]
    let S := AlbertSequential.finiteSpectralSupport hC
    have hS : S.root * S.rootᴴ = C := by rw [S.root_hermitian, S.root_sq]
    let e := Fintype.equivFin (Fin n × Fin m)
    let K : Fin (Fintype.card (Fin n × Fin m)) → Rect m n :=
      fun b k i => S.root (i,k) (e.symm b)
    refine ⟨List.ofFn K, fun X => ?_⟩
    rw [rectKrausAction_ofFn]
    ext k l
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum, Matrix.sum_apply]
    have hunit (i j : Fin n) :
        T (Matrix.single i j (X i j)) k l = X i j * C (i,k) (j,l) := by
      have he : Matrix.single i j (X i j) = X i j • (Matrix.single i j 1 : Square n) := by
        ext a b
        simp [Matrix.single]
      rw [he, map_smul]
      rfl
    simp only [hunit, ← hS, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    let f (i j : Fin n) (q : Fin n × Fin m) :=
      X i j * (S.root (i,k) q * star (S.root (j,l) q))
    let g (i j : Fin n) (b : Fin (Fintype.card (Fin n × Fin m))) := f i j (e.symm b)
    change (∑ i, ∑ j, ∑ q, f i j q) = ∑ b, ∑ j, ∑ i, K b k i * X i j * star (K b l j)
    calc
      _ = ∑ i, ∑ j, ∑ b, g i j b := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact (e.symm.sum_comp (f i j)).symm
      _ = ∑ i, ∑ b, ∑ j, g i j b := by
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ b, ∑ i, ∑ j, g i j b := Finset.sum_comm
      _ = ∑ b, ∑ j, ∑ i, g i j b := by
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        simp only [f, g, K]
        ring

end FiniteMemory.Chains
