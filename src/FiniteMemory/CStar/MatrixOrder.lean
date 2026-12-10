/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.StarBlocks

@[expose] public section

noncomputable section

namespace FiniteMemory.UnitalCPProjection

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {d m r : ℕ} {n : Fin r → ℕ} {P : UnitalCPProjection d}

/-- The entries of a matrix over the range viewed simultaneously in the original CP realization. -/
def inheritedMatrix (X : Matrix (Fin m) (Fin m) P.Range) :
    Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ :=
  Matrix.comp _ _ _ _ ℂ (X.map P.toMatrixLinear)

/-- Evaluate every entry of a matrix over the range in one simple summand. -/
def BlockCoordinates.evalMatrix (C : P.BlockCoordinates r n) (k : Fin r)
    (X : Matrix (Fin m) (Fin m) P.Range) : Matrix (Fin m × Fin (n k)) (Fin m × Fin (n k)) ℂ :=
  Matrix.comp _ _ _ _ ℂ (X.map (fun x => C.equiv x k))

private theorem eval_gram (C : P.BlockCoordinates r n) (k : Fin r)
    (B : Matrix (Fin m) (Fin m) P.Range) :
    C.evalMatrix k (Bᴴ * B) = (C.evalMatrix k B)ᴴ * C.evalMatrix k B := by
  let f : P.Range →+* ComplexMatrix (n k) := (Pi.evalRingHom _ k).comp C.equiv.toRingEquiv.toRingHom
  let E := (Matrix.compRingEquiv (Fin m) (Fin (n k)) ℂ).toRingHom.comp f.mapMatrix
  have hs : E Bᴴ = (E B)ᴴ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    exact congrFun (congrFun (congrFun (map_star C.equiv (B j i)) k) a) b
  change E (Bᴴ * B) = (E B)ᴴ * E B
  rw [map_mul, hs]

private theorem inherited_gram (B : Matrix (Fin m) (Fin m) P.Range) :
    (inheritedMatrix (Bᴴ * B)).PosSemidef := by
  let M := B.map P.toMatrixLinear
  let E := Matrix.compRingEquiv (Fin m) (Fin d) ℂ
  have hs : E Mᴴ = (E M)ᴴ := rfl
  have hp := P.cp m (E (Mᴴ * M)) (by rw [map_mul, hs]; exact Matrix.posSemidef_conjTranspose_mul_self _)
  convert hp using 1
  ext ⟨i, a⟩ ⟨j, b⟩
  change P.toMatrixLinear (∑ t, star (B t i) * B t j) a b =
    P.op ((Mᴴ * M) i j) a b
  rw [Matrix.mul_apply, map_sum, map_sum]
  congr 2

private theorem inherited_pos_of_blocks (C : P.BlockCoordinates r n)
    (X : Matrix (Fin m) (Fin m) P.Range) (h : ∀ k, (C.evalMatrix k X).PosSemidef) :
    (inheritedMatrix X).PosSemidef := by
  classical
  choose A hA using fun k => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h k).nonneg
  let B : Matrix (Fin m) (Fin m) P.Range :=
    fun i j => C.equiv.symm (fun k a b => A k (i,a) (j,b))
  have hB (k : Fin r) : C.evalMatrix k B = A k := by
    ext ⟨i,a⟩ ⟨j,b⟩
    exact congrFun (congrFun (congrFun (C.equiv.apply_symm_apply _) k) a) b
  suffices X = Bᴴ * B by rw [this]; exact inherited_gram B
  ext i j
  apply C.equiv.injective
  ext k a b
  exact congrArg (fun M : Matrix (Fin m × Fin (n k)) (Fin m × Fin (n k)) ℂ => M (i,a) (j,b))
    (show C.evalMatrix k X = C.evalMatrix k (Bᴴ * B) by rw [eval_gram, hB, hA k]; rfl)

private theorem trace_contraction_nonneg (X : Matrix (Fin m) (Fin m) P.Range)
    (hX : (inheritedMatrix X).PosSemidef) (y : Fin m → P.Range) :
    0 ≤ ∑ i, ∑ j, P.traceForm (y i) (X i j * y j) := by
  let S : Matrix (Fin m × Fin d) (Fin d) ℂ := fun ia b => (y ia.1 : ComplexMatrix d) ia.2 b
  let Z (i : Fin m) : ComplexMatrix d := ∑ j, (X i j : ComplexMatrix d) * y j
  let Z' : Matrix (Fin m × Fin d) (Fin d) ℂ := fun ia b => Z ia.1 ia.2 b
  have hZ : inheritedMatrix X * S = Z' := by
    ext ⟨i,a⟩ b
    change (inheritedMatrix X * S) (i,a) b = (∑ j, (X i j : ComplexMatrix d) * y j) a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    rfl
  have hg : Sᴴ * (inheritedMatrix X * S) = ∑ i, (y i : ComplexMatrix d)ᴴ * Z i := by
    rw [hZ]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    rfl
  let L := (Matrix.traceLinearMap (Fin d) ℂ ℂ).comp P.op.toLinearMap
  have h : 0 ≤ L (Sᴴ * (inheritedMatrix X * S)) := by
    change 0 ≤ (P.op _).trace
    rw [← Matrix.mul_assoc]
    exact (P.cp.pos (hX.conjTranspose_mul_mul_same S)).trace_nonneg
  have hf (i j) : L ((y i : ComplexMatrix d)ᴴ * ((X i j : ComplexMatrix d) * y j)) =
      P.traceForm (y i) (X i j * y j) := by
    unfold traceForm
    rw [P.coe_mul, P.coe_mul, P.coe_star,
      (P.cp.effros_defect P.idempotent P.unital (P.fix (X i j)) (P.fix (y j)) _).2]
    rfl
  simpa only [hg, Z, Finset.mul_sum, map_sum, hf] using h

private theorem blocks_pos_of_inherited (C : P.BlockCoordinates r n)
    (X : Matrix (Fin m) (Fin m) P.Range) (h : (inheritedMatrix X).PosSemidef) (k : Fin r) :
    (C.evalMatrix k X).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · have hstar (i j) : star (X j i) = X i j := by
      apply P.ext
      ext a b
      exact congrFun (congrFun h.isHermitian (i,a)) (j,b)
    ext ⟨i,a⟩ ⟨j,b⟩
    exact (congrFun (congrFun (congrFun (map_star C.equiv (X j i)) k) a) b).symm.trans
      (congrArg (fun x : P.Range => C.equiv x k a b) (hstar i j))
  · intro v
    let w (i : Fin m) (a : Fin (n k)) := v (i,a)
    have hv := trace_contraction_nonneg X h (fun i => C.column k (w i))
    simp only [← C.column_mul, C.column_form] at hv
    convert hv using 1
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    rfl

/-- The concrete block coordinates preserve and reflect positivity at every matrix size. -/
theorem BlockCoordinates.inherited_pos_iff (C : P.BlockCoordinates r n)
    (X : Matrix (Fin m) (Fin m) P.Range) :
    (inheritedMatrix X).PosSemidef ↔ ∀ k, (C.evalMatrix k X).PosSemidef :=
  ⟨blocks_pos_of_inherited C X, inherited_pos_of_blocks C X⟩

end FiniteMemory.UnitalCPProjection
