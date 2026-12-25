module

public import FrameSlotNormalizers
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The complex (1+7+4) matrices used in the size-twelve lift. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential
open scoped BigOperators Matrix ComplexOrder

abbrev BlockIndex := Unit ⊕ (Fin 7 ⊕ Fin 4)

/-- Four complex coordinates of the orthogonal complement of
`(1 + i e₁) 𝕆_ℂ`, with the real norm normalization. -/
def rowC (w : Octonion) : Fin 4 → ℂ :=
  ![⟨w.1.re, w.1.imI⟩, ⟨w.1.imJ, w.1.imK⟩,
    ⟨w.2.re, w.2.imI⟩, ⟨w.2.imJ, -w.2.imK⟩]

/-- The seven coordinates in the quotient by the line through `1 + i e₁`. -/
def rowB (u : Octonion) : Fin 7 → ℂ :=
  ![⟨-u.1.imI, u.1.re⟩, u.1.imJ, u.1.imK, u.2.re, u.2.imI, u.2.imJ, u.2.imK]

def leftBasis : Fin 7 → Octonion :=
  ![(⟨0, -1, 0, 0⟩, 0), octJ, octK, octL, octS, octR, octT]

def blockA (v : Octonion) : Matrix (Fin 7) (Fin 4) ℂ :=
  fun j k => rowC (octonionMul (leftBasis j) v) k

@[local simp] private theorem oct_neg_fst (w : Octonion) : (-w).1 = -w.1 := rfl
@[local simp] private theorem oct_neg_snd (w : Octonion) : (-w).2 = -w.2 := rfl
@[local simp] private theorem oct_smul_fst (r : ℝ) (w : Octonion) : (r • w).1 = r • w.1 := rfl
@[local simp] private theorem oct_smul_snd (r : ℝ) (w : Octonion) : (r • w).2 = r • w.2 := rfl
@[local simp] private theorem oct_add_fst (w v : Octonion) : (w + v).1 = w.1 + v.1 := rfl
@[local simp] private theorem oct_add_snd (w v : Octonion) : (w + v).2 = w.2 + v.2 := rfl

/-- Multiplying the seven-coordinate row into the block implements the
binary octonion product. -/
theorem rowB_mul_blockA (u v : Octonion) (k : Fin 4) :
    (∑ j : Fin 7, rowB u j * blockA v j k) = rowC (octonionMul u v) k := by
  fin_cases k <;> apply Complex.ext <;>
    simp [Fin.sum_univ_succ, rowB, blockA, leftBasis, rowC, octonionMul,
      octJ, octK, octL, octS, octR, octT] <;> ring

theorem rowC_add (w v : Octonion) (k : Fin 4) :
    rowC (w + v) k = rowC w k + rowC v k := by
  fin_cases k <;> apply Complex.ext <;> simp [rowC, add_comm]

theorem rowC_smul (r : ℝ) (w : Octonion) (k : Fin 4) :
    rowC (r • w) k = (r : ℂ) * rowC w k := by
  fin_cases k <;> apply Complex.ext <;> simp [rowC, mul_neg]

theorem rowC_norm (w : Octonion) :
    (∑ k : Fin 4, rowC w k * star (rowC w k)).re = octNormSq w := by
  rw [octNormSq_eq_coords]
  simp [Fin.sum_univ_succ, rowC, Complex.mul_re, Complex.add_re]; ring

def rankOneX (w v : Octonion) (t : ℝ) : Matrix BlockIndex (Fin 4) ℂ :=
  Sum.elim (fun _ => rowC w)
    (Sum.elim (fun i j => blockA v i j) (fun i j => if i = j then (t : ℂ) else 0))

def rankOneYAdjoint (a : ℝ) (u v : Octonion) : Matrix Unit BlockIndex ℂ :=
  fun _ => Sum.elim (fun _ => (a : ℂ))
    (Sum.elim (rowB (octonionConj u)) (rowC (octonionConj v)))

def rankOneR (w v : Octonion) (t : ℝ) : Matrix BlockIndex BlockIndex ℂ :=
  rankOneX w v t * (rankOneX w v t)ᴴ

def rankOneQ (a : ℝ) (u v : Octonion) : Matrix BlockIndex BlockIndex ℂ :=
  (rankOneYAdjoint a u v)ᴴ * rankOneYAdjoint a u v

theorem rankOneR_posSemidef (w v : Octonion) (t : ℝ) :
    (rankOneR w v t).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

theorem rankOneQ_posSemidef (a : ℝ) (u v : Octonion) :
    (rankOneQ a u v).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

theorem rankOneYAdjoint_mul_X (a t : ℝ) (u v w z : Octonion) (j : Fin 4) :
    (rankOneYAdjoint a u v * rankOneX w z t) () j =
      rowC (a • w + octonionMul (octonionConj u) z + t • octonionConj v) j := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_sum_type, rankOneYAdjoint, rankOneX,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, rowB_mul_blockA, rowC_add, rowC_smul]
  rw [Finset.sum_eq_single j]
  · simp [mul_comm, add_assoc]
  · intro b _ hb
    simp [hb]
  · simp


private theorem octNormSq_scalar_eq_sq (r : ℝ) : octNormSq (octonionScalar r) = r ^ 2 := by
  rw [octonionScalar_eq_smul, ← octOne_eq_scalar, octNormSq_smul, octNormSq_one, mul_one]

/-- The trace form of a rank-one element `xx*` with the first coordinate of `x` real and one with
the last coordinate real (real pivots) is the squared norm of the resulting row parameter. -/
theorem dyad_pairing_eq_norm (a t : ℝ) (u v w z : Octonion) :
    tracePairing (octDyad ![octonionScalar a, u, v]) (octDyad ![w, z, octonionScalar t]) =
      octNormSq (a • w + octonionMul (octonionConj u) z + t • octonionConj v) := by
  have h01 : octDot (octonionMul w (octonionConj z)) (octonionConj u) =
      octDot w (octonionMul (octonionConj u) z) := by
    rw [octDot_mul_right, octonionConj_conj]
  have h12 : octDot (octonionMul (octonionConj u) z) (octonionConj v) =
      octDot z (octonionMul u (octonionConj v)) := by
    rw [octDot_mul_left, octonionConj_conj]
  rw [tracePairing_eq_coords]
  change octNormSq (octonionScalar a) * octNormSq w + octNormSq u * octNormSq z +
      octNormSq v * octNormSq (octonionScalar t) +
      2 * (octDot (octonionMul (octonionScalar a) (octonionConj u))
          (octonionMul w (octonionConj z)) +
        octDot (octonionMul (octonionScalar a) (octonionConj v))
          (octonionMul w (octonionConj (octonionScalar t))) +
        octDot (octonionMul u (octonionConj v))
          (octonionMul z (octonionConj (octonionScalar t)))) = _
  simp only [octonionConj_scalar, octonionMul_scalar_left, octonionMul_scalar_right,
    octNormSq_scalar_eq_sq, octNormSq_add, octNormSq_mul, octNormSq_smul, octNormSq_conj,
    octDot_add_left, octDot_smul_left, octDot_smul_right]
  rw [octDot_comm (octonionConj u), h01, h12,
    octDot_comm (octonionConj v) w, octDot_comm (octonionMul u (octonionConj v)) z]
  ring

/-- The psd Gram matrices pair to the trace form on the two rank-one elements with real pivot. -/
theorem rankOne_pairing (a t : ℝ) (u v w z : Octonion) :
    ((rankOneQ a u v * rankOneR w z t).trace).re =
      tracePairing (octDyad ![octonionScalar a, u, v]) (octDyad ![w, z, octonionScalar t]) := by
  let Y := rankOneYAdjoint a u v
  let X := rankOneX w z t
  have htrace : ((Yᴴ * Y) * (X * Xᴴ)).trace = ((Y * X) * (Y * X)ᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Yᴴ,
      ← Matrix.mul_assoc Y X Xᴴ, Matrix.mul_assoc (Y * X), ← Matrix.conjTranspose_mul]
  rw [dyad_pairing_eq_norm]
  change ((Yᴴ * Y) * (X * Xᴴ)).trace.re = _
  rw [htrace]
  rw [Matrix.trace, Fintype.sum_unique]
  change (((Y * X) * (Y * X)ᴴ) () ()).re = _
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  simp only [Y, X, rankOneYAdjoint_mul_X, rowC_norm]

end FiniteMemory.Lift
