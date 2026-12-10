module

public import FiniteMemory.Chains.Normalization

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains

def bondInclusion {n d : ℕ} (h : n ≤ d) : Rect d n :=
  Matrix.of fun i j => if i = Fin.castLE h j then 1 else 0

theorem bondInclusion_isometry {n d : ℕ} (h : n ≤ d) :
    (bondInclusion h)ᴴ * bondInclusion h = 1 := by
  ext i j
  classical
  change (∑ r : Fin d,
      star (if r = Fin.castLE h i then (1 : ℂ) else 0) *
        (if r = Fin.castLE h j then (1 : ℂ) else 0)) = (1 : Square n) i j
  rw [Finset.sum_eq_single (Fin.castLE h i)]
  · have hcast : Fin.castLE h i = Fin.castLE h j ↔ i = j :=
      ⟨fun he => Fin.ext (congrArg (Fin.val : Fin d → ℕ) he), congrArg (Fin.castLE h)⟩
    simp [hcast, Matrix.one_apply]
  · intro r _ hr
    simp [hr]
  · simp

namespace PositiveEndChain

variable {A : Type*} {L : ℕ} {D : Bonds L}

noncomputable def uniformEmbedding (C : PositiveEndChain A D) {d : ℕ} (hd : 0 < d)
    (hD : D.maxDim ≤ d) : PositiveEndChain A (Bonds.uniform L d hd) := by
  let J (t : Fin (L+1)) := bondInclusion (Bonds.maxDim_le.mp hD t)
  exact
    { start := J 0 * C.start * (J 0)ᴴ
      start_positive := C.start_positive.mul_mul_conjTranspose_same _
      finish := J (Fin.last L) * C.finish * (J (Fin.last L))ᴴ
      finish_positive := C.finish_positive.mul_mul_conjTranspose_same _
      site t a := (RectCPMap.congruence (J t.succ)).comp ((C.site t a).comp
        (RectCPMap.congruence (J t.castSucc)ᴴ)) }

theorem uniformEmbedding_forward (C : PositiveEndChain A D) {d : ℕ} (hd : 0 < d)
    (hD : D.maxDim ≤ d) (n : ℕ) (hn : n ≤ L) (w : Word A n) :
    let J := bondInclusion (Bonds.maxDim_le.mp hD ⟨n, Nat.lt_succ_of_le hn⟩)
    (C.uniformEmbedding hd hD).forward n hn w = J * C.forward n hn w * Jᴴ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let t : Fin L := ⟨n, Nat.lt_of_succ_le hn⟩
    let J := bondInclusion (Bonds.maxDim_le.mp hD t.castSucc)
    let K := bondInclusion (Bonds.maxDim_le.mp hD t.succ)
    let x : Square (D.dim t.castSucc) := C.forward n (Nat.le_of_succ_le hn) (Fin.init w)
    change (C.uniformEmbedding hd hD).site t (w (Fin.last n))
      ((C.uniformEmbedding hd hD).forward n (Nat.le_of_succ_le hn) (Fin.init w)) =
        K * C.site t (w (Fin.last n)) x * Kᴴ
    have hi : (C.uniformEmbedding hd hD).forward n (Nat.le_of_succ_le hn) (Fin.init w) =
        J * x * Jᴴ := ih _ _
    rw [hi]
    change K * C.site t (w (Fin.last n)) (Jᴴ * (J * x * Jᴴ) * (Jᴴ)ᴴ) * Kᴴ =
      K * C.site t (w (Fin.last n)) x * Kᴴ
    have he : Jᴴ * (J * x * Jᴴ) * (Jᴴ)ᴴ = x := by
      rw [Matrix.conjTranspose_conjTranspose]
      have hJ : Jᴴ * J = 1 := bondInclusion_isometry _
      calc
        _ = (Jᴴ * J) * x * (Jᴴ * J) := by simp only [Matrix.mul_assoc]
        _ = _ := by simp [hJ]
    rw [he]

theorem reachedLast_eq_forward (C : PositiveEndChain A D) (w : Word A L) :
    C.reachedLast w = C.forward L le_rfl w := by
  have h := C.forward_eq_reached w L le_rfl
  have hw : (w ∘ Fin.castLE (show L ≤ L from le_rfl)) = w := by funext i; rfl
  rw [hw] at h
  exact h.symm

/-- Padding into a larger uniform square matrix space preserves all marginal probabilities. -/
theorem uniformEmbedding_weight (C : PositiveEndChain A D) {d : ℕ} (hd : 0 < d)
    (hD : D.maxDim ≤ d) (w : Word A L) :
    (C.uniformEmbedding hd hD).weight w = C.weight w := by
  let J := bondInclusion (Bonds.maxDim_le.mp hD (Fin.last L))
  let X := C.reachedLast w
  have h := C.uniformEmbedding_forward hd hD L le_rfl w
  have ht : (C.uniformEmbedding hd hD).reachedLast w = J * X * Jᴴ := by
    rw [(C.uniformEmbedding hd hD).reachedLast_eq_forward]
    change _ = J * C.reachedLast w * Jᴴ
    rw [C.reachedLast_eq_forward]
    exact h
  have hJ : Jᴴ * J = 1 := bondInclusion_isometry _
  unfold weight
  rw [ht]
  change (Matrix.trace ((J * C.finish * Jᴴ) * (J * X * Jᴴ))).re = _
  have hx : (J * C.finish * Jᴴ) * (J * X * Jᴴ) = J * (C.finish * X) * Jᴴ := by
    calc
      _ = J * (C.finish * (Jᴴ * J) * X) * Jᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hJ]
  rw [hx]
  have he : Matrix.trace (J * (C.finish * X) * Jᴴ) = Matrix.trace (C.finish * X) := by
    rw [Matrix.trace_mul_comm (J * (C.finish * X)), ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  rw [he]

end PositiveEndChain

/-- Marginals reproduced by an LPS in CP form are reproduced by a jointly
normalized LPS in CP form on the same uniform bound. -/
theorem exists_uniform_normalizedFit {A : Type*} [Fintype A] {L d : ℕ}
    (P : Distribution (Word A L)) (hd : 0 < d) (h : ChainFits P.mass d) :
    ∃ C : PositiveEndChain A (Bonds.uniform L d hd), C.IsNormalized ∧ C.Reproduces P.mass := by
  obtain ⟨D, C, hD, hC⟩ := h
  apply (C.uniformEmbedding hd hD).exists_normalized_same_bonds P
  intro w
  rw [C.uniformEmbedding_weight]
  exact hC w

end FiniteMemory.Chains
