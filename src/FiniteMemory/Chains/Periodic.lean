module

public import FiniteMemory.Chains.Purification

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains.PeriodicLPS

variable {A : Type*} {L : ℕ} {D : Bonds L}

/-- Keep the initial periodic index as a spectator at every position. -/
def unfoldBonds (D : Bonds L) : Bonds L :=
  ⟨fun j => D.dim j * D.dim 0, fun j => Nat.mul_pos (D.positive j) (D.positive 0)⟩

def matrixColumn {m n : ℕ} (X : Rect m n) : Rect (m*n) 1 :=
  Matrix.of fun i _ => X (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def spectatorTensor {m n : ℕ} (K : Rect m n) (d : ℕ) : Rect (m*d) (n*d) :=
  Matrix.of fun i j => if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2
    then K (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 else 0

theorem spectatorTensor_matrixColumn {m n d : ℕ} (K : Rect m n) (X : Rect n d) :
    spectatorTensor K d * matrixColumn X = matrixColumn (K * X) := by
  ext i h
  let e : Fin n × Fin d ≃ Fin (n*d) := finProdFinEquiv
  let p := finProdFinEquiv.symm i
  let f (j : Fin (n*d)) := (spectatorTensor K d) i j * (matrixColumn X) j h
  change (∑ j, f j) = _
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  simp only [f, spectatorTensor, matrixColumn, Matrix.of_apply, e, Equiv.symm_apply_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

def traceRow {m d : ℕ} (h : d = m) : Rect 1 (m*d) :=
  Matrix.of fun _ i => if (finProdFinEquiv.symm i).1 = Fin.cast h (finProdFinEquiv.symm i).2
    then 1 else 0

theorem traceRow_matrixColumn {m d : ℕ} (h : d = m) (X : Rect m d) (i j : Fin 1) :
    (traceRow h * matrixColumn X) i j = Matrix.trace (X.submatrix (Fin.cast h) id) := by
  let e : Fin m × Fin d ≃ Fin (m*d) := finProdFinEquiv
  let f (t : Fin (m*d)) := (traceRow h) i t * (matrixColumn X) t j
  change (∑ t, f t) = _
  rw [← e.sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [f, traceRow, matrixColumn, Matrix.of_apply, e, Equiv.symm_apply_apply,
    ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- A periodic trace becomes the contraction of unit-ancilla end tensors in an LPS in Kraus form. -/
def toOpenLPS (P : PeriodicLPS A D) : OpenLPS A (unfoldBonds D) where
  leftAncilla := 1
  rightAncilla := 1
  ancilla := P.ancilla
  left := matrixColumn (1 : Square (D.dim 0))
  right := traceRow P.matching
  tensor t a i := spectatorTensor (P.tensor t a i) (D.dim 0)

theorem toOpenLPS_amplitude (P : PeriodicLPS A D) (w : Word A L)
    (i : P.toOpenLPS.AncillaIndex) :
    P.toOpenLPS.amplitude w i = P.amplitude w i.2.1 := by
  let G (t : Fin L) (X : Rect (D.dim t.castSucc) (D.dim 0)) :=
    P.tensor t (w t) (i.2.1 t) * X
  let H (t : Fin L) (X : Rect ((unfoldBonds D).dim t.castSucc) 1) :=
    spectatorTensor (P.tensor t (w t) (i.2.1 t)) (D.dim 0) *
      (show Rect (D.dim t.castSucc * D.dim 0) 1 from X)
  have he (n : ℕ) (hn : n ≤ L) :
      runSites (V := fun t => Rect ((unfoldBonds D).dim t) 1) (matrixColumn (1 : Square (D.dim 0))) H n hn =
        matrixColumn (runSites (V := fun t => Rect (D.dim t) (D.dim 0)) 1 G n hn) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let t : Fin L := ⟨n, Nat.lt_of_succ_le hn⟩
      change H t (runSites (V := fun t => Rect ((unfoldBonds D).dim t) 1)
          (matrixColumn (1 : Square (D.dim 0))) H n (Nat.le_of_succ_le hn)) =
        matrixColumn (G t (runSites (V := fun t => Rect (D.dim t) (D.dim 0)) 1 G n (Nat.le_of_succ_le hn)))
      rw [ih]
      exact spectatorTensor_matrixColumn _ _
  let X : Rect (D.dim (Fin.last L)) (D.dim 0) :=
    runSitesLast (V := fun t => Rect (D.dim t) (D.dim 0)) (1 : Square (D.dim 0)) G
  let Y : Rect (D.dim (Fin.last L) * D.dim 0) 1 :=
    runSitesLast (V := fun t => Rect ((unfoldBonds D).dim t) 1)
      (matrixColumn (1 : Square (D.dim 0))) H
  change (traceRow P.matching * Y) i.2.2 i.1 = Matrix.trace (X.submatrix (Fin.cast P.matching) id)
  have hY : Y = matrixColumn X := he L le_rfl
  rw [hY]
  exact traceRow_matrixColumn P.matching X (show Fin 1 from i.2.2) (show Fin 1 from i.1)

theorem toOpenLPS_operator (P : PeriodicLPS A D) :
    P.toOpenLPS.operator = P.operator := by
  ext w v
  change (∑ i : P.toOpenLPS.AncillaIndex,
      P.toOpenLPS.amplitude w i * star (P.toOpenLPS.amplitude v i)) =
    ∑ i : (∀ t, Fin (P.ancilla t)), P.amplitude w i * star (P.amplitude v i)
  simp only [P.toOpenLPS_amplitude, Fintype.sum_prod_type]
  change (∑ _ : Fin 1, ∑ a : (∀ t, Fin (P.ancilla t)), ∑ _ : Fin 1,
      P.amplitude w a * star (P.amplitude v a)) = _
  simp

/-- A periodic LPS of bond dimension at most `d` gives an LPS in CP form of bond dimension at
most `d^2`. -/
theorem chainFits_sq (P : PeriodicLPS A D) {p : Word A L → ℝ} {d : ℕ}
    (hd : D.maxDim ≤ d) (hP : P.Reproduces p) : ChainFits p (d^2) := by
  have hO : P.toOpenLPS.Reproduces p := by
    intro w
    rw [P.toOpenLPS_operator]
    exact hP w
  refine ⟨unfoldBonds D, P.toOpenLPS.toPositiveEndChain, Bonds.maxDim_le.mpr (fun j => ?_),
    P.toOpenLPS.toPositiveEndChain_reproduces hO⟩
  change D.dim j * D.dim 0 ≤ d^2
  rw [pow_two]
  exact Nat.mul_le_mul (Bonds.maxDim_le.mp hd j) (Bonds.maxDim_le.mp hd 0)

end FiniteMemory.Chains.PeriodicLPS
