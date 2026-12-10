module

public import FiniteMemory.Chains.ChainPurification
public import FiniteMemory.Chains.Operations

@[expose] public section
noncomputable section

open scoped ComplexOrder Matrix

namespace FiniteMemory.Chains

namespace Bonds

/-- Replace only the two external bond dimensions by one. -/
def withStandardEnds {L : ℕ} (D : Bonds L) : Bonds L where
  dim j := if j = 0 ∨ j = Fin.last L then 1 else D.dim j
  positive j := by split <;> first | exact Nat.one_pos | exact D.positive j

@[simp] theorem withStandardEnds_zero {L : ℕ} (D : Bonds L) : D.withStandardEnds.dim 0 = 1 := by
  simp [withStandardEnds]

@[simp] theorem withStandardEnds_last {L : ℕ} (D : Bonds L) : D.withStandardEnds.dim (Fin.last L) = 1 := by
  simp [withStandardEnds]

theorem withStandardEnds_interior {L : ℕ} (D : Bonds L) (j : Fin (L+1))
    (h₀ : j ≠ 0) (h₁ : j ≠ Fin.last L) : D.withStandardEnds.dim j = D.dim j := by
  simp [withStandardEnds, h₀, h₁]

theorem withStandardEnds_maxDim_le {L : ℕ} (D : Bonds L) : D.withStandardEnds.maxDim ≤ D.maxDim := by
  apply Bonds.maxDim_le.mpr
  have h (j) : D.dim j ≤ D.maxDim := (Bonds.maxDim_le.mp le_rfl) j
  intro j
  simp only [withStandardEnds]
  split
  · exact (D.positive j).trans_le (h j)
  · exact h j

end Bonds

namespace RectCPMap

def castDims {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (T : RectCPMap m n) : RectCPMap m' n' :=
  hm ▸ hn ▸ T

/-- Two copies of the identity on a reindexed bond space undo one another. -/
theorem castId_inverse {m n : ℕ} (h : m = n) (X : Square m) :
    castDims rfl h (congruence (1 : Square m))
      (castDims h rfl (congruence (1 : Square m)) X) = X := by
  subst n
  simp [castDims, Matrix.conjTranspose_one]

theorem castDimOne_measurePrepare_one {m n : ℕ} (h : 1 = n) (τ : Square m) (hτ : τ.PosSemidef) :
    castDims rfl h (measurePrepare τ hτ (1 : Square 1) Matrix.PosSemidef.one) 1 = τ := by
  subst n
  simp [castDims]

theorem castDimOne_trace_measurePrepare {m n : ℕ} (h : 1 = n) (E : Square m) (hE : E.PosSemidef)
    (X : Square m) :
    Matrix.trace (castDims h rfl (measurePrepare (1 : Square 1) Matrix.PosSemidef.one E hE) X) =
      Matrix.trace (E * X) := by
  subst n
  simp [castDims]

end RectCPMap

namespace PositiveEndChain

variable {A : Type*} {L : ℕ} {D : Bonds L} (C : PositiveEndChain A D)

/-- Decode the dimension-one start by preparing the original positive start.
Every interior position uses the identity. -/
def standardInput (j : Fin (L+1)) : RectCPMap (D.dim j) (D.withStandardEnds.dim j) :=
  if h₀ : j = 0 then
    let h : D.withStandardEnds.dim j = 1 := h₀.symm ▸ D.withStandardEnds_zero
    RectCPMap.castDims (congrArg D.dim h₀.symm) h.symm
      (RectCPMap.measurePrepare C.start C.start_positive (1 : Square 1) Matrix.PosSemidef.one)
  else if h₁ : j = Fin.last L then
    let h : D.withStandardEnds.dim j = 1 := h₁.symm ▸ D.withStandardEnds_last
    RectCPMap.castDims rfl h.symm
      (RectCPMap.measurePrepare (1 : Square (D.dim j)) Matrix.PosSemidef.one (1 : Square 1) Matrix.PosSemidef.one)
  else
    RectCPMap.castDims rfl (D.withStandardEnds_interior j h₀ h₁).symm
      (RectCPMap.congruence (1 : Square (D.dim j)))

/-- Encode the final bond space by measuring against the original positive finish.
Every interior position uses the identity. -/
def standardOutput (j : Fin (L+1)) : RectCPMap (D.withStandardEnds.dim j) (D.dim j) :=
  if h₁ : j = Fin.last L then
    let h : D.withStandardEnds.dim j = 1 := h₁.symm ▸ D.withStandardEnds_last
    RectCPMap.castDims h.symm (congrArg D.dim h₁.symm)
      (RectCPMap.measurePrepare (1 : Square 1) Matrix.PosSemidef.one C.finish C.finish_positive)
  else if h₀ : j = 0 then
    let h : D.withStandardEnds.dim j = 1 := h₀.symm ▸ D.withStandardEnds_zero
    RectCPMap.castDims h.symm rfl
      (RectCPMap.measurePrepare (1 : Square 1) Matrix.PosSemidef.one (1 : Square (D.dim j)) Matrix.PosSemidef.one)
  else
    RectCPMap.castDims (D.withStandardEnds_interior j h₀ h₁).symm rfl
      (RectCPMap.congruence (1 : Square (D.dim j)))

theorem standardInput_start : C.standardInput 0 1 = C.start := by
  simp only [standardInput]
  exact RectCPMap.castDimOne_measurePrepare_one D.withStandardEnds_zero.symm C.start C.start_positive

theorem standardOutput_trace (X : Square (D.dim (Fin.last L))) :
    Matrix.trace (C.standardOutput (Fin.last L) X) = Matrix.trace (C.finish * X) := by
  simp only [standardOutput]
  exact RectCPMap.castDimOne_trace_measurePrepare D.withStandardEnds_last.symm C.finish C.finish_positive X

theorem standardInput_output (j : Fin (L+1)) (h₀ : j ≠ 0) (h₁ : j ≠ Fin.last L)
    (X : Square (D.dim j)) : C.standardInput j (C.standardOutput j X) = X := by
  simp only [standardInput, standardOutput, dite_eq_right h₀, dite_eq_right h₁]
  exact RectCPMap.castId_inverse (D.withStandardEnds_interior j h₀ h₁).symm X

/-- Absorb the positive boundary operators without adding any position. When there
is only one site, it contains both boundary maps. -/
def withStandardEnds : PositiveEndChain A D.withStandardEnds where
  start := 1
  start_positive := Matrix.PosSemidef.one
  finish := 1
  finish_positive := Matrix.PosSemidef.one
  site t a := (C.standardOutput t.succ).comp ((C.site t a).comp (C.standardInput t.castSucc))

theorem standardInput_reached (w : Word A L) (n : ℕ) (hn : n < L) :
    C.standardInput ⟨n, Nat.lt_succ_of_le hn.le⟩ (C.withStandardEnds.reached w n hn.le) =
      C.reached w n hn.le := by
  induction n with
  | zero => exact C.standardInput_start
  | succ n ih =>
    let t : Fin L := ⟨n, Nat.lt_of_succ_lt hn⟩
    have h₀ : t.succ ≠ (0 : Fin (L+1)) := by
      intro h
      exact Nat.succ_ne_zero _ (congrArg Fin.val h)
    have h₁ : t.succ ≠ Fin.last L := by
      intro h
      exact (Nat.ne_of_lt hn) (congrArg Fin.val h)
    change C.standardInput t.succ (C.standardOutput t.succ
      (C.site t (w t) (C.standardInput t.castSucc (C.withStandardEnds.reached w n (Nat.lt_of_succ_lt hn).le)))) = _
    have hPrev : C.standardInput t.castSucc (C.withStandardEnds.reached w n (Nat.lt_of_succ_lt hn).le) =
        C.reached w n (Nat.lt_of_succ_lt hn).le := ih (Nat.lt_of_succ_lt hn)
    rw [C.standardInput_output t.succ h₀ h₁, hPrev]
    rfl

theorem withStandardEnds_weight (hL : 0 < L) (w : Word A L) : C.withStandardEnds.weight w = C.weight w := by
  cases L with
  | zero => exact (Nat.lt_irrefl 0 hL).elim
  | succ n =>
    let t : Fin (n+1) := Fin.last n
    change (Matrix.trace (1 * C.standardOutput t.succ
      (C.site t (w t) (C.standardInput t.castSucc (C.withStandardEnds.reached w n (Nat.le_succ n)))))).re = _
    have hPrev : C.standardInput t.castSucc (C.withStandardEnds.reached w n (Nat.le_succ n)) =
        C.reached w n (Nat.le_succ n) := C.standardInput_reached w n (Nat.lt_succ_self n)
    rw [Matrix.one_mul, hPrev]
    change (Matrix.trace (C.standardOutput (Fin.last (n+1)) (C.reachedLast w))).re = _
    rw [C.standardOutput_trace]
    rfl

/-- Exact diagonal purification with external bond dimensions one and the
original interior bond dimensions at every horizon of at least one site. -/
theorem exists_standardEnds_diagonal [Fintype A] [DecidableEq A] (hL : 0 < L)
    {p : Word A L → ℝ} (hC : C.Reproduces p) :
    ∃ P : OpenLPS A D.withStandardEnds, P.HasStandardEnds ∧
      P.operator = Matrix.diagonal (fun w => (p w : ℂ)) := by
  have hP : C.withStandardEnds.Reproduces p := fun w => (C.withStandardEnds_weight hL w).trans (hC w)
  exact ⟨C.withStandardEnds.toOpenLPS, ⟨D.withStandardEnds_zero, D.withStandardEnds_last⟩,
    C.withStandardEnds.toOpenLPS_operator_eq_diagonal hP⟩

end PositiveEndChain

end FiniteMemory.Chains
