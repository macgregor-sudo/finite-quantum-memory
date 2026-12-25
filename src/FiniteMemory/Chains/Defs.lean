module

public import FiniteMemory.Chains.BlockAffinity
public import PositiveMeasurePrepare

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains

abbrev Rect (rows cols : ℕ) := Matrix (Fin rows) (Fin cols) ℂ
abbrev Square (d : ℕ) := Rect d d

/-- A complex-linear map between finite matrix spaces is completely positive when it
has a finite rectangular Kraus representation. -/
def IsRectCP {m n : ℕ} (T : Square n →ₗ[ℂ] Square m) : Prop :=
  ∃ K : List (Rect m n), ∀ X, T X = AlbertSequential.rectangularKrausAction K X

structure RectCPMap (m n : ℕ) where
  map : Square n →ₗ[ℂ] Square m
  isCP : IsRectCP map

namespace RectCPMap

instance {m n : ℕ} : CoeFun (RectCPMap m n) (fun _ => Square n → Square m) :=
  ⟨fun T => T.map⟩

noncomputable def ofKraus {m n : ℕ} (K : List (Rect m n)) : RectCPMap m n where
  map :=
    { toFun := AlbertSequential.rectangularKrausAction K
      map_add' := AlbertSequential.rectangularKrausAction_add K
      map_smul' := AlbertSequential.rectangularKrausAction_smul K }
  isCP := ⟨K, fun _ => rfl⟩

@[simp] theorem ofKraus_apply {m n : ℕ} (K : List (Rect m n)) (X : Square n) :
    ofKraus K X = AlbertSequential.rectangularKrausAction K X := rfl

theorem positive {m n : ℕ} (T : RectCPMap m n) {X : Square n} (hX : X.PosSemidef) :
    (T X).PosSemidef := by
  obtain ⟨K, hK⟩ := T.isCP
  rw [hK]
  exact AlbertSequential.rectangularKrausAction_positive K hX

noncomputable def algebraicAdjoint {m n : ℕ} (T : RectCPMap m n) : RectCPMap n m :=
  ofKraus (T.isCP.choose.map Matrix.conjTranspose)

theorem trace_duality {m n : ℕ} (T : RectCPMap m n) (Y : Square m) (X : Square n) :
    Matrix.trace (T.algebraicAdjoint Y * X) = Matrix.trace (Y * T X) := by
  let K := T.isCP.choose
  change Matrix.trace (AlbertSequential.rectangularKrausAction
      (K.map Matrix.conjTranspose) Y * X) = Matrix.trace (Y * T.map X)
  rw [show T.map X = AlbertSequential.rectangularKrausAction K X from T.isCP.choose_spec X]
  induction K with
  | nil => simp
  | cons V K ih =>
    simp only [List.map_cons, AlbertSequential.rectangularKrausAction_cons,
      Matrix.conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, ih]
    congr 1
    calc
      _ = Matrix.trace (Vᴴ * (Y * V * X)) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace ((Y * V * X) * Vᴴ) := Matrix.trace_mul_comm _ _
      _ = _ := by simp [Matrix.mul_assoc]

end RectCPMap

/-- The bond dimension at every position is a positive integer. -/
structure Bonds (L : ℕ) where
  dim : Fin (L+1) → ℕ
  positive : ∀ t, 0 < dim t

namespace Bonds

def uniform (L d : ℕ) (hd : 0 < d) : Bonds L := ⟨fun _ => d, fun _ => hd⟩

def maxDim {L : ℕ} (D : Bonds L) : ℕ := Finset.univ.sup D.dim

theorem maxDim_le {L : ℕ} {D : Bonds L} {d : ℕ} :
    D.maxDim ≤ d ↔ ∀ t, D.dim t ≤ d := by
  simp [maxDim, Finset.sup_le_iff]

end Bonds

/-- Execute consecutive site maps, first site first, up to a specified position. -/
def runSites {L : ℕ} {V : Fin (L+1) → Type*} (start : V 0)
    (step : (t : Fin L) → V t.castSucc → V t.succ) :
    (n : ℕ) → (hn : n ≤ L) → V ⟨n, Nat.lt_succ_of_le hn⟩
  | 0, _ => start
  | n+1, hn => step ⟨n, Nat.lt_of_succ_le hn⟩ (runSites start step n (Nat.le_of_succ_le hn))

def runSitesLast {L : ℕ} {V : Fin (L+1) → Type*} (start : V 0)
    (step : (t : Fin L) → V t.castSucc → V t.succ) : V (Fin.last L) :=
  runSites start step L le_rfl

/-- An LPS in CP form permits arbitrary positive semidefinite operators at both ends. -/
structure PositiveEndChain (A : Type*) {L : ℕ} (D : Bonds L) where
  start : Square (D.dim 0)
  start_positive : start.PosSemidef
  finish : Square (D.dim (Fin.last L))
  finish_positive : finish.PosSemidef
  site : (t : Fin L) → A → RectCPMap (D.dim t.succ) (D.dim t.castSucc)

namespace PositiveEndChain

variable {A : Type*} {L : ℕ} {D : Bonds L}

def reached (C : PositiveEndChain A D) (w : Word A L) (n : ℕ) (hn : n ≤ L) :
    Square (D.dim ⟨n, Nat.lt_succ_of_le hn⟩) :=
  runSites (V := fun t => Square (D.dim t)) C.start (fun t => C.site t (w t)) n hn

theorem reached_positive (C : PositiveEndChain A D) (w : Word A L) (n : ℕ) (hn : n ≤ L) :
    (C.reached w n hn).PosSemidef := by
  induction n with
  | zero => exact C.start_positive
  | succ n ih => exact (C.site _ _).positive (ih (Nat.le_of_succ_le hn))

def reachedLast (C : PositiveEndChain A D) (w : Word A L) : Square (D.dim (Fin.last L)) :=
  C.reached w L le_rfl

noncomputable def weight (C : PositiveEndChain A D) (w : Word A L) : ℝ :=
  (Matrix.trace (C.finish * C.reachedLast w)).re

theorem weight_nonnegative (C : PositiveEndChain A D) (w : Word A L) :
    0 ≤ C.weight w := by
  let S := AlbertSequential.finiteSpectralSupport C.finish_positive
  have hY : (C.reachedLast w).PosSemidef := C.reached_positive w L le_rfl
  have h := hY.mul_mul_conjTranspose_same S.root
  have htr : Matrix.trace (S.root * C.reachedLast w * S.rootᴴ) =
      Matrix.trace (C.finish * C.reachedLast w) := by
    rw [S.root_hermitian, Matrix.trace_mul_comm, ← Matrix.mul_assoc, S.root_sq]
  unfold weight
  rw [← htr]
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

def Reproduces (C : PositiveEndChain A D) (p : Word A L → ℝ) : Prop :=
  ∀ w, C.weight w = p w

/-- Joint-letter normalization applies to the sum over the whole alphabet. -/
def IsNormalized [Fintype A] (C : PositiveEndChain A D) : Prop :=
  Matrix.trace C.start = 1 ∧ C.finish = 1 ∧
    ∀ (t : Fin L) (X : Square (D.dim t.castSucc)), ∑ a, Matrix.trace (C.site t a X) = Matrix.trace X

/-- Per-setting normalization applies separately to each setting's outcomes. -/
def IsNormalizedForSettings {M : Type*} {O : M → Type*} [∀ m, Fintype (O m)]
    (C : PositiveEndChain (Sigma O) D) : Prop :=
  Matrix.trace C.start = 1 ∧ C.finish = 1 ∧
    ∀ (t : Fin L) (m : M) (X : Square (D.dim t.castSucc)),
      ∑ o : O m, Matrix.trace (C.site t ⟨m, o⟩ X) = Matrix.trace X

end PositiveEndChain

/-- Site tensors carry one finite purification index per site. The end matrices have their own such
indices. -/
structure OpenLPS (A : Type*) {L : ℕ} (D : Bonds L) where
  leftAncilla : ℕ
  rightAncilla : ℕ
  ancilla : Fin L → ℕ
  left : Rect (D.dim 0) leftAncilla
  right : Rect rightAncilla (D.dim (Fin.last L))
  tensor : (t : Fin L) → A → Fin (ancilla t) → Rect (D.dim t.succ) (D.dim t.castSucc)

namespace OpenLPS

variable {A : Type*} {L : ℕ} {D : Bonds L}

abbrev AncillaIndex (P : OpenLPS A D) :=
  Fin P.leftAncilla × (∀ t, Fin (P.ancilla t)) × Fin P.rightAncilla

noncomputable def amplitude (P : OpenLPS A D) (w : Word A L) (i : P.AncillaIndex) : ℂ :=
  (P.right * runSitesLast (V := fun t => Rect (D.dim t) P.leftAncilla) P.left
    (fun t X => P.tensor t (w t) (i.2.1 t) * X)) i.2.2 i.1

noncomputable def operator (P : OpenLPS A D) : Matrix (Word A L) (Word A L) ℂ :=
  fun w v => ∑ i, P.amplitude w i * star (P.amplitude v i)

def Reproduces (P : OpenLPS A D) (p : Word A L → ℝ) : Prop :=
  ∀ w, P.operator w w = (p w : ℂ)

def HasStandardEnds (_P : OpenLPS A D) : Prop := D.dim 0 = 1 ∧ D.dim (Fin.last L) = 1

theorem operator_positive [Fintype A] (P : OpenLPS A D) : P.operator.PosSemidef := by
  let B : Matrix (Word A L) P.AncillaIndex ℂ := Matrix.of P.amplitude
  change (B * Bᴴ).PosSemidef
  exact Matrix.posSemidef_self_mul_conjTranspose B

end OpenLPS

/-- In a periodic state the two end bond dimensions agree and the product is traced. -/
structure PeriodicLPS (A : Type*) {L : ℕ} (D : Bonds L) where
  matching : D.dim 0 = D.dim (Fin.last L)
  ancilla : Fin L → ℕ
  tensor : (t : Fin L) → A → Fin (ancilla t) → Rect (D.dim t.succ) (D.dim t.castSucc)

namespace PeriodicLPS

variable {A : Type*} {L : ℕ} {D : Bonds L}

noncomputable def amplitude (P : PeriodicLPS A D) (w : Word A L)
    (i : ∀ t, Fin (P.ancilla t)) : ℂ :=
  Matrix.trace ((runSitesLast (V := fun t => Rect (D.dim t) (D.dim 0)) 1
    (fun t X => P.tensor t (w t) (i t) * X)).submatrix (Fin.cast P.matching) id)

noncomputable def operator (P : PeriodicLPS A D) : Matrix (Word A L) (Word A L) ℂ :=
  fun w v => ∑ i, P.amplitude w i * star (P.amplitude v i)

def Reproduces (P : PeriodicLPS A D) (p : Word A L → ℝ) : Prop :=
  ∀ w, P.operator w w = (p w : ℂ)

theorem operator_positive [Fintype A] (P : PeriodicLPS A D) : P.operator.PosSemidef := by
  let B : Matrix (Word A L) (∀ t, Fin (P.ancilla t)) ℂ := Matrix.of P.amplitude
  change (B * Bᴴ).PosSemidef
  exact Matrix.posSemidef_self_mul_conjTranspose B

end PeriodicLPS

/-- Realizability by an LPS in CP form with one bond-dimension bound at all positions. -/
def ChainFits {A : Type*} {L : ℕ} (p : Word A L → ℝ) (d : ℕ) : Prop :=
  ∃ (D : Bonds L) (C : PositiveEndChain A D), D.maxDim ≤ d ∧ C.Reproduces p

/-- Reproduction by a normalized LPS in CP form with one bond-dimension bound at all positions. -/
def NormalizedFits {A : Type*} [Fintype A] {L : ℕ} (p : Word A L → ℝ) (d : ℕ) : Prop :=
  ∃ (D : Bonds L) (C : PositiveEndChain A D), D.maxDim ≤ d ∧ C.IsNormalized ∧ C.Reproduces p

end FiniteMemory.Chains
