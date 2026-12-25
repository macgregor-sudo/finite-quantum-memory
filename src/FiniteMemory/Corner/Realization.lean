/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Core.Word
public import FiniteMemory.Corner.Basic

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped ComplexOrder Matrix.Norms.L2Operator

/-- A density matrix and fixed completely positive letter maps that give the value `p w` of every
word. -/
structure CPRealization {A : Type*} (p : WordLaw A) (d : ℕ) where
  start : ComplexMatrix d
  start_psd : start.PosSemidef
  start_trace : matrixTrace start = 1
  letter : A → MatrixMap d
  letter_cp : ∀ a, IsCP (letter a)
  realizes : ∀ w, matrixTrace (FiniteMemory.wordMap letter w start) = p w

namespace CPRealization

variable {A : Type*} {p : WordLaw A} {d : ℕ}

abbrev wordMap (C : CPRealization p d) (w : List A) : MatrixMap d :=
  FiniteMemory.wordMap C.letter w

def Normalized [Fintype A] (C : CPRealization p d) : Prop :=
  ∀ X : ComplexMatrix d, X.IsHermitian → matrixTrace ((∑ a, C.letter a) X) = matrixTrace X

def NormalizedForEachSetting {M : Type*} {O : M → Type*} [∀ m, Fintype (O m)]
    {p : WordLaw (Sigma O)} (C : CPRealization p d) : Prop :=
  ∀ m (X : ComplexMatrix d), X.IsHermitian →
    matrixTrace ((∑ o : O m, C.letter ⟨m, o⟩) X) = matrixTrace X

theorem dim_pos (C : CPRealization p d) : 0 < d := by
  by_contra! h
  have hd : d = 0 := by omega
  subst d
  simpa [matrixTrace, Matrix.trace] using C.start_trace

end CPRealization

/-- The least dimension of a CP realization of the function, or infinity if none exists. -/
def memory {A : Type*} (p : WordLaw A) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : Nonempty (CPRealization p d)), (d : ℕ∞)

variable {A : Type*} {p : WordLaw A}

theorem memory_le {d : ℕ} (h : Nonempty (CPRealization p d)) : memory p ≤ d :=
  iInf_le_of_le d (iInf_le _ h)

private theorem memory_eq_natFind (h : ∃ d, Nonempty (CPRealization p d)) :
    memory p = (by classical exact (Nat.find h : ℕ∞)) := by
  classical
  refine le_antisymm (memory_le (Nat.find_spec h)) ?_
  refine le_iInf fun d => le_iInf fun hd => ?_
  exact_mod_cast Nat.find_min' h hd

theorem memory_eq_top_iff : memory p = ⊤ ↔ ∀ d, ¬ Nonempty (CPRealization p d) := by
  constructor
  · intro h d hd
    have hle := memory_le hd
    rw [h] at hle
    simp at hle
  · intro h
    apply top_unique
    exact le_iInf fun d => le_iInf fun hd => (h d hd).elim

theorem memory_attained {d : ℕ} (h : memory p = (d : ℕ∞)) : Nonempty (CPRealization p d) := by
  classical
  have he : ∃ m, Nonempty (CPRealization p m) := by
    by_contra hn
    rw [not_exists] at hn
    rw [memory_eq_top_iff.mpr hn] at h
    simp at h
  have hd : Nat.find he = d := by
    have ht : (Nat.find he : ℕ∞) = d := (memory_eq_natFind he).symm.trans h
    exact_mod_cast ht
  exact hd ▸ Nat.find_spec he

end FiniteMemory
