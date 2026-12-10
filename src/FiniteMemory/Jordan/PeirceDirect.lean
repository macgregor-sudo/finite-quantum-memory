module

public import FiniteMemory.Jordan.Peirce
public import Mathlib.LinearAlgebra.Eigenspace.Pi

/-! The Peirce decomposition of a Jordan frame is direct: the lines through the atoms and
the Peirce spaces of the pairs `i < j` are independent and span. -/

@[expose] public section
noncomputable section

open AlbertSequential Module
open scoped BigOperators

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)

local notation "L" => J.product.product

/-- Indices of the Peirce pieces: one per atom and one per pair `i < j`. -/
abbrev PeirceIndex (n : ℕ) := Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}

/-- The Peirce pieces: the line `ℝ c_i` through each atom and the Peirce space `J_ij`, `i < j`. -/
def peircePiece : PeirceIndex n → Submodule ℝ E
  | .inl i => ℝ ∙ F.atom i
  | .inr p => F.slot p.1.1 p.1.2

private def peircePattern : PeirceIndex n → Fin n → ℝ
  | .inl i => UnitalJordanProduct.frameDiagonalPattern i
  | .inr p => UnitalJordanProduct.frameOffDiagonalPattern p.1.1 p.1.2

private theorem peircePattern_injective : Function.Injective (peircePattern (n := n)) := by
  classical
  intro x y hxy
  rcases x with i | ⟨⟨i, j⟩, hij⟩ <;> rcases y with i' | ⟨⟨i', j'⟩, hij'⟩
  · have h := congrFun hxy i
    simp only [peircePattern, UnitalJordanProduct.frameDiagonalPattern, ite_true] at h
    by_cases hi : i = i'
    · rw [hi]
    · simp [hi] at h
  · have h := congrFun hxy i
    simp only [peircePattern, UnitalJordanProduct.frameDiagonalPattern,
      UnitalJordanProduct.frameOffDiagonalPattern, ite_true] at h
    split_ifs at h <;> norm_num at h
  · have h := congrFun hxy i
    simp only [peircePattern, UnitalJordanProduct.frameDiagonalPattern,
      UnitalJordanProduct.frameOffDiagonalPattern, true_or, ite_true] at h
    split_ifs at h <;> norm_num at h
  · have hi := congrFun hxy i
    have hj := congrFun hxy j
    have hi' := congrFun hxy i'
    simp only [peircePattern, UnitalJordanProduct.frameOffDiagonalPattern, true_or, or_true,
      ite_true] at hi hj hi'
    have hm (k : Fin n) (h : (1 / 2 : ℝ) = if k = i' ∨ k = j' then 1 / 2 else 0) :
        k = i' ∨ k = j' := by
      by_contra hk
      simp only [hk, ite_false] at h
      norm_num at h
    have hm' (k : Fin n) (h : (if k = i ∨ k = j then 1 / 2 else 0) = (1 / 2 : ℝ)) :
        k = i ∨ k = j := by
      by_contra hk
      simp only [hk, ite_false] at h
      norm_num at h
    have h1 := hm i hi
    have h2 := hm j hj
    have h3 := hm' i' hi'
    have hp : (i, j) = (i', j') := by
      simp only [Prod.mk.injEq]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
        subst_vars <;> first
          | exact ⟨rfl, rfl⟩
          | exact absurd hij (lt_irrefl _)
          | exact absurd (hij.trans hij') (lt_irrefl _)
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    rfl

private theorem mul_atom_atom (k i : Fin n) :
    L (F.atom k) (F.atom i) = UnitalJordanProduct.frameDiagonalPattern i k • F.atom i := by
  by_cases h : k = i
  · subst k
    simp [UnitalJordanProduct.frameDiagonalPattern, (F.isAtom _).1]
  · simp [UnitalJordanProduct.frameDiagonalPattern, h, F.orthogonal k i h]

private theorem mul_atom_slot (k : Fin n) {i j : Fin n} {x : E} (hx : x ∈ F.slot i j) :
    L (F.atom k) x = UnitalJordanProduct.frameOffDiagonalPattern i j k • x :=
  (J.product.mem_frameJointSpace F.atom _).mp hx k

private theorem atom_mul_commute (k l : Fin n) : Commute (L (F.atom k)) (L (F.atom l)) := by
  change L (F.atom k) ∘ₗ L (F.atom l) = L (F.atom l) ∘ₗ L (F.atom k)
  apply F.linear_ext
  · intro i
    simp only [LinearMap.comp_apply, F.mul_atom_atom, map_smul, smul_smul, mul_comm]
  · intro i j _ x hx
    simp only [LinearMap.comp_apply, F.mul_atom_slot _ hx, map_smul, smul_smul, mul_comm]

private theorem peircePiece_le (p : PeirceIndex n) :
    F.peircePiece p ≤ ⨅ k, End.maxGenEigenspace (L (F.atom k)) (peircePattern p k) := by
  refine le_iInf fun k => le_trans ?_ End.eigenspace_le_maxGenEigenspace
  intro x hx
  rw [End.mem_eigenspace_iff]
  rcases p with i | ⟨⟨i, j⟩, hij⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp only [peircePattern, map_smul, F.mul_atom_atom, smul_comm c]
  · exact F.mul_atom_slot k hx

/-- Directness of the Peirce decomposition of a Jordan frame (no simplicity needed). -/
theorem peirce_iSupIndep : iSupIndep F.peircePiece := by
  have hind := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun k => L (F.atom k))
    (fun k l φ => End.mapsTo_maxGenEigenspace_of_comm (F.atom_mul_commute l k) φ)
  exact (hind.comp peircePattern_injective).mono F.peircePiece_le

theorem peirce_iSup_eq_top : ⨆ p, F.peircePiece p = ⊤ := by
  rw [iSup_sum]
  exact J.product.framePeirce_spanning F.atom F.isAtom F.orthogonal F.sum_eq_unit
    J.associative_inner

/-- `J = ⊕_i ℝ c_i ⊕ ⊕_{i<j} J_ij` as an internal direct sum. -/
theorem peirce_isInternal : DirectSum.IsInternal F.peircePiece :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨F.peirce_iSupIndep, F.peirce_iSup_eq_top⟩

/-- The Peirce decomposition of the frame is direct, and for a simple algebra every
Peirce space `J_ij` with `i < j` is nonzero. -/
theorem peirce_decomposition (hJ : J.IsSimple) :
    DirectSum.IsInternal F.peircePiece ∧ ∀ i j : Fin n, i < j → F.slot i j ≠ ⊥ :=
  ⟨F.peirce_isInternal, fun _ _ hij => F.slot_nonzero hJ hij.ne⟩

end FiniteMemory.Jordan.EuclideanJordanData.Frame
